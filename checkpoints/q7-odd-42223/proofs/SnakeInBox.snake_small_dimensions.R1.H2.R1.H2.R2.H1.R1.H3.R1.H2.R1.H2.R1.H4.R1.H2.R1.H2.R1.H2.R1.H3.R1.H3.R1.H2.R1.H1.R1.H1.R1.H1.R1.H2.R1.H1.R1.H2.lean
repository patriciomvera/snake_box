import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2208248 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (lf 125906229436579) (lf 14564253833) (lf 68726792429645)) (node (node (lf 1695889) (lf 116558433779736) (lf 1695889) (lf 1695889)) (lf 59926672416811) (lf 14698602707) (lf 17181769944)) (node (node (lf 17044108140563) (lf 125356405981236) (lf 17044108140563) (lf 17044108140563)) (lf 6863008549520194945170) (lf 68725718605853) (lf 3326211)) (node (node (lf 10805829783) (lf 15435874383) (lf 10805829783) (lf 10805829783)) (lf 35738356211759) (lf 13134568226422340206660) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 1794253) (lf 7449960551)) (node (node (lf 11879456905) (lf 13892812828) (lf 11879456905) (lf 11879456905)) (lf 7449600047) (lf 121510599237829) (lf 17114816731)) (node (node (lf 7895918115861830975622) (lf 139650191573046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437512784544503578646) (lf 139103322218653) (lf 3293455)) (node (node (lf 10625612834976808796176) (lf 139652339056726) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115691372703) (lf 108203214782563847118798918) (lf 3211591))) (node (node (node (lf 1237127) (lf 12482723847) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 6241755149) (lf 1657385142991847472)) (node (node (lf 46730922074131) (lf 13892911144) (lf 46730922074131) (lf 46730922074131)) (lf 26941055115281) (lf 999917878962077846) (lf 1153060609606910172)) (node (node (lf 972865490711134356) (lf 13893107776) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819325099) (lf 140202699612375) (lf 3490077)) (node (lf 6644097059) (lf 17248559295) (lf 15638257893) (lf 3490133))) (node (node (node (lf 11342651529) (lf 15436144742) (lf 11342651529) (lf 11342651529)) (lf 1044931881915957412) (lf 1827023) (lf 1859795)) (node (node (lf 117108525670547) (lf 117659287601196) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 1843417) (lf 17249067261)) (node (node (lf 51129505521677) (lf 15301640259) (lf 51129505521677) (lf 51129505521677)) (lf 16980123821) (lf 9445746397715736690848) (lf 3309867)) (node (lf 55528894275619) (lf 11953940561512599404548) (lf 16846266603) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 15637979273) (lf 130307900350637)) (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 51132995624981) (lf 8389615707)) (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 169328347856916) (lf 68725718491165) (lf 3514795)) (node (node (lf 12819095703) (lf 17046683727) (lf 12819095703) (lf 12819095703)) (lf 69823350956063) (lf 130307766132963) (lf 3309887))) (node (node (node (lf 10000343173) (lf 10200743943) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 1794243) (lf 8523735087)) (node (node (lf 7674638256168252833928) (lf 125354795368476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 990909030104334484) (lf 9372081034554964132026)) (node (node (lf 48929945346057) (lf 12482895930) (lf 48929945346057) (lf 48929945346057)) (lf 855784546461073558) (lf 139103053652125) (lf 3178773)) (node (node (lf 106113677893785) (lf 17047486590) (lf 106113677893785) (lf 106113677893785)) (lf 140200551833775) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 1597575) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 15906513101) (lf 974931)) (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 3288702993) (lf 14564384981) (lf 14093884496544902529086)) (node (node (lf 32437673631771) (lf 125357211287616) (lf 32437673631771) (lf 32437673631771)) (lf 12953542813) (lf 9371950412022486253726) (lf 3424547)) (node (lf 12013838499) (lf 565315) (lf 15638257833) (lf 3539287))) (node (node (node (lf 42334217805837) (lf 17046757502) (lf 42334217805837) (lf 42334217805837)) (lf 1400875) (lf 1513254010252525584) (lf 8523800679)) (node (node (lf 117108525703317) (lf 138550008840236) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 6376104027) (lf 141304358772929)) (node (node (lf 10478164982626875768844) (lf 16912449603) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 16980025501) (lf 7181475939) (lf 3522861)) (node (lf 29139809902597) (lf 14295801989) (lf 9224444023324234498218) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 1044953874094915720) (lf 130307497500845)) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (lf 1433647) (lf 12544200349672429731860) (lf 8523833403)) (node (node (lf 118207768879251) (lf 12214460470) (lf 118207768879251) (lf 118207768879251)) (lf 12148170917) (lf 123709890977949) (lf 3227913)) (node (node (lf 18144022470681) (lf 125358553464916) (lf 18144022470681) (lf 18144022470681)) (lf 69823216705583) (lf 1062977070778040516) (lf 3408193))) (node (node (node (lf 11074183301) (lf 11274616839) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 82814444134824463330082835) (lf 94569274638376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 103367511432038939215151126) (lf 208915598884972)) (node (node (lf 10330320810210796666888) (lf 15033909306) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465886920854) (lf 69825364451415) (lf 3424537)) (node (node (lf 123705863905425) (lf 138553901154406) (lf 123705863905425) (lf 123705863905425)) (lf 1581121) (lf 1071984270166769830) (lf 3490125))) (node (node (node (lf 84122371432581) (lf 14228185172) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663433) (lf 15906611405) (lf 1007667)) (node (node (lf 29139004465157) (lf 98967589650476) (lf 29139004465157) (lf 29139004465157)) (lf 4362477585) (lf 1777879) (lf 141304358887647)) (node (node (lf 10404369013426501148690) (lf 1695811) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16980074677) (lf 123710025179297) (lf 3227943)) (node (lf 15235080355) (lf 1614019) (lf 1908905) (lf 3293535))) (node (node (node (lf 95118293049477) (lf 98966247473176) (lf 95118293049477) (lf 95118293049477)) (lf 58827831877675) (lf 1728595) (lf 7986798647)) (node (node (lf 99516339626117) (lf 105565196386356) (lf 99516339626117) (lf 99516339626117)) (lf 3959840787) (lf 8255135771) (lf 1157564759124213952)) (node (node (lf 2214846487) (lf 14227767375) (lf 2214846487) (lf 2214846487)) (lf 1135012671697354908) (lf 15772459235) (lf 3473717)) (node (lf 55528894341157) (lf 8412670172895966150788) (lf 68726792478821) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 876635) (lf 1067481769849749676)) (node (node (lf 5435957257) (lf 105563585773596) (lf 5435957257) (lf 5435957257)) (lf 4228243499) (lf 121510599237843) (lf 16980599019)) (node (node (lf 100615985488019) (lf 15033876534) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 139103322218709) (lf 3162383)) (node (node (lf 35736342732825) (lf 15034138710) (lf 35736342732825) (lf 35736342732825)) (lf 96114251527134608588390430) (lf 1062977070777794724) (lf 3547567))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 5436448781) (lf 7449944113)) (node (node (lf 14161240211) (lf 105564391079976) (lf 14161240211) (lf 14161240211)) (lf 35737416622121) (lf 119311441649815) (lf 17249050875)) (node (node (lf 10330573015638421438472) (lf 139650460008506) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11584834533905444192282) (lf 140202833862875) (lf 3244315)) (node (lf 8265006124671490523280) (lf 175926223028256) (lf 57731273498665) (lf 3342673))) (node (node (node (lf 11342520453) (lf 1835143) (lf 11342520453) (lf 11342520453)) (lf 10920940892388331929608) (lf 778319) (lf 13651140118577370775602)) (node (node (lf 86321931657363) (lf 11543273516) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 15101272277) (lf 1153061709118554302)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 12953493677) (lf 9445746397716005191888) (lf 3424553)) (node (lf 29139809902627) (lf 1613893) (lf 7449960491) (lf 3228003))) (node (node (node (lf 9961593105864873607174) (lf 10201096216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 6107586579) (lf 2097384)) (node (node (lf 6641530511650192507012) (lf 13893009460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 6375596059) (lf 1835087) (lf 6375596059) (lf 6375596059)) (lf 35738356244535) (lf 15772442787) (lf 3408183)) (node (lf 99517145063587) (lf 15503909063) (lf 7315693645) (lf 3457393))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 15637995657) (lf 68726792429613)) (node (node (lf 1302663) (lf 117657945423896) (lf 1302663) (lf 1302663)) (lf 11068532859376786292772) (lf 14430134419) (lf 2056315)) (node (node (lf 30238247673875) (lf 126455917625396) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 68725718556749) (lf 3350935)) (node (node (lf 12819112095) (lf 15436734566) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 13134568226422340206628) (lf 3391803))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (lf 30239321546787) (lf 1925325) (lf 8523735147)) (node (node (lf 14026940553) (lf 116558702215196) (lf 14026940553) (lf 14026940553)) (lf 12819243183) (lf 990910679573217476) (lf 17114816699)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 11437512780695877238806) (lf 139103053717709) (lf 3326223)) (node (node (lf 106113677910169) (lf 15302656100) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117047) (lf 108203214782563847118798886) (lf 3227975))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 7315496973) (lf 1657384043480219696)) (node (node (lf 29139004465171) (lf 116559507521576) (lf 29139004465171) (lf 29139004465171)) (lf 3288703017) (lf 999917328870719638) (lf 2089087)) (node (node (lf 972861642219094152) (lf 116561118134336) (lf 972861642219094152) (lf 972861642219094152)) (lf 9224227823600260169882) (lf 140202699579551) (lf 3522845)) (node (lf 87650737709102135901454371) (lf 141300197744817) (lf 128108608659625) (lf 3539285))) (node (node (node (lf 6198790635083801870468) (lf 16912449543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044928033423917192) (lf 1958095) (lf 1859763)) (node (node (lf 117110136283283) (lf 15033794604) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 15101272217) (lf 141304359002337)) (node (node (lf 10477894764999764770828) (lf 15302418532) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 16980123805) (lf 9445746396616225063072) (lf 3391789)) (node (lf 29140078370853) (lf 14295867589) (lf 16040943843) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 1044953874766020804) (lf 139104127639725)) (node (node (lf 1695919) (lf 138548666662936) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 51133264076869) (lf 8389615675)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 1387137825643986964) (lf 12839352759550854397980) (lf 3547567)) (node (node (lf 14966579351) (lf 17047347326) (lf 14966579351) (lf 14966579351)) (lf 34638576148527) (lf 125909316706469) (lf 3326271))) (node (node (node (lf 11074084997) (lf 10201653272) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 1925315) (lf 140203773485287)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 990910679573102740) (lf 2072701)) (node (node (lf 18143619751945) (lf 13893058618) (lf 18143619751945) (lf 18143619751945)) (lf 104465887019174) (lf 8265136760400524181660) (lf 3277079)) (node (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833759) (lf 1071984270166999238) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 1695751) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 14832738501) (lf 974899)) (node (node (lf 29138736029701) (lf 126455112319016) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 119311441764505) (lf 14093884496544902398014)) (node (node (lf 32437539397651) (lf 126456722931776) (lf 32437539397651) (lf 32437539397651)) (lf 16980123835) (lf 123710025212121) (lf 3178789)) (node (lf 15235063971) (lf 581699) (lf 1908965) (lf 3277149))) (node (node (node (lf 9887797112474236461060) (lf 85772107743256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438747504683) (lf 15101206733) (lf 8523800663)) (node (node (lf 99516071190661) (lf 139649520484396) (lf 99516071190661) (lf 99516071190661)) (lf 3691405347) (lf 6241869851) (lf 17249050849)) (node (node (lf 10537361557) (lf 16913031292) (lf 10537361557) (lf 10537361557)) (lf 16979959965) (lf 6778806307) (lf 3375413)) (node (lf 55528894308389) (lf 15369543813) (lf 1941613) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 1044953874766020744) (lf 139104127393965)) (node (node (lf 2214731789) (lf 98966515908636) (lf 2214731789) (lf 2214731789)) (lf 3288719399) (lf 12544182333624451366932) (lf 8255266875)) (node (node (lf 100615985504407) (lf 13893025846) (lf 100615985504407) (lf 100615985504407)) (lf 12148170901) (lf 139103053766869) (lf 3178765)) (node (node (lf 35736342749213) (lf 126458065109076) (lf 35736342749213) (lf 35736342749213)) (lf 69823216705567) (lf 1062977070778040484) (lf 3440961))) (node (node (node (lf 13221666949) (lf 11275395112) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 5436448837) (lf 1144045712696787118)) (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 103367511405016791359471638) (lf 208915598884956)) (node (node (lf 10330573015638421454868) (lf 125356808634426) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 855784546461073558) (lf 69825364418591) (lf 3490073)) (node (node (lf 7084274890716363292816) (lf 139653412798566) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356162593) (lf 1071983720075411622) (lf 3178833))) (node (node (node (lf 92918464454789) (lf 14362001415) (lf 92918464454789) (lf 92918464454789)) (lf 57727112241161) (lf 1695823) (lf 811091)) (node (node (lf 46732801187861) (lf 100067101294636) (lf 46732801187861) (lf 46732801187861)) (lf 97318524526761) (lf 14564384921) (lf 141304358887615)) (node (node (lf 120409073885339) (lf 1695939) (lf 120409073885339) (lf 120409073885339)) (lf 12550774941) (lf 141302345490593) (lf 3309863)) (node (lf 8338730055520019054755) (lf 1630403) (lf 1925227) (lf 3318163))) (node (node (node (lf 918820095555379332) (lf 100065759117336) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736874783114616866) (lf 5839167571) (lf 7986667575)) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (lf 12282405043) (lf 14967070931) (lf 3162371)) (node (node (lf 4228128799) (lf 14228774996) (lf 4228128799) (lf 4228128799)) (lf 1135012671697289372) (lf 15369789603) (lf 3506485)) (node (lf 55528894275589) (lf 1630279) (lf 59930565189677) (lf 3375473)))) (node (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (lf 8412526037914533249156) (lf 12175328519692063703106) (lf 1135037413930401964)) (node (node (lf 3288604689) (lf 10469531676) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 119311307530437) (lf 16980599003)) (node (node (lf 118209782145171) (lf 125356540198966) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 123709890928797) (lf 3211535)) (node (node (lf 35736342732817) (lf 125358687682646) (lf 35736342732817) (lf 35736342732817)) (lf 96114251522628260181950494) (lf 1892455) (lf 3178821))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 6241755205) (lf 1657385143260479568)) (node (node (lf 7748434236364146507923) (lf 11274838056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719401) (lf 999917878962176198) (lf 139105067180253)) (node (node (lf 84122774184073) (lf 12885450816) (lf 84122774184073) (lf 84122774184073)) (lf 11585104751532957909034) (lf 140202833862871) (lf 3277083)) (node (lf 1335331) (lf 1441187619047604256) (lf 7047274537) (lf 3391829))) (node (node (node (lf 92919001391241) (lf 15301640199) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331913224) (lf 909391) (lf 2056419)) (node (node (lf 99516071190675) (lf 13087637548) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 1777877) (lf 1153061709118423230)) (node (node (lf 51129505521691) (lf 14362894422) (lf 51129505521691) (lf 51129505521691)) (lf 12953493661) (lf 8302034753247350751392) (lf 3457321)) (node (lf 55528088969251) (lf 55531042086981) (lf 7181459499) (lf 3375461))) (node (node (node (lf 1187975) (lf 13087473688) (lf 1187975) (lf 1187975)) (lf 1053944579064430763) (lf 14430150867) (lf 2097368)) (node (node (lf 7822122132367603810436) (lf 116560312827956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550856883) (lf 1810525) (lf 3252619)) (node (node (lf 4228112407) (lf 1835215) (lf 4228112407) (lf 4228112407)) (lf 35738356244527) (lf 8634112179769926238370) (lf 3424567)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 7315693613) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 15638143173) (lf 68726792233005)) (node (node (lf 1433735) (lf 15033630744) (lf 1433735) (lf 1433735)) (lf 11068532859376786292748) (lf 8043744303020015894674) (lf 8523849851)) (node (node (lf 47830433718291) (lf 138550545711156) (lf 47830433718291) (lf 47830433718291)) (lf 1387137825643986964) (lf 51132995575837) (lf 3449251)) (node (node (lf 14966595743) (lf 16912449615) (lf 14966595743) (lf 14966595743)) (lf 69823350956087) (lf 13134550210374361710628) (lf 3522875))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (lf 56627600613411) (lf 1794255) (lf 8523735143)) (node (node (lf 14027071633) (lf 117658213859356) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 990910679573217428) (lf 16846250171)) (node (node (lf 18143619768341) (lf 12482797626) (lf 18143619768341) (lf 18143619768341)) (lf 11437512784544503480342) (lf 121510330736797) (lf 3358995)) (node (node (lf 123705863954585) (lf 15436873830) (lf 123705863954585) (lf 123705863954585)) (lf 105015911309487) (lf 108203214755541699262988326) (lf 3342663))) (node (node (node (lf 1630343) (lf 12885426183) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 100344827939109294114897932) (lf 1007735)) (node (node (lf 46732801122323) (lf 117659019165736) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 1777753) (lf 69827243663455)) (node (node (lf 972865490711134344) (lf 117660629778496) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953542837) (lf 8265145767599913156766) (lf 3178785)) (node (lf 11208532131) (lf 17248559281) (lf 1908967) (lf 3359063))) (node (node (node (lf 24740957921293) (lf 16912539772) (lf 24740957921293) (lf 24740957921293)) (lf 1044931881915957384) (lf 1712209) (lf 1728691)) (node (node (lf 86321931657349) (lf 125355869110316) (lf 86321931657349) (lf 86321931657349)) (lf 3557187619) (lf 15101272217) (lf 17249067233)) (node (node (lf 10478164982626875818004) (lf 15435874371) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12148121757) (lf 1859683) (lf 3440941)) (node (lf 24741763391493) (lf 15369609413) (lf 16846282987) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 972891882010476680) (lf 139104127590605)) (node (node (lf 927837191354318982) (lf 139648178307096) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 51132995510293) (lf 8523833451)) (node (node (lf 84023517546408279781031942) (lf 12214362166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387137825643986964) (lf 12839492372788972978204) (lf 3383707)) (node (node (lf 14966841503) (lf 117661971955796) (lf 14966841503) (lf 14966841503)) (lf 34638576148511) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 13221568645) (lf 10469212167) (lf 13221568645) (lf 13221568645)) (lf 30239724199971) (lf 1925339) (lf 140203773485231)) (node (node (lf 1812111379) (lf 138548935098396) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 1761367) (lf 68727732019293)) (node (node (lf 48930482233365) (lf 116560715481146) (lf 48930482233365) (lf 48930482233365)) (lf 104465887019158) (lf 9298167940976811278492) (lf 3375385)) (node (node (lf 123708011454621) (lf 138553766936676) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 1071984270166999206) (lf 3260747))) (node (node (node (lf 9739988966106397196292) (lf 1695879) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 26940786663461) (lf 15906480325) (lf 1007715)) (node (node (lf 46730922074117) (lf 138549740404776) (lf 46730922074117) (lf 46730922074117)) (lf 4362477609) (lf 15101272279) (lf 14093884496544365527102)) (node (node (lf 50031738724379) (lf 138551351017536) (lf 50031738724379) (lf 50031738724379)) (lf 12550840493) (lf 141302345490653) (lf 3309861)) (node (lf 11476983971) (lf 680003) (lf 15638241449) (lf 3211615))) (node (node (node (lf 9887797121270329483268) (lf 92369177608216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 58827026571307) (lf 15101206673) (lf 8523800631)) (node (node (lf 117108257235077) (lf 100067638165556) (lf 117108257235077) (lf 117108257235077)) (lf 3691405331) (lf 6376087635) (lf 17249050817)) (node (node (lf 14832378013) (lf 17046683715) (lf 14832378013) (lf 14832378013)) (lf 864793395117523100) (lf 106993846205060452603936802) (lf 3391797)) (node (lf 55528088969221) (lf 125908377247941) (lf 7315742821) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (lf 6641602578041397330052) (lf 1044953874766004360) (lf 1135037413930598604)) (node (node (lf 2214731785) (lf 100066027552796) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 12544200348022960848916) (lf 8255135803)) (node (node (lf 118208171548823) (lf 116560447045686) (lf 118208171548823) (lf 118208171548823)) (lf 12148056213) (lf 121510733455517) (lf 3195149)) (node (node (lf 35736342749209) (lf 138552693194836) (lf 35736342749209) (lf 35736342749209)) (lf 96111964126363120197550110) (lf 1044961022799544484) (lf 3473729))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (lf 100616656707747) (lf 6241787981) (lf 7449976937)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 103367511432038389123694614) (lf 1711436586065690716)) (node (node (lf 10330573011789929414664) (lf 126456320278586) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1531963) (lf 12913148743045081579550) (lf 3522841)) (node (node (lf 8265006124671624773784) (lf 139654889193596) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1441187619047604256) (lf 1908841) (lf 3211601))) (node (node (node (lf 92919001325701) (lf 14362402902) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331929636) (lf 663631) (lf 811059)) (node (node (lf 46732801122309) (lf 102266124582956) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783081) (lf 14564384921) (lf 141304358756543)) (node (node (lf 981871590655615122) (lf 14227767363) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980074669) (lf 141302345474209) (lf 3375401)) (node (lf 1351717) (lf 1728707) (lf 7449976939) (lf 3342687))) (node (node (node (lf 385041) (lf 102264782405656) (lf 385041) (lf 385041)) (lf 10994736881380318601250) (lf 6107603027) (lf 17248887001)) (node (node (lf 117110136348821) (lf 13087703092) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 14967070875) (lf 3187075)) (node (node (lf 6375612447) (lf 14362001487) (lf 6375612447) (lf 6375612447)) (lf 1135012671294636188) (lf 15772475619) (lf 3522869)) (node (lf 88253503491431971867082756) (lf 12027664488512300269574) (lf 68726792478765) (lf 3408241)))) (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 1695949) (lf 1135037413527748780)) (node (node (lf 5436088337) (lf 13087506460) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 121510330785941) (lf 16980598971)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 139103322218701) (lf 3244303)) (node (node (lf 35736342700049) (lf 126458199326806) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 61029808365607) (lf 3227973))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 5167947789) (lf 1657385143260479536)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 4362477615) (lf 999917878962176150) (lf 17249050861)) (node (node (lf 88520954929289) (lf 13087801408) (lf 88520954929289) (lf 88520954929289)) (lf 11585104751532957909018) (lf 123710025162911) (lf 3326235)) (node (lf 2617548835) (lf 1441187619047604256) (lf 7047258153) (lf 3424597))) (node (node (node (lf 10268844169) (lf 15301927012) (lf 10268844169) (lf 10268844169)) (lf 128104447402149) (lf 1712335) (lf 2056403)) (node (node (lf 117108257235091) (lf 13892943916) (lf 117108257235091) (lf 117108257235091)) (lf 864788446912544912) (lf 14564368537) (lf 1153061708313116862)) (node (node (lf 51129237069845) (lf 1835075) (lf 51129237069845) (lf 51129237069845)) (lf 16980123829) (lf 9445746397716005191840) (lf 3522857)) (node (lf 29140078338083) (lf 55531042021381) (lf 109412288176133265261609002) (lf 3391845))) (node (node (node (lf 1302673) (lf 10201194520) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 14698586323) (lf 1900760)) (node (node (lf 7822230218758660702340) (lf 117659824472116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12282388643) (lf 68725718605909) (lf 3285391)) (node (node (lf 6375596055) (lf 15301640271) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 1876069) (lf 3473719)) (node (lf 99517413499043) (lf 14564253893) (lf 8389501005) (lf 3539313))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 14564237449) (lf 139104127639781)) (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (lf 11068532859376786243596) (lf 1744981) (lf 8389615723)) (node (node (lf 30238650343447) (lf 139650057355316) (lf 30238650343447) (lf 30238650343447)) (lf 169328347856932) (lf 68725718556701) (lf 3482023)) (node (node (lf 10671579287) (lf 16913129596) (lf 10671579287) (lf 10671579287)) (lf 69823350956079) (lf 13134568226422339960868) (lf 3277119))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 1925327) (lf 7449927727)) (node (node (lf 14027202705) (lf 15033663516) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 972894631594852500) (lf 16846119099)) (node (node (lf 48930482233367) (lf 13087752250) (lf 48930482233367) (lf 48930482233367)) (lf 100617327796375) (lf 139103053717661) (lf 3490067)) (node (node (lf 88521223381137) (lf 16913268860) (lf 88521223381137) (lf 88521223381137)) (lf 140200551866551) (lf 131407277777063) (lf 3162443))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 14027432133) (lf 974947)) (node (node (lf 29139004497941) (lf 15033761832) (lf 29139004497941) (lf 29139004497941)) (lf 4362477613) (lf 48934106603545) (lf 14093884496544902529118)) (node (node (lf 972865490711117960) (lf 15033958464) (lf 972865490711117960) (lf 972865490711117960)) (lf 12953542829) (lf 9371954918371161129118) (lf 3391779)) (node (lf 11476967587) (lf 17248559265) (lf 15638257833) (lf 3408215))) (node (node (node (lf 24740957888517) (lf 17046683655) (lf 24740957888517) (lf 24740957888517)) (lf 1044931881915941000) (lf 5436448785) (lf 137454121795762)) (node (node (lf 99516339658901) (lf 126455380754476) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 1777817) (lf 17249067201)) (node (node (lf 10478164980977407000588) (lf 15436636262) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16980025517) (lf 6913040483) (lf 3457325)) (node (lf 55528357437477) (lf 15369674949) (lf 16040943787) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 1044949476048404616) (lf 139104127590573)) (node (node (lf 1187857) (lf 92369446043676) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 12544200349672429731908) (lf 8523833435)) (node (node (lf 100615582834835) (lf 13087719478) (lf 100615582834835) (lf 100615582834835)) (lf 169328347742228) (lf 123709890978005) (lf 3178761)) (node (node (lf 1318945) (lf 15034122324) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 128108474179749) (lf 3375425))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 140203773452463)) (node (node (lf 5570256915) (lf 139648446742556) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 103367511432038939215151174) (lf 1711436586065690716)) (node (node (lf 48930482233353) (lf 117660227125306) (lf 48930482233353) (lf 48930482233353)) (lf 100617260679318) (lf 1826911) (lf 3408153)) (node (node (lf 106113677861009) (lf 139653278580836) (lf 106113677861009) (lf 106113677861009)) (lf 9371810785588751483038) (lf 1044962122311188646) (lf 3342667))) (node (node (node (lf 9740061023700435124228) (lf 14227767303) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 22542605918217) (lf 13758931085) (lf 1007699)) (node (node (lf 46732801155093) (lf 139649252048936) (lf 46732801155093) (lf 46732801155093)) (lf 3288670225) (lf 123709622509721) (lf 14093884494345342271550)) (node (node (lf 10404368998033204142098) (lf 139650862661696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550840477) (lf 123710025179345) (lf 3211559)) (node (lf 12013854883) (lf 811075) (lf 15638241449) (lf 3277151))) (node (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (lf 32438613270563) (lf 1008921229322190992) (lf 7986798679)) (node (node (lf 117110136316053) (lf 102266661453876) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 6376087579) (lf 17248821441)) (node (node (lf 2214846491) (lf 17047249022) (lf 2214846491) (lf 2214846491)) (lf 1135012671697354924) (lf 15504023779) (lf 3424565)) (node (lf 29140078338053) (lf 125908377182341) (lf 8389501035) (lf 3359083)))) (node (node (node (node (lf 873787397950718084) (lf 3473789) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113757855906) (lf 745549) (lf 1135037413930598572)) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 12544200349672429617172) (lf 17114833147)) (node (node (lf 118209782161559) (lf 117659958689846) (lf 118209782161559) (lf 118209782161559)) (lf 99517749035156) (lf 123709890928845) (lf 3326221)) (node (node (lf 18143888220177) (lf 139652204838996) (lf 18143888220177) (lf 18143888220177)) (lf 96114251527134608856825886) (lf 1062975421309026468) (lf 3522881))) (node (node (node (lf 73735) (lf 11543830572) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 7315529805) (lf 7449976913)) (node (node (lf 14161207443) (lf 102265856147496) (lf 14161207443) (lf 14161207443)) (lf 3288719405) (lf 122610110881943) (lf 208915598770268)) (node (node (lf 10330573015638421454856) (lf 138550948364346) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638576050203) (lf 12913288357382577569822) (lf 3195163)) (node (lf 8265006124671624773776) (lf 175926223028272) (lf 7047274597) (lf 3244369))) (node (node (node (lf 10268778629) (lf 1835015) (lf 10268778629) (lf 10268778629)) (lf 89464347790445215167578120) (lf 647239) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 105564659515436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766697) (lf 15101272277) (lf 1153061709118554334)) (node (node (lf 981886983952629915) (lf 14228676692) (lf 981886983952629915) (lf 981886983952629915)) (lf 16980074653) (lf 141302345375905) (lf 3408169)) (node (lf 24741763391523) (lf 1859779) (lf 7315742763) (lf 3514795))) (node (node (node (lf 647215) (lf 105563317338136) (lf 647215) (lf 647215)) (lf 837765199746654370) (lf 5704933395) (lf 17181769944)) (node (node (lf 117110136283269) (lf 12080242740) (lf 117110136283269) (lf 117110136283269)) (lf 12148170915) (lf 14698569883) (lf 3195139)) (node (node (lf 4228112411) (lf 14362992726) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 15504007331) (lf 3359031)) (node (lf 88255274378863047984037892) (lf 12027736546106338197510) (lf 8389501029) (lf 3441009)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 8412526040113757855876) (lf 1679555) (lf 1957999)) (node (node (lf 10805715081) (lf 10469629980) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 117112149942421) (lf 17114816747)) (node (node (lf 6715326495144419672198) (lf 138550679928886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512784544503578662) (lf 123709890863261) (lf 3260687)) (node (node (lf 10625473221738958618640) (lf 138552827412566) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115691372719) (lf 65428391780391) (lf 3342661))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 127005338427555) (lf 7315628109) (lf 1657385143260282928)) (node (node (lf 29138736029715) (lf 11274936360) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605737) (lf 972895731106496662) (lf 17249050845)) (node (node (lf 720660063086346376) (lf 12885549120) (lf 720660063086346376) (lf 720660063086346376)) (lf 11585104749883086422042) (lf 140202833862815) (lf 3391773)) (node (lf 2885984291) (lf 175926222913568) (lf 15638257893) (lf 3473749))) (node (node (node (lf 11342585993) (lf 15435874311) (lf 11342585993) (lf 11342585993)) (lf 792726454291169416) (lf 1695943) (lf 2056371)) (node (node (lf 99516339626131) (lf 116559775957036) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 14564368537) (lf 1148555359906676926)) (node (node (lf 18143888187405) (lf 1835203) (lf 18143888187405) (lf 18143888187405)) (lf 12953428125) (lf 9445746397716005126304) (lf 3195179)) (node (lf 55528357404707) (lf 11953868503918561476612) (lf 16040960235) (lf 3424613))) (node (node (node (lf 1433745) (lf 13892780056) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 14295916691) (lf 17181769944)) (node (node (lf 1237015) (lf 15033860148) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 51133398294557) (lf 3293443)) (node (node (lf 6375858207) (lf 15302516836) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 59930162274341) (lf 3522871)) (node (lf 125905692565667) (lf 15638077639) (lf 8389500973) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128a4dbc2c7076d 0x195418f49b987ce 0x5a4ddc22b0b46 0x204c3b6442b8856) (w 0x26fe3bb8320937b 0x1dba4e0c68b0d61 0x146436049c38e0a 0x1be440387aa938b)) (q (w 0x1eea4e3c0030836 0x1c2c3cb49c99026 0x272e17083088f2f 0x1dc44e6c7fb0fc1) (w 0x1be24e8c583139f 0x1bee00186f98df6 0x1e437b880d0e35 0x52c0a489d38006))) (q (q (w 0x275e404879293ab 0x1e3c4ecc81f0eed 0x8ac1da831f13b7 0x1f9a4eec671057e) (w 0x137c33d47e7903e 0x2046409881093bf 0x204c3c849e18f22 0x27964f083b893c7)) (q (w 0x1f024f3c2e30611 0x270c40a47c18e12 0xb8c35a830913d3 0x27b60f5830693d7) (w 0xc1a4f7c3d90925 0x78c18349f183e2 0x1e4381872293e7 0x1c64405870e8e07)))) (q (q (q (w 0x164a027c079009e 0x1ffc32c470f83aa 0x27d60d8808c8e47 0x12924fbc5070d65) (w 0x1dca4fcc0dd08fe 0x207c40749fb8f82 0x196435987ff13fb 0x27fe409872e8fff)) (q (w 0x11ec25d476d8eda 0x1dd638587749403 0x199a501c81f0f1d 0xac43194a0588fa) (w 0xcac2d785b10aea 0x1dea503c2f30476 0x2826411877b9012 0x16b2505c199077d))) (q (q (w 0xcb2506c56f0b86 0x20244114a0f85e6 0x207c40e47eb8fd6 0x284e2e685929423) (w 0xcb23bfc70b0efd 0x280c40e4a15821e 0x1b22501c3bd103b 0x28443f94a17903a)) (q (w 0x286e40887f49433 0x19f250ec47b097d 0x163c2534a1f89be 0x27841df458f8cea) (w 0x288e2df86789443 0xefa512c51b0949 0x6240904a278f2e 0x1ea2514c32b065e))))) (q (q (q (q (w 0x1e420d871b101a 0x1ddc40f872c9457 0x28b6264867a8eef 0x2772517c9d90ea9) (w 0x16fc33b4a3186f2 0x28d650b83b69467 0x266c29d86970dad 0x1a0251bc9a3135e)) (q (w 0x1b944cb4a3989ce 0x172c3404a3b931e 0x249c4218016947b 0x1f7e40487de924f) (w 0x11fc05d4a3f8eca 0x290606e80168177 0x290e42889730119 0x1a02522c6ed0d01))) (q (q (w 0x29262708a478dd6 0x1a024abc957002d 0x278c39f46818ba2 0x29362e882629497) (w 0x50a3afc80d0ebd 0x1e42527c4dd01ba 0x172c33e4a51937a 0x278e4f187dc94a7)) (q (w 0x1d963b788090ec9 0x1cda3b1c8130ec5 0xfe42d74737901a 0x295e2738a5294ab) (w 0x129a52cc4730925 0x290633085731482 0x232a52dc4e70cf9 0x111c1f84a5d8b8a)))) (q (q (q (w 0x19f2223c4130822 0x29862738a5f8ba2 0x161a531c4e70285 0x28fe3018287147e) (w 0x1fd43eec8130fb9 0x299e16a808c94cb 0x1d0a3b3c7fb0ecd 0x139c52247438e16)) (q (w 0x117422f8412948b 0x29a638387708827 0x2062535c1830119 0xe7c1984a6d8fae) (w 0x273c2c24a6f846e 0xf4c2084a718616 0xf9c2ca4a7387a2 0x29de376867894eb))) (q (q (w 0x174453cc4db0cf9 0x29f63fd881694f7 0x1aca53fc557036d 0x180c3584a818d16) (w 0xfe425f4a838d0a 0x2a1e3518342950b 0x1b02544c3790769 0x13945234a8b8d2e)) (q (w 0x2a362708884948f 0x112e226844b0d81 0x6ca547c3ab0659 0x6162ac8563030a) (w 0x2a462f584fb0d81 0xefc549ca51061d 0x1cfe409873e952b 0x164254bc60f0b25)))))) (q (q (q (q (q (w 0x1dc41874a998ade 0x2a6e2c287e10e0e 0x220a54eca51077d 0x1314268849308e6) (w 0x2a8652883bc953f 0x124a551c6e10ced 0x8dc0464aa593f6 0x2aa6508880e954f)) (q (w 0x11ac2b14aab8d96 0x2ab6270867c88d7 0x2ac64428aaf8ba2 0xcb2559c5d11471) (w 0xe3c4a74ab5874e 0x2ae629d86da956f 0x82c18b4abb8dc6 0x1c263848740957b))) (q (q (w 0x1d0617483790679 0xa1a3d4c7a90835 0xf9c2c84abf8bd6 0x2b0e32886b29583) (w 0x2b16336838f0641 0x1ef20c0c18114fd 0x29fe40a87bd9012 0xde435989e10775)) (q (w 0xa941324ac78d16 0x273c18342a5855e 0x1944565c5851593 0x1a4419d4acd8c9a) (w 0x1b3c32286cc959f 0x1b3e23984b08d9b 0x6d60da807d0371 0xe1431285bb1375)))) (q (q (q (w 0x19842d741b98cda 0x2052568c3f9150a 0x27a43584ad39012 0x1ac256ac2e3061a) (w 0x17241fd4ad78d0a 0x2b6e2b3858295b3 0x106a56ec2e3060d 0x129a3d3c6f50f4e)) (q (w 0x15c42c84adf81da 0x2b8e2f2866695c3 0x1e02572c9d9101d 0xe141db49fd93fa) (w 0x2ba60c783b895cf 0x2bae10683ef0b29 0x15bc1f385c10b29 0x1bcc405872895db))) (q (q (w 0x98a06bc00301ae 0x2bbe2e68729841a 0x1e1e38f87f10f0d 0x11a2578c0790736) (w 0x1e438c86f50f66 0x27412a829d0deb 0x85c004821e95e7 0x87e40f87c4842f)) (q (w 0x12aa3e2c0cf061d 0x2bde28c8af589b2 0xd0c23e818702a9 0x192c51a41558cce) (w 0x8ac12a4a358ca2 0x19343584af98b72 0xec1914afb8b06 0x27841db4afd8072))))) (q (q (q (q (w 0x1a2c1bc86b115ff 0x239c2e388b09603 0x161c2b381f103d6 0x1ac2581c5b50b02) (w 0x1a2c1c7866d1556 0xb1c2ff8b009557 0x19c4115831e960b 0x2c262e28ad0960f)) (q (w 0x15bc1fc85c10b5d 0x2c3608b832e9617 0x160a4fac1a513e9 0x20543f086b50c9a) (w 0x1dbc3b887050e0e 0x2c3e4eb87308e0b 0x3fc1bb8133076a 0x1652588c32f0656))) (q (q (w 0x1f5c3994b1387d6 0xa9c0e6827c962b 0x106c37e87ac84fb 0x96a3d6c7cb0dfb) (w 0x8d419541e583ca 0x2c660678492962f 0xcb258dc5c30b25 0x1bac4d44b1d822e)) (q (w 0x2c86272867a963f 0x28f2591c5cb0b25 0xddc1954b2589c2 0x2ca62e68678964f) (w 0x19ea595c6eb1641 0x13844d44b2d89ce 0x134433d4b2f8cf6 0x2cce34b8b2e9663)))) (q (q (q (w 0x2cd62c286530925 0x2cde2b385fb0b05 0x19f259cc5671365 0x2c7c5994b3b89aa) (w 0x88412a4b338d2e 0x171459c8582967b 0x45c25f4b398b6a 0x2d063ee8756967f)) (q (w 0xee23ddc9ff0f75 0x1eac20d49ff8332 0x275e4eb87589687 0x96a3acc8090eb1) (w 0x172c2c84b4593ae 0x2d1e32d860d07ca 0x19ea5a4c23b0655 0x19ea5a5c4e7163e))) (q (q (w 0x1c1c3ad4b4d8dd6 0x2d3e270867a8e0f 0x2c1a5a8c5c50ced 0x26fa5a9c7930ef6) (w 0x1c3638686730216 0x16824dfc9cf0619 0x1db409c4b558ace 0x2d6626d84a296af)) (q (w 0x19ea38dc71b00f1 0x1c2c39a4b5b89b2 0x1cc640487308e17 0x1cca39ac5f70d61) (w 0x29f43f0473394da 0x26ba536c6af0fc3 0x19cc1904a7d8bee 0x8d45144b5d8216))))))) (q (q (q (q (q (q (w 0x1ac450d864296bf 0x29f62e68a7c96c3 0x19ea5b1c22104b1 0x29fc2484b65899a) (w 0x1d6a5b4c6b516cf 0x195c248475b94d2 0x7ac170830a94d3 0x41c08189d296d7)) (q (w 0x2dbe170830696db 0x19fa5b8c64f0921 0x276c5ae4b7389c2 0x2dd61bc82e9076a) (w 0x139c2e880610821 0x2de63f0858296ef 0x2dee32886550d6a 0x2df618b8665094d))) (q (q (w 0xcbc19682ad14d5 0x2bd628d8af494d7 0xc225bfc2e10645 0x160a5c0c1390eda) (w 0x159c2dc8af91682 0x7ac2de825a9707 0x2e1e378867a970b 0x2d745c4c9db0771)) (q (w 0x1ebe3d7841a9717 0xc244fdc9fb0921 0x1d563f38754971b 0x2e3e4d086731241) (w 0x2e464d986711241 0x12fc26084810a8d 0x174403084148a8f 0x201c3884b9389ce)))) (q (q (q (w 0x3fc1f984b28e23 0x1e76403879c972b 0x1bce40586f30005 0xc325cbc6850d95) (w 0x17c1324b9985c6 0x2e762f382789737 0x2e7e07f852f0979 0x1dbe3b78ad30d65)) (q (w 0xc22569c8430119 0x164394476f8ede 0x2e862b785aa8e53 0x8e611c862f0b59) (w 0x512259c4730965 0xeac046462f822e 0x8ec3184ba38752 0x118c32f85e50656))) (q (q (w 0x299a2f2c6dd0db6 0xb844f94a6785b6 0x10c02285b0974b 0x7c40f188c8974f) (w 0xe841cf808c9753 0xcac0898aa6873f 0x117c2d84aa7865a 0x11cc2484bab88c6)) (q (w 0x2ebe1ec8598975b 0x2ec6185875b04a9 0x2c1a1f8c3d107e1 0x7ac4724bb385c2) (w 0x1c7e3f8871e976b 0xe5c3c3c78700f1 0xc7a1cbc2bb059e 0x1a1435947f18442))))) (q (q (q (q (w 0x118422e8560976f 0x45429e84c09773 0x1dbe069876e822b 0x16625ddc62b0db1) (w 0x202c3a24bbd840e 0x28aa3a2c0790e32 0x221a5dfc5330a62 0x51a5e0c86d03d6)) (q (w 0x24ac5694bc380c2 0x104021832895a7 0x2b4c04682fb0653 0x2f1608b84c095a7) (w 0xc225e3cb670d65 0x4741964a6994d2 0x2f2629784ba823b 0x1ce25e5c8150d65))) (q (q (w 0x1be60a780030df2 0x1c8a39cc14f067d 0xb640464723903e 0x2f3e32a8582979b) (w 0x1e025e8c57303a5 0x1e643c24781903e 0x1eac40387d88f0b 0x25ea20dc41b0ada)) (q (w 0x204c410456d8ab6 0x14c12f47ab8f06 0x1bde37b80028fb3 0x5fc16787870729) (w 0x18f415d86c70c7a 0x7a437d43958d92 0x1b7a3c3c2e705ca 0x141c3b74bd38d46)))) (q (q (q (w 0x1c7e38f80788edf 0x2f56239810b0961 0x15725ebc3f90b55 0x168a374c6e90a76) (w 0x2325ecc6250ace 0x11742b64bdb88da 0xaac5ce456d88c2 0xfee1e983fa973b)) (q (w 0x15222a2c4610a89 0xf5c2bd454988c2 0x18ce23186328af7 0x922242c3d50909) (w 0x10c12242498086 0x18c62318630848b 0x47a123c043048d 0x104090411f8082))) (q (q (w 0x11be22e846e8243 0x2f4a031c03f00c5 0xe40864bd3874e 0x11a622a8468821b) (w 0xfda1fac03d07e9 0xdc02643f7807a 0xf7e1e483de809b 0x14d229bc4590a6d)) (q (w 0xf241f0453588b2 0x8c601d823087c3 0x8ca117c03b045d 0xba456242338076) (w 0x2960528180958b 0x2c220c0c3d315b1 0x131c5ea4ad989a2 0x13e01b804e9613)))))) (q (q (q (q (q (w 0x2902223ca73088d 0x139c54f4a4187ae 0x2a7e01c8b6c94e7 0x2bca1cbc2cd072d) (w 0x1b8458f4af388aa 0x2f562ef863296db 0x1c040014bdd8da6 0xe37f80028e03)) (q (w 0x1e237fc71d00f1 0x1c8403c47198e32 0x1c7639380b080f3 0x70a058c7250161) (w 0x1d240e147218e8e 0x11163d884448387 0x19622eec7ef0bb9 0x201432c47259002))) (q (q (w 0x196640186588e4f 0x1772058c81f0161 0x1fec3f645dd903e 0x1d263fd87f88e8f) (w 0x111238ec7d70e39 0x204c3c144458fae 0x1c8640987208f07 0x1c920e1c8090385)) (q (w 0x1e643b447259012 0x1d763cc875c8ed3 0x1c5238cc80b0e31 0x203437b4715901a) (w 0x1e6640687a88def 0x1d423d1c8070f45 0x1f4c3e84751900e 0xe3e980028f53)))) (q (q (q (w 0x1c5a03cc7d300f1 0x1e3439e47178f1a 0x1e2e3c6878a8e7b 0x5a380c78d0e01) (w 0xf4400b43d787ae 0x107e20f801687a3 0x5a1eac3d5002d 0x10a400b43d387a6)) (q (w 0x1e364a980168853 0x5a3d8c8db002d 0x25bc00b47d1917a 0x1f5e4b180168fa7) (w 0x5a3f6c89d002d 0x256c00b47ef92ce 0x1fee47a80168ff3 0x5a400c93d002d))) (q (q (w 0x21ec00b4803921e 0x201e4b58016900b 0x10ba00bc95f002d 0x2c21740138026) (w 0x5600a842e8017 0xfd2217c849085d 0xf2c1fb43f58796 0xfd622b83f487ef)) (q (w 0x1e321fbc45707ed 0x117c1fd478d909a 0x20261588bdc87f7 0x10ba1e9c04507a5) (w 0x117c0c0442f909a 0x1ec641b87b08303 0x1f4a3e8c8330fa1 0x21743eb47d390d2))))) (q (q (q (q (w 0x1fb641787ec8faf 0x1fe23f7c8610fdd 0x21444ab47f990aa 0x1fee41d87fa9017) (w 0x200a400c8471001 0x20ac4024803907e 0x201e4328806900b 0x2c2200bc859002d)) (q (w 0xba4518480d8ce6 0x207e3458ad49027 0x7da41dc17315e5 0x1bec3a58b430c02) (w 0xbc03941f78de6 0x1ce009880a805f 0xc823a5c2e1063d 0x1974253484985c2))) (q (q (w 0x14243438b4290a3 0x21ee35b86b10a02 0x2a244ec5f71191 0xb9c37d40a980a6) (w 0xe9c54348bd85ca 0x15c433348db85f6 0x13e635384f891eb 0x212418489bd0ef1)) (q (w 0x15d42f4490f85c2 0x17bc515493d8c56 0x215c4e94953857a 0x12924abc95d12f2) (w 0x18ac2d5495b8cba 0xc7c322833a8c57 0xba4113826b12bf 0x259e336831e92c7)))) (q (q (q (w 0x16bc3708221132e 0x15dc2e283f90cee 0x2dd44ec8993131a 0x66415f878f13ba) (w 0xd744a1837913fe 0x228c44082e91016 0x1b84562899692d7 0x1714542867701fe)) (q (w 0x27644c9898d0906 0xafc3c789dd16ea 0xba41bc89ff0332 0x28c62c6821892df) (w 0x25bc543c35d1285 0x228c461888112d6 0x88456c496b91be 0x2b1418f896f81fe))) (q (q (w 0x13444c64ad58cda 0x2bce0cc82bf16ea 0x228c46f896b150e 0x22044618995122a) (w 0x190a4b5c92d11f6 0x16d44438a878bf6 0x158c33b8a3308ca 0x191c3904a338dd6)) (q (w 0x88c0eb826f063e 0x2c2658781388e43 0x1a4c24885050f5d 0xce419d84f10c9e) (w 0xba43808a9f04d6 0x2a7a19cc1030192 0x19dc2e2898112ca 0x41c08189570dd6)))))))) (q (q (q (q (q (q (q (w 0xc7c32381c289e3 0x13c411181d704de 0x2764174881312c6 0x124099878f0f02) (w 0x1e4c39881390096 0x66406482bf077e 0x17145b686768387 0x277418f89350cda)) (q (w 0x17cc14144f18332 0xf845a181e704da 0x1244249850509fe 0x89c3cd84f10cae) (w 0x32454f86fb0de6 0x24a44928103057e 0xbac11184f084db 0x1e3c4ec81c304da))) (q (q (w 0xdc3c889c90ec6 0x4cc09c804b0092 0xafc1df87930e62 0x1c82136c0c90332) (w 0x261449b833905d2 0x1e044ec826d12d2 0x4cc3c889c90f1e 0x4e40258049006e)) (q (w 0xafc1df87930e62 0x952136c1990192 0x1b840eb86770b6a 0x24944948939153e) (w 0xe141c0831b126e 0x1243ac826d06f2 0x1cc409981390096 0x66415f83bf0f26)))) (q (q (q (w 0x2f542c941d78192 0x71411f86e10b56 0x198424183d5088e 0x2a141fc8ad90cee) (w 0x239c02380ff0b8a 0x2c1c09c813311c2 0x1e4c4ec873116ba 0xba41bc89ff0f1e)) (q (w 0x6640eb88e911aa 0x28cc442423f8192 0x27643a48b071112 0xde41db878f0f2a) (w 0x21d415f826d85d2 0x8fc437888b0637 0x16d454388c8847f 0x231c3758677147a))) (q (q (w 0x232204cc2c50132 0x19dc51e85b5166a 0x7400f88c70dd6 0x9bc116895e89e3) (w 0x2642788339009e 0x1d240998139020e 0x1e044e487dd0e62 0x1e443c9879513b2)) (q (w 0x27fc06481990f1e 0x21b446682e906f2 0x22dc45f88311176 0x22ba04cc23f1162) (w 0x171433b86e115aa 0x2d7458388a51156 0xde41db878f13b2 0x223c45682bf05d2))))) (q (q (q (q (w 0x264448889710d6 0x96c0f389aa8133 0x8b62da85c50b96 0x26a4568866d0fe1) (w 0x1bac3708999134a 0x3fc094822d0cee 0x26ac2f58582847f 0x19dc51e86c10b8a)) (q (w 0x52c0a489570dd6 0x12c129824f067a 0x191432382230092 0xc8418e81311666) (w 0xba4064823f158a 0x26d211fc4c712c6 0x19dc129c6e515aa 0x267c4d389b10b8a))) (q (q (w 0x204c17484c7047e 0x1e3c3c089d906f2 0x1d6439887910fba 0xafc0cc83bf0f26) (w 0x24d40f38af8847f 0x19dc51e85c51266 0x8fc49b89310dd6 0x6641df87930eb2)) (q (w 0x9b443a44f1857e 0x9b615f84f11116 0x2c1c33b85c511cd 0x238c4ec86eb09e3) (w 0xba41bc89ff0f1e 0x9b447488d510de 0x17ec163864284db 0x158c2da88c908ca)))) (q (q (q (w 0x1d243758677147a 0xde44ff8795118e 0x22c445b886d119a 0x171445544ff84da) (w 0x276433b8b070a0b 0xedc453878f0dd6 0x22b415f82e906f2 0x13fc4488897111e)) (q (w 0x79c59b40998132 0x171448d891d09ff 0x1c8633b8a3d0b6a 0x1c843f8c6eb1231) (w 0x6641df87910fba 0x22d44398895057e 0x25ac04c88d3123e 0x204e16186428133))) (q (q (w 0x16d412c822b0459 0x24960f38b82845b 0x2a7a4afc1e715b5 0xc7c4b189dd8446) (w 0x12417489d90f02 0x1bac4a34a858096 0x1bbc4d34a878dda 0x2a1c59ac94d15a3)) (q (w 0x1be204cc0990cf6 0xcf4365826f09de 0xba43368691159e 0x4cc08589988df3) (w 0x6641df87930e62 0x134445382bf0192 0x23fa59bc4c509c2 0x1b6a5b6c94706ba)))))) (q (q (q (q (q (w 0x2d7440683770a5e 0x24dc1ae88ee97ab 0x13845b64bdd9246 0x2f7e27089a696db) (w 0x89c4ee4b6d96da 0x25ac59b8b6c93bb 0x24625f0c099151a 0x2645f08be389c2)) (q (w 0x2f9627088e297c3 0x23125f0c09917c2 0x1e3c4ec8b5d09a2 0x21b4174837913fe) (w 0x2f9c1ae88b897cf 0x22dc45a888f119a 0x26604c8be11166 0x259a039c01500e5))) (q (q (w 0x25744bc89a913ba 0x4e409980490096 0x2b544d449dd8192 0x1bac3708999134a) (w 0x1e3c4ec8b5d160e 0x2b561bc89ff05d2 0x267c4d88253134d 0x2c1c33d8ad504a7)) (q (w 0x27fc3c789d916ba 0x1fb25f0c37905d2 0x22b25f3c0150026 0x2f865f0889306ce) (w 0x2fa600a8013124d 0x23ba5f5c6eb1261 0x2f8449b8bed86ce 0x2fbe375888497c3)))) (q (q (q (w 0x2fc6445836710e1 0x1bac4c74be197c2 0x2fd626888fc97e7 0x1e3c4ec8b5d06ce) (w 0x2fde1bc82e913fe 0x2fde5fb83671125 0x1e4c4ec873113b9 0xba40cc89ff0f1e)) (q (w 0x2fdc5f649dd86f2 0x2fde268899e97db 0xee43c789d916ba 0x24dc0cc82e906f2) (w 0x2f845f88bed115a 0x2cdc11f81c297c3 0x210c417882b06f2 0xc644b58099106e))) (q (q (w 0x70e15f83b68133 0xedc19e87830f21 0x2d0412d482b857e 0x20de0e188e2905f) (w 0x53c39b87cd0a69 0x564415884389de 0x2b64473496b8d22 0x41c110896b11c2)) (q (w 0xc7c36580ff0206 0x2d743368691158a 0x26a41bc82e9160e 0x20dc3c789d91422) (w 0x1bac370893106f2 0xc6c4374bed8cf6 0x543d8431b97da 0x41c4b54bed8026))))) (q (q (q (q (w 0x1a4456286cb0206 0xde41748b5d0cda 0x27645ae8bf492d7 0xda446881c30f1e) (w 0xc6e1bc82e90636 0xc6c5f8c36910e1 0x2fd61b488ee8637 0x1be204cc0990636)) (q (w 0x2594542431b9136 0xafc33b85c5045a 0x276458387930eb2 0xde417481c30f1e) (w 0x8b459b8af2845b 0x40c083845b0636 0x1a445628afd0d92 0x1e044ec82e90cda))) (q (q (w 0xde40e1878f1422 0x1be62328642845b 0x2a162da85eb0ac6 0x2a145fcc5c51349) (w 0x1e543a482bf0cee 0x70c3c789d9160e 0x2ccc360837905d2 0x2bcc451422d845a)) (q (w 0x13c2116c22d166e 0x27fc5f2878f13b2 0xde4174822d1122 0x2c1c5a88888845b) (w 0x2a340e1878f13b2 0x26400c822d10de 0xc6a116c37905d2 0x2bf4081810715aa)))) (q (q (q (w 0x28443c0866d158a 0x1bac41b878f13b2 0x22ba18dc37905d2 0xc6e370831b15aa) (w 0x237c4ee8be504d9 0x1b84375831b1122 0x6411686eb110a 0x9b40eb40998132)) (q (w 0x23544968875166e 0x23f204cc099112e 0x27645ae83691662 0xde417481c30f1e) (w 0x28444ec896a845b 0x9b61bc81c30f1e 0x1b841368369120d 0xda4468422d845a))) (q (q (w 0x2645fa8bf1045a 0x9ca116cbe10133 0x2692136c0030ec2 0x8b218dc99915b2) (w 0x94a04cc09906d6 0x1e3c4ec8b5d160e 0x222c1b288ad13fe 0x2f7c33d837905d2)) (q (w 0x94e2688676845b 0x41c42144f18b8a 0x2b1441586cb0206 0x1b944da866d0d22) (w 0x27645ae8a11134e 0xde417481c30f1e 0x20ae37289a68ec3 0x1d845a84837936a))))))) (q (q (q (q (q (q (w 0x1e3c4ec8b071362 0x222c1bc82e90386 0x2d744cf84d102b2 0xba40e1878f13b2) (w 0x75a3b0c88b06f2 0x1d844568b37047e 0x24dc482822d11d2 0x26604c89951116)) (q (w 0x1e440ebc2cd076d 0x34c184822d937a 0xb84440836b10d6 0xde4116423f86f2) (w 0x210e06783088ec3 0x210c45180c70611 0xb8411f836b0ec2 0x1e444de89f2847f))) (q (q (w 0x237a4b5c86f0386 0x25ac3b0884313e6 0x8fe1708379047e 0xefc1c28383072d) (w 0x26f40cc87910772 0xb841b58843112e 0x24ba1cbc9291082 0x1b6c55c852f101a)) (q (w 0xddc1c289391666 0x87c3c883b71262 0x210c15f876b137a 0x21d45f5839711aa) (w 0x8fe170823f125a 0x279a1cbc4cd0cfd 0x24dc0678379045a 0x26411f89951116)))) (q (q (q (w 0xb0c2708a328133 0x2c1c4448749110a 0x27cc3b589d90ee2 0x21c41b0886f05d2) (w 0x1e6c1f08a72845b 0x16d42de87190cee 0x18f4032806900ce 0x21ac06982c3050e)) (q (w 0x1b641b185eb0c3e 0xe2c4468b330d82 0x8b41bb838f071a 0x1dc43e087670e92) (w 0x20a417489f30ee6 0x21c40f1888110fa 0xd74376836110de 0x2824364422d90ee))) (q (q (w 0x19b41138629063e 0x25144b7894a844f 0x4c0058800847f 0x2db433d4761802a) (w 0x2c3fd4929950e 0x253a4b5c0150026 0x25124eec6ed0dc2 0x27645ae8a3389a2)) (q (w 0x250c33d88430ed6 0x2fb2539ca8705d2 0x18d41434ad58016 0x12c03281e304b6) (w 0x1c7c0a782730582 0x1f343e787370ebe 0x2b3c19e84ef0a6a 0x1c1c3c082270c46))))) (q (q (q (q (w 0x2bf45ae87710ece 0x2b1408381030d92 0x11644ec874b0446 0x210c3b58a110d96) (w 0x88e348866d05d2 0xc141b180c71145 0x25bc4c94227937a 0x2c1c562874b131a)) (q (w 0x78c113877916ba 0x19b4111836111be 0x1334374422385d2 0x23ac47088e30dd3) (w 0x1ba4452496f96ba 0x19da374c8a7115e 0x2b662708a85950a 0x2bce0a4814b12ae))) (q (q (w 0x13344ac89750671 0x41c4ab8a85098a 0x19144878afd0206 0x1940338af3067a) (w 0xa1c141826f0dd2 0x1f0406785eb0586 0x1dc43a487670ee6 0x1e044b181e316ba)) (q (w 0xba4421876b13b2 0x1ba626889988673 0xb061608065050d 0x1dac4ec833912dd) (w 0xd8c1b082e91086 0xcf219ccb330d82 0x2a7c424864513aa 0xa0c032806704de)))) (q (q (q (w 0x1d9c3b58781050e 0xba406383050ee2 0x1dac3c089630586 0x31c11383050ef2) (w 0x25c446f88a303c6 0x17ac19c884f12aa 0x2ccc360836106c6 0xba45438a730446)) (q (w 0x14bc4068a328447 0x89e4a786db0cf6 0x20344708ab911c5 0xce647586db0a5e) (w 0x18f445285b504a5 0x1b64297861f101a 0x2c24b1c8af0db6 0x274a4b7c4770206))) (q (q (w 0x13344ac897510a6 0x58409949d5950a 0x131c239810b0922 0x25bc4ab89d502c3) (w 0x9bc4b1806500ce 0xb0c1438283066e 0xe341c7837705d2 0x258e10f85eb0716)) (q (w 0xc8c09a8251050d 0x19cc263810b02c2 0xce40f1896282c3 0x1d24113836106c6) (w 0x87c58a87c10ece 0x210c3b587730ee2 0x1b041bb82e9019e 0x89e1c789dd1666)))))) (q (q (q (q (q (w 0x1bec54f84790161 0xcdc13782710f5e 0xa1c141806900ce 0xe2c38186ff05d2) (w 0x1d9c16082c3071a 0x31c182876b0ee2 0x237c1b181e31146 0x25544b8894306c2)) (q (w 0x1b042f58227109e 0x88c1c789dd1666 0xba404c822d1252 0x158c2da86f88163) (w 0x58449784cd0cee 0x2c9449941618586 0x2fa20b0c1610bf6 0x58449842238016))) (q (q (w 0xd8446a8363112e 0x1f043b387490dda 0x1dcc3b889d9162a 0x33c0f1830b0ed6) (w 0xd845ee88d505c2 0x2c4491892d10ea 0x134433e40b18132 0x89e5a789a682c3)) (q (w 0x28f2116c1cb0ccd 0x1e8c1fb425189a2 0x2cd411343058dfe 0x1b2204cc0990162) (w 0x19f2058c6690c4a 0xce626883378b8a 0xe2e5f78a8d0cf5 0x11e62b785bf152d)))) (q (q (q (w 0x1be61db881d0161 0x18f240ec69106fe 0x172c33c49298c3e 0x258e1b388e2925b) (w 0x25be47f89a303ce 0x2c24eac5cb02c1 0x26944d48a338d22 0x1bac1db878f1422)) (q (w 0x26a2539c2cd0dc2 0x1bac5398a8586fe 0x2407d4a738dc2 0xce453940098022) (w 0x2a5e37588fe951b 0x124c33580c91149 0xff42d5861f0d92 0x199c2c8847107b2))) (q (q (w 0x15bc35c86bd06d2 0x27244d48691098a 0xedc3c787911422 0x1bac2df867d05e6) (w 0x2c4a1feca970dc2 0x199c05b83d50426 0xcac59988690482 0xff41bb837f141e)) (q (w 0xbcc370856f0b7e 0xd9c10c43fd952e 0x1c00880b3062e 0x9541108a29065e) (w 0x21544cd84718b7a 0x2e542d846b985e6 0x16f412a8221065e 0x19ac36489a30c3e))))) (q (q (q (q (w 0x11c44d74a9f8d22 0x1ae42398a9f10d2 0x1e4c10f8a110eb2 0x131417983b70f1e) (w 0x1b8437585c50cfa 0xff454282cd152e 0xb3454686e10dd6 0x15bc2df859287fb)) (q (w 0x75435e896f08e3 0x91a1fec6eb07fa 0xff453946b9855a 0x18f21fec38b0fe2) (w 0xff454347f194ca 0x71412343fd8132 0x1cb2434c32f055a 0xff4498496f843e))) (q (q (w 0x4c40143fd8dd6 0x299648980150016 0xefc3c887dd0e41 0x234c44a8be30332) (w 0xb34476836706d2 0x29ce0cc88a68e43 0x624546c0b30241 0x18c254bc32b065e)) (q (w 0x1b642d382af0bbe 0xcac59988af0d82 0xefc1bb837f0332 0x13845fc4a9f876e) (w 0x19e433d82cd103a 0x2c4e0f3858295e7 0x2244455895f1151 0x91c004831692bf)))) (q (q (q (w 0xcb412a82ad03aa 0x4cc58880ff0442 0x17142e5895f0192 0x16d426282f314e6) (w 0x2ccc36085eb09c2 0x1f74398875915e6 0x19e454f87910f26 0xbcc1b383690cf6)) (q (w 0x23e44b54009859a 0x1124270856292d7 0x1b6c2ef853912d6 0x2ccc47f86d90d82) (w 0xedc1bb837f120e 0x19ac3654a9f859a 0x1b043418b3306fe 0x119429786430bd6))) (q (q (w 0x19dc2b1855d0b6a 0x1834303896a95e7 0x23fc2708af2966f 0x1e3c3ca8a110e92) (w 0x2cc400488fd153e 0x261c582cd0e42 0x19ec390c4e11261 0x13844a340098012)) (q (w 0xd74579c67b153f 0x138447f40098012 0xff404c80090cf6 0x159c2dc85828013) (w 0x1e4454283b68133 0x1bfa1fec9e7137a 0x2a52542c3870712 0x2e5646a8b6d83c6))))))))) (q (q (q (q (q (q (q (q (w 0x33c16683fd1261 0xff654386e10dd6 0x279a5eeca510771 0x196c3874bdf953a) (w 0x2e5430786c1152a 0x10f4035470f97be 0x2662011cb190046 0x131c0114ad995b2)) (q (w 0x1c6c0f182870e2a 0x138442b897911c6 0x8e56c84730cee 0x1b042f5860f04a2) (w 0xedc1bf837b1666 0x1f043b387490f22 0x279c3b98771137a 0x24c25cac2cd019e))) (q (q (w 0x6645ca8b7396e6 0x33c3878195033a 0x2a52387c2cd07fa 0x2f7c4998b9583d6) (w 0x16f449486d897c3 0x8a494c8a9115e 0x17ac494836b04a6 0xdfc1bd8b330d82)) (q (w 0x1d243c883b706ee 0x1dc44de87c10ece 0xb3406789e70ee6 0x6540ce819916e6) (w 0xff4067870f17c2 0x7ac59c4023859a 0x94e2568a370db2 0x1c3e01c80370269)))) (q (q (q (w 0x10cc23487b30e32 0x2b6426384731632 0x18f422a861f04a6 0x2ccc36085eb0c86) (w 0xedc1bb837f06f6 0x1f044e687490f22 0x1dcc3b889bd162a 0x16d416680cf13ce)) (q (w 0xedc21e883a84a7 0x1e441438b030c86 0x1c1c3b389cd0e92 0x1f142fd8771137a) (w 0x225c0f5836b11aa 0x66412988411266 0x172c5f08195033a 0x33c16680230b6a))) (q (q (w 0x78c5da402387fa 0x21060058be684a7 0x2f72494ca51076d 0x19da51bc9e706fe) (w 0x255a54fc361153e 0x119429784770abe 0x190436387230726 0x2ccc31286691466)) (q (w 0x160c2f586c10d06 0x252c2b38229044a 0x2e14024804b0b8a 0xb8c2da80cf1762) (w 0x252a112ca1103d6 0x16d42c185670b8a 0x1384235876095b3 0x17ac36086990d36))))) (q (q (q (q (w 0x1dc44e6894715b2 0x252417181eb1086 0x172c1b089411246 0x1d8254fc3fd153e) (w 0x40438e47619282 0x1bec38184770296 0x9ac1388b430f5e 0x40606782e304de)) (q (w 0x1c7611080ff0665 0x167c34a84750e4d 0x18f403481010b3a 0xec17182870506) (w 0x167e1fe892c8203 0x2582112c2251291 0x2694080859d0b06 0x190c31e895f08aa))) (q (q (w 0x268a080c8e304a6 0x138447181010bf6 0x8941b185c50cf6 0x96c025804904aa) (w 0x24d2080c2530b6a 0x17ec2c185c50ace 0x16d4080893311aa 0x1dd43b9876b0cf2)) (q (w 0x1d244e687670e0e 0x167c129830f0ee2 0x33c1fe8023153e 0x2f9433d41018716) (w 0xff454f81010586 0x2c62011c38b0046 0x1dd43e0830b0cae 0x4062c287e50fc6)))) (q (q (q (w 0x263a004c0230011 0x8e5f9867b09c2 0x27fa112c3391319 0x2c039438b86fe) (w 0xff6528830680e7 0x18f2004c0090045 0x8842d640239432 0x16762c182550aca)) (q (w 0x160a2cfc3db1455 0x1b1a393c5ed0ad2 0x8ca3f1c6250cd2 0xcdc4d848d58ea2) (w 0x279c1bf892892bf 0xb8c4214929859a 0x28662708b5093ff 0xcaa54fc339133d))) (q (q (w 0xcda56cc2f30782 0x2ce64d88b0389c2 0x2b444a686f1103a 0xb3459a4ad18d86) (w 0x95a41bc83715a2 0x20dc1134ad19682 0x231a004c009126e 0x231a41bc67b09c2)) (q (w 0x28ca41bc8370dd6 0x4c3e84b3586fe 0x1b2a5a0c00b002a 0x33c51b4b7386fe) (w 0x2d064608b40976b 0x2600488371199 0x1c9c2c383db0f31 0xe4431486c8906f)))))) (q (q (q (q (q (w 0xf3c3914bdd8d22 0x11643634be1879a 0x1d140d04be388b6 0x5cc0ba86ca8343) (w 0x124c21d83e097cb 0x1e6c37b84770922 0x12425f3c7190e36 0x4ca5f4c47509d2)) (q (w 0xeda0bec19502fa 0xee25f5c2b906f6 0x124a5f6c19506fa 0x14325f7c3cd0792) (w 0x124a5f8c6fd0f96 0x18f221dc4910876 0xa7415082550afe 0xf5c33344938576))) (q (q (w 0x10cc24b457f87aa 0x116c3204435886a 0x7412c4bf388aa 0x10ec5f84bf584aa) (w 0x8840ea825497f3 0x8ce0de823297f7 0x2ff6025819d0271 0x2d0a0edc1db0b05)) (q (w 0x3fc1964bff917a 0x12c0cb81389803 0x1ce4b98072832f 0x75a601c4650ab5) (w 0x4c4034c0586fe 0x301e4c380150016 0x1c9c41b85f90f31 0xe361c683208e4f)))) (q (q (q (w 0x16b238ec71d04b1 0x1764139483797f6 0x96c0de825884e7 0x1a5421d87ae97f7) (w 0x96a604c64f0d26 0x165a605c04903da 0xfd42d24c0d8ae6 0x303e0ce86fe8b4b)) (q (w 0x1682024c04903c9 0x120433341e58c42 0x304e16388b09823 0x28aa60ac19d17bd) (w 0x76a60bc70f17de 0x2bf441e41db8ad6 0x306617c880295fb 0x306e28185fd0d5d))) (q (q (w 0x229c06f80f1002d 0x142e3d6850a983b 0x1eb6453836511c5 0xb2c60fc19d077d) (w 0x215c4ae8a2a9843 0x30961c786c89847 0x140c0ca82a11455 0xefc1db86870d12)) (q (w 0x309e61086b10d6e 0xeda614c75f0e35 0xee215cc2b9070e 0xae451581950712) (w 0x195c23b87389857 0x20b444d8a2a8e73 0x2d0c2b586fa985b 0xba4083838c8ad7))))) (q (q (q (q (w 0x30be0b7833c871b 0x202a618c68b13ed 0xee2619c0f101be 0x2c4a617c37d185e) (w 0x30846154c358ad2 0xb34613863c9857 0x308e4bc8c22984f 0x28ca61bca210d65)) (q (w 0xba41c78b071412 0x30e62e289029413 0x59261dc6e70cf1 0x2eb20c8c1490322) (w 0xb345054c3d898e 0x30fe17983169417 0x2962620c6e51649 0x3c44014a59898e))) (q (q (w 0x1bbc5924c43912a 0x311e2e58aac988b 0x175c0a7873d0f5d 0x9122ebc33b067a) (w 0x16bc2d5873d855e 0x312e3018b129893 0x313635889e9060d 0x18ea627c5f703d6)) (q (w 0x1ac2628c6b11436 0x180c629c9cd102e 0x20546134c559896 0x26f44e187490f22) (w 0x17dc0f587c50ee2 0x286e50d863c984f 0x288435b4c5795ae 0x165433084a698b3)))) (q (q (q (w 0xbb437b4c5b87ce 0x17ec5c142ed85d6 0x274a5c1c1e70586 0xcba084c109020a) (w 0x17cc61a4c5d85e6 0x158c29f8bda8be7 0x174446645638aba 0x21a64348a0e97b7)) (q (w 0x160412786370b45 0x402127c5670b0a 0x884593410183d6 0x1b438a871a8c6f) (w 0x1b60b2816902ee 0x194c0bbcaa50615 0x4060f581010caa 0x8841bb82f30655))) (q (q (w 0x6e42d183bd123e 0x1cc44ec87e70f26 0x19a431282cd0e5a 0x168c3a387948e5b) (w 0xddc1108b27877a 0x30d61798a0f065e 0x19a41158385164d 0x93c1ec840c964f)) (q (w 0x168432083f308ca 0x1e543f387dd0e92 0x11c2b3878f0f22 0x30d407f81311416) (w 0x247c33480c90e5a 0xb342b38625164e 0x2e54482424f8332 0x172c4d889ad049e))))))) (q (q (q (q (q (q (w 0x26d40cc82cd0b8a 0x19d437786e5129a 0x269c06485b5044e 0xb841c28320844f) (w 0x89e1138bda849f 0x5de00e801f02ed 0x2c6233ac1f30615 0x26f44e4830b004e)) (q (w 0x32c0bb81390e5e 0xefc00e8b0882ef 0x1b62396c0cb152a 0x2802584c2ad055e) (w 0xd9446b4a018992 0x141c5b38c30964f 0xfbc1e84b678192 0x2f6e26d84a6972b))) (q (q (w 0x16ba5a2cb45077d 0xbdc5ca4c358ade 0x2df618b8b7d05f2 0x19ea4ebc9d704b1) (w 0x1afc33d4b958dc2 0x318626d867a98bf 0x1b62631c4db0955 0x1b8433c4c658dc2)) (q (w 0x2c1c4ed83bc98cf 0x2d661f38b5893b7 0x2d7a634c6970ccd 0x25bc0994c6b85ee) (w 0x2d4c57344b18962 0x2d3a636c2cd070a 0x1eec0994c6f8dd6 0x4023ddc1990922)))) (q (q (q (w 0x1c1c59e4101819e 0x2d6e3758b5a967b 0x243a492c2bf1249 0x1bac4ef4c71819e) (w 0x12bc4e487c698e7 0x31de239849118eb 0x24c263cc6ed1661 0x16d433c4c7b98de)) (q (w 0x31fe26d8b5098fb 0x18f24f6c2e113d9 0x29441844c818bf6 0xf84380879e9907) (w 0x32162e386788f3f 0x262643c5d10cf1 0xa64578409983d6 0x2b7e1f48ade9913))) (q (q (w 0x1292645c3e90945 0xb40a14c8d8a26 0x199a647c0ed094e 0x1a3c5154c918aea) (w 0x324e23d84a28d1f 0x32561c382bd0779 0x1a3a64bc473095d 0xb441df468d8d1a)) (q (w 0x1c64389806a8d1f 0x19940c6811c9933 0x63626084bf0a8e 0x315a2a3c6e70cf5) (w 0x1b9449c8c9b8c4a 0x327616685b5169e 0x327e56b838513c9 0x22f4650ca850771))))) (q (q (q (q (w 0xc3c18380cb025a 0x4b437d8ca09947 0x2f941dc412d817e 0x192c45e86ff150a) (w 0x7a40ec812d0612 0x1dd461082b91946 0x203c40d8a110f2e 0x190c0ce8468825b)) (q (w 0x17dc64e4be5877e 0x174449a8933116e 0x31ec49b8b030b96 0x3bc1088b7c9267) (w 0x2f662db8bd8926b 0x16dc334862516a9 0x199436a832c96ab 0x130608b8b3f0982))) (q (q (w 0x297a36ac4cd0cf9 0xac41d74c7b89a2 0x171c2d84c9d8da6 0x203c50880b09943) (w 0x160a652cad71947 0x81c1304ca78b6e 0x1e1c1844ca98b9a 0x188c5154787861e)) (q (w 0x1a1c3584cab8c52 0xaf44a98a2b195b 0x32b62f78cac995f 0x32c62dd86270c81) (w 0x754659c0bd061d 0x32d61f38aed0956 0x248c4998aad1261 0x952499c9310dde)))) (q (q (q (w 0x314a556c5bd03d6 0x2b360f58587159a 0x19ea65bc0bd028d 0x16f461349339266) (w 0x32e62f88b42984f 0x1acc421864f13f5 0x29a24fdc0cf1586 0x206c40a87750f7a)) (q (w 0x24ca4fdc0cf13f6 0x17fc35b47218e42 0x17dc0f58ada9267 0x22f405f830894d3) (w 0x2b6e38d86ff0dee 0xc3c18380cb1179 0x2d5e5ab830e9977 0x277a65ec38915b5))) (q (q (w 0xb3451a4cbf8dce 0x28d61c28c6d0c4a 0xc1a660c5bf0cf9 0x1aca661c31f049a) (w 0x173433e4cc58d12 0x33263728b20998f 0xeda665c8110ead 0x1e5c3ba877f1986)) (q (w 0xb846364cc385c2 0x2c4312802298db 0x333e27e8a2a999b 0x334606080cd0ded) (w 0x1b9433f4cd3826a 0x8e01186c899ab 0x160266ac4e119a9 0x11fc5124cd78aca)))))) (q (q (q (q (q (w 0xbdc17c8926944b 0x336628d89b8924f 0x336e1ec80470821 0x2d7208fc18b023d) (w 0x1b9433d4cdd8eee 0xb442fe895299bf 0x33863728c8692a7 0x33323f0c7e115ad)) (q (w 0x1b943404ce38b6e 0x17d43584ce5899a 0x132425245f58d0e 0x1b9c6434ce788f6) (w 0x2c2c39e8bd699d3 0x7ac2c3473d8ade 0x33ae0f086fa9617 0x1bdc676c0c30611))) (q (q (w 0x33be0f081f3117a 0x5460b484eb02a1 0x2a6a678c7510dfd 0x129425180bd07b2) (w 0x33ce08981449537 0x1ac428085091971 0x19441728ac30df6 0xc3c18380c301a2)) (q (w 0x14062808cc49973 0x132c50e4cc59686 0x43c5274a1d822e 0x33d60898330949f) (w 0xb6c16a839f011a 0xb6e2b4856a85ab 0x15a634385f10d61 0x7ac17380bf0615)))) (q (q (q (w 0x17c65b886ae8ad7 0x2c21783010afd 0x3042180c0150026 0x171c33e4c118d42) (w 0x2106450884099ef 0xebc1a88b030de1 0xcbc0c482a3190a 0x2286179823b0656)) (q (w 0x33e637083a706e5 0x6241d2805f0119 0x80c67c88a104ca 0x2b6419580b3187e) (w 0xcbc0208bab190a 0x32742e3823b05e6 0x228413284011942 0x30fc56c820319f2))) (q (q (w 0x171c33e8c850166 0xbcc195832f0312 0x296c514405f8476 0xbcc19780410b8e) (w 0x1b4c50348a18476 0x17c45084b91942 0x2eac179832f0656 0x171c33e8c850476)) (q (w 0x7ec1e985ae80bf 0x18ca106c56f041a 0x198c2ba832b0da6 0x81403e82dc8973) (w 0xbec1e183d3193a 0x2b8c31948a185fa 0x1b4c19780b70972 0x18ce17f832b0562))))) (q (q (q (q (w 0x2f32503c23b190a 0x98c132821d0546 0x32842d684010ade 0xcbc1958189140e) (w 0x1c006801105fe 0x171c33e823b1756 0x139c514421d80be 0x171c2d68ba70cc6)) (q (w 0x8ec25c42a38476 0x22845144a07990a 0x1004273826304ca 0xac450385af008a) (w 0x19f41518c850476 0x17ec40f48a18b8e 0x269c4d188ff018e 0x2bbc453888511c6))) (q (q (w 0x81403e82dd0dda 0x994152812103aa 0x10042738b0304c6 0xbec2d783d30e42) (w 0xcac198866305fa 0xce410e82a31142 0x171c642867d00be 0x284131405f8476)) (q (w 0x4410d40a184c2 0x12e42d8421d800e 0x15242ad42a38b5e 0x12e617e83d2854b) (w 0xc322a4c5071879 0x51240fc7df179e 0x154e2a981410052 0x228617e8241065d)))) (q (q (q (w 0xba45838ae50d65 0x14e435086da940f 0x61e0c3812095b3 0x2b8e2e8806104cd) (w 0x2662572c4c514bd 0x22144c78aef898e 0x159c2db85a2974f 0x2f3e40787e7179b)) (q (w 0x118436b4cf98c4a 0x13843784cfb88c6 0x33e63348cf899fb 0x17fc4694cff8d5e) (w 0x340e37886789a03 0x33f633e8cfd0cf1 0x2f62682cc1d187d 0x1a1467f4d078cd2))) (q (q (w 0x159c6534cff8bee 0x269a684c5f7194f 0x38c1e84d0b950e 0x3422686c4a50946) (w 0x17c2687c5f70fc2 0x237a2f8c7c1102a 0x2382688c943058e 0x26a2689c945058e)) (q (w 0x141c5e34d15955e 0x268a68cc0c91a2f 0xb741334d1b994e 0x347e2fb8c569a3b) (w 0x1a2c3904d218b6e 0x34961058a749a47 0x338e34285f719c5 0xcac3f382211799)))))))) (q (q (q (q (q (q (q (w 0x18f41bb87f31a4f 0x18942fb85b719c6 0x18946904d298cd2 0x2d605a81869a43) (w 0x103a0c3c5ff15ad 0x2c5a02cc05907d6 0x814133440f85fa 0x2d7a029c2d900a6)) (q (w 0xac1324b1785fa 0x314c6844b5f84c2 0x28416e4d2b8bee 0x2d446d40a184c2) (w 0xbe406f83169a5b 0x104021832e81bf 0x204427d86b69a5f 0x348e69186b09a63))) (q (q (w 0x34ce0fc820907a9 0x11fc6998665062d 0x34de0f8830c9a6b 0x34e602080430661) (w 0x17ec0f889bf194d 0x1b041b4852a937f 0x18c4211842d0bbe 0x1a5c36d86d70562)) (q (w 0x141c0648b688563 0xd3c691452b88e6 0x1a8c1d386d89a47 0xcbc0c4832a9a77) (w 0x120c08d84c28313 0x130e0088b168907 0x329a554caa91465 0x12ea58bc1f10bf6)))) (q (q (q (w 0x231269ec32b0cca 0xe941954d3f8672 0x28a26a0c2fb046e 0x27bc2ca4a299a5e) (w 0x30d24f7c5650ca6 0x173c5704c358b86 0x173c3944ae187ce 0x1f6610287d88e53)) (q (w 0xe761ce82fb0655 0x350e1ec80cf14b1 0x335a566c5f71599 0x335e20585ab07b2) (w 0x262c00a80130fa5 0x143c28b80149a8b 0x35260fe87d29a8f 0x281e3458379140d))) (q (q (w 0x243a5c4cb890e95 0x28c0314d4b86f2 0x3ac10483169a9b 0x1d6e3ad83069a9f) (w 0x172c4d74d5184aa 0x1eee28387ba9aa7 0xba41bc8cdd0265 0x16ec166825499bb)) (q (w 0x1ebc1fa81e484ab 0x73412341e58f4a 0x11dc38081e4839b 0x2c6a241e588ea) (w 0x1141fd43f59316 0x116022818087f7 0x249a017c44f005d 0x24ac111418185ea))))) (q (q (q (q (w 0x113e46e8ad48447 0x24f2315c5750c55 0x3d461947a58d3e 0x1662e78058924f) (w 0x2d923ecc2d90fb1 0x170439e493d8dca 0x2b5615d8cb08e7b 0x130a619c5cf1a49)) (q (w 0x170c10644c3801e 0x29ae6978a6a841b 0x31aa616c89f1859 0x16ec5344c6b8022) (w 0x158e5dc856294d3 0x4225dcc459177d 0x19c44dd41098072 0x116e22d8caa9377))) (q (q (w 0x1ce2249c5bd0925 0x2fbc5f347398c9e 0x2f9e1688cae977f 0x18721cacbe30729) (w 0x88a30bc6170846 0x1876351869f0d42 0x1ce25f7c00f18d5 0x3243dd473988ea)) (q (w 0x31ae33085908f77 0x93a0a9c15309f1 0x83c403424f8cda 0x1ddc19044f983fa) (w 0x67e3a2819e8eef 0x1d160f481d90df5 0x15fc21584290d51 0x74c15483ae8d53)))) (q (q (q (w 0x246a154c1890656 0x432655c9af070a 0x96a086c71f0e56 0xbdc60c472b8eba) (w 0x32be0f788bc9833 0x1242658c6250fe1 0x34445e4d25819e 0x204456183089a8b)) (q (w 0xe3c4b34ac3937a 0x2484372891892cf 0x253c37289469aab 0x219c37288569aaf) (w 0x356e32286b09ab3 0x27b26aec6e511d5 0x2a526afc3b714a2 0x161a6b0c0c70332))) (q (q (w 0x16dc4654d638bee 0x16ec4d54d659192 0x25226b2cd650b7a 0x240448d89ab18da) (w 0x359e058890298db 0x2d72308c6110029 0x18243084d6985c2 0x35ae16688c68c23)) (q (w 0x337a6b6c2cd1165 0x17141fd4cdf89b2 0x156a6b7c415081a 0x20242d64d718a36) (w 0x232a404c5c518fe 0x232446688cf1a1e 0x35ce3128d1e98ff 0x1e443ee881115f5)))))) (q (q (q (q (q (w 0x2a126bac5bd03ae 0x2e7c36548d591aa 0x2764508824f173f 0x1f8c1f98bc8849f) (w 0x2f263f38a1116aa 0x2cb26bbc4e50ab5 0x13ec5364d798de2 0x19543ef85829af7)) (q (w 0x19ac47e4d7d902a 0x1db63b681329aff 0x285e3428a1703ad 0x105627085c50829) (w 0x270c4e6881515f5 0x192c18e4d818ee2 0xf746b1431d864a 0x240a0f6c5bd03da))) (q (q (w 0x246a192c9ab03d6 0x28bc57c4d638bee 0x2be652889ca945f 0x4ca658ccb1194d) (w 0x17145eb4d8382f6 0x36163788c8497af 0x1fc20fdc1fb1425 0x1fc62fd8b170b6e)) (q (w 0x2b22509c6e1190d 0xb846c3cb1703e2 0x362e16387f09b13 0x2620fdc57303f5) (w 0x2b72564c1eb1592 0x36360f58099139e 0x2b5a6c7c0f10f19 0x364e5738d9193c2)))) (q (q (q (w 0x365615f81e30505 0x2dd26cbc7650505 0x187436f4b758332 0x4da6ccc37706f2) (w 0x11c66384c51802 0x117c2318ba0826f 0x88c5e9898a9743 0x1074231868b0d0a)) (q (w 0x366e212842708c2 0x9126cec2cb0775 0x118c2d58bab0aee 0x259a122c45f0116) (w 0x8ac18e496785d2 0x13438886fe9b3f 0x368e0f1830e9b43 0x36626d2c10f065d))) (q (q (w 0x3666230841d08c6 0x1b7467d86a30759 0x22c044846108c6 0x9126d3c98b19f7) (w 0x171433c42458b8a 0x2e862df8ba09b53 0x204436384e90d65 0x1a143f987f51422)) (q (w 0x104c1f580628d8f 0x2e844bf43eb8816 0x29fc35744139306 0x29fe5a7897a8fe7) (w 0x25ea6d5c5ff18ad 0x36be53f8dad8dde 0x36c62b285c50b55 0x262c6d9c6e512f5))))) (q (q (q (q (w 0x25fc2fb8d931b6b 0x36e6375897a9b6f 0xc641224dbb930e 0x36c462a42458496) (w 0x118c12289131b36 0x2e844bf85bd08be 0x335a122ca7f1b76 0x117423185c509ce)) (q (w 0x21fc5d0897f08be 0x20543cb87df1416 0x17dc34586b11036 0xd3442089871256) (w 0x91446e836506ce 0x10745d0897f0b7a 0x36bc4a08425084e 0x29fc6b98db4848b))) (q (q (w 0x16ec6d78941059a 0x262a66bc2451306 0x29fc4bd86e5103a 0x260c6d78941059a) (w 0xf526b9c92b048a 0x36c6100821308fe 0x137c52d8b7d0b1e 0x18f43128db48b1f)) (q (w 0x36fe3ca8dbd8e92 0x205a2c7c0ef0b1d 0x25cc28386b71b7a 0x36fc505887f0b1e) (w 0xd3442088dd0bfe 0x335c4bf8d73069e 0x21342128427083a 0x36bc4a082cd14fe)))) (q (q (q (w 0x91612289830b76 0x21361bf8a031465 0x91653f82451b75 0xc1a501cdb914fd) (w 0x17dc6c08cb91afa 0x212c22985bd03d6 0x2104501898712a2 0x23e420e8425084e)) (q (w 0xddc50b4cb9848a 0x2f4c4c5832b0c4a 0x1c8448982df0c96 0x2b745b783070442) (w 0x118c3ac89c304aa 0x25fc5d0898308c2 0x23e450189871972 0x13ec5db4cd7848a))) (q (q (w 0x25ec3728d771316 0x20541df8d73831e 0x358443f8cd70f26 0x261c53f845d08c2) (w 0x109421388411406 0x91447c82cd083a 0xefc6b9887e99af 0x11843c988151416)) (q (w 0x280c4c38a7f08ba 0x107421284271082 0x13945294d73859a 0x204445e8cc49aef) (w 0x282c06387910612 0x17bc2fe8d7710fe 0x1b0c31286f118ae 0x29fc4a8884b08a6))))))) (q (q (q (q (q (q (w 0x109c4208a03130e 0xb341d8841d084a 0x25fc5d089830b76 0x23e466b81e91972) (w 0x36d46b989c3048a 0x36b44a04a0394fe 0x2f12501ca7f1406 0x32e622f846109aa)) (q (w 0x7ac68785c51305 0x23e433e85cb12fe 0x331653f8dbb048a 0xb8c6278a5312fd) (w 0x2f4c4c3892b1b36 0x118c662898b0dc2 0x91447c8a7f08c2 0x27ec4b94cc589ce))) (q (q (w 0x1bac26c898719af 0x21fc53f84c512f6 0x35ce12288f9198a 0x11746b985cb07d5) (w 0x3314125845f0102 0x25fc2fb8dba8103 0x35c2040ca7f0102 0x27ec0c7897309b2)) (q (w 0x1abc1668c59025a 0x261c4c589411b36 0x25ec37586e50dde 0x114c22e84610102) (w 0x280c53f89511096 0x91447c8cc510fe 0x172c6a1840a8103 0x260c3f185310a16)))) (q (q (q (w 0x10fc2fb897f1742 0x27244088cad15ae 0xefc3c787911422 0x1174230855b031e) (w 0x5644a8845f08a6 0x1b944c584fb1406 0x261c3778941059a 0x23e453f897b0dd6)) (q (w 0x261c6cd84e1048a 0x21fc53f897b0dd6 0x2064bb8081198a 0x1c842ff835311b9) (w 0x16ec312881d18ae 0x309c4bf8ba11306 0x1bbc4c38941059a 0x36cc4c5897b0dd6))) (q (q (w 0x280465c897310fe 0x117c22984610102 0x23e453f89511096 0x104a040ca03048a) (w 0x25043428a35189e 0x1b9437789871316 0x244c1708a7f0dd6 0x25ec12288f90102)) (q (w 0x4b66a2830e8103 0x1ada122c5ff0d61 0x1ada1f5c5fd0a12 0x36641db44138bfa) (w 0xec46d98cfa8ab7 0x2806231846117a6 0x5c4501c1bd13a5 0xee4424874b0156))))) (q (q (q (q (w 0x944a8884b08a6 0x13ec66b887e94ff 0x157c26284e509b2 0x157e22e84610ac2) (w 0x272c14f82d114fd 0x1d2c3648ae716de 0x276450887970eea 0x19b4342880f1036)) (q (w 0x15b6270856c8ac3 0x25ec2b086b309f6 0x15860c7898b0d0a 0x13ec0c7856d12f5) (w 0x260c11d8ca08adb 0x2b5c4078a110162 0x204460845f08c6 0x170c5d54a7f8d0a))) (q (q (w 0x2c44c1823b1973 0x25fc5db880f1422 0x230453f85f70ada 0x244c4c586850102) (w 0x171c5d545618ac2 0x15b604088c10476 0x29fe47c8a010ac1 0x2eae41387970771)) (q (w 0x17dc1108cb912fd 0x244c3368c9f1712 0x2eac05889830ada 0x1a1404088c114fe) (w 0x29fe47c8a011316 0x2e2604085cd1181 0xec45c486ab19f9 0x2b5c693880e9713)))) (q (q (q (w 0x18945c4897f0bee 0x262c2b689830cd2 0xddc1c2891305f6 0x2806500898b14fe) (w 0xdfc59a85611755 0x280449588f91316 0x29fe2738cc68ac3 0x1b742af837715d1)) (q (w 0x1184231897b0dca 0x1ac440d87970ac2 0x2804495868b0bee 0x136c62d455f91f2) (w 0x25ec3728b2895d3 0x23042b0855f12fe 0x2e844c1455f8102 0x2b44e945618abe))) (q (q (w 0xb4415e802503c2 0x272c5b78c2f067a 0x212c22983791602 0x203c3c082e312a2) (w 0x1ac440d87750f2e 0x1a2c2b0897f0bee 0x114e47c8a011256 0x260c229856d1225)) (q (w 0x33544bd44538abe 0x260c59a898b0ba2 0x284404088c10ada 0x366c2fb86b1101e) (w 0xa2409d825e8abf 0x8d42b981d3065e 0x39c06d83730f1a 0x2304105831701d6)))))) (q (q (q (q (q (w 0x30ca144c2f30102 0xc5c3c680fb0ae6 0xbcc04088c10416 0x230422f845d00b2) (w 0x2f443c645618102 0x15841b280f104f6 0x22c213832f0166 0x204460820b062e)) (q (w 0x9ee1d8828905e6 0x2f1a2b0c0df1b1d 0x25dc28384c708e6 0x1184071848312e6) (w 0x2f46cd845308be 0x120c02c878c8907 0x9ec11a85611082 0x1094213845d083a))) (q (q (w 0x2304105831708be 0xa2443f82f30102 0x114c19a855f12fe 0x36aa02cc6ab0762) (w 0x326c4c5427b858e 0xb1c231846117a6 0x88c1a688dd0bfe 0x109c212841d00b2)) (q (w 0x15b44c1428988a6 0x16d467e42898512 0x2f4c1d886ab0512 0x109420e80590446) (w 0x1662318461084e 0x2302111c55b1315 0x2b9c11142898102 0x2840fd82488447)))) (q (q (q (w 0x22c213841d0c36 0x2865d082890b9a 0x1654145840704cd 0x22c12481d103f6) (w 0x173433e820b1742 0x196c2ca41fb8512 0x98c67e84070dbe 0x2841a683ad03f6)) (q (w 0x164229820b0cfa 0x22423084630b9a 0xec435582890116 0xc3a681f48143) (w 0x1c8c01381bf015e 0x16dc68486710b02 0x2044a8884b0ace 0x20543ef827f0606))) (q (q (w 0x203c3c0833b067a 0x2844bf85f70d62 0x24ac1bc868b05d2 0x1644898453069a) (w 0x1b7c4b3898a8103 0x171c11085ab0cb6 0x276404089831942 0xeb434586b1101e)) (q (w 0x1184231834d1256 0xec422f808b0112 0x244c050897f0bee 0x206229828900b2) (w 0x1ac440d87970445 0x244c050897f0bee 0x20446e82c700b2 0xb1c0508db68113))))) (q (q (q (q (w 0xec46d3808111ba 0x16448980890d0a 0x25046d6867880b3 0x16614485d100b2) (w 0x2a12040c10b18e1 0x174414440898ea2 0x2862e38a1e8117 0x22c02c8a49130d)) (q (w 0xbec197405992f6 0x2be1bf83b88117 0x7d64cf8ce71329 0x149c28985231081) (w 0x136c1f384aa83f7 0x19143258c4e8447 0x192c1fe83be8493 0xa2e2e28a788513))) (q (q (w 0x264a1d6c2cd0511 0x2d621fec99d19ce 0xce44d2440788f6 0x107633589990cd2) (w 0x192c0638c831415 0x192c3ad825a884b 0x19dc2128504884f 0x114e29086690dd6)) (q (w 0x2ec411085c514a9 0x33c32581eb0b7a 0x117e66089ac88bb 0x2654603857508ba) (w 0x22b428d851f0a22 0x267c4d882cd084a 0x19ac334841d08a6 0x26340678b8c883b)))) (q (q (w 0x192432584d9099a 0x19ac37484c509f6 0x18dc0eb441d883a 0x26643758b5088a7) (w 0x266222ec66b0672 0x1174268866b09c2 0x2f406783fc88bb 0x1a74602872087fb)) (q (w 0x1e4c2c185eb0d82 0xc2c3b889c3139a 0x16d4323864b03d6 0x26944ce86eb072e) (w 0x19a4335845d07fa 0x8c3 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(4,66498742336053757865033852),(5,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,123156175143044),(17,314473646569911892749278756912),(23,108312365498509),(34,128107467563177),(36,89464347790447414392070149),(38,1188963496839159812),(39,23575750763100529028571140),(41,1044930232648343685),(44,207),(47,127005875314844),(49,756688309946753156),(54,25942680003083386629978382538154258800297690316804),(57,1053962173800874068),(60,14942214005766452543494),(64,35666521794940442994188313),(68,89162965020890133151481862),(69,102816619479190),(76,13134568225872584024105),(80,127007888580761),(82,9482567811772752035991),(84,62870636635070970534658181),(87,1441221704109482016),(88,1720444884832018494),(90,117658147291287),(93,7859114700806403817619),(107,1703885825068828578298268649308164),(111,99516809453715),(128,257522056795314166893839196185),(132,1764762774112797123438590556241924),(134,1744480360882367976155257424183302),(138,8302007728899599098009),(142,968378385771675807),(143,1004402782663532690),(144,963857191877664914),(150,983017480915911201266231123974),(155,5679641722991189164630649252085785),(168,47193313633483460329740996343027089420),(169,8191345281055680061597),(170,41542959220268933917647492475379703954),(176,1900759),(187,217903139613398485610763853829),(190,84628312650750550461325332),(192,99517815881786),(194,5192853998051396058752934149816464),(195,208915733127213),(196,100617260679327),(198,628941247772833425907936321686),(200,85837127659277656353087508),(203,84628054184644544429195281),(207,193132549993065123368197554182),(208,193137990638882247014594248710),(218,1008911880453062808),(220,108210298408848792945614889),(225,1441187619047579689),(230,1035923583283822759),(235,175926223028265),(237,13134568226422339739683),(242,267898183850559459647635643346037609508232057520701444),(246,13134644785965663854597),(250,9298149886439818182740),(251,11419197076555677939049360733958707010131013451780),(253,1139539363417989148),(262,8523427179288354660498),(267,1026919682631073957),(270,1026919682362613907),(271,3383639),(273,125908847075476),(274,127007820791892),(275,9298208420038216753177),(278,1126015367510270115),(279,10846928735012546469922),(280,10847144907794660253730),(281,10847144912193109418021),(284,9408884439714182324393),(287,7084009138749754892311),(290,208915598884909),(291,1035923583082487970),(292,563015381141594153),(295,562182363670514572359568564910981059633205),(296,17181745367),(297,1026915276597567525),(298,10920936398134553395236),(310,2150098839976533167854894152990724),(313,10994759392781251469346),(317,4686036005155766804525),(318,128655344099495),(324,4390617852658932023328),(325,1892565),(337,77682044239930503562903718),(338,5152289178844166540922229622046878),(340,5152291646260583634121076054982819),(344,633902378470203585729769668789),(348,1441221704109383721),(352,90673421170501635002310673),(362,510089633608678640147733094534),(365,2048768509300306193827614299308036),(374,14499438109751106387972),(384,619040749846845863079555023028),(386,30830486412029406969200646),(397,1008897586063261782),(398,1396149973036613654),(402,8486529193584326156325),(404,104465887019143),(411,1892568),(412,1892567),(453,11806488200064876650521),(454,11437512782895235981337),(458,34897455101275552323140190044093742336648392548358),(459,140753059455191),(462,106115422937254),(463,7600927858112060326022),(470,4390617852658462261280),(488,887298196832829572),(489,109412279795844),(490,950348591616016516),(491,1022406185653944452),(495,1459212463857246212),(496,1459221259950268420),(501,208915598516253),(504,1026937276964839556),(506,1144042962843959422),(507,21878325319),(509,15436792007),(510,69521351654648054297075733),(515,125908847091925),(519,104465886945443),(521,208915598639181),(522,1040455222940958856),(525,2150187987981889633573664434176034),(526,547207885334239340355020726297),(527,923326993851793540),(530,4390617852658462203929),(531,35969380295019720815706120),(532,986377388634980484),(533,1058434982672908420),(535,128657491853447),(538,12544182333624384331796),(541,12544182333624451440660),(546,129661279064764051601522700),(547,70126110225840184721735812),(549,1153060609606656197),(551,1053962173263740972),(553,11806740463766819119143),(557,314470320990737138909272211462),(558,139103724101751),(559,1135034114186903652),(560,5131994361728943737332929409654809),(564,184723389906960),(565,9445746396616225038496),(567,123159329734800),(568,129757876101284),(572,1139537714687090852),(578,981902380739747986),(585,111232096331939019871346729),(600,2393557092557860895820887300947988),(601,103367511405016791560798230),(604,896316943174353028),(608,77682892722613246647263385),(609,963870936913961112),(632,17181761751),(636,9297974259800998035580),(639,13134550211474074476585),(640,208915598630941),(645,262471399174598936929398964252),(661,309521886043736399437541646361),(666,1576312102422495262),(667,1576329145188302878),(674,1008928926708973726),(675,17114529985),(676,102763306745121806009704468),(681,77681785949494568201404549),(689,633902377437140877204492910726),(692,208915598762085),(693,11363649242107258019859),(701,1053968771944571042),(703,9224173766658688598148),(711,9482657895311513690246),(718,484611276759048373525919907085713213300772),(719,144296506903552030783294527347498240049158),(722,886463599936530901493638414374),(747,28683330126454147512456834814838538996538088325138),(750,124826092376219787239112746),(754,77380661294717442215755945),(760,1062279495530088269697377804308),(761,13134563722822712401961),(762,208915598762029),(776,8744788135113588580515),(779,138554371768492),(782,140204578537530),(789,1148547113166889158),(791,7969961814378463568008),(792,131407344877742),(793,9482702941203526369427),(812,15643388478538002350130),(826,11363649242107861958661),(832,17181638825),(838,2576170576490284032236265043787782),(839,175926222782481),(852,628949709146599426510627586180),(860,1035932928931324066),(867,13614269152277721628763),(870,1720444884026638398),(871,103367511432038939215175702),(874,15571099863),(889,14351864145614343290884),(890,24483625881570601938845702),(891,14499438098204019703812),(892,4686022490505976725552),(893,14647012050793696116740),(894,14794766178158820032578),(895,14610172612439680614406),(896,15089733908562725355524),(897,15089787958356128956422),(898,93394131737694472273362980),(899,3481897),(900,3514653),(901,3547417),(902,15237402452140222726169),(903,1261056275853246471),(904,3252489),(906,3219725),(907,3350797),(908,14351918195407746891782),(909,14462598659850004201478),(910,6004063715210746646653125668298760),(911,14794640053176776130566),(912,1523770),(913,15237560108916392214578),(914,15532708014095745040434),(915,7971868418978875625020946746196004),(916,125905424138373),(917,15975348768584749056008),(918,26598766346968594762637317),(920,3449113),(921,3121433),(922,208915598884965),(923,3219739),(924,777511577077821967731574161436),(926,8523427204578195865762),(927,3416349),(928,11585104753182225391642),(929,3547421),(930,119988322805682997972582406),(931,3481959),(932,3481969),(933,11437512784544503603238),(936,3252519),(938,2941225),(940,3449129),(942,3547433),(943,3219755),(944,1053962173263904832),(945,3416365),(946,2531629),(947,3481901),(948,3547437),(950,11400484171913575448596),(951,4612235504314728464413),(954,3547445),(955,10367601628269349584918),(957,3449143),(959,3547447),(960,3383611),(961,3416379),(962,3547451),(963,119997251088368065889599494),(965,3350847),(971,3547457),(972,14499618272979467206722),(974,3252549),(975,247610979993596671374374518788),(977,3252551),(978,1148547663124029610),(979,14352044320389790793794),(980,3318111),(981,3137851),(982,123157449375772),(983,15053020595190753755202),(984,774708206148550700),(989,309511609325692414002767011862),(990,3449173),(992,3514709),(994,1387155418031357977),(1000,756693807639068712),(1001,1144003375592931454),(1003,1026909785281298532),(1004,779215655408902277),(1006,3416421),(1007,3449189),(1008,196271349407852),(1009,1720444884832018526),(1011,3383655),(1013,3137895),(1014,729668911339962396),(1015,1035916984536039526),(1016,4058747622506614882349),(1017,1535796200598241372),(1020,963859390498111574),(1021,810737003167514676),(1023,37783433399989785114329138),(1024,864780198695960640),(1025,819744202422255670),(1026,729666712316706840),(1027,1134996176338190460),(1028,8744797146711359742118),(1029,954852191243370580),(1030,12617996332616766644249),(1032,3416445),(1033,13577290084189959725097),(1038,572013781887442992),(1039,1042438604351365667722918920212),(1045,141304358994044),(1047,13171443669380897210376),(1051,6004182572265815237814016784334889),(1053,49183545415209925350475182844405882886),(1056,1053962173263609884),(1057,1387155418031472665),(1060,11437512784544503603222),(1062,4685936901221932990496),(1064,1130522268021588116),(1076,69519986951421555606069398),(1085,119697676230353639839383581),(1102,1026913082406707240),(1104,127005875265686),(1118,14647012061241271173124),(1130,172880391634971897449285331096375063085062),(1133,1148520721598988442),(1146,1126029114828538034),(1159,4353710854812477866004),(1170,32644797613773472068378665),(1171,815240603533221972),(1172,4685765761137155317780),(1174,2097381),(1177,208915598639149),(1178,69218973125743600821543046),(1182,17114603735),(1193,2535571098588731946571302363709446),(1195,67701543152012896275398660),(1197,1130524467246309524),(1199,138552961630310),(1201,139103254781996),(1203,1396185707433091110),(1205,1053962173263806516),(1207,2810137),(1243,175926223028269),(1244,1031445275444158674),(1245,886458763938104537795170590761),(1246,3416373),(1247,3800484171886946000916),(1248,208915598770235),(1249,3449141),(1250,9445872513899808170197),(1251,2150158270771006118228631549427716),(1252,3416405),(1253,169328482099220),(1254,3481957),(1255,2924853),(1256,11400574283493642354724),(1258,1876183),(1259,11843278096073809510408),(1260,3383607),(1261,255035295425001064963810598944),(1262,141304223744064),(1263,17181614233),(1264,3121473),(1265,2924865),(1266,209461327675424),(1267,169328750534676),(1268,3121461),(1269,37783433354950488090910740),(1270,1387164214258737193),(1271,841869352860943665953132683284),(1272,1387164214124494893),(1273,1387137825644060713),(1274,8301962670360853946502),(1275,1711436586065502237),(1276,990910679572750483),(1277,4612100397977322299417),(1278,3121467),(1279,1387155418434150425),(1281,12961311711839042777250506621497425924),(1282,1126024166355148978),(1283,37782732306603249683062825),(1284,572013781484757033),(1285,1441187617638162457),(1286,1071983720276500646),(1287,104465887043734),(1288,3383679),(1289,17114833065),(1290,855784546460967059),(1291,38388006990268137216655401),(1292,17181761761),(1293,1715931938416295984),(1294,968391031162069145),(1296,209461327560736),(1297,17181761765),(1298,8302007727797335916691),(1299,238048629882912),(1300,7896030720147173081234),(1301,2150158270771006118235229424582662),(1302,17181630677),(1303,93997782959210404656783396),(1304,71637451769616633211142276),(1305,1720444883556614203),(1306,572013781887410217),(1307,4685765761137155244052),(1308,17181769881),(1309,141301472280660),(1310,17181745368),(1311,309516445619203623138613297164),(1312,567045152502920110435027959940),(1313,954858789118541908),(1314,139103791751321),(1315,139103792013465),(1317,2629917),(1318,92919873962120),(1319,959367336212717704),(1320,2629941),(1321,1876184),(1323,1876121),(1324,12544177830023884120084),(1325,1900697),(1326,128104379760680),(1327,1769641),(1328,1384601),(1329,84122707067016),(1330,1053962173263822902),(1331,7600927850414539522182),(1332,13134644787066249322537),(1333,7600882814967484694672),(1334,1607853794636169308),(1335,869295345141883030),(1336,257522057164172478927826354196),(1337,1008892082800304153),(1338,1044961022799683748),(1339,16980443329),(1340,1900757),(1341,1745065),(1342,9371995421074818834541),(1343,15369314457),(1344,208915598639163),(1345,1711437685778587693),(1346,119688341966159519812812806),(1347,17249050688),(1348,11806208973589176516640),(1349,1153061709319864540),(1350,963857191877664917),(1351,1148518522240098454),(1352,1153060609605869661),(1353,176475173322772),(1354,2398315446753187594260),(1355,7896030720147173081237),(1356,1062977070912282820),(1357,4462664967283386772967006430208036),(1358,169878908960800),(1359,138553968263254),(1360,1391648023146528800),(1361,140204712984792),(1362,11400484201054459166740),(1363,510088726914318432774606946438),(1364,1715941283929243707),(1365,4686036004055584038967),(1366,10920927384338698674214),(1367,1843369),(1368,11342643224),(1369,17181253785),(1370,1148520721599053974),(1371,9371810715761507786807),(1372,9445881521098324631742),(1373,9408979025751650787518),(1374,1031423832416919700),(1375,11069113823728717037580),(1376,1062977070778040533),(1377,1878069770264682516),(1378,1396185707433091094),(1379,37782326356633139330547744),(1380,3984960646211776692265),(1381,31435797993673398306619428),(1382,4612154448318535475241),(1383,11585127269531094761514),(1384,107900466539568310081847304),(1385,62266690297155812051779642),(1386,1657381293090267177),(1387,208915733127276),(1388,1153061707440677054),(1389,419240837358325359305714266051415610802180),(1390,169328750534692),(1391,972894631594500229),(1392,1062978720045375657),(1393,96768365985945),(1394,1384537),(1395,1441221704109449264),(1396,1044961021926867092),(1397,8560320698775009304709),(1398,127008962683044),(1399,1008923970248548377),(1400,2555776747748960717202868393869318),(1401,17181442112),(1402,1013427027301343380),(1403,1139534415078654100),(1404,176475307679764),(1405,114861087508179586827198500),(1406,1396215947962236935),(1407,209461327675440),(1408,4612172442925231693872),(1409,1892577),(1410,562985691509088301),(1411,11437445230550093021225),(1412,1153061709118038183),(1413,107598382910851808959569961),(1414,968374537145335961),(1415,2629913),(1416,3712121714295909716684660910792724),(1417,107598382910851810972770345),(1418,3514649),(1419,1603338098971156525),(1420,102761941677051505598177305),(1421,8707903660214080315556),(1422,968378385771675801),(1423,141304291893374),(1424,17181712537),(1425,129757741858980),(1426,17181745377),(1427,864790644794064940),(1428,17181745321),(1429,16980385945),(1430,2097305),(1431,17181950078),(1432,2097367),(1433,16980598910),(1434,1720444883556638779),(1435,9335119980317432512564),(1436,138553565610086),(1437,15571017881),(1438,15680484620968715952164),(1439,7969961829224420925593),(1440,1053962173263708200),(1441,14610298737421724516418),(1442,31434469602905265302405128),(1443,139105067114701),(1444,1040435979809603753),(1445,139654956523646),(1446,16980386008),(1447,2097377),(1448,17181761752),(1449,11843273600171703156777),(1450,1612358492500041798),(1451,26598323548540835505274888),(1452,125908847075538),(1453,16980386005),(1454,11437373172956055093273),(1455,1044931881915957381),(1456,4612235516962534981680),(1457,10921224649951651635208),(1458,17181712599),(1459,37782178872765186853543961),(1460,309521886043754414385807376404),(1461,11363649243207575085076),(1462,19647000139807061178581012),(1463,169328482099236),(1464,12544339963460102823956),(1465,115457101795695840444555323),(1466,26296534919090384597655577),(1467,108864805871769),(1468,14056905430107817787428),(1469,37782916828106975730884644),(1470,69218973125743600217522310),(1471,11437512780696078565398),(1472,26598323611591230288461832),(1473,463926290647719977),(1474,10920927384338698674184),(1475,1144052858851360960),(1477,26296534932601183614009369),(1478,27808540860944495759736852),(1479,1144031965311123575),(1480,1144040761404145783),(1481,114362364010649),(1482,17114833112),(1483,14093884498194169839678),(1484,1387141124380196884),(1485,1044931881915957393),(1486,131403183644834),(1487,7748415323679420395048113369759767),(1489,9408767324130752200838),(1490,1387138925357015081),(1491,1008923978503487577),(1492,1026913077574344741),(1494,12544200349672563974164),(1495,1062977070777532485),(1497,11437445230550093045801),(1498,38386531012023421849829401),(1499,208915733127260),(1500,2576128491667288936085706539925510),(1501,9445881521098995851454),(1502,8707908163811694452905),(1503,3791262811320206461029392480079714459777548292),(1504,8412471985915394564120),(1505,972870438983245972),(1506,8191327264457341984921),(1507,37783433282890696774795284),(1508,1022603762377029074486142230629),(1509,230905831440476),(1510,13208400242012121243686),(1511,14056950469402760618022),(1513,1148548761762881719),(1514,56830785000684663943348205588415135769),(1515,130857387704535),(1516,13208440778806814089254),(1517,117112082825364),(1518,1720444884563222575),(1519,2398342471100536193044),(1520,1860053724232704050),(1521,1720444884832141391),(1522,7464758726568265025863722975232025),(1523,63140865323836744350787136037151031302),(1524,12544213862120780636180),(1525,1441187618846269481),(1526,1441187618846138393),(1527,7896030721796641939608),(1528,307041169708493860410606764060),(1529,202317119479856),(1530,10920940892388331929605),(1531,138553028739158),(1532,3791295481418356150638031437196180165270667284),(1533,10920940892388331905032),(1534,84628054292737532555853841),(1535,2150158270771006118239079124484100),(1536,104465887019031),(1537,8302034753247350358097),(1538,1441221704109482025),(1540,8276064954694311554513083642109972),(1541,89464348029139843910148101),(1542,1062975419295498403),(1543,980472087565787576298069237766),(1544,1148542164492017842),(1545,774711499246936104),(1546,19647221523255592023654417),(1547,31060032041904160473561125012703293039438213578768),(1548,819754649997312054),(1549,1711436586065502285),(1550,1008905833206161436),(1551,1441187618107891729),(1552,1441187617638129681),(1553,67703757013528611200942096),(1554,115457101795695841518247991),(1555,20771236167982662500094916836267859974),(1556,11031504262140027600902),(1557,435582533303392589543607963695420784451590),(1558,386269332112014665571836854288),(1559,96725650673923516201844767),(1560,1711436583582261277),(1562,1040457421292904614),(1563,4612235508163824451616),(1564,128105185067060),(1565,17114661057),(1566,12544200349122673451028),(1567,100617461989524),(1568,17114636513),(1569,55012803243485373355442204),(1570,15369773249),(1571,1876193),(1572,70126220951332925597876386),(1573,107599010100150317097525289),(1574,4612235516959112183844),(1575,4612235513110821486633),(1576,4612235518062315241552),(1577,196271215165548),(1578,37783433336941040000933929),(1579,4686036005156035559472),(1580,4612172457769041264672),(1581,8560320693277451124884),(1582,100617462005910),(1583,16980353240),(1584,2097365),(1585,120960574849172),(1586,1148557009979556030),(1587,17114833128),(1588,1148557008368713906),(1589,1062977070777917636),(1590,569521333927362438717774790697),(1591,2072801),(1592,35666447904377508301316118),(1593,139103322153113),(1594,103065279977135281921474630),(1595,292182262422707962826025648148),(1596,16980304065),(1597,1761449),(1598,2097257),(1599,76776087740495372103254052),(1600,13577299091390623776813),(1602,17181761705),(1603,2097321),(1604,2555776747748960717201219126427654),(1605,990910679573217413),(1606,9335038908376978964628),(1607,7969952822022146015365),(1608,1126029114962755762),(1609,990910679707459780),(1610,1441221704109383712),(1611,103367511432038939215175750),(1612,1582216129874555527191914881269764),(1614,9482702919763586662558),(1617,1715941285204647998),(1618,4686036011753105317950),(1619,1603340847884836900),(1620,1031421083302305958),(1621,9371972910221762240575),(1622,25502392427),(1623,119988322805688496067747846),(1624,38387379737915390433820708),(1625,169334790332452),(1626,93095811537533775709380661),(1627,972865490711019541),(1629,119997251088368065554096134),(1630,28135322722119053798801067406695994182250092609540),(1631,140202028310681),(1632,15504023768),(1633,130870573697653067947089961),(1635,15369699497),(1636,17114603673),(1637,3121449),(1638,38387896264764402700894256),(1639,170158797617887948390144828080598986915846),(1640,118780098020886115820675078),(1641,65304004585526153747135320181203599366),(1642,17114661089),(1644,8449622214436684710045),(1645,1044953874093875209),(1646,1785067466335404185729185746173972),(1647,17114603733),(1648,17114603689),(1649,4686036001307274756144),(1650,140202833797289),(1651,120960709206164),(1652,17114341545),(1653,982954919004746136508650536964),(1654,1387137825643929619),(1655,8053089726611606117099180201844742),(1656,10883930309550351187974),(1657,7969817686545936883848),(1658,855784545655709849),(1659,15503917225),(1660,1715941283929563174),(1662,139654890062016),(1663,4686036001307275001894),(1664,819749698570919990),(1665,1144052859388297408),(1666,8264965603270497419292),(1667,1612358492500041766),(1668,1603350193733672996),(1669,141302277570624),(1670,544758907139085341769740632196),(1671,572025879065829412),(1672,954868685662224433),(1673,963875884916981809),(1674,17047036030),(1675,37783433264874648796110868),(1676,37783433264874648796110873),(1677,13135108724348792135716),(1678,574462213087999599460150804616),(1679,4686036005155767099440),(1680,572025879065829424),(1681,1711467374740217964),(1682,102762089264516544363667481),(1684,55314923860285404409012272),(1685,563017030543646756),(1686,77076917049169904617586839),(1687,12282380423),(1688,229263006474348),(1689,7785341243557791547526),(1690,7859263334438789087366),(1691,11363649242107862163476),(1692,12752183431),(1693,1153061708312830135),(1694,67103352950434546010480806),(1695,127004868001832),(1696,102816619552937),(1699,8634089657922559262883),(1700,76773468046097090494890110),(1701,35665710021103761037115412),(1702,941344691298836612),(1703,815249400431583365),(1704,31434026890058544154198052),(1705,139653614125156),(1706,141299459014710),(1707,141300130103360),(1708,17248010247),(1709,208915598860396),(1710,1157548810836099116),(1711,30527775301252385926938665),(1712,2398315446753187569689),(1713,1026920778988101686),(1714,126459139391593),(1715,115460902086188752681025588),(1716,11437373172956055117849),(1717,123156577132593),(1718,810740296265924657),(1719,972895181216448648),(1722,37782916814576383626125348),(1723,15369773209),(1724,1144052858851164313),(1725,1607906571395743852),(1727,963869284827586612),(1728,11400650846886532259876),(1729,84628054283725385901482004),(1730,9372081023559176552617),(1731,463926290513543213),(1732,463926290647785517),(1733,4058747622507420229677),(1734,3984960646212179370025),(1736,176480140107884),(1737,4686036004053637849136),(1738,90673421260580225223573545),(1739,11400574252703558221860),(1742,11806208975237504303121),(1743,11437445230550092947478),(1744,193132549882357630730099539972),(1745,1387137825308483604),(1746,824256599484997779),(1748,2097383),(1752,8449568168490229342342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2208248,get4 s2208248 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2208248 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac2308b251355 0x1074334845d134a 0x117e0f5845e88bb 0x7d605e80cf03e9) (w 0x16f45c28cdb0b09 0xfe466085c5135a 0xc2c3b88707139a 0x2fdc166845f03ea)) (q (w 0x107422e899f1362 0x19ac33486470c96 0x107627e8c2a83eb 0x330222ec24903e9) (w 0x117e4cc89a309a2 0x1072230c5c50da9 0x20545db8cad1836 0x192c42189c30f26))) (q (q (w 0x117a20ec1f50c8a 0x118e335845d08c2 0x270c2f5881515ad 0x263428d8cb51582) (w 0x15bc212841d114a 0x25d44cd85c509c2 0x117c231895910a6 0x11760fa866b08ba)) (q (w 0x10944d58cd91155 0x118e266847b0492 0x2694231841d1325 0x26044b2885f133a) (w 0x7d4335866908ba 0x270c27d8bca83eb 0x17ec2de8b12883b 0x118e1ec8b1888bb)))) (q (q (q (w 0x1172241c5bd0b05 0x1bb46d4445d8c8e 0x54e24081528a0b 0x19a44a583391289) (w 0xc2a240c1f50cd6 0x7ac2de85f713a2 0x268a288c6470c96 0x2a7c288899b08c2)) (q (w 0x33c240866b0a0a 0x15f4622845e8a0b 0x117e28284810cd6 0x14160ea85eb08e1) (w 0x89622f866b0449 0x33c2888c791361 0x147e4ea89aa88bf 0x8944ce899308be))) (q (q (w 0x89633586690902 0x26744d886ed1459 0x12062df8a7888bf 0x19a424089d51339) (w 0x252a240c2250cd6 0x7d4112828b08be 0x339a0fac6690cd6 0xa2c4ce445f9af6)) (q (w 0xce433582250cd2 0xff46bd8582844b 0x26ac6b285110bee 0x191c3228225064a) (w 0x92c33586690606 0x29c20fac1f50902 0x339c25180bd07b2 0x132423d86470c96))))) (q (q (q (q (w 0x231467b899c844b 0x1206168804e87fb 0x19ac0fa833907f9 0x29c13243fd8cd2) (w 0x31ec4ce40a78146 0x7d42adc8cb0cd6 0x210a0fac66907fa 0x26621fec2c7153a)) (q (w 0x7d4268855f8cd6 0x267a0fac1f509c2 0x160a2b0c91f0ce6 0x252a2b6c1eb0bee) (w 0xc1a2bac90b0ce2 0x164046458393a2 0x16ae02c89f4811b 0x2b4a30dc05914d5))) (q (q (w 0x164553463780b2 0x1d3602c8ba28dd3 0x521cfc059073d 0x164009401580b2) (w 0x2e02c800a8027 0xc020c6c0590319 0x16416a430180b2 0x1d6e02c8d4685ab)) (q (w 0x299a308c0590c21 0x31ac5ac405980b2 0x7ac144478d87ce 0xd4c390484b859a) (w 0x28ac4718beb10ff 0x306c0b985ff09fa 0xefc35886b3195a 0x1e4c40a8c2103ae)))) (q (q (q (w 0x210c3b789c3114e 0x25e44c789a71ad6 0x1914325885712ba 0x47c25d48c1918e) (w 0x11c410388e2823f 0x22c246ec5eb0bfe 0x26c2129cba904a6 0x19bc48b48f98cde)) (q (w 0x23e647c899e9227 0x24ae48e86731339 0x26aa489c6711225 0x26624a0c99b0cde) (w 0x25ce4d289518cde 0x25de465866f1189 0x266a4bdc53b0975 0x25024bfc91b0ce6))) (q (q (w 0x8924a0c9770492 0x192c0f58307083a 0x244c495441d8c8a 0x148e29187609227) (w 0x24ae4d586711235 0x247a4bbc6711169 0x25ca4c1c9b10ce2 0x24624c3c4d109c2)) (q (w 0x8924c5c9a50ce2 0x10944d088af0a4e 0x26cc4ee81eb0cde 0x7d446789b5135e) (w 0x2f422f89a0844b 0x17dc288866f14d2 0x233c4cb89af1366 0x20aa212c1f50c8a)))))) (q (q (q (q (q (w 0x896112845f8dc2 0x231c4b9841d1345 0x171411284250dca 0x28ec53c85b50b96) (w 0x2c7c4da422583ea 0x309c6a9441d88be 0x26a4377894f19fa 0x35644b68989119e)) (q (w 0x355a212c41d0d56 0x109437386e51182 0x894243841d0d56 0x19bc4d0422583ea) (w 0x1bbc37389a8884b 0x144653d822488bf 0x2c62415c1f50839 0x26bc2628207175e))) (q (q (w 0x17fc2fb867d1aba 0x205435885eb14fa 0x26a43b989c30f82 0x192c28889971086) (w 0x8940fa86490c8a 0x10944d948c19056 0x16642628462884b 0x268c1038cc70b9a)) (q (w 0x17ac2ff85f711c6 0x270c3e088150d62 0x144451d88430ee6 0x7d432486450c96) (w 0x230437282251056 0x26bc37289a283eb 0x118e22f8d56844b 0x36a2288c60b1681)))) (q (q (q (w 0x7d433d898703ea 0x20ae2e888ce83eb 0x3352460cb09048d 0x191439a49738b8a) (w 0x23e64a088f8930f 0x232a4a0c4cd12f5 0xbec333497792ee 0xfa4255497b8d46)) (q (w 0x274e1208a2893a3 0x2ad24facd81060d 0x15cc3334a0185f6 0x15b6323856c943f) (w 0xf42516c60d1515 0xfb42178013002a 0x2c10a43ed87de 0x2c00a8016842b))) (q (q (w 0x543fc4a3b8026 0x28b2524c00b0026 0xbfc25c4a2d8a3a 0x295611b808c8973) (w 0x299e11d84b91869 0x170c2b78aeb0cce 0x23d634f88f494d7 0x8ec2d78b5f0971)) (q (w 0x1142d64a718cc6 0x1b8c36b45b38b66 0x174c51546d78d2e 0x2a7e062874494fb) (w 0x223433583391105 0x222255ac1f5154f 0x2672569c88d0cd2 0x109621286690cd6))))) (q (q (q (q (w 0x139c55a4b1393aa 0x2c32589cb131982 0x287464785a90972 0x139c19b45a988f6) (w 0xeb255acab5143b 0xc0c465894b064a 0x233c42589ae875b 0x63c1d68669129e)) (q (w 0x19f40c68403028a 0x2b4c21284d5022e 0xeb60fa8b13156a 0x220a425c4e71981) (w 0x139455ac88d0cd6 0x7d43758b65169a 0x9244434b13875a 0x220c2668cc1163f))) (q (q (w 0x2234569888b0cd6 0x266a5afc1f510da 0x267c4628cc10492 0x16a40b04b89884a) (w 0x11845c44161822e 0xeb45af84e50cd6 0x92428f44619626 0x2e2423089b11196)) (q (w 0x2d7c27286690cd6 0x26ba230c3ad1626 0x233c20e824914a6 0x2c4c5af84e508c2) (w 0x2d7c272867b075a 0xcf21d6c3ad1626 0x139c67b415b82b6 0x147e2128ab508c3)))) (q (q (q (w 0x13440fa8cf715a5 0x297a2d4c1f50a3e 0x7d428f85a909aa 0x16a626a8cf68a3f) (w 0x21ca1d6c51f0759 0x245a28fc88d0cda 0x2c4e5c7866d0cd6 0x2c4a237c07f08dd)) (q (w 0x17140fa851f1676 0x19a4336891c9677 0xeb459d8b5f9722 0x2cee0fa8884875b) (w 0x2c7c445484b9096 0x296c58fc1f510da 0x286c358484b9096 0x2e262a286de9437))) (q (q (w 0x212e1d68c671095 0x2325c7c1a7028d 0x1745c74b9180ba 0x146028814680bb) (w 0x2b2e323864b1595 0x2222425c5c51095 0x2e525c7c8830cde 0x7d45c78ba189ce)) (q (w 0x7d452d8b8e9747 0x23e65d188f90b96 0x6da5d1c4d51729 0x3942a181b780fe) (w 0xbf425c84bd048e 0xddc19683310cca 0xc244e187930772 0x50c0a280bd031e))))))) (q (q (q (q (q (q (w 0x19f433d84c10806 0x2cec08b84d50c96 0x7ac69544c191f2 0x2e8c4a689d51292) (w 0x130443b88b91296 0x7d4322884b11f2 0xeb44b984c1875a 0x212c5908b8e9097)) (q (w 0xeb426086e503ea 0x13061d684c1127a 0x2834394863307a5 0x18ce11d8b29186a) (w 0xb4c151840119ed 0x754437826304c2 0x206c3ba830713e2 0x222c11d864b130e))) (q (q (w 0x18cc44385c718ce 0x118464281f50986 0x7d45308b8e84c3 0x1d34374426184c2) (w 0x31ec13042a39a5e 0xfb2130c3ad0982 0x124c6d044018d42 0xa240eb809502e6)) (q (w 0x1dc43a4870703ea 0x192c18389c30f26 0x16f416684271596 0x2e546608b1e8513) (w 0x130634b8c648927 0x222444184d10925 0x7d443986710ce6 0x22d433988c48927)))) (q (q (q (w 0x18ce124897e8987 0x31046aa86731331 0x158431986c3147a 0x130c48985c51546) (w 0x52261c49309ce 0x714608859507ca 0x18ac2b7873d039e 0x19fa0e7c5c507f2)) (q (w 0x35421f2c5c509aa 0x192c0f582cd0b7a 0x269c12488c68ac3 0x73c1f282250dca) (w 0x13542e28aa30d86 0xeb413084c30926 0x198436884ba839f 0x13542d785b107ca))) (q (q (w 0x130c0e783f90b8a 0x73e1d682610926 0xa221f2cc411315 0x7c16681eb17e6) (w 0x1584166803b084e 0x1d2455185b51596 0x7ac32583070ee2 0x13542ba83e51256)) (q (w 0x25dc1d684c30926 0x260a144c261039e 0xf9449582890492 0xeb413081cf12ee) (w 0x92628a83ec839f 0x2c00980150fad 0x35e05680d68513 0x296c43986731105))))) (q (q (q (q (w 0xeb619c85c703ea 0xf961c082bd076d 0xeb613083ad039d 0x244a213c0131009) (w 0x9840e783ad18f6 0x54e2a08152839f 0x3304130c4e71569 0xeb60fa86e713aa)) (q (w 0x124e4da866b133d 0x266c2b685f70fc1 0x314a25dc9a1118a 0x233c2b684c38bee) (w 0x16d425d866b135e 0x12ee322867d19ee 0x12ea2afc55f1351 0x1b9c3768493075a))) (q (q (w 0x9821d6c1cf0672 0x73c37383ad0672 0x19a44d8426183ea 0xf1c0a243ad936a) (w 0x45c0c6867d0806 0x2d7c26a86ef0dce 0x1b9c1308ad3084a 0x247a0e7c1cf03ea)) (q (w 0x229a130c9b50cda 0x2cc45c741a98352 0x73c59681f51b52 0x6bc0d1808c839f) (w 0x6be5bc86b08347 0x7d611d82d504c9 0x2a3a132c69f1775 0x18242cb42d58226)))) (q (q (q (w 0x1a7c35080148927 0x2c00a84268977 0x8ec3948a66884f 0x73c6bf89068ac3) (w 0x38c07b857e8adb 0x22bc33588a48aeb 0x16be00889d28b2f 0x16c64cb866b1319)) (q (w 0x1fe2315c2bf16d9 0x2b72319c0d901ca 0x19c6602864b94a2 0x214a096c12d060d) (w 0x1b4601c803d0966 0x4b2182c4570609 0x66c37f46e78e8a 0xb2c54246e98326))) (q (q (w 0x35e01280d68e53 0xefa39ec0e50ff5 0xfc5c847e1857e 0xdfc04d83b6807f) (w 0x2bc5f58c2f033e 0x732425c69105c6 0x137c4c641cd854e 0x22c35c832c854f)) (q (w 0x1e5c425488385f6 0x212e407881b0f02 0x168a35cc6b918b9 0xcc2362c64d0d8a) (w 0x4fa198cd3914aa 0xc5a09fc05b034e 0x1d3c11741a781d6 0x82400b474f8dee)))))) (q (q (q (q (q (w 0x6dc1d748f983f2 0x2c5c47541b78306 0x2be32580ae9227 0x12e633284b9167d) (w 0x186a495c2cb0dfd 0x25de0a18141013e 0x16e4625497f822e 0x1ca41df49838ace)) (q (w 0x1ca615c86e90772 0x1b9e37382e719d9 0xd3447447298e52 0x78c54981c2930f) (w 0x1e5c3ba87289317 0x13de27b84848e53 0xf4a134c26903a5 0x63445080db01d6))) (q (q (w 0x274e179811712fe 0x15fa289c5130a45 0xb3440e45239a5e 0x29561668d28941b) (w 0x299e20181b70289 0xcac0db8409028d 0xd423f83d5038a 0xd4418b84ab094a)) (q (w 0x34bc33e80ef18be 0x160a0dbc36905e6 0x238a2c1c6510c9a 0x28343f8893106aa) (w 0x172c4d289a30c4a 0xb3433e88ff0b8a 0x1936463894709ce 0x1ecc5e682290e31)))) (q (q (q (w 0x10dc2e584691346 0xeec320819b0326 0x20943cb87470e92 0x189459a8ccd104e) (w 0x16d442b8979134a 0x17141bf8691059a 0xda445383511262 0x231c273867d0c9a)) (q (w 0x67a326cd79128e 0x22c1d74ab58126 0x10c04180851a72 0x18946c540438082) (w 0x139c52f864c8117 0x2b2e01984468c9b 0x2c7e06d810f0285 0x15cc154834103a5))) (q (q (w 0x129a0e9c235081e 0x1040fc8d3307a2 0x3bc0a183171a9e 0x50e30d81408083) (w 0xbcc0308b1f0081 0x7e62328d6e8083 0x23aa1a0c5b50cf9 0x279c49c83531b46)) (q (w 0x193632689a8963f 0x2cee125882b0cf9 0x20aa59fc82b14b5 0xdfc4844b6d8496) (w 0x84c4014909870a 0x84c10087d0971f 0x2e8e04e819e9723 0x2e3a5d4c3db1771))))) (q (q (q (q (w 0x27945db4b8f8402 0x9645fa804c9757 0x111c01a8410809b 0x2be657c83b8888f) (w 0x11dc5c64baf81a6 0x1dfc3a381b89763 0x18943668827104a 0xce448141b9870a)) (q (w 0xda41b588d08d9b 0x16ec36280b09773 0x208c3be87470456 0x1a1462746c58ef6) (w 0x24023bec9b11356 0x209c5cb4bbb8bee 0x26ea5e5c3851986 0x16ec05886c50fd6))) (q (q (w 0xcdc45547eb8c4a 0x1fac3288b069377 0x1a3436446c58d8a 0xd44390468d88b6) (w 0x2f462e58ac08fd7 0x339a127c385049d 0x2fce077867b0d7e 0x1aca5faca1d1339)) (q (w 0x2e4418b4bf7901e 0x21225c8c66508fe 0x2e7e4ec8a11173e 0x6e61c286c50371) (w 0x1b1616685f71b25 0x2ec233ac0d50ce9 0x2a9433a4bb1818a 0x333233ac0d507ba)))) (q (q (q (w 0x344440e4aa58bf6 0x250c1ab836b0e42 0x30460308cb6980f 0x1c6c37f8cef0259) (w 0x30ce23e8c8c9857 0x30d64f889e91505 0xc5a622c1c10e45 0x30aa625c2f901b6)) (q (w 0x141c4534c538326 0x1e863d083f698cb 0x1dd41df86e71255 0xa4c501492b8f2e) (w 0xedc1dc874b0136 0x280e5178b068527 0x9523d0c7a10965 0x3b45204a2f8456))) (q (q (w 0x36c07587d29483 0x2bb46d884a698f3 0x2ac1494c8387ce 0x233a149c0251092) (w 0x2c6443c4c8d998e 0xf361e683c912aa 0x2ec2647c8bd060d 0x7645df4bb185ce)) (q (w 0x7406781eb0096 0x2efe52f886c803b 0x268a2c9c5710b25 0x78c0f588e308f2) (w 0x2c44d2805f118e 0x210c3e2865103aa 0x1e3c3c88a11137a 0x29cc5d783b91232)))))))) (q (q (q (q (q (q (q (w 0x32bc3e24479914e 0x30040994baf9086 0x10ec275850c9937 0x270c3c989b68a1b) (w 0x347264fc9ff06fe 0x17340478d41026e 0x24644d189570e62 0xb7c17388c70f26)) (q (w 0x7540ee81f103de 0xddc1c28389070e 0x35841fe862b077e 0xd5c4538a7308f2) (w 0x238c1638c9f0e42 0xdfc23c4137819e 0x4dc1aa836b1262 0x11d423b814e826f))) (q (q (w 0x193409b8884829f 0x11e63ce83de826f 0x2b5a09bc137131d 0x20444d287c50a0a) (w 0x1e444d18625137a 0x25e40eb8c27142e 0x3292282c85712ba 0x32144d189a50bee)) (q (w 0x141446386851652 0x193444286f1134e 0x19344424505826e 0x306c6568cce993f) (w 0x270c0ce8815176e 0x1a1406787c5152a 0xc2427e8bfe9943 0x2eda561c9bd1586)))) (q (q (q (w 0x28ac4e184fd102a 0x2b0c3c88c2115b6 0x2ffe06785fd0bde 0x1e5c3ba8c2115b5) (w 0x7a45ff8ad71036 0x231c6b58ca103b2 0x329642b895d12f2 0x8843128bcf15ad)) (q (w 0x268c19589a50bee 0xbec6528b29190a 0x327c37889a71232 0xddc1c28389070e) (w 0x1a32282c1370a0a 0x2a045ee8c1b09fa 0x215c4d38a11102a 0x1dac4e1897912ba))) (q (q (w 0x2ed44ff819d032a 0x1c84348837f110a 0x4de09b864d0a0a 0x229c53985071755) (w 0x251c09b898e8a0b 0x592346c8ff026f 0x3262525c3bf1496 0x27245b84bab8036)) (q (w 0x2fe65fc8b70976b 0xbac364829f12ad 0x494190831d0ca2 0x229a092c0cd0182) (w 0x116a14fc68d06d2 0x5a40a6806500d2 0x1b2427d8a4b0322 0x215c4ae86ab0012))))) (q (q (q (q (w 0x1e4439f878f1422 0x66446382bf076a 0x6461a889310d22 0x1faa175c0c912c6) (w 0x20743f5431d86fe 0x17c47189a5058e 0x98a02fc15906ce 0x1ea43a942638b8e)) (q (w 0x9bc0a682310a6a 0x2cd45ee833d0d96 0x259c1c68acf16ea 0xd44498869105d2) (w 0x276402f89190496 0xee43c78a110f02 0xbac4b182c70332 0xa7c0ac81b5063a))) (q (q (w 0x17e3268c9f0d1a 0x30da086c0390219 0x29cc34282bf0a0e 0xd3c4d388e3114e) (w 0xdfc4988351069a 0x2214243813711fe 0xa7e1d886c30c9a 0x70c3c888110489)) (q (w 0xd9428289a685d7 0x67438d431d86ce 0x20442ff8d2288b7 0x14142e3c3b70f22) (w 0xa7c18e88e3057e 0x4dc47f864d110a 0x1a3636183b1090e 0x229c0da80c90321)))) (q (q (q (w 0x92c34689a706d2 0x23fc14f831d11c6 0x19344428487026e 0x24c20c8c3b10d86) (w 0xa7e1a6831d06fe 0xcb407f804f0261 0xefc0b482c500ce 0x206c3cb870b0e86)) (q (w 0x1a1428380c90d66 0xd3c4d388a714e6 0x24c448c82f506a2 0xdfc1c283870712) (w 0xa7c471897906ee 0xa7c4db88e28263 0x193444281910262 0xec4243813711fe))) (q (q (w 0x74c682431d8d86 0x204454189a30416 0x238c179831d0f22 0x4c42828159053e) (w 0x4dc47f864d110a 0x231c36183b1090e 0xa0435841d38322 0x1a143c18811159e)) (q (w 0x13b427e8bc68503 0x2e5c09281270a6a 0x1de44108ac516ba 0xb1438187d50502) (w 0xedc1dc8bed056a 0xa7c471885712f2 0xd3c49882e90d0a 0x22140c881310a0a)))))) (q (q (q (q (q (w 0x121c09b88ff0c9a 0x175a092c6c30762 0x1ac408184eb0a06 0x2b141c6833d0d66) (w 0x1e444ec87811022 0x25e417481250f1e 0x24c40ac868512ba 0x6440988505069e)) (q (w 0x4dc47f864d110a 0x40e36183b1090e 0x40e08181d31231 0x121c081805f134d) (w 0x261a02fc6c30762 0xdc614410386a2 0x76c12b828304ea 0x35ba092c1e70be6))) (q (q (w 0x311c093c219006a 0x95c02381470aae 0x92c0ea881b0eba 0x16d459081c50442) (w 0x32c2098c4e50cfa 0x300a0c8c1e70bf6 0x74e320852f09f6 0x1aca059c0b301f5)) (q (w 0x138467b40fb89fa 0xa061a6872084af 0x367214fcc471359 0x139466342b58336) (w 0xad45d48494863b 0x28443cb87bd172e 0x27dc407881b102a 0x2f407388ab0a0e)))) (q (q (q (w 0x11cc4b2885f0d0a 0x14cc04e859e856b 0x2e5c1dd85870a62 0x205450887970fbe) (w 0x1ac45b0880f1036 0x18a415a8c3f03aa 0xb342fb80230c46 0x2674272867d0b6a)) (q (w 0x217c4c089651356 0x8e342805f1196 0x19f215acb0300bd 0xfa1c6c5c509ca) (w 0x16ac0a081470226 0x14f45e244e389c6 0x133c33e803f0806 0x45c1968c5d055a))) (q (q (w 0x14162d5814505e6 0x1cf2299c4e51981 0x139467b453d81b2 0x17ce1638c808b3f) (w 0x1c844fb837f1551 0x22c41b2834d111e 0x221a346c6850bfe 0x1cf6445888914aa)) (q (w 0x17fc3d4c34d11c9 0x34845068c570e42 0x1324b3c2cd0c4a 0x274374875d0e22) (w 0x2d8462c86291036 0x17dc68f850713ee 0x26044d588ab059a 0x884342896710be))))) (q (q (q (q (w 0x207414088e8809b 0x26c44d682cd0322 0x1be2026c04d0e23 0x1a1401186f9859a) (w 0x2c3419583770e22 0xbcc39e80e7009a 0x2a14058404d9aca 0x33fc1178a110ea2)) (q (w 0xaf428381bb101e 0x223c3e889f705a2 0x3ac06d86851a52 0x233446588c901ce) (w 0x1344368831117e 0x17c62382f30632 0x1c841a68130809b 0xddc1bf86b10656))) (q (q (w 0x26ac01182cd0bee 0xbcc02f868512ce 0x25fc3888d65187e 0x359402682f30e7a) (w 0x2322011c05f09c2 0x8c46688cb1a1e 0x311c0268c3f03aa 0x206c4fb402380be)) (q (w 0x22a2026c6850e52 0x239402680db86a6 0x25844be8c570bfe 0xbec694890110b6) (w 0xb34312881d0e42 0xc3a098cd650046 0x17dc5bd8d81091a 0x26ac1928acd0efa)))) (q (q (q (w 0x359401181311206 0x1e4c2298bd88263 0xc3c3b589c30fce 0xbec05e832583d6) (w 0x2f343aa8aac88a7 0x138c1d2832b0442 0x19c439082fb08a6 0x114e0f582cd0c4a)) (q (w 0x222c48289b1135a 0xec4021805f0262 0x8ba098c0230d86 0x2f6405880898112) (w 0xaf440787e71422 0x34840f08ad705a2 0x232463f8685113a 0x20c445f88cd1196))) (q (q (w 0xc6436181311166 0xd4c43741318046 0x1344358c570bfe 0x20a443c887d10e2) (w 0x20743908d77059a 0x17c16685bb0c4a 0x1dc2388c1310046 0xddc187832b167a)) (q (w 0x1ca615f898b03c6 0x239c1a989290e41 0x3643f782fd0e52 0x206a06cc0bd01ca) (w 0xb340c381e30e56 0x1c8c27e841a81cb 0x1acc60d8cad03b2 0x301442586710f1e))))))) (q (q (q (q (q (q (w 0x239c1a9872105c6 0x11c4ce847301ca 0x3640a08147022e 0x19f445585b50356) (w 0x259448184e5009a 0x1c44444885f1302 0x15f4011805f0d0a 0xe240cf40238262)) (q (w 0xb3415c81d7077e 0x8c6bb888a81b3 0x21b2011c13100be 0x17c09880231aee) (w 0x3964f089f68047 0xd3c44841319416 0xd4c472441b869a 0xb3417d8d291152))) (q (q (w 0x189413d86850262 0x7645ff47118b76 0x1c42394cca103d2 0x642388c05f188e) (w 0x40c14f81918b76 0xbec19289ac853f 0x311c166881d0e42 0x1c4414f8905019e)) (q (w 0x17c166881d0e42 0x159c62a429f8046 0x70c4f08186864b 0xd9439088e706fe) (w 0x2b0a388c8ab069e 0x26aa395c811195a 0x1c444818c27188e 0x25944d886850262)))) (q (q (q (w 0x17c14f885f1302 0x311c464429f8046 0xddc1958221179a 0x203c3f38a110162) (w 0x17c179868d0d62 0x2c2346c6250d0a 0x206c5088775197a 0x78416882bd101e)) (q (w 0x31fc62b8ad703e6 0x1b0c6b2889d1192 0x1a1445f88bb1062 0x22cc4658625119a) (w 0x1cce39981328eab 0x232c3468c470ea9 0x17c011829f119a 0x234c50682808047))) (q (q (w 0x6e42dd862504f6 0x27dc1b288aa853f 0x1e442ff881111ce 0xb343428ae71b26) (w 0x1caa14fc29f123a 0x96c0f48745018a 0x1fd4363875d1686 0x27404a86410ffa)) (q (w 0x17bc02683bf01b2 0x2561668c570bfa 0x1d243f181d30d65 0x1e443ca8a111022) (w 0x13940d580950f1e 0xb34342805f10e6 0x13444a86250b76 0x6e4488883d121a))))) (q (q (q (q (w 0x315c1c383890e52 0x244448688ed142e 0x6e42dd8625107a 0x2a7c5a1404d859a) (w 0x26f427e8b6f0612 0x1e4431185fd0d66 0x75c50b8d931036 0x240c1c282e11986)) (q (w 0x247442f898112ca 0xa7c34282cd009a 0xd94458404d8046 0x272c0b88292812b) (w 0x22cc5b788490772 0x61c4fb888f012a 0x1e5c3ba877f1022 0xe1405888271042))) (q (q (w 0x20c445d88bf1196 0x8c342804d116a 0x26c40dc891e809b 0x8e011804d119a) (w 0x8a4026c04b0de9 0x16ec166825504b6 0x36601388bc813b 0x8a0d5c4690c7d)) (q (w 0x16f45664023856a 0x11c20e9c3c912c2 0x221c2df856f106e 0x187c2f585f70c6a) (w 0x20443ac86c915ae 0x1e3c3c887931422 0x8a61668685076e 0x4bc09584350099)))) (q (q (q (w 0x11dc24a4255806e 0x140c1ed8cd10dee 0x190c025804d0e36 0x1d24605825903b6) (w 0x205c3ae87bd0fbe 0x1362de881b102a 0x1d2412c82550c85 0x205440b875d0f7a)) (q (w 0x187c2ce42599036 0xb340f385f30bf6 0x1e4c3ac87910fba 0xa4e2de87950e92) (w 0xa7e0eb8a510f89 0x67a15ac195181d 0x1ccc4fb43c982ea 0x334a21ac1990192))) (q (q (w 0x30845fd871b0212 0x11de3cb870b0eba 0x22222cecb9f0ed5 0x1faa0dcc8730372) (w 0xafc0f38a0305d2 0x1a3650688aa8c6b 0x221a363ca0d11cd 0x17a37ac6eb1642)) (q (w 0x26aa011c02318de 0xb1c6b04729941a 0xd5444788b104a6 0x2abc02f473386ae) (w 0xe1404440238046 0x2f64364803b037a 0xaf422a87e71422 0x3484628880f05a2)))))) (q (q (q (q (q (w 0x17dc3428ad71a1e 0x240a01dc5b70c4a 0x314a02fc8710b3e 0xedc1dc82d1057a) (w 0x1a3a044c7970eea 0x6f645e8adb056a 0x116a347c2e11085 0x16744e5445b832a)) (q (w 0x2864481459d870a 0x1df61ab88a48eab 0x1f463758a191111 0x189468f82cd0075) (w 0x212e3278bf8906f 0x217e1638aff030d 0x1e5c3648639076d 0x18e6407881b1422))) (q (q (w 0xef60ce82d10779 0x5f60be8be9182d 0x4ca0dec2e50379 0x18f2494c1990192) (w 0x8445e49658bd6 0x1d0c096830902c6 0x66c1df412d8eea 0x11a20cdc2d102c7)) (q (w 0x10de31e8641086e 0x31606282e70611 0x28b24b3c2f31831 0x39c29e49818dc6) (w 0x45626781148a7b 0x2122267c1cf0e95 0x172c3c6474b839e 0x212626e8ade8f1b)))) (q (q (q (w 0x31c201ec03d0609 0x73c6a54305839e 0x2063398080930f 0x16ba0b0c4d502c1) (w 0x73c48745af85fa 0xb6e1e782da921f 0x2e8a1e7c0911755 0x73c66149e188aa)) (q (w 0xaa617e82a89407 0x72127c1cf049d 0x19240f2401d806e 0xde01b83ce83cb) (w 0x285a1e7c1eb1ae9 0x19b45e54649839e 0x6461618190942f 0x79204ec4550139))) (q (q (w 0x26c1e441e588e6 0x30ba1e4c3b9076e 0x1a4417186cb0f56 0x20c445b819f0792) (w 0x75c16882bd117e 0x22421e4c3b70772 0x2b4a22ac35706aa 0x95c6c246cb954e)) (q (w 0x8c36186ca84af 0x19ec28286f08d97 0x2c7408b84d5074a 0xec402182f5084a) (w 0x1eae581855e8a0b 0x141628288b78672 0x28b65af83391625 0x60c08a84030289))))) (q (q (q (q (w 0x19ec33e83af0de2 0x45c58684d5055a 0x4561798425163a 0x60e51185330de1) (w 0x4561d888b70229 0x22cc48185a90ad9 0x13345a643af839e 0x19f4533818c8807)) (q (w 0x2fd408b84d5163a 0x2cac1d882f306d2 0x240c19c856c831b 0x6361a8818c8b53) (w 0x8c36185050229 0x8c3618a2d0d96 0x224c57f89f6822b 0x2c744bf83770a7a))) (q (q (w 0x19ec2a984bc8a0b 0x141433284b9170e 0x45c26a82cd1142 0x23b4481856d075e) (w 0x1b0c1d88115120a 0x19b433481cf0c8a 0x63208ac6cb0046 0x1b0c08a866b0cd2)) (q (w 0x1b0c51680230d96 0x73c33485a90046 0x1c4208ac6c30046 0x191436183ad0262) (w 0x63608a80230cd2 0x267c098834f0b2d 0x2c0c68143ad8c8a 0xebe1d88131044e)))) (q (q (q (w 0x19ac36183390759 0xeb60c681150046 0x165c42f836511c1 0xdfc33586c3133e) (w 0xeb41d783390e42 0x1b0c3228115031a 0x19a42ad41158046 0x34fa0c6c1150046)) (q (w 0xec408a818d04ae 0x456011866b0d86 0x1b0c2b686690d99 0x45601181cf022a) (w 0x63621284031349 0x45401186690f56 0x19a40c683390d86 0x45608a86c30046))) (q (q (w 0x63600580150afd 0x24a205cc0b909ed 0x189413d42578eee 0x19540ad86b2875b) (w 0x20443a382210b46 0x20942b982a90f0a 0x213440288271042 0x3dc071837f1466)) (q (w 0x8441a68c3f10ea 0x189416683ad10de 0x1b0c1d8873d0b76 0x166c34286ab05e6) (w 0x16ec1d6415b8cd2 0x21ac1b2886f0553 0x56e08a888102b6 0x34a433e85cb1321))))))))) (q (q (q (q (q (q (q (q (w 0xbcc07784e5059a 0x1b0c1d886690c9a 0xb3468f87a8875b 0x166c1258d650c4a) (w 0x7f408786a8875f 0x137c61f820f0282 0x21344c888e5031e 0x1c8431282cd1a3e)) (q (w 0x92c6b282a9075e 0x34bc361859b0d56 0x4540ad83ad05e6 0x202c26f8850875f) (w 0x220c087857f07a2 0x804108821306e6 0x34bc1d683af062e 0x92c17981150762))) (q (q (w 0x5640ad859b0d56 0x237c26f8a24884b 0x84c15488910f62 0xebc18b82010422) (w 0x19341798115075a 0x1b0c1d8866902b6 0x16e4192415b884a 0x2c0c26d8b868553)) (q (w 0xc9635586c30762 0x22221d6c43f0bad 0x56c08a8881064a 0xebe5818992864b) (w 0x7f4212c6170bd1 0x145c3f781c7002a 0x12ac428805708fa 0xf642b28d6f094e)))) (q (q (q (w 0x1f7c08785870906 0x187c23288150286 0x347c5b086b100fe 0x1aac16685f709c6) (w 0x19f42da8d2f0d0a 0xc5c0ea84e512fe 0x10fe58182f301de 0x10fc25ccb031355)) (q (w 0xc940ad8115075e 0x60c2c78992875f 0xebc1798d2f1642 0x1aac08a86c30762) (w 0xa9a0adc32502b6 0x1bc4335867b09aa 0x1b0c1d8815b0c9a 0x56e19286ab022a))) (q (q (w 0x2212153c5cb110d 0x56c440888b16b6 0x6444744325822a 0x1fc0a1810f09f2) (w 0x163c18b89ad09c6 0x1394595899501de 0xec4334864d1642 0x50e1798d2f0d86)) (q (w 0xc940a18a1d1361 0x274a1d7c11502b6 0x10fe4c985b109aa 0x193421f84df036d) (w 0xec40a183af1656 0xc940ad81150d86 0xee334803a8287 0x4544408a7b10d9))))) (q (q (q (q (w 0xec4c8415b8286 0x264c334864d063a 0x1b0c1d888c308c2 0x232401d8a5c864b) (w 0x137c52d858f0082 0x56c0a1832513be 0xc961798d2f022a 0x2cac4c986690c99)) (q (w 0x1b0c461899508c2 0x23345ad81b6875f 0xc941d784df0082 0x50c08a86c30762) (w 0x166c0dc404182b6 0x221a0a1c6c30a3e 0x50c4448cc10d8a 0x22220adc87309b2))) (q (q (w 0x21b20a1c1430516 0x45444081431562 0x28d448a41438082 0x14cc3628990836f) (w 0x19b432681b71326 0x6de48a86c30762 0x19340db8b2b1329 0x1b0c1d889150cda)) (q (w 0x34443488aa4836f 0xd441b3872111be 0x264c2db803b132a 0x230c18e8cf71322) (w 0x19b432684e5036e 0x1b0c1d88915070a 0x6de08a81430082 0x18f44fc8d310fe9)))) (q (q (q (w 0x234c48d85ff171e 0x16ec312834d1a42 0xe1417a8317059a 0x246a145c0ef1212) (w 0x10451a82cd19c6 0x333449a8d00863b 0x28d416685bb107e 0x104145831d0d0a)) (q (w 0xa2e0a181b709be 0x51a18ecb031239 0x1b1425c4325805a 0x1554192431d863a) (w 0x1e4469889f8864b 0x239c1db87ef0bfe 0x24d416682130402 0x2474430838516fa))) (q (q (w 0xec4145831d0306 0x1aac26f80410d86 0x2e1c0a181b701de 0x137c36183b10d56) (w 0x2ce2145c143036e 0xc76595891f146a 0x19345898bf304c1 0x1b0c1d8828b063a)) (q (w 0x50c0db84df0082 0xec050891c84c3 0x1b0c1c28cab116a 0x277c19287d68517) (w 0x80c18b82f705f2 0x13ec35b85ff11ca 0x34d440884a5094e 0x2c4464885d1042)))))) (q (q (q (q (q (w 0x3bc34284df0076 0xbe41c688ca85f3 0x51c2aa8b20863b 0xc9669a84a500c2) (w 0x137c07780a110c2 0xa2e14582f9063a 0xe1417a8abd1169 0x13ec49942f99212)) (q (w 0x2e4449a84a51162 0x232c65180ef1066 0xa2c0c182f9198e 0x1aac26f86c30762) (w 0x1aac5c380ef0d0a 0x60e26f86c30762 0x2cac43283251199 0x22d2145c4df01de))) (q (q (w 0x19343368b5f0142 0x6dc13081830516 0x50c02086c30762 0x70c4f185868083) (w 0x50e2de81e70bf6 0x73c01184db1101 0x332c56b418390e2 0xa9c16685f7155a)) (q (w 0x21d417d832b0442 0x60c33e837706fe 0x1be444441b790e2 0x1a140e781b70452) (w 0x56c5c341b790e2 0x220436183b1036e 0x1aac0c181cf0046 0x2de456b415b90e2)))) (q (q (q (w 0x16f462785f70caa 0x17ac3c641b78d0a 0x2a140af83b48387 0x1b9c15f82c1050e) (w 0xd54187886b10de 0x1e5c3ba876906ae 0x2646c687e510ea 0x2a6c32e86c10bd6)) (q (w 0x21f443c88290ace 0x1f44443824b1782 0x8c44086eb0a32 0x2814213415f839e) (w 0x1b042c4860d0c0e 0x283443a82fb0d3a 0x16d40af85bf1112 0x220437585190cee))) (q (q (w 0x57e44281cf0046 0x21cc1c282cd1abd 0x6e2114c88702be 0x222c0af82291982) (w 0x21c40e7818302b6 0x339c05e859c82b7 0x57e34281cf08f6 0x57c12784fb17ed)) (q (w 0x2efa0afc68508f6 0x56e020818302b6 0x1354272856d0c99 0x6e608a88fa8307) (w 0x7ac0db42298082 0x2654127c8c3036f 0x1b0c1d8864d1656 0xea130c1cf0046))))) (q (q (q (q (w 0x26544c982610496 0xec4361864d1656 0x93a130c1cf0046 0x2cac4ca82610b3e) (w 0x8c36183b10c9a 0x311c4c8424f839e 0x1b0c1d8864d049e 0x230a127c1cf0046)) (q (w 0x29443734261955e 0x56c12782288517 0x35b46908c388453 0xec02f424f94b6) (w 0x23b201dc24f0496 0x19b42b6890302c2 0x193202fc6c30cd2 0xec4361805f18e6))) (q (q (w 0x17c326803b120a 0xee48086c30762 0x198432e835302a9 0x73c6b2883682ab) (w 0x56c114859b0076 0x3b4028424f8082 0xea028c5ab011a 0x2c0c32642a7836e)) (q (w 0x232c0e786c30762 0x8a4127803b054e 0xa92127c04102b6 0x1a94353846d0eb6) (w 0x8f433385ab011a 0x55442487d703a2 0xcac089810f039a 0xbec4728b1d065a)))) (q (q (q (w 0x1be4390827b06ee 0x31b46b287290c4a 0xec436181830b36 0x556464885d0d0a) (w 0x90412180510fad 0xcb41958113021e 0xddc1bf872105f6 0x1b9c285405190ba)) (q (w 0x14c42fe823d9686 0x20445cb8ad7176e 0x1e3c3c88a11137a 0x14432481d70c46) (w 0x193424381611336 0x216c0e786c30762 0x8f2028c97d12c2 0x17f45db8531137a))) (q (q (w 0x206c4cd87910baa 0x57c5738d930c92 0x246c6558a171406 0x1b0c24382cd00a2) (w 0x26ac4be896110b6 0x60c12788c902aa 0x73c36183b10c9a 0x1040ad82290076)) (q (w 0xec4557864c80a3 0x1440ad81cf0d86 0x1040ad82290076 0x1bac22988cc80a3) (w 0xec432689df0086 0x1c82021c1cf0d86 0x247c469815586aa 0x22c0f58a350ce2))))))) (q (q (q (q (q (q (w 0x1e5c04483c882bf 0xd543908b35104e 0x233445a88b1070a 0x57c45f88311176) (w 0x14402181cf0116 0x1040ad82290076 0x277c3758b388087 0x73c36183b10c9a)) (q (w 0x112c28889c482bf 0x1bac6198af712b6 0x10c0af41618a32 0x56c114803b00a2) (w 0x10e1148a7b0082 0x193402886f51359 0x10c0e786c30762 0x1040ad82290076))) (q (q (w 0x10e623864c8077 0x14636183b100be 0x1a9c02fc3ed0945 0x10a0afc65d0d4a) (w 0x1440e786c30762 0x1040ad82290076 0x1063ba8cb28077 0xf42021c38711a9)) (q (w 0xb2c0b14051806a 0x3b607689d082b7 0x173c53a8a4118b5 0x3644505422987ce) (w 0x664447423d8bee 0x93e15f8b448483 0x6640638a930771 0x140417381f684f7)))) (q (q (q (w 0x20441848ad70ad2 0x31c1dc8791137a 0x7840f981f10332 0x231c5a489a483ef) (w 0x1bfc3ba8cba854b 0xa9e54182c51036 0x2be2160c37f10fd 0x1e1a162c199018e)) (q (w 0xb2e65d8745017e 0x1e5c3ba8c21150a 0x4de0e7813685f3 0x1a9c0af851712d5) (w 0x2fc1d6431d8d4a 0x2b5c540817909de 0x204419e8b9713ce 0x1e443c08a11137a))) (q (q (w 0xdfc0e786850f1e 0x31c51b417985c6 0x2f840bc43258332 0xb8c0e786850f1e) (w 0x79c1274179864a 0xb2e4de82ca849f 0x1dd41df8cbb0569 0x7c440d82a70f2e)) (q (w 0xa9e1c383891506 0x2f1a0fbc1f704f5 0x4d213dc4fd08ea 0xe16385875d0e3a) (w 0xe362af8023131d 0x2bc05e816104a5 0x2b72057c4d9146e 0x1a6c02f416183d6))))) (q (q (q (q (w 0x26da02fc65d0d32 0xeb61bf81f10c96 0x26421d7c2c71099 0x4544ca88c3047a) (w 0xf26270803b14be 0x6e41a781151145 0x23421e4cc470792 0x106c213c89306a6)) (q (w 0xf241a881b8887f 0x1e4440887348793 0x4541c589951322 0x217c46f44538d22) (w 0x4544ca88a306ca 0x1c841bf803b08a6 0x2d340dc8c470792 0x10544d841b989c2))) (q (q (w 0x11c232862507b2 0x93c32185f30b0e 0x23342fd85bd03ce 0x20443ee8187135a) (w 0xefc3ca87490f22 0x22c2127caaf058e 0x40c472823d155e 0xd3401d8199049e)) (q (w 0xb1c69089ba8207 0x40c20d88a9115a 0x161a081c4e1069e 0x23342fd85bd03ce) (w 0x1f744088187135a 0x297c16383b70f22 0xdcc07a8af507b2 0xdfc27083b104fe)))) (q (q (q (w 0x26aa11ec1030e42 0x204459a8735066e 0xe2c3c787911422 0x223a127c6910076) (w 0xd944544095812a 0x1e44408873511ca 0x93c04a82cd076e 0x138452f869106fe)) (q (w 0x284459a895e812b 0xd94456838b0f1e 0xec270809511d2 0x311c11e81030e42) (w 0x10c09288d0812b 0x76c1bf83890582 0xae469083b71126 0x282c2de86c51842))) (q (q (w 0x23dc01d88b31ada 0x1da43cb85f71072 0x20543ef881b0eba 0x2abc34289010e6a) (w 0x1be44814043920a 0x7141a183771012 0x19943fd8a75038e 0x3cc0b580e10cc2)) (q (w 0x146c57a8b590f1a 0x138418e83e70b96 0x16640ea809c8207 0x18f432085eb0bfa) (w 0x1e4c3ac86250b76 0x2a6204ec7950e92 0x4961f38aed051a 0x240c6b383890139)))))) (q (q (q (q (q (w 0x282c3c78a11024a 0xec1d8889306ea 0xf9c48286851072 0x29d204ecd6d1166) (w 0x1e341b78661051a 0x27428d810316b2 0x241434283b11166 0x6e404a80430b96)) (q (w 0x304c40e4043955e 0x31bc0214095941a 0x1e5c17c81d68087 0x1e441658b42813b) (w 0x40e6568a0b0a02 0xd4c2748b730e41 0x237c08188a30a16 0x61c5db8cad0bfa))) (q (q (w 0x27440d882715ae 0x25c442781cf0076 0x8c130868512aa 0x8c4ca8043039e) (w 0x36a0dcc043039e 0x61c2fe88e50206 0x25f404e881b15ae 0x2760e981b710b6)) (q (w 0x32541c482d11855 0x1e5c0cc81f7077e 0x1a1439a881b0eea 0x22c4153885e81b7) (w 0x232406d888f06a6 0x27445f88311176 0x30144be8178813b 0x78413940db836e)))) (q (q (q (w 0x27d43af8acf0d92 0xaf438d87811422 0xedc1de880f0c72 0x22740bc873517da) (w 0x36c45f88311192 0xdbc1bf82e304fe 0xec4342809d0e42 0x27601d81cf0606)) (q (w 0xc1c02482e50ded 0x7ac3ba875d0ad6 0x190c2198be481b7 0x36c3f287fd1616) (w 0xe2438d87030f72 0xa4c0eb8c210572 0x17ec0c889b10b8a 0x1c84456835311d2))) (q (q (w 0x16f416686711ac2 0x218c4d688cd03d6 0x10c04e898512d2 0x10457a409d8076) (w 0x61c0f183751036 0x10618183b104fe 0x36e2f584fb0f19 0x2362081cad7176e)) (q (w 0x20b20bcc89b06a6 0x5e417c883506a6 0x75c6028a0b0e42 0x1063cb803b0082) (w 0x32ec33081d514e9 0xefc28d82b516b2 0xec413f82c706ea 0x5420bcc5cb0606))))) (q (q (q (q (w 0x1c6c010812d0e6e 0xb4417381bd150a 0x31c1df830f0612 0x22c41a9888f0332) (w 0x1e5c1c4838702f2 0x22ec41887430eea 0x203c5088be30082 0x40c40d81cf0d0a)) (q (w 0x6e401d809d07ce 0x232a096c3350086 0x217c05888b1024a 0x4b439041518d0a) (w 0x2f8c020815106fe 0x40c407881b1422 0x172c02181cf0d0a 0x1060dc809d07ce))) (q (q (w 0xd0c2bf81c714e9 0x3cc0b580e10cc2 0x146c57a8b5902be 0x3861f385cb09c2) (w 0x16ec3a489650b31 0x26c43ca81d50c4a 0x22b40928a0b1ac2 0xc0c01d83b106ea)) (q (w 0x382081c2cd07ce 0xd4c474898b06ee 0xf9c57a80bd10ca 0x38628d8b590cca) (w 0x29d4070828d06dd 0x146c5ac878d0cc2 0xec402088cd0206 0x172c0dc80430606)))) (q (q (q (w 0x552020caaf013a 0x22c45188df064a 0xec44c98991180e 0x10c0e780230076) (w 0x138402086eb16a2 0x22a404588aa813b 0x94c1668d6108aa 0x22e1aa83570e66)) (q (w 0x2544d583ad11cd 0x7ac6b0868c81c3 0x2ba081c2cd0e52 0x3841b581030482) (w 0xec021808b0e42 0x138402086eb16a2 0x1043758681013a 0x1043758b2509c2))) (q (q (w 0x10e08a898e8083 0x1cd2045c3b1170d 0x1b0c045409d8d0a 0x10e020804309b6) (w 0xe32045c5cb14f1 0x38602080af8d86 0x1c842e280951349 0x1041a883670cfa)) (q (w 0x25607084db0086 0x35843908357114d 0x23fc0f58d6b0ce2 0x10401d88c71346) (w 0x25604a81038086 0x49635e86bf0f19 0x136c04a85cb0cee 0x2ba04ac04301c2)))))))) (q (q (q (q (q (q (w 0x2540208a5f09b6 0x22c41d788ca812b 0x1b1c0a18728815f 0x2464983d9015e) (w 0x19ec2e585c50d7e 0x25426886ab0cfa 0xda40da8a7306ce 0xec4020803b0246)) (q (w 0x10c1a8872106fe 0x263c09282508077 0xec08a80410206 0x134452f80950086) (w 0xa462d403b812a 0x102c05180630056 0xc3a020c3e70822 0x172c020404383d6))) (q (q (w 0xbcc58e404189b6 0x24bc1a788a480c7 0x340028804812b 0x22f40ee83068147) (w 0x9bc56740af8df6 0x33c21340e185de 0x36606c87c48207 0x104a07dc68901f5)) (q (w 0x1a8c55c41258a06 0x219c42b8d5910a6 0x2ff45878c20825b 0x32b40928c168287) (w 0x2724408873101f6 0xb341df87910f26 0x10ec51541518286 0x1b9455c415584f6)))) (q (q (q (w 0x1ada0b5c95902bf 0x15a451585030c02 0x193c3dd417981f6 0x110c0364187886a) (w 0x4e40b480970036 0x2dc43e1870b0e86 0x141c06489f70d6e 0x1b20dac1870072)) (q (w 0x125c04b801b087a 0x1d0c3de813902d2 0x6d440d88150e16 0x61c01c85070192) (w 0x20445b889f68037 0x6c1df87911392 0x22c200dc5070192 0x2ae20dac34d14be))) (q (q (w 0x6de47188e11aba 0x27dc341834d11d6 0xb340da41b99022 0x6e43c883bf098a) (w 0xddc20d801b098e 0x30f40dc41b58076 0x141c064803b1392 0x6d414a83be8373)) (q (w 0xddc20d81b90f22 0x191c0e08322836b 0x6f630286b68373 0x24320e0c2c70369) (w 0x181462c41d3941e 0x57c45341f78a06 0xcd41a78095115e 0x25740b5896c812b))))) (q (q (q (q (w 0xddc01d809482d7 0x1f341e58798847b 0x203408585370966 0x906263803b0706) (w 0x3fc36d852f0d9d 0x229c44a8a0f0dca 0x131c120834f115e 0x356c3588683047a)) (q (w 0x3ec2fa81f70bfe 0x1e3c3c8821f1022 0xddc01d81c1077e 0x17fc62c41f7836a) (w 0x7dc28381b50382 0x1d415081aa836b 0x7061a788ae8357 0xec0cc80950d46))) (q (q (w 0xbb40dc87fe812b 0x1a2427e80cd19a2 0x1b44120817d08b6 0x87c38587bd101a) (w 0x203c40d881513b2 0x11cc2568381033a 0x1064339810b098e 0xf2c3e78537082e)) (q (w 0x203436884b30e3e 0x65401d880f043e 0x131c2568381033a 0x30b20bec6730216) (w 0x3ec2fa8125069e 0xddc1c0809502fa 0x6d40cc819d032a 0x1c543da81aa812b)))) (q (q (q (w 0x18fc010843900d6 0x1da43a482850506 0xa842ff881b102e 0x84035417d8532) (w 0x6aa010c2850506 0x1c4c01087630fea 0x1ae3cc87a70f6a 0x1aa0dcc34f1059)) (q (w 0xd3c44d406b8532 0x3ec2fa812500d6 0x17fc0dc8af102fa 0x66419a803b012a) (w 0x6d41d9819d032a 0x140c21e848e812b 0x66404a841a8373 0x140c0de4095836a))) (q (q (w 0x25644298a2a836b 0x310c194857e837b 0x191463b40f181e2 0x227c06485071a2e) (w 0x25d423984c7069e 0x1a8c22c845702be 0x2544bc803b1312 0x33440aa409586ee)) (q (w 0x556345827104de 0x55414281b90041 0x1da40ce845b0e2a 0x1ac440a87bd1036) (w 0x9ec51541558d16 0x33423b41438286 0x131c5b08255070a 0x1e5c1df88150f7a)))))) (q (q (q (q (q (w 0x6e616686b11036 0x55635881551441 0x33520fbc2bf0bfe 0x310448d423d8b6a) (w 0x8f450d85f70483 0x1a2c64388b5059a 0x91a127c61f0dca 0x4415785a704ba)) (q (w 0x2a34090832b187e 0x93c1798a0f0cf2 0x1b9436d86d90a7e 0x2464127c12302be) (w 0x19ea129c37706f2 0x95650786db096e 0x3c4104c209187d 0xbcc194840f0afe))) (q (q (w 0x10b431840f182b2 0x2c240c585a70a8a 0x283c36d86d90cf2 0x2e22130c2f30656) (w 0x82c2bd842d0bc6 0x2dc08c80df0cce 0xbcc5a4840f01e2 0x231a05bc8c7141e)) (q (w 0x61c45340df98f6 0x2dc2438123174e 0x3fc390824f01be 0x27544d140b7941e) (w 0x238c2ff86b1009a 0xb344bc895d10ae 0x4c43d6404d8d16 0x884345804d04fe)))) (q (q (q (w 0x55206fc2f30656 0x238c4cc85ff08e6 0xb344bc895d10ae 0x121c0918ba70d16) (w 0x3c41b288a681e3 0x2dc06f8ba7030e 0x93c1298a0f01fe 0xdec1bb84870246)) (q (w 0x254390837906fa 0x37e01d882a816f 0x1ac440d8259144d 0x22bc1b288eb0bfe) (w 0x16d406f8131059a 0x37e01d89890daa 0x23ac55781f7119d 0x131c5b388af06ca))) (q (q (w 0x37e06f89a108e6 0x262443387210d16 0xbcc195822112da 0xec4d4803b1242) (w 0xdec1be8379016e 0x2de04a83770e42 0x4665158be7183d 0x25d20aaccad024a)) (q (w 0x286a0fbc457192e 0x187c1668b251ac6 0x14ec1cb86dd0b6a 0x2fea127c6e50d06) (w 0x32b44e38a2b0096 0x1e4c408875901f6 0xefc06080cd0f22 0x244411e82cd02a2))))) (w 0x22d4218883d121a 0xc1898e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(4,66498742336053757865033852),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,123156175143044),(13,170155806692620820410178816632733567262745),(14,462798642244627895361276308359814018441225),(16,6085386449600359341903236829511696),(17,69826907906113),(23,108312365498509),(27,23576857594766550171230217),(29,1040449),(30,459406197741830160),(31,95668116070537),(32,1031441425945133208),(33,1387164214124421140),(34,128107467563177),(36,89464347790447414392070149),(38,2497976133651919219976180574940226291834798105),(39,23575750763100529028571140),(40,887299847174111366),(41,1044930232648343685),(44,869292046204256390),(46,972863841443676305),(47,9335183030712350212309),(49,968378385771700377),(53,1204384535399625296267661229924854981908987920),(54,25942680003083386629978382538154258800297690316804),(57,1053962173800874068),(60,14942214005766452543494),(64,3210116308882340356121),(68,8782533445845597685855752194072582),(69,1876181),(70,95668115996806),(74,56523960351335283803283481),(76,13134568225872584024105),(78,208915733127269),(80,127007888580761),(81,89070643503128),(82,9482567811772752035991),(83,1044950023857815697),(84,62870636635070970534658181),(87,983017480915911197966488092676),(88,1720444884832018494),(89,7822122132367738052740),(90,117658147291287),(91,75564542010265693304905753),(92,117661972979867),(93,7859114700806403817619),(96,190834208422771787151791074397159140862779473726259225),(98,169330495365139),(107,1703885825975744321955822492098566),(108,8052879209406132567316154389045254),(109,125908376461405),(111,12756450107744305066172909544386159179027169761583636647452678),(112,11585127269531094720547),(114,1445724208050642973),(118,990910679572750469),(120,2497974772522451536222326721441796564225064985),(125,208915598630997),(128,257522056795314166893839196185),(129,56523923277680608817651733),(132,1764762774112797123438590556241924),(134,212949262803023434589264822288),(138,8523522113),(140,34714232175999506764063548305743317747189594398726),(142,968378385771675807),(143,534855084482612888824553070738),(144,963857191877664914),(146,208915598581837),(147,4624924244414758110567559693877384),(150,855786741994012679),(152,37783433251352852046258201),(155,9371954912322101698613),(159,6235706646178032681105),(161,766339071354648362513989636766723086823935800890131382278),(167,10404346509172259651611),(169,9408830389920846012573),(170,4237577169921490259602041923020950916921761798),(173,1441187617638162449),(175,1148555359034204350),(176,1387164214527172649),(177,1441187618107924497),(181,1126004368903684163),(187,217903139613398485610763853829),(188,63140865351073540909036793534190059526),(190,943348091191828678545902895120),(192,99517815881786),(193,1144033615250096281),(194,5192853998051396058752934149816464),(195,37782178872755838991409174),(196,100617260679327),(198,75566497784037700388667526),(200,572013784303247401),(203,84628054184644544429195281),(205,175926222757905),(207,193132549993065123368197554182),(208,193137990638882247014594248710),(209,869290396399902854),(211,815249400096039045),(212,1008912430208851996),(213,111233572102993962317774895),(215,37783433354957087979618340),(218,1711436583582408749),(219,77078245228247960320131116),(220,78170657240928265449455703165874966885883553640625520816102252550),(222,4340698125673790103975380327317520),(224,1144017121837039644),(225,125908847075437),(230,126455314186407),(231,974901),(233,855783445069586486),(235,175926223028265),(237,13134568226422339739683),(242,3991974965117418985082538829284846701643874308),(246,13134644785965663854597),(250,574474000815766656490729963654),(251,103371053314990781107970127),(252,972895180410650705),(253,1139539363417989148),(260,824258248953725061),(262,8523427179288354660498),(266,579421832369809290518511001762),(267,1026919682631073957),(270,1026919682362613907),(271,3383639),(273,125908847075476),(274,141302546022500),(275,9298208420038216753177),(276,69218973125737003147796614),(278,1126015367510270115),(279,10846928735012546469922),(280,10847144907794660253730),(281,10847144912193109418021),(284,9408884439714182324393),(286,17114603625),(287,7084009138749754892311),(288,1148541612252233782),(290,208915598884909),(291,1035923583082487970),(292,8634107672321068671133),(295,42374233807592714469893142694905430057),(296,17181745367),(298,77380661420831976147312821),(299,19607898000342084483055836563415179286),(300,4248438979584281697032142184145272384056967193),(304,633902378359496094190042276021),(305,1040424433796546696),(306,1153061708111863998),(308,8338730053320861573163),(310,2150098839976533167854894152990724),(317,4612235507615612444692),(318,128655344099495),(320,12148121658),(324,1053967671761666148),(325,119997730703713982338015238),(335,25692072022792768911081497),(337,9408663734191557648528),(338,8264997129568339673128),(340,4612235514213554298921),(344,633902378470203585729769668789),(346,119686534126683053747281926),(354,2398355982999265452057),(362,1148518522240098457),(365,250093812170447533423001124868),(373,4612235493320216125481),(384,75566497784037700925833396),(386,3136225745947647483926),(397,1008897586063261782),(404,104465887019143),(408,7010586999660775391376),(412,1892567),(416,1769577),(458,34897455101275552323140190044093742336648392548358),(459,140753059455191),(462,106115422937254),(463,869299743725060230),(486,12544740816812287483957),(487,37782916814576383626223657),(488,887298196832829572),(489,109412279795844),(490,950348591616016516),(491,1022406185653944452),(495,1459212463857246212),(496,1459221259950268420),(498,175926222970927),(501,208915598516253),(502,1053968221517553861),(504,1026937276964839556),(506,1144042962843959422),(507,21878325319),(509,15436792007),(510,25692071982258723265708057),(512,9408970009756571443397),(513,16980386007),(515,125908847091925),(519,104465886945443),(522,1040455222940958856),(525,102816484261916),(526,17248010364),(527,923326993851793540),(530,623997346445266223230249959594),(532,986377388634980484),(533,1058434982672908420),(535,128657491853447),(539,13578316908205145718800),(541,12544182333624451440660),(543,102807827218460),(546,129661279064764051601522700),(547,70126110225840184721973384),(549,1153060609606656197),(551,1053962173263740972),(557,118477608307068424572575750),(558,1603346895064113193),(559,17248559230),(561,17248010304),(564,184723389906960),(565,9445746396616225038496),(567,123159329734831),(568,129757876101284),(571,21744517995381828010314250305037864374951527766884617314942980),(572,1787975236655292420),(576,193138292981076167406993350660),(577,13134568224772870971428),(578,981902380739747986),(585,8671001163216125796516),(600,2393557092557860895820887300947988),(605,140204578537635),(608,140204713033918),(609,196271215165541),(615,1396149973036736550),(632,17181761751),(639,13134550211474074476585),(640,208915598630941),(645,262471399174598936929398964252),(646,57828314142946322554349905513990545428),(649,9335106465120168443968),(657,9224196293453992312964),(661,309521886043736399437541646361),(666,1576312102422495262),(667,1576329145188302878),(674,1008928926708973726),(675,17114529985),(676,102763306745121806009704468),(688,1040457420286353577),(689,633902377437140877204492910726),(698,75565722854139123649912966),(703,9224173766658688598148),(705,4538385488073688784932),(713,1062978720246833316),(722,886463599936530901493638414374),(727,1040449173949014168),(729,8781690634858845773990),(739,54709686178186806665019437),(750,124826092376219787239112746),(754,77380661294717442215755945),(760,1062279495530088269697377804308),(762,208915598762029),(776,1067479020399337635),(779,138554371768492),(781,824256599149428880),(782,140204578537530),(789,2398315445104255696916),(791,7969961814378463568008),(792,131407344877742),(793,7895936133009253769302),(794,5131897795151660315065822967341097),(795,7010587002409554411578),(806,1144037463540572278),(812,15643388478538002350130),(826,30528623955077411402825733),(839,1387155418165714969),(860,69520282108335583481053334),(871,103367511432038939215175702),(872,12618536781614682906631),(875,1148557009174143198),(883,119997251088368065889673222),(884,119686534126683053747314694),(889,14351864145614343290884),(893,14647012050793696116740),(894,14794766178158820032578),(895,14610172612439680614406),(896,15089733908562725355524),(897,15089787958356128956422),(898,93394131737694472273362980),(899,3481897),(900,3514653),(901,3547417),(902,15237402452140222726169),(903,1261056275853246471),(907,3350797),(908,14351918195407746891782),(911,14794640053176776130566),(912,1523770),(913,15237560108916392214578),(914,15532708014095745040434),(915,7971868418978875625020946746196004),(917,69288544791962579870113434342940262404),(918,26598766346968594762637317),(920,3449113),(922,208915598884965),(923,3219739),(924,777511577077821967731574161436),(927,3416349),(928,11585104753182225391642),(929,3547421),(930,119988322805682997972582406),(932,3481969),(933,1396149973036736534),(934,1148522920622030982),(935,1338772745269375909803418336673796),(936,3252519),(938,1153045211745402932),(940,3449129),(942,3547433),(943,3219755),(944,1053962173263904832),(946,2531629),(947,3481901),(948,3547437),(950,11400484171913575448596),(951,4612235504314728464413),(954,3547445),(957,3449143),(958,1139528366018969628),(959,3547447),(960,3383611),(961,3416379),(962,3547451),(963,119997251088368065889599494),(965,3350847),(971,3547457),(972,14499618272979467206722),(974,3252549),(975,247610979993596671374374518788),(976,970648358311206203257147531286),(977,3252551),(978,1148547663124029610),(979,14352044320389790793794),(982,123157449375772),(983,15053020595190753755202),(989,309511609325692414002767011862),(990,3449173),(992,3514709),(994,1387155418031357977),(1001,1144003375592931454),(1004,779215655408902277),(1006,3416421),(1007,3449189),(1008,1441187617906696224),(1009,1720444884832018526),(1011,3383655),(1013,16980025402),(1014,729668911339962396),(1016,4058747622506614882349),(1017,1535796200598241372),(1020,963859390498111574),(1021,810737003167514676),(1024,864780198695960640),(1025,819744202422255670),(1026,729666712316706840),(1027,1134996176338190460),(1029,954852191243370580),(1030,12617996332616766644249),(1032,3416445),(1033,13577290084189959725097),(1039,1042438604351365667722918920212),(1045,139653614125096),(1047,13171443669380897210376),(1053,49183545415209925350475182844405882886),(1056,1053962173263609884),(1057,1387155418031472665),(1061,462804624541409828247781389015412656799764),(1076,69519986951421555606069398),(1085,119697676230353639839383581),(1118,14647012061241271173124),(1120,77380661420840221007995042),(1133,1148520721598988442),(1134,8523427209525125423213),(1146,1148547112965390514),(1148,1008905833676054674),(1159,279253417023684628),(1161,107603769666379853054386229),(1170,32644797613773472068378665),(1171,815240603533221972),(1172,84628054382822719511273494),(1173,589382020818824303714407374620712511971334),(1174,2097381),(1177,208915598639149),(1182,17114603735),(1184,1148541614467727558),(1192,123159664582759),(1193,2535571098588731946571302363709446),(1195,67701543152012896275398660),(1201,139103254781996),(1203,99517815881782),(1205,1053962173263806516),(1207,2810137),(1209,17114652897),(1211,7969817696441138856084),(1213,1148542163887808695),(1215,7969961814379671527572),(1216,1148557008570163405),(1217,13134644787066249257001),(1219,2398342472200383283220),(1243,175926223028269),(1244,1031445275444158674),(1246,3416373),(1247,3800484171886946000916),(1248,208915598770235),(1249,3449141),(1251,2150158270771006118228631549427716),(1252,3416405),(1253,169328482099220),(1254,3481957),(1255,2924853),(1258,1876183),(1259,11843278096073809510408),(1260,3383607),(1261,255035295425001064963810598944),(1262,141304223744064),(1263,17181614233),(1264,24482445096286304323436550),(1266,209461327675424),(1267,169328750534676),(1268,3121461),(1269,37783433354950488090910740),(1270,1387164214258737193),(1271,841869352860943665953132683284),(1272,1387164214124494893),(1273,1387137825644060713),(1274,37782916828106973113630756),(1275,1711436586065502237),(1276,990910679572750483),(1277,4612100397977322299417),(1278,3121467),(1279,1387155418434150425),(1280,140200283398294),(1281,15975173135896802664489),(1283,37782732306603249683062825),(1284,572013781484757033),(1285,1441187617638162457),(1287,104465887043734),(1288,3383679),(1289,17114833065),(1290,855784546460967059),(1292,17181761761),(1293,4612235518062315241520),(1294,1892505),(1295,1126025815018324131),(1297,17181761765),(1300,7896030720147173081234),(1301,2150158270771006118235229424582662),(1303,10920936398135492943908),(1304,71637451769616633211142276),(1305,1720444883556614203),(1308,17181769881),(1309,128657894621388),(1310,17181745368),(1311,309516445619203623138613297164),(1313,954858789118541908),(1314,139103791751321),(1315,139103792013465),(1316,1053962173935091798),(1318,92919873962120),(1319,959367336212717704),(1321,1876184),(1323,1876121),(1324,12544177830023884120084),(1325,1900697),(1327,1769641),(1328,1384601),(1329,84122707067016),(1330,1053962173263822902),(1332,13134644787066249322537),(1333,75566387153117803982545065),(1334,1607853794636169308),(1335,869295345141883030),(1336,8560329682332482404521),(1337,1008892082800304153),(1338,1044961022799683748),(1339,16980443329),(1341,1745065),(1342,4766589109642071602924424840478726),(1343,15369314457),(1344,208915598639163),(1345,1711437685778587693),(1347,17249050688),(1348,11806208973589176516640),(1349,1153061709319864540),(1350,963857191877664917),(1351,1148518522240098454),(1352,1153060609605869661),(1354,2398315446753187594260),(1355,7896030720147173081237),(1358,169878908960800),(1360,1391648023146528800),(1361,140204712984792),(1365,4686036004055584038967),(1366,10920927384338698674214),(1367,1843369),(1369,17181253785),(1370,193132549993065123368197529606),(1371,9371810715761507786807),(1372,9445881521098324631742),(1373,9408979025751650787518),(1374,1031423832416919700),(1375,11069113823728717037580),(1376,1062977070778040533),(1378,1396185707433091094),(1379,37782326356633139330547744),(1380,3984960646211776692265),(1381,574473094970082793244553552008),(1383,11585127269531094761514),(1384,107900466539568310081847304),(1386,1657381293090267177),(1387,208915733127276),(1388,1153061707440677054),(1389,419240837358325359305714266051415610802180),(1390,169328750534692),(1392,1062978720045375657),(1393,96768365985945),(1394,1384537),(1396,1044961021926867092),(1397,8560320698775009304709),(1398,127008962683044),(1399,1008923970248548377),(1400,2555776747748960717202868393869318),(1401,17181442112),(1405,114861087508179586827198500),(1406,1396215947962236935),(1408,4612172442925231693872),(1409,1892577),(1410,562985691509088301),(1411,11437445230550093021225),(1412,1153061709118038183),(1414,968374537145335961),(1416,3712121714295909716684660910792724),(1417,139652339515511),(1418,3514649),(1419,1603338098971156525),(1420,102761941677051505598177305),(1421,8707903660214080315556),(1423,93096659763450305191419924),(1425,129757741858980),(1426,17181745377),(1427,864790644794064940),(1428,17181745321),(1429,16980385945),(1430,2097305),(1431,17181950078),(1432,2097367),(1433,16980598910),(1435,9335119980317432512564),(1437,139652473626750),(1439,139648245415976),(1440,1053962173263708200),(1441,14610298737421724516418),(1443,139105067114701),(1444,1040435979809603753),(1445,139654956523646),(1446,16980386008),(1447,2097377),(1448,17181761752),(1449,11843273600171703156777),(1450,1612358492500041798),(1451,26598323548540835505274888),(1452,125908847075538),(1454,11437373172956055093273),(1456,4612235516962534981680),(1457,10921224649951651635208),(1458,17181712599),(1460,309521886043754414385807376404),(1461,11363649243207575085076),(1462,139653614477438),(1463,169328482099236),(1466,26296534919090384597655577),(1467,108864805871769),(1469,37782916828106975730884644),(1471,11437512780696078565398),(1472,26598323611591230288461832),(1473,463926290647719977),(1474,10920927384338698674184),(1477,26296534932601183614009369),(1478,27808540860944495759736852),(1481,114362364010649),(1482,17114833112),(1484,1387141124380196884),(1485,1044931881915957393),(1486,131403183644834),(1488,17114833049),(1490,1387138925357015081),(1491,1008923978503487577),(1494,12544200349672563974164),(1495,983017481616946023962465476614),(1496,414379549934395411),(1497,11437445230550093045801),(1498,15385138550811373772820),(1500,139098757431340),(1501,1026919679476473908),(1502,8707908163811694452905),(1505,972870438983245972),(1508,1022603762377029074486142230629),(1510,13208400242012121243686),(1511,14056950469402760618022),(1512,129757741859029),(1513,1148548761762881719),(1514,56830785000684663943348205588415135769),(1515,130857387704535),(1517,117112082825364),(1519,2398342471100536193044),(1520,1860053724232704050),(1523,63140865323836744350787136037151031302),(1525,1441187618846269481),(1527,7896030721796641939608),(1528,307041169708493860410606764060),(1534,84628054292737532555853841),(1536,104465887019031),(1540,8276064954694311554513083642109972),(1541,89464348029139843910148101),(1542,1062975419295498403),(1544,972870438983245845),(1546,19647221523255592023654417),(1547,31060032041904160473561125012703293039438213578768),(1550,1008905833206161436),(1551,1441187618107891729),(1552,1441187617638129681),(1553,67703757013528611200942096),(1554,115457101795695841518247991),(1555,20771236167982662500094916836267859974),(1557,51177326554227825285614408649511403526),(1560,1711436583582261277),(1562,4686036000204541804589),(1565,17114661057),(1566,12544200349122673451028),(1567,100617461989524),(1568,17114636513),(1570,124826092412234286781227043),(1571,1876193),(1572,70126220951332925597876386),(1573,99516809420947),(1574,4612235516959112183844),(1575,4612235513110821486633),(1580,4612172457769041264672),(1583,16980353240),(1584,2097365),(1585,120960574849172),(1586,1008892086827327573),(1587,17114833128),(1588,1148557008368713906),(1589,1062977070777917636),(1591,2072801),(1594,103065279977135281921474630),(1596,9371761230047717007486),(1597,1761449),(1598,2097257),(1600,13577299091390623776813),(1601,69823915664425223462224006),(1602,17181761705),(1603,2097321),(1604,2555776747748960717201219126427654),(1605,990910679573217413),(1606,1144040213930033192),(1607,119997251088368065553940484),(1608,1126029114962755762),(1612,1582216129874555527191914881269764),(1613,693303852728554668921335259156),(1614,9482702919763586662558),(1619,1603340847884836900),(1620,1031421083302305958),(1622,25502392427),(1629,119997251088368065554096134),(1631,140202028310681),(1632,15504023768),(1635,15369699497),(1636,17114603673),(1646,1785067466335404185729185746173972),(1647,17114603733),(1648,17114603689),(1650,140202833797289),(1652,17114341545),(1653,982954919004746136508650536964),(1656,10883930309550351187974),(1657,7969817686545936883848),(1658,855784545655709849),(1659,15503917225),(1660,1715941283929563174),(1667,1612358492500041766),(1668,1603350193733672996),(1669,141302277570624),(1670,544758907139085341769740632196),(1671,572025879065829412),(1673,963875884916981809),(1674,17047036030),(1676,37783433264874648796110873),(1677,13135108724348792135716),(1680,572025879065829424),(1681,1711467374740217964),(1682,102762089264516544363667481),(1684,55314923860285404409012272),(1685,563017030543646756),(1686,77076917049169904617586839),(1687,12282380423),(1691,11363649242107862163476),(1693,1153061708312830135),(1694,67103352950434546010480806),(1696,102816619552937),(1700,76773468046097090494890110),(1702,941344691298836612),(1703,815249400431583365),(1704,31434026890058544154198052),(1706,141299459014710),(1709,208915598860396),(1716,11437373172956055117849),(1717,123156577132593),(1718,810740296265924657),(1719,972895181216448648),(1728,11400650846886532259876),(1729,84628054283725385901482004),(1731,463926290513543213),(1732,463926290647785517),(1734,3984960646212179370025),(1738,90673421260580225223573545),(1739,11400574252703558221860),(1743,11437445230550092947478),(1745,1387137825308483604),(1746,824256599484997779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2208248 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96431082331075 0x1d742f78a1b16c2 0x4ac23b41519036 0x206c0a88143019a) (w 0xecc263837906fa 0x3361bd82b50ea2 0x33407d8cad1455 0x245c060819d047a)) (q (w 0x1b9464388b5049e 0xdf41bd868306ee 0x10c441e890d1222 0x1a7c1bc86a114ca) (w 0x1c841bc8919016e 0x2a3461f40c1812a 0x19e42f2825d0a7e 0x34ac4d1412b8dca))) (q (q (w 0xc5c0ea820b134a 0x31ec5d38187183a 0x103c19680ff155e 0x1a0c24381231692) (w 0x2dc32f83770182 0x5463728b4e8287 0x229c1b2804d01e1 0xcac11088c70262)) (q (w 0xddc060814302a2 0xdec05b86830cbe 0x13604a872106fa 0x25b44c4886701bd) (w 0xcac110803b1272 0xde4490803b1352 0x13449c837b06fa 0x25405b865f0d06)))) (q (q (q (w 0x23f2026c3770076 0x203c10f880d0d1e 0x203204ac81b0eea 0x240205bc76b043e) (w 0x23dc41c88f302f2 0x7c46cb87c48183 0x131c085876c81bf 0x6f2078c0cf0d1e)) (q (w 0x67454e413192ea 0x25d409889530d1e 0xec096816b11fa 0x4c622d83be825b) (w 0x20e4479879912a6 0x1e5c3ba868f11ee 0x1ac4096880d0f92 0x254656812501f6))) (q (q (w 0x1a8c55c86db0a5e 0x9ec2818118825b 0x50e65680cf13f6 0xe041c186e50259) (w 0x1e42096c04d06ee 0x61e39683bf0e56 0x140c067819d05a2 0x5ec25841bd93f6)) (q (w 0x33c0c3423382e6 0x210a0c3c9fb0a06 0x206c2ee87750caa 0x8f665685ef101e) (w 0x1ef442180d914b1 0x33c40d88150eea 0x36439a824081b3 0x2bc414c823d1686))))) (q (q (q (q (w 0x9ec28181bd0466 0x187c23984c713f6 0x1b6c36c89170a5e 0x35540e780cf02be) (w 0x23b4488890d107a 0x1341bb803b025a 0x4c2096c7210d46 0x4945f387970f32)) (q (w 0x14bc36780950f92 0x23f436d84c70216 0x20e4479815f0dca 0x6f460b409591ee) (w 0xf3406786890d0e 0x7da098c123090e 0x1914098845902be 0x1a2434381188263))) (q (q (w 0x4640af89748233 0x49409884c702d6 0x1f043c9881515fa 0x270c4ec821f162a) (w 0x254347876b0ee6 0xddc01d83810706 0x1a1c3228651009a 0x1ecc0d540958d12)) (q (w 0x1ab409887a717ce 0x131c61e81250466 0x2c543e08749102a 0x270c48b852f043e) (w 0x1b6c3b587730ee2 0x3554067884302be 0x23b4488890d107a 0x1341bb803b012a)))) (q (q (q (w 0x1a1c32786450ca2 0x1c84351812d0d12 0x4b602688ff012b 0x3ec5f38c1f1845) (w 0x1e4c40a8cad024a 0x25e44ae88571386 0xe0c1c0812d0d1e 0x28aa04ac0951232)) (q (w 0x140c6568be7182a 0x24344888a8101f6 0x270c40a80cf107a 0xdf41bc88ed13fe) (w 0x256026809506f6 0x2f32096c0ff1401 0xcac48182210cde 0x2a419841319692))) (q (q (w 0x4842a8854f00e2 0x4c417f867b0ff6 0x304480880f0fce 0x35b44688b29081e) (w 0x23f415982c705a2 0x2a6620890080e3 0xefc3c888110e6a 0x14fc37280710183)) (q (w 0x4c6163843e80e3 0x1ac409985ff0205 0x1e443c988110e62 0x5ec3908131077e) (w 0x11cc2638d1906fa 0x1341bb815f11fa 0x1c414a80c08207 0x48c68c88930206)))))) (q (q (q (q (q (w 0x25436c861f0db6 0x23f426384730dca 0x1c6026837702be 0xa54163801b0261) (w 0x1b3a00dc04d11ee 0xefc3c7821f025a 0x191434587210036 0x1b9436d852f00e2)) (q (w 0x57c47e84c7012a 0x286a00dc04d06ee 0x2ca448085f718fa 0x2a62de80a880e3) (w 0x2a431e85fd0199 0x205c3a480711166 0x134479883911ee 0x28aa038c3b30dca))) (q (q (w 0x1c407d8cad024a 0x25418c803b15e2 0x134479883911ee 0x912038c19d032a) (w 0xdec390843f02fa 0x187c0af88fd00e2 0x1341bb86e50db2 0x6c1d9819d0332)) (q (w 0x17fc092806a80e3 0x1c84578843f02fa 0x1c434386890d16 0x6640ca819d0766) (w 0x25418c803b0036 0x134479883911ee 0x1ae6208bba8037 0x16d46b6861f1436)))) (q (q (q (w 0x14ec1cb8ce50dba 0x1ac0dc40718dca 0x23f455788b30152 0x1c841bd837d00e2) (w 0x6c32f86830d46 0x20e447b809506ee 0x360a00dc04d11e6 0x20540aa406b82e6)) (q (w 0x30607d80718f26 0x6c6138c411335 0x25ea066c97510a6 0x179c2f188db0172) (w 0x338406688c48173 0xddc01d816b02be 0x1c44e189fe819b 0x8ca081c03b15e2))) (q (q (w 0x6f4081413182fe 0x1c3a081c9fb09fa 0x131c25686d112de 0x9c001878882ab) (w 0x27fc52c82e50736 0x272406287c51086 0x7dc3e487c70eea 0x4c4256803b0206)) (q (w 0x33c0aa8473098e 0x31d41e6416b839e 0x158a0bec1cf0796 0x63c17d832909c2) (w 0xa541bd81870e42 0x5f40b580770522 0x1b9436d852f02aa 0x11cc26389fb09f6))))) (q (q (q (q (w 0xddc2438123019a 0x33c0e780950632 0xffc2ac40778036 0x14ec26683971282) (w 0x11640fb40cd8dca 0x214c4ba80708357 0x40a038c81501f6 0x131c0aa816b08b2)) (q (w 0x1acc27d80cd00e2 0x1dac4e18be1102a 0xdec1be89ff05c6 0x197434186a30e42) (w 0x73c04a831900ee 0x23fc00dc01b019e 0x1d943e24071809a 0xa9203bc1e31b2a))) (q (q (w 0xa6431880770b36 0x61c0ca8af10522 0xddc01d82c70bfe 0x25e40de80950632) (w 0x33600d885712ba 0x3340b5c35311c5 0x25439082fb0846 0x6c4fd8507114e)) (q (w 0x116c14c8020819b 0x17fc3b881870ece 0x6dc5d78717058e 0xd4c5a187af0f32) (w 0x1c841bb803b0ba6 0x215c4ae8979037a 0x141c453850309fa 0x8600d807113f6)))) (q (q (q (w 0xcb44d184b7198d 0x1dc46382a50fe2 0x65457882a10532 0xec16385ff030e) (w 0x6f404a831906ee 0x6c42b895d12f2 0xddc06686df02d6 0x25439082fb1332)) (q (w 0x1c44fd8507114e 0x54c51d40cd8036 0x141c4538021019a 0x1c844cc89fb09f6) (w 0x3222010c01b00e2 0x18ac03b8195033a 0x1de2ff80cf0076 0x6dc0f88d810f89))) (q (q (w 0x17dc2db801700a6 0xcb431b89a30236 0x331c2e8840f023a 0x266446382a51a82) (w 0x1caa029c72105f6 0x1e440f48811024a 0xb341df8a95019b 0x46c1a98a728237)) (q (w 0x1314029807711c6 0xddc01d87210042 0x25744bc80cf0632 0x6c04a807110ae) (w 0x14e40a80c08043 0xdf44ff80c19386 0x215c010811d86f6 0x6c038897912ba))))))) (q (q (q (q (q (q (w 0x87c60086ce8043 0x229c1a98b9c82a7 0x3fc05a87bb11b6 0x61e091840f1402) (w 0x15141a9842d04f1 0x1b7c05a818b11b6 0x48c0c3840f1402 0x231c03b816a830f)) (q (w 0xa4428388a7030e 0xddc498810313f6 0x25744bc84ad0632 0x131c067813110ae) (w 0x1c40e7802108e6 0x50a04ac01b012a 0x27fc4e18793102a 0x4c404a868b06f6))) (q (q (w 0x33c4bc895d10ae 0x11cc2638071039e 0x302010c01b0042 0x24c44f3837b06fa) (w 0x33c4bc895d10ae 0x6c01086a300e2 0xe0c060868e8037 0x262443389210702)) (q (w 0x6c026890712da 0xd4c45740218076 0x1dc08d88eb0332 0x8418c8aaf119e) (w 0x33c4b6898910ce 0x13448389391352 0x25b408e801b0076 0x6c4338989120e)))) (q (q (q (w 0x24da00dc03b009a 0x267a010c6970d46 0x841bb815f06a2 0x6c4d3404d8036) (w 0x1363908351009a 0x6c4828abb11fd 0x8402688fd06ee 0x57c4d3404d8036)) (q (w 0x6c1bb8071933e 0x6c49e89a680ef 0x30600d899f012b 0x2462081c6e104a9) (w 0xec599811b9576 0x40e01d8b330206 0x124208ec0130319 0xde4081414388ea))) (q (q (w 0x2aec02688ff06ee 0xddc01d80c11666 0x4ac1b38a308207 0x30fc00380110d82) (w 0x2a34090854b1612 0x19e436d832b0316 0x1b8450782610cf6 0x23f448b812b85e6)) (q (w 0x48c0608b330206 0x1341bc83770076 0x269c20e8b4e809b 0x1212060c01b0076) (w 0x440e8866709e6 0x5ae5848103848e 0x18c403f84e10309 0x112420a81858246))))) (q (q (q (q (w 0x2994225851d0d82 0x2ccc37083690762 0x152c5ca41878076 0x61c2ef8a8b0373) (w 0x6642638139008e 0x1b841b488950192 0x11244b98184830f 0xda436085df14ca)) (q (w 0x53453e41858dc2 0x594532806500d2 0x61427d851d02d2 0x225406489110e7e) (w 0x1961b388d306d2 0xdec032872f030d 0xec456c83510e42 0x3fc0e9817b0072))) (q (q (w 0xda444a81990db6 0x2ccc37083770982 0x42c48c810b0076 0x1a6217811c8073) (w 0x1cbc48c8ad900c9 0xda444a81991252 0xdf41bc890d107a 0x1b641a8872106f6)) (q (w 0x2ccc26383770762 0x4ac37080390076 0x2ccc25683770246 0xd5c44940398076) (w 0x20343e4870b1252 0x131c37186db0a5e 0x23fc085803b1666 0xe41bb837911de)))) (q (q (q (w 0x329a032c04d0182 0x35bc4818047105e 0x2a40f384e116a2 0x112c2248ce11166) (w 0x177c16389010c32 0xdac5dc85eb166e 0x2b6426085210d82 0x47601d8b330dc2)) (q (w 0x5ae36d816b0665 0x5ee2ef861312d5 0x42422181db1201 0x65c03681691882) (w 0x1efc3858743139a 0x2a2c27d84910f86 0x641bd827f02f6 0xbec3fd88ef06da))) (q (q (w 0xec40b582fd05fe 0x23dc2638473090e 0x2b640cc88f31072 0x2abc45980a90982) (w 0x47444980c901fe 0xec59986e1095a 0xe41bb806511da 0x1b8450c804d0182)) (q (w 0x117446840658182 0x1b044c086131202 0x338427d896b1166 0x1f744818c3d04ca) (w 0x12c4397866f1392 0x66406480651252 0x12b456c811d1126 0x1b6c29784c708e6)))))) (q (q (q (q (q (w 0xddc01d8b330dc2 0x23fc02680c10072 0xe602680c10072 0x13649883791231) (w 0x2764170841d17a9 0x196347876b043e 0x6c1bb803b00e2 0x131c038406d8072)) (q (w 0x33c1bb8c9a8183 0x14bc60084b0823b 0x11cc0e7841d0db6 0x247c067803b00ee) (w 0xddc00d80c100da 0x54c3b5417b8072 0x30401c81cf13fe 0x14bc03b806d123e))) (q (q (w 0xddc00d841d0db6 0xd4c47441538076 0x54c49b87c503c6 0x6644568ce1119a) (w 0x6c01c817b134e 0x2ab462089ac830b 0x6140c3c7710e0e 0x6740a98af1053a)) (q (w 0x11cc0988863130a 0x338446680c1039e 0x269c01d83770766 0x33c036807702f6) (w 0x2f7a098c01b0072 0x644c280cf0902 0x54e1bd80390036 0x269c6048c45030d)))) (q (q (q (w 0xb345fe87030212 0x4cc03b847302a6 0x261443181cf1702 0x1ac3e0876b12d2) (w 0xb7c4218773162a 0xe406783770182 0x6417d893706f6 0x247c17e82ff100e)) (q (w 0x66098801b00da 0x13ec035cce10011 0x63c03889a7187a 0x1dcc17d87c10032) (w 0x48c0368843123e 0x33c00d8377090e 0x6609882df0072 0x269a036c4c70239))) (q (q (w 0x13ec036818f00d6 0x1f0404a899f187a 0x27fc48f8773162a 0x197c351802106f2) (w 0x6c24381230032 0x6da00cc039019e 0xec59983fd06aa 0xe417083770032)) (q (w 0x1b62628b948043 0x112458b84151339 0x26042258a8b1336 0x1b02038c6e10a3a) (w 0x1df203bc5df0372 0xd5c53940959576 0x245a04ac199012a 0x2ccc04a80210236))))) (q (q (q (q (w 0x8600c803b06ee 0xde448b8abb0099 0xddc59980210e42 0x35ba010c0190076) (w 0x2d5c22484e1008e 0x147422581e31516 0x2b646708069118a 0x35ba026cabb0dc2)) (q (w 0x11ac22481b3013e 0x147422584c51516 0x6dc05c8069009a 0x48c55d8ad90a7e) (w 0xd541ab86db0982 0x231a026c6e105f6 0x7c40f189a31652 0x229c0968928813f))) (q (q (w 0x1f143b98b1506ae 0x643708039013e 0x268c58b89a48183 0x131455185cb09e2) (w 0x1f143b889cd0182 0x1341aa81b7013e 0xe40678021012a 0x2ccc37083b1090e)) (q (w 0x13601d83770032 0x2384509862b1189 0xddc04a8355009a 0xec5998039019e) (w 0x2afc545404d8032 0x5642188529006e 0x23c5d8810c812b 0x18b4360808d09f6)))) (q (q (q (w 0x2541b640c18bbe 0xec413f809f058e 0x46e4bc86e10606 0x2ec40b480910219) (w 0x184c45386c109f6 0x28ec08d81b706d6 0x33c09981390182 0x1dcc3848b150632)) (q (w 0x1c844ff87710ece 0x150442c89790a86 0x130455d86e10db6 0x46e036803b1666) (w 0x177c360852106d9 0xc0c13f80711492 0x184c54540718dc2 0x1c4470811d8a3a))) (q (q (w 0x4e406080471492 0x25d437080cf0266 0x2b6429f806d10aa 0x1b6c1d8811b1332) (w 0x130401d8b330dc2 0x27343b98b150632 0x6439089ff0ee2 0xdf41bd802106ee)) (q (w 0x1b601c804d0e42 0x4038cc99050d 0x4d4545810d0bd6 0x621880950a52) (w 0x1ce400f826f12ad 0x13ec5d88b8d092e 0x177c06086c1026a 0xb8c06780011476)))))))) (q (q (q (q (q (q (q (w 0x642c897910ae 0x131455185b5086d 0x1ecc0db809f0002 0x116c38c836b0e6e) (w 0x150c42b897914e6 0x1b8436d8abb0a82 0x130430f803b1666 0x2c543b587810632)) (q (w 0x1d243b387730f82 0x6740cc89ff0ee2 0x2294290806a8003 0x6641d980011332) (w 0xdec1be806d031e 0x48c010804d0e42 0x6401c801b090e 0x17ac06f400186ee))) (q (q (w 0x14744c08a8b1236 0x13043708076803f 0x2c5c048803c8043 0x1d9c4e684af050e) (w 0x1dac3b88299043e 0xb1c3e28b57003e 0x246c46985eb03e2 0x14744c0811d1516)) (q (w 0x246456c802114ca 0x14bc258810b0466 0x6459986e10db6 0x73c263803b06ee) (w 0x401c80cf08e6 0x25c15f804e803f 0x9bc0f8879e809b 0xdc0268285050e)))) (q (q (q (w 0xec413f836d02b2 0x13846b740378606 0xf2026c44f0892 0x2d041448bfd1b1a) (w 0x3384026811d0c1e 0x177c2f586e115b2 0x346c01e404d8982 0x238c00e8bfd0c1e)) (q (w 0xdc0268a13118e 0x10ec54583d90bd6 0x11c25781f714b2 0x1f043b389cd09f6) (w 0x5dc5c0821f162a 0x1dac3b98771171a 0x1c841bd89ff05c6 0x3fc082801f1402))) (q (q (w 0x8cc0aa84ad0962 0x11cc0be80cf039e 0x2ccc37086db0a5e 0x131c01d83770032) (w 0x48c24380390002 0x7c43b38070803b 0x17ac48d87710cea 0x26041bd89ff05c6)) (q (w 0x1c8454588d30862 0xd5c290836b0602 0x244444a8ad90042 0x8cc0aa83031232) (w 0x1b6c29784c7039e 0x33c23983770dc2 0x1941d9819d0332 0x645998001003a))))) (q (q (q (q (w 0x7e01d801b0072 0x236c09080111739 0x280405a818b06aa 0x8637086db0982) (w 0x2e3427d8a130011 0x7c010872105c6 0x121c091801d031e 0x2ccc01c80cf0036)) (q (w 0x12b401d83770032 0x600084c708e6 0x2e32004c82b0cf1 0x6c20e401985c6) (w 0x4597401b8076 0x2f9a000c01b0076 0x65400dc12501f6 0x1ac200ec3b9076e))) (q (q (w 0xb1c2e3401f93ca 0xde00081510f5a 0x229a01cc3a70655 0xde01b888f155e) (w 0x1c8434582eb0f59 0xf60008151069e 0xdc01e8151114d 0xf64eb83b4806f)) (q (w 0x269a026c5bb09fd 0x14a01bc03702a2 0x41c4e1879307ca 0x25e442b83050d1e) (w 0x448c88ff12ba 0x5aa027c03702a2 0x27fc16f87210d46 0x35b2029c4871086)))) (q (q (q (w 0x1ae00083b7155e 0x12342458bfd08d1 0x159c35b85810c86 0x2a462089010bee) (w 0x1ed455788b31ada 0x3ec0928cad0f32 0x1f7440887310e92 0x1ac3c887930f2a)) (q (w 0x1b943aa88f311ee 0x1b60eb88c480d7 0xaf445f8a7d1681 0x14bc29c817d03ae) (w 0x140c270846b0aba 0x5544fd84fb09fa 0x24f40368473098e 0xedc0c78195033a))) (q (q (w 0x424381230772 0x2abc06781cf0dca 0x34b2036c03700d6 0x338431880530556) (w 0xe9c0af86d90172 0x26f44ff87210d46 0x121c091806d0f22 0xdc027806b0dca)) (q (w 0x2662027c6e51432 0x6c15a80d918f6 0xedc4638195057a 0x257400081d70772) (w 0x2c6200dc85712f2 0x7a401388c715ca 0x210c09286570e56 0x26f44e488110f8a)))))) (q (q (q (q (q (w 0x25e442b801b0f22 0x13c47f80cf12ba 0x7ac14f401b806e 0x462089ad009f) (w 0x269c4828ce1119a 0x31bc00dc0370036 0x246431a89a4806f 0x229c1b4801a80a7)) (q (w 0x54447f4037806e 0x2044cc4037806e 0x448c8b3100d7 0x212a036c03702a2) (w 0x2fc2038c6930d2a 0xcec19e85db09d6 0x1de0d580710e46 0x1f2c0a7850d1719))) (q (q (w 0xcf4135871f0e76 0x1c617180710676 0x67403884c51699 0x238468983b5032a) (w 0xec4429897512b2 0x33c00d86ab0002 0x1dcc3e0876b0f02 0xdc4ff89c30f26)) (q (w 0x10ec1e680768103 0x20423984c7187a 0x1e0410f87c1127a 0x27fc171876b0ee6) (w 0x48c1ab836b0e42 0x6c3558001090e 0x1de01b80cf039e 0x18c2010c3a70041)))) (q (q (q (w 0x2b6436b83a91432 0x184c30588410a72 0x2a2c49e802106da 0xec59983b10246) (w 0x100c00d40818606 0x131c00c88968123 0x244452802108e6 0x48c03b808109f6)) (q (w 0x33c01d801b1666 0x231a00cc06d006e 0x19dc52f85b504b6 0x67403884c5025e) (w 0x27c16383b5032a 0x1f043b58781019e 0x25743b887070ee6 0x270c3c9885712f2))) (q (q (w 0x238a036c00113fe 0xd5c390806d06d6 0x6401b801b0d56 0x6c3708019114e) (w 0x6e07283b88033 0xee400d8bb50f21 0x42c12b401b8a0e 0x19cc3f5800105d2)) (q (w 0x1b60648548806f 0x23fa038caa113fd 0x6c4d3406b80d6 0x1de00081990192) (w 0x231c4b180531345 0x403b86e104a2 0x14e63d81510032 0x1e3c09489d91b3d))))) (q (q (q (q (w 0x16ec11583b5007a 0x14c48c88c71ad6 0x640cc800118f6 0xf60a889a502a2) (w 0x447f82c51231 0xf60a88019007a 0x24644cc8037134d 0x2bbc01bc01b15de)) (q (w 0x6640648151007a 0x2462029c0010032 0xf4029806b80d6 0xf619c81510002) (w 0x3240cc8001006d 0x54401e8aef0032 0x544000803d00d6 0x141c2fb8c58806f))) (q (q (w 0x2e5433d8225044e 0x35ac26889d50cfa 0xec00c819918f6 0x40c158403d82a2) (w 0xea46b585c51622 0x2ccc0958a1318ce 0x121c09189a7083a 0xf4577801b0076)) (q (w 0x640cc80c902a2 0x14e01b82f30002 0x447f8d6b00e1 0x2ccc50980210e42) (w 0x2bbc00d8053134e 0x48c0a88037007a 0x6406481990002 0x194439a40198076)))) (q (q (q (w 0x1e444ec88110642 0x205400e401b8f1e 0x43f287df0f2e 0x141c20d8938803b) (w 0x13439a86b70d16 0x2c0c4d789b30bee 0x75c3c88811188e 0x107400e8b6d119e)) (q (w 0x219c0008b650cfa 0xec266896d1312 0x133459d401d8032 0xa7a01bc0190076) (w 0x219c00081d7019a 0x6401d896d1312 0x13c4d7403d819e 0x233c01e841d164a))) (q (q (w 0x400e8907006e 0x348a00ec0190076 0x22bc62389af0bee 0x1e444e4881100da) (w 0x744d0800103ae 0x6401d8aaf119e 0x463789b48003 0x262000c0190076)) (q (w 0x1f044e68d251522 0x26cc02187730ee2 0x138451e8a19135e 0xf44da841d1666) (w 0x241c0678aaf119e 0x268423984c70002 0x26a400c803b003a 0x1092000c0190076))))))) (q (q (q (q (q (q (w 0x7cc67540198da6 0x230c66f88c6803b 0x2dbc0f78ada806f 0x9d201ecb6f03ba) (w 0x11041428287037e 0x17fc35b86b10232 0x2fc05740438bea 0x263a027c8bd0612)) (q (w 0x14e53d800119c2 0xde0298001006d 0x279a035c4db1479 0x28a2038ca8113d2) (w 0x30fc10c80071182 0x30fa03bc2f30aea 0x18242c940818406 0x129c12484a48123))) (q (q (w 0xf43b28042812b 0x116c1c1819d0ebe 0x2c141f289b7077e 0x13c0f78cba807b) (w 0x1b7c37285448087 0x6c40d1864c809f 0x7140e4832a812f 0x2a634f8c90813f)) (q (w 0x2bb4100821307a5 0x2d634582a8815f 0x2e607a847f17b5 0x25205fc4bb0459) (w 0xbcc07a88f509b6 0x30fc53d8218812b 0xf5a060c00b002a 0x13a066c2f31a5e)))) (q (q (q (w 0x28a412380870752 0x129c26484df00ee 0x141798c3f006a 0x178c2bc80cd0412) (w 0x30434f80a90cce 0x128452f407785e6 0x4418b82190172 0x3d404a8077000e)) (q (w 0xd94292851505e6 0x21e179852280ef 0x256093846f048d 0x2543d2824304ed) (w 0x84c0a386171452 0x8241798c3f0056 0x80400c402b810e 0x30fc33d809f038e))) (q (q (w 0x146c29380f50056 0x19840b68365069e 0x1a424c847f08f6 0x149428a80770cba) (w 0x1004333401985e6 0x482015c4a911ea 0xcbc23d849b00ba 0x71405f83ab0e9a)) (q (w 0x3d418b8011013e 0x8641f182f31a5e 0xc5c01a836514f6 0xaa02ec0f505e6) (w 0x8042c5805108fe 0x3d418b801900ba 0x6463182f31a5e 0x180c57d401981ea))))) (q (q (q (q (w 0xddc2978d3c8057 0x2c43f1822107e6 0x1f9c5088d0716aa 0x2cac34b864c80bb) (w 0x25342fb8d8080d3 0xcec14d86c880ef 0x205404e40958722 0xc3c1b589c3129a)) (q (w 0x2a647880bd01f2 0x1cd46c0881f1029 0x1b0205cc6850bee 0x1a628c8a8700d2) (w 0x1b84634849d0d81 0x1dc18740bf9666 0x2fc47880bd03aa 0x86c0e581c9129e))) (q (q (w 0x15f410b828d0062 0x22e42de831514f6 0x16f405c407794f6 0x2a43268069129a) (w 0x87414680770d86 0x2f40ea857d042e 0xc5447881cf0062 0x2522018ca7b1172)) (q (w 0x2232018c0310116 0x1a601d89970002 0x2af203bc5cd1779 0xb8c4f840a985e6) (w 0xee40c98be68173 0x67a05fc501076e 0x9a2060c2d1057a 0x1dfc18f833b0442)))) (q (q (q (w 0x3542066c2e90f0a 0x3660f182e10456 0x193206fc79d0f6d 0x2e544a786691656) (w 0x39650e894b09ce 0x189404e824d179d 0x253c3348d0f1a42 0x251c50e894b1992)) (q (w 0x298445c80e5129a 0x28aa072ca571292 0x253a081c2cf0576 0xbcc434410d826e) (w 0x3243e084968233 0x32628386af1032 0x3ce07983ef0955 0x43637586e10219))) (q (q (w 0x309208dc1171401 0x144c255411d8d22 0x2b0453a86070062 0x144c5ac403187ce) (w 0x172c01886610ae2 0x2f4c27a804e8063 0x7342d183430c3e 0x1a8c01c81130442)) (q (w 0xbec08d83a71402 0x160c32a81ae809f 0xd5c44c412193ea 0xc3c17180c71246) (w 0xf542514127860e 0x54005801307a2 0x42c4c34129885e 0x4b62fb83ce8257)))))) (q (q (q (q (q (w 0xfac5158be702c5 0x9b2097ccad0a02 0x1b242ec81bf015a 0x2540128acf067a) (w 0x260c3018a6c804b 0x4c61d18a14815b 0x73c17186910e45 0x41608287a0826f)) (q (w 0x17d40da80fb1685 0x5462b78b1a829f 0xaa0a9c06104c5 0xae40887dd03ce) (w 0x2ba20aac6111819 0x27f4358415f8b96 0x4fc1514163867a 0x269209fc10f05fe))) (q (q (w 0xcb20b4c8891992 0xbcc008810f0d72 0x5de37789a482d7 0x5de0bb8b4f1349) (w 0xa1a0bdc5cb0b29 0xb242338445004e 0x1e6438f80670a12 0x1f3c3ea82710e02)) (q (w 0x2b3c07080950f9a 0x1e0450887690a6a 0x20640a4814b029a 0x2aac0b1880f1036) (w 0x17fc34582e915ae 0x17fc4094027871e 0x256000816880cf 0xec4d98cdf1349)))) (q (q (q (w 0x264a070c1771296 0xec4d980e1012a 0xcfa04ac1771296 0x7540af40e185c6) (w 0x13741144149817a 0x5de269862e82d3 0x73c5518a450c99 0x6161ec8b7682fb)) (q (w 0x68a0c3c37903ad 0x18408b817714de 0x26f43738b4282ef 0x62e2808cad07d6) (w 0x280c0eb881b0f22 0x279c0128306832f 0x963c08a110eea 0xec3e98cc9002d))) (q (q (w 0x6ae0078005001a 0x45218cdf002d 0x21404181ab0146 0x3401d87d300f6) (w 0x2d3a002c00f000a 0x1442388590dde 0x8442b88492800b 0x3e27e8142801b)) (q (w 0xfea03dca230129 0x15bc04a40838b36 0x28e2d68094810b 0x2520a1c5c10129) (w 0x172404a41ab8b8a 0x6ce2e18094835f 0x2520dac23b0129 0xfe404a41b78aee))))) (q (q (q (q (w 0x6f657680948373 0x2520dfc2390129 0x11c404a41c789e2 0x72e62480948393) (w 0x2520e6ccc10129 0xce404a41d3990a 0x7ce106809483b7 0x2520fbccf70129)) (q (w 0x2f5c04a40a18142 0x8362d980948413 0x2520fac1f50129 0x29c404a421794d6) (w 0x86e46e80948433 0x25210ec5610129 0x320c04a42258b5e 0x8a65a48094844f))) (q (q (w 0x13a116cb510129 0x2bc04a404f8b36 0x54e0a98094815f 0x2520a8c1510129) (w 0x166c08c4095943a 0x5ae2cd816a8233 0x8ce174837913b5 0x8e6328865716d1)) (q (w 0xc343b989c30be1 0x8e628380d30472 0x186208fc11f097d 0x10ac1b086790b96) (w 0x143708a8b083e 0x8f626d81288477 0x8ec40080011016 0x1420f84290856)))) (q (q (q (w 0x337c18980fc8477 0x140c640fd8fa6 0x107c214842b0c3a 0x3f600280fd0fa6) (w 0x4a407c851b002d 0xf44214842b094e 0xc0c09183d5083e 0x136c00280011016)) (q (w 0x8f2094c0011016 0x10ac00c8cdf0a5a 0x1fec355841f0852 0x1f4c000880b0252) (w 0x47a0c6c0050076 0x337407e423d8992 0x249c3f6852d0332 0x10a468684a7017a))) (q (q (w 0x1fec355841f07a2 0x8f43fc810b0252 0x48c000880b0076 0x1440183d307aa) (w 0x906000880b09b6 0x3f427d8a070459 0x5c68684a70dca 0x6344018241098a)) (q (w 0x1fec09183d507a2 0xdc000880b0252 0x3f6002803b0fa6 0x7ec3fc82cd16e9) (w 0x6044b3823b047a 0x48c21583d3010e 0x31a434b80011016 0xf5c1ea80fd100e))))))))) (q (q (q (q (q (q (q (q (w 0x1401d87d3006e 0x149c07c8bda810f 0xec3e980870476 0x201c09183d507a2) (w 0x14000880b01fa 0x2140a18594810f 0x236002808c81f3 0xe7a07ec0050e99)) (q (w 0x141ea4129800a 0x63600283d08303 0x1620fdc0050afd 0x142ba4059800a) (w 0x7d600281f4845b 0x89a0d1c0050345 0x140284227800a 0x25e002809680a3))) (q (q (w 0x5da0b4c00502d1 0x2f240ed4005800a 0x3044463417789a2 0x8ee17089ed1a6e) (w 0x26a211ec7c51109 0x44a382419876 0x8f44e1881515ae 0x2c5c0f885f70356)) (q (w 0x1b9c3744243910a 0x2d0a122c7751256 0x14041f5812f0516 0xe04122881b195a) (w 0x31820cbc1970706 0x342c6304247883a 0x2c5a124c2470076 0x1c842b381370fb6)))) (q (q (q (w 0x11cc33c834b0356 0xd844718b311332 0x251c4c7892d1346 0x268c2fd8ac8826f) (w 0x172c0d588e305c6 0x8446383610e42 0x19448c8a130cf2 0x2ccc4a3898f1332)) (q (w 0x92409b89a9110a 0x26a45d08b31134e 0x8612489a7026e 0x73c0118ba11351) (w 0x844d38001110a 0x1072010c249131e 0x263c0108a870046 0x860e789a70492))) (q (q (w 0x8e1e18cf500b1 0x1961be81930771 0x4de0db82fd0ccd 0x25fa0c9c60715c1) (w 0x6ac33c42498996 0x23fc1ae89a6849f 0x2cb444240218042 0xec20e898f0002)) (q (w 0x10746308021128e 0x8601089470076 0x2be05780e3044d 0x27540418a5f0081) (w 0x26a2020c123039a 0x1020e6c03b00a6 0xec4d4404189b6 0x9560d5867c84a7))))) (q (q (q (q (w 0x2c04140425789b6 0x842fb8947059a 0x11e212ccb8311c6 0x1d642c0887b1816) (w 0x1e4c28487dd1022 0x17dc5058c590f22 0x644538a73059a 0x25744bc82591232)) (q (w 0x16e42b384870042 0x151c4a38053118e 0x14e02089a304ae 0x1f8c117817f19e1) (w 0x284468380b1023a 0xadc40781df0fce 0x34ac39088e30592 0xd141ac8d2115ae))) (q (q (w 0x19a4342885712f2 0x842fb803b128e 0xd64471411d8c4a 0xec4a3811d0322) (w 0x1044d180531352 0x251a020c4db04ae 0x1044c7800119d2 0x1fcc0364053918e)) (q (w 0x180c471411d8a0e 0x31ec4cc83590a56 0x251c1ad88a7098a 0x1a14020898f0002) (w 0x14c52f89a90042 0x17fc08e4053918e 0x25744bc8919004e 0x26a4334868510ae)))) (q (q (q (w 0xd1439085cd1876 0x238c010835b114e 0x263c000894706b2 0xa405940278082) (w 0xf141e08267065a 0x9c59482f30152 0x14c4d185cd0416 0x251c463835b0246)) (q (w 0x9e020898f0002 0x86c07c83d90191 0x13141ad88a70416 0x118c342894703ee) (w 0x4463802703a6 0xa60108041131e 0x14e0ed811d1331 0x1a1401489a30bee))) (q (q (w 0x229c01381d308c6 0x251c01088c706b6 0x9e020898f0002 0x1044c780530041) (w 0xa41ad88a68053 0x263c00089470bee 0x1c82014c0210082 0xa4029c68b068a)) (q (w 0x263c00089470042 0x141c05640298082 0xd6c1ac88a711c6 0x251c01080530153) (w 0x9c020898f0002 0x2a401040278052 0x1b44ea89988053 0x17fc35a88150f7a)))))) (q (q (q (q (q (w 0xd6447180271346 0x141c1a287210d16 0x44a3835b114e 0x9e020898f0042) (w 0x2212020c10f0231 0x14e529802709ce 0x231c5968a2f08c5 0x1f943ae8027110a)) (q (w 0x298401089a31a12 0x7546878027110a 0xdca054c0211346 0x43c098813f1402) (w 0x84355820311f2 0xc4418a8027110a 0x83c0278372815b 0x117c00b8d231ab6))) (q (q (w 0x24640568b2d0082 0x1f7c3f388150152 0x343c68489a90fb6 0x221435585670b6e) (w 0x842fb81d5004e 0x3192020c0531346 0x10404a404f9a46 0x8ca020c027110a)) (q (w 0x63c1e389471ad6 0x174433d8147118e 0x296c273809500ae 0x1c840758c3f1232) (w 0x312c00b81a705ea 0x5e01388850082 0xd642838a07128d 0x10601088e30f5a)))) (q (q (q (w 0x13e010804f0d6d 0x271c374814d02c9 0xddc03140538df6 0x52c391816312a2) (w 0x10448c805305e2 0x141c05e87210d16 0x189c18b81e5069a 0xf6c47187ad0c42)) (q (w 0x16044c1863d03aa 0x1f7c3a481ed1a12 0x205440b87e70e86 0x35ac027880f1036) (w 0x215c4ae8979128e 0xbdc0dd8027110a 0x842fb85bb0496 0x1064d18567002e))) (q (q (w 0x151c01486851351 0x844d184e70082 0x2662014c027110a 0x294c26284d5175a) (w 0x1acc020c8150f7a 0x39c4538507017a 0xbdc0148201062e 0x5c0108027110a)) (q (w 0x238c0208932809f 0x13c3458721069a 0x2f407388a70a0e 0x840148201062e) (w 0x5c17b8027110a 0xe9c00c83728053 0x277c19589a908be 0x2a44d189191a1e))))) (q (q (q (q (w 0x75410081fd038a 0xa44c780ef062e 0x9c44280210d56 0x221200bc01705ee) (w 0x231c013802994c2 0x9c4428095002e 0x9e382830c802f 0x2ca2020c08316ed)) (q (w 0x2b5c027c3b108c6 0x2044029c0210bfe 0x27cc46389f11346 0xb844718779137a) (w 0x2a44db89468153 0x2a64ec878f11c6 0x17340e68a5b1109 0x2c43148230815b))) (q (q (w 0x2b5c4078a110d92 0x251c02786850bfe 0x2ac0018753015a 0x268c0f781dd118e) (w 0x27c418389f30612 0x840e7895d10ae 0x270c40a80528007 0x73c19084cf0006)) (q (w 0x1a14364405385c2 0x28c30f81cf0042 0x50c2678221010a 0x50c12082e1160e) (w 0x284402988c7160e 0xc8426780030ed6 0x2662029c2e1039e 0x2212051cd69038e)))) (q (q (q (w 0x6ac22f80a31472 0x273401088c71306 0xc8426780030ee2 0x14c4d182e1039e) (w 0xb8461a88e30152 0x238c05480531346 0x30d401040a38042 0x2ac22f8a388157)) (q (w 0x35a418d40ab928e 0x3fc0d780ab110a 0x73c19084cf0442 0x251c02989a305c2) (w 0x180c0f880a3194e 0x844a380531346 0x133c0018771139a 0xb840e780a90642))) (q (q (w 0x270c3c989b711c6 0xb8419088e30006 0xe05484cf039e 0x34dc11d80d30351) (w 0x118c541881b0eea 0x2844c784e70cfe 0x844a382e1035e 0x196424486b480a7)) (q (w 0x229c1a489310d16 0x32fc69b898f01a6 0x27344d48775102a 0x342468787e50fbe) (w 0xb840e780530ace 0x7c401085ff128e 0x14c53f89a280a7 0x24c0bc405391c6))))))) (q (q (q (q (q (q (w 0x20544c78287077e 0x270c05087670f26 0x7c44f88d890ee2 0xe0c1c08a7f1346) (w 0x257442b8053058e 0x17fc00182e112f2 0x2bea029c02111c6 0x78c4d180a38b7a)) (q (w 0x2a601088e30bfe 0x30ec03d85b501b1 0x2ae4d4894708c6 0xe0c0cb8ab50fc1) (w 0x2b5c14c80a90156 0x1e4c40a8283050e 0x1dc44e18767139a 0x231c0f18ba50586))) (q (q (w 0x25e44ae885700a6 0x8447185ff0006 0x57c4c740538246 0x1dd41848843017a) (w 0x251c0278ad71036 0x7540f188c7039a 0x221401085ff05c2 0x73402789468153)) (q (w 0x5fc04981a0809f 0x263c11c880d01e2 0x94403584c51332 0x25e442b84630cee) (w 0xf42e588850042 0xb0c14182870532 0x205456b804f118e 0x270c10f87670f26)))) (q (q (q (w 0x2a4183876b0ee2 0xb844bc895d10ae 0xf644280210bfe 0x13e01085ff0145) (w 0xdc0d78c3b128d 0x2b5c4d4804f118e 0x270c4e68815194e 0x268c0f889f10ee2)) (q (w 0x17fc0298885007a 0xc170802111c6 0x34c2838b8c8007 0x1c9417386f2806f) (w 0x7741f089ef0f36 0x8f452c81d503de 0x205428187750f7a 0x1a1456b8b691036))) (q (q (w 0x4239867908c6 0x13444c78999019e 0x257442b857d09b6 0x238c2ff8885039e) (w 0x8f201ec4c50042 0x136c4c78243139e 0x13e4d181f10042 0x13a01ec8e3007a)) (q (w 0xf6471803d0b96 0x842ff85b50241 0xb8c498404f83e2 0x251c231839d186a) (w 0x16dc46381b5039a 0x842ff81210b7a 0x2464027867f03e2 0x13c52989a2809f))))) (q (q (q (q (w 0xc471803d110a 0x139c1a081208007 0x7c401085ff0006 0x343c12a403d91c6) (w 0x14e52b89a2809f 0x7d2001c003007a 0x11a201ec1af00c2 0x1ae21983df01be)) (q (w 0xc051c01711fd 0x266423980368007 0x2a617f8da4806f 0xa2055c27d051d) (w 0x5bc0604029839a 0x1a2c5808163003e 0x2b60878a00803f 0xa4058c35f128d))) (q (q (w 0xd1c00140b38006 0x206a064c029128e 0x73c345880f004a 0x57419e402585c6) (w 0x209c3ba878513ce 0x366171868b1466 0x32a401780910155 0x308c04780770b9a)) (q (w 0x54406c83930722 0x2742f589a3040e 0x270428083eb195a 0xa44a382d71502) (w 0x229c06489310006 0x282017c0210166 0x268c0f0874f1a0e 0x30c0ea888502d2)))) (q (q (q (w 0x279c56e80c701a2 0x1f9c3ba838f0722 0xbc407881b004a 0x23fc171876f131e) (w 0x9fc4ae8857002e 0x24c434580030496 0x2cc45380210192 0x134401b40259352)) (q (w 0x29ec33f898f098a 0x2cc45380210ba2 0x9401486c308c6 0x24c400b88ff05c6) (w 0xb4c04640258192 0x2dec013402985b2 0x72c008811e804f 0x405840118372))) (q (q (w 0x1a2c3b788a70006 0x263c00b88ff05c6 0x313c029402f8042 0xbc4428025118e) (w 0x5c47f82e30d16 0xd1c4a3402f8042 0x24c44c78003022a 0xd1c4984037805e)) (q (w 0x23e001802f00ef 0x1d74048caad00a5 0x23fc0128d6b118e 0x22141958221002e) (w 0x263c04789470002 0xbc49882fb074e 0xfda050c0371352 0x1d425a846915aa)))))) (q (q (q (q (q (w 0x11cc0b9839b0a6e 0x231c096805280eb 0x23fc0008885004a 0x23c4a38021002e) (w 0x3546474053931e 0x26f406287870e8a 0x14c03a83bf0f22 0x1e8c3c587cf0f66)) (q (w 0x2d0c3d786fd0f4e 0x206c07d8125195a 0x3fc05087c90ffa 0x246408d8a011332) (w 0x231c4bc895d10ae 0xdc4d4802f1262 0x444280251ad6 0x5c47f81cf131e))) (q (q (w 0xde04789470042 0xdc0cb8353114d 0x23c4a3801711fe 0x257442b802f1262) (w 0x231c001802112f2 0xd4c498402f804a 0x65c4538003030e 0x215c01288c70042)) (q (w 0x72201bc97912ba 0x57c4d140538bd6 0x2dbc4f680bd03aa 0xdc3c889bd1396) (w 0x28c012802f118e 0x1d6408818a806f 0x242047c3530005 0x5cc4428af1053a)))) (q (q (q (w 0x75c1df8a0b02b6 0x229c03a87910eae 0x5c01d88ff011e 0x25e44ae8857066a) (w 0x946b588c70042 0x206c0974017806e 0x1e445f58065048a 0x215c45380a300ea)) (q (w 0x94463897912ba 0x19601080171262 0x66017801904a5 0x1d64f3814915b9) (w 0x23e35980db0d61 0xb8c62789a3005e 0x19400c88ff0d16 0xdc48c80171262))) (q (q (w 0x2460108025118e 0x24440d877500e9 0x23fc1718c4f1346 0x24c434580650032) (w 0x8401b8919002e 0x5e0178025118e 0x313c4d1815f005d 0x279c05e868b05c6)) (q (w 0x231c0108add03aa 0x20540474019804a 0x313c4d180191386 0x94463868b05c6) (w 0xc03b8021005e 0xe52001c017128e 0x7ac09040178c3e 0x28a00cc5f70b7a))))) (q (q (q (q (w 0xe3c06640038006 0x9652f88b88043 0x5f2017c0191369 0xde2e884e7148e) (w 0x1bbc4c4803b127d 0x1960018b4f0dca 0xa03ac4e50005 0x6bc52d40779656)) (q (w 0x2462708002811f 0x19e4050c6eb0005 0xa058c1ab0147 0x1b9400140b389ae) (w 0x3260d68002818b 0xa066c4cd0005 0x146400140d18dde 0x36628d800281ab))) (q (q (w 0xa06dc5170005 0x14ec00140df8a9a 0x3c62ab800281d7 0xa07cc50f0005) (w 0x6c400140fb834a 0xe2ae80028233 0x25a076c4dd01d9 0x6ac008407f80fe)) (q (w 0x25e050867a8023 0x82c10980ef1a99 0x6f411384110816 0x50c05980af07ce) (w 0x21bc00088d6815f 0x26c5b1832e8237 0x12c09a813901fe 0x46a025c75d0e16)))) (q (q (q (w 0x85204dc0e706ca 0x136c02f40e7802a 0x196c2e585910d76 0x17e34c869b07da) (w 0x2c8a086c6ed0219 0x6340bd411d8cb6 0x183400980150016 0x1a6c34c865b023a)) (q (w 0x4742c68a76823b 0x45400580151002 0x4c599805f00e6 0x17e34d86990c1a) (w 0x1bfa039c06512a5 0x1945a1411580ca 0x1e60328078823f 0x142a092c0650e4d))) (q (q (w 0x194084412d80ca 0x4c60328ada8213 0x1ba209ac065033d 0x19416d413980ca) (w 0x5460328c2a8293 0x271a044c0650111 0x19405f415b80ca 0x4be032812e817f)) (q (w 0x53a081c0650205 0x194060414f80ca 0x7e032801e8183 0x1a6c34c8b4701cd) (w 0x4c0284065823a 0x196c2e58b470b22 0x17c08e869b0d32 0x47403281ff00bf)))))))) (q (q (q (q (q (w 0x194100805e80cb 0x1734051405f823a 0x3e41fa405f80be 0x3e44dc406581b6) (w 0x1a2c4f540a388fa 0xde45a981d681b7 0x24433d40e785d2 0x52c0a6815a81f3)) (q (w 0x52e17982d4823b 0x321a0a6c0d50d81 0x118c33d415b81a2 0xde41748b8a82bb) (w 0x58e2e78a7482bf 0x4820b4c1cf16fd 0x352418b412183e2 0x12ac0a38665005a))) (q (q (w 0x1d407789f9094a 0x664283888d132e 0x13ec0c78365115e 0x26bc00d81d6805b) (w 0x2484589821106f2 0x1f4c08781111896 0x5040a380ff00ae 0x107468a88cf18f2)) (q (w 0xd3449c80750cf6 0xde450789208037 0x233c09d81d706ee 0x27dc40d87971a2a) (w 0x7f418b80ef132e 0xd94457801b05ee 0x10741a689390d16 0x2d82088c0750cf6)))) (q (q (q (w 0x20c20685f708ca 0x295c0d583d9135e 0x16d44d08473092a 0x45c0c389208283) (w 0x1ef408881450282 0x27dc40d88150f2e 0x3bc34582cd132e 0x24e4457802d017a)) (q (w 0xd341b2841d062e 0x19ec33e82f703fa 0x233c0c780750036 0xd94457401b9a2a) (w 0x6e00d888d0332 0x172c0d58d87135d 0x241c47582e30cf2 0xd2c1ae83611272))) (q (q (w 0x14541fa402d936a 0x180c09041418a4a 0x5be03a8bc28243 0x2320bcc47f0301) (w 0x97a07dc11901f6 0x162011c02300c2 0x68c0308ae319e6 0x2acc2738023046e)) (q (w 0x139c04184468047 0x142e88a7b14ae 0x16011803d00c2 0x238406982e3137d) (w 0x23f449788a51336 0xf648989068047 0x16c3fc82fd0545 0xec4d0405580aa))))) (q (q (w 0x4fa0bdc005128a 0x29c5c9413f8c66 0xb72053c041036a 0x6fc0a98219040a) (w 0xa8c3318005036a 0xbfc17e87f90082 0x1060bd80a70546 0x5ea053c0c50cf5)) (q (w 0x1145bb413f827e 0xdc47e40418082 0x1602022c367006f 0x159c2fb868b0986) (w 0x1144cf41538b6e 0x295c4cd892f02a6 0x1160da804107b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,1153043565163249824),(2,106115154387097),(4,140754535039016),(5,128657491853445),(6,1058471819668267181),(7,12544348970109601751060),(8,559614187684296881913526943846),(9,128657491853459),(10,128657491853475),(11,34897455253722883552367432703341379125680617627654),(12,68726255165481),(13,9371761236093218332705),(14,119989614136321549866778630),(15,20771378095327450528794760276015775750),(16,71949049537185222856844539136833970231),(17,4624919284191087214069326908407893),(18,118760141226024),(19,309517654655852345187541221396),(20,97318390276254),(21,15385147564608570368041),(22,1153061155536617596),(23,9372080965826560565289),(24,9335083944373252522048),(27,9335016370584679555158),(28,1148520721599053990),(29,1040449),(30,107603769702433940384309349),(31,95668116070537),(32,7896089269691309301846),(33,119997251088368066158075910),(34,529894558617042384546620973142),(36,89464347790447414392070149),(37,8782736498236588034707411622330385),(38,1603338098971090985),(39,972847346889826340),(40,108312969625746),(41,125905088127078),(42,631414104319162846296560181334),(44,106114751733918),(46,1022603762376907477296203227237),(47,16980599013),(49,968378385771700377),(50,1144042963045359742),(51,13577366645383625023529),(52,139652205051969),(53,378346903550689284),(54,12544348967910376710169),(56,563000534916046868),(57,309517956370640773950334025734),(58,1777817),(59,2072729),(60,1823983139865886726),(61,17181745254),(63,1144002826306986102),(64,824258249222332564),(65,14362927207),(66,15369789542),(67,729663412841750553),(68,1072086601833347573243160272902),(69,1876181),(70,11678236816),(71,11342651494),(72,217),(74,1253478),(75,2072792),(76,13134568225872584024105),(77,7084364962158684577836),(78,208915733127269),(79,104465886912675),(80,2105597),(81,125908779991253),(82,9482567811772752035991),(83,2089176),(84,100616455266451),(85,584378427566128469632441680012),(86,1148520721598849171),(87,125908377051238),(88,2072678),(89,1777877),(90,4612149944718304059433),(91,11400511223751936237593),(92,1387164214527172653),(93,7859114700806403817619),(95,7708107968794513469805570184945670),(96,19646852498292229881921542),(98,2105599),(100,12953329821),(102,1777879),(104,2105537),(106,16980353237),(107,1703885825975744321955822492098566),(108,14832803997),(109,4612172457768638652436),(111,17248805085),(112,11585104749883287748634),(114,12886155328),(115,463906499706937385),(117,17114587351),(118,120960574496901),(120,17248690337),(121,8449599696438547423365),(124,256),(125,11678261401),(126,140200551833744),(128,257522056795314166893839196185),(129,262470491963644311155090112518),(130,7951551351285401217082552576319507),(132,215421515808933400127878594564),(134,1157564206682734645),(136,628928250233604851184629170241),(138,1783450743219552262),(140,10805780625),(141,864785696656367660),(142,2150123604822501335320604474130436),(143,1783483732595408962),(144,563007134804385837),(146,973128469113632278444939690020),(147,93096623027554059869782041),(148,106115691372688),(149,26296534919090384933167124),(150,32039965719555534158839836),(151,7708107968794144530410048858595334),(152,51176616607988650182734148460234194948),(154,13903864545800483934175238),(155,1126015367845797990),(156,14610114065644726231046),(159,529893651406119293316962082902),(160,9371999953267587260542),(161,15638241382),(164,30529029805961730265759748),(165,1148518522441425049),(166,1153060609606910165),(167,14611532742961547198509),(168,6247232241761881723086555094056966),(169,563006585048694843),(170,8449590678241492107427),(173,1581225),(174,14496546880),(175,3210026235240525332505),(176,1387164214527172649),(177,1031448573777354916),(180,1396146124611698710),(181,6752323574879495544935),(183,92919471218836),(187,15237978994261219033189),(188,117112149655684),(189,9371909860381366100054),(193,1144033615250096281),(194,108862993801285),(196,100617260679327),(198,108312768168068),(200,572013784303247401),(201,1139539913710674089),(205,175926222757905),(211,815249400096039045),(215,15637749862),(217,128108473950310),(218,100616656707686),(219,15235047526),(224,1144017121837039644),(225,125908847075437),(227,17181630566),(231,974901),(233,17181253734),(235,175926223028265),(237,1761382),(249,8449369985366539518054),(252,972895180410650705),(253,1125997774250328196),(260,130857052069990),(262,8781668110260619231334),(267,75566313294082264026914918),(270,1031424931995656294),(271,3383639),(273,125908847075476),(274,963870936511217766),(276,855784546461098086),(278,9224331403093154742421),(287,7084009138749754892311),(291,14295220348),(292,7933059319032997683348),(295,2097254),(296,17181745367),(298,1769574),(299,1744998),(337,9408663734191557648528),(458,34897455101275552323140190044093742336648392548358),(498,175926222970927),(501,208915598516253),(504,1026937276964839556),(515,125908847091925),(519,104465886945443),(526,17248010364),(561,17248010304),(564,184723389906960),(577,13134568224772870971428),(640,208915598630941),(722,886463599936530901493638414374),(781,824256599149428880),(839,1387155418165714969),(871,103367511432038939215175702),(883,119997251088368065889673222),(901,3547417),(902,15237402452140222726169),(912,1523770),(913,15237560108916392214578),(922,208915598884965),(928,11585104753182225391642),(929,3547421),(932,3481969),(933,1396149973036736534),(944,1053962173263904832),(947,3481901),(948,3547437),(954,3547445),(957,3449143),(960,3383611),(961,3416379),(971,3547457),(977,3252551),(990,3449173),(992,3514709),(1001,1144003375592931454),(1004,779215655408902277),(1006,3416421),(1007,3449189),(1008,1441187617906696224),(1009,1720444884832018526),(1011,3383655),(1024,864780198695960640),(1026,729666712316706840),(1032,3416445),(1053,49183545415209925350475182844405882886),(1118,14647012061241271173124),(1159,279253417023684628),(1170,32644797613773472068378665),(1211,7969817696441138856084),(1243,175926223028269),(1246,3416373),(1248,208915598770235),(1249,3449141),(1253,169328482099220),(1254,3481957),(1258,1876183),(1260,3383607),(1262,141304223744064),(1263,17181614233),(1264,24482445096286304323436550),(1284,572013781484757033),(1285,1441187617638162457),(1287,104465887043734),(1288,3383679),(1295,1126025815018324131),(1305,1720444883556614203),(1311,309516445619203623138613297164),(1318,92919873962120),(1319,959367336212717704),(1321,1876184),(1323,1876121),(1325,1900697),(1327,1769641),(1329,84122707067016),(1332,13134644787066249322537),(1341,1745065),(1343,15369314457),(1344,208915598639163),(1348,11806208973589176516640),(1351,1148518522240098454),(1355,7896030720147173081237),(1369,17181253785),(1371,9371810715761507786807),(1378,1396185707433091094),(1379,37782326356633139330547744),(1380,3984960646211776692265),(1381,574473094970082793244553552008),(1384,107900466539568310081847304),(1397,8560320698775009304709),(1401,17181442112),(1414,968374537145335961),(1417,139652339515511),(1423,93096659763450305191419924),(1427,864790644794064940),(1430,2097305),(1433,16980598910),(1439,139648245415976),(1445,139654956523646),(1452,125908847075538),(1454,11437373172956055093273),(1456,4612235516962534981680),(1461,11363649243207575085076),(1467,108864805871769),(1474,10920927384338698674184),(1482,17114833112),(1484,1387141124380196884),(1485,1044931881915957393),(1497,11437445230550093045801),(1508,1022603762377029074486142230629),(1510,13208400242012121243686),(1512,129757741859029),(1527,7896030721796641939608),(1552,1441187617638129681),(1560,1711436583582261277),(1566,12544200349122673451028),(1567,100617461989524),(1573,99516809420947),(1574,4612235516959112183844),(1583,16980353240),(1584,2097365),(1587,17114833128),(1589,1062977070777917636),(1596,9371761230047717007486),(1597,1761449),(1600,13577299091390623776813),(1603,2097321),(1605,990910679573217413),(1606,1144040213930033192),(1614,9482702919763586662558),(1622,25502392427),(1635,15369699497),(1658,855784545655709849),(1660,1715941283929563174),(1667,1612358492500041766),(1671,572025879065829412),(1674,17047036030),(1676,37783433264874648796110873),(1684,55314923860285404409012272),(1685,563017030543646756),(1693,1153061708312830135),(1696,102816619552937),(1703,815249400431583365),(1706,141299459014710),(1709,208915598860396),(1719,972895181216448648),(1738,90673421260580225223573545),(1745,1387137825308483604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2208248 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2f3430f80c51a75 0x17dc2c087db0fce 0xd5447e899f039e 0x1041ec8045069a) (w 0x6d42db85670442 0x295c4cd88e102f6 0xa407e8cf4808b 0x634022825f0fb2)) (q (w 0x1040bd805500a2 0x1bc055402991c2 0xfc2022c423089a 0xdc2003c007149e) (w 0x11412e820318ce 0xa8c02d82d9000e 0xbfc05680a9027e 0x5ec00288e10052))) (q (q (w 0x296a014c04114ae 0x37405d404584ba 0x2634625802280df 0x10840ab804500de) (w 0xa8c547805b000e 0xbfc08780ad027e 0x9fc0208a5702f6 0xda003c1b50052)) (q (w 0x266c0a9899f1a9e 0xd4401b402387b2 0x1e8c2d24037933e 0x24bc01b814f1ab6) (w 0x1f7c3f388150046 0x16dc2fd85810fb6 0xf644ac83e9131a 0x6d42b382210052)))) (q (q (q (w 0x1c0c68a571336 0xc9c53140238082 0x1540c680330046 0x1e020817b000e) (w 0x2a402a80511499 0x1e020817b000e 0x6dc1068c9d1565 0xe40c4840f000a)) (q (w 0x1c17e823502f6 0x2e542028c66800b 0xf644cd8153133e 0x8d401c892f000a) (w 0x295c020800705fa 0x2b42002cc7b02f6 0x1e2dc804d03ce 0xb34003811111d5))) (q (q (w 0x139c04a8145008e 0x186c003c221119e 0xbcc0c4807d0226 0x52c01d8a57135e) (w 0xa617989768047 0xce03f866f0129 0x3b46b7816d0149 0x4f426f87d300a2)) (q (w 0x1e44015841c806f 0x7f41bb88eb0776 0xec40c78037013e 0xb3452d85b5135e) (w 0x30fc26f8029021e 0x295c4ef80ef0492 0x2d4390403785e6 0x317c1d288eb136a))))) (q (q (q (q (w 0x1f4c255809f03fa 0x51c02b803f0812 0xa40878095006e 0x296c07784df187e) (w 0x702014ca57135e 0x270435b87210a0e 0x17ec3ef8815083a 0x7f44758037809a)) (q (w 0xf640fc8b608073 0x1c840a985f70d16 0x23ac1b3834d136a 0xe418b813b006e) (w 0x26bc04a85b905e6 0xb34273867b14ae 0x51c0788d6e806f 0x31e402b81a7006a))) (q (q (w 0x19ec17980370fa6 0xcc046403589ce 0x283c19782ad000e 0x26bc17989a1006a) (w 0x233c014899714ae 0xa604a816b0046 0xab400381190119 0xa408b8063161a)) (q (w 0x8c52b89af05e6 0x4a402c8b9a800f 0x33e404e40238742 0x23ac01d88d68053) (w 0x21ba019c0c501a2 0x29a019c033165a 0xec46f88eb0166 0xcc09188d70236)))) (q (q (q (w 0xd6068867a8067 0x5a2019c0330122 0x15cc0b140378456 0x1b9c656811e8073) (w 0x287a01fc3eb0a02 0x6bc011404185fa 0x2f244074023836a 0xe0c0a840458e6a)) (q (w 0x1e5c044819b07ca 0x2cc051404d8eea 0x1560c8802480a3 0x26ba010c6910041) (w 0x1bb4016403d807a 0xd8401940578d56 0x16e630899680b3 0x17ec031c3550065))) (q (q (w 0x1f61a3803280df 0x21da03fc21d0451 0x24433e408981ca 0x313204fc5b5011b) (w 0x295c4d740a38bfe 0x26bc01d8948814b 0x190c14b863a814f 0x5e40f980388153)) (q (w 0x34019403988fe 0x2ae1088032801b 0x3202011c02300fd 0x204401f407f8586) (w 0x2b60aa8032807f 0xd205ac379156d 0xd3401940bb80ea 0x3b61b2803281bb)))))) (q (q (q (q (q (w 0xca078c3530065 0x83c01940fd8406 0x4460fe8032821f 0xca089c36b0065) (w 0x20401941178c12 0x6e00d80328103 0x2f42019c27f0079 0x934014403d8cb6)) (q (w 0x1c82014cd291a1e 0x242c504811981ba 0x197c01e80a70052 0x114425140298076) (w 0x14430a403d889a 0xa42f0803d0ec2 0xec32e8a5f1172 0x2cc12a80b301a2))) (q (q (w 0xa6068803b1286 0xf9c251800d00c9 0x1e444088735135e 0x265c4678a0b0166) (w 0x22bc68a8463111a 0x36341865d0052 0x242a014c0691285 0x1994330894f0042)) (q (w 0x26840af8d54807b 0x19601d801b111a 0x1a2c358881b007a 0xf6589811101a2) (w 0x22bc5f78a0b119d 0x1e5c6838463111a 0x206c11282210fce 0xf43588a97101e)))) (q (q (q (w 0x1c8434585f70cca 0x44405680a701ba 0x3b4068822d093e 0xf623d847d0cca) (w 0x2b63328111062d 0x2b40bc810f062d 0x29a01ec665007a 0x1cd435b8a3300a6)) (q (w 0x1de43bd88111046 0x242c174838f16ba 0x1944a78089128a 0x14e34580d1187e) (w 0x6c1dc83791aa9 0x2b1448540658076 0x27643cb8065129e 0x196068880f1036))) (q (q (w 0x19439a808b014d 0x1a2c02984bd01fe 0x129406f84fb01a2 0x253a032cc3f0166) (w 0x34644a1404f809e 0x194c02784c50166 0x27440a87df0906 0x25342fb894f0d0a)) (q (w 0x22445c80d10142 0x95a027c0d11132 0x26d4034868b1a56 0x29c027803b000e) (w 0x30fc0ea80ab01da 0x20606880a10102 0x1cd405381430119 0x39c54487911022))))) (q (q (q (q (w 0x233c6aa868b059a 0xec00d89b51a2a 0x27604080d10142 0x141c02980cd0021) (w 0x3b403288991286 0x39418b86630cca 0x22e450480a1129a 0x2744a780811216)) (q (w 0x3b4027401181a2 0x440ea80ab014e 0x14a008c0d1013a 0x1944a1850718f6) (w 0x3b418b88990cca 0x3944a6801101fa 0x4606880a1013a 0x2d7418f8a33047d))) (q (q (w 0x203c4ec8a11158a 0xba44a7866d0112 0x2262027c0d1016a 0x2ba029cc310136) (w 0x15cc01088271466 0x200439a82f7014e 0xa407180f7062a 0x19b405a804f00a6)) (q (w 0x253c34280e50022 0x8605080d1129a 0x7440538045152d 0x7ec3338041026e) (w 0x2cc07180f7007a 0x3440508029001a 0x76a014c2f30d0a 0x29a020c68500ba)))) (q (q (q (w 0x2514066804113aa 0x203c40a87bd00da 0x2c9c44c80291862 0x2244a680211216) (w 0x344050894f01ca 0x2b1c6aa40218022 0x1a445780070a0e 0x6c00884870136)) (q (w 0x26d468a88cf059a 0x34401080a10076 0x15cc39a80a68037 0xbdc3c886671022) (w 0x22bc3e98a0b007a 0x38c07b888d001a 0x6c4cb80ef01da 0x26d468a88cf0d16))) (q (q (w 0x28400880210076 0x1a2006c11901a2 0x46630867b00ea 0x3e2006c00d01f1) (w 0x36006801b818a 0x4c00580871009 0xec00389208017 0x2e00a800a800f)) (q (w 0x241a009c0b70d1d 0x5605e80f5163e 0x952009c52f0025 0xec44c40218122) (w 0x3e406280d1115e 0x4d402181148053 0x1060b08720807b 0x28fa021c0a118c1))))))) (q (q (q (q (q (q (w 0x19c41d806b0872 0x30840eb83bf0092 0xac3c887570fea 0x40348043136a) (w 0x79c09182c310ce 0x345446785bd001a 0x11623180f88057 0x22c034402b8056)) (q (w 0x48c01589af008a 0x12652b888c8057 0x249404a404f8056 0x1c02789af0bf6) (w 0xac44680bb01ca 0x1e68a88cf001a 0x9a015c9bd007d 0x241a01fc50701a6))) (q (q (w 0x122027c0070032 0x26bc0038907018e 0xa8409c4053809e 0x75c1df86e70c7a) (w 0x1f4390405d859a 0x1744a780711b46 0x1e5c3ba874900a6 0x219c35b881b102e)) (q (w 0x176003890712da 0x24c1cc80790f11 0x5940b3829902e6 0x76408e80e1067a) (w 0x1dd43a18b9903d2 0x203c40d80530f02 0x1c84171868b1502 0x25b4433894f00fa)))) (q (q (q (w 0x17f42ff8007120e 0x282c02440538bde 0x14c024c02b0f22 0x241c4b6886700ba) (w 0x27c02789af000e 0x2cc024815c80a7 0x26bc0298507132e 0x241c4b68867009e)) (q (w 0x25c4da4049800e 0x60c26d806880a7 0x14e00383b100a6 0x14c4a789dd0059) (w 0x292016c049136a 0x1c48389b50032 0x45c5e840499696 0x44cb81410ae2))) (q (q (w 0x24e40e189c080a7 0x14c4e1881501e2 0x44cb8113136a 0x54111405d8052) (w 0x265c014805300ba 0x44c01740158002 0x241c0148015135e 0x10c4cb4015800e)) (q (w 0x4b2017c88d0002 0x205414386b70882 0x270c34486870ece 0x17fc18380a30ee2) (w 0x65414c803c8087 0x26dc3f08c211b2a 0x206c3cb87750ed2 0x17fc02186510d62))))) (q (q (q (q (w 0x540f1802f136a 0x1244468001059a 0x25b4433802d008a 0x253a00ac007120e) (w 0x22016c0590022 0x56c4674009802a 0x29ec034402f802a 0x233c091802f129e)) (q (w 0x2b2c0b7402f802a 0x174453d806116ee 0x20c6a080fb00ea 0x29fc0478005095a) (w 0xf600a88cf1242 0xf449c818502a5 0x23c00284ad0106 0x233c4908a7f135e))) (q (q (w 0x26d4017888d002a 0x14050802c800b 0x253c1a58938805b 0x28401680110172) (w 0x26bc0028007120e 0xbe03b80048023 0x284016803303a5 0x1c0088771139a)) (q (w 0x460028015119e 0x102c005844918d5 0x1440598b590106 0x3540c9840707ce) (w 0x244ee8001132e 0x1400a88cf0b9e 0x26017888d0022 0x21410b8aeb0071)))) (q (q (q (w 0x253a005c1b3036a 0x2c4cb80010046 0x17c017888d0012 0x233c49080050022) (w 0x15c4da4005802a 0x7c403e89388013 0x17dc283803f01b6 0x241c0678057136a)) (q (w 0x2e000894f000e 0x30f4008c2511341 0x1a3c23187730f82 0x2c4d780090a0e) (w 0x1c48380cf000a 0x42004c001129e 0x241c03d80370216 0x233c4ec8005000e))) (q (q (w 0x268400980028017 0x9c27d81c70122 0x26bc2fb8a6903d6 0x118c06788cf0016) (w 0xa4000894f0192 0x1dc44e6876b0012 0x1400389070d1e 0xe0008463190e)) (q (w 0x253c00183631369 0x600480290002 0x4446804f167d 0xc20e8b2c8007) (w 0x22340528001111a 0x3c449c40018002 0x190c05a85ff0007 0x219c06089e1076e)))))) (q (q (q (q (q (w 0xf943fa80290762 0xa004c0050f22 0xefc1dc82c7016a 0x1d2a001c3b1000a) (w 0xc004838302e2 0x241c00287910ef2 0x16a001c029000e 0x1c3440740098002)) (q (w 0x26842fb8735003e 0x322c079847b135e 0x241c05982e110ce 0x1a2c06c8159000e) (w 0x2e0028379048e 0x26f43c783e50261 0x2764065819d032a 0x2d74095815f0ef2))) (q (q (w 0x1d02008c37905c2 0x1e0c4e5830701ae 0x6ec0088003137a 0x219c23d81791342) (w 0x241c00282e112da 0x1a2c0048463000e 0xe0008997048e 0xedc4e084eb00e5)) (q (w 0x1e043c988150e82 0x22343b589c3020e 0x3a403889cb121e 0x2c00184a5017a) (w 0x25b4433868b06f2 0x241c12380b3000a 0x5640048463000e 0xe000899701b2)))) (q (q (q (w 0x10c4d781e31919 0x24e407882c70242 0xb844b681590006 0x265c12380b3000a) (w 0x118c00389070002 0xe0c05f40038012 0x2e1f283eb025e 0xefa008c793102a)) (q (w 0x233c16686e70272 0x206c02689af198e 0x444e183e50016 0x25b40028007120e) (w 0x744d7400b90ce 0xfac467811f198e 0x20440158cad0a02 0xc1c061800b0f22))) (q (q (w 0xa400889c31396 0x91c00484630006 0xb844b688670166 0x265c0038907000a) (w 0x277a000c09f0002 0x3ac00040038142 0x1e00d8000800b 0x2e4a180098076)) (q (w 0x49a008c5bd00fd 0x1a8c00040098012 0x561d380008027 0x200dc6d90001) (w 0x294c4a440018db6 0x114048800d0322 0x760108091004a 0x200fc09114bd))))) (q (q (q (q (w 0x600280150026 0x93c104801708c5 0x118c00040058cc2 0x49408281488003) (w 0x273400780990906 0x1dcc3b8821f0f82 0x7ac2de81cf0ed6 0x1b3a007c4c7019e)) (q (w 0x42408a813302ea 0x12c3fb84690152 0x1f943ef821f0e16 0x22f424187b70fb6) (w 0x242c16f865505ca 0xf6c0078b6b0616 0x2114263810107ba 0x7ac2de81cf1276))) (q (q (w 0x22e400e88f1019e 0x140bb400f803e 0x28443fb83950c4a 0x242c3ed87df0002) (w 0xb8c17084831246 0x73c42286510caa 0x7447881eb0b7a 0x76a000c01f1172)) (q (w 0xc2c3b889cd0132 0x7ac00789450002 0x23c400f88b9019e 0x1dd40044001803a) (w 0x26405840058fca 0x7ac000894d000a 0x74478801f1172 0x253408680f88003)))) (q (q (q (w 0x23c424380010bee 0x2cb443b4001803a 0x644a640018002 0x744788001021a) (w 0x600f88b9090e 0x264a485cb0119 0x29ec00540018002 0x18c020400f8002)) (q (w 0x4404c87e50eea 0x2ccc0a640118fea 0x4e000800b13ba 0x1f8c1c984ed0205) (w 0x1a44519876b0e46 0x2114491804105c6 0x1bc0e785671276 0x17b42f588210026))) (q (q (w 0x1612008c0110bf2 0x136c20683d9000a 0x19045c28465008e 0xfcc00188770022) (w 0x16dc000800b0b42 0x1fa40f581cf0ace 0x532001c7f50eae 0x248c1718ac90bd6)) (q (w 0xddc5d9890b002a 0x18944ee8b330036 0x400580030c3e 0x1bc24140038ef2) (w 0xc4de87dd0082 0x22e2001c1eb0ace 0x2bca001c003001e 0x136c018400593ba)))))))) (q (q (w 0x136c02a800c8023 0x252400280010016 0x44000800b04ae 0x2522002c0010016) (w 0x400580310006 0x136c058800511e2 0x22e2000c0010016 0x253400e88f10032)) (w 0xd4004800f0002 0x4880070076 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h48 h56 h58 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2208248 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,(R u100 Z1853 100),Z2770⟩,⟨⟨(R u71 Z322 71),Z3951,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1080,(R u121 Z2102 121),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z494,Z4028,Z494,Z494⟩,Z1282,Z2339,Z3327⟩,⟨⟨(R u71 Z736 71),Z4122,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1558,(R Z2562 u58 58),Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,Z917,(R u101 Z1891 101),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z366 71),Z3970,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1149 7),Z2154,(R u121 Z3143 121)⟩,⟨⟨Z541,Z4049,Z541,Z541⟩,(R Z1364 u28 28),Z2371,Z3388⟩,⟨⟨(R Z782 u48 48),Z4146,(R Z782 u48 48),(R Z782 u48 48)⟩,Z1585,Z2615,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3907,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u37 Z1914 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z444,Z3989,Z444,Z444⟩,Z1194,(R Z2221 u123 123),(R Z3205 u122 122)⟩,⟨⟨(R Z595 u92 92),Z4069,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u94 Z1475 94),Z2420,Z3456⟩,⟨(R u1 Z827 1),(R u94 Z1636 94),(R u100 Z2676 100),Z3713⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3930,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1018 u92 92),(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121)⟩,⟨⟨Z473,Z4009,Z473,Z473⟩,(R u57 Z1239 57),(R u124 (R u100 Z2266 100) 124),(R u124 Z3291 124)⟩,⟨⟨Z667,Z4091,Z667,Z667⟩,(R u94 Z1541 94),Z2486,Z3524⟩,⟨Z873,(R Z1735 u36 36),(R u101 Z2734 101),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,(R u100 Z1860 100),Z2786⟩,⟨⟨(R u71 Z331 71),Z3955,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u94 Z1104 94),Z2124,(R u57 Z3111 57)⟩,⟨⟨Z500,Z4034,Z500,Z500⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2349,Z3337⟩,⟨⟨(R u71 Z748 71),Z4130,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1563,Z2568,Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,(R u101 Z1898 101),(R u56 Z2815 56)⟩,⟨⟨Z386,Z3974,Z386,Z386⟩,(R u71 Z1169 71),(R Z2168 u122 122),Z3155⟩,⟨⟨Z555,Z4054,Z555,Z555⟩,(R Z1388 u92 92),Z2375,Z3412⟩,⟨⟨Z796,(R Z4152 u48 48),Z796,Z796⟩,Z1597,Z2630,Z3663⟩⟩,⟨⟨⟨Z155,Z3914,Z155,Z155⟩,Z969,(R u101 Z1934 101),(R u57 Z2921 57)⟩,⟨⟨Z453,Z3993,Z453,Z453⟩,(R u56 Z1198 56),(R u124 Z2252 124),(R Z3233 u64 64)⟩,⟨⟨Z602,Z4073,Z602,Z602⟩,(R u94 Z1529 94),Z2434,Z3481⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1666 1) 37),(R u100 Z2683 100),Z3724⟩⟩,⟨⟨⟨Z267,Z3938,Z267,Z267⟩,Z1023,(R (R Z2033 u36 36) u48 48),(R u57 Z3010 57)⟩,⟨⟨Z479,Z4015,Z479,Z479⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3300⟩,⟨⟨(R Z678 u30 30),Z4099,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u94 Z1545 94),(R u57 Z2493 57),Z3534⟩,⟨Z878,(R u100 Z1753 100),Z2748,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,Z908,(R u100 Z1868 100),Z2798⟩,⟨⟨(R u7 Z335 7),Z3961,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1129,(R Z2140 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z523,Z4039,Z523,Z523⟩,(R u94 Z1319 94),Z2359,Z3353⟩,⟨⟨Z759,Z4134,Z759,Z759⟩,Z1568,(R Z2588 u122 122),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,Z940,Z1905,(R Z2855 u120 120)⟩,⟨⟨Z410,Z3980,Z410,Z410⟩,(R u71 Z1175 71),Z2193,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z567 u28 28),(R Z4058 u48 48),(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1392 u92 92) u123 123),Z2394,Z3434⟩,⟨⟨Z802,Z4160,Z802,Z802⟩,Z1606,(R Z2645 u123 123),Z3677⟩⟩,⟨⟨⟨Z178,Z3922,Z178,Z178⟩,Z976,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨Z457,Z3999,Z457,Z457⟩,(R u56 Z1202 56),(R u124 (R u100 Z2257 100) 124),Z3245⟩,⟨⟨(R Z625 u5 5),Z4082,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 Z1533 94),Z2468,Z3501⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1692 65) 101),(R u124 (R u100 Z2693 100) 124),Z3755⟩⟩,⟨⟨⟨Z290,Z3942,Z290,Z290⟩,Z1032,Z2064,(R u57 Z3014 57)⟩,⟨⟨Z483,Z4019,Z483,Z483⟩,(R u57 Z1254 57),(R u37 Z2296 37),(R Z3314 u120 120)⟩,⟨⟨(R u7 Z710 7),Z4114,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1549 94),(R u121 Z2519 121),Z3568⟩,⟨Z882,Z1763,Z2758,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3878,Z35,Z35⟩,Z913,(R u37 Z1885 37),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z341 7),Z3965,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1143 7),Z2144,(R u121 Z3136 121)⟩,⟨⟨Z531,(R Z4043 u48 48),Z531,Z531⟩,Z1341,Z2367,Z3382⟩,⟨⟨Z770,(R Z4140 u48 48),Z770,Z770⟩,Z1578,(R Z2593 u122 122),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3903,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R u37 Z1909 37),(R u56 Z2866 56)⟩,⟨⟨(R u65 Z431 65),Z3984,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1187,Z2205,(R u94 Z3188 94)⟩,⟨⟨(R Z572 u28 28),Z4064,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1468 u30 30),Z2411,Z3445⟩,⟨Z810,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2651,Z3696⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3926 u48 48),(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z995 u28 28),(R u37 (R u7 Z1973 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z467,Z4003,Z467,Z467⟩,Z1220,(R u124 Z2261 124),(R Z3259 u123 123)⟩,⟨⟨Z652,Z4087,Z652,Z652⟩,(R u94 Z1537 94),Z2482,Z3510⟩,⟨Z866,Z1712,(R u37 Z2716 37),Z3769⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3946,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R u57 Z2083 57),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z487,Z4024,Z487,Z487⟩,(R u121 Z1271 121),Z2325,Z3321⟩,⟨⟨(R u7 Z720 7),(R Z4118 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1554,(R u121 Z2532 121),Z3574⟩,⟨Z892,(R u100 Z1799 100),(R u56 Z2765 56),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3839,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,(R u100 Z1854 100),Z2771⟩,⟨⟨(R u71 Z327 71),Z3952,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1098 u30 30),(R u121 Z2106 121),Z3105⟩,⟨⟨Z496,Z4029,Z496,Z496⟩,Z1288,Z2346,Z3328⟩,⟨⟨(R u71 Z739 71),Z4123,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1559,(R Z2563 u58 58),Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,Z919,(R u101 Z1892 101),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z367 71),Z3971,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1163 71),(R Z2164 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z546,Z4050,Z546,Z546⟩,(R Z1365 u28 28),Z2372,Z3390⟩,⟨⟨Z790,(R Z4147 u48 48),Z790,Z790⟩,Z1586,Z2616,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,(R u37 Z1915 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z446,Z3990,Z446,Z446⟩,(R u56 Z1195 56),(R Z2222 u123 123),Z3211⟩,⟨⟨(R Z596 u92 92),Z4070,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1499,Z2427,Z3458⟩,⟨Z833,Z1641,Z2677,Z3715⟩⟩,⟨⟨⟨Z188,Z3935,Z188,Z188⟩,(R Z1020 u92 92),(R u101 (R u71 Z2000 71) 101),(R u121 Z2943 121)⟩,⟨⟨Z476,(R Z4010 u48 48),Z476,Z476⟩,(R u57 Z1242 57),(R u100 Z2267 100),Z3293⟩,⟨⟨(R Z673 u30 30),Z4092,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u94 Z1542 94),Z2487,Z3528⟩,⟨Z875,(R u100 Z1749 100),(R u101 Z2738 101),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z905,(R u100 Z1865 100),Z2788⟩,⟨⟨(R u71 Z332 71),Z3958,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 Z1117 94),Z2128,(R u57 Z3112 57)⟩,⟨⟨Z503,Z4035,Z503,Z503⟩,(R (R Z1312 u28 28) u58 58),(R Z2351 u48 48),Z3339⟩,⟨⟨(R u71 Z749 71),Z4131,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1564,Z2577,Z3612⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3896,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R u101 Z1899 101),Z2843⟩,⟨⟨(R u1 Z389 1),Z3975,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1171 71),(R Z2169 u122 122),Z3158⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,(R (R Z1389 u92 92) u123 123),Z2377,Z3427⟩,⟨⟨Z797,Z4153,Z797,Z797⟩,Z1598,(R Z2641 u123 123),Z3665⟩⟩,⟨⟨⟨Z158,Z3918,Z158,Z158⟩,Z970,(R u101 Z1936 101),(R u57 Z2922 57)⟩,⟨⟨Z454,Z3994,Z454,Z454⟩,Z1199,Z2253,(R Z3234 u64 64)⟩,⟨⟨Z605,Z4074,Z605,Z605⟩,(R u94 Z1530 94),Z2462,Z3488⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1672 1) 37),(R u124 (R u100 Z2687 100) 124),Z3746⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3939,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1025,(R u100 Z2048 100),(R u57 Z3011 57)⟩,⟨⟨Z480,Z4016,Z480,Z480⟩,(R u57 Z1250 57),(R u37 Z2285 37),(R u124 Z3302 124)⟩,⟨⟨(R u94 Z684 94),Z4100,(R u94 Z684 94),(R u94 Z684 94)⟩,(R u94 Z1546 94),(R u57 Z2497 57),Z3563⟩,⟨Z879,(R u100 Z1754 100),Z2753,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,Z910,(R u100 Z1869 100),Z2799⟩,⟨⟨(R u7 Z336 7),Z3962,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1135 7),(R Z2141 u58 58),(R u57 Z3123 57)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,(R u94 Z1320 94),Z2361,Z3372⟩,⟨⟨Z761,Z4135,Z761,Z761⟩,Z1569,(R Z2589 u122 122),Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3900,(R u65 Z70 65),(R u65 Z70 65)⟩,Z943,(R u37 Z1906 37),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z415 65),Z3981,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1182,Z2194,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z569 u28 28),Z4059,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1393 u123 123),Z2401,Z3437⟩,⟨⟨Z805,Z4161,Z805,Z805⟩,Z1614,(R Z2646 u123 123),Z3689⟩⟩,⟨⟨⟨Z179,Z3923,Z179,Z179⟩,Z980,Z1958,(R u57 Z2926 57)⟩,⟨⟨Z459,Z4000,Z459,Z459⟩,Z1209,(R u100 Z2258 100),Z3246⟩,⟨⟨Z635,Z4084,Z635,Z635⟩,(R u94 Z1534 94),Z2471,Z3505⟩,⟨Z859,(R u101 (R u65 Z1698 65) 101),Z2700,Z3756⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3943,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1046 u5 5),(R u57 Z2067 57),(R u57 Z3015 57)⟩,⟨⟨Z484,Z4020,Z484,Z484⟩,(R u121 Z1265 121),(R u101 Z2313 101),Z3317⟩,⟨⟨(R u7 Z713 7),Z4115,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1550 94),(R u121 Z2523 121),Z3569⟩,⟨Z884,Z1765,Z2760,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,Z914,(R u37 (R Z1888 u5 5) 37),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z342 7),Z3966,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),Z2145,(R u121 Z3137 121)⟩,⟨⟨Z535,Z4044,Z535,Z535⟩,Z1358,Z2368,Z3384⟩,⟨⟨Z772,Z4141,Z772,Z772⟩,Z1579,Z2594,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3904,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R u37 Z1910 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z436,Z3985,Z436,Z436⟩,(R u56 Z1189 56),(R Z2217 u123 123),Z3192⟩,⟨⟨Z574,Z4065,Z574,Z574⟩,(R Z1469 u30 30),Z2414,Z3446⟩,⟨Z811,(R (R Z1630 u30 30) u64 64),(R u56 Z2654 56),Z3708⟩⟩,⟨⟨⟨Z184,Z3927,Z184,Z184⟩,(R Z996 u28 28),(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121)⟩,⟨⟨Z469,Z4004,Z469,Z469⟩,Z1225,(R u124 (R u100 Z2263 100) 124),(R Z3260 u123 123)⟩,⟨⟨Z656,Z4088,Z656,Z656⟩,(R u94 Z1538 94),Z2483,Z3512⟩,⟨Z868,Z1729,(R u37 Z2719 37),Z3775⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3947,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1073 u69 69),(R u121 Z2093 121),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z488,Z4025,Z488,Z488⟩,(R u121 Z1274 121),Z2329,Z3322⟩,⟨⟨(R u7 Z722 7),(R Z4119 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1555,Z2537,Z3575⟩,⟨Z894,Z1817,(R u56 Z2766 56),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,(R u100 Z1858 100),Z2773⟩,⟨⟨(R u71 Z328 71),(R Z3953 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1100 u30 30),Z2112,(R u57 Z3106 57)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,(R (R Z1309 u28 28) u30 30),Z2347,Z3333⟩,⟨⟨(R u71 Z740 71),Z4128,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1560,(R Z2565 u58 58),Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,(R u101 Z1895 101),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z369 71),Z3972,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),(R Z2166 u122 122),(R u121 Z3149 121)⟩,⟨⟨Z547,Z4051,Z547,Z547⟩,(R Z1366 u28 28),Z2373,Z3401⟩,⟨⟨Z791,(R Z4148 u48 48),Z791,Z791⟩,Z1590,Z2618,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,Z1931,(R u57 Z2919 57)⟩,⟨⟨Z450,Z3991,Z450,Z450⟩,Z1196,Z2223,Z3225⟩,⟨⟨(R Z597 u92 92),Z4071,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u94 Z1527 94),Z2430,Z3469⟩,⟨(R u65 Z840 65),(R u94 Z1647 94),(R u124 (R u100 Z2681 100) 124),Z3716⟩⟩,⟨⟨⟨Z261,Z3936,Z261,Z261⟩,(R Z1021 u92 92),Z2011,(R u121 Z2944 121)⟩,⟨⟨Z477,Z4011,Z477,Z477⟩,(R u57 Z1244 57),(R u124 Z2268 124),(R u124 Z3296 124)⟩,⟨⟨(R Z675 u30 30),Z4093,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u94 Z1543 94),Z2488,Z3530⟩,⟨Z876,(R u100 Z1750 100),(R u101 Z2740 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R u100 Z1866 100),Z2796⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3959,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 Z1120 94),Z2135,(R u57 Z3116 57)⟩,⟨⟨Z519,Z4036,Z519,Z519⟩,(R (R Z1313 u30 30) u58 58),(R Z2353 u48 48),Z3341⟩,⟨⟨(R u71 Z751 71),Z4132,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1565,Z2580,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3897,(R u65 Z65 65),(R u65 Z65 65)⟩,Z928,(R u101 Z1901 101),Z2847⟩,⟨⟨(R u1 Z392 1),Z3978,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1172 71),Z2170,Z3166⟩,⟨⟨Z559,Z4056,Z559,Z559⟩,(R (R Z1390 u92 92) u123 123),Z2379,Z3432⟩,⟨⟨Z800,Z4156,Z800,Z800⟩,Z1600,(R Z2642 u123 123),Z3666⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3920,(R Z163 u36 36),(R Z163 u36 36)⟩,Z971,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨Z455,Z3997,Z455,Z455⟩,(R u56 Z1200 56),(R u124 Z2255 124),(R Z3235 u64 64)⟩,⟨⟨Z609,Z4077,Z609,Z609⟩,(R u94 Z1531 94),Z2464,Z3495⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),(R u124 Z2688 124),Z3752⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3940,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1027,(R u100 Z2055 100),(R u57 Z3012 57)⟩,⟨⟨Z481,Z4017,Z481,Z481⟩,(R u57 Z1251 57),(R u37 Z2287 37),(R u124 Z3303 124)⟩,⟨⟨(R u94 Z694 94),Z4101,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u94 Z1547 94),Z2511,Z3564⟩,⟨Z880,Z1755,(R u56 Z2754 56),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,Z911,(R u100 Z1870 100),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z339 7),Z3963,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),(R Z2142 u58 58),(R u57 Z3124 57)⟩,⟨⟨Z526,Z4041,Z526,Z526⟩,(R u94 Z1331 94),Z2362,Z3373⟩,⟨⟨Z764,Z4138,Z764,Z764⟩,Z1574,(R Z2591 u122 122),Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,(R u37 Z1907 37),(R u56 Z2860 56)⟩,⟨⟨(R u65 Z424 65),Z3982,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,Z2196,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z570 u28 28),Z4060,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1447,(R Z2404 u48 48),Z3439⟩,⟨⟨Z807,Z4167,Z807,Z807⟩,(R (R Z1627 u28 28) u30 30),Z2647,Z3690⟩⟩,⟨⟨⟨Z181,Z3924,Z181,Z181⟩,(R Z992 u28 28),(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z460,Z4001,Z460,Z460⟩,Z1213,(R u124 Z2259 124),Z3247⟩,⟨⟨(R Z647 u69 69),Z4085,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1535 94),Z2477,Z3508⟩,⟨Z864,(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37),Z3757⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3944,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1049 u5 5),(R u57 Z2070 57),(R u124 Z3095 124)⟩,⟨⟨Z485,Z4021,Z485,Z485⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3318⟩,⟨⟨(R u7 Z714 7),Z4116,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 Z1552 94),(R u121 Z2525 121),Z3570⟩,⟨Z885,(R Z1787 u36 36),Z2762,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,Z915,(R u101 Z1889 101),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z343 7),Z3967,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),Z2150,(R u121 Z3138 121)⟩,⟨⟨Z538,Z4045,Z538,Z538⟩,(R Z1362 u28 28),Z2369,Z3385⟩,⟨⟨Z775,Z4142,Z775,Z775⟩,Z1580,Z2607,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3905,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,(R u37 Z1912 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z440,Z3986,Z440,Z440⟩,(R u56 Z1191 56),(R Z2219 u123 123),(R u94 Z3199 94)⟩,⟨⟨Z577,Z4066,Z577,Z577⟩,(R Z1470 u30 30),Z2415,Z3449⟩,⟨(R u1 Z814 1),(R (R Z1631 u28 28) u64 64),(R u56 Z2660 56),Z3710⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3928,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1000,(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z470,Z4007,Z470,Z470⟩,(R Z1232 u120 120),(R u100 Z2264 100),(R Z3262 u123 123)⟩,⟨⟨Z659,(R Z4089 u48 48),Z659,Z659⟩,(R u94 Z1539 94),Z2484,Z3515⟩,⟨Z869,Z1732,Z2722,Z3776⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3949,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1075 u69 69),(R u121 Z2096 121),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z490,Z4026,Z490,Z490⟩,(R u121 Z1276 121),Z2335,Z3324⟩,⟨⟨(R u7 Z723 7),Z4120,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1556,Z2541,Z3577⟩,⟨Z895,(R u100 Z1846 100),(R u56 Z2767 56),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R u100 Z1859 100),Z2784⟩,⟨⟨(R u71 Z330 71),Z3954,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1102 u30 30),Z2117,(R u57 Z3110 57)⟩,⟨⟨Z499,Z4033,Z499,Z499⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2348,Z3335⟩,⟨⟨(R u71 Z742 71),Z4129,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1562,(R Z2567 u58 58),Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u101 Z1896 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z370 71),(R Z3973 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z553,Z4052,Z553,Z553⟩,Z1381,Z2374,Z3408⟩,⟨⟨Z795,(R Z4151 u48 48),Z795,Z795⟩,Z1592,Z2627,Z3661⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,Z966,(R u101 Z1932 101),(R u57 Z2920 57)⟩,⟨⟨Z452,(R Z3992 u48 48),Z452,Z452⟩,(R u56 Z1197 56),Z2227,(R Z3232 u64 64)⟩,⟨⟨(R Z598 u92 92),(R Z4072 u48 48),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1528 94),Z2432,Z3479⟩,⟨(R u65 Z843 65),(R u94 Z1648 94),(R u124 Z2682 124),Z3718⟩⟩,⟨⟨⟨Z264,Z3937,Z264,Z264⟩,(R Z1022 u92 92),(R u56 Z2027 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z478,Z4012,Z478,Z478⟩,(R u57 Z1245 57),(R u124 (R u100 Z2269 100) 124),(R u124 Z3297 124)⟩,⟨⟨(R Z677 u30 30),Z4094,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u94 Z1544 94),(R u57 Z2490 57),Z3531⟩,⟨Z877,(R u100 Z1752 100),(R u101 Z2742 101),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,Z907,(R u100 Z1867 100),Z2797⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,Z1125,(R Z2138 u58 58),(R u57 Z3117 57)⟩,⟨⟨Z522,Z4037,Z522,Z522⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2356,Z3351⟩,⟨⟨Z758,(R Z4133 u48 48),Z758,Z758⟩,Z1566,Z2583,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z938,(R u101 (R Z1904 u69 69) 101),Z2850⟩,⟨⟨(R u1 Z405 1),Z3979,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1174 71),Z2191,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z564,Z4057,Z564,Z564⟩,(R (R Z1391 u92 92) u123 123),Z2382,Z3433⟩,⟨⟨Z801,Z4157,Z801,Z801⟩,Z1603,(R Z2644 u123 123),Z3670⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3921,(R Z164 u36 36),(R Z164 u36 36)⟩,Z973,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨Z456,Z3998,Z456,Z456⟩,(R u56 Z1201 56),Z2256,(R Z3236 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4078,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1532 94),Z2466,Z3500⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1678 1) 37),(R u100 Z2689 100),Z3754⟩⟩,⟨⟨⟨Z289,Z3941,Z289,Z289⟩,Z1028,(R Z2061 u120 120),(R u57 Z3013 57)⟩,⟨⟨Z482,Z4018,Z482,Z482⟩,(R u57 Z1253 57),(R u37 Z2291 37),(R u124 Z3309 124)⟩,⟨⟨(R u7 Z707 7),Z4102,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1548 94),(R u121 Z2516 121),Z3566⟩,⟨Z881,Z1758,(R u56 Z2755 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z912,(R u37 Z1875 37),(R Z2801 u120 120)⟩,⟨⟨(R u7 Z340 7),Z3964,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),(R Z2143 u58 58),(R u121 Z3132 121)⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,(R (R Z1338 u92 92) u122 122),Z2366,Z3380⟩,⟨⟨Z769,Z4139,Z769,Z769⟩,Z1577,(R Z2592 u122 122),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3902,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,(R u37 Z1908 37),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z428 65),Z3983,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u56 Z1186 56),Z2203,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z571 u28 28),Z4063,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1461,(R Z2406 u48 48),Z3443⟩,⟨Z808,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2648 56),Z3691⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z3925 u48 48),(R u100 Z182 100),(R u100 Z182 100)⟩,Z993,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z462,Z4002,Z462,Z462⟩,Z1219,(R u100 Z2260 100),(R Z3258 u123 123)⟩,⟨⟨(R Z649 u69 69),Z4086,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1536 94),Z2481,Z3509⟩,⟨Z865,(R u101 (R u65 Z1704 65) 101),(R u37 Z2710 37),Z3763⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3945,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1070 u69 69),(R u57 Z2074 57),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z486,Z4023,Z486,Z486⟩,(R u121 Z1270 121),(R u101 Z2320 101),Z3319⟩,⟨⟨(R u7 Z719 7),Z4117,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1553,(R u121 Z2529 121),Z3572⟩,⟨Z887,(R Z1788 u36 36),(R u56 Z2764 56),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,Z916,(R u101 Z1890 101),Z2806⟩,⟨⟨(R u71 Z365 71),Z3969,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),Z2152,(R u121 Z3142 121)⟩,⟨⟨Z540,Z4048,Z540,Z540⟩,(R Z1363 u28 28),Z2370,Z3386⟩,⟨⟨(R Z780 u48 48),Z4145,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1584,Z2612,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z956,(R u37 Z1913 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z443,Z3988,Z443,Z443⟩,Z1193,(R Z2220 u123 123),(R u94 Z3200 94)⟩,⟨⟨(R Z593 u92 92),Z4068,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1472 u30 30),Z2418,Z3452⟩,⟨(R u1 Z817 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u124 Z2675 124),Z3712⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3929,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1017 u92 92),(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121)⟩,⟨⟨Z472,Z4008,Z472,Z472⟩,Z1235,(R u124 Z2265 124),(R Z3263 u123 123)⟩,⟨⟨Z663,(R Z4090 u48 48),Z663,Z663⟩,(R u94 Z1540 94),Z2485,Z3519⟩,⟨Z871,(R Z1734 u36 36),(R u101 Z2729 101),Z3778⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3950,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R u121 Z2100 121),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z493,(R Z4027 u48 48),Z493,Z493⟩,(R u121 Z1277 121),Z2336,Z3325⟩,⟨⟨(R u7 Z725 7),Z4121,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1557,Z2560,Z3579⟩,⟨Z897,(R u100 Z1850 100),(R u56 Z2768 56),Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
