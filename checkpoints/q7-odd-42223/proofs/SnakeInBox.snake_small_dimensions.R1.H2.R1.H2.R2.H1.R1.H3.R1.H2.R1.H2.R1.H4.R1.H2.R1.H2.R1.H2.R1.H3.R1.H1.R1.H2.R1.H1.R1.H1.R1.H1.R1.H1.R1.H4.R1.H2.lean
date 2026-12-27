import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 1441187619047604256) (lf 140754602934462) (lf 15033221216)) (node (lf 828750302635278472) (lf 909391) (lf 3244363) (lf 828750302635278472)) (node (lf 128105521160329) (lf 139103322218709) (lf 16912449543) (lf 128105521160329)) (node (lf 12752191638) (lf 132507057627309) (lf 13893058618) (lf 12752191638))) (node (node (lf 110512261243017) (lf 581699) (lf 1157563658807279808) (lf 110512261243017)) (node (lf 6375612447) (lf 5704933395) (lf 3424613) (lf 6375612447)) (node (lf 129754989961356) (lf 123710025195679) (lf 131951596797976) (lf 129754989961356)) (node (lf 1531963) (lf 62129856946257) (lf 131954281152576) (lf 1531963))) (node (node (lf 113261375897744) (lf 4899512329) (lf 3293455) (lf 113261375897744)) (node (lf 53328528777241) (lf 696393) (lf 3424627) (lf 53328528777241)) (node (lf 35737416605737) (lf 1153045214430625952) (lf 138548935098396) (lf 35737416605737)) (node (lf 106115557073053) (lf 974935) (lf 13422608456) (lf 106115557073053))) (node (node (lf 117108525703317) (lf 6241787981) (lf 3457325) (lf 117108525703317)) (node (lf 106113677861009) (lf 68725718605909) (lf 3359103) (lf 106113677861009)) (node (lf 132503030833321) (lf 68727060930667) (lf 102266124582956) (lf 132503030833321)) (node (lf 106115691405471) (lf 141304224522429) (lf 17046683727) (lf 106115691405471)))) (node (node (node (lf 4630814725) (lf 1441187619047604256) (lf 141304359002337) (lf 835684)) (node (lf 120409073885339) (lf 1958095) (lf 3178833) (lf 120409073885339)) (node (lf 1044936280432255112) (lf 139103322218653) (lf 94568200896536) (lf 1044936280432255112)) (node (lf 12752191638) (lf 1957999) (lf 12483067962) (lf 12752191638))) (node (node (lf 9887797112474236461060) (lf 55531042021381) (lf 3350935) (lf 9887797112474236461060)) (node (lf 12819112095) (lf 120960574849172) (lf 3359083) (lf 12819112095)) (node (lf 7449485359) (lf 140202699612375) (lf 94568469331996) (lf 7449485359)) (node (lf 12752216218) (lf 1657386792661942320) (lf 1695811) (lf 12752216218))) (node (node (lf 3288473609) (lf 128106595147913) (lf 3391773) (lf 3288473609)) (node (lf 53330676293657) (lf 598041) (lf 3424633) (lf 53330676293657)) (node (lf 62126769446957) (lf 195719848296484) (lf 105564391079976) (lf 62126769446957)) (node (lf 16980091037) (lf 8389615723) (lf 14227767375) (lf 16980091037))) (node (node (lf 1237015) (lf 7315628109) (lf 3350935) (lf 1237015)) (node (lf 7084274890716363292816) (lf 68725987057693) (lf 10200743943) (lf 7084274890716363292816)) (node (lf 106114751733905) (lf 68726792478765) (lf 13892943916) (lf 106114751733905)) (node (lf 17114341567) (lf 140754468700348) (lf 14227898452) (lf 17114341567)))) (node (node (node (lf 1122313) (lf 141300197744817) (lf 141304358772929) (lf 16107044966)) (node (lf 1286173) (lf 101553310987325458780586000) (lf 3211615) (lf 1286173)) (node (lf 1417261) (lf 139103053652125) (lf 109961363914776) (lf 1417261)) (node (lf 1515673) (lf 69826572574767) (lf 139650460008506) (lf 1515673))) (node (node (lf 112160656195725) (lf 14228750533) (lf 3211529) (lf 112160656195725)) (node (lf 14966579355) (lf 122060220711062) (lf 3309935) (lf 14966579355)) (node (lf 12819243183) (lf 53332555735073) (lf 109961632350236) (lf 12819243183)) (node (lf 12685107357) (lf 9445818464107210014896) (lf 16107044931) (lf 12685107357))) (node (node (lf 10805715085) (lf 1044945627757707400) (lf 3227943) (lf 10805715085)) (node (lf 123705863954589) (lf 6376087579) (lf 3187075) (lf 123705863954589)) (node (lf 91882494582086001678942224) (lf 1612353544697462822) (lf 116559507521576) (lf 91882494582086001678942224)) (node (lf 35738356244511) (lf 8523833435) (lf 15034081376) (lf 35738356244511))) (node (node (lf 117658348617879) (lf 15906480325) (lf 3473729) (lf 117658348617879)) (node (lf 55528357404677) (lf 105180088500219139439820828) (lf 12482723847) (lf 55528357404677)) (node (lf 3959840787) (lf 68727060930637) (lf 11543543852) (lf 3959840787)) (node (lf 12819325087) (lf 14093884496544902529118) (lf 139652204838996) (lf 12819325087)))) (node (node (node (lf 79791760533807327459983364) (lf 9445602264933595480224) (lf 141303419248833) (lf 139654083887216)) (node (lf 121506572230805) (lf 123709085524113) (lf 3342687) (lf 121506572230805)) (node (lf 103365905588364) (lf 69825364418591) (lf 117657945423896) (lf 103365905588364)) (node (lf 12953526441) (lf 110621361574202983892762670) (lf 117660629778496) (lf 12953526441))) (node (node (lf 1695889) (lf 13826064583) (lf 3162383) (lf 1695889)) (node (lf 35736342749213) (lf 794711) (lf 3441009) (lf 35736342749213)) (node (lf 26941189365801) (lf 1013431976714698912) (lf 123155772080156) (lf 26941189365801)) (node (lf 139100906021021) (lf 1007735) (lf 116561655005256) (lf 139100906021021))) (node (node (lf 14027202705) (lf 1794253) (lf 3457321) (lf 14027202705)) (node (lf 123705863938201) (lf 122060556427418) (lf 3416479) (lf 123705863938201)) (node (lf 106114751783081) (lf 7449976939) (lf 11275124776) (lf 106114751783081)) (node (lf 69823216705583) (lf 208915598884972) (lf 16107044943) (lf 69823216705583))) (node (node (lf 88520954929289) (lf 1695823) (lf 3195205) (lf 88520954929289)) (node (lf 26940786663461) (lf 139103053766869) (lf 15033171975) (lf 26940786663461)) (node (lf 12617973908) (lf 59930162339885) (lf 139649520484396) (lf 12617973908)) (node (lf 17114325151) (lf 14093884494345342271550) (lf 131955757547606) (lf 17114325151))))) (node (node (node (node (lf 872488965) (lf 175926223028272) (lf 1153061708313116862) (lf 131956428636256)) (node (lf 828750302635262088) (lf 1712335) (lf 3260747) (lf 828750302635262088)) (node (lf 101166882300040) (lf 123709890928797) (lf 17046683655) (lf 101166882300040)) (node (lf 1556664) (lf 139104127393965) (lf 116560715481146) (lf 1556664))) (node (node (lf 109961364504713) (lf 1613893) (lf 3227907) (lf 109961364504713)) (node (lf 4228112411) (lf 1744981) (lf 3457381) (lf 4228112411)) (node (lf 1062952877965025420) (lf 140202833862871) (lf 138548666662936) (lf 1062952877965025420)) (node (lf 12752224443) (lf 62129856946225) (lf 138551351017536) (lf 12752224443))) (node (node (lf 1187857) (lf 114912455614661) (lf 3326223) (lf 1187857)) (node (lf 35736342732817) (lf 696345) (lf 3252619) (lf 35736342732817)) (node (lf 26941055115281) (lf 195720318328900) (lf 139648446742556) (lf 26941055115281)) (node (lf 139101174472877) (lf 8523800679) (lf 131954818023496) (lf 139101174472877))) (node (node (lf 14295441557) (lf 7315529805) (lf 3522861) (lf 14295441557)) (node (lf 123705863905425) (lf 68725718605853) (lf 3383707) (lf 123705863905425)) (node (lf 106114751766673) (lf 62129722712109) (lf 105564659515436) (lf 106114751766673)) (node (lf 140200686117051) (lf 139104127525053) (lf 17047347326) (lf 140200686117051)))) (node (node (node (lf 73735) (lf 175926222913568) (lf 141304359002305) (lf 16107044964)) (node (lf 102265185861787) (lf 1712209) (lf 3244369) (lf 102265185861787)) (node (lf 1044936280432255112) (lf 139103053717709) (lf 102264782405656) (lf 1044936280432255112)) (node (lf 1556630) (lf 62129856929895) (lf 12483084346) (lf 1556630))) (node (node (lf 9887797121270329483268) (lf 97926090784102505085681668) (lf 3416479) (lf 9887797121270329483268)) (node (lf 14966595743) (lf 14765695124) (lf 3309933) (lf 14966595743)) (node (lf 4228243495) (lf 140202699579551) (lf 102265050841116) (lf 4228243495)) (node (lf 12953559227) (lf 1657386792527724592) (lf 14227767363) (lf 12953559227))) (node (node (lf 5435957257) (lf 128107132035269) (lf 3522845) (lf 5435957257)) (node (lf 53330676293649) (lf 1794139) (lf 3449251) (lf 53330676293649)) (node (lf 35737416572945) (lf 1603340847750348836) (lf 11274838056) (lf 35737416572945)) (node (lf 9298023808194401632412) (lf 8389615707) (lf 14228774996) (lf 9298023808194401632412))) (node (node (lf 10671562903) (lf 14027432133) (lf 3375425) (lf 10671562903)) (node (lf 8265006124671624773776) (lf 68725718556749) (lf 10469212167) (lf 8265006124671624773776)) (node (lf 132504104607913) (lf 68727060930661) (lf 116559775957036) (lf 132504104607913)) (node (lf 140200686117039) (lf 1153060608667254972) (lf 14227914836) (lf 140200686117039)))) (node (node (node (lf 22541666164741) (lf 7121298999747529801888) (lf 141304224686305) (lf 16912449638)) (node (lf 85837127537679366701088780) (lf 123709085556937) (lf 3244383) (lf 85837127537679366701088780)) (node (lf 59926672416805) (lf 1826911) (lf 10201194520) (lf 59926672416805)) (node (lf 12953526441) (lf 69826438291503) (lf 109964048269376) (lf 12953526441))) (node (node (lf 385055) (lf 1630279) (lf 3227913) (lf 385055)) (node (lf 12819095703) (lf 14899929238) (lf 3342703) (lf 12819095703)) (node (lf 16040468655) (lf 6510223393) (lf 13892812828) (lf 16040468655)) (node (lf 16980091067) (lf 9445818464107209818288) (lf 16912449603) (lf 16980091067))) (node (node (lf 11879456905) (lf 1044949476249747592) (lf 3326247) (lf 11879456905)) (node (lf 106113677910169) (lf 14967087323) (lf 3219847) (lf 106113677910169)) (node (lf 97318524526761) (lf 132506789159081) (lf 117659019165736) (lf 97318524526761)) (node (lf 69823350956091) (lf 8523833403) (lf 1695844) (lf 69823350956091))) (node (node (lf 1253401) (lf 13758931085) (lf 3506497) (lf 1253401)) (node (lf 1324083581899038726) (lf 123709890978005) (lf 13422362631) (lf 1324083581899038726)) (node (lf 12685090965) (lf 68727060930605) (lf 11543560236) (lf 12685090965)) (node (lf 17114325179) (lf 14093884496544902529086) (lf 123159664394326) (lf 17114325179)))) (node (node (node (lf 92919001391241) (lf 9445602264933327044768) (lf 1157564759124345024) (lf 139654889193596)) (node (lf 8117414157133615939724) (lf 132505178546321) (lf 3490145) (lf 8117414157133615939724)) (node (lf 129754989985965) (lf 105784551419033653416149022) (lf 123155503644696) (lf 129754989985965)) (node (lf 12953526425) (lf 140203907735727) (lf 123158187999296) (lf 12953526425))) (node (node (lf 1433759) (lf 14362984647) (lf 3211535) (lf 1433759)) (node (lf 35736342749209) (lf 712777) (lf 3457393) (lf 35736342749209)) (node (lf 35737416622125) (lf 1153045214564941984) (lf 10469802012) (lf 35737416622125)) (node (lf 12953559213) (lf 1666398940255895602) (lf 117661166649416) (lf 12953559213))) (node (node (lf 7674638256168252833928) (lf 1794255) (lf 3522857) (lf 7674638256168252833928)) (node (lf 106113677893777) (lf 1810525) (lf 3441021) (lf 106113677893777)) (node (lf 132503030849705) (lf 13355992209000642732074) (lf 131952670539816) (lf 132503030849705)) (node (lf 69823216705567) (lf 208915598884956) (lf 16107823216) (lf 69823216705567))) (node (node (lf 720660063086346376) (lf 663631) (lf 3227973) (lf 720660063086346376)) (node (lf 1333091880732508196) (lf 121510733455517) (lf 819207) (lf 1333091880732508196)) (node (lf 1507476) (lf 110016382146554406048989228) (lf 105565599039546) (lf 1507476)) (node (lf 9371810785588751483038) (lf 141304358756543) (lf 138552827412566) (lf 9371810785588751483038))))) (node (node (node (node (lf 4630585349) (lf 175926223028256) (lf 140203706269886) (lf 138553498501216)) (node (lf 1269787) (lf 1695943) (lf 3293515) (lf 1269787)) (node (lf 127555698294953) (lf 139103322218701) (lf 85772107743256) (lf 127555698294953)) (node (lf 12752191638) (lf 131957301805228) (lf 117660227125306) (lf 12752191638))) (node (node (lf 24740957921293) (lf 55531042054213) (lf 3252619) (lf 24740957921293)) (node (lf 6375858207) (lf 5704933445) (lf 3539301) (lf 6375858207)) (node (lf 1433647) (lf 123710025162911) (lf 139648178307096) (lf 1433647)) (node (lf 104466222637210) (lf 1657386792662171728) (lf 139650862661696) (lf 104466222637210))) (node (node (lf 1140957193) (lf 128106595147973) (lf 3424537) (lf 1140957193)) (node (lf 53330676293661) (lf 794697) (lf 3375481) (lf 53330676293661)) (node (lf 62125695672361) (lf 195720318328868) (lf 94569274638376) (lf 62125695672361)) (node (lf 12684992669) (lf 3080310) (lf 138551887888456) (lf 12684992669))) (node (node (lf 14295474325) (lf 5436448781) (lf 3178801) (lf 14295474325)) (node (lf 123708011454617) (lf 68725987057749) (lf 3408255) (lf 123708011454617)) (node (lf 132504104607917) (lf 68726792478821) (lf 11543273516) (lf 132504104607917)) (node (lf 12953575599) (lf 140754468831452) (lf 117661971955796) (lf 12953575599)))) (node (node (node (lf 319495) (lf 106115691421873) (lf 141304358904033) (lf 16912449636)) (node (lf 119857371906203) (lf 62128917192781) (lf 3342673) (lf 119857371906203)) (node (lf 58827831877675) (lf 121510330736797) (lf 105563317338136) (lf 58827831877675)) (node (lf 1581241) (lf 69826572574827) (lf 131953878499386) (lf 1581241))) (node (node (lf 95118293082253) (lf 117111747322053) (lf 3482023) (lf 95118293082253)) (node (lf 10671579287) (lf 14295793812) (lf 3211631) (lf 10671579287)) (node (lf 7449468967) (lf 1843297) (lf 105563585773596) (lf 7449468967)) (node (lf 106115557187757) (lf 141303419363565) (lf 15033172035) (lf 106115557187757))) (node (node (lf 3288604689) (lf 1044949476249747652) (lf 3178785) (lf 3288604689)) (node (lf 87046200935750735069642768) (lf 6376104027) (lf 3473785) (lf 87046200935750735069642768)) (node (lf 62126769446953) (lf 1612353545167495238) (lf 109962437656616) (lf 62126769446953)) (node (lf 1564735) (lf 8389615675) (lf 14362992726) (lf 1564735))) (node (node (lf 14429659287) (lf 15906513101) (lf 3408193) (lf 14429659287)) (node (lf 55528357437477) (lf 68725718556701) (lf 11274616839) (lf 55528357437477)) (node (lf 132503030800529) (lf 62129722662989) (lf 117659287601196) (lf 132503030800529)) (node (lf 140200686117023) (lf 139104060407996) (lf 131955623329876) (lf 140200686117023)))) (node (node (node (lf 22541666230281) (lf 9445602264933595545776) (lf 141304224686273) (lf 17046683750)) (node (lf 10478164982626875818004) (lf 132506252353741) (lf 3277151) (lf 10478164982626875818004)) (node (lf 11068532859376786292772) (lf 69825498701855) (lf 13892780056) (lf 11068532859376786292772)) (node (lf 12953526425) (lf 110620845065368920025317422) (lf 13893107776) (lf 12953526425))) (node (node (lf 9961593105864873607174) (lf 56630687899719) (lf 3178765) (lf 9961593105864873607174)) (node (lf 14966579351) (lf 14430027926) (lf 3375473) (lf 14966579351)) (node (lf 16040583343) (lf 12986944728738600452128) (lf 116558702215196) (lf 16040583343)) (node (lf 103916399599773) (lf 9445818464106941382832) (lf 17046683715) (lf 103916399599773))) (node (node (lf 11879587985) (lf 12175328519692063703106) (lf 3408169) (lf 11879587985)) (node (lf 123705863954585) (lf 14832853147) (lf 3375485) (lf 123705863954585)) (node (lf 106114751783085) (lf 16108036296) (lf 123156577386536) (lf 106114751783085)) (node (lf 69823350956079) (lf 2072701) (lf 835663) (lf 69823350956079))) (node (node (lf 2214797321) (lf 15906611405) (lf 3522881) (lf 2214797321)) (node (lf 1324114368627269638) (lf 139103322218715) (lf 1695751) (lf 1324114368627269638)) (node (lf 12617973908) (lf 68726792429645) (lf 131952938975276) (lf 12617973908)) (node (lf 140200551866543) (lf 14093884496544902398014) (lf 14362116182) (lf 140200551866543)))) (node (node (node (lf 110511187435657) (lf 9445602263833815416992) (lf 1157564759124213952) (lf 110511187435657)) (node (lf 8117414157133615890572) (lf 132506252353681) (lf 3514795) (lf 8117414157133615890572)) (node (lf 129754184654988) (lf 123710025195735) (lf 10201366552) (lf 129754184654988)) (node (lf 12416524441) (lf 139654017433774) (lf 12885721152) (lf 12416524441))) (node (node (lf 1695903) (lf 1646665) (lf 3244303) (lf 1695903)) (node (lf 53330676293663) (lf 712729) (lf 3482023) (lf 53330676293663)) (node (lf 35737416622121) (lf 9445746397716005126304) (lf 10469818396) (lf 35737416622121)) (node (lf 12953559197) (lf 1040503) (lf 123158724870216) (lf 12953559197))) (node (node (lf 1220629) (lf 14631420108) (lf 3195179) (lf 1220629)) (node (lf 123705863938193) (lf 68725987057755) (lf 3473789) (lf 123705863938193)) (node (lf 132504104607919) (lf 1941613) (lf 138549740404776) (lf 132504104607919)) (node (lf 12953575611) (lf 208915598770268) (lf 16912449615) (lf 12953575611))) (node (node (lf 828750302635278484) (lf 647239) (lf 3227975) (lf 828750302635278484)) (node (lf 1333091880732508168) (lf 139103053766813) (lf 835591) (lf 1333091880732508168)) (node (lf 1540244) (lf 139104396091597) (lf 12482797626) (lf 1540244)) (node (lf 1581121) (lf 140754603065566) (lf 139652339056726) (lf 1581121))))) (node (node (node (node (lf 1409392645) (lf 1441187619047604256) (lf 141304359002353) (lf 139653010145376)) (node (lf 102815008792731) (lf 1827023) (lf 3342667) (lf 102815008792731)) (node (lf 127555698237576) (lf 123709890863261) (lf 92369177608216) (lf 127555698237576)) (node (lf 1507478) (lf 138554371571884) (lf 123157785346106) (lf 1507478))) (node (node (lf 42334217805837) (lf 55531042086981) (lf 3285391) (lf 42334217805837)) (node (lf 10805829783) (lf 14765695172) (lf 3359079) (lf 10805829783)) (node (lf 4228259887) (lf 140202833862815) (lf 92369446043676) (lf 4228259887)) (node (lf 12617998490) (lf 1657386792662171696) (lf 13422362691) (lf 12617998490))) (node (node (lf 2214731785) (lf 110514274869385) (lf 3522841) (lf 2214731785)) (node (lf 35736342700049) (lf 794649) (lf 3408249) (lf 35736342700049)) (node (lf 35737416605713) (lf 1603340847750348836) (lf 102265856147496) (lf 35737416605713)) (node (lf 16980091053) (lf 8523849851) (lf 139651399532616) (lf 16980091053))) (node (node (lf 116558702772373) (lf 5167947789) (lf 3260721) (lf 116558702772373)) (node (lf 123708011454609) (lf 68725987057741) (lf 3441023) (lf 123708011454609)) (node (lf 132503030833297) (lf 59930565189677) (lf 109962706092076) (lf 132503030833297)) (node (lf 12953575583) (lf 140754468831420) (lf 123159530176596) (lf 12953575583)))) (node (node (node (lf 581639) (lf 141300197744829) (lf 141304358904001) (lf 17046683748)) (node (lf 119859250970779) (lf 62128917192721) (lf 3277149) (lf 119859250970779)) (node (lf 1342104577880981547) (lf 139103053717661) (lf 10201096216) (lf 1342104577880981547)) (node (lf 1515689) (lf 69826572574823) (lf 138550948364346) (lf 1515689))) (node (node (lf 112711552966797) (lf 13691846853) (lf 3547567) (lf 112711552966797)) (node (lf 12819095707) (lf 14899929286) (lf 3285391) (lf 12819095707)) (node (lf 7449600047) (lf 6510338129) (lf 10469531676) (lf 7449600047)) (node (lf 12685107373) (lf 132507192107217) (lf 835651) (lf 12685107373))) (node (node (lf 5436088337) (lf 936859236700815496) (lf 3277089) (lf 5436088337)) (node (lf 106113677910173) (lf 6241869851) (lf 3539321) (lf 106113677910173)) (node (lf 62126769446929) (lf 1612353545167495206) (lf 13892911144) (lf 62126769446929)) (node (lf 35738356244527) (lf 8523833451) (lf 15033172047) (lf 35738356244527))) (node (node (lf 14429708439) (lf 14832738501) (lf 3440961) (lf 14429708439)) (node (lf 55528088969221) (lf 68725718491165) (lf 11543085063) (lf 55528088969221)) (node (lf 132504104607889) (lf 62129722662957) (lf 123156845821996) (lf 132504104607889)) (node (lf 12819325103) (lf 2089087) (lf 138552693194836) (lf 12819325103)))) (node (node (node (lf 40134926082057) (lf 9445602264933595545760) (lf 141304224555201) (lf 138554572243056)) (node (lf 10478164982626875817996) (lf 132506252353737) (lf 3318163) (lf 10478164982626875817996)) (node (lf 11068532859376786243596) (lf 69825364451415) (lf 116558433779736) (lf 11068532859376786243596)) (node (lf 12416524441) (lf 110621361578709332567638062) (lf 116561118134336) (lf 12416524441))) (node (node (lf 1433745) (lf 98530627489893313900199942) (lf 3326221) (lf 1433745)) (node (lf 1318945) (lf 712789) (lf 3408241) (lf 1318945)) (node (lf 1450033) (lf 1153045214564942032) (lf 117658213859356) (lf 1450033)) (node (lf 139100906021037) (lf 9445818463007429755056) (lf 13893173320) (lf 139100906021037))) (node (node (lf 14027071633) (lf 1695949) (lf 3424553) (lf 14027071633)) (node (lf 123708011454623) (lf 14967070875) (lf 3391869) (lf 123708011454623)) (node (lf 132503030849709) (lf 15638003880) (lf 11275108392) (lf 132503030849709)) (node (lf 69823350956063) (lf 1711436586065690716) (lf 1695846) (lf 69823350956063))) (node (node (lf 10330320810210796666888) (lf 8707854109071898083468) (lf 3547567) (lf 10330320810210796666888)) (node (lf 1384489) (lf 123709890977949) (lf 14227767303) (lf 1384489)) (node (lf 1540280) (lf 68726792429613) (lf 138550008840236) (lf 1540280)) (node (lf 17114325167) (lf 14093884496544365527102) (lf 14362132566) (lf 17114325167)))) (node (node (node (lf 110512261177481) (lf 565315) (lf 1157564758318907584) (lf 110512261177481)) (node (lf 4228128799) (lf 8855378520966094717072) (lf 3391845) (lf 4228128799)) (node (lf 1062952877965025420) (lf 140202833862875) (lf 10201382936) (lf 1062952877965025420)) (node (lf 106115288604825) (lf 1974385) (lf 12885737536) (lf 106115288604825))) (node (node (lf 1695919) (lf 44535120437257) (lf 3260687) (lf 1695919)) (node (lf 35736342732825) (lf 794709) (lf 3391859) (lf 35736342732825)) (node (lf 62126769446959) (lf 1153045214564843680) (lf 131951865233436) (lf 62126769446959)) (node (lf 16980123837) (lf 974951) (lf 13422592072) (lf 16980123837))) (node (node (lf 10537345173) (lf 5436448837) (lf 3391789) (lf 10537345173)) (node (lf 123708011454621) (lf 53332555816989) (lf 3539325) (lf 123708011454621)) (node (lf 97318390276241) (lf 62129722712165) (lf 139649252048936) (lf 97318390276241)) (node (lf 106115691405487) (lf 141304224653501) (lf 16913129596) (lf 106115691405487))) (node (node (lf 828746454143238280) (lf 778319) (lf 3195211) (lf 828746454143238280)) (node (lf 1333091880732491784) (lf 123709890928845) (lf 16107044871) (lf 1333091880732491784)) (node (lf 12819308695) (lf 139104396091565) (lf 109963645616186) (lf 12819308695)) (node (lf 35738356162593) (lf 140754603065534) (lf 15033204832) (lf 35738356162593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179a30ec1490405 0x97230fc5e50572 0x102188c2fd0622 0x1192310c0dd01a2) (w 0x131a232c43909a2 0x189626b862389b2 0x18a61ec8627878a 0xf92315c3cd07b1)) (q (w 0x130c240462d8602 0x18be00082550846 0x18c617c830b04b9 0x128a319c42f08e9) (w 0x10942114635897a 0x132c23740018002 0x814212c4c90847 0x18e60c8817a8c6f))) (q (q (w 0x41231dc4e3094d 0x6c081463d831e 0x1906031817a8c7f 0xa7419e46438322) (w 0x191e26c84d68c8b 0xbfc12e464988da 0x324102464b85e6 0x193e21784ce8c9b)) (q (w 0x10a601a84290885 0x692221c06502f9 0xbb41ed4651810e 0x195615e85ba8ca7) (w 0x82a32bc4e308d5 0x129c1a74659817e 0x196e26584c8894f 0x138232ec1cd0305)))) (q (q (q (w 0x195c270465f89c6 0x195e32f84b489c3 0x126a330c647096d 0x1924105449b893a) (w 0x18c631883e8893b 0xab2331c3030555 0x2cc03846658446 0x11fa038c183030e)) (q (w 0xd412a843b09a6 0x19a6058808c8ccf 0x19ae0cd819d0a91 0x166a336c16b0211) (w 0x132c250466f8812 0x19c614b83408943 0x5da339c29704a5 0x134c22e46758376))) (q (q (w 0x117e26c845e88bb 0x11d623a864f0789 0x193e1e284250411 0x94c128826b0461) (w 0x94e1bf83e684a3 0x5da33bc1bf02ed 0x136424f4679833a 0x10225bc4b70cf7)) (q (w 0x188c24f467d82b2 0x118625e84608c47 0x602225c42f0895 0x784020467f83ca) (w 0x1a060cb818683c3 0x602341c4bd09b9 0xf341ed40a98152 0x1a1e23a820a8d0b))))) (q (q (q (q (w 0x1a261e3837707b1 0x41a212c4250415 0x674320468b832e 0x1a3e0e386788d1b) (w 0x147a348c1c702ed 0x9bc1f24693877e 0x1a56118826f84e2 0x42a34bc1f90309)) (q (w 0x1364224410b82c2 0x1a661df85588893 0x10234dc1c702f9 0x85c0f5c1eb03da) (w 0x7340c041ed8816 0x150c20486308d3b 0xaaa318c5390a82 0xb3c19a469f861e))) (q (q (w 0xa4c1a042cf85a2 0xcd60e4867885a3 0xfa2350c06502f5 0x7d40d146a38392) (w 0x67402f817883eb 0x1a9e0a980408d4b 0x10020efc1df03c1 0x2240d341e18646)) (q (w 0x1aa60f781a28113 0x5da355c1af0349 0x5da356c18f0392 0x11fc12a46af831e) (w 0x1ace0c781068d63 0x19da35ac38f0749 0x6640bb46b78332 0x21c0f881a48d73)))) (q (q (q (w 0x1aee209825283e3 0x1af602f81c902f9 0x1afe2f684130bcd 0xfde1fc83b907ed) (w 0xf621fcc0af0115 0x4cc02046c1878e 0xef41e2405580aa 0x1b0e1be825c8267)) (q (w 0x5760b7815d0081 0x1b161e283bf0a79 0xfa20adc15b0081 0x18941ec46c7837e) (w 0x1b2e16a808c8d93 0x80a24fc49f0689 0x61a324c3d90c92 0x108c22246cd80da))) (q (q (w 0x48e0178122888b 0x123c12a84270905 0x120e1df8614884f 0x40a247c353076d) (w 0x65c0c2407980f2 0x1b40c246cf80da 0xad603682b48da3 0x952369c0bf0409)) (q (w 0x108c22b44818902 0x115e26584568847 0xd12211c42301fd 0x10ac24f46238c46) (w 0x122426884388857 0x10b422c4489806a 0xdbc215846c885b 0x116601781208857)))))) (q (q (q (q (q (w 0x5e224fc06502f1 0x1b5e0df86d580c6 0x111a21dc43b0069 0xdac1ec442f885e) (w 0x128e34184a2888f 0x128c1a1468387ae 0x119623280348db3 0x1b6e0b181550081)) (q (w 0xf6436ec6610755 0x1b8611283428dbf 0x5d2371c4a30689 0x7940c146e5837a) (w 0x1ba617c82d88dcf 0x602054c0a70151 0x6bc0be4181814e 0x121e24382548dd7))) (q (q (w 0xf34376c2e907b5 0x19fe0c9867e8ddf 0x12e2219c4c30865 0x11ea264c4c90996) (w 0xf1c1fa447b8986 0x1bce00f81088de3 0x7cc20046f582da 0x1be60f481828def)) (q (w 0xed20c4c06b0311 0xaca37dc2890506 0x1bfe19186fd80da 0x1c060fb81f90081) (w 0x16620b4c1690cf9 0xc8c157467d856e 0x1c1615b85f48e07 0x1c1e0f381e50081)))) (q (q (q (w 0x120a384c1330bc5 0xb4c1574483877a 0xef431383da8e17 0x9d412e470d878e) (w 0x1b342a9470f876e 0xd4c010866c8e23 0x1c4e38381828cdb 0x4ca37ec6fd0b31)) (q (w 0x135c26c8715898e 0x1c5e16d870c89af 0x17ca253c4e3094d 0x146a2f9c2bf056e) (w 0x10fa38cc2bf0586 0xf1c1ed443f895e 0xa1c141833e8e37 0x1040ef86508e3b))) (q (q (w 0x5560b181550382 0x113621c84d10899 0x194616082bf0b79 0x199a226c44d0069) (w 0x68a18bc319062e 0xd4c082431983e6 0x4cc31283d68e3f 0x840414721878e)) (q (w 0x1c9616185148e47 0x60a158c06d0561 0xb0c2864727832e 0x1cae161850a8e53) (w 0x1462396c06f0309 0x1422397c2b70586 0x12bc22747318586 0x197c262444f88ce))))) (q (q (q (q (w 0x134c25644678de2 0xe5612a839508fe 0x55e0b381570081 0xd20b3c389069d) (w 0xc8c19d443f887e 0xd3e1c7834e88ff 0xe7204cc0990d95 0x17cc30f439d8512)) (q (w 0xa7e141829e895b 0x101202ac28900a9 0x9ec14844af83e6 0x8de00782368523) (w 0x8aa00cc00b0031 0x9fc18d422b843e 0xe6614083988637 0x3ca1cbc281072d))) (q (q (w 0x3407a40f3801a 0x17ce1a986f481eb 0xe5230fc3bf0789 0x1bec38743958502) (w 0x10f621e80348d97 0xd221cc4390069 0x121412a40358882 0xd6e254835a84ab)) (q (w 0xeea220c4bf0775 0x138c1ad43bb8982 0x121625e84ba86b7 0xeea220c4d90881) (w 0x11dc23143bb8996 0x116e23b845a88c7 0x11e221cc4d10871 0x134c358447789a6)))) (q (q (q (w 0x11f6261847c88f3 0xd2228c4c308a1 0x125c12a4035892e 0x10de234843684ab) (w 0x8da229c46908a5 0x8e211bc27d0442 0xa1411d4239850a 0x11a629986308477)) (q (w 0x69a215c0ed0855 0xf2424042d585aa 0xf741ec82e305de 0x4060808182892f) (w 0x16e00e829b00b5 0x12a616382c50a21 0x12a428d82c90b79 0xaec16485188953))) (q (q (w 0x12ec32a85108977 0x149416485c68977 0x174415c85cc897b 0x17441638514897f) (w 0x1bc05882b28983 0x6c0af81028163 0x60c03581ef0082 0x57c35341ef830e)) (q (w 0x13421484988987 0xf6c05082cd0636 0x191c37882050406 0x133c263865f0c66) (w 0x199a24cc3c7098a 0x252265c13f06c2 0xeaa04ac2e9018a 0x3b41a244d1828a))))))) (q (q (q (q (q (q (w 0x13660a0820289a7 0x15d2271c14d0411 0x45a2dec5690d86 0x3fa0a1c143004a) (w 0xdfc1f54631802e 0x89611283488cab 0x1a9e1e1838f07e5 0x1a9a19ec28b0679)) (q (w 0x74c270c20309c2 0xf4c35346b187a6 0x12de25b83a68d87 0x1bd606480bf0a71) (w 0xd2237dc65d0405 0x75c21e470f8cf6 0x1d407f473383aa 0x1cd62ca825c80eb))) (q (q (w 0x17aa0c5c0690315 0xe241ff46b18d62 0x1b4a39bc3a7039a 0x195c1d3473983a6) (w 0x1cf60c681768e77 0x76c1fa473f837e 0xe341af83a683b7 0xe3c1e183f086bf)) (q (w 0x1d0e0f3815c8e83 0xfd23a2c1d30d85 0x153c12e474783a6 0x7641c883f28e93) (w 0xc540ed474b87a6 0x9fc1f841db87a6 0x2841fa43158502 0x31c104474d813e)))) (q (q (q (w 0x73c101474f8296 0x7441024751827a 0x2407f47538176 0x72429447558026) (w 0xa041d44757838e 0x101c301475984f6 0x104c303475b8812 0x16923adc75b0c32)) (q (w 0x105c303466f8cde 0x6340bc440b8816 0x6fc0e4852c8ebb 0x1d860e984d88ebf) (w 0x1d8e29284090e31 0x131432f87450a3d 0x1d8e3b183bd078a 0xa860b882a10881))) (q (q (w 0x812091c12304b9 0x104c38c4441818a 0x14323b1c7630a42 0x6fc3ae47658e7e) (w 0x143420b87188ecf 0x1a423b1c2c30ec6 0x1d8c3954769831a 0x5140a685628e57)) (q (w 0x1dae2ed825c8ec7 0x3ea3b6c37f0706 0x76409c83f3025a 0x12941a2413987a6) (w 0x1c6423f872e83b3 0x14223b7c52508ff 0x6fc0e3850d0ec2 0xef41e284cf0c66))))) (q (q (q (q (w 0xb0c285876f07d2 0xb1c2f3472b8e56 0xce23b8c4090edf 0xfd41d583130516) (w 0x7f40e9814d083e 0x197c266848507a6 0x1dce1de83c5098a 0x165a3bac5cb04b9)) (q (w 0xdfc2f687730e7a 0x1dce3b885f106ba 0xa3c115847b0879 0xeac3188755051a) (w 0x179c2f681db028a 0x4e41a58417082a 0x15ac3b080ed0b2e 0x116c33d84850ee6))) (q (q (w 0x131c266865f0c66 0x13dc1e284c5099e 0x1dc42f883bd0b92 0x160c1f685e906ba) (w 0x76e0a682028273 0x71c2cb87630d61 0xa363b885f1037e 0xa34147c2c70d7d)) (q (w 0x179209cc5830272 0x179c15e833b0646 0xfd2146c5f1058e 0x179c32f833b0626) (w 0x74c3b082c708d6 0x6fc0e385970ad6 0xfa414683d3077a 0x160c28b81390a2e)))) (q (q (q (w 0x177c12e41398e56 0xd2e2448290851b 0x12261d383ab025a 0x1be20b8c1710001) (w 0xb0c2f74631831a 0x4e609c86b18a46 0x85a372c18d0dc9 0x1be60c6821d0e86)) (q (w 0x141a1c5c38b0699 0x1512395c5510586 0x4e439547438292 0x1d561b585e88e57) (w 0xc8c19c828b0dbe 0x106c16182bd0bca 0xf540fe814d0842 0xf5a210c39f079a))) (q (q (w 0x14a236fc2eb06e2 0xbc23b1c1bd0376 0xb242dc42f1884e 0x17c420885e6884f) (w 0xf623b8c133058e 0x1dc426386470eaa 0xf3421082c30b2e 0x74c1f944218e56)) (q (w 0x10343074771877a 0x82a3b9c60b0bfe 0x199a3bbc14b018e 0x199a3bcc4f90b5a) (w 0x12aa3bdc5030b6a 0x17c212ac37b04aa 0xb1c1de85e7081a 0xd942f4437b878a)))))) (q (q (q (q (q (w 0xdec263864707b2 0x74c37844ab879a 0x179c20685f1077a 0x12ac24382dd059a) (w 0xf641ed842904d2 0x165c3a887530eee 0x17242d584f7079a 0x133c31984c50cbe)) (q (w 0xdee1bd84c70c8e 0x17b41bd84190edd 0xdee39584210586 0x191c1ec836b0a39) (w 0x199a210c3cd098e 0x80c1ac874d0296 0xef40e98771040a 0x1084290840d0a4a))) (q (q (w 0xb9413482e10a36 0x191c3a883d907b6 0x133c263865f0c66 0x13a428783cd098a) (w 0xf12255c50d0a26 0x12ae25586938d26 0x108429084190e31 0x8a407783488843)) (q (w 0x12ac210869281df 0xd26395837b0a2e 0xdee09e81d50405 0x199c05d81d70409) (w 0xb0c2c1442186f6 0xd261a484ab8a16 0x194a1cac1290729 0x4a407d4771879a)))) (q (q (q (w 0xc743ba412d825a 0x179c2f282d10676 0xb2416382bd0b72 0x1d1a168c3490586) (w 0xcec2928313077a 0xf6c172851b08fe 0x1314263865f0c8e 0x145c1e6850d0d26)) (q (w 0xa640c6871285cb 0xb0438c83410a22 0xb4428b851505ca 0x1082168c72b0692) (w 0xb4425542e58eee 0xd262e7877885a3 0x134a210c14d0cb1 0x6ec10e447f86ee))) (q (q (w 0x19841d244ab82ca 0x13741ec465987b2 0x1a4e23f83770c6a 0x1b04330c661074d) (w 0x1cae0de852a8e27 0x1baa3bcc49d07b9 0x11dc218477d80c6 0xb1c15f80190456)) (q (w 0x61a120c241000a 0xd9c26944318322 0xbcc18f833a86cf 0x1dfe11782a688ef) (w 0x56a3c0c1af02ed 0x2f4102415b82da 0x108e211820a817b 0x822038c18f00e1))))) (q (q (q (q (w 0x18cc37d47838192 0x1e1617c83e88df7 0xf9a3c3c36f074d 0xf9a3c4c35d0392) (w 0x1e361bf878b838e 0x199a3c7c2f90555 0xb6c15343d187a2 0x75409f82088f23)) (q (w 0xf3e1e783d08f27 0xf4621c84350051 0x1cf221ac6db0429 0x88c1a144398376) (w 0x199a3cbc24f0f2b 0xf621c6c391071a 0x132c33383918792 0xd841c844cb827e))) (q (q (w 0x7540eb866686c3 0x1b7636e83dc8723 0x36c06787070869 0x36e11c82ae819f) (w 0x32e0a580cb0415 0xb7421ac3cb07b5 0x1a9c1c7873a85bb 0x198e03286628e77)) (q (w 0x13943ccc67b0685 0xf241b483d88f37 0x1e7633d847e86d3 0x1ac34b479f898e) (w 0x12402583aa8d2f 0x1e8614b83b48093 0x1fa3d1c37f0c59 0x1b0203fc083014e)))) (q (q (q (w 0xdac053c1330c4a 0xb8e17184348c4b 0xf6221ac6e30d11 0x110a371c3c906ca) (w 0x14cc12e47a5838a 0x1ea61e386ec8f4f 0x14e0828053020d 0xfc23d5c4a10689)) (q (w 0x197c1c786b5065e 0xcbe26e848509aa 0xa0c14282310499 0x191c344424d84ae) (w 0xa2414383fc8d6b 0x1ebe0e281748f5b 0x8523d8c3c3069d 0x5242b547b383ba))) (q (q (w 0x7cc0c147b58b2e 0x6960d981a48f6f 0x1c4a3dcc1b102f1 0xdac39d471386d6) (w 0xe4c1f947bb878e 0x1b021c9c3c303aa 0x7dc0c147bd86e6 0xd0c25183dc8f7f)) (q (w 0xab4155822305b6 0x1f060f983fe855b 0x60a1cec39d0769 0x148a059c1870166) (w 0x6cc0bb43b58d6a 0x1f0e1b9860c8d6b 0x97214fc26b053d 0x6cc1f447c58bc6)))))))) (q (q (q (q (q (q (q (w 0x8de11b838a8f8f 0x19ba1c5c58104b9 0x1db42de440b8816 0x6060fc81808b7b) (w 0x1dea0f7c19703dd 0x71409145e18bc2 0x9fe13f83168247 0x33a18bc2810719)) (q (w 0x1d6424440cf8382 0x12260a784ca871b 0xe32197c3c3065d 0xe04146438d801a) (w 0x113622680cc8997 0xf72337c05f0f71 0x7aa3bdc37505ce 0x1ee610e821702de))) (q (q (w 0xaa201ac0350961 0xe3c25b426b84d6 0x78e0f181a28963 0xf62044c1b50111) (w 0x9d41f444b78772 0xc3415347c987ce 0x9c422c47cb845a 0x97222cc1b5045e)) (q (w 0x22422c82a7061a 0x11643e5825c88b3 0xe0c12e44598112 0x224017825c8f97) (w 0x188e31183c4805f 0x1c823e6c4750405 0x55408c47cf86d6 0x184a0aac1b5005e)))) (q (q (q (w 0x133424283a7071e 0x1f2c30d83bd078a 0x224017812106ba 0xbc08c8137036a) (w 0x1f460da8319036a 0x1f4e0da802f0241 0x1f4c3e584cb0c2d 0x68a3e8c0890fa2)) (q (w 0x22412e47d3839a 0x1f561b586088113 0x167c2d287bb0b41 0xd0430047bb8b3a) (w 0x120c32782bf016e 0x1f5e1e3873b0bd6 0x2741a0805f0e31 0x17c4241864f016e))) (q (q (w 0x2dc104409d8fae 0x133c30186330682 0x18641e183c5057e 0x1eec04e85ed0c22) (w 0xd7413a826d0836 0x55408c8121026e 0x2243e883d508b2 0x2760da802f0632)) (q (w 0x47e0ab8381023d 0x7c408f87d30139 0xbe0da802f0112 0xe9a044c4b10689) (w 0x1b2430f409d8992 0xb0412685b6823f 0x6cc35741218b96 0x1eb40fd818282ab))))) (q (q (q (q (w 0xfc01e83df031e 0x101c3d6403f8d6e 0x55401f86ae836b 0xfe2a78257070e) (w 0x69a0aac18f0f01 0xabc2e641f1835e 0x9b625785e2849b 0xa241e683c70716)) (q (w 0xf7e12d828704ae 0xf7c22cc11f0bad 0x96c3b684cb06ba 0xfe2ed803f0963) (w 0x12fa264c0e50e39 0x191c1ec44bf8562 0x1db618083368d93 0x178a3ddc3bf0c45))) (q (q (w 0x188a0dac3bd036a 0x4441c381b506ba 0x175a3ebc5d304ae 0x12c42ed47d9877e) (w 0x15a407687d68963 0xfc2ed85d30962 0x12c602f86e4807f 0x1f5e2b483770ba5)) (q (w 0x12fe1428287097d 0x1f6e14282870561 0x176c25f84190991 0xa1c15e824c8fbb) (w 0x194372424d850a 0x1b961268514850b 0x13023eec5950fba 0x130619684bf897e)))) (q (q (q (w 0x100c09b81cd0405 0xa1c144840d0766 0x1f7e01f85db0506 0xa1c10580b70671) (w 0xf1426786330506 0x12641ac827e8fc3 0x13d413c83f507e6 0x9a4262865f0b52)) (q (w 0x1f8e263864707b6 0x199c3f2c3650ba5 0x75c3d287a705c6 0x5040a585690fc6) (w 0x9e412d82570fc2 0xb6c2e885a909ea 0x131c32383db04d2 0x18cc1bd83df0c52))) (q (q (w 0x5d23f0c3c5099e 0x1f9e02f87e38322 0x7143f282e50a2a 0x9a42d484f504f2) (w 0x191c1ed87df0bc6 0x133c31983df098e 0xb843d387d70ba2 0x178c3f085cb05da)) (q (w 0x18cc32383db0fbe 0xf1431484cf098e 0xf7c2e8825b04ae 0xb961bb862884f3) (w 0x13d62e981610ad2 0x172c03180230205 0x16dc27a817b0582 0x9e42a78353031e)))))) (q (q (q (q (q (w 0xf7c2ed87d90072 0x68a011c4c10fba 0x6e41f540398366 0x2dc38e41b98612) (w 0xf1426786330416 0x104c1d98137036a 0xa0c01f82890bb6 0x1f7401185df097e)) (q (w 0xfe0c881768047 0x4820dac65b0789 0x8e37280230c86 0x4861438289095d) (w 0x174a13cc2db0e35 0x130632386c106d6 0x13d614382890809 0xc0419c80b70c9d))) (q (q (w 0x17341e082b70b96 0xa1c12685150fb6 0x12fc011814d0506 0x6cc1c545a98bbe) (w 0x16de12d825703a6 0x68a2edc0630fc5 0x178c0e9838b0b6e 0x95c2d481cd09ea)) (q (w 0x13222d4c5df04b6 0x16a42ca85df082e 0x9361268515097e 0xf62264c19b0da9) (w 0x10142f145a986e6 0xf40d0808e8b6f 0xef4136403d84b6 0x131a047c2870512)))) (q (q (q (w 0x93401183c50982 0xa2425785e3011e 0x95c01e838b050e 0xbbc1ee403d84b6) (w 0x1f6c2e6408f86e2 0x15a41b9845884af 0xf7c011873d0376 0x74c2db425b849a)) (q (w 0x80c0e686ab0b02 0x133c1b986330ad2 0xa1c14483c50c52 0x53412683df007a) (w 0xf6011825b0b2a 0xf2126c1c50fcd 0x18942e9403d8fb2 0x48609085e30046))) (q (q (w 0x96e26d865b0c3d 0x8c136c36b023d 0x174c0908581079a 0xf42a741218bae) (w 0xf40c98182807b 0x160436185d68513 0x734262865f03ba 0x178a1c5c0230512)) (q (w 0xa26144838b03d2 0x7340e984f50bc5 0xf7e22887328717 0x1a421c5c38b040d) (w 0x1d142eb4459831e 0x12be2c085950046 0x32429986bd0a29 0x1eb420485d1018a))))) (q (q (q (q (w 0x684257838b0bc6 0x133c31984c50cbe 0x177c34885690292 0x165401e818f0242) (w 0x1ad42c040238046 0x177c01e818f0046 0xfb2011c2890242 0xa1c3b6403d836e)) (q (w 0xa0e09085df0506 0x1c22143c0630555 0x177c25f82830812 0x95a011c0230242) (w 0x1c9401185cb056e 0x1e9a011c0230b96 0x48618782f90616 0x150418682fb0519))) (q (q (w 0xdbc26942578bde 0xbe011802e8507 0x102144c0230c41 0x8c0ef40418046) (w 0x7b601181ec83bf 0x55a0aec02302b9 0x8c0f541578046 0xc3e011870083d7)) (q (w 0x9721c5c0230e0d 0x8c0f7425d8046 0x12be01184c283df 0x1be225fc0230db5) (w 0x8c09144c18046 0x56e011815a8247 0x1f42067c023019d 0x8c32544c38046)))) (q (q (q (w 0x145601187b889eb 0x5a2299c0230f95 0x8c18841698046 0xc461dc86ec8047) (w 0x9722a7c647096d 0x94c2b345698616 0x179c184853484a7 0x16561dc84468b03)) (q (w 0xffc195839b0081 0x17da195c30f0802 0xd022dbc3bf0782 0x48412b426b84d6) (w 0x101c1f442578546 0x7860f981e08b97 0x1e82213c2c3084d 0xd641ca45cd86a6))) (q (q (w 0x174633083d8872b 0x1c9a2e9c01d0081 0xc3c39645d7861e 0x34c02045df8082) (w 0x7042a045e381c2 0x65c36641c18aee 0x192e37f85b68c43 0x107a330c0650d3d)) (q (w 0x1a7e1f483ed06fe 0x1aae05c80c30879 0x82a36ac14b0e65 0x11c22646db8282) (w 0x8140a5844c808f 0x64435a46e58406 0x1be603684308ddb 0x17c2380c1b30fc5))))))) (q (q (q (q (q (q (w 0xf4c3a347078c82 0x4260ad81088e13 0x1ad2367c1cd0d9d 0x19bc2c7471d832e) (w 0x1cce0ad81028e4b 0x80c026813b0899 0x9fc3a0413b840a 0x1e8625781028edb)) (q (w 0x18da090c1210a69 0x166231bc61f039a 0x1b3425647ad8572 0x190c3e5c1910f73) (w 0x64436687ac8fa3 0x81436a820a8f5b 0x15da355c37b0d56 0x73426c46d5835e))) (q (q (w 0x149c34985288faf 0xc4c0e683f48fb3 0x1f7615c85f48fb7 0x8123efc36b0c51) (w 0x1f960e687e188ea 0x1a06340806b0211 0x822124c2490471 0x15a23f3c14b0186)) (q (w 0x51c104456985f2 0x236057808c828f 0x69a057c38f094d 0x1a7a046c1a3011a) (w 0x17c3d744a7836e 0x1ebe38c85168d3f 0x130c28447e9858e 0x1fae38c85e68987)))) (q (q (q (w 0x5423f6c38307d9 0x11ec115446588ca 0x1fc61c187348fdf 0x5e21e8c00307a1) (w 0x2cc3994179831e 0x1c663e887188e67 0x14143f9c02f0a11 0x1fde01785048feb)) (q (w 0x15723fcc18f0305 0x6bc28447fb831e 0x6cc36a47fd8a16 0x163c0e385608dab) (w 0xdbc04447ff8daa 0xe3c389408981da 0x200e17083da9003 0xd32402c15b0209))) (q (q (w 0x1be42a942218442 0x841a98680900f 0x8e415885ba8d03 0x17e41a986729013) (w 0xadc2fd46738476 0x51e06181469017 0x1b34406c2b70bed 0x1e1e0a48786901f)) (q (w 0x102408c30507c9 0x56e1a9815b0de6 0x1382379c3531009 0xf7c07944e1829a) (w 0x81405086e487bf 0x195c3ac46e586f6 0x5c1a54657862a 0x43c1ad434b802a))))) (q (q (q (q (w 0x62e0c58076821f 0xc5c1af810f0969 0x11740e9814d0722 0x43e0ea81d70876) (w 0x80a18bc21f0685 0x284226435b8746 0x11760e386ba889b 0xfa43e482f504b9)) (q (w 0x71c2b344b58366 0x14ce29985668eb3 0x134a402c1110709 0x1f241c248138cf6) (w 0x341ef481587ce 0x18ec32f834f07e6 0x13540a7813f04f6 0xf1c36088010cb2))) (q (q (w 0x17e21a7c38f06d6 0xf1c15b85f504da 0x1c4c0a6834e84db 0x1b434e43df871e) (w 0x147427086598322 0xf7e1e383df0aae 0x9b41ef86f90a41 0xadc36685fa84db)) (q (w 0x9b4291819107bf 0x6d60da84e684db 0x43a136c2c304d9 0x3d407e800b0096) (w 0xeac170848708a6 0xf1c1b58721062e 0x18241af81d5029a 0xb6c19e410f829a)))) (q (q (q (w 0x2dc3ea87210756 0x43c1fa82090626 0xfbc0fe841b0e32 0x131432f814d0cae) (w 0x19ec267845b0c66 0x1b7c3de84cd090a 0xf1c1e284c70c8e 0x2c023410f84da)) (q (w 0x9b40878558808f 0x18cc37283f4821f 0xc5e26284cf0cbe 0x43e136810f0c21) (w 0x43e087826d0c25 0x147a136c47503b5 0x19e43fa433d8e4e 0x13860c7869e86bf))) (q (q (w 0x133c319835b0c51 0x131432f83f3078a 0x15ca1adc3c7078a 0x1e6c353415582aa) (w 0x1a760c7817a8caf 0x11e424882b70635 0x197c11083150e82 0xe3c1e284c50c76)) (q (w 0xf1c36f8719065a 0xcf438d82e106c2 0x43c0e6862703ae 0x54c02042e18586) (w 0xb86170835a82a7 0x126219ec2b70bf1 0xcb415b82030252 0xfcc26786330e32)))))) (q (q (q (q (q (w 0x12661e384c50cbe 0x148408786cf0679 0x12641e246cf85c2 0x176427f86cf0dbf) (w 0x5da170c2c305c2 0x6741ef45d98daa 0xb0c08782e10a46 0xb86061820a821f)) (q (w 0xf7e08781cd0071 0x64436882b70b09 0x74c0e686cf8a16 0x2bc28f43df87be) (w 0x11441e284c501e6 0x13b40a680fc815f 0x10f2079c00b001a 0x53c09f80b9015e))) (q (q (w 0x144c2748203040a 0x9b41e284cf0c66 0x3f60a487cc815f 0x43a09fc1910d21) (w 0x53e1ef80af0dda 0x133c319861d0985 0x9b628283d5078a 0x132a21ec273045d)) (q (w 0xcb43f4445186fe 0x132e0d7811a8987 0x9aa28ac40f0a29 0x3dc168426b85fe) (w 0xf4602283d085a3 0x94a25ac4130969 0x6442ec42538826 0xd2e005834a8bb3)))) (q (q (q (w 0xf42128c68d04a1 0xdac3d5400b8016 0x2260a2808887a3 0x94213dc27b0695) (w 0xf7c13642518042 0x53e1cf810f029e 0x2be1cf83df015d 0x814101804d0899)) (q (w 0x18cc3a583f504db 0x13a426284cf0cbe 0xf1428583d30a26 0xe7c1ef814f015e) (w 0x1512057c719065a 0x43c0a68149027e 0x2bc1ef87cd073e 0x1d142b9414f873e))) (q (q (w 0xe7c08784590ac2 0x4cc262865f0292 0x43a1a5c3df0406 0x2bc0a7839f0e3a) (w 0x53c1cf834a815f 0xb0c1de8475015e 0x10843a1820a815f 0x1b4291410f817e)) (q (w 0x6bc01f414f8bf6 0xf7e22984b28697 0x74c285847f0fe5 0x1c6419683170a3a) (w 0x141433d851309d2 0xf1c26386470ca6 0x142a226c3bd0c3e 0x74c3fe865306be))))) (q (q (q (q (w 0x131c24c83770c8e 0x13a41de83c5023e 0x147428383c70a26 0x621afc523089a) (w 0x1b6c11280ff0186 0x116c31980ed0282 0x131c33d80ef099e 0xa8400040198c3e)) (q (w 0x3bc00c85d90b1e 0x140430686ab0866 0x197c18a86530b66 0x19ec2678633098a) (w 0xef430f84c70c8e 0x10cc00c85d88003 0x14042ee860d0d56 0x41e983c70b1e))) (q (q (w 0x630f84cf0c66 0x660d781b10fb1 0x36007800d06a1 0xfc0d880190a81) (w 0x19bc29d400f81ee 0x1582007c001001e 0x163c29586930d3e 0x18ec006831703a6)) (q (w 0x36262865f062a 0x13ec2c481d3062d 0xcb418a800f001a 0x187c262865f0e32) (w 0x1502006c001077a 0x341e983c70e4a 0x8433940018002 0xb0437c85530b76)))) (q (q (q (w 0xd4c128400d856e 0x2bc0068718801f 0x194a000c35f0002 0x661e383bd0c4e) (w 0x972128c3c3069d 0x6e218ac30d05f6 0x52c17041b986fe 0x8bc138811c869f)) (q (w 0xddc21a435f887a 0xe461ba83908787 0xd32219c1410845 0x6bc0d1443586b2) (w 0x10ce0768432889b 0x1a82229c795054d 0xb341ca4499831e 0xe56360871b04d2))) (q (q (w 0x127a259c1c70ca9 0x6bc294449f8392 0xdd41a444fb8362 0x14061c787868693) (w 0xa9c2d9c22d04b9 0x17762b483e88bb3 0x131a32ac1b307d9 0x41e28191076a)) (q (w 0x64436843b5877a 0x19ce1e382e48cdf 0x144234fc3bd0bde 0xd2c2b546a18582) (w 0x64400086128d57 0x171236ac5230bde 0xed428f46e58582 0x1fdc00c8522876b))))))))) (q (q (q (q (q (q (q (q (w 0x74c28583b50a12 0x440740198a2e 0x8408540018322 0x18a41bb86aa8217) (w 0x74c1de80010b06 0x6636a83c70032 0x17a21dac3bd0ce5 0x6600c851d0002)) (q (w 0x1822339c7d10f5d 0xe436746ab8c3e 0x1b3e00c81d3039a 0x640e980390b05) (w 0x1b7c00cc6cf039a 0x148c28984e9077a 0x113c06640018002 0x4a4026874d02a2))) (q (q (w 0x1361f98203040a 0x33637081130449 0x141c06685cd0a21 0x80c3b08389026e) (w 0x197c319867b07e6 0xf1426284cf098e 0x1174285850907a6 0x148420983bd096a)) (q (w 0x64339851d015e 0x2bc19e40cd8002 0xec2089c0cd0df2 0x8941ae80f902ce) (w 0x94a094c1370dc2 0x4a410141518eb2 0x104c1de835702a2 0x16f41d9412981ee)))) (q (q (q (w 0xbd418983f70712 0x4dc05b8671067e 0xa5c2098203040a 0x4a626c80af0252) (w 0x4a426c845d0ae5 0x133c31984c70cf6 0x4a6262863b0cbe 0x44c09480af0019)) (q (w 0xef400c8673078a 0x15c2006c0cd0002 0x133c31984d9027e 0x1a042df41138d56) (w 0x44c2ab81970582 0x34057860b0032 0x199a000c001019a 0xdec17183750172))) (q (q (w 0xf1c31486e3040a 0x18cc3f384c70c8e 0x361de83c5099e 0x71c0ed86bb0bd9) (w 0x13642b5800d0bde 0xef41e284cf0c66 0x13dc2e480190ce6 0x3600085e90b56)) (q (w 0xd6a057c69f0bd1 0xaec2dc40cd877a 0x42a094c5e50227 0x5460ce810b86a6) (w 0x15440a886f90251 0x2bc2b580cd0bda 0xef407e40af8bde 0x8ec007811281fb))))) (q (q (q (q (w 0x17b4007c6f90bca 0x15aa089c55101fa 0x2bc2a881130d1e 0x428b8019001a) (w 0x17bc1e38316801b 0x13dc2e48019065a 0xef41e28673001a 0x6e42b540af8002)) (q (w 0x5042c185ed0d7e 0xc5c10183d3029a 0x172400c8673065a 0x18cc006853509ee) (w 0x41de83c5099e 0xcc09d40af815e 0x197c31986f104da 0xef434484d509be))) (q (q (w 0x172400c8673065a 0x17bc00685e909ee 0x18cc02640338002 0xef426284cf0cbe) (w 0xef401980cd078a 0x3400c8673065a 0x42f783c7015e 0x14d40578551066a)) (q (w 0x360008517001a 0x200a00cc18f0de5 0xdd41ee40338796 0x1b8c33382eb009b) (w 0x4bc1d340af8066 0x44e21b848c819b 0x10040d482d70cd1 0xa2418386448253)))) (q (q (q (w 0x150418386048277 0x6a607680fa82cf 0x1e1a0dcc37d1021 0x72c0bb42258972) (w 0x9b61b5877884a7 0x5243c387c3074d 0xc5e13082f08513 0xcec037805701d1)) (q (w 0xcd619183370566 0x54e02981530209 0x4ec32282f70ee9 0x177c0f0825301ba) (w 0x1c40c787bf0646 0x4ee16181fd00e6 0x1ed41b981cd0c91 0xc8c09d85ed0802))) (q (q (w 0x160c1e6856b03fa 0xb0c2f7818f0f6e 0x179209dc2c30ede 0xb0c09d81e1857a) (w 0x196c30f85ea8277 0x1edc2c1425389b6 0x94c1ec833d879a 0x15ac2f68373031e)) (q (w 0x1eda129c40d0586 0x94c3b7435b831e 0x4ee16185ef0276 0xd61408035072d) (w 0x1f42129c18d0305 0xf34349439781c6 0xfde163851e8763 0xc54227c0650555)))))) (q (q (q (q (q (w 0x117615e8598862b 0x17ea25ac2bd0b09 0x3b42a44513857a 0xd122dec59d0ac6) (w 0xddc31545c986ee 0x168c2b1857b0b9b 0xe4431446458b3a 0x18cc1e3834f05c6)) (q (w 0xf142638647099e 0x5140d44391877a 0xa0e25082828353 0xc3a324c2590709) (w 0x82a2f9c1830be6 0x10d412a4669818a 0x9561ec83db04d2 0x80c36083a30729))) (q (q (w 0x18cc32386f107e6 0x131426784c70cbe 0x122a1cac3c7077a 0xd941eb43a388f6) (w 0xdcc1ee44358792 0x19ce0d8852c8ce3 0xde408b8267068d 0x18c15e852484cf)) (q (w 0xcdc18f831d0bfa 0x1e3c2098301052e 0x6e620981b904ba 0x18b41f481c70709) (w 0x6e618082590372 0x15e212cc799098d 0x82c2af84590292 0xf1426786330842)))) (q (q (q (w 0x14942a180bf0906 0x1d6c20480630cc6 0x176419681b90816 0xaf428641b98602) (w 0x158a316c59906f3 0x6e415546638fe2 0x122417041b98602 0xd84171808f0cce)) (q (w 0x12261bb868285c3 0x77a340c38b0435 0x1a0e10e821501c2 0x19ba244c48908fd) (w 0x9cc118468f83d2 0x5e603281788463 0x2dc135847704b9 0x18cc30a8205081a))) (q (q (w 0x16bc1e284cf072a 0x9ce325848284d7 0x9ae139806304d5 0x14f223bc4130f45) (w 0x9ac28f464b8f4a 0xdd4333875303a2 0x13f41e687510c52 0x133c31985d50b5e)) (q (w 0xf1426386470dc6 0xc6430a426b8c12 0x147c05f82050722 0x162c0d786eb00c6) (w 0xd3c37182e304d6 0x133c26386330c8e 0x17542d784fd078a 0x9ae30886090c96))))) (q (q (q (q (w 0x16dc139840d0669 0x192c048826b0906 0x1722135c1fd0c22 0x3b436d846d0cf6) (w 0x15cc27a826a866b 0x182428f80bf066a 0xf343be858a8c97 0x192c13582db07b6)) (q (w 0x5342ca86868d3f 0xb1c3be851e8d57 0x1a7c30086ef0b16 0x25a34fc6090d56) (w 0x49c01586670146 0xd3c105820501de 0x10dc319844b0cf6 0xf1424384cf098e))) (q (q (w 0x194c1ee83b906ea 0x13f434f85eb05da 0x1b8c08885d50b5e 0x162a093c60905c6) (w 0x1f8a1a5c7710696 0xf6c1e6858b035e 0x199c1b580cc8ca7 0x194c16d82ef04d6)) (q (w 0x17542d784fd0406 0x180403182e30dc6 0x2e41a585eb018a 0x2fc28f86090186) (w 0x12142678633024e 0xb6c02640cd899a 0x53409e826b0cce 0x1b8c2ea85af09fa)))) (q (q (q (w 0x9cc1e2404d8c12 0xd2c2f5804d019a 0x30c05c851f0c02 0xb8c09380bf018a) (w 0x734337851e809b 0x3361058203017e 0x31428f82730c01 0x192c2f54127817e)) (q (w 0x147c16386010586 0x49c10281cd0cde 0xf142db80cd029a 0x137c26d86330cb6) (w 0x3b425b8622819b 0x334026857306ee 0x4ac023404d8c12 0x80c07d80ff013e))) (q (q (w 0xc5a023c45b0c66 0xf741d583cb0662 0x191c1b983610c52 0xf142668485098e) (w 0x191c3448154819b 0x13d42f540fb898e 0xb0c28f41278586 0x4ae032805f0bd6)) (q (w 0x65c0aac63f0bad 0x9ce187818284d7 0xc5e0cb826b02be 0xfda198c6410a3d) (w 0xfda1a5c17b00c6 0xafc2f5834b0322 0xd8602f86388697 0xd2c30081270555))))))) (q (q (q (q (q (q (w 0x49c31c851e824f 0x7342718610824f 0x15cc0d981a308ee 0x18cc39c86db0b16) (w 0x13430983c5099e 0x156405f86150906 0x4ac29e834b0c02 0x167c09380630a3e)) (q (w 0x147c16485c087ef 0x1ad407d861288ef 0x133c31987390b16 0xfdc0c78609078a) (w 0x4ac031853d0a3e 0x167c30a8483024e 0x6161800081f7 0x18542cf80fb0bd6))) (q (q (w 0x1c0c15d85f681f7 0x18040dc82390b82 0x49e07d83ef0696 0x11dc00f87a10395) (w 0x1c42ef87b70166 0x1efc0bb817b00c6 0x184c0268559031e 0x167c18a853d024e)) (q (w 0x50437d404d81f6 0x20342f54127899e 0x1a54127412b809a 0x180437f812a8373) (w 0xb0c28f80fb0696 0xd0a026c04d0bd6 0x63436640fb86ee 0x6340bd412b809a)))) (q (q (q (w 0xddc36c86888697 0x15cc0df86130c12 0xfde111804d0376 0x1341fb86310c29) (w 0xb1c27a860087ef 0x4ac28f83f7054e 0xfdc39e804c87ef 0x19c0de817687ef)) (q (w 0x4ac1fb804d031a 0x19e026818d02f6 0xadc15e83310bd5 0x19c2fb804d031a) (w 0x85c0f38168809b 0xbb43e74067843a 0xcc620383e48257 0xe721fbc1930cd9))) (q (q (w 0xa6e14d803706a6 0x77a1cec3cd088d 0x58e10e821702c6 0x9ce0cb801b04e5) (w 0x68a23bc38b0305 0x189c1ee41df83be 0x16a227ac36b09c7 0xf7c1cc44fd879a)) (q (w 0xf7e25184468733 0x8360b4820d0311 0x692223c31308cd 0x17b2042c085039a) (w 0x66c36b41a58eaa 0x9c413a82a688cf 0x236017808c84e3 0x5a2251c06b0081))))) (q (q (q (q (w 0x6260cf82110312 0x85c10e816f0715 0x7942f1416f832a 0x19fa0f2c16f042a) (w 0x1e60cf85e300f2 0x8120cfc7bb0099 0x114a108c1d10172 0xa9a229c4c70cf6)) (q (w 0xfe4200453d8ad2 0x15ce35b86048ab3 0x180c05986f30951 0x5e22cfc18f0b17) (w 0xb0c2f386050392 0xefc02641798a36 0x196c2d7c3c50b53 0x82c2e0c46f0b6f))) (q (q (w 0x5240bc86f50bab 0x167c2b9859b0a36 0x5e422c856e82f3 0x18c3dc41798c0a) (w 0x5e60bc819d02f6 0x1faa2b9c6f50db5 0x167e30286bd062a 0x5e42aa85c10ae5)) (q (w 0x49c1e245738b3e 0x15cc321851a824f 0x167c3e5851a8b3f 0x71c2ed45738ae6) (w 0x177e09f86048b3f 0x15bc2f382c30a36 0xbe425345eb8ae6 0x7f40d1808d03e6)))) (q (q (q (w 0x18142b9856f038e 0x10843ad44a78bd6 0x19429c85dd0e72 0x1a6c302856f038e) (w 0x15cc2b785550a36 0x17ac2d784cf0c66 0x129c2c3860502f2 0x5e62b9856f0bbe)) (q (w 0x5e42cd873f0c09 0x129e40984c682f3 0x34e0f280d302b9 0x7aa0f2c1ab0d05) (w 0x15ce28a821501c2 0x1fba0f1c1ab03c5 0x23c24b800905da 0x191c1a1834507ba))) (q (q (w 0x261e284c70cf6 0x97c11583a30521 0xf1c1df82e4811f 0xf341ad858684bf) (w 0xddc12f811f0c0e 0x97e0bc856f0bfe 0x187c263879d0bfd 0x5e42b7825f0aaa)) (q (w 0x7c254425f809a 0x60c059830f0f42 0xb9612f8073031e 0x11ac32f87450b15) (w 0x63c3c085870e72 0x181c12f853900e6 0x97a172c04d05ca 0xbc12f435b8f4a)))))) (q (q (q (q (q (w 0x179c1ad82e48747 0x1a3428d42e58586 0x14e43b885e705ca 0x97c270858702f2) (w 0x131c32382e50a36 0x19442f3435b8b5e 0x146c12f877d02a2 0x17fa0a8c35b05ca)) (q (w 0x14e42d482ed09ea 0x97c3be84e10bce 0x180c1ad82e50a36 0x19d20a8c17902a2) (w 0x10e412f42e58332 0x5460a8859b06b7 0x15ca24bc11f0099 0x7cc337440f881e))) (q (q (w 0x131c32387710b0e 0xb0c28d84ad0b5e 0x181a254c5e702f2 0x179c17684a90e1a) (w 0x3bc31744a982f2 0xbac15085ff0dc6 0x161c1e683db0066 0x131c33d86470746)) (q (w 0x173c2d684f9078a 0x5442aa83bf02f2 0x13425485390bce 0x3be0dd875c8067) (w 0xf341088349023d 0xb8c2678633069e 0xf1426386470dc6 0x5e41df81510aaa)))) (q (q (q (w 0x5e4226858682f3 0x82c102813d039a 0xc5429c86f502f3 0x133c319803304be) (w 0xefc0a88555078a 0x18e4077859b0a36 0x5e2077c5ff04be 0x18c29c851b017e)) (q (w 0x18cc019825f00ca 0x5442aa83c5099e 0x3bc1ad859b077e 0x1432019c04d0bfe) (w 0x1ed42f640ef858e 0x9f4140834c82a3 0x97e0a683a882f3 0xca13ec4170065))) (q (q (w 0x104401940df81be 0xa8620480328503 0xca175c4130065 0x106401943018602) (w 0xc2618480328693 0xca06ec0dd0065 0xc0c01940d981b2 0xd6e20680328607)) (q (w 0xca149c2930065 0xc1c0194305860a 0xbfe17f8032860f 0xca14ac2950065) (w 0xc7c01943238646 0xc861908032863f 0xca193c3270065 0xa5c0194325864a))))) (q (q (q (q (w 0xa6614c8032852f 0xca14ec29d0065 0xbcc01940e581ca 0xbd617a803285e7) (w 0xca17bc2f70065 0x35c019431d863a 0x35606a803281af 0xca068c0d10065)) (q (w 0x38c01940e781ce 0xd061a0803281c7 0xca19bc3370065 0xce4019433b8676) (w 0xce19f80328673 0x3aa19fc32d083d 0xcb420e40eb865a 0xe8e1808580865b))) (q (q (w 0x34a033c19300cd 0xdac00440d3832a 0x102617a825c8013 0x3941a0440d860a) (w 0x104e18083e88823 0x102220bc32307f9 0xaaa204c3e90f92 0x85220cc0630602)) (q (w 0x35c073815d0716 0x5e4026441d8982 0x107e14b83b682f3 0x15e19d8057066d) (w 0xbfc226c2f304b9 0xa5417f83368953 0x13062268336895b 0xf14262863b02f1)))) (q (q (q (w 0xc8c19b41798b52 0x13e600f810289c3 0x60c059838b02d2 0x39c019451b831e) (w 0x8dc23c45398532 0x5e4249849108fa 0x8740f384be846f 0x33e06781e7842e)) (q (w 0xd02069c0d302dd 0x5e4240416f852a 0x10ee0bc843a843b 0x10a221fc179087d) (w 0x5e4243442982f2 0x11e60bc847888fb 0x199a178c17905e1 0x5e41e7448182f2))) (q (q (w 0x2e0bc800a879f 0x2ba232c17908c9 0x5e41c840af82f2 0xb860bc82e08723) (w 0x33212ac17904a9 0x5e402340cd82f2 0x260bc8008808f 0xf120bcc5b709b5)) (q (w 0x2a243c3c1099a 0x3fc08b83ab04ca 0x121c2168461090a 0x5043a8820303a2) (w 0xa408982908017 0xc13282bb0572 0x45c07f83ab008a 0x11c422f8457090a)))))))) (q (q (q (q (q (q (q (w 0x504005846d08de 0x2e387846c8007 0xe9c066812f05c1 0x13343238485096e) (w 0x82c04f8373098e 0x2840a584808053 0x1bc41018205059a 0x8ac23d821c808b)) (q (w 0x28618182aa813f 0x33616186610be1 0x44e031819b02f5 0x1b420bdc3cd0911) (w 0x394040801d0716 0x1dd200ec06d032a 0x1b8c1c8408185ea 0x8761d183e8832b))) (q (q (w 0xf9c115c1c90a69 0xb86319835d0cd2 0x131432f86a70099 0xdce1de83c5078e) (w 0x17b20dac1b50d4d 0xc8c200437386e6 0x107e1a9841e885b 0x20222bc6270ddd)) (q (w 0xddc3dd4461860a 0xfa43e4808088f7 0x872243c2a10103 0x1afc04044898542) (w 0x12461be87748103 0xcda249c3e50bdd 0xb1c2f28297063a 0x124c24882bd084e)))) (q (q (q (w 0x1dd2249c5ef001a 0x2322aac5ef0f92 0x188a16bc1af05ae 0xf4426d83d70772) (w 0x6bc2aa456f86d6 0x35c07380408aab 0x16060ab83b28ae7 0x7c637b82d703e1)) (q (w 0xd741bf86c10bdd 0x82c09b84ca85af 0x145c29a80bf05ae 0x18cc323803f005e) (w 0x6bc09984cf098e 0x1b4a16bc1f10be2 0xb541f44587832a 0xb560d785ef0aaa))) (q (q (w 0xb5c16a81a5014d 0x12fa0f8c1f10be2 0x6340b182150152 0x7c42cb81dd035e) (w 0x7140c680ce82c7 0x7c61e68496819f 0xb5e0b182d58b06 0x17ba197c32f0099)) (q (w 0xbd4261813f827e 0x71c1c1877507d2 0x4fa16bc2d70bde 0xb5c3c5413f87aa) (w 0xb5c0f885ee85af 0x17c20f8c1630b06 0x12fc10a42d7801a 0xaba24bc1e90302))))) (q (q (q (q (w 0x1d540f845558646 0x340aa85f08b17 0xb5a0aac1610a2e 0xb5e28b829d0bae) (w 0x1040c080b50675 0x17c40e687bf030a 0x63c16b87390da6 0x60614e81630b06)) (q (w 0xc6c1f8832b0be1 0xd6412a82350bca 0x10fc24084950dc6 0x6042a88751069e) (w 0x44427b85ab053a 0x18ec22b858b0bda 0x18cc10884c50cbe 0x71429a82e3099e))) (q (q (w 0x191c1ed826905b6 0xefc2dc83c5098e 0x7c40b18583079a 0xfc427085f08303) (w 0x95411a85e50636 0x120424a86e306b2 0x16ac3a8834f087e 0xb6c171821109ee)) (q (w 0x6161e683db04d2 0x1b4c0e681010e65 0x63c0b08155076e 0x191c0c081850aa2) (w 0x131c31d865f0c66 0xf1422b84c5099e 0x58c2c181110b72 0x14d41df81f106ba)))) (q (q (q (w 0x4062c585ed038a 0x17a20aac161091d 0x9a423e81818dc6 0xd3c17183db0852) (w 0x18cc32382110ea2 0x15441e284cf098e 0xd7427b85ab02aa 0x58c2c183cd03e2)) (q (w 0x17b40e28535077e 0xa5a0aac1010b16 0x17b4080815508ae 0x160c0e285350b16) (w 0x2f2080c3bf02c6 0x60424040bd83a2 0xb2c09b812282ab 0x1ddc05b84810416))) (q (q (w 0x93428b82d10ea6 0x160c3a884f70b56 0x18cc1ae85e906ca 0xf6c13482db099e) (w 0xf341e284c70c8e 0x404357855103e2 0x48e0b18583077e 0x8441a782e302a9)) (q (w 0xf6c13481230a6a 0x131c31986470ea2 0x1abc2a883c5099e 0xf340f884f70b56) (w 0x4041df81630b06 0x48e35785508203 0x4062cb81010099 0xef41c5845701cd)))))) (q (q (q (q (q (w 0x125c0b285f1042a 0x63429a81e7034a 0x160c08081bb019e 0x17ba067c1f102c6) (w 0x7c41ae80cf0f16 0xae434785e4819f 0x13f2080c4c30be2 0x33c2b5836f065e)) (q (w 0x1cfc2f7415587a6 0x4042f4815502c7 0x1f5c33741018bda 0xc14185e508de) (w 0x14d4352855101da 0x10ac36d400386de 0x55433c855082ab 0x4042cb8003018a))) (q (q (w 0x17a4067856b0986 0xe2420b40038bda 0x121409987870be2 0x179423784710cb6) (w 0x40605f82bd0416 0x7340aac66f0bc9 0x64409384d90782 0x19e42a8828308de)) (q (w 0x33c2b581010a2e 0x74c07e41278bd2 0x13f410e85ee8303 0x54409385b709b6) (w 0x17b4067856b0b2e 0x8fc04741278006 0xd1c1d58049000a 0xdbc076814501fe)))) (q (q (q (w 0x85c06b81688093 0x1220c2c199042a 0x131c25c845b0cf6 0x4cc024c283099e) (w 0x79c24385f083cf 0x6142a880cf0ad6 0xf4426d41f18bde 0x154407681f109fa)) (q (w 0x616067856b030a 0x17c2024c0490789 0x15ac0c281e703d2 0x17b40018127019e) (w 0x39c03341f18bd2 0x6142a8821d8716 0xc09381f10bda 0x8ac09d40038bd2))) (q (q (w 0x1544067856b0202 0x8f41aa80528203 0xd0c1d580f1011e 0x133433d8485068a) (w 0xf14021836f098e 0x67402685d7077e 0x6042f881010a2e 0x33c2b5859702a2)) (q (w 0x154400185ed0bd2 0x17bc0bc84fc80a7 0x33c2b58053037e 0x552029c0030bda) (w 0x130a080c4c30572 0xae42f2818f0d9a 0x17ba029c0530aa2 0x1362093c1bf0762))))) (q (q (q (q (w 0x17c423784b90e6e 0x49c2cb81810506 0xdbc0018053028a 0x17b42f480cf0ad6) (w 0x200409485f08007 0x17c2029c5ed009a 0x14c0e681f306e6 0x6c40d585ef02a2)) (q (w 0x160c2f480cf0366 0x1ad42f740538006 0x4cc26386470d12 0x15ac0c783190be2) (w 0x14c00185830bd2 0xb1c0f34127819e 0xe243e085f1001a 0x154414184b9074e))) (q (q (w 0xdbc2cb8151024e 0x17b42f480cf0ad6 0x132093c0030b06 0x15442f881298112) (w 0x2a402a81690f82 0x7740c687b3042e 0x33c2b58053024e 0xc2c185e90bda)) (q (w 0x14e16485168007 0xddc36440558d1e 0x19bc3ed82b08153 0x2a427282c90a2e) (w 0xefc067856b078e 0x179411e82390bd2 0x1542f881630576 0x3202ac2bb0bca)))) (q (q (q (w 0x15602a85970592 0xf8c194855905b1 0xb1418240a98922 0x2a41f2870b0eea) (w 0x17c40bb81c90366 0x8e400185ef00aa 0x15615d85e5047a 0x1a241ec833d0be1)) (q (w 0x15ac02a837704b6 0x14a02ac5e9019e 0x1b2a029c0550322 0x160a02ac35302d6) (w 0x33c2b581e502f6 0xf0c2f840a98336 0xb6c054815d064e 0xb4c02a855101da))) (q (q (w 0xa5c07283410066 0x17a400180530b72 0x20202ac0cf0ad6 0xe7c02a85ef037e) (w 0xc143ba40558006 0xcc1a082d30bde 0xc02985b9052e 0x2a41bb84e28153)) (q (w 0x33c2b5834105b6 0x16e414b85e9077e 0xffa054c00300a6 0x38c020839b061e) (w 0x342f880a901aa 0x1cc00180550b2e 0x3ac3c487ba80ab 0x6fc20740a983fa))))))) (q (q (q (q (q (q (w 0x2a42cb819b02ba 0x3b402a80030bde 0x2a6067856b0bd2 0x7b2093c0ed08f5) (w 0x133a0a2c19b037e 0x5041e287bb05c2 0x2a40a2859702a3 0xefc01b81270bde)) (q (w 0x15ac2f480ed00aa 0xefc0a840a9819e 0x33c2b585e901da 0x66c0df8514824f) (w 0xc2f781270b2e 0x17a4076847b00aa 0x1b6a02ac0cf0ad6 0x3842cb812788ea))) (q (q (w 0x2a40208055016e 0x1561df80cf0ad6 0xd4c0ce80210211 0x16e400180550aa2) (w 0x64434b405580a6 0xf0c2f7405580aa 0x15ac07680d3037e 0x165c2f48003019e)) (q (w 0x1542054c073001a 0x342cb80a907ee 0x16e400180550be2 0x130c02ac07300a6) (w 0x17bc20684928153 0xf1426386470d12 0xefc00180cf0ad6 0x35c00c40e18bd2)))) (q (q (q (w 0x165c0b5838b0436 0x16e400180a901c2 0x2a60c785f100a6 0xc054816d0535) (w 0x2a62a880530b72 0x14c2dc818f0be5 0x2a605485510006 0x42606b83250065)) (q (w 0x17a4076847b02c5 0x51605480cf0ad6 0x17ba0a8c3770ef1 0x2dc16d815108c2) (w 0xa5c1918033066e 0xc07085f103c2 0x145c2f480530b72 0x5142cb814100aa))) (q (q (w 0x130c067856b0152 0x1a8a001c04d00aa 0x374020405385fa 0xc4c145833680ab) (w 0x18cc01482028153 0xeaa014c3c5099e 0x121431a8347011e 0x33e18083e4811f)) (q (w 0x17f2070c2eb07c9 0x1a342f882b70c42 0xa2c1d08796828b 0x5561a484aa82a3) (w 0xf720b1c3030a85 0x146c25e417b86ee 0x220c2c5a5028a 0x1864236836b0a9e))))) (q (q (q (q (w 0x2cc0e686f3040a 0x16d425e82c90306 0x1942a180bf031e 0x149416185f10d3a) (w 0x7963078185028a 0x41430c83530979 0x120c34381370292 0x150c05f84590af2)) (q (w 0x63c0f2861b0d5a 0x5160c281450a4a 0x14920c2c2970681 0x852066c0cd0d7a) (w 0x19c10e80d702d2 0x1b1206bc19304fa 0x1adc2834169884a 0x15ea0f6c0630a1a))) (q (q (w 0x178a0f8c1b3037e 0x1cac2bd415982b2 0x8140d58672840b 0x38c14c80328357) (w 0x814187842c840b 0xbd43b542058646 0xa640204215860a 0x17e410285c2842f)) (q (w 0x102102c2b70582 0x170a071c0e301aa 0xc041f6421b8592 0x8ae0888648843b) (w 0x40c03c801b0d01 0xe2c3934235832e 0x65c0c481030036 0x1e60ac80788313)))) (q (q (q (w 0x19c0cb820d0469 0x32033c18900f2 0x6c2eb85c70c82 0x19c2c9819700e6) (w 0x1e40cb873280f3 0x9ac0b685d680f3 0xd8c1e7876c82b3 0x1a1c1d38263009e)) (q (w 0x5240ea81d70752 0x15fc0f785670c3a 0x197c31984850e8a 0x4cc26284cf099a) (w 0xe3c2d384f3077e 0x19c2c986210b76 0x41a027c0790b86 0x9cc03c819706aa))) (q (q (w 0x32027c04f0b8e 0x16642fe80730d1a 0x6c345407980ce 0x1e20b6c0790bae) (w 0x1641274189862e 0x8411d85d70206 0x1e41cf816d06aa 0x56403c4059832e)) (q (w 0xd0a02cc0590bf2 0x5661b583cd07be 0x92c0dc83330541 0xd5403182070756) (w 0x41c34e86330972 0xd0c2fd84a50942 0x17e40a4836f02b2 0x15b40c181cd0446)))))) (q (q (q (q (q (w 0x1edc2c2823b0312 0x166403c805904e6 0x1ccc2fa819700ce 0x188403c819704e6) (w 0x16203cc2b900b3 0xa5c19c4107856e 0x1ae035843082db 0x17f2075c39701d5)) (q (w 0x12020c4c6f9056e 0x62438341b986ea 0x2b416c41898322 0x7be17c82a6815b) (w 0x13207cc0f9074d 0x1b342b6420d871e 0x8d63988191056e 0x1c6c0ca837b0089))) (q (q (w 0x15e41ad842c832b 0x73431986470b0e 0x1f8426784c70aea 0x13bc1df861f0012) (w 0x13405f82c70aca 0xaf42b6823d0ae2 0x8d42b586430a12 0x8ee2a285770ac6)) (q (w 0x15ac11d83150a51 0x12640e5423b846a 0x8d42b5823b0d5e 0x2cc00c8574847f) (w 0x1edc2bc83bd0012 0x1abc11f84fb0ae2 0x15942bb823b031e 0x1f940c1423b847a)))) (q (q (q (w 0x92e0e987e0847f 0x17641fc831d0dd1 0xaf4180856d0306 0x142424f86b5058e) (w 0xa5c19b424d8ad6 0xfb4175838484ab 0x8b4155817307d2 0x14241638301054e)) (q (w 0x15ac321823b049a 0x190c284423b846a 0x8ec1648566849b 0x8ee11a856b049a) (w 0x104a126c32301b5 0xd2420f425b84fa 0x7a4099857884c7 0xb6c02b42698476))) (q (q (w 0x83c2bb83db0dde 0xc4c2638647037e 0xf4c262865f07ea 0x9a439e81cd077a) (w 0xe2c2b582850a52 0x7a42bc81dd0ac2 0x8d411d82530476 0x8d614b8032841f)) (q (w 0xfaa11bc2370635 0xb8c0dc423b84fa 0x191c1a783dd0dc6 0xf1426784c70c66) (w 0x18c0ce87228373 0x9a6229861e84a7 0x962139c0630551 0x85a12cc3c506d6))))) (q (q (q (q (w 0x15cc19d8341064e 0x10b429c81ea842f 0x197432b41eb8646 0xa9c205822307a6) (w 0xdbc286804d058e 0x3bc175429b841e 0x5cc031829b0b42 0xf8415581f107c2)) (q (w 0x34402a40ef8b3a 0x154c15a850680ab 0x7c611c81cd0ff2 0x7c214dc1b30825) (w 0x18cc36d87e10592 0xefc11e861f099e 0x70c10741f18576 0x48609083e8856b))) (q (q (w 0xae015843708f9 0xe941f882db0151 0x136c25c84e707ae 0x59410740a9878e) (w 0xb86371848085af 0xcda17cc28103d5 0xa84157830f8486 0xc5e18082a70646)) (q (w 0x1e9a18dc0e30065 0x59a184c28d0612 0x17920b3c309060a 0x1472184c5190586) (w 0x191c05743298586 0xcae14b8410815f 0x862197c2f702cd 0xc6a0b2c165035a)))) (q (q (q (w 0xefc1a641ad852e 0xd0c11181ee8637 0x8743f6835d04ba 0xcfc2ee41ef8602) (w 0x83c0db81ef0667 0x341f781fd0f0e 0xf4c285838f073e 0x131c33d83c70a46)) (q (w 0x147c09984cd090a 0x1f4c39d433d8a3a 0x1c521aac21d06ba 0x52410781ef0cf6) (w 0x147c28e800d06aa 0x7f40d98333067a 0xcce1cf800d07de 0x142c0e983bd0369))) (q (q (w 0xcce19e851f0666 0x141c0a6809d0b5d 0x27407b8250813b 0xccc291851d06d6) (w 0x97204ec51f071e 0x34153825185fe 0xb1411c82af063a 0x10f408e43338a22)) (w 0x83c0b0835d0666 0x27429080a706ee 0x667 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,116556756066369),(1,17181605972),(4,37783285803520845226197021),(5,176478394810404),(6,116556755902488),(7,1085484069771485268),(12,132504641413278),(14,968384433756512352),(17,16980353181),(20,2535593388460983907129252750139398),(21,262470491963644308404633182212),(23,12550774941),(25,1153043564357484640),(26,311994743918519630106273644550),(28,16980099259),(30,1139540462862295213),(31,1540249),(32,11678236816),(34,285875567684741415310731710263201156706153295587385350),(35,8782521062515531727418118790938648),(36,35667481097708563572564009),(38,102),(39,900812844475146312),(41,140754468692125),(42,95668317429856),(43,1153043565162668128),(44,11342651478),(45,72845197015620544632070284),(51,12953395353),(53,1302681),(56,14362681496),(58,10920688686960572899353),(60,11342651489),(63,828749752879448200),(64,9335007367779645653076),(66,139100770787355),(68,4685981958111746170921),(70,119859385426093),(71,578498801301786179924076699551612444737540),(74,85838345315541998721253396),(76,121506639339669),(78,684616969932513304),(79,262470492258837264976979705860),(80,117108525662304),(83,8523849836),(84,8519245897221822683028383396102240),(86,999920078253449367),(87,8458074320261081100879512039718918),(88,14429708443),(89,1507487),(94,1441205211435065375),(101,1441205211434917905),(102,139654956556414),(103,1153060608667197536),(104,88521357631584),(105,1153054008711544985),(106,88521357598816),(107,1139516821214666848),(108,88521223381088),(109,14899929288),(110,88521223315552),(111,106113677893728),(112,1139543212715376736),(113,95668317397088),(114,106113677860960),(115,106113677795424),(117,7084274890716363300961),(119,77682818922113507939156032),(121,1333157856262234119),(122,161635054764071),(124,111225344864161877822070821),(125,1603350193599184941),(126,572019279445606445),(128,116560984023124),(131,11342651477),(132,9445701354021337686112),(133,8892235968219786322073),(135,96720412005798554229776409),(137,14295769241),(143,68727664902247),(144,9445872479809577844764),(145,116560849698856),(147,531460493177856032),(148,572019281861386281),(149,4686036006804833083421),(150,1333126515751460900),(153,3080319),(156,66498742336049359281422377),(157,77078319114303449845997593),(159,1139527265568366676),(161,90673421170501635002310673),(162,17047036030),(163,11806208975237772714001),(167,1134990127547465752),(168,881474063799149595712367140945),(169,1044936280230928542),(170,8892199939422767284320),(171,132503030833310),(172,563012082606833723),(173,8892235968219853430942),(174,132504104607902),(177,9371941402068545962012),(178,77380144655278989422993568),(179,995415372738592796),(180,702597279219187740),(182,8892330563605049376864),(183,9445818454209524400224),(184,14647012064539806056452),(188,381),(189,1711436584656273453),(192,572019279445581869),(194,9445818454209255964768),(196,17046904958),(197,10331032382800413229064),(202,285881050467906041277133392168270748642687192037302278),(207,7248584740),(210,1080980467190964308),(212,10920981453922304860198),(213,103908144267292),(214,77380144785889425058111584),(218,4686022498755535495230),(220,170160791622158230126534165218365544833030),(224,9298028311789867204636),(236,237501760184356),(237,1441214007528112169),(239,106115490078864),(240,117661971939353),(241,17114341563),(242,139649319157885),(243,38387564191841479215652905),(245,9445881501855260352608),(246,9335011849935574597656),(247,107603732957573379915554912),(248,463910898156019744),(250,140200350539951),(258,77380661375761889777942613),(262,8523751535),(263,1409068),(264,1441187618846138397),(266,1139542661952045152),(267,77380661285716290946056288),(269,131954818023449),(270,1139540462392541280),(272,1612353545167495235),(274,15495773989153834278957),(277,131957301927981),(280,14228693133),(282,9445818455308767592544),(283,3991994022591602991653963962248850642987139102),(284,1638599),(285,9335115471768325161056),(287,101162989133856),(288,436890949927436297),(292,15637995657),(293,572022028224651296),(294,140202162585696),(296,121510666346592),(297,959377232891216025),(298,9445818455310042996832),(299,121510330073116),(300,563014832191479876),(301,1139527816666644576),(302,1786060),(303,13577312605486631624745),(305,72846488400313838470504544),(307,107605466447052119063502884),(308,990909023258468453),(309,140199545086105),(310,37783101282031964330000416),(311,140754468577477),(312,15906545869),(313,120960574849177),(316,208922041376893),(317,237708971094752496350132379657),(318,141304224292960),(319,2576128491667288936085706539925510),(320,141304358510688),(321,1896077572308312105),(322,14295769245),(323,14765695129),(324,13577938607486116831277),(326,138553096503420),(327,9482765981148183691289),(328,12396644407632368042000),(329,114912724066400),(330,132505178579040),(331,132505178546272),(332,114912455172192),(333,1153060607123480672),(334,132505178087520),(335,1080978822957408400),(336,141304359002208),(342,959348092879863909),(344,122060220711065),(346,139101174472748),(359,12986944727088527310875),(360,8117522257818525302825),(362,954865383973421140),(363,132504104607788),(366,208915598680155),(368,63140865351075051992524335525820235782),(369,208915598630941),(370,12953428137),(373,141304224686176),(376,262472305979671137239836409884),(377,121510733455456),(378,139103053766752),(379,121510732996704),(380,1148536115969925216),(383,121510330736736),(384,139103053717600),(385,121510330343520),(386,139103053652064),(387,121509793472608),(388,117661972496470),(391,77379443800607426518491232),(392,1711436585864273949),(394,1745053),(395,9408979006509391880288),(396,17114300603),(397,196819964190790),(398,122610245099616),(399,140202699612256),(400,122610244640864),(401,140202699579488),(402,122609976205408),(403,140202699120736),(404,10201366613),(405,77380144776882227078439008),(406,1157564759123951713),(407,995381837633945628),(408,1148557009375559900),(409,4361213291883547554200987942527000),(410,4612140917726900461600),(411,1153043565163184224),(412,999920077515260000),(413,1153043565162791008),(415,1157564758318645345),(416,1153042464845856864),(420,141303418986592),(421,1581204),(423,1441187617638162449),(429,141304358903904),(431,109964384665773),(432,1286297),(435,1603340297994346537),(436,208915598762029),(444,105563317526592),(445,1441221704109383721),(453,12953575568),(454,61146779985815408301875306058614030352),(456,21104029996759812081859804496444760070),(457,14093884496543895527471),(458,113945944534679554886213694),(460,10884146518071693852718),(462,1711436585461653563),(465,1139532208202743836),(474,69827377799213),(477,1896082521251790898),(488,1896084170183843876),(516,140754468438112),(517,1157564200911634496),(518,16980353120),(521,1153060607123488864),(524,139102516355168),(526,9445818439364976771168),(528,11806425149668885504025),(529,2398292924906760044552),(531,14228717593),(532,1841997538375368710),(534,1153061706769350752),(535,3547417),(537,3726535061606871859208),(538,1711436585059000412),(540,1581229),(541,1765436344710070278),(544,1441205211435089949),(545,14295728285),(546,2629913),(547,13909849404121283477566),(548,3416349),(549,3547421),(550,121510330728544),(551,14765695133),(552,1085497816955330684),(553,1697978020092805221),(556,16979959977),(557,3547433),(558,117660629598233),(559,3416365),(561,3547437),(562,277313379838514095941922979846),(563,139102516682905),(564,64382236572881537769144348),(570,2629750),(571,12953518224),(572,1769972933713297474),(573,563006585048506404),(575,1603350193598996521),(576,262470491963644309505084358662),(577,2080887),(578,3481969),(580,9408978991658132209692),(589,3514721),(590,209461327560736),(592,3449189),(593,95667780509840),(595,1697916439924940841),(596,14832803936),(598,9445818455309573267552),(599,97318390276254),(600,12953297049),(601,1153060609002799277),(602,117660226895897),(603,208915598860396),(605,14362935448),(607,106114751766686),(608,9445732881968515350624),(609,14228324449),(612,117110941909145),(613,129754922877101),(616,13577312604387119833129),(617,1603340847750160425),(619,3121279),(620,1441187619047579689),(625,68727396466780),(634,563014832191479900),(636,905324691983769745),(638,1711436585461309485),(640,111225861386503995819302957),(649,138552827412505),(653,13490462889),(665,9335119974268909715500),(668,9445732875370438467680),(670,16980287684),(682,140202162569312),(692,16980353237),(695,563012082607030308),(697,106114550341728),(704,77380144857966262831390878),(714,1711436585864405093),(719,139102516519065),(724,119),(727,376),(729,119861063262405),(734,864785697729937445),(736,321),(740,1603350193598996516),(741,1148557009375428796),(742,1711436584656003117),(744,4612235519711716933680),(745,905319193217540233),(746,4362469408),(747,140199075192976),(748,120960910532809),(749,14295728281),(752,628911625031406149845175746576),(783,3080295),(786,69827377897573),(788,68727664984172),(789,208915598770235),(790,117660630319168),(792,2089153),(793,3547457),(795,105010273198112),(796,1253524),(797,3383655),(798,15570698409),(800,14295695513),(801,1745049),(802,14020660508690956517440),(803,3416445),(806,1441205211435089945),(807,531460494318764064),(810,139104060407995),(812,14429659199),(813,3449209),(815,3383679),(816,16980287645),(817,9335119974268372779052),(818,14295400517),(820,1441205211434975261),(821,101715093749800),(823,14429962393),(824,1711436585461579821),(826,12953518253),(827,16980123832),(829,3416421),(830,117660629770304),(834,208915598639163),(835,64875548508192),(836,1711437685778587693),(838,14295572633),(840,16980050093),(841,563017030408970281),(844,11275264040),(845,16979959956),(846,1384596),(848,109961364021272),(852,12617998511),(854,16979927197),(855,1540265),(856,138552693424252),(857,15570641032),(860,12953551017),(862,16979828889),(863,9482765981148183789652),(864,208915733127276),(865,14093884491596093177915),(866,25234210844),(867,140754468700353),(870,14429913241),(873,1441187619047448601),(877,1441187617906696224),(878,4612194984565083340848),(881,208915598762085),(882,138551887888469),(883,12953518255),(884,1139532766214004890),(889,1085478023464296606),(892,1761433),(894,999904680660877376),(896,139100771524756),(898,14362116181),(900,14093884494344268292155),(904,828754700681265192),(907,14832099453),(909,208915733127260),(911,1085478023464353961),(912,69827377856604),(915,12752068761),(916,105563317510208),(918,118210252177567),(919,14362542165),(922,119860459208768),(924,11806488200064876650521),(926,1581244),(927,2072769),(928,14093884496544566927454),(930,14093884491596093202491),(931,115457101795695840444555323),(932,119860459012136),(935,11806208975237504245777),(936,1441187618846269481),(937,1441187618846138393),(939,139100904849436),(941,1157564200911765600),(942,12953550996),(943,139100905013276),(944,11806488200064876781609),(945,106115556016156),(946,139098421985304),(947,16980123796),(948,16980123821),(953,1157494380983779424),(955,1441187617638129681),(957,1711436584656314445),(959,120960574914760),(960,12550865069),(961,11806353092076257017881),(962,1153060607526346940),(966,140754468872365),(968,14295793757),(969,11806488226453558517792),(974,1878069770868596777),(975,1697925785773776937),(976,828757450534666376),(978,14295605405),(979,119860458913820),(980,1711437685778554909),(982,105563384717376),(984,1612358493171146790),(989,59380540940324),(990,1711437685778685997),(994,139652608131198),(995,140754468700347),(996,140754468577468),(1001,12617998399),(1006,14362116193),(1007,563017031550378085),(1008,64875548622880),(1009,12617719956),(1014,1139531665762648237),(1020,1556649),(1021,138550881255464),(1023,103912170799148),(1026,131957301805101),(1027,92369245093928),(1028,999909078707388488),(1029,138552827412565),(1034,1153060608935428268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292856 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xccc19ec3530c79 0x29c1bb820f02c2 0x12ea199c09d0a42 0x83c0b08333067a) (w 0x27429080a706ee 0x6520b0c5230a3a 0x6561b28375077a 0x143c0ca87a50a09)) (q (w 0x131432f800d09d2 0x131c32384cf0c66 0x1a4c10783bd078a 0x58428383c70a3a) (w 0x191c1e383d90a46 0x148c1de83c5098e 0x236046820e82c3 0xc0417584b3041d))) (q (q (w 0xcce348820e832b 0xd040c282950efd 0xd5605b87e0867b 0x1f1c28581d3067a) (w 0x148400683bd05d6 0x142a04ec161013a 0xd0c1ae86550496 0x3141e284c70cf6)) (q (w 0x27433085050a3a 0x15a40b0800d077a 0x14f204ec161001a 0x584006809d0446) (w 0xe4c0ea8394813b 0x586262865f078e 0x172a0eac69b041d 0xbc10740238046)))) (q (q (q (w 0x8961418224805f 0xaec16283230a31 0x92c15784ba8497 0x92e11e8239047a) (w 0xc7c17583af07f9 0xc7c19b837d04ba 0xbac070837d04ba 0x103436340e1881a)) (q (w 0x384292809d0a1a 0x274286435985d6 0xa8413e852506c7 0xe5604e876486e7) (w 0xe5e1b981c70811 0xf921d0c3730811 0x170410143a5881a 0xe840df850d0292))) (q (q (w 0xd642908397041e 0xe1413782a68743 0xe5c1ac8301019e 0x7341d0426f86e6) (w 0x9bc397851686b3 0xe542928359085a 0x92c288426f86e6 0x63c0c181f90032)) (q (w 0xd660a486868497 0x3142d4824b0a42 0x116410786ad0a0a 0x92e137809d0a4a) (w 0x49a011c1c90045 0xe161378373818a 0xe141cac78d041d 0x149420380230a0a))))) (q (q (q (q (w 0xafc28b4023813a 0xe161378505062a 0x5341c280c50d0d 0x92c28380230a42) (w 0x132011c26f0b52 0x7b43b3424b84d2 0x7b6011850d01ee 0x83a134c19308ed)) (q (w 0xdbc26843858f42 0xe862b486c6872f 0xea601187690a19 0x83c0f684a70a0d) (w 0xd742d483c50752 0x7b40df83ec83db 0x1474011850d0ad2 0x83a011c26f0986))) (q (q (w 0x10a424641c7838e 0x7ac21341ed8522 0x70c20985e50be2 0xc5c2cb41c38586) (w 0x70c2cc85a50b26 0x83a0e1c2c30592 0x1642a4415582aa 0xc5e02c871083d7)) (q (w 0x35a08cc119041d 0x17c34e43a9837e 0xf0e191833a8763 0x14821e7c2c30bd9) (w 0xb1c05043df858e 0x148416185ed00ca 0x18dc02640a18762 0x1a3429080bf0306)))) (q (q (q (w 0x2862d080a10a7e 0x17b416181070a41 0x146c050c18f0142 0x28403385210436) (w 0x86e265820e8143 0x83a1d8c781041d 0x42d043e18872 0xafc2f6827d0eb6)) (q (w 0xafc2f643e38bda 0x4102861887cb 0xf8c1e785210bda 0x854363420587ca) (w 0xf8c1f282050b42 0xadc37c85f8840b 0x8562f683cf0a42 0x83a1e7c675041d))) (q (q (w 0x71410741bb8376 0x57e0af820e838b 0x83a0d7c1af041d 0xdfc10741b7836e) (w 0xe061c0820e86ff 0x83a0e5c1110395 0xe0c107411b8236 0x47608e820e8707)) (q (w 0x83a1c3c111070d 0x55c107402d805a 0xf8e25f820e82af 0x83a1f2c7a5041d) (w 0x116410743f188a2 0xf601e820e87ef 0x43a1afc35f041d 0x54c107410f8222)))))) (q (q (q (q (q (w 0xfe608885bc82a7 0x83a207c1110c89 0x44409d4411895e 0x105e3f6820e8277) (w 0x83a172c2e5041d 0x4fc107441f8b02 0x42e085820e827f 0x3ba212c1111029)) (q (w 0x59410740ef8222 0x5960f7820e8223 0x83a0e1c1c3041d 0x71c20441ef8b3e) (w 0x9b60a6826c841f 0x9aa194c3290bd1 0x15ea0afc5d702be 0x156a135c1af0376))) (q (q (w 0xb0c2dc44098142 0xb0c2f844298a22 0x169436d83e48857 0x16bc2678633050a) (w 0xa1621581450abe 0x140c0dc82ef0bc1 0x6bc0d141b98b6a 0x6e43a98591085b)) (q (w 0x734241860f0dc6 0x131c32382e30da6 0x150c105813d0eee 0x16bc2678633050a) (w 0xf842d281450abe 0x10c60e384128373 0x10ac0dc81950c35 0x9c0868478832b)))) (q (q (q (w 0x4540e881cf0876 0x118c1008143022e 0xb2c0ec81410c66 0xdf42d280ed0f8a) (w 0x1644363860f06ba 0xbac14d8301019e 0x5142af85b50a06 0x65414285430856)) (q (w 0x65423f860e804f 0x186c2d784c70cf6 0xb1c0a2855f004e 0x2dc180833c804f) (w 0x150c06080bf0816 0x3062158027019a 0xb0c05f81630be1 0x4360ee8110819b))) (q (q (w 0x44606081e50c35 0x3342f8844f0a85 0x552066c2c3017e 0x183c05b818d0f3a) (w 0x3342d285af098e 0x30430d81110abe 0xcca013c2c7004e 0x4d407140c18332)) (q (w 0x4461a4832a819b 0x141415b86f90a6d 0xc642a141158586 0xf5417a8166822f) (w 0xecc14e838a8287 0x32c24041638712 0x454090416785ba 0xaec2984121836e))))) (q (q (q (q (w 0x6e60a48028832b 0x19ec29d833f02c9 0x122408a8535098e 0x48608a81b70242) (w 0x14d20b2c2c70a09 0x14140e7c1150c86 0x1d1429f41d9858e 0xf41f5852b05d6)) (q (w 0x1b14262865f009a 0x1d5c23483a30a5a 0xf540ec81150a6a 0x4843a2852a807b) (w 0x11a401e837f0a7e 0x45429a83d50eae 0x1b14262865f009a 0x14da01ec1d90a5a))) (q (q (w 0x1e441eb4121857a 0x19ec1a18223078e 0x14ec36284c70c8e 0x45429a803d0a82) (w 0x191c315852b022e 0xf42a086c5098e 0x4862aa8120822f 0x1d4401a831b0466)) (q (w 0xc6429587770ea6 0x13427586af0a4e 0x133c31984c50c76 0xdac29681d90d8a) (w 0x150429d811706ca 0x1c6a01ac543007a 0x14bc27581d3008a 0x191c2678633077e)))) (q (q (q (w 0x45c1ba8365098e 0x1341e383930a76 0x131432f8505006a 0x14b401e85410d8a) (w 0x1160e786af0a4e 0x14dc159817f0345 0x1d3c1fa831304fe 0x18cc1df852f09d6)) (q (w 0xdd41b28177099e 0xf1c1c9853b022e 0x197c2828035009a 0xf42a086c5098a) (w 0x73c35785270a5a 0x14ac3e980450a56 0x65429b4035808a 0x1161ad83c3030a))) (q (q (w 0x38c11981210a09 0xecc1c4839b0636 0x5a409b87a7052a 0x150c1ad8045016e) (w 0xbc416682cb0e8e 0xdd41ed853f05b6 0x18ac1e6835d06d6 0xd40d786e30a56)) (q (w 0x191c0ec803d0a82 0x1314263863b0cbe 0x14b408a852f0d8a 0xd629d804d077e) (w 0xd741bb83310a81 0xdbc29f80350a76 0x1b1201ec0350a76 0x14ec08a853508a6))))))) (q (q (q (q (q (q (w 0xb6c01e82db008b 0x5ec12b8044822f 0x45c36284c70c8e 0x45429a853b006a) (w 0x11412b803c808b 0x1b14263864702f6 0x14ec08a8535022e 0x1fc075403d806a)) (q (w 0x18c0ce82530042 0x1d84380852a8043 0x18cc03180210a4e 0x191c3448541099e) (w 0xf42a186c5098e 0x45416285310a6a 0x8629d852d006a 0xe60e680390a55))) (q (q (w 0x14aa010c02102c9 0x14fc0e982eb0f8e 0x1341df81490fc2 0x1a242a080210746) (w 0xd436284c70c8e 0x14b429d803d0a86 0x1162968169022a 0x1a242a081d30071)) (q (w 0xd436284c70c8e 0x14b429d803d0a86 0xe8c189833a8073 0x140429f82eb022a) (w 0x1a242a084cd090a 0xd436284c70c8e 0x11405b852d0a76 0x13401e85430042)))) (q (q (q (w 0x104c0d9852a808b 0x14d402283f507a6 0x131432f83bf022a 0x140429f82eb0072) (w 0x8402684cd090a 0x131c32386890a82 0xf42a180350d8a 0x1cf2010c52d0a76)) (q (w 0x18c401040358ec6 0x8434483e08073 0x191c29d80390a86 0x8201ec6c5098e) (w 0x95c1f440458d72 0x150420a81150a6a 0xf42a0875f0042 0x149a01ec02103fa))) (q (q (w 0x131c33d804509a6 0xf429f836f0d8a 0x1b042a040458a76 0x841b78045037e) (w 0x14ec36284c70c8e 0x8401a803d0a7e 0x8401c85428043 0xd9c1cc80f48043)) (q (w 0x116c33d81a9025a 0xd607684cf098e 0xe6076836f033d 0xf3a01ec79f0b5d) (w 0x186c2d7818d0f3e 0x12c401040458c1e 0x3ae1f2802080ff 0x16bc26786330842))))) (q (q (q (q (w 0x9c30c81450abe 0x186401c81890a4a 0x157c0c48525004e 0xc1420b4027828a) (w 0xb0c0c485248073 0x9e30780270be2 0x11206fc0df0041 0x16940a2855f0e7e)) (q (w 0x6c2514027804e 0x6e071808300fa 0x82022c3030041 0x184010407d805e) (w 0x20e033855080c3 0x1d2206cc0d90041 0xadc0f540f58706 0x45e1798748822b))) (q (q (w 0x82090c1f30859 0x1be4283412d86c2 0x51615b85530586 0x15440b2c3150041) (w 0x190c2834169828a 0x45e17f811682ff 0x6260a285510556 0x5cc28380bf047d)) (q (w 0x5142a8818900c6 0x201c283416982d2 0x5a20c4c2c70572 0x154a0b4c1890d32) (w 0x27c1a14189857a 0x5ec2e482ef01e2 0xb8c1b4867b06ee 0x9a0bdc4c70c8e)))) (q (q (q (w 0x18c42a441958c62 0x45c153419f82d2 0x136c25083430446 0x15442ab83770d12) (w 0x6fc2ae81bb028a 0x67c01381690a92 0xb1c18b8506828b 0x15240c681450572)) (q (w 0x110c010414582d2 0x67e032802082d3 0x1cd20d4c091065d 0x15420e7c2f5060a) (w 0x42f441d98586 0xbac1d241e58b3a 0x19f2100c25d06fa 0x164c14b8337063a))) (q (q (w 0x80417582f50582 0x384013800d0006 0xbd4137828705d6 0x1cc25d423f8402) (w 0x197c38484b484af 0x18b41de86db08d6 0x3a401b815b028a 0xaac189832102e6)) (q (w 0xa5c0c280b7066e 0xe54070802704ae 0xbd41f480530f8e 0x8fc03982eb0402) (w 0x384161800281c3 0x22a070c2eb047e 0xc7416c80b10f8e 0x80417a805301c2)))))) (q (q (q (q (q (w 0xb0c0f0405385d6 0xbd436380528163 0xeda029c2eb0402 0xbcc15540e186ae) (w 0xb34052823682b7 0x1d0438d822106e2 0xf1c0da838f014e 0xe742fa40a5877e)) (q (w 0x161430f84c70c8e 0x8e20dac2bd03c6 0xb1c0da855505f2 0x197c32380a4836b) (w 0xf1426284c70c76 0xefc15e82c9058e 0x2940da8026814b 0xb1c25480b0814b))) (q (q (w 0x78615380b0836b 0x1cc25d85b30161 0x19404541e183c2 0x78418f82ab05b2) (w 0xb1c14082170076 0x2c403984bb03c6 0xa4c12e4065836a 0xbe403240b1866e)) (q (w 0xb1c032824d058e 0xc940ab835e80cb 0x16fc1da82ff054e 0x1f7c2e18323004e) (w 0xef421385bf078e 0x1cc25d8323004e 0x19542bf41b5858e 0xf14262865f0e12)))) (q (q (q (w 0xbfc0da85c504e2 0x9c1de8313084e 0xb1c03984bb0646 0x78613e86c6836b) (w 0x78e21382c705fe 0x18a41ae826901c1 0x4241a0815d01ce 0x1f7c2e182950692)) (q (w 0xbfc1e383bd0b7e 0x19401381e30b8a 0x109c03982c70976 0x1cc06d84ba80cb) (w 0x1960328593036a 0x1134032877f084d 0x196163842700ca 0x8206dc2fb0041))) (q (q (w 0xbf401040e18352 0x57618e83388213 0x6a60c683490839 0x9a0dac323004d) (w 0x4dc08d41e386b6 0xbc01080bf0416 0x340d784cf0c66 0x854001835b004e)) (q (w 0xc1ad80270266 0xd743144201842a 0x14c2f783c70402 0xc1ad8027077a) (w 0x11941014201842a 0x58406380bb0c66 0x13dc1e287e1099e 0x160c0e983bd0b56))))) (q (q (q (q (w 0xfbc1ea841b073e 0x2ee00681fd0006 0x1cc05d835505a1 0x135c1ed82db001a) (w 0x160c0e983d3077a 0x19340a686be8177 0xef400184750406 0x31e2f7858303a6)) (q (w 0x31c2a880fd07ed 0x68400186bf03a6 0x32063c00d0bde 0xa3a063c0c7058e) (w 0x17bc001800d029a 0x343e9878281fb 0xef41e284cf0c66 0x31c2c185ef0366))) (q (q (w 0x214049416181fa 0xbc01080bf0c9e 0x984132817d00ba 0x6cc1de836d0756) (w 0x75c13d818a810b 0x2fc3278793039a 0x5f402e802f0042 0x79c042842f0c66)) (q (w 0x3f40d981610102 0x133c22584cd090a 0x17a400683bd078a 0x362f780c70b06) (w 0xeac1ae840d07d9 0x3f40b08081001a 0xf1426684850366 0x17bc0638583077a)))) (q (q (q (w 0x31c2c181b30246 0x80405d400d8bde 0xc20d839f065a 0x7f400683d507de) (w 0x341da85e88103 0xb1c1ad400d8102 0x206001800d004e 0x34042c1f3004d)) (q (w 0x11b432385948127 0x68a05dc4210d0e 0x69416a81af0126 0xb1c15040818102) (w 0x3401380938006 0xa8400140c78bde 0x20604080c681fb 0x145c006815f004d))) (q (q (w 0x2cc20840c78102 0x1d4405e81668247 0x160c315837506ca 0x101c1ad85ef005e) (w 0x131c31986470006 0x16ac27b861f099e 0x15442f4800d004e 0xaa017c04d018e)) (q (w 0xae17186e30ef6 0x18cc22081cd0201 0x137c18883c4817b 0xd6c2f780bd099e) (w 0xbc0108003080e 0x76a017c00d004e 0xf0431985e50cb2 0xf3431587df09be)))))))) (q (q (q (q (q (q (q (w 0x2f40908582817b 0x3401385ef034a 0x15442f480810a2e 0x4fc0178215018e) (w 0x82017c0810a2e 0x130c33480818d7a 0x1a4c00185ef0542 0x1eec01a83c50772)) (q (w 0xa0c11280ed08de 0xdbc0a4800d004e 0x3f201ac02f0bd2 0x1544006802700f2) (w 0x24c28b40bd806a 0x24e0068027017a 0x145c05ec3c100b1 0x16ac27b813b0052))) (q (q (w 0x17bc0a4800d004e 0xbc01a85510126 0x130c029813a8053 0x3c00680270a2e) (w 0x3e0178029042a 0x11ec00184070bdd 0xa410a800d004e 0xbc007855101da)) (q (w 0x82006c04d0bd2 0xefc093400f8362 0xbe15f800c8053 0x1c2201ac1f5004d) (w 0xa840134093877a 0x3f61858416818f 0x1272080c2f30519 0xaca090c7bd0292)))) (q (q (q (w 0x1dfa037c06f064a 0x4ee138822b0bb2 0x8209fc31f004d 0x89c0f6405580aa) (w 0x586006859682bf 0x192000c0010019 0xad40e040658592 0x62e17a81e082cf)) (q (w 0x8120d0c16b04c5 0xf1c1f941b180a6 0x27e10f809e8383 0x70a00dc1970035) (w 0xe6c01341c3857a 0x7b61fd802683c3 0x9a0f4c1e9004d 0x7dc01341f383f2))) (q (q (w 0x7de193802683eb 0x9a0fcc403004d 0x1004013420187fe 0x85e1fe8026840b) (w 0x106a013c405004d 0xfbc0fd422187de 0x21e043802083f7 0x8211bc30d0041)) (q (w 0x6f4010405f80be 0x7260e48020837b 0x82016c02d0041 0xc1c010423f85ee) (w 0x37606e8020849b 0x82068c0d10041 0x26c01041c5838a 0x22e048808a8043))))) (q (q (q (q (w 0x3a2018c0910061 0x2440e5409b8122 0x3a612687348123 0x60a0e5c0850345) (w 0x9c43bf425783ea 0x98e042818284c3 0x18603080450551 0x168a132c1b50565)) (q (w 0x7ea134c5a100a6 0x2d40564037806e 0x2d602f8174815b 0x1bf20fdc27504b9) (w 0xb4c12e4271856e 0x1ac42d484e284f7 0xd7416d825d05e6 0xa13fc05304ea))) (q (q (w 0x1cd416982f304e2 0x9c613f83ad04ea 0x784071827b0065 0xebc1d682750002) (w 0x9fc321827104fe 0x6a60dd81a884e3 0x14c13a838704e2 0x9ee161836284e3)) (q (w 0x6a213fc4270d41 0xa0613a8053070e 0x85a142c1b5055d 0xb4c10b428d836a) (w 0x152c0bd83c4851f 0x7ea0bdc55d0aae 0x7ee13881e3051e 0xc0fd828104f5)))) (q (q (q (w 0xadc404427185e6 0xa0613882d30582 0x168c14080e50469 0x416980530bde) (w 0x29c13881fb05e6 0x168a11ac1fb06ba 0x411a83490e42 0xd7416d805305e6)) (q (w 0x7ee13a825d03f6 0x17ea080c2ff0201 0xb0c15b8523003a 0xa8c02980010b46) (w 0xecc09881f8846b 0x17ec0da81ad03c2 0x14c16182b70a46 0x7ec11a81e3052e))) (q (q (w 0x8d60da80328263 0x4c4080c1010bdd 0xb04080427180a6 0x40613880530b8a) (w 0x148a138c6410001 0x94e05b80bf04a6 0x9d60cf800f02f9 0x185c05b804502d9)) (q (w 0x1b0c3f0864d0626 0x9d42c781d30126 0x18cc262865f0a46 0x1341de83c5099e) (w 0x1c7c30b40938d1a 0x1fec2c783b10a02 0x1f8434381d3026e 0x3dc026809304a6)))))) (q (q (q (q (q (w 0xef41e284cd090a 0x1f82049c60d0002 0x67c155416d877a 0x193405f8253808a) (w 0xf1426786330a46 0x1a34000816d077a 0x1ffc357416d8002 0x74c02681ff03e2)) (q (w 0x24e04985c502da 0x9c429180bf04e9 0x1a1c10181d30b1e 0x133c31980f70ff6) (w 0x404983bd078a 0x5b60c882708127 0x7c60b682c90a45 0x86a0ffc2bd0a45))) (q (q (w 0x734216427186ba 0x2fc39c82090b1e 0xa8c0f3814d04a6 0x2640ae808c83cf) (w 0x4640d3805102fa 0x1aa4037804102ae 0x1ce436d858f0ffe 0xa5c2fd8253017e)) (q (w 0xb1c0f3861703fe 0x157430680010a46 0x24c1e284cf0c66 0x5b40f885c5077a) (w 0x24e0f78000811b 0x204cc4190001 0xdcc0a2415d8bb6 0x24c04c815d0392)))) (q (q (q (w 0x2fc0934093877a 0xef40e381c9028a 0xe9a04cc093013a 0x182c1ae814d041a) (w 0x2640008053043a 0x4cc26684850aae 0x276163809c824f 0x272093c093024e)) (q (w 0x49a049c08d0126 0x8741ae830108a6 0x24c1e280010132 0x132049c08d077a) (w 0x133424283f70a02 0xef402980a1078a 0x71c0c085888133 0x14c05086af0366))) (q (q (w 0x1a3404e40998132 0x23400080930132 0x59c01681de811b 0x24e0e687f8805b) (w 0x97204cc1cd0401 0x183204ec7c90212 0x67c194410983aa 0xb1c063412780be)) (q (w 0x147407e825d0f0a 0x183404681c700c6 0xfc19440fd8212 0x18340e380fd007f) (w 0x4260d781ca81fb 0x155a0aec1fd03ca 0x137c319810703b6 0xca400682ed0d0a))))) (q (q (q (q (w 0x49c0ba4167839a 0x59c0c1416d838a 0xca407e819102da 0x8d20aec15d0b12) (w 0x1040f180e3053a 0x19bc0e681f50882 0x18cc03582b70bea 0xbb42c4868509be)) (q (w 0x182c01f81c5035e 0x3419481e502ba 0x190c01fc0fd03fa 0xaac0ad825080d7) (w 0x3f40bc868482b7 0x1dcc12a85be81fb 0x1ce4164860b036a 0x16bc26786330842))) (q (q (w 0x17d42ab80fd05b6 0x1ac28e82c7057a 0x57613883d881fb 0x133c31987d30da5) (w 0x6bc035851d0b5e 0x5f2035c0fd0b12 0x1ac07ec1c5024e 0x63c059815280d7)) (q (w 0x1dc22286d28167 0x61c0c18069039a 0x2fc09181030022 0x1a7402e80630a3a) (w 0x3f4035803f031e 0x3e00781ca807f 0x17d202ec1270c71 0x49c1554069857a)))) (q (q (q (w 0x972035c05d0652 0xca403580db046e 0x1b343ee405d80ba 0xb1c035c51d0322) (w 0xa402640778952 0x155c321851d017e 0x62014c03f00ba 0x2fc090860b00de)) (q (w 0x19401f808d00ba 0xfe03482c70052 0x1dc01f82870a39 0x91412386b2807f) (w 0xb1c2fa8285054e 0xfc03b8065057a 0xa601486430a3a 0x3601482b70019))) (q (q (w 0x64400686cd0be9 0x16ba006c0290652 0xe2c1de8539088e 0x342ce81cd03d2) (w 0xa616380650306 0xd2430580a50099 0x342ce8029058e 0xa6006859d031a)) (q (w 0xfe006834b0b39 0xb042df801d0e09 0x147401f80630bd2 0x76006859d0052) (w 0x7600e802900d5 0x167400e86770c19 0x342ce818d001a 0xcec06a808a801b))))))) (q (q (q (q (q (q (w 0x6c0fa8726803b 0xa603682648037 0x1ea201fc1f70359 0x11c105405d82f2) (w 0x5bc11740478c66 0x1ae02f87e280d3 0x7b40d1406d838a 0x6ac14583410672)) (q (w 0x12e427e840f072e 0x15bc1e882db09b6 0x341ea80d90b42 0xd0411f80e880ef) (w 0x78c1608593052e 0x96203bc0d900ee 0x78c034408b896e 0x364006808b0b42))) (q (q (w 0x2960308223008a 0x612045c3770115 0x29404585a103c6 0x88c1a384a109b6) (w 0x1dc0b0804500c2 0x1524036837707f2 0x97203bc0d9001a 0x614034408b849a)) (q (w 0x296129816080d3 0x50402384a50b91 0x514035404781da 0x1cc03b806d008e) (w 0x19ec07d406b801a 0x3560e483e880ef 0xadc008814f00f5 0x1cc252845b01fe)))) (q (q (q (w 0xe2412f4011829a 0x6d4019828d0516 0x31c3ab841280e7 0x3b4008834480f7) (w 0xa1a008c00d06de 0x17c0088161008a 0x1ac06c85a30c2e 0x50c06a401180da)) (q (w 0x46008806d818e 0xd0206ac0530dc9 0x78c06a82970262 0x114034806081b7) (w 0x440f180db02c2 0x1572008c06b01b2 0x46035801100da 0x582030c07d05a1))) (q (q (w 0x1a60e2872902d2 0x7e2035c23f0115 0x44034406d83ea 0x7440a580ae80d3) (w 0xf143f08687098e 0x49401a850b0b52 0x2dc06880dd0082 0x1ac403581c500c2)) (q (w 0xb0c137850f09d2 0x9bc29140358546 0xd4075816080c3 0xd6008800d00d2) (w 0x582034c2c30149 0x1a4286406b8586 0x1d436d408b8022 0x11c3ce846d08aa))))) (q (q (q (q (w 0x104a023c14101da 0x1a40304075818e 0x440068035008e 0x1d42ae40358116) (w 0x7640a28168808f 0x4600880350a0e 0x81201ac64302c1 0x6d4146833b019a)) (q (w 0x73c15b8599018e 0xee01d803e80d3 0xfe0b086f90cf9 0xfc03182ab0952) (w 0x16a427a800c80eb 0x15c121829e8117 0x6d414282a7066e 0x22c16d83790b32))) (q (q (w 0x143416181610b42 0x1d431640a580ea 0xcec02b809a815f 0x12b412e82f3015a) (w 0x2bc02bc1b504ca 0x441618161014a 0x9da052c0750a1a 0x14412e85b30702)) (q (w 0xa5c055809b027e 0xb6c1254051830a 0x78c2d0836b0116 0x14341618161014a) (w 0x9ba03ac00d00ea 0x582034c0690586 0x982045c0690832 0x6d414282a7061e)))) (q (q (q (w 0xc04045826f08ba 0x31c0348161019e 0x1b2034c0750b46 0x57a036c1ad03c2) (w 0x76c0798343025e 0x1744319845b0942 0x2e41dc84df09b6 0x138c1ee86dd0186)) (q (w 0xb040a6836b04da 0x1be42dd407585da 0x16a045c2c1056e 0x104119824f0462) (w 0x784071834d0ba6 0x18ec0ab841f0712 0x138c262835d06ee 0xec02683bf0c3e))) (q (q (w 0x1d410a808b052e 0x584034801105da 0xbd4299403b801a 0x17140e383e707d2) (w 0x22e107880a80b7 0xe24237809909b1 0x3404582250506 0x11c424280728117)) (q (w 0x73409a820301c6 0x22c0da8217040a 0x6b411c4073829a 0xa340da81e10562) (w 0x1cc0d882151016 0xee0b080690076 0x1be410a80751015 0xec06381e3001a)))))) (q (q (q (q (q (w 0xee0b080690022 0x1ce161807500c1 0x16a43f081cd0409 0x78c0da8033016e) (w 0x14841608429052e 0xec006801100e6 0x1cbc03481610586 0x138a019c1610076)) (q (w 0x120201dc2ef06ea 0x104a039c57d09e2 0x190c0194075836e 0x4fc12880508117) (w 0x14425684c080a3 0xf343ef4051852e 0x2ea04cc5a90a16 0x10b204dc14d017e))) (q (q (w 0x16a404c80850092 0x12600682a30136 0x8443a882e305c1 0x131c3198647069e) (w 0xf1401d850b099e 0x143c27485a90212 0x2fc2ea4085801a 0x191c17184808133)) (q (w 0x18a426381d106ca 0xf341e2803b0fc2 0x4f40a585a90137 0x13fc084858d0132) (w 0x29605f800d0b62 0x214052805100c9 0xcc04580110092 0xf6006803d00d2)))) (q (q (q (w 0x73404d842d0b19 0x1a1c3f0813d0296 0x2fc19a84ff0b62 0xf40f185210b52) (w 0x22c008800d0092 0x11c201ec0690066 0x5400b8013011e 0x50407684330416)) (q (w 0x78c30b401386de 0x53404c4015818e 0xaec028805a802f 0x5c30b80570bf6) (w 0x1a401980110862 0x126045803d00c2 0x31c0f180170c2d 0x18403480110092))) (q (q (w 0x144a00bc08b007a 0x126030861700ae 0x14c180813b019d 0x18405f80130092) (w 0x4c00a800d0546 0xf403080bf002e 0x1a401982a30116 0x1d22009c011001a)) (q (w 0xf04403401585ea 0x152c1608009002f 0x15340da806c8067 0x102415b82c10aa6) (w 0x102201ec00d0066 0x3401e81e30066 0xf60a285da8067 0x4c008803302c2))))) (q (q (q (q (w 0xe400a83e88067 0xcc2ae80c7028a 0x1a643ef40158026 0xce0848547079a) (w 0xcc20480570311 0x5428381d9001a 0x151a019c0130022 0x1f841e681cd0346)) (q (w 0x102434c81450fbe 0x2fc006803303c6 0x152400a85070022 0x7640a280470026) (w 0x5600980150a0e 0xbb4283801709c5 0x4c008816103b2 0x5e006801506ee))) (q (q (w 0xa4319810f0a0d 0xf042ca855309be 0xa8c276854b0372 0xf0415d817a8053) (w 0x102401e80570aa6 0x4c2a480110052 0xa8c006801507aa 0xa42044033802e)) (q (w 0x3400b803303c6 0x5400985490022 0x31c0a284248023 0x4c008855d00a6) (w 0x7143574011802a 0x5607b81148027 0x5e0b080110e52 0x5c014c19f0d39)))) (q (q (q (w 0x1a3400840338022 0x18ac13586ae8073 0x16bc1b584c70c8e 0x78c02b8070808f) (w 0x3401c80470b42 0xe60198011002e 0x104408282490709 0x11e038828500de)) (q (w 0x7200ac0150021 0x70c286401d8602 0x198c09f86e9003a 0x5c03d80cf00ea) (w 0x7601c85a3018e 0x6a00ac01502c1 0x56008801500c6 0x24200dc1f30e59))) (q (q (w 0x63c0bb803984c6 0xcc00e80110093 0x6d4058826080a3 0xc04067822b0c5a) (w 0x7400b805100a6 0x31c0244015802a 0x4400e8033002a 0x6740e280b4802b)) (q (w 0x760838160802f 0x58400e82b70611 0x7600e80108067 0x1040c784f904fd) (w 0x63c00d82570822 0x740b080110066 0x51c05c838c8067 0x8cc0e68351040e))))))))) (q (q (q (q (q (q (q (w 0x89c1c48151004e 0x128424283430512 0x136c26e863b0c66 0x19c436e84d509be) (w 0xbb400683770292 0x743978160804f 0xeec0b8848a8093 0x89c11482a50522)) (q (w 0xf340ac86dd09b6 0xce428582db0b9a 0x13a42878055001e 0x16a403082c106ee) (w 0x28401381490586 0x10c14c804d003e 0x95c00d80410032 0x1240da85a9031e))) (q (q (w 0x7403082c10852 0xb0c008800d0066 0x9ba007c01502c2 0x3c0b082c3020e) (w 0x18c0ad400f8022 0x63c0234019801e 0x94c01c86ae8037 0x4400c801b031e)) (q (w 0x87c0044019801e 0x104a004c5a904b2 0x10c200dc0c70392 0x16a41ac401d818e) (w 0x74346826f017e 0x6402980a10036 0x3e0088015001e 0x862008c2ff02dd)))) (q (q (q (w 0x3a00ac0df0ec6 0xafc0b0400f832a 0xbc0074019801e 0x3c3d6850c8037) (w 0x25c003802a803b 0x4f424080a3012a 0x10d410580cb0ef6 0xba4062844105c6)) (q (w 0x7e3218018800f 0x191c3ce800701d5 0x133c26386330896 0x143c27485a9078a) (w 0x64007800d003e 0x7c2914007803a 0x1e00c817f000e 0x1e00382c7001d))) (q (q (w 0x66151801b0039 0x640b081ef0045 0x1f8c0114019800e 0x72415f8161033e) (w 0x25a003c007001e 0x9402582df059e 0x99c1b38241013e 0x117c33d849b000a)) (q (w 0x11b4239800b0892 0xb1415f86db0846 0x5040768007018a 0x3c006801d0032) (w 0x1522002c00f058e 0x14007817f005e 0x1902002c00f058e 0x143415f81610cd6))))) (q (q (q (q (w 0x3c003c2c701ee 0x2f427a400b800a 0x5e261801705d2 0x5c16280090051) (w 0x260078005001a 0x2ca00bc71f0a21 0xb14346851106a6 0x3c004802f0142)) (q (w 0x148a004c00b000a 0x14007800900f2 0x12004c00f058e 0x148a004c00907ee) (w 0x9fc0b04019858e 0x27c03b401b8052 0x131c1e583c905ce 0x187c08f84e301e2))) (q (q (w 0x1341df837708f6 0x6c11e84c30546 0xefc04987e08037 0x148c064804d003b) (w 0x34005801f0036 0x260048005001e 0x2400281c90d5d 0x134062801c8013)) (q (w 0x2c0078009000a 0x1ae42ae4005832a 0x10540694009837a 0xddc1de86288017) (w 0x3e00283c7001a 0x2342d1808106c5 0x7603f801b800a 0x148c20a809d0d8d)))) (q (q (q (w 0xb1c00d81bd003a 0x341bb82ac8037 0xafc00d8161033e 0x17c0cf85168037) (w 0x6c0de82bf0eba 0x1eb41b1401b858e 0x154200ec005011a 0xae42fd401f82fe)) (q (w 0x8e0cd81bf0d9a 0x8c00584c90bdd 0x10541d0400b857e 0x7400585170a46) (w 0x17ba005c2c7057e 0xd1a00ec003082a 0x1a3400f80ed0cca 0x584163836300c6))) (q (q (w 0x1ea426d84a106ee 0x145a011c00d000a 0x5a012c0f70106 0x5ac0cc82c50c82) (w 0x5e1638023004a 0x141e38693003d 0x2c1638017001a 0x852005c01b057e)) (q (w 0x2342d0861708ce 0x2c1ef800b000a 0x44406a400b801e 0x23413480610202) (w 0x9ca00bc0050016 0x440808111045e 0x1840728017003a 0x1404682690692)))))) (q (q (q (q (q (w 0x63437340118016 0x4041a481850ae6 0x2c002808d04d2 0x96a008c01100ca) (w 0x4410a8617037e 0x2c002808d04d2 0x1140c2400b801e 0x32008c34901be)) (q (w 0x134002800b0112 0x2340038548802f 0x62003c73f000a 0x1c2d1855d00ce) (w 0x1e00b8005011a 0x7ac34682b702c1 0x5e002808d0a92 0x3bc1168805019d))) (q (q (w 0x5841808177054e 0x63c00b80610586 0xe7c2d185930a92 0x1c002808d0016) (w 0x5c00383a8802f 0x1c28d85c4800f 0x1cfc2ae4007802e 0x140948017000e)) (q (w 0x17ba003c00d0016 0xd41b1400b8226 0x1c00282c10592 0x18439f800a802f) (w 0xb241608017058a 0xcda003c00f000e 0x7ec1f886f30642 0xb242e282970342)))) (q (q (q (w 0x14c00383490326 0x157403380530a46 0x14c002808d04d2 0x1c172400b8812) (w 0x5e0328362801f 0x2ca00cc00f000a 0x102400c8353000e 0x16415d804e8033)) (q (w 0x65c0858019009a 0x6600c80070812 0x6428382c90a99 0x191c13c82868037) (w 0x2c00d83c5098e 0xc200dc005077a 0x39c08c811b0702 0x441a482d7030a))) (q (q (w 0x6400381170376 0x151a008c4090036 0x4dc0e9864702ba 0x4cc34387e1098e) (w 0x141de83c7000e 0x442a48253017e 0xf400580190a0e 0x1f7c006400b8032)) (q (w 0xf3a008c3c7077a 0xad406b4019800e 0x76312808c8037 0x1c04683f70b45) (w 0x2a200fc005001e 0xef4099865b041a 0xf54110800d06d6 0x2c00f8005073e))))) (q (q (q (q (w 0x1c1f0400f801e 0x7c00e8548803f 0x14006800b001e 0x1eec07c87b08017) (w 0x3e0068005071e 0x133431d8485009a 0xdac00ec133098a 0x1341ae800e8047)) (q (w 0x133431d848507da 0x9a40058133098a 0x168c00381c70602 0x3e00f8005011a) (w 0x3c1b5801d0009 0x5a012c00d0016 0x46a00bc005003e 0xaf42cc806f02ae))) (q (q (w 0x942d080a706ba 0x7c007800506c6 0x86c0394027800e 0x1a1c0eb835d026e) (w 0xec171877706f6 0x2fc36980a70dc6 0x191c00380270e72 0xf142678633098e)) (q (w 0x141b183bd001a 0x9e005801f001e 0x4740c180370061 0x1bc1538157045a) (w 0x5c0b982bd0b32 0x1684053835d035e 0xd8c0038027004a 0xaac00f800f000a)))) (q (q (q (w 0x15f42788390802f 0x1b8c00b87390da6 0x191c0038027035e 0xf142678633098e) (w 0x141b183bd001a 0x9e4005801f001e 0xef41e284c70c8e 0xa1a005c005001e)) (q (w 0x14007800b0e2e 0x1ac1b1400b84a6 0x12007c0050016 0x401f401784f6) (w 0x3e00780050016 0x96002812b0019 0x3c00cc19b0031 0x9c1618060804f))) (q (q (w 0x8ec06080f48053 0x1022015c1bb0316 0x6a410a402f8352 0xc401280288063) (w 0x96007800b000e 0x2c012801b0aa1 0x17b200dc00f000e 0x3400183490fbe)) (q (w 0x17bc1e3800f077a 0x14012800b0036 0xd240d285ed003a 0x3c001827d0bde) (w 0x3e00280250016 0x50c01540098012 0x44003800f0012 0x26003802f000a))))))) (q (q (q (q (w 0x3c00380130a91 0x1400580010012 0x2c07081388003 0x26000800f01be) (w 0xb41f180870041 0x774070818d0426 0x1c00480df0ec6 0x8c004c019001e)) (q (w 0x360068001000a 0x540e681630381 0x8540fd82d70692 0x1c1de800b05a2) (w 0x131432f800f01be 0x2400280010266 0x55410a4009801a 0x37c00680090336))) (q (q (w 0x26003800b001e 0x37c00383490219 0x340058215001e 0x3c09680170012) (w 0x37c0a182d08013 0xd240d2400d82c2 0xb4416d80030e42 0x37c002800d0bde)) (q (w 0x3c005800902c2 0x3c003807d0002 0xe15f8001804e 0x582003c2c70001) (w 0x2600f800302ca 0x7c002800706c5 0x2005c113000f 0x2e003800b0f5a)))) (q (w 0x2c001801902c1 0x1740464003800e 0xc00080050012 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h60 h64 h81 h90 h91 h105 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z1627 u28 28) u30 30),(R (R Z3260 u123 123) u125 125),(R Z4148 u115 115)⟩,⟨(R Z597 u108 108),(R u37 (R u7 Z1974 7) 37),Z3665,(R Z597 u108 108)⟩,⟨Z1016,Z2367,Z3935,Z1016⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2795,Z4055,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩⟩,⟨⟨Z187,(R u37 (R u1 Z1672 1) 37),(R Z3316 u124 124),Z187⟩,⟨(R u7 Z714 7),(R u57 Z2074 57),Z3778,(R u7 Z714 7)⟩,⟨(R (R Z1127 u82 82) u85 85),Z2412,Z3956,(R (R Z1127 u82 82) u85 85)⟩,⟨Z1447,Z2862,Z4075,Z1447⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u44 Z1833 44),Z3388,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z771,(R u60 (R u44 Z2237 44) 60),Z3837,Z771⟩,⟨Z1193,(R Z2487 u108 108),Z3978,Z1193⟩,⟨Z1540,(R u60 (R u57 Z3002 57) 60),(R Z4109 u115 115),Z1540⟩⟩,⟨⟨Z479,(R u37 Z1907 37),Z3531,Z479⟩,⟨Z801,Z2335,Z3880,Z801⟩,⟨Z1221,Z2755,Z4001,Z1221⟩,⟨Z1582,Z3200,Z4130,Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1631 u28 28) u64 64),Z3293,(R (R Z4153 u114 114) u115 115)⟩,⟨Z635,(R u101 (R u71 Z2000 71) 101),Z3689,Z635⟩,⟨(R Z1021 u83 83),Z2371,Z3941,(R Z1021 u83 83)⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2806,(R Z4059 u114 114),(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩⟩,⟨⟨(R Z269 u5 5),Z1732,Z3328,(R Z269 u5 5)⟩,⟨(R u71 Z739 71),(R (R Z2165 u105 105) u108 108),Z3801,(R u71 Z739 71)⟩,⟨(R u7 Z1139 7),Z2420,Z3961,(R u7 Z1139 7)⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R Z2884 u52 52) u64 64),Z4082,(R (R (R Z1499 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z1854,Z3452,(R u7 Z340 7)⟩,⟨Z777,(R u60 (R u44 Z2243 44) 60),Z3860,Z777⟩,⟨Z1197,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3984,Z1197⟩,⟨(R u90 Z1545 90),(R u57 Z3110 57),Z4114,(R u90 Z1545 90)⟩⟩,⟨⟨Z493,(R u37 Z1913 37),Z3613,Z493⟩,⟨Z805,Z2345,Z3895,Z805⟩,⟨Z1225,Z2762,Z4007,Z1225⟩,⟨(R u91 Z1586 91),(R (R Z3207 u122 122) u125 125),(R Z4134 u114 114),(R u91 Z1586 91)⟩⟩⟩,⟨⟨⟨Z141,Z1641,Z3300,(R Z4158 u115 115)⟩,⟨Z652,Z2033,Z3752,Z652⟩,⟨Z1076,Z2375,Z3948,Z1076⟩,⟨(R u91 (R u90 Z1423 90) 91),Z2815,Z4064,(R u91 (R u90 Z1423 90) 91)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3352,(R (R Z295 u66 66) u69 69)⟩,⟨(R u71 Z746 71),(R (R Z2218 u105 105) u108 108),Z3824,(R u71 Z746 71)⟩,⟨(R u71 Z1163 71),Z2450,Z3968,(R u71 Z1163 71)⟩,⟨(R u90 Z1532 90),Z2907,Z4095,(R u90 Z1532 90)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1868 u108 108),Z3501,(R u71 Z362 71)⟩,⟨Z788,(R u37 Z2291 37),Z3866,Z788⟩,⟨Z1205,(R (R Z2618 u49 49) u52 52),Z3990,Z1205⟩,⟨Z1556,(R u57 Z3117 57),Z4119,Z1556⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R u101 Z1937 101),Z3617,(R (R Z541 u67 67) u73 73)⟩,⟨Z883,Z2351,Z3907,Z883⟩,⟨(R u57 Z1254 57),Z2767,(R Z4011 u114 114),(R u57 Z1254 57)⟩,⟨(R u91 Z1591 91),(R Z3232 u64 64),Z4139,(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨Z163,Z1656,Z3310,Z4164⟩,⟨Z685,Z2055,Z3757,Z685⟩,⟨(R (R Z1123 u82 82) u85 85),Z2401,Z3952,(R (R Z1123 u82 82) u85 85)⟩,⟨(R u90 Z1431 90),Z2832,Z4071,(R u90 Z1431 90)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1814 u67 67) u97 97) u115 115),Z3382,(R u71 Z322 71)⟩,⟨Z761,(R u60 (R u44 Z2229 44) 60),Z3828,Z761⟩,⟨Z1183,(R Z2483 u108 108),Z3973,Z1183⟩,⟨Z1536,(R u57 Z2919 57),Z4105,Z1536⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1891 101),Z3512,(R u71 Z370 71)⟩,⟨Z797,(R (R Z2325 u105 105) u125 125),Z3875,Z797⟩,⟨Z1213,(R u37 Z2703 37),(R Z3994 u115 115),Z1213⟩,⟨Z1568,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4124,Z1568⟩⟩,⟨⟨Z577,Z1958,Z3633,Z577⟩,⟨Z971,Z2361,Z3925,Z971⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2772,Z4016,(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨(R u91 Z1598 91),(R Z3236 u64 64),Z4143,(R u91 Z1598 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3262 u123 123),Z4149⟩,⟨(R Z598 u108 108),(R u101 (R u71 Z1988 71) 101),Z3666,(R Z598 u108 108)⟩,⟨(R (R Z1017 u82 82) u83 83),Z2368,Z3937,(R (R Z1017 u82 82) u83 83)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2799,Z4056,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1712,Z3321,(R (R Z189 u66 66) u67 67)⟩,⟨(R u7 Z719 7),Z2117,Z3780,(R u7 Z719 7)⟩,⟨(R Z1128 u82 82),Z2414,Z3958,(R Z1128 u82 82)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),Z2863,Z4077,(R (R (R Z1495 u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z334,Z1845,Z3390,Z334⟩,⟨Z772,(R u60 (R u44 Z2239 44) 60),Z3854,Z772⟩,⟨Z1194,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3979,Z1194⟩,⟨Z1541,(R u57 Z3010 57),Z4110,Z1541⟩⟩,⟨⟨(R u90 Z482 90),(R u37 Z1908 37),Z3534,(R u90 Z482 90)⟩,⟨Z802,Z2339,Z3881,Z802⟩,⟨Z1222,Z2757,Z4002,Z1222⟩,⟨Z1583,Z3204,Z4131,Z1583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3294,(R Z4154 u114 114)⟩,⟨(R (R Z646 u69 69) u73 73),Z2011,Z3691,(R (R Z646 u69 69) u73 73)⟩,⟨(R Z1022 u82 82),Z2372,Z3944,(R Z1022 u82 82)⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2807,(R Z4060 u115 115),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R Z270 u5 5),Z1734,Z3331,(R Z270 u5 5)⟩,⟨(R u71 Z740 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3816,(R u71 Z740 71)⟩,⟨(R u7 Z1146 7),Z2427,Z3964,(R u7 Z1146 7)⟩,⟨(R u90 Z1527 90),(R (R Z2885 u52 52) u64 64),Z4085,(R u90 Z1527 90)⟩⟩,⟨⟨(R u7 Z341 7),Z1856,Z3458,(R u7 Z341 7)⟩,⟨Z778,Z2276,Z3861,Z778⟩,⟨Z1199,(R (R Z2567 u52 52) u58 58),Z3985,Z1199⟩,⟨Z1550,(R u57 Z3111 57),Z4115,Z1550⟩⟩,⟨⟨(R u91 Z525 91),(R u101 Z1932 101),Z3614,(R u91 Z525 91)⟩,⟨Z808,Z2346,Z3897,Z808⟩,⟨Z1226,Z2764,Z4008,Z1226⟩,⟨Z1588,(R Z3208 u125 125),(R Z4135 u115 115),Z1588⟩⟩⟩,⟨⟨⟨Z155,Z1653,Z3304,(R Z4160 u115 115)⟩,⟨Z674,Z2048,Z3753,Z674⟩,⟨Z1089,Z2382,Z3949,Z1089⟩,⟨(R u91 Z1425 91),Z2824,Z4067,(R u91 Z1425 91)⟩⟩,⟨⟨(R u7 Z314 7),Z1765,Z3353,(R u7 Z314 7)⟩,⟨(R u71 Z748 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3825,(R u71 Z748 71)⟩,⟨(R u71 Z1165 71),(R u44 Z2453 44),Z3970,(R u71 Z1165 71)⟩,⟨(R u90 Z1533 90),Z2909,Z4099,(R u90 Z1533 90)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1869 u108 108),Z3506,(R u71 Z366 71)⟩,⟨Z790,(R u101 Z2304 101),Z3868,Z790⟩,⟨Z1209,Z2692,Z3991,Z1209⟩,⟨Z1557,(R u57 Z3118 57),(R Z4121 u114 114),Z1557⟩⟩,⟨⟨Z546,(R u101 Z1938 101),Z3618,Z546⟩,⟨(R (R Z938 u17 17) u27 27),Z2356,Z3915,(R (R Z938 u17 17) u27 27)⟩,⟨(R u90 Z1326 90),Z2768,(R Z4012 u115 115),(R u90 Z1326 90)⟩,⟨(R u91 Z1592 91),(R Z3233 u64 64),Z4140,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨Z184,Z1657,(R Z3312 u124 124),Z4167⟩,⟨Z702,Z2056,Z3762,Z702⟩,⟨(R (R Z1124 u82 82) u85 85),Z2404,Z3953,(R (R Z1124 u82 82) u85 85)⟩,⟨(R u90 Z1432 90),Z2841,Z4072,(R u90 Z1432 90)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3384,(R u71 Z330 71)⟩,⟨Z764,(R u60 (R u44 Z2231 44) 60),Z3829,Z764⟩,⟨Z1184,(R Z2484 u108 108),(R Z3974 u114 114),Z1184⟩,⟨(R u90 Z1537 90),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4106,(R u90 Z1537 90)⟩⟩,⟨⟨Z386,(R u101 Z1895 101),Z3515,Z386⟩,⟨Z798,Z2329,Z3876,Z798⟩,⟨Z1215,(R Z2722 u49 49),Z3995,Z1215⟩,⟨Z1569,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4125,Z1569⟩⟩,⟨⟨(R Z594 u108 108),(R u37 (R u7 Z1962 7) 37),Z3635,(R Z594 u108 108)⟩,⟨(R (R Z992 u28 28) u52 52),Z2362,(R Z3927 u114 114),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R u90 (R (R Z1338 u82 82) u89 89) 90) u122 122),Z2776,Z4050,(R (R u90 (R (R Z1338 u82 82) u89 89) 90) u122 122)⟩,⟨Z1603,Z3247,Z4145,Z1603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3263 u123 123) u125 125),Z4151⟩,⟨Z599,(R u101 (R u71 Z1997 71) 101),Z3668,Z599⟩,⟨(R (R Z1018 u82 82) u83 83),Z2369,Z3939,(R (R Z1018 u82 82) u83 83)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z2802 u114 114) u117 117),Z4057,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩,⟨⟨Z261,Z1726,Z3322,Z261⟩,⟨(R u7 Z725 7),(R u44 Z2119 44),Z3783,(R u7 Z725 7)⟩,⟨Z1129,Z2415,Z3959,Z1129⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z2880 u52 52) u64 64),Z4078,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z1847,Z3434,(R u7 Z335 7)⟩,⟨Z774,(R u60 (R u44 Z2240 44) 60),Z3858,Z774⟩,⟨Z1195,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3980,Z1195⟩,⟨(R u90 Z1543 90),(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u64 64),Z4112,(R u90 Z1543 90)⟩⟩,⟨⟨(R u90 Z485 90),(R u37 Z1909 37),Z3545,(R u90 Z485 90)⟩,⟨Z803,Z2341,Z3882,Z803⟩,⟨Z1223,Z2758,Z4003,Z1223⟩,⟨(R u91 Z1584 91),(R (R Z3205 u122 122) u125 125),Z4132,(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1634,Z3298,(R Z4156 u114 114)⟩,⟨(R (R Z647 u69 69) u73 73),Z2025,Z3696,(R (R Z647 u69 69) u73 73)⟩,⟨Z1032,Z2373,Z3945,Z1032⟩,⟨(R u91 (R u90 Z1421 90) 91),Z2808,Z4061,(R u91 (R u90 Z1421 90) 91)⟩⟩,⟨⟨Z287,Z1749,Z3335,Z287⟩,⟨(R u71 Z742 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3820,(R u71 Z742 71)⟩,⟨(R u7 Z1148 7),Z2435,Z3965,(R u7 Z1148 7)⟩,⟨Z1528,Z2887,Z4089,Z1528⟩⟩,⟨⟨(R u7 Z342 7),(R Z1865 u108 108),Z3469,(R u7 Z342 7)⟩,⟨Z780,(R u37 Z2278 37),Z3862,Z780⟩,⟨Z1200,(R (R Z2615 u49 49) u52 52),Z3987,Z1200⟩,⟨Z1553,(R u57 Z3112 57),Z4117,Z1553⟩⟩,⟨⟨(R u91 Z529 91),(R u101 Z1934 101),Z3615,(R u91 Z529 91)⟩,⟨Z877,Z2348,Z3899,Z877⟩,⟨Z1227,Z2765,Z4009,Z1227⟩,⟨Z1589,(R (R Z3209 u122 122) u125 125),Z4136,Z1589⟩⟩⟩,⟨⟨⟨Z158,Z1654,Z3305,(R Z4161 u115 115)⟩,⟨(R Z675 u30 30),Z2051,Z3754,(R Z675 u30 30)⟩,⟨(R Z1098 u30 30),Z2392,Z3950,(R Z1098 u30 30)⟩,⟨(R u91 Z1426 91),Z2829,Z4069,(R u91 Z1426 91)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1773,Z3372,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z749 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3826,(R u71 Z749 71)⟩,⟨(R u71 Z1175 71),(R Z2459 u64 64),Z3971,(R u71 Z1175 71)⟩,⟨Z1534,Z2910,Z4101,Z1534⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R Z1888 u5 5) 37),Z3509,(R u71 Z368 71)⟩,⟨Z791,(R u101 Z2311 101),Z3873,Z791⟩,⟨Z1210,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3992,Z1210⟩,⟨Z1562,Z3158,(R Z4122 u115 115),Z1562⟩⟩,⟨⟨(R u44 Z564 44),(R u101 Z1939 101),Z3619,(R u44 Z564 44)⟩,⟨(R (R Z943 u17 17) u27 27),Z2358,Z3918,(R (R Z943 u17 17) u27 27)⟩,⟨(R u90 (R (R Z1335 u82 82) u89 89) 90),Z2770,Z4013,(R u90 (R (R Z1335 u82 82) u89 89) 90)⟩,⟨Z1594,(R Z3234 u64 64),(R Z4141 u114 114),Z1594⟩⟩⟩,⟨⟨⟨Z185,Z1658,(R Z3313 u124 124),Z185⟩,⟨Z704,Z2057,Z3763,Z704⟩,⟨(R (R Z1125 u82 82) u85 85),Z2409,(R Z3954 u114 114),(R (R Z1125 u82 82) u85 85)⟩,⟨(R u90 Z1434 90),(R (R Z2858 u115 115) u117 117),(R Z4073 u114 114),(R u90 Z1434 90)⟩⟩,⟨⟨(R u71 Z331 71),Z1818,Z3385,(R u71 Z331 71)⟩,⟨Z768,(R u60 (R u44 Z2233 44) 60),Z3830,Z768⟩,⟨Z1187,Z2485,(R Z3975 u115 115),Z1187⟩,⟨(R u90 Z1538 90),(R u60 (R u57 Z3000 57) 60),Z4107,(R u90 Z1538 90)⟩⟩,⟨⟨Z440,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3519,Z440⟩,⟨Z799,Z2332,Z3877,Z799⟩,⟨Z1217,Z2753,Z3997,Z1217⟩,⟨(R u91 Z1580 91),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4128,(R u91 Z1580 91)⟩⟩,⟨⟨(R Z595 u108 108),(R u37 (R u7 Z1971 7) 37),Z3645,(R Z595 u108 108)⟩,⟨(R (R Z995 u28 28) u52 52),Z2365,(R Z3929 u115 115),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R u90 (R (R Z1339 u82 82) u89 89) 90) u122 122),Z2793,Z4051,(R (R u90 (R (R Z1339 u82 82) u89 89) 90) u122 122)⟩,⟨Z1606,(R (R Z3258 u123 123) u125 125),Z4146,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z1630 u30 30) u64 64),Z3292,Z4152⟩,⟨Z628,(R u101 (R u71 Z1999 71) 101),Z3670,Z628⟩,⟨(R (R Z1020 u82 82) u83 83),Z2370,Z3940,(R (R Z1020 u82 82) u83 83)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R Z2804 u114 114) u117 117),Z4058,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z267,Z1729,Z3324,Z267⟩,⟨(R u71 Z736 71),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3784,(R u71 Z736 71)⟩,⟨(R u7 Z1137 7),Z2418,Z3960,(R u7 Z1137 7)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R Z2881 u52 52) u64 64),Z4079,(R (R (R Z1498 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z1848,Z3439,(R u7 Z339 7)⟩,⟨Z775,(R u60 (R u44 Z2242 44) 60),Z3859,Z775⟩,⟨Z1196,(R (R Z2564 u49 49) u52 52),Z3983,Z1196⟩,⟨(R u90 Z1544 90),(R u57 Z3106 57),Z4113,(R u90 Z1544 90)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u37 Z1912 37),Z3548,(R (R Z488 u66 66) u73 73)⟩,⟨Z804,Z2343,Z3883,Z804⟩,⟨Z1224,Z2760,Z4005,Z1224⟩,⟨(R u91 Z1585 91),(R (R Z3206 u122 122) u125 125),Z4133,(R u91 Z1585 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1636,Z3299,(R Z4157 u114 114)⟩,⟨(R (R Z651 u69 69) u73 73),Z2031,Z3746,(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1044 u5 5) u17 17),Z2374,Z3946,(R (R Z1044 u5 5) u17 17)⟩,⟨(R u91 (R u90 Z1422 90) 91),Z2811,Z4063,(R u91 (R u90 Z1422 90) 91)⟩⟩,⟨⟨Z293,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3339,Z293⟩,⟨(R u71 Z745 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3823,(R u71 Z745 71)⟩,⟨(R u7 Z1149 7),(R u44 Z2440 44),Z3966,(R u7 Z1149 7)⟩,⟨(R u90 Z1531 90),Z2888,(R Z4093 u115 115),(R u90 Z1531 90)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1866 u108 108),Z3472,(R u7 Z343 7)⟩,⟨Z787,(R u37 Z2285 37),Z3864,Z787⟩,⟨Z1202,(R (R Z2616 u49 49) u52 52),Z3989,Z1202⟩,⟨Z1555,(R u57 Z3116 57),Z4118,Z1555⟩⟩,⟨⟨(R u91 Z538 91),(R u101 Z1936 101),Z3616,(R u91 Z538 91)⟩,⟨Z880,Z2349,Z3901,Z880⟩,⟨Z1228,Z2766,Z4010,Z1228⟩,⟨(R u91 Z1590 91),Z3211,Z4138,(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨Z161,Z1655,Z3306,Z4163⟩,⟨(R Z676 u30 30),Z2054,Z3756,(R Z676 u30 30)⟩,⟨(R Z1102 u30 30),Z2394,Z3951,(R Z1102 u30 30)⟩,⟨(R u91 Z1428 91),Z2830,Z4070,(R u91 Z1428 91)⟩⟩,⟨⟨(R u71 Z321 71),Z1787,Z3380,(R u71 Z321 71)⟩,⟨Z758,(R u60 (R u44 Z2226 44) 60),Z3827,Z758⟩,⟨Z1182,(R Z2482 u108 108),Z3972,Z1182⟩,⟨Z1535,Z2911,Z4104,Z1535⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1889 101),Z3510,(R u71 Z369 71)⟩,⟨Z794,(R u101 Z2317 101),Z3874,Z794⟩,⟨Z1212,(R (R (R Z2697 u114 114) u115 115) u124 124),(R Z3993 u114 114),Z1212⟩,⟨Z1563,(R (R Z3179 u58 58) u64 64),(R Z4123 u115 115),Z1563⟩⟩,⟨⟨(R Z567 u28 28),Z1957,Z3620,(R Z567 u28 28)⟩,⟨Z970,Z2359,Z3921,Z970⟩,⟨(R (R u90 (R (R Z1336 u82 82) u89 89) 90) u122 122),Z2771,Z4015,(R (R u90 (R (R Z1336 u82 82) u89 89) 90) u122 122)⟩,⟨(R u91 Z1597 91),(R Z3235 u64 64),(R Z4142 u115 115),(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨Z186,(R u37 (R u1 Z1666 1) 37),(R Z3315 u124 124),Z186⟩,⟨(R u7 Z713 7),Z2060,Z3776,(R u7 Z713 7)⟩,⟨(R Z1126 u85 85),Z2411,(R Z3955 u115 115),(R Z1126 u85 85)⟩,⟨Z1437,Z2859,(R Z4074 u115 115),Z1437⟩⟩,⟨⟨(R u71 Z332 71),Z1831,Z3386,(R u71 Z332 71)⟩,⟨Z770,(R u60 (R u44 Z2235 44) 60),Z3835,Z770⟩,⟨Z1191,(R Z2486 u108 108),Z3976,Z1191⟩,⟨(R u90 Z1539 90),(R u60 (R u57 Z3001 57) 60),(R Z4108 u114 114),(R u90 Z1539 90)⟩⟩,⟨⟨(R u90 Z478 90),(R u37 Z1906 37),Z3528,(R u90 Z478 90)⟩,⟨Z800,Z2333,Z3879,Z800⟩,⟨Z1220,Z2754,Z3998,Z1220⟩,⟨Z1581,Z3199,Z4129,Z1581⟩⟩,⟨⟨(R Z596 u108 108),(R u37 (R u7 Z1973 7) 37),Z3663,(R Z596 u108 108)⟩,⟨(R (R Z996 u28 28) u52 52),Z2366,Z3931,(R (R Z996 u28 28) u52 52)⟩,⟨(R u91 Z1373 91),Z2794,Z4053,(R u91 Z1373 91)⟩,⟨Z1614,(R (R Z3259 u123 123) u125 125),(R Z4147 u114 114),Z1614⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
