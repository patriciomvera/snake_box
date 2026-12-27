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
private def s2101848 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 7449976939) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 123705863938193) (lf 3178789) (lf 123705863938193) (lf 123705863938193)) (node (lf 104466222637210) (lf 131954818023496) (lf 104466222637210) (lf 104466222637210)) (lf 132506252353681)) (node (node (lf 14027071633) (lf 110620845065368920025317422) (lf 14027071633) (lf 14027071633)) (node (lf 101166882300040) (lf 3293515) (lf 101166882300040) (lf 101166882300040)) (node (lf 69823350956091) (lf 16107044966) (lf 69823350956091) (lf 69823350956091)) (lf 598041)) (node (node (lf 2214797333) (lf 140754468831452) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783081) (lf 3539325) (lf 106114751783081) (lf 106114751783081)) (lf 175926222913568) (lf 139103322218709)) (node (node (lf 103914654638235) (lf 3195139) (lf 103914654638235) (lf 103914654638235)) (node (lf 12617949332) (lf 11543543852) (lf 12617949332) (lf 12617949332)) (lf 1794253) (lf 1153045214564942032))) (node (node (node (lf 110511187435657) (lf 68726792478765) (lf 110511187435657) (lf 110511187435657)) (node (lf 123708011454617) (lf 3391797) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399599773) (lf 1695846) (lf 103916399599773) (lf 103916399599773)) (lf 14765695124)) (node (node (lf 29138736029701) (lf 132507192107217) (lf 29138736029701) (lf 29138736029701)) (node (lf 1062952877965025420) (lf 3318163) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 12953575611) (lf 14832853147)) (node (node (lf 101715631349909) (lf 1720444884832075870) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030833297) (lf 819207) (lf 132503030833297) (lf 132503030833297)) (lf 9445602264933327044768) (lf 121510330736797)) (node (node (lf 14966595743) (lf 3449251) (lf 14966595743) (lf 14966595743)) (node (lf 1507478) (lf 117660227125306) (lf 1507478) (lf 1507478)) (lf 15906480325) (lf 1153045214430625952))) (node (node (node (lf 253969) (lf 68726792233005) (lf 253969) (lf 253969)) (node (lf 29140078338053) (lf 3350935) (lf 29140078338053) (lf 29140078338053)) (node (lf 139101174472861) (lf 14362116182) (lf 139101174472861) (lf 139101174472861)) (lf 14899929238)) (node (node (lf 117110136348821) (lf 203417839091762) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 3359091) (lf 1450033) (lf 1450033)) (lf 12819325103) (lf 68725718605853)) (node (node (lf 102815008792731) (lf 140754603065534) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959857203) (lf 117657945423896) (lf 3959857203) (lf 3959857203)) (lf 117111747322053) (lf 105784551419033653416149022)) (node (node (lf 35736342749209) (lf 3244303) (lf 35736342749209) (lf 35736342749209)) (node (lf 12416622745) (lf 12885721152) (lf 12416622745) (lf 12416622745)) (lf 1712335) (lf 843877))) (node (node (node (lf 113261375897744) (lf 132507057627309) (lf 113261375897744) (lf 113261375897744)) (node (lf 1384489) (lf 3522881) (lf 1384489) (lf 1384489)) (node (lf 139100905906333) (lf 835684) (lf 139100905906333) (lf 139100905906333)) (lf 712729)) (node (node (lf 10671562903) (lf 8389615675) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446957) (lf 3375485) (lf 62126769446957) (lf 62126769446957)) (lf 17114325151) (lf 139103053766869)) (node (node (lf 119857371906203) (lf 141304358772929) (lf 119857371906203) (lf 119857371906203)) (node (lf 169328347856916) (lf 10469818396) (lf 169328347856916) (lf 169328347856916)) (lf 110514274869385) (lf 140202833862871)) (node (node (lf 123705863954589) (lf 3195163) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288604825) (lf 116561655005256) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353741) (lf 827465)))) (node (node (node (node (lf 188423) (lf 7315742763) (lf 188423) (lf 188423)) (node (lf 123708011454621) (lf 3178801) (lf 123708011454621) (lf 123708011454621)) (node (lf 12617998490) (lf 819279) (lf 12617998490) (lf 12617998490)) (lf 1744981)) (node (node (lf 1220629) (lf 140203907735727) (lf 1220629) (lf 1220629)) (node (lf 101166882300040) (lf 3342667) (lf 101166882300040) (lf 101166882300040)) (node (lf 69823350956079) (lf 16912449638) (lf 69823350956079) (lf 69823350956079)) (lf 6376104027)) (node (node (lf 10330320810210796666888) (lf 140754468831420) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030849705) (lf 3359103) (lf 132503030849705) (lf 132503030849705)) (lf 106115691421873) (lf 123709890928797)) (node (node (lf 103914654638229) (lf 3227907) (lf 103914654638229) (lf 103914654638229)) (node (lf 12752191638) (lf 11543560236) (lf 12752191638) (lf 12752191638)) (lf 14631420108) (lf 1013431976714698912))) (node (node (node (lf 110512261177481) (lf 68727060930605) (lf 110512261177481) (lf 110512261177481)) (node (lf 123708011454609) (lf 3424565) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100906021037) (lf 117661971955796) (lf 139100906021037) (lf 139100906021037)) (lf 120960574849172)) (node (node (lf 99516339658901) (lf 1085498367919390896) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 3424613) (lf 4228259887) (lf 4228259887)) (lf 12953575599) (lf 14967070875)) (node (node (lf 828750302635278472) (lf 1720444884832075838) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751733905) (lf 835591) (lf 106114751733905) (lf 106114751733905)) (lf 9445602263833815416992) (lf 139103053717661)) (node (node (lf 14966579355) (lf 3547567) (lf 14966579355) (lf 14966579355)) (node (lf 12752191638) (lf 12483067962) (lf 12752191638) (lf 12752191638)) (lf 15906611405) (lf 7315693605))) (node (node (node (lf 9961593105864873607174) (lf 110016382146554406048989228) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 55528894341157) (lf 3375425) (lf 55528894341157) (lf 55528894341157)) (node (lf 103915996946589) (lf 14362132566) (lf 103915996946589) (lf 103915996946589)) (lf 712789)) (node (node (lf 98966516727957) (lf 8523849851) (lf 98966516727957) (lf 98966516727957)) (node (lf 35737416622125) (lf 3449251) (lf 35737416622125) (lf 35737416622125)) (lf 12819325087) (lf 105180088500219139439820828)) (node (node (lf 120409073885339) (lf 140754602934462) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187603) (lf 10201366552) (lf 3557187603) (lf 3557187603)) (lf 13691846853) (lf 123710025195735)) (node (node (lf 35736342732825) (lf 3211543) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526441) (lf 12885737536) (lf 12953526441) (lf 12953526441)) (lf 1695943) (lf 925799))) (node (node (node (lf 1187857) (lf 139104127393965) (lf 1187857) (lf 1187857)) (node (lf 101166882300040) (lf 3195211) (lf 101166882300040) (lf 101166882300040)) (node (lf 7084401006900703232156) (lf 16107044964) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 696393)) (node (node (lf 14429659287) (lf 8523833403) (lf 14429659287) (lf 14429659287)) (node (lf 91882494582086001678942224) (lf 3391869) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1581121) (lf 121510733455517)) (node (node (lf 1286173) (lf 141304224686305) (lf 1286173) (lf 1286173)) (node (lf 169328347742228) (lf 11275108392) (lf 169328347742228) (lf 169328347742228)) (lf 114912455598217) (lf 123710025162911)) (node (node (lf 106113677910169) (lf 3326235) (lf 106113677910169) (lf 106113677910169)) (node (lf 864792845361676440) (lf 117661166649416) (lf 864792845361676440) (lf 864792845361676440)) (lf 132506252353737) (lf 827433)))) (node (node (node (node (lf 1122313) (lf 1941613) (lf 1122313) (lf 1122313)) (node (lf 106113677861009) (lf 3211569) (lf 106113677861009) (lf 106113677861009)) (node (lf 12752216218) (lf 1695844) (lf 12752216218) (lf 12752216218)) (lf 14765695172)) (node (node (lf 29138736029715) (lf 139654017433774) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 3277149) (lf 1417261) (lf 1417261)) (node (lf 69823350956063) (lf 17046683750) (lf 69823350956063) (lf 69823350956063)) (lf 6376087579)) (node (node (lf 88520954929301) (lf 140754468700348) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318390276241) (lf 3383707) (lf 97318390276241) (lf 97318390276241)) (lf 141300197744817) (lf 139103322218701)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (node (lf 1556664) (lf 12080414772) (lf 1556664) (lf 1556664)) (lf 7315628109) (lf 1153045214564941984))) (node (node (node (lf 110512261243017) (lf 68726792429645) (lf 110512261243017) (lf 110512261243017)) (node (lf 7084274890716363292816) (lf 3522869) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021021) (lf 14227898452) (lf 139100906021021) (lf 139100906021021)) (lf 1761367)) (node (node (lf 117108525703317) (lf 1153054011731607728) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 3309933) (lf 7449468971) (lf 7449468971)) (lf 12953575583) (lf 122060556427418)) (node (node (lf 10404368998033204142098) (lf 1720444884831944766) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607913) (lf 105563317338136) (lf 132504104607913) (lf 132504104607913)) (lf 680003) (lf 139103053652125)) (node (node (lf 12819095703) (lf 3162383) (lf 12819095703) (lf 12819095703)) (node (lf 12953526453) (lf 12483084346) (lf 12953526453) (lf 12953526453)) (lf 778319) (lf 1603340847750348836))) (node (node (node (lf 1433745) (lf 139104396091597) (lf 1433745) (lf 1433745)) (node (lf 55528894275589) (lf 3408193) (lf 55528894275589) (lf 55528894275589)) (node (lf 139100905971885) (lf 15033204832) (lf 139100905971885) (lf 139100905971885)) (lf 794711)) (node (node (lf 1237015) (lf 8389615723) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 3187075) (lf 35737416605737) (lf 35737416605737)) (lf 140200551866543) (lf 123709890978005)) (node (node (lf 120409073901723) (lf 141304359002337) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 10201382936) (lf 1482805) (lf 1482805)) (lf 13826064583) (lf 140202833862875)) (node (node (lf 35736342700049) (lf 3424537) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953526425) (lf 819267) (lf 12953526425) (lf 12953526425)) (lf 1827023) (lf 843817))) (node (node (node (lf 3288473613) (lf 131957301805228) (lf 3288473613) (lf 3288473613)) (node (lf 12349472937) (lf 3244363) (lf 12349472937) (lf 12349472937)) (node (lf 1564735) (lf 16912449636) (lf 1564735) (lf 1564735)) (lf 696345)) (node (node (lf 14429708439) (lf 208915598884972) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 3416479) (lf 97318524526761) (lf 97318524526761)) (lf 175926223028272) (lf 139103053766813)) (node (node (lf 10477894764999764770828) (lf 141303419248833) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 103916265447573) (lf 11275124776) (lf 103916265447573) (lf 103916265447573)) (lf 114362699792520) (lf 140202833862815)) (node (node (lf 123705863954585) (lf 3522845) (lf 123705863954585) (lf 123705863954585)) (node (lf 11585104751532957909034) (lf 13422592072) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 123709085524113) (lf 925769)))) (node (node (node (node (lf 92919001391241) (lf 68726792478821) (lf 92919001391241) (lf 92919001391241)) (node (lf 123705863905425) (lf 3375413) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100906021045) (lf 835663) (lf 139100906021045) (lf 139100906021045)) (lf 120960574849172)) (node (node (lf 29139004497941) (lf 1974385) (lf 29139004497941) (lf 29139004497941)) (node (lf 103365905588364) (lf 3211615) (lf 103365905588364) (lf 103365905588364)) (lf 69823216705583) (lf 14967087323)) (node (node (lf 88520954929289) (lf 139104060407996) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 3539327) (lf 132503030833321) (lf 132503030833321)) (lf 9445602264933595545760) (lf 139103053717709)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (node (lf 12752191638) (lf 12080431156) (lf 12752191638) (lf 12752191638)) (lf 14832738501) (lf 1153045214564843680))) (node (node (node (lf 112711552966797) (lf 68726792429613) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140078370853) (lf 3359035) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472885) (lf 14227914836) (lf 139101174472885) (lf 139101174472885)) (lf 14899929286)) (node (node (lf 117110136316053) (lf 1153054011597390000) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 3211631) (lf 7449600047) (lf 7449600047)) (lf 17114341567) (lf 1810525)) (node (node (lf 10404369013426501148690) (lf 140754603065566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 132503030800529) (lf 109961363914776) (lf 132503030800529) (lf 132503030800529)) (lf 1613893) (lf 1826911)) (node (node (lf 1318945) (lf 3211535) (lf 1318945) (lf 1318945)) (node (lf 12416622761) (lf 117660629778496) (lf 12416622761) (lf 12416622761)) (lf 909391) (lf 7584145509))) (node (node (node (lf 1433759) (lf 139104396091565) (lf 1433759) (lf 1433759)) (node (lf 10773348923201055662084) (lf 3440961) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 139100905971869) (lf 15033221216) (lf 139100905971869) (lf 139100905971869)) (lf 712777)) (node (node (lf 10256777031044682629126) (lf 8389615707) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35737416605713) (lf 3219847) (lf 35737416605713) (lf 35737416605713)) (lf 140200551866527) (lf 139103322218715)) (node (node (lf 102265185861787) (lf 141304358904033) (lf 102265185861787) (lf 102265185861787)) (node (lf 169328347856932) (lf 10469802012) (lf 169328347856932) (lf 169328347856932)) (lf 14362984647) (lf 123710025195679)) (node (node (lf 87046200935750735069642768) (lf 3522841) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12416524441) (lf 835651) (lf 12416524441) (lf 12416524441)) (lf 1958095) (lf 925797))) (node (node (node (lf 3288473609) (lf 1957999) (lf 3288473609) (lf 3288473609)) (node (lf 12349415560) (lf 3260747) (lf 12349415560) (lf 12349415560)) (node (lf 35738356244511) (lf 17046683748) (lf 35738356244511) (lf 35738356244511)) (lf 794649)) (node (node (lf 1253401) (lf 208915598884956) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 3441021) (lf 132503030849709) (lf 132503030849709)) (lf 175926223028256) (lf 123709890928845)) (node (node (lf 10478164982626875768844) (lf 3162371) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12349513876) (lf 131952670539816) (lf 12349513876) (lf 12349513876)) (lf 12175328519692063703106) (lf 9371950412022486253726)) (node (node (lf 123708011454623) (lf 3178785) (lf 123708011454623) (lf 123708011454623)) (node (lf 11585104751532957909018) (lf 13422608456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 132505178546321) (lf 925737)))))
set_option maxRecDepth 65536 in
private def p2101848 : Prog := (q (q (q (q (q (q (q (q (w 0xc9e0fb81f10641 0xca618c81f30635 0x88c128432b864e 0x20403c801884a3) (w 0x9b415a828280f3 0xa2615e82888507 0xa62134c2690515 0x34406b428b84d6)) (q (w 0x413282628533 0x996159829684c7 0x37a196c0f101bd 0xaea197c0f1005e) (w 0xaf614a82bb857a 0xcc60da81bf02c5 0xafa199c0d101b1 0x22c00c433584d2))) (q (q (w 0x24c06b407f80fe 0x8c615882308117 0xbea146c26b0519 0xb1416142b18332) (w 0xcde15e81408587 0x57c13782b70535 0x1ac02c426f8026 0xaae15982aa8673)) (q (w 0xa52159c17b02b9 0xadc13c433b8512 0x62027c04f04e6 0x9ac13e42798182) (w 0xcf609580e284fb 0x8fa19fc0f701d1 0x83c11e43418472 0x59c12043438466)))) (q (q (q (w 0x1a4046416782d2 0x8aa034c1e103d2 0x72c0c44345840a 0x72c0888244868f) (w 0x45e08b82448223 0xd1a05ec0bd0031 0x4dc00c4347805a 0x14c0814135826a)) (q (w 0x40e14d815e80a7 0x40204fc0ef013d 0x8b2028c0510266 0x8f2080c2230186) (w 0x8cc11e4133866a 0xb640f882d6826f 0x30e06180188447 0x162087c10f0489))) (q (q (w 0xaf409e40598352 0xb5e01d80e88353 0xa7a132c26504e9 0x99e152815f04ce) (w 0x39a023c0470135 0x1cc09f40e78076 0xa7614e815e84eb 0x4fa14fc11d0291)) (q (w 0x9ac13b42a5852a 0x9de141801284d7 0x57a141c12b01c9 0x3cc19e42a38546) (w 0xad412f8000866b 0xcf6119824c84bf 0x522005c00b0141 0xe40754349819a))))) (q (q (q (q (w 0x5dc0b8822c81d7 0xd3601d81908697 0x63a065c0cb04f1 0x64c188427983b2) (w 0x4b40958018869f 0x7cc0fe82fe8257 0x8bc0b5816283fb 0xb540f882d286a3)) (q (w 0xd56119823e86a7 0x5c60ba817103cd 0x4c13682b504fd 0x9fe07b80e484db) (w 0x88414d82b7055d 0x2fc00c422182be 0xb1411840bf8192 0x8c60bd81e08193))) (q (q (w 0x4c4072429b83b2 0xa3e162828e855f 0x7fe0fd81ff0635 0x522000c2610001) (w 0x6212cc12f04b2 0x5dc112426182fa 0x5d60ba81de82ef 0x742001c003006d)) (q (w 0x5bc110403782da 0x77e1a5835083a3 0x57a009c2710025 0xadc000415f8542) (w 0x40e15b81028003 0x9ea0afc2a902bd 0x5cc0aa42218522 0x55e0b9815682ab)))) (q (q (q (w 0xa0414e820d012d 0x98a04bc25f04c6 0x684168417381a6 0xac41674225832e) (w 0x1ac0c84225844a 0x31405e406b807a 0x31605a813c817b 0x97e09181250025)) (q (w 0xccc090833b027d 0x9ee090824c84e3 0x922064c14d0191 0xda0a6c16f02da) (w 0x47c09f4037854e 0x484062411f80e2 0x5b60fd8318818b 0x1d4009416f83ea))) (q (q (w 0xa46038813e8503 0xbe20d9c2670365 0x95c18f42678342 0xab2150c31b062a) (w 0xcca0afc21302be 0xc0c0af40418082 0x84e0fa831882bf 0x80c02682210545)) (q (w 0x362026c0fd01fe 0x7741304203804e 0x612110c1e503d2 0x33c061426182a6) (w 0x33e0b381528187 0x45610b81150485 0x62a067c0cf0309 0x494137414f829e)))))) (q (q (q (q (q (w 0xa40b941538246 0x8fa014c0db01ae 0x82411e4167846e 0x7c4176418b846a) (w 0x90e10b811a846f 0x8f20b3c1b102cd 0x39211ac235040e 0x82c09b426f8252)) (q (w 0x8b60bb822c8417 0x1b6074806d01c9 0x5d2083c1070489 0x3441014175834e) (w 0x80e079826e834f 0x1da0b8c1710441 0x2bc124407784da 0x42402940af849a))) (q (q (w 0xb7c0f782dc80a7 0x58a0f7c1ff05b6 0x29a007c053001e 0x14c0b140a7817a) (w 0x14405381ee80a7 0x2a2053c109001e 0x14405380bf0432 0x3e084800f00a6)) (q (w 0x14609e82bd0685 0x14e18281f10611 0xd52053c121027d 0x46412340a9835e) (w 0x42607980e4817f 0x91a016c02d0311 0xbc0c441ef8216 0x53e0a781ec83ff)))) (q (q (q (w 0x1e2007c053001d 0x14c00c407980a6 0x1fe029807e8033 0x4aa09ac0530269) (w 0x14c0b1412b80a6 0x2f602980bc82c7 0xcc2061c0530185 0x14c06541ed80a6)) (q (w 0x32e0e3816280a7 0x5c2067c1b9019d 0x18c019407980f2 0xc6c0fc830080c7) (w 0x83c099417183fa 0x674133408b8116 0x77e0da81de8267 0x73610d81cd048d))) (q (q (w 0x1ee042807b0031 0x312042c0f705ad 0x23e04782990676 0x2be05781d10491) (w 0x502062c23705d5 0x8ec13d40b5816a 0x28606180a083a3 0xb6a0fec1f10629)) (q (w 0x2fa0fac1f503e2 0x7d40b640bf8396 0x72e0fa816d85ba 0xc420fac1950625) (w 0x72c0428219832a 0x8de04281ca8443 0x88411b81f103e9 0xc4c0f8831083eb))))) (q (q (q (q (w 0x7f60fe83168443 0xe619f80390141 0x91a050c1b90195 0x9dc05d40cb8436) (w 0x99e10f822a846f 0x272136c21f0689 0x9be036809d8186 0x6201cc00d0071)) (q (w 0xa0213bc0c30016 0x81409b427b80e2 0x2e40d4820a8503 0xa6607780de8353) (w 0xc62151c0d301b1 0x7ce0f982a783ee 0x13208cc1190399 0x3dc01c404d82ca))) (q (q (w 0x12402280e2839b 0xce0198188808b 0x8d40b380d3012d 0xa2415d80d9026e) (w 0xa2024c0950126 0x2dc1608013051a 0x9402640978686 0x4dc1a08065034a)) (q (w 0xaec07f833d0666 0xa5414782c30512 0x34409082330526 0x1cc0138270809b) (w 0xa4c064804c80cb 0x13603280d10466 0xa340a0802904f5 0x24c16080970516)))) (q (q (q (w 0x32609181250686 0x2cc04b828b0521 0xd0c04980510582 0x62c0b281b280a3) (w 0x8da04bc13706aa 0x1a2069c1250246 0x5440b1406983be 0x14207fc18501c7)) (q (w 0x7e417f40518192 0x2ba0a8c1f10193 0xde0a68103006e 0xb6a057c1f1061d) (w 0x7340a8414d8426 0x7c40fd832b05ba 0xe417e415186a6 0x84c16d80f70336))) (q (q (w 0xd4c0a881f30636 0xc2c0cb82f88073 0x2be057830c82a3 0x7ac09b40398072) (w 0x6ce1338248834b 0xb1c09b826d0495 0xbea0e6c2330582 0x2720efc1930336)) (q (w 0x6ac19c409d81de 0x46608c81628357 0x9420fcc2570535 0x98a09ac019026a) (w 0x40403c41fb812a 0x364012826280f3 0x70c03c410182e6 0x664185407982f6))))))) (q (q (q (q (q (q (w 0x7b40fc815482e7 0x24401441ed84f2 0x66417440298202 0x5860b0821c8203) (w 0x49c07e80ad0495 0xae40d280d6815b 0x8c0a740d7850e 0x66416640fd81b6)) (q (w 0x14c14f412785de 0x79c0e781db049a 0x6960958148829f 0xbb2012c0250545) (w 0x74c0714213801e 0xb52071c25b0462 0x8c6187821d833a 0x60e0c1819d0071))) (q (q (w 0xc4a11ac1990625 0xbfa125c1990322 0x9bc193424d8342 0x9460b680ef0632) (w 0x14a06fc0ed01bd 0x3b60a58147025a 0xc4c16a808502d9 0x8b2096c195033e)) (q (w 0xc820a3c17f002a 0x3c16c414b83e6 0xc5c12e814a82ff 0xabc03f422d825a) (w 0x344176812d062e 0x52a133c25105ce 0x4a41338149019a 0x94417380d105da)))) (q (q (q (w 0x1fc1a4414b845a 0xc5c09482af0656 0x53a094c22d025a 0x4ac192817d0476) (w 0x4b418b814904b2 0xf40ed824a8293 0x664189812d062e 0xa0c03f414f85aa)) (q (w 0xbb40a780530292 0x8b409683170252 0x66418981a105fe 0x38c0c2407f85aa) (w 0x4b418b81c10656 0x66418981a105fe 0xb0c03f40e385aa 0xb9c0a580d9050e))) (q (q (w 0x14c051407f84a2 0xc4c17f815b03b6 0x6840c381e903ca 0xb5409683170332) (w 0x20c0e1822d0462 0x1fc011802705b2 0xb9c16a812d062e 0x8c203fc23104a2)) (q (w 0xb0c05640d981c6 0x35c03a8237051e 0x47c053813d03ee 0xb2c02681210632) (w 0xb9c06882d5060e 0x8d2026c23904a2 0xc9416a80a783da 0x8c40968317009a))))) (q (q (q (q (w 0x1fc17980d90646 0xc62056c32b0132 0x34411c80ad0116 0x364191825105ce) (w 0x9c0e182d88117 0x4b418b80db01fa 0x2b612882e705aa 0x4fc02180670005)) (q (w 0x5fc012802700e6 0x9cc06380a3000a 0x254049800105c6 0xaac0128199015a) (w 0xafc145828d04d6 0xbdc165823d0582 0x944173823105aa 0x1fc17980d90646))) (q (q (w 0x36a000c08b05da 0xc92033c02703d6 0x2ec0fc8011006e 0x66417f82850626) (w 0x68405581af0206 0x4fc0a0823f02ce 0x9a41618297057e 0xb640398067050e)) (q (w 0x83c10382e3001e 0xc1c17b8001041a 0x4b418b809905aa 0x364191825105ce) (w 0x22c176807f05e6 0x29c19240018642 0xc5c16a80010466 0x3641918231025a)))) (q (q (q (w 0x5b40f983190642 0x4079816c8003 0x95c03c80c88023 0xbdc1658051064a) (w 0xb540968317060e 0x407d821d061e 0x944173801105e6 0x93201bc2a70642)) (q (w 0x134192825700f2 0xc3c16a812d062e 0x407d8099043a 0xc84128801105e6) (w 0xb8c1098037054e 0x1a201bc319006e 0xbfc061817b028e 0x3ec0f681a1029e))) (q (q (w 0xc5c15383210002 0xdc0cc8313025a 0xc3c12882d50022 0x6ac0f1404d843a) (w 0x64098810500b2 0x97c1524059811a 0x9406d81fb0092 0x502024c073004e)) (q (w 0xa3414b81cd01a6 0x16400d804904d2 0x53c17f80c302f6 0x9c402882ed0342) (w 0xc640268257064a 0xdc16c802700e6 0xbdc16582a70642 0xb540968317060e)))))) (q (q (q (q (q (w 0x3ec04c82f305ce 0x612880010022 0x600080d90645 0x2140ab82b30655) (w 0x4b418b816d001a 0x618c80c90002 0x46029814301d5 0xde0b4816b0309)) (q (w 0x3e40a280eb00a5 0x1360f880008093 0x3e403d80470669 0x14605080fe808f) (w 0x600081f10605 0x7f202cc08303f9 0x96c0fe406784aa 0x1e60e081fc80d3))) (q (q (w 0x7f203fc25d03f9 0x70c0fe40818102 0x22e12b81fc8107 0x7f2049c1c503f9) (w 0x5e40fe4095837e 0x2860ec81fc8133 0x7f2051c1d503f9 0x7740fe40a783ae)) (q (w 0x2ee0ed81fc815b 0x7f2064c17b03f9 0x2240fe40d18302 0x34e0da81fc8113) (w 0x7f206bc1b703f9 0x1f40fe40d983a6 0x21e04381fc80fb 0x7f2071c1e903f9)))) (q (q (q (w 0x7940fe40eb83c2 0x3ee0f181fc81f3 0x3b207ec1e703f9 0x35c0b140ed81e6) (w 0x22407140938126 0x40e03c824481e7 0x3aa082c0c9045d 0x58a010c0f90042)) (q (w 0x47e04a80d381a6 0x34c04c809501d5 0x4ac029800a812b 0x2e07780e500da) (w 0xa72009c0010025 0x412f40538002 0x1de00080768133 0x54a069c001046d))) (q (q (w 0x404b41298002 0x3ac06c80508003 0x2409580e680a3 0xec07a80890096) (w 0x594100815e8013 0x12e064815c8077 0x94a04bc0d901d5 0x45a056c139015a)) (q (w 0x1e412040e7837a 0x45e034824081eb 0x38a096c04d063d 0x30403d41398192) (w 0x2dc059801280f7 0x46e052811a8183 0x66043807d0031 0x69203ec0a502c1))))) (q (q (q (q (w 0x3dc04d8047000e 0x1c095827e810f 0x1e07b80490136 0x21a023c07b008d) (w 0x11c07680f70022 0x2141104007800e 0x12a023c1950023 0x134170400d801a)) (q (w 0x360ab800c8093 0x8aa025c1970021 0x1fc082407b8192 0x21e03c8032810b) (w 0x142052c1a70189 0x22c07540518192 0x67416940ed8192 0x3ce06480f281ef))) (q (q (w 0x93a007c00f0091 0x58c05180690452 0x58c05180eb042a 0x24c0348117042a) (w 0x41606c80f88147 0x122049c0930481 0x1e40284115822a 0xc3417e831100d2)) (q (w 0x122028c31b063a 0x31c02440798226 0x42e0858048818f 0x122089c2170091) (w 0x2fc02441178436 0x4ae0f78048817f 0x12208cc1190091 0x32c02440bd817a)))) (q (q (q (w 0x32e07b830c8093 0x4a033c06701e9 0x88a009c0770052 0x20c111405980b2) (w 0x3de06b810480ef 0x3f6071817501f9 0x3d2016c0830059 0x3d603481030486)) (q (w 0x88a082c04d05b5 0x60c18640318062 0x85403480928287 0x7fc01c409382c6) (w 0x51604980d706a6 0x4020a3c03f0449 0x2d414982c303a2 0x5413b8105024e))) (q (q (w 0x73c05380dd011a 0x4e403780eb0312 0x28c09681470192 0x9140738107022a) (w 0xfc034809301ae 0x6740574015828a 0x15a00ac145002a 0x3640d6806b020e)) (q (w 0x24c06b80e7002a 0x84046401580d2 0x44c08d805501f2 0x540348241048a) (w 0x24c06b80d9035a 0x1841224021807e 0x3640d6806901f2 0x86010809301ae)))))))) (q (q (q (q (q (q (w 0x364010834d06a5 0x33c01c40218126 0x35c07580c900ab 0x11202bc0690126) (w 0xe407a81890262 0x15406480fd0032 0x54051806901ae 0x15c05383530042)) (q (w 0xd1c01c40198126 0x5ca00cc3530032 0x640108039833a 0x62403181388043) (w 0xfc0108103019e 0x24c06b80150032 0x444019401580d2 0x24c06b8015021e))) (q (q (w 0x3cc067401980d2 0x1a404980d70032 0x77c0a84019802a 0x1160cb83108043) (w 0x22407980f70041 0x24c06b80150032 0xe41a9402180d2 0x32404b80190042)) (q (w 0xe604980d700d2 0x64010813306a5 0x20407140198072 0x13417e402181a2) (w 0x1560dd82228073 0x4a016c02d0445 0xafc1404057851a 0x18e00382d280c3)))) (q (q (q (w 0xcaa034c0a10259 0x68c02940198032 0xaec19e8029047e 0xa4c14a82c30512) (w 0x1ae10482110466 0x302036c06d0179 0x3c175406f84c6 0x58c0e38048801f)) (q (w 0x19406240498216 0x88c0cf8067025a 0x58c08b835300cf 0x19a024c1190092) (w 0xcaa033c0bf0256 0x6e41a980670226 0x25407640498092 0xcac033c0a10116))) (q (q (w 0x66401c804d0622 0xa2c0e640818342 0x6c40274089827e 0x10c02f805d0006) (w 0xa34135827d004a 0x23407d4003804e 0x9240bb81cf002e 0x2a4102803b0456)) (q (w 0xb1c09b816706aa 0x7400f80030582 0x4ec05580d30036 0x194119805b007e) (w 0x1cc044812502de 0xfc0244003825a 0xca200bc19d015e 0xcda00dc0af00ce))))) (q (q (q (q (w 0x1ba00ec20b0172 0x36c01281250122 0xa2c146813f0282 0x50405b8128803f) (w 0xa41348297027e 0x59c1aa816500a6 0x7c16081370316 0xe4188801b025a)) (q (w 0xc740cf81a10332 0xb240398027033a 0x21a00fc04d05ea 0x16c01f80d5033e) (w 0x7e0ce80af003e 0x674057819f0101 0xaec0548032804b 0x31c0018141052a))) (q (q (w 0xfc06a831b0192 0x674057807300b6 0x5c18e816f05b6 0x7cc16482f5025a) (w 0x6840cf81990072 0xe026801f004a 0x734044828d0081 0x4840d080390192)) (q (w 0x31c007801f825a 0x5bc0f982db0636 0xc1118017063a 0x2bc040804d033e) (w 0x6a007c19f033a 0x68417e819f033a 0x64200bc1990622 0x142012c03d0176)))) (q (q (q (w 0x68411380c3003e 0x4b4012808f05b6 0x664188819d002e 0x7e195800f033e) (w 0xdc03e80ff04c1 0x20c175810d048e 0xb0403a8056804f 0x82c00e8123024a)) (q (w 0x6c09640338352 0x9c18e81710066 0x88c0ce80af0622 0x7c17a82c90006) (w 0x6e0cc800f0636 0xa8405680210269 0x1d404c8021825a 0x2bc04182c90282))) (q (q (w 0x6ca013c227033a 0x940d182050186 0x409b83550466 0xc4409682db0192) (w 0x66400b816f05fa 0xb0c15d80338342 0xc0ce8293052a 0x5418e82f5001e)) (q (w 0xca01bc13b0036 0xa1c13482c3057e 0x67401b80270052 0xb2400780030446) (w 0xc7400f82eb05ea 0x9e09d801b002a 0x5c096806b026d 0x9c09e82950576)))))) (q (q (q (q (q (w 0xc7417a82c9001e 0x9e09d801b002a 0xbf409680c90399 0xa2c00bc1a1002e) (w 0x4ec00d8015063a 0x5a019c0270162 0x4fc0388013051a 0xbd416480030066)) (q (w 0x4ec00d8015063a 0x9c05980b70162 0x87c03d4013801e 0x8140d0824905fa) (w 0x409b83550346 0xa1c13482c3057e 0x67404c82330052 0xc7417a82c90006))) (q (q (w 0x2c409d801b002a 0x4c0078027016e 0xbac00d82270042 0x6740578083003e) (w 0x1340cf80030446 0xe0d080388003 0x4b2007c0cd0109 0x7241114013825e)) (q (w 0x5e0158222802b 0x18a00dc0790445 0x1a40c7401f833e 0x9e026831c8043) (w 0x640fa819f06a5 0x32a013c0270033 0x38400bc0170062 0x99413a401b8036)))) (q (q (q (w 0x39401a811d0086 0x1b404d800501d2 0x8c01782d300e6 0x5340a180ef0532) (w 0x5c19640058036 0x8e0cc83108037 0x6c06580170311 0x15400a8162802f)) (q (w 0x5600d80cb002e 0xb4c07882d70431 0x6e08f8017833e 0x7418d80250139) (w 0x14013801500e6 0x16011819f029a 0x6c00281ff05a5 0x6140ac809e800b))) (q (q (w 0x6640cf83110042 0xb4c002801b0006 0x2ba002c14d065e 0xc4200ac0050326) (w 0x32c078801505ae 0x2c16d4005800a 0x14178800302de 0x1406f82f08017)) (q (w 0xbf4004834e802b 0x54017830d0336 0x14178800b05a6 0xb40a14005802e) (w 0xb4a004c00105a6 0xbc4005c001008e 0xbc200ac00505ca 0x2600282e50012))))) (q (q (q (w 0xca403f81390005 0xb4c0ce830d00ee 0x72c0048059000e 0x1400582e48013) (w 0xbc2005c0090396 0x72c004800b003e 0x55401080448013 0x12c169400b85fa)) (q (w 0x7cc006831a802f 0x41698011031a 0x53400282e5001b 0x4c084400b8016) (w 0x2e0a6800b05e2 0x5a001c00305a5 0xbf400282e50002 0x1c0014001829a))) (q (q (w 0x60a6800105e2 0x14172800d05e1 0x3a001c14d0002 0x294195826900c2) (w 0x400282e50012 0xb4c00c831d0016 0x80c0a68003000e 0x54000c14d0006)) (w 0x7c0004003829a 0x268003029a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2101848 : (runProg 5 (evenMask 217) (s2101848,get4 s2101848 0) p2101848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h60 h64 h81 h91 h105 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2101848 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u37 Z2703 37),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z799,Z3488,Z799,Z799⟩,⟨(R (R Z1496 u89 89) u125 125),Z4110,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2057⟩,⟨⟨(R u71 Z369 71),Z2829,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1021 u83 83) u116 116),Z3668,(R (R Z1021 u83 83) u116 116),(R (R Z1021 u83 83) u116 116)⟩,⟨Z1557,(R Z4158 u115 115),Z1557,Z1557⟩,(R u60 (R u44 Z2243 44) 60)⟩,⟨⟨(R u44 Z559 44),(R (R Z3205 u122 122) u125 125),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1213,Z3879,Z1213,Z1213⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2367⟩,⟨⟨Z681,Z3319,Z681,Z681⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R Z4011 u114 114),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,(R u101 Z1891 101),(R Z2482 u108 108)⟩⟩,⟨⟨⟨Z185,Z2762,Z185,Z185⟩,⟨Z803,Z3564,Z803,Z803⟩,⟨Z1534,(R Z4123 u115 115),Z1534,Z1534⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨Z454,Z2888,Z454,Z454⟩,⟨(R Z1126 u85 85),Z3756,(R Z1126 u85 85),(R Z1126 u85 85)⟩,(R u91 Z1580 91),(R u101 Z2311 101)⟩,⟨⟨Z584,(R (R Z3232 u59 59) u64 64),Z584,Z584⟩,⟨Z1224,(R Z3927 u114 114),Z1224,Z1224⟩,Z1657,Z2373⟩,⟨⟨(R u71 Z740 71),Z3333,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z4057,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,(R u101 Z1937 101),(R Z2487 u108 108)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z2773,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z881,Z3613,Z881,Z881⟩,⟨Z1542,(R Z4141 u114 114),Z1542,Z1542⟩,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨Z485,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z485,Z485⟩,⟨Z1182,Z3833,Z1182,Z1182⟩,(R u91 Z1590 91),Z2339⟩,⟨⟨Z628,(R (R Z3259 u123 123) u125 125),Z628,Z628⟩,⟨(R u57 Z1242 57),Z3952,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z1749,Z2404⟩,⟨⟨Z764,Z3385,Z764,Z764⟩,⟨(R u91 Z1423 91),(R Z4073 u114 114),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 (R u71 Z1988 71) 101),(R u60 (R u52 Z2649 52) 60)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2795,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z970,Z3619,Z970,Z970⟩,⟨Z1546,(R (R Z4153 u114 114) u115 115),Z1546,Z1546⟩,(R u60 (R u44 Z2233 44) 60)⟩,⟨⟨(R u91 Z525 91),(R u57 Z3112 57),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1197,Z3873,Z1197,Z1197⟩,(R u91 Z1598 91),Z2361⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3300,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z3975 u115 115),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z1848,Z2414⟩,⟨⟨Z788,Z3443,Z788,Z788⟩,⟨Z1437,Z4105,Z1437,Z1437⟩,Z2051,(R u60 (R u52 Z2661 52) 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z2710 37),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z800,Z3545,Z800,Z800⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R Z4120 u114 114),(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z1498 u85 85) u89 89) u125 125)⟩,Z2117⟩,⟨⟨Z440,Z2841,Z440,Z440⟩,⟨(R (R Z1022 u82 82) u116 116),Z3670,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,⟨Z1562,(R Z4160 u115 115),Z1562,Z1562⟩,(R u37 Z2278 37)⟩,⟨⟨(R Z567 u28 28),(R (R Z3206 u122 122) u125 125),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1215,Z3880,Z1215,Z1215⟩,Z1634,Z2368⟩,⟨⟨Z690,Z3321,Z690,Z690⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),(R Z4012 u115 115),(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2483 u108 108)⟩⟩,⟨⟨⟨Z186,Z2768,Z186,Z186⟩,⟨Z804,Z3566,Z804,Z804⟩,⟨Z1535,Z4132,Z1535,Z1535⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z478,(R Z2908 u116 116),Z478,Z478⟩,⟨(R u7 Z1137 7),Z3778,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u91 Z1584 91),(R u101 Z2317 101)⟩,⟨⟨(R Z597 u108 108),(R (R Z3233 u59 59) u64 64),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1225,(R Z3929 u115 115),Z1225,Z1225⟩,Z1658,Z2374⟩,⟨⟨(R u71 Z746 71),Z3339,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),(R Z4059 u114 114),(R (R u91 (R Z1392 u83 83) 91) u123 123),(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩,(R u101 Z1939 101),(R u52 Z2554 52)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z2776,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z882,Z3614,Z882,Z882⟩,⟨Z1543,(R Z4142 u115 115),Z1543,Z1543⟩,(R u60 (R u44 Z2226 44) 60)⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R u57 Z3106 57),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1184,Z3861,Z1184,Z1184⟩,(R u91 Z1591 91),Z2351⟩,⟨⟨Z635,(R (R Z3260 u123 123) u125 125),Z635,Z635⟩,⟨(R u57 Z1245 57),(R Z3954 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2409⟩,⟨⟨Z770,Z3424,Z770,Z770⟩,⟨(R u91 Z1425 91),(R Z4074 u115 115),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 (R u71 Z1997 71) 101),(R u60 (R u52 Z2652 52) 60)⟩⟩,⟨⟨⟨Z334,Z2799,Z334,Z334⟩,⟨(R (R Z1017 u82 82) u83 83),Z3663,(R (R Z1017 u82 82) u83 83),(R (R Z1017 u82 82) u83 83)⟩,⟨Z1547,(R Z4154 u114 114),Z1547,Z1547⟩,(R u60 (R u44 Z2237 44) 60)⟩,⟨⟨(R u91 Z529 91),(R u57 Z3118 57),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1205,Z3874,Z1205,Z1205⟩,Z1606,Z2362⟩,⟨⟨Z652,Z3304,Z652,Z652⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z3993 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z1857,Z2415⟩,⟨⟨Z790,Z3449,Z790,Z790⟩,⟨(R Z1446 u124 124),Z4106,(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2054,(R u60 (R u52 Z2662 52) 60)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2753,Z141,Z141⟩,⟨Z801,Z3546,Z801,Z801⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),(R Z4121 u114 114),(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R (R Z1499 u85 85) u89 89) u125 125)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨Z443,(R (R Z2858 u115 115) u117 117),Z443,Z443⟩,⟨Z1076,Z3746,Z1076,Z1076⟩,⟨Z1563,(R Z4161 u115 115),Z1563,Z1563⟩,(R u37 Z2291 37)⟩,⟨⟨Z573,(R (R Z3207 u122 122) u125 125),Z573,Z573⟩,⟨Z1220,Z3881,Z1220,Z1220⟩,Z1641,Z2369⟩,⟨⟨(R u7 Z720 7),Z3322,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R Z4028 u114 114),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,(R u37 Z1913 37),(R Z2484 u108 108)⟩⟩,⟨⟨⟨Z187,Z2770,Z187,Z187⟩,⟨Z805,Z3570,Z805,Z805⟩,⟨Z1536,(R Z4134 u114 114),Z1536,Z1536⟩,Z2170⟩,⟨⟨Z479,(R Z2910 u116 116),Z479,Z479⟩,⟨(R u7 Z1145 7),Z3816,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u91 Z1585 91),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z621 u5 5),(R (R Z3234 u59 59) u64 64),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1226,Z3945,Z1226,Z1226⟩,(R u37 (R u1 Z1677 1) 37),Z2375⟩,⟨⟨(R u71 Z748 71),Z3382,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1421 91),(R Z4060 u115 115),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u37 (R u7 Z1973 7) 37),(R (R Z2566 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z2793,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z884,Z3615,Z884,Z884⟩,⟨Z1544,(R Z4147 u114 114),Z1544,Z1544⟩,(R u60 (R u44 Z2229 44) 60)⟩,⟨⟨Z493,(R u57 Z3110 57),Z493,Z493⟩,⟨Z1193,Z3866,Z1193,Z1193⟩,Z1594,Z2356⟩,⟨⟨Z641,Z3293,Z641,Z641⟩,⟨Z1288,(R Z3955 u115 115),Z1288,Z1288⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2411⟩,⟨⟨Z775,Z3434,Z775,Z775⟩,⟨(R u91 Z1426 91),(R Z4091 u114 114),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 (R u71 Z1999 71) 101),(R u60 (R u52 Z2656 52) 60)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z2802 u114 114) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u116 116),Z3665,(R (R (R Z1018 u82 82) u83 83) u116 116),(R (R (R Z1018 u82 82) u83 83) u116 116)⟩,⟨Z1553,(R Z4156 u114 114),Z1553,Z1553⟩,(R u60 (R u44 Z2239 44) 60)⟩,⟨⟨(R u91 Z538 91),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1209,Z3875,Z1209,Z1209⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2365⟩,⟨⟨(R Z673 u30 30),Z3310,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1326,(R Z3994 u115 115),Z1326,Z1326⟩,(R (R Z1869 u108 108) u116 116),Z2418⟩,⟨⟨Z791,Z3458,Z791,Z791⟩,⟨(R Z1469 u30 30),(R Z4108 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2055,(R u60 (R u52 Z2664 52) 60)⟩⟩⟩,⟨⟨⟨⟨Z184,Z2758,Z184,Z184⟩,⟨Z802,Z3563,Z802,Z802⟩,⟨Z1533,(R Z4122 u115 115),Z1533,Z1533⟩,(R (R Z2165 u105 105) u108 108)⟩,⟨⟨Z452,Z2859,Z452,Z452⟩,⟨(R (R Z1123 u82 82) u85 85),Z3752,(R (R Z1123 u82 82) u85 85),(R (R Z1123 u82 82) u85 85)⟩,Z1568,(R u101 Z2304 101)⟩,⟨⟨Z577,(R (R Z3209 u122 122) u125 125),Z577,Z577⟩,⟨Z1221,Z3886,Z1221,Z1221⟩,Z1655,Z2372⟩,⟨⟨(R u7 Z722 7),Z3324,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z4029 u115 115),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,(R u101 Z1936 101),(R Z2486 u108 108)⟩⟩,⟨⟨⟨Z293,Z2771,Z293,Z293⟩,⟨Z875,Z3589,Z875,Z875⟩,⟨Z1539,(R Z4135 u115 115),Z1539,Z1539⟩,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨Z482,(R Z2911 u116 116),Z482,Z482⟩,⟨(R u7 Z1149 7),Z3820,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u91 Z1586 91),Z2329⟩,⟨⟨(R Z625 u5 5),(R (R Z3258 u123 123) u125 125),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1227,Z3948,Z1227,Z1227⟩,Z1712,Z2382⟩,⟨⟨Z758,Z3384,Z758,Z758⟩,⟨(R u91 Z1422 91),Z4071,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u37 (R u7 Z1974 7) 37),(R u52 Z2648 52)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z2794,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z887 u17 17),Z3616,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z1545,(R Z4148 u115 115),Z1545,Z1545⟩,(R u60 (R u44 Z2231 44) 60)⟩,⟨⟨(R Z519 u27 27),(R u57 Z3111 57),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1196,Z3868,Z1196,Z1196⟩,Z1595,Z2358⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z3298,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z3974 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2412⟩,⟨⟨Z780,Z3439,Z780,Z780⟩,⟨(R u91 Z1428 91),(R Z4093 u115 115),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 (R u71 Z2000 71) 101),(R u60 (R u52 Z2658 52) 60)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z2806,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1020 u82 82) u83 83) u116 116),Z3666,(R (R (R Z1020 u82 82) u83 83) u116 116),(R (R (R Z1020 u82 82) u83 83) u116 116)⟩,⟨Z1556,(R Z4157 u114 114),Z1556,Z1556⟩,(R u60 (R u44 Z2242 44) 60)⟩,⟨⟨Z546,(R (R (R Z3181 u30 30) u58 58) u64 64),Z546,Z546⟩,⟨Z1212,Z3876,Z1212,Z1212⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2366⟩,⟨⟨(R Z678 u30 30),Z3317,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z3995,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,(R u37 (R Z1888 u5 5) 37),Z2434⟩,⟨⟨Z794,Z3469,Z794,Z794⟩,⟨(R Z1470 u30 30),(R Z4109 u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2056,(R u60 (R u52 Z2665 52) 60)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2101848 ok2101848)
