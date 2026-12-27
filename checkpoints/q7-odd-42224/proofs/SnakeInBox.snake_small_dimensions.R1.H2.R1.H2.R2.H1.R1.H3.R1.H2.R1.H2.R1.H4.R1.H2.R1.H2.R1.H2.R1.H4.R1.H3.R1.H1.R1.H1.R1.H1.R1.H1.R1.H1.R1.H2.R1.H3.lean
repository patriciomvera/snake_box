import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s505409 : Store4 := (node (node (node (node (node (lf 141841429446662) (lf 125907571875973) (lf 991319) (lf 136351925076026)) (node (lf 88520954929289) (lf 1098999269854716114) (lf 1135043461647171776) (lf 16644735096)) (node (lf 1333091880732491784) (lf 12986944728738600517664) (lf 3441009) (lf 1333091880732491784)) (node (lf 828762948696850582) (lf 68727060930667) (lf 1736856) (lf 828762948696850582))) (node (node (lf 882795696314450053) (lf 12101460473106039095304) (lf 1121530463204868280) (lf 1736771)) (node (lf 14966595743) (lf 66526426882121) (lf 3293455) (lf 126459138850916)) (node (lf 130304812884109) (lf 195720318328900) (lf 3219847) (lf 130304812884109)) (node (lf 139100906021037) (lf 139104396091565) (lf 11274936360) (lf 139100906021037))) (node (node (lf 110512261111941) (lf 1925339) (lf 16980599021) (lf 13893173320)) (node (lf 12013887651) (lf 136904298930377) (lf 3375425) (lf 12013887651)) (node (lf 62125695672361) (lf 1071984270166999238) (lf 12214919222) (lf 62125695672361)) (node (lf 140200551833775) (lf 140203773452463) (lf 131952938975276) (lf 140200551833775))) (node (node (lf 11879587985) (lf 1712209) (lf 17114833121) (lf 15301640271)) (node (lf 125905692565637) (lf 139103322218709) (lf 3195211) (lf 125905692565637)) (node (lf 132503030800529) (lf 132506789388489) (lf 16107044871) (lf 132503030800529)) (node (lf 12953460897) (lf 2056419) (lf 131953610063926) (lf 12953460897)))) (node (node (node (lf 1597573) (lf 8412634141899923931268) (lf 1040439) (lf 13893107776)) (node (lf 972878685320454294) (lf 1761367) (lf 3227907) (lf 125358687682646)) (node (lf 8560118009301034123428) (lf 123710025212113) (lf 3539313) (lf 8560118009301034123428)) (node (lf 106115288719513) (lf 62129722662989) (lf 15436284006) (lf 106115288719513))) (node (node (lf 1122439) (lf 8560262142083443769540) (lf 16980598971) (lf 15033172035)) (node (lf 53330676293663) (lf 136903762043093) (lf 3408169) (lf 139653278580836)) (node (lf 3288719403) (lf 128108474179749) (lf 3441021) (lf 3288719403)) (node (lf 35738356244511) (lf 130307497500845) (lf 123156577386536) (lf 35738356244511))) (node (node (lf 110512261243017) (lf 14832771277) (lf 8523735103) (lf 125357748158536)) (node (lf 6778298403) (lf 1794139) (lf 3506497) (lf 6778298403)) (node (lf 62126769446929) (lf 1071983720075411622) (lf 13422362631) (lf 62126769446929)) (node (lf 1581121) (lf 1657386792662171728) (lf 102266795671606) (lf 1581121))) (node (node (lf 14161207443) (lf 114912724066449) (lf 17114800321) (lf 16107044943)) (node (lf 100616656707747) (lf 69825498701915) (lf 3408225) (lf 100616656707747)) (node (lf 12282388627) (lf 136905372803273) (lf 17046683655) (lf 12282388627)) (node (lf 1614019) (lf 1859763) (lf 105565599039546) (lf 1614019)))) (node (node (node (lf 1597587) (lf 127008023060679) (lf 13798732086665336766518) (lf 125357211287616)) (node (lf 3959676955) (lf 999917878962176198) (lf 3350935) (lf 138552827412566)) (node (lf 8560118009301034107016) (lf 15101321377) (lf 3375481) (lf 8560118009301034107016)) (node (lf 136901614297241) (lf 68726792429613) (lf 17046896766) (lf 136901614297241))) (node (node (lf 1122313) (lf 8560262142083443753096) (lf 16846250171) (lf 15435874371)) (node (lf 123705863954585) (lf 123709622509721) (lf 3375413) (lf 139653412798566)) (node (lf 7449600047) (lf 9003056068993060733092) (lf 3359103) (lf 7449600047)) (node (lf 69823350956087) (lf 69826572574823) (lf 136350717116456) (lf 69823350956087))) (node (node (lf 1302673) (lf 1695823) (lf 17114718431) (lf 138551887888456)) (node (lf 6778363941) (lf 1810525) (lf 3211591) (lf 6778363941)) (node (lf 106114751783081) (lf 128108608659625) (lf 1736839) (lf 106114751783081)) (node (lf 1441187619047604256) (lf 1657386792527724592) (lf 109963377180726) (lf 1441187619047604256))) (node (node (lf 100615985504407) (lf 14430150867) (lf 16980582641) (lf 16913129596)) (node (lf 127005875314855) (lf 140202833862875) (lf 3391845) (lf 127005875314855)) (node (lf 2523172) (lf 8855486620552901755048) (lf 12215058486) (lf 2523172)) (node (lf 1613893) (lf 16712114405) (lf 12482895930) (lf 1613893)))) (node (node (node (lf 11074084997) (lf 48933703852101) (lf 16712114361) (lf 138551351017536)) (node (lf 2214846491) (lf 999917328870719638) (lf 3227913) (lf 131956428636256)) (node (lf 129204361732267) (lf 15772475619) (lf 3473785) (lf 129204361732267)) (node (lf 864792845495894168) (lf 130307900350637) (lf 105564391079976) (lf 864792845495894168))) (node (node (lf 92918464454789) (lf 1794255) (lf 208915598770268) (lf 16644595832)) (node (lf 1335331) (lf 123709622493337) (lf 3522869) (lf 138555109113976)) (node (lf 16040583343) (lf 7449927719) (lf 1245319) (lf 16040583343)) (node (lf 106115691372703) (lf 132507192090855) (lf 14228488236) (lf 106115691372703))) (node (node (lf 9731940489) (lf 1712335) (lf 140204578693311) (lf 14362001487)) (node (lf 125905692565667) (lf 8389402717) (lf 3424585) (lf 125905692565667)) (node (lf 132503030833321) (lf 136904835915977) (lf 15033491552) (lf 132503030833321)) (node (lf 12953575585) (lf 2056437) (lf 117659958689846) (lf 12953575585))) (node (node (lf 118209782145171) (lf 14430134419) (lf 16712081601) (lf 15034122336)) (node (lf 1384489) (lf 140202699579551) (lf 3211631) (lf 1384489)) (node (lf 101717107859607) (lf 16846282987) (lf 1597592) (lf 101717107859607)) (node (lf 125907840344261) (lf 16443547861) (lf 123157785346106) (lf 125907840344261))))) (node (node (node (node (lf 1106053) (lf 125908377247941) (lf 991287) (lf 138550948364346)) (node (lf 119307817394327) (lf 1098997070630109380) (lf 3162371) (lf 16913170556)) (node (lf 101716168335525) (lf 12986944728738600452128) (lf 3457393) (lf 101716168335525)) (node (lf 855785096552431766) (lf 68726792478821) (lf 14362542166) (lf 855785096552431766))) (node (node (lf 73735) (lf 12101460473106039078920) (lf 17114833147) (lf 1736899)) (node (lf 12819095703) (lf 66526963769417) (lf 3326223) (lf 131956697071716)) (node (lf 8707709976289488486564) (lf 195720318328868) (lf 3375485) (lf 8707709976289488486564)) (node (lf 1564735) (lf 132507057627309) (lf 13892911144) (lf 1564735))) (node (node (lf 92919001391241) (lf 1053962173398220994) (lf 16980484317) (lf 14228717640)) (node (lf 1351717) (lf 136904298930329) (lf 3408193) (lf 1351717)) (node (lf 62126769446957) (lf 1071984270166999206) (lf 12482723847) (lf 62126769446957)) (node (lf 140200551833759) (lf 9372026984762365821102) (lf 136350985551916) (lf 140200551833759))) (node (node (lf 14027202705) (lf 62127843418185) (lf 17114833089) (lf 15302516836)) (node (lf 1026915284114751620) (lf 139103053717709) (lf 3244363) (lf 1026915284114751620)) (node (lf 8855301943827497320592) (lf 136904835899593) (lf 16107233392) (lf 8855301943827497320592)) (node (lf 7121298999747529801888) (lf 2056403) (lf 136351656640566) (lf 7121298999747529801888)))) (node (node (node (lf 1204359) (lf 8412670172895966150788) (lf 843863) (lf 14228652096)) (node (lf 972878684850667656) (lf 6376054855) (lf 3252619) (lf 126458199326806)) (node (lf 8560081976655523119240) (lf 15101321437) (lf 3228023) (lf 8560081976655523119240)) (node (lf 136902151184567) (lf 62129722662957) (lf 16107372656) (lf 136902151184567))) (node (node (lf 1237127) (lf 8560226109437932765320) (lf 17114816747) (lf 15033983072)) (node (lf 6510092321) (lf 119311441764505) (lf 3457321) (lf 131956831289446)) (node (lf 7449485359) (lf 9003074085041039229124) (lf 3473789) (lf 7449485359)) (node (lf 69823350956091) (lf 1957999) (lf 125355600674856) (lf 69823350956091))) (node (node (lf 7379382255801213173892) (lf 15906513101) (lf 69826438225983) (lf 126457259802696)) (node (lf 3020234789) (lf 6376104027) (lf 3522881) (lf 3020234789)) (node (lf 97318524526761) (lf 132506789404901) (lf 1695751) (lf 97318524526761)) (node (lf 35738356162593) (lf 1657386792662171696) (lf 105565330604086) (lf 35738356162593))) (node (node (lf 1237015) (lf 132505178546321) (lf 17114734817) (lf 16107823216)) (node (lf 127004935774371) (lf 69825498701911) (lf 3440993) (lf 127004935774371)) (node (lf 12550824099) (lf 132506789159081) (lf 17046757502) (lf 12550824099)) (node (lf 1630403) (lf 1728691) (lf 12482797626) (lf 1630403)))) (node (node (node (lf 1597603) (lf 7896134315035445444742) (lf 2039929) (lf 126456722931776)) (node (lf 6107389979) (lf 999917878962176150) (lf 3449251) (lf 139652339056726)) (node (lf 1400875) (lf 8302034753247350751392) (lf 3408249) (lf 1400875)) (node (lf 106115288604825) (lf 132507057873125) (lf 94569274638376) (lf 106115288604825))) (node (node (lf 40134926016521) (lf 12175328519692063703106) (lf 16846119099) (lf 16107044931)) (node (lf 106113677861009) (lf 136903762043081) (lf 3391797) (lf 136355548954736)) (node (lf 12819243183) (lf 9003074083391570215076) (lf 3383707) (lf 12819243183)) (node (lf 69823350956079) (lf 69826572574767) (lf 138549740404776) (lf 69823350956079))) (node (node (lf 1433745) (lf 663631) (lf 17114718399) (lf 139651399532616)) (node (lf 10773348923201055662114) (lf 68725987057755) (lf 3227975) (lf 10773348923201055662114)) (node (lf 132503030849705) (lf 136905372803303) (lf 14362001415) (lf 132503030849705)) (node (lf 175926222913568) (lf 16175194321) (lf 12214460470) (lf 175926222913568))) (node (node (lf 118208171548823) (lf 14698586323) (lf 16980582625) (lf 17046683727)) (node (lf 127005875298467) (lf 140202833862871) (lf 3424613) (lf 127005875298467)) (node (lf 1499191) (lf 1925227) (lf 12483493946) (lf 1499191)) (node (lf 55530505183301) (lf 16712114389) (lf 13893058618) (lf 55530505183301)))) (node (node (node (lf 13221568645) (lf 12101460473106039095364) (lf 16712016089) (lf 139650862661696)) (node (lf 4228128799) (lf 1777753) (lf 3326217) (lf 136354475212896)) (node (lf 129204227498147) (lf 15504007331) (lf 3506553) (lf 129204227498147)) (node (lf 1116998273120665752) (lf 139104396091621) (lf 11274838056) (lf 1116998273120665752))) (node (node (lf 110510650499205) (lf 1925327) (lf 25502392428) (lf 17046683715)) (node (lf 2885984291) (lf 136903762026697) (lf 3359031) (lf 139654620758136)) (node (lf 1450033) (lf 128108608413863) (lf 11274616839) (lf 1450033)) (node (lf 140200686117047) (lf 140203907735783) (lf 117659287601196) (lf 140200686117047))) (node (node (lf 10805715085) (lf 1695943) (lf 1148555359906676926) (lf 14362992726)) (node (lf 95119098552453) (lf 123709890978005) (lf 3457353) (lf 95119098552453)) (node (lf 106114751766673) (lf 136904835915945) (lf 15301640199) (lf 106114751766673)) (node (lf 12953559225) (lf 2007267) (lf 123157516910646) (lf 12953559225))) (node (node (lf 118209782210711) (lf 119311307530437) (lf 16711950529) (lf 15302557796)) (node (lf 26940786647049) (lf 9371954918371161129118) (lf 3309935) (lf 26940786647049)) (node (lf 105015642742935) (lf 9224444023324234498218) (lf 13423018056) (lf 105015642742935)) (node (lf 112713432342661) (lf 1135043461982748884) (lf 125356808634426) (lf 112713432342661))))) (node (node (node (node (lf 1204357) (lf 125908377182341) (lf 1040487) (lf 139650460008506)) (node (lf 828750302635278472) (lf 1098999269653364932) (lf 3195139) (lf 17047388286)) (node (lf 128104447402121) (lf 12986944728738332016672) (lf 3482023) (lf 128104447402121)) (node (lf 855784546461073558) (lf 59930565189677) (lf 15033630816) (lf 855784546461073558))) (node (node (lf 319495) (lf 119310502125705) (lf 16980599019) (lf 14362001475)) (node (lf 14966841503) (lf 123709622509781) (lf 3227941) (lf 136354743648356)) (node (lf 8707655931444491223180) (lf 195719848296484) (lf 3391869) (lf 8707655931444491223180)) (node (lf 35738356244535) (lf 139104127590605) (lf 14228455464) (lf 35738356244535))) (node (node (lf 110511187435657) (lf 7315628109) (lf 9335178535360133824700) (lf 117661166649416)) (node (lf 2751766563) (lf 136903761928345) (lf 3440961) (lf 2751766563)) (node (lf 35737416572945) (lf 1044962122311188646) (lf 12483354682) (lf 35737416572945)) (node (lf 7084410014100092207262) (lf 9372022478413690945710) (lf 138550008840236) (lf 7084410014100092207262))) (node (node (lf 7674638256168252833928) (lf 62128917192777) (lf 17114800369) (lf 15435874383)) (node (lf 1368103) (lf 1135030266232520908) (lf 3342667) (lf 1368103)) (node (lf 12550856883) (lf 136904835899561) (lf 16643981319) (lf 12550856883)) (node (lf 565315) (lf 2056371) (lf 138550679928886) (lf 565315)))) (node (node (node (lf 1335431) (lf 1630279) (lf 843831) (lf 117660629778496)) (node (lf 7969822190145161576584) (lf 122610110881991) (lf 3293443) (lf 131955757547606)) (node (lf 8560118005452542083208) (lf 123710025212065) (lf 3252619) (lf 8560118005452542083208)) (node (lf 101717107875993) (lf 68727060930637) (lf 16644243576) (lf 101717107875993))) (node (node (lf 1368199) (lf 8560262138234951729288) (lf 17114816731) (lf 15301640259)) (node (lf 53330676293649) (lf 123709622509769) (lf 3522857) (lf 136354877866086)) (node (lf 4228243495) (lf 9003074085041039229092) (lf 3506557) (lf 4228243495)) (node (lf 35738356211759) (lf 69826572574827) (lf 126455112319016) (lf 35738356211759))) (node (node (lf 7379454313395251101828) (lf 14832738501) (lf 1720444884026638398) (lf 131954818023496)) (node (lf 55528357437477) (lf 14967087323) (lf 3547567) (lf 55528357437477)) (node (lf 106114751783085) (lf 136904835916005) (lf 1695879) (lf 106114751783085)) (node (lf 175926223028272) (lf 13577312605488510795824) (lf 12214362166) (lf 175926223028272))) (node (node (lf 100615582834835) (lf 8855378520966094717072) (lf 17114734785) (lf 16643981391)) (node (lf 100617059377319) (lf 69825498701855) (lf 3490145) (lf 100617059377319)) (node (lf 12550824083) (lf 136904835670185) (lf 11275534376) (lf 12550824083)) (node (lf 1728707) (lf 1126034062429536434) (lf 13087752250) (lf 1728707)))) (node (node (node (lf 873787397950718084) (lf 8486430125394151096454) (lf 25233924184) (lf 131954281152576)) (node (lf 102265185853586) (lf 972895731106496662) (lf 3482023) (lf 125359358771296)) (node (lf 58827831894059) (lf 15504023779) (lf 3424633) (lf 58827831894059)) (node (lf 136902151184537) (lf 132507057873069) (lf 100066832859176) (lf 136902151184537))) (node (node (lf 1188972292932182022) (lf 1695949) (lf 9372081034554964132026) (lf 16107724912)) (node (lf 123705863905425) (lf 119311441666201) (lf 3424565) (lf 138554572243056)) (node (lf 12819226791) (lf 9003074085041038983332) (lf 3539327) (lf 12819226791)) (node (lf 69823350956063) (lf 110620845065368920025317422) (lf 139649252048936) (lf 69823350956063))) (node (node (lf 927837191354318982) (lf 647239) (lf 17114587327) (lf 1736783)) (node (lf 95119098552483) (lf 8389369947) (lf 3342663) (lf 95119098552483)) (node (lf 106114751766697) (lf 132506789404873) (lf 14362402902) (lf 106114751766697)) (node (lf 12953575609) (lf 16175194289) (lf 13893025846) (lf 12953575609))) (node (node (lf 118209782161559) (lf 14295916691) (lf 16980582593) (lf 17047347326)) (node (lf 127005875364007) (lf 123710025162911) (lf 3457381) (lf 127005875364007)) (node (lf 4228309031) (lf 1630363545496281130) (lf 12886147136) (lf 4228309031)) (node (lf 1459221259950268482) (lf 16980549861) (lf 14228602938) (lf 1459221259950268482)))) (node (node (node (lf 11074117765) (lf 12101424440460528091144) (lf 16712016057) (lf 13422362691)) (node (lf 10805829783) (lf 53332287348809) (lf 3211535) (lf 138553498501216)) (node (lf 129205167038635) (lf 1876069) (lf 3539321) (lf 129205167038635)) (node (lf 172627486793770) (lf 132507057823949) (lf 13087604776) (lf 172627486793770))) (node (node (lf 92919001325701) (lf 1794243) (lf 25502392412) (lf 17047249022)) (node (lf 11208532131) (lf 119311307448473) (lf 3359035) (lf 139654889193596)) (node (lf 35737416622121) (lf 131407143526599) (lf 11275395112) (lf 35737416622121)) (node (lf 140200686117039) (lf 132507192058031) (lf 123156845821996) (lf 140200686117039))) (node (node (lf 11879456905) (lf 1827023) (lf 17114833145) (lf 15033172047)) (node (lf 125905692598437) (lf 139103053766869) (lf 3490121) (lf 125905692598437)) (node (lf 132503030833297) (lf 128108608430249) (lf 15301927012) (lf 132503030833297)) (node (lf 12953526449) (lf 2007251) (lf 125356540198966) (lf 12953526449))) (node (node (lf 6715326495144419672198) (lf 9003002018649834406084) (lf 1144052859925168320) (lf 15436775526)) (node (lf 1333091880732508196) (lf 1843297) (lf 3375473) (lf 1333091880732508196)) (node (lf 855785096552530086) (lf 1941613) (lf 1245263) (lf 855785096552530086)) (node (lf 125908377215173) (lf 1040505) (lf 126456320278586) (lf 125908377215173))))) (node (node (node (node (lf 1335429) (lf 7822338331541218279556) (lf 1040471) (lf 109964048269376)) (node (lf 972865490711134344) (lf 1098999269854716100) (lf 3219847) (lf 123159664394326)) (node (lf 6789194545579406164104) (lf 12986944727638820388896) (lf 3506545) (lf 6789194545579406164104)) (node (lf 106115288719529) (lf 68727060930661) (lf 15302066276) (lf 106115288719529))) (node (node (lf 581639) (lf 128106595147913) (lf 16980599003) (lf 14362894422)) (node (lf 1318945) (lf 119311441764553) (lf 3309863) (lf 138553766936676)) (node (lf 8707709976289488437388) (lf 1603340847750348836) (lf 3416479) (lf 8707709976289488437388)) (node (lf 35738356244527) (lf 139104127590573) (lf 117659019165736) (lf 35738356244527))) (node (node (lf 110512261177481) (lf 14027432133) (lf 2089087) (lf 123158724870216)) (node (lf 55528088969251) (lf 8265118743802991411352) (lf 3473729) (lf 55528088969251)) (node (lf 62126769446953) (lf 1071984270166769830) (lf 1597575) (lf 62126769446953)) (node (lf 9371810785588751483038) (lf 1974385) (lf 139649520484396) (lf 9371810785588751483038))) (node (node (lf 12013723795) (lf 62127843385361) (lf 17114800353) (lf 15436734566)) (node (lf 88859811084653856798556166) (lf 1826911) (lf 3318163) (lf 88859811084653856798556166)) (node (lf 12282388643) (lf 128108474212521) (lf 16644104312) (lf 12282388643)) (node (lf 581699) (lf 1859795) (lf 139650191573046) (lf 581699)))) (node (node (node (lf 1335443) (lf 98531217821735768159698950) (lf 712759) (lf 123158187999296)) (node (lf 972878685320454280) (lf 122609976533143) (lf 3326211) (lf 136353804124246)) (node (lf 8560118009301034123400) (lf 15101321425) (lf 3342711) (lf 8560118009301034123400)) (node (lf 136901614297257) (lf 68727060930605) (lf 16912679036) (lf 136901614297257))) (node (node (lf 1630343) (lf 8560262142083443769480) (lf 17114816699) (lf 15302418532)) (node (lf 106113677910169) (lf 136904298930391) (lf 3195179) (lf 138553901154406)) (node (lf 7449468967) (lf 8707908163813707907236) (lf 3539325) (lf 7449468967)) (node (lf 35738356211743) (lf 62129856929839) (lf 131952670539816) (lf 35738356211743))) (node (node (lf 9961593105864873607174) (lf 15906480325) (lf 17114816735) (lf 136352864600136)) (node (lf 6778331173) (lf 9224371956933029675162) (lf 3178821) (lf 6778331173)) (node (lf 132503030849709) (lf 128108608659657) (lf 1736711) (lf 132503030849709)) (node (lf 175926223028256) (lf 1657386792661942320) (lf 13087719478) (lf 175926223028256))) (node (node (lf 118207768879251) (lf 8855446076609906966672) (lf 17114603713) (lf 16644694136)) (node (lf 127005338443943) (lf 123710025195735) (lf 3514795) (lf 127005338443943)) (node (lf 837769598262853778) (lf 9150666052579048063176) (lf 11543969836) (lf 837769598262853778)) (node (lf 1859779) (lf 16980582645) (lf 109963645616186) (lf 1859779)))) (node (node (node (lf 9463472261) (lf 8486466157489704943750) (lf 16712114409) (lf 136352327729216)) (node (lf 270363) (lf 999917878962077846) (lf 3547567) (lf 126458870415456)) (node (lf 10994520702001000833058) (lf 15772459235) (lf 3449251) (lf 10994520702001000833058)) (node (lf 136901614182553) (lf 139104127639781) (lf 102265856147496) (lf 136901614182553))) (node (node (lf 84122371432581) (lf 1925325) (lf 2072701) (lf 16643981379)) (node (lf 1008911880453079184) (lf 136903762043033) (lf 3473717) (lf 139654083887216)) (node (lf 16040452263) (lf 1892455) (lf 1245191) (lf 16040452263)) (node (lf 106115691372719) (lf 110621361574202983892762670) (lf 100067101294636) (lf 106115691372719))) (node (node (lf 5435957257) (lf 909391) (lf 140204578824415) (lf 1736911)) (node (lf 125905424130211) (lf 68725987057741) (lf 3408201) (lf 125905424130211)) (node (lf 97318390276241) (lf 132506789404841) (lf 15033171975) (lf 97318390276241)) (node (lf 12953575601) (lf 8892402629997261095088) (lf 14228570166) (lf 12953575601))) (node (node (lf 118208171532435) (lf 14698602707) (lf 16712081633) (lf 14363033686)) (node (lf 6715398561535624495238) (lf 140202699612375) (lf 3359083) (lf 6715398561535624495238)) (node (lf 1396149973036613654) (lf 16040960235) (lf 1245251) (lf 1396149973036613654)) (node (lf 117111747322053) (lf 16980549845) (lf 117660227125306) (lf 117111747322053)))) (node (node (node (lf 13221798021) (lf 12101460469257547055112) (lf 16711884985) (lf 1695811)) (node (lf 12819112095) (lf 66526963769431) (lf 3244303) (lf 139653010145376)) (node (lf 1053944579064422562) (lf 59930162274341) (lf 3187075) (lf 1053944579064422562)) (node (lf 172627486793754) (lf 132507057823917) (lf 109962437656616) (lf 172627486793754))) (node (node (lf 110511187370117) (lf 1925315) (lf 208915598770268) (lf 13422420040)) (node (lf 12013854883) (lf 136903762026649) (lf 3350935) (lf 12013854883)) (node (lf 62126769446959) (lf 131407143297191) (lf 12214255623) (lf 62126769446959)) (node (lf 140200551866551) (lf 140203773485287) (lf 125355869110316) (lf 140200551866551))) (node (node (lf 14026940553) (lf 1958095) (lf 17114833137) (lf 15034081376)) (node (lf 125905424130181) (lf 123709890928845) (lf 3539273) (lf 125905424130181)) (node (lf 106114751733905) (lf 136905372803301) (lf 15435874311) (lf 106114751733905)) (node (lf 12953526433) (lf 2007219) (lf 126456051843126) (lf 12953526433))) (node (node (lf 7895918115861830975622) (lf 990910679573217476) (lf 1144050660901912768) (lf 16107864176)) (node (lf 1333091880732508168) (lf 12986944728738600517712) (lf 3408241) (lf 1333091880732508168)) (node (lf 855785096552530070) (lf 62129722712165) (lf 1695896) (lf 855785096552530070)) (node (lf 117111478853765) (lf 991335) (lf 131953878499386) (lf 117111478853765))))))
set_option maxRecDepth 524288 in
private def p505409 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfe4199451f8b560e1c2d7451787b20f8c141450f802213ba143c2a3050d143615a851e802b158c00a450b8ab2142a282c5390a09140e2b3850289ef150427b44ef8aa2188a273c55509dd134e2ae84e6897f15ac26942438a7a12fa10bc25b042d08562a6824283d700bc0f5421384b6084a107c25b0429079e12a81e7041d090e2a382428027004c12140098012090a008c0110485005631a80148a1718ac00a45058af20052281c639002913de2e7801489df189c00a44e78c5e0052269c63d002912fe2ce8014847b08f400a41eb83d600520f6c1ed002907a60f4801483df07bc00a449b897e126a027c4e7009d000627380008823143420844a58a1a1292266c50d09a512b626684ac89b3145c26c44dd89de137226dc5050a05128628284da86eb14cc1ba44118a16104224fc50f08210dd627b8374809f1284027448d893e013a000c48d00011c3e0c687288dcf0024373423384ae08ca28fc3fd0ec10c26156830886d70dac28f43b7857a1cea10bc1eb042d039e0c3870e804b009407341f584ae0eda0f2c1e503e900d60118034841f009c10743bd86ae0ef227cc1bf09f11d2e1fc874a8e9b0fdc3a6420783d2081a026c0290099012e014804a84db0964136407d805601f207bc02d01ed0bee12e82fa841307a410443c384be0f0a109c1eb04250f1612f83c4842b07ac10a471784220d02290c2110ef913e6217845a89c300e4083411b8236048a25ec2e708b5027e29984bc80c3018404f43b58e2e06120aec15700a9053e0ae814f00a908ce11983b509c2148427c47b780f605fa3dac075052d1ece2b680cf0b0d1ec60dd81828f5f033c35147ad873e0cba3d5c3ab06911ea610882968edb0ff43b647a78802100c2ec47a58bf2181417585f6841707a410547a380de0a4a3d0c25f04b60d1a394c17f02fa01c4394476587fa1d923cfc0490119092612681b9849208a20dbc1b9036e01523cec02d005e0d1a19ac1c103860152032c04300c90cbe19a83db065d1e6e07783c106851e66294843c8e9f0c541a0436186c20caa39ec0410e9d12d618a8792821712d4085843c877b0f6c07783bd0685147e0b08047021d133e1ed873c8907133c28f848300011e5e078834308a605f224cc50d09311e56162836d009208c23c9c3bb06811e4618d83ec8e27061c389478f852a0a5c13b82fa8f1b1ac420685e68f171a4c20785e68f130abc149478787e61a1238ec71d08f91e1613f86848f070b6421e44e589ca08ca3c0c27105051dfe06781008d8f0e1c36384148a2b0f9c1a4449383460612143c265082a124c28a427f84fe0f7414344f589ea0c8a3bec04904591dee1be83328ef310ec37983d082b703a403f414d82b6053402a4715887213d638a84f48e570e1c21d449d893a013a367c4230cea109431e86850d9e1cac1f183d904060a12255c7510829125624a84aa8eef02ac38c477586960cb238cc71908291dce239869e8ee308341a0476f80f206023b6c4030bcd138e27182328ed701d414a4769858a10823b3c2b708411d961ff86b08ec70204083476187fe100c35887390bcd1d7e074817c8ebb080c19946e78e8e037c086832d0662093c00d8206816302c4373475b854610523acc26504411d5e03a81808eab0c54108834f06891d4e1a881088db3069421d86d903991d4636281708e9b0b743a646c78d8e10ea3a7c0df02191d3613982848e970c540fe834f06611d26140830b05251d1e1fc80df040a0cc23a2c2ef0e8709dc148430984e21ba41fc81fd04fa0c24114474184e609f239fc37907d9054e0a980548e7b03c41a2473b807e07fc116473980ea1c6a10bc21706ba084a39bc6dd0875042e28b852880af087c02b821a802f0424085818d002e01640254735864a1b5636a81708e67033c352473185a20a12397c1fd0655035606a81068e5b0f9c140472b884a109c121472981da0152393c31506551c961d3832c8e470ffc20085ad0422169a390c1c302fd1c7e078810c8a4f0fc4210426f8a4e08b411781f904dd1c761f784208e37084414a47198916074a38bc33f08b51c56282852a8e2703b4388c1b70305027e099809f00a91c3e0a880ed021d149e12c825b045d13c627f84eb8a4e13c2249c307092613aa386c48b03a11c2e10883448e1312cc26144af8a4212ba311c62300291c1e16282bd0d011c160cb81930c2d1c0e2a8865700a913ce28b84f28bdb17b42a280148e03013c119849d0a42138203fc17d0302028c03f46ff83e20a0a37ec2e105011bee36c81d28df31324276c4ef09d91bde15f84208a4b0c04274c5250a4e13a237ac27105291bce36b84fe8a6314cc29846f18a2e1452377c27507d91bb618a835106851bae05581d0897309c41494497892e12e2374c27105211b9e05a805489471354248c04f0922128a372c0c302e11b8e06581708dc303440b846df819e05c236ec6cb0a511b6e21e86d989861b5e2938524897714cc25d448b8a2a145c26244898002122c24446d5896e1b4e28284f48da309dc14c44cb892e132a367c2dd05c6090a366c0ab039d1b2e24984b48d9308cc272848f8002124424746c78a4a149c28946c58a2612ce29384b2890f013c24e8485890e121400046c386ae03c4087423f847e0052150c2a1053e0a8c32242a18d0e0a8432346c183fa09f235fc1430399) (ReplayFast.packedGroup 6 0x10342fb85fd056e0d6c1d94245887a10ec12282d309c506c62b980370b920dd40ca85e9083206c40a385ff08ca1faa0d8c0370b92031c30185430bd617c428481cd03a606b40d881af0c0a119c23285f90bfe09940568779009e12441c6838109f61394169843d0a56136c1e7840d03e9142601b85c9018e180c26184b30dae1b7c0b885fb0186103421d85fd06fa188a1bac3750ae614242fb82b7006e172421085450bfe0d4c29a45458ae6031c30185450f7a17ea2a2c5090bee0adc21080370b920d3429ac40d0bf914961a685268a1300dc20785c88a0f00c404744fd85a20a02275c3870fb500de1ba803684f709ec3e483ec89930db415d44af870210ea15dc2bb08411276292843c88ab0d6c1a342ed88a604e40e34037806e15ca174c3870ef10b06159836d084100de0c8803708f6119c23b82c30bd217fc21082c1099212bc01bc7dd0bf206442f9854508420bb403a80370bd20ba422a85ff08ca0da410781b288ab064421082ed006e031c1e3847d093a17d21bfc0750ed60a5c1f5845502fd0ba6063860306a60d641a6835b0bfe17bc2fd859704ca0e1c0a38778806f01d40c885f30a8a11a40d982e9067606040c1816902ce07640db85ed006e0232176c1910842031c30182ed0bfa0d4c1ac834d06b617fc2f785fb0b2e0e1c2fc82650bee031c3018779028e17a4234837e899b033c07e44c98bee01d42648295052e0fac17a817f030204d40e344c9818e180c2a2820f069a0d6c2fd87bd0b2d12be233837f880e1812160c0c70c060b041b1836d0bfa17ec2cb838706fd127603a827105261f9c22a817f02d2059c2f6448f82fe112e22a829287670dd421043b185a210f21d6c3e70ed50e26062848e86ff051c1bf84f30fb50dfe28083cb0762119c302437587e617d2182c4690c090bb620585f685d30adc0c585f30a8a11ec23481b30c0a1f1410742cb82ce03cc0c241d187ee1bf20dac2650609031e22e86050fd21f7c06341b3852e0a543c783eb014a1eda08bc6230fc20caa066c2710501031e3ec847308ea11c422e86050e3a031c3e285ee818f11d42f4845d0c0a074423985f908e217fc3f1871d059617f41a685fb06b6165c0638449028e09941e7850709da02ac18240c7828e06cc0da85430bd617c422583cf09fa142427f8501095a13ac26c80c700661dfa063c265093a0ba425780cd06fe0dd4063811685971174202860483a31174239847508e21c7430281d10b2e0d6c3e1427d84e209f20e8c45d08e611d4238871d0c0a07442fd834d0f85074623a85e908e217fc0a387ed0b921174239871d0fc618142fc85430bd617c429a86eb07620ecc1d685fd06b217bc13287a503a2131426384c909b2136c27683d1060e0c141c482cb05d60bb426682e88f4b11cc2fc8475015617a2174c2eb05d209540f9821a8dd7051c30285f9089a0b9c3d287c50bde09941e785090a02132c26c81d10ae6029c03a8297011a083401882208a6b051c3758534899b138c01984cd03ce1d62375c4cb0dd51fb622e87eb881218123f1c45d0c0a1f8c3f4c4090b911f9e141801b01151f8e1f7847308ea1174238829b0e3a1f8c30287c30fce15cc2fa807504e20a4c05282fb05ba0a023f3c29b0ae617d403a87cb0676060a3f2c0750ae51f8e30284070bed1f8600f8206879f09941e747df832215ca3eec2bf0be91f6e06783228fb31f642fa47cd87a21f340e947d9857e15ca3ebc31506891f5615187768fa708140f447d1835e02a40e747cf814e023a3e6c4db098d156615486e882a705840a943858a2e09342ac40cd870a03323e5c0750de91f260b3816903d11f1e37d843e8f8b0d643e1c4050bf91bce21d86f307951f06369852b08751efe21d86f307911ef61c380cf0f7710ec36e81708f7304dc07b4141871e05043bc41a980f209e438d412f87ba0caa04cc1a90132073a095c12f025603f204cc099033d08ce09582328f570d543bec31b01e60d0a3b0c49d018a121239dc315069e0cb2245c48b03991a8e13b83ec835706ac2e0c1470399143e32b850e802b0e6c1d2866b00260024008801487430e8435145bf8b820e6c2df40c7818e0c8a1d7c485091212741d784e284a7094c12b83ce8d470e9c351470d828e1c3420a41ef83da07bc1f64627869e189a0d3c13d034e0732121c5a304851cb61d583428d8303943d542438012004c008824285830b04360472986b20acc21046c186b21082320c3630566149a1b0c1f906c118f60fc834f065518e638481708a1f002428746358e120732066c0cd064518be2ea80130012004427b44f189e20f2a311c315069a0cb211fc34d062a188c15982110eaa0d04016817901ea03cc38d83c304f208fc1bb8201065518ae1a08345026e0f0a313c211062a1d541a08137078603dc1bb80bd0659128618a84a109b60f441e7837d07560cac1a081f1041a086a311c2b306b21c722e7c06b02ed158e00485628947002425142e985d20bb438045158a2a0a622cec297052a11441f383408af30f9c1484563802600442f6450f8026143a251c0130022140a12ac2550946079a2aec3bf068112e625c87a68ab30f641f182808aab04fc1c087008aa30efc18c837a8a9b0f6c396429f853e197a2a3c6410546197a14fc29f0cb515062c282a30af514f61fc831707d914e61fc86c08a67)) (q (ReplayFast.packedGroup 6 0x1cb635d869b08d61aca050c275055601bc1408293059a0bec02880a1009a021a373c2f304f21e8a31ec2d30e01135606284888937126c26a4563831205fa1dcc0e50e590dee08e839507720dea097c3e7025d08fe1f8823e875f10bc215842d0ac504ce156813284af095c1d7411787e2045a023c187008d09ee13d86e681bf0ad439c400f86a2037a006c00d001d012e0c3804a8a6b0d3c29a411b8732046a073c15701cd18160c786048017063c0054129832e04a2311c3150ee90d8618a863c84ab0e741b04027804e09522a2c3550a8916761cd859c8b7f0fc43114015872e00521d0c3a10b7d154621585508abb0c642ae45638be6158a251c66f0945058e0168162844b00bc1124217805e085a107c02f041d180601b86008237036408d43778cea00241bb473d88f6186c364c1470d911c2e01887ce8d9303f4254c6c9095113860fe828286f30b6c16f801286ef19d40098011097d0d9e34082710d1d0cae0b48502858f03c411b415f82be13820a8c0d10b85039e06d84e0808f0d740788211008e0d140af815101cd011e078835d008e1c2a13dc3670e79011e1f480f106ba011a11bc3510fad039e1f4872e8097039c0768151009600640844117862a0d04315823706ee045a109c315058e084c1a0862b06f20ddc195820504f51cfe01782128097014c02580e68e5f06dc3db80548e3f0174025810c85770fcc15d415b81a20e2c191400f801e056a1d9c3f3076509161c1824481470604051817c860f0b64055830689d30a0c14081f105a21c54190420985060a041268208887f00ac0168180860f0c1c274843e8def03b40e0817c8bdf042400c810e82b7059c0ad433d82ce1d7a023c33d02fa043c02381b6864f14a4279832689931ad422e86b68417093c105449d8c1a050c2dd430f870e1f0418743d585ea186c23286148787183423c868c845b0844116433d805200b4087430f870e0c8a17ac46908f21ada175c60b08f219fa0e5c3f3099104a61b68049022102ee05681cb033a02ec0948486822b138c08a848c82c70cec107415d86fe04de113808a8267084438d871705220d14315802b04be04dc17a830f046e015411782290076082a071c16703d501fe1a2834707aa1bf2005c35b01e21e8400583db07be133c1a1818102fa00bc09c80a300aa01fc03a80430426043c16285ee80bb042402e810c80ff002c1f98580801703c41ad84210dee002c03f817d03060fa4015834504260b14264858080ff0d6c21080e301e204e401c8345005e084c11282c5021a043c03f83d502c500e6078835b067a1bf401c83d5021d038e078835b08aa0d0c3ce821307d20b1403f400b8dee0d6c21080f10f420014005800f02d206040be80a305d611541a18225062a043408780e302660572175c0f102d205f40c0806d0dee0d6c210829b08a601a423b847908e216142c185910aea163c17580ab05db0b6424e406982d205f409c8453030201a437e873f0785075e0b4876e82c7059c0b281d703d60bb406d805102c51bf61f4831902fa114c1e140df862a037c06b81eb06891bde1ad84210dd70adc368c2a90b0100e601480f106b61e8422a834507c20fa418d818102fa07bc051813900720152112c22504251b2625981708c0b0d6c26784208bd309c415281d0874b19bc1cb83a5094517261ae8211068d16de21686a2847b08f427381eb00561b422cbc2150022004c0f681eb09ce0bcc14c8291056201f2284c5b7019616521c1c383087513f606884aa8327142427e85e9006e18042b981930806165c2e446038326057c0a881b700aa01c40c145fd80ea0aac37a4597806e18041ff840107fa17f42fb860501e201d43d842d585aa10f2284c597019e14222ffc2ab050517ee19281f104fd17d6067875089fb13f42fa45f9831a1c7a2f6c7d1090d13f62f680370c0213f41ff85fc89fb15cc15e80370c02100420185f709fa172204ec08f013a022a2f7c061011d17b62f685098bea05c401b86010966144c1ff85090bf917b601b860107fe033c2cb85ef0bfa17ec2ff851d099615cc2f681cf015617e22f6c5fd0b2e068c2b980370c0204ec06185ed080617222f6c0f1031a060c0be810700da059c01e85ec8bff00dc30084150ae60a8c2fcc5f10bf117ee01b86010faa17e406785970ae617c601b86010802100c1fe85f70b92181415880f1031a01d417985eb83020fac149459d8696155618a83f5065515161dc83190e2d150e1dc8319068514d618a87550f721c5a25ac34b0969142601b860107fa181420185c9080217dc20a829b04e214242fc82f30fca0a4a284c29b006e18043ad85730bde13f610887ca89230fe439743b38552108218bc3f304e20aa4140430582920e342aa420789fa10f20d8c247040d031e108859c806f00dc2e487eb0766165c0d885ef018e180c2f985430bd617c4182837d092217ec1f8836308ce11942fc85ff05b20e341c087990d9605c406180c5065a0cbc18b81f90ac60b243644491860a031c301838709210c16182849188ca17fa182c0370b920c142f480c70c060ecc2cb81470a8617ac2f884670bf20b6421f87c70a5e02b405484cb092e07340b881ad0ec10c162488304876706c42f7857306da065c16283b289cb0fcc37b4491806e1fa21bac3650a4d06c62b981b10b2e065c01b85c9081e) (q (ReplayFast.packedGroup 6 0xa0a3ddc34f062a1d2c3dd84908d4709c415383f709c114e61a7831509220e9413982dd0a7109562a2856b07ea167418a825504020ddc3e486a28e3f1c7c2d64295805600bc14a46758c1219d4335413384221ebc1488451026611f23e1c677081e175a3dbc02b005a060a249c35906a61944249864d0f7a19223dac59f046a19223d0c6a908ce1a52358c7a10d610dee061837a8f630df43df44bd834612f23d0c40b0d251dce3d087730d791e8622e84670d391e66342845d0d051e46208848c8f1f1a5c20685da8ea719f420586768e9f1abc20685e48e5f175c206867c8e3f10342ca465b8d4210342ee461f8c3e196a387c60d0816184a377c2d104fd0c1606783048c97192c2058644860b05c418283168ceb199c3de865e840f1b5c10346718ba2103c322466f8bba103c344466b8d56102c34646678b5a102c2d346638d2e102c343465f8d12102c350461f881a187a32dc5df081e1a2a32bc5e1081e1a3231cc5e1081a1aaa304c6090d21187e20585d88c13102c357407d802201f21bdc37d065908d60a380cf04b905be18c837b02de0fb2023c235008d0de611a83788c0708d43014597846a165a2f9c2350e5d06ce11a81b282a708d40a94009846a0022008c2350021053611a814c802708d400941b7846a06da030c23500c10cd611a83348bab08d4387414f846a053a116c2350f1d02c611a80b080ab08d402a41fb8f921bba020c04103f608b22e2c5cb081a184a2d1c5cb081e18322bfc42f02d61e42134c5e5081e1a4201dc03b03f609a4118454b801e1d4a2a3c35d0422133a28ac31504060fb42188433094513561a884d4845307ec11444f18502138e16e82e30945135618a800f04f61c7a031c05f00c6043a249c35b06b2167a245c35b04a10b362a2835504221ba412482cd0945042e0858170890f077c0ec817e85770a9c29c41798dea05e41a2421387f20c541a6852507661ec415d8213005a0d121d8c2010aa90e860b8873307f20a02182c6cb05a21e6214cc16509250406254810084bf0e842e2839f0d69097631c81d284b705940c0423584b619bc3e1823484b70a642bf4251831e108211ac23509e219c211cc0ad0292074a11ac25b0cea094433782350c1208e412e825f0fc20ffc20186670baa1fa428a429984721f841ff84010806199c32d85d500ea135212dc2510f95096615b837484a308d41d842398472168a11ac5470472168c12d825f0532199c1828663070e08d42ea80f104b20d2433783db07ce1b1c14d84e90cad08d62a382350be60c143318387087614bc24b84cb0a46027c30f854b04a21b640b88099029204fc21ac0c9090d0c1614c86670472168c3a783510fc619ba14fc0ab03a50a663db825b04ba195c2ac840b0cb508ee1698304846b08d411d42598472168c078835b0f4108ee33585d50cea08e42d1825b04be101433380f108aa1f2a11ac25f04ba13e411d825f04ba13e42ea8403046a19bc0e784670156197a11dc5d50a8e130c36b8403081a10ec3378667070e1fb211cc2590cde1f1412c866f09c60a6430487b504b219bc2458437047208ec21a846f0cbe0a7c378c7eb08290a663da83e30a8e0964337848b086e0f1c0e484010532196c24080750de216023dac7b50a8e0964337848b086e0f1c200865b09021bc432b47b584b219bc12e825f07fa19d428ac1bb08b50a6612d825d0531138e12e825f07fa19d427c87c489ab096c12e825f0a29122e338848b0c12118c26a448b8ce2122c0d184e309ab19d412c87ca891713542ea82590cde122c14d857f0fca096c12e87b4891709643378547028e122c20a47a3828e1dda271c25d04be108c22d44d58fba096612c83b18c1211a43e742598fae19c42a3861f0a9609440a38259076219d4233865f05b202ac0e987c709860e041c686d705aa135427143b18fde198c3a787de84b3151c0a387d70ce2096412e857f0fe2131429481d3014e02ac32f83b10f451fc636581708fdf1f5c33887bd0a8d1f5e2a3847308ea197c30480ab028e074c26184b30fae199c3a786df0cc51f5e22e87d68fdb198c3a7c34d0e9d19ae20486748a8f151c33584650f9f19d43e1c25b04ba195c2ac87ce8a8f15fc2a387c30baa1f76201866e846b097411a825f0fb91f0e337825b04ba097c1ff84010cce196c1a080750f851fae3f585128fc70ffc3f087a10ccd1ee60d286cc8a8f151c33887e30cd50a7e14f857e8a8f19bc33587ed0a8d1bc612d825d054a1ba22a3c66f0f7219ac3f783ff087a199c29483550de2151c20a47ef8cd61fb61fe846b0ce91fae36b87828fd3096c12f83e106910a7e12d86570bfa0a7a14cc2990fcb100432d47e187fe100c3f047e38cde117c1fe86748fc3199c07885d48e9f096c12f874e8f770df43dd47df880a199a3ddc0c30f751f760d181a50fb70ebc22d47d98a5e125c37147d7880a19d23e7c4070cb513d627a843a8f970ff433747c5880617523e1c3e705311ee616c865e8f6f0ffc33744f188ba19d20adc38b09e2056a3d8c3b305761cfa3d7c3590e2d1e9606786a08f470b0c189475783221d5a3bfc7af0b5d1dd635286b3070e1ae23aec0d907521d723b7c5a9028e1a6211fc36305661d5411f8179018d1d7e15b82c50e7d1c260e687090dbd155e2b484670aad1d4630d84670c1d1ce62f384670bb5) (ReplayFast.packedGroup 6 0x5e60a38171096e1b2c24a84c501fa06ac2e080e505321802050c3f505c100fe02986bb0c2e16c434d80a10d7200fc0bc8733088105e634084050d5a0fe416c810b0186032c311839f0b8500fe35d84070d1e163418586bb0d361acc3de86a5080e1a3c20286ad0b1a00fc32781790d020d9c3ef4179828e130c27f86b0814305e402986bb080e1a3c30b858d08fe0c2c2c686bb080e1a3c03a84050d5a16c411481b301421a9439986d5064902862c686bb080e1a3c03a84050d5a0e6c18a859d07ea0d2c19680c3003e05c419586cb02fe060426281a301e60cfc0e68503027602840d883d680a3051c0d584c3098e12cc26d817106f60f4201fc07504220d3c157822d007e0144137417980a61aec203868f0b62163423f81790d4a1ccc0b884b70da60c2c192c32503e21a041b3836987ee0a0a114c075042206a42a2871b06aa0eb41a2834104ee03cc1e984a30452140a0bcc6bb080e1a3c20286ad0b1a0d2c0bc830b85561a020bcc3f50d76101c34784050d5a05e434042af8eaa06a4079850280a7014c23b836906e20abc16182fd061616d43b986b70f7a1aa4292852706c6155410785fd0d090c2e029836906e20abc23b82c3080a101c20f830b0d5e16b435587bd0d42190410785fd0cf90c2e1b8805306d20abc1618477080e107c21885a500a60da41b882af058611dc203841f00ea0c2c21884330f7a19fa219c05306d20dc415782c30a4a11dc203841f0cf610c603a83f30be60eca185c68304e20c5c1858788883f155434686910b4e149420ec7bd0d110abe2b68591084e163c2038583055e14942c387bd08ee162a1b8c36900a606442b685910aea109c1b8858e860b161c182858086e306442038583055e11dc20c841d0b160dc42c04383818616fc1be843b0de614bc22484cb0b810dc63de8587062a051c203858304e2081c26181ab0b8215cc22481650de60fb41be843308620854393436988e6014a16bc591080e160a12dc5e90b01071e2c387bd0b1504d63f7868480a7107c029847d038e109c2aa82b700ea06cc017820f06d210841ef83dd0eae05fc1498135014a0154113c0450115071e029847d083e0d4c0e384e5044e1a12119c39f0b7d089e20f805308fa0d4c0e384e5066e0f1c11382b700ea149421083df07ba1d5c0bf829301ca068c17380a505f60b242d286830cf208cc11ac0cf0cf508ce085817105ae12c425b86cb0c4219ec29884950a52113407e83830465089e203835309ca19da0e3c3530b22101c2c180b787661602029c41f08e2165c02984270aaa0adc03a871d03660dc4113808d014e02dc202861b0b6a1adc11a86a8816f16b430986ab0f4a051c12e40538b2e11c41f7841f0e6e1fb415b80750e3a06cc19d87570306096c1f58293014a071c02980b701111fb623885970fd91fbe20386768fdb1fa4203861b0b6a1a7c35b87d90d511fa62d386870c1a1a3434487d9828e1d1e06784248e6f15b42c285910aea162c3d98407028e05c42c184b70d961ca426d84c50af61ac61e784490b8117ce13885fd0fce0cec07187568b2f11c420f85970a4a0d3410981170b01165e2138555056e01d4320820f036515563588405080e1a2a213c591080a162208bc2c50ebe045a109c525057e084a20fc191083e163c23e85810322164420385830b0a15b421383050b0d109e20c8191080a16242b684270c46030c220c2d90215109e1be839f08761f642b7441f832215d42c081910ada11c42c581470b22101c2c184050b12161420e841f083205e43d98425815609720bcc271062a05e426a80e307da10942138441042a155226ac281040a110c393404b830e03c40eb804706a21354007804b00ba0f7c2f9438584e20fe43a384f700ce0fb42db8385085618ba03bc3670d1e0bcc152829307f21d1c281806700ee0fb42db842b070a165a10bc349042e0d0a13ec271054a0bcc14980790dd21d1c3f4827d03d515e6363868d06ae0eec1a3427d885a0de413e42ad855a0d74108857906890c661df83190691173e0d185ce87231b841c887368bdf17bc1ff84010d1517be347840b0d59151e28e8513092e1b5c0b8837b087514f61f480f1068a17bc0714457842a10ac29e404181e209c41538547035208441ae85c9052a0a441a2855d05ee115c1f4831b03de010400447e986a20c543a387e307d91f96200845f0d210a1e16882868fc703c407182368fc301543e5c2f905250b361538717059a1532398c32b07d9143e068814304b9142e13c83ec81c705a407143b185be0a941bc8009002207ac374427d854a085413e4309869e084418443978012004400984e685cb0e5c1d842e185c209c415282808577004400480130a1509261a782bb054e084412482e489231f2c3444361882a144c36b83e307b2092e398843c84571d540168211069e0c5413b827903da143c100836104960cc400c822a85bb1004236868c842b081410182150022004c0f4401583fa0c541a7859d09221a3400a827105ba0aea197c20307520cba3efc3f9040d01ee17982110f521ba414887450056175c33d83eb07ba0f8c13c807b069e1d542ae80f501e6143c381803b03dd1f7639f868b096a1a323ebc1470e311f3e35387cb819e12aa3e3c3550f2510be217816507d90cae0b3832a8f8b0fe40fe87bb0d5a102c3478367054e)))) (q (q (ReplayFast.packedGroup 6 0x1a40f540518016119c0058051018a117414c82af032205741074191856e06441bf415d844e0f7c0ae422780ea0adc0c8843f02fe089c19a415d88ba031414c82af032201d415b815d08410abe2b683050b1d0a66062829903220adc320820f06fd0a6606286d107e20a64107858107e209c42ac829505060bdc10287c908ad0a662c081b584e21382062c6670e1e117430480c508ca19d2062c1e5018a03fe15f8752818b198c0f2819105320d7c33583630c960c741578171018a03fc13281470ef20e341c0840b0abe18c433281b481ff051c34582d9087a14bc29584cb095a136c114833903a61c2c07f42af8416198a14cc1e5047f13943a941e58b06102c2c4405180a207942ba8191056e10c430541e580a2002c0f2834d06a611740d78075056e06441bf833b0eae060c1f5844a83cb05cc0058447066e0144144841103ca117411f8191056e01d4210826f87be0f74247423f8afa15dc2c2858f0b0e1ecc0b886dd04890796005805107e2117423281e503221d9a0f2c56d0b1e161429b85770afa162c0a381e50af609943bc837d07020e342df826f0dc907961f8823f0e5101460058051069a0d4c0f285990c22185422e87bd0c310796028834d06a6098c0d7819106b2002c22387e903ca16a42d985af0b3e147c14e8265060d079620d8353069a124c0f2869504ce1a720f2c1e504db13243bf844083cb051c1328129019e031435386610ab618b43bc838d070206d60f281b509be135c26c84cb0dae140413641e5890607920dac265053a086c111828b0062023c05381b50df2074a137c147096e1b2c26d84c50a5209b611485c10472074c21e8131013618f2131c45d00150146028857503221394305405180161194005845d00a20fc41f9826284d710fc19a817d02fe03d40388054817702a405d40518016117402881af0322139413142678f7a1a62131c67f0d06169412bc7bd0cf5071e2cf86490f7a1942028c45d00a21cfc2238315068a0d0407283ab038e0644272867f0c86095c06185bf06fa098c34e876f0de5098e2d28265018616fc1be81470ef21e6212bc171096e125412b85a90ede03f212bc4b709b61694114c147079d071e39f831506820eac2b685850b06163c2c5857b028e0a7413287bf09420df425b86e50b7d014602881af03221da20d7c56d038e163a028c05103220b1429240518b1e1eec2c0400b8016014435d84090bc50146116805106b600fc05281970766042e34284090bad0146052822d0452014408585b504ae1e1c0d74257869a0d4c35486b7048308cc3de86bc846717a434241af8216179c2da863b0ad208b41148051014a11cc23b86bd0d6e051c3de86a9062a189c32982330186032c06285bf0662171c1be8399049e10ec3bc83770a5e14ac13382630592132c26d85c1079606bc12b42338e7a05c40ba86cb098a1702085c4090b2a08b41148051014a11cc23b85e50bc2051c3de85dd0706102408582d1062e175a116c78d080a10242ef42298c3610242e5420b8dba1e0a0b2c7d90d6d0146028869f0b6a059423886bd0f0614bc24b86df02e21b8c35480c30466171a0b2c0510d3e16d423e86b7028e05943a386a882cb16d435b8147084a030c06585bf074e171a028c4090b2a176c0b2805107de0fc42f285dd03630b64067810a82cb10242ed834d06a617743ec85e08253051c2124051825210242ed859502ca10242ed85e1028e01443a385dc80a310242f0803f014a0adc23e85db062a1d542e8826500a104a6204859501ca04a41a683530bba17840b5c0cf0d9104a620485db0b2a04a40b2c4710bca0b6408580c3019e142411985dc8253039420485950bc2051c09484090bb6178407281650ba209942ca803f014a0adc23e831500a3014401b842903620fb40b6816b09ee13542eb41b184e2175a0b2c5950bc2051c05286270253177406784a9099902963c58409080e176201fc591081215c2005c03f00161aec2c68405080e0634356868f01e201d40c0832b061600e2051c03d031a03c40c181810a7a0184042405386a209ea01cc03d0115002e0c7803900a60b0c0058075014602941ef83dd087e1d5c3b580ed041e02c43cf40a58586028c03a818f05820944107876b052e0fac1888757020a0232051c0f109160f7c3ab400b80161552029c18f084e014c16b4039831e00e405182b700ea0dd40d9802f02720ecc128871d07be0f743ab817f052603b407880a5041e0bec02a8153048209ac09483c50f2a007c10583d682730d6c1b6820e819b063c05b40a38072063c213805386b602da01cc18f0aaa0d6c07882d700a61d7c2678345068e0fa40c0817d00da04e401c405381e20d6c0c7848b0c0a1c741ef83bd005e1cfc051836b00a900fe02986bb0b1a16c4203868f007e0ac40d886b9019a1a94399810b02e20b4425b86d30bf61a02066c0530d7616c401f81b10d7210143568165019a030c06581ab8b860e7c0bc8622819b05e408584070d1e1634158868105a2101c066868e82cb014c30b85b1007e06c435c86bb02ca05e61fc868082cb1acc0bc80c30b1a101c34782b102ca1a0202fc26100be1de4136837d048e0cca0b2c147080a1ab418a84070d1e09c410384c30b8206ac22486010de605941be8515066505e62c684070d1e01d40bc41b18d021aec20385e90d1d) (q (ReplayFast.packedGroup 6 0x2e417b82770b6e0a5414980670fa61692027c43b0a56136c29784cb0a76168422386d9039a0f341d781a3035a0eac027845b09f60bdc0fa8373048503b60b880ed0d96131429487d1087608ec21e406980160034028845d0072111c233806902021a743de87a08203002c006805108ba00e403481c7028e0cdc14484470046033c04e86a681fb0b4436d409d81561bec3c14033823a1542011c14702e2040412e84b70d96008c01980a9092a136c26280fd079e094c0e6812b02ea1e42034c467028e111c1f8834d062a01a434e87390aae1974314864701d2030c065832d066216f41be824f073210ec36c82bb0a5e14ac17b84cb09b607341e581a307561f6a034c315069a0fc40a3810d04ca01a4061809d065901a60b88069096d04361f881470ba219442a4861d0c7e03b4061832d06fa10ec29784cb053d03b60b8825d0d9602a405684c50a52073421d843d095e06b41c6863c81ab07d400084fa816b1c240ba816a813b0df405587cc80d3051c24a84db01fa0ee41144051801600340078039056e014438f80690cb6098c3a787bd0123119431c406987e206d4397405180160034007803908ba1194048805100d2166430886190f7a1852048c21106b20adc1a2834707ce114414840698016003401c8465001e1174223805100d21e84233869d04ce16a2034c2b706b20144063806b08ca1174223806904da03940b585a10b3614ec2ca85b30e56148c29784bb0996125c0bb82390fa205c40d6843480d319ec15b8359018e01bc1088559076e1144269831b0f5d01461ac82110aba0fc418a8535017e02f42db833103f2004a01cc039088e119c39c840f0d0d00e601c861f0b460144338873f08ca195c132814708ba09a43de87790cde0df418a85bf01860272028c45d04d21f0c30f87bb08ca19bc3de86568073165420785a6801f15c40cc840d081e16242c186d108ba149423281ae801b002c006858d0c2e0144007807500721634007818d00ea159c076809100d2016a049c3e507c605fc22c829281231634185800e80d3010c045405b80ea063402d805507d61f2a031c19f033a024c0488489022900e61858038801f003c34d858d00c6159c2c6818d0bde01a4038812d008602d404740698bde03c401c806385721a02007c58d0bde0174078818d0ace052c034807100da1ae4096804301aa170c0a986b3021a1c1c0c680f1008603542e1835d06d617e403186b3001e08c41c786a503e20c9c21d405d81e206342b3805d0302060c1f483df06560cd402980e702a21a9202ec0c301e206342b3807100da04b402180d500ba170c1a880d10d49054e0a986c2829717bc078818d0ace06040c183e9065605a419a8217007a028c07383bb06ba170c08686b2807306340c08039065501a62c685ef01e206342b3845f0d6601a4038806d025a010c06a85c3021a1c1c0a5410d8bde193c39f8265046e1a941c5810c8297010c078818d06ba17e40318231003e0cac281831b0f2d04b6078818d00b601541f483c1042d0356073815701aa140a086c5ef064613cc28083c907a20eac09d8143042e041c2e1831b01b6140a034c0f10302060c1f48453042d0146006858d00160144144807500d204b408686b90b1a16c422087330d0204e61fc82ab0bfa06d4107410d8b62043435287330e6a07c4144858d0d020d9c1558368821b163434085fd0d46083a082c42b04290336144868106ce03342ff406980160144144800d0b1a01d430b85b100d20414086812d8d360bcc15883670525043635c82fd0902042616c843d0a5e125c0b886e3018606aa082c173088e0cdc24f85650c6e118422f869b0d660e2409440cd8d020d9c102873080a3003430b85b10016111c03480510d361cb423086b90d021a6c2f783150b1a159431b866d07f20ae43e2864f0e7e03a406280c3019603fc2e14051801a17bc00586170b6201a418a82fd00a20d3c1a5864f0e7e03343594051801a16c434082fd001a17bc005861700d20c542c683f902120144082873f018603141984109801a17bc00586b909021f1439f84b4820b17bc18a858d08be0144359864f0e7e0272062c0c5085610b410a40ff87f20ccc1d4839909460b6c3a040e9828e05c4080825d096e1b2c0198495098a14a407e85c1087612bc096809b071a0b5438040cd8902108c1fa809d0186032c2e183a706661a04062c3150ace0814101832b07da09cc13a84a303de03cc18c409d828e05c425b849509b603f4360822880d3111c352873300d21ae43de817100ff082c39640698e66118422f869b02521aca028c2bd0a7100360058051001a063c03482b700ea064409c826f04a101a622e8465001a163c2c580cd06ca106c20b8587070e1604014c27109d10036233800d03ca03fc014405b887e0cd42ea4029801a117430484650cd6198c0f2818f06ea197c39583870a5213cc11f836d082e0c84191864b03e2030c13282e90ea604ec14183eb04ea10fc37b802902fa041c0218334805303a408281ed013a023c010805b00a9003600680f106b6063c232802909161d7c22a834507821bf2014c3db07be1e5a006c18f001a01a42c3835b08ba163c07884650b161cac297849702e21b84061856f021a01740848029066a052c0be807f07be0894245406981e20d6c0c783f1062a08dc376827b08ca) (ReplayFast.packedGroup 6 0x178421882ea800f002c2348005000e0f7c1f98581021601d42438088800f002c0038469000a11d423d84210e520d6c00680250056003c2ed84090d3d003e0118409001d00ae234847b00ea06cc0b181830053076404440258b0e1ef42b640238bba0b642ca83870e2a13aa006c6bd0b1e10242f284310d05002e0e4800b05ea101c1e1400b88d211d40058007001a0fcc09a400d814a122c0068407001f1aa43de85b4801b10742d3400b8d7a101c348400788d2001423c847b069a149400382b7016d001e292834d014a0b5c1098116800b06540c5803e8003003c00685e3081e1a3c2c6830b001e00a4352802301f200342f1840f0d1e103435686170aca18dc0058447000a1a6c39682f308c211ac35c87750e56148c29785290976132c24b84f300ce05c4064800706420f641ee83fb03e20a4c13f806b05b60ec41df845b0002068c253802502ed001e19081f10d020d9c1414005801e00a43528023001a178c20686ad00160bf400283db07b20f7401586b909020eec1ab8343000e178c20686ad01ca0d5c1dd861702b200cc1eb826101561e0c16c852f0a5a132c27681cf097a0c0a019c40d0d5a0eec207868f06fa0e8c1ca843b0946148c17b84bb006d00ae007800507ee1a02002c02b001e00a435286b9000a001e1c885c2800b003c00685e3081a1ab401182fd09020d5c00583bb0d72103c34780290c2e1a041b3820709860b341048005000e00cc215816e80670a0c140824d094610b417b80ab08b6068c0e7402b801e002c22f86b3001a178c20686ad081e00a435286170d020d9c055850f0b8600ac0198601034a073c260809f033a044c2a884f08067108c0d0803309c61112014c00f02f2003c00685e3081e1a3c2c6830b001e002c00685e3081a1ab4207802300521a6c3408351062a1a3c1388077050203ac1bc83bf068500a600780290d72002c00685e3081a1ab4207868f00460bf416c8481087a0eec291852f0dda12ec24b80e502e2030c311839d0726128c21682f704ee00de22d85cf052500a6007800d0bc6103c347858d006e0aac0144037801e1a02014c00f0016117c3598617004600342f1840d0d5a0c541a880290b86050c230869b07ea103c3478271084a030c196802b88860a02014c3f501ba1c92011c00f0016111c2d880230d7200dc00780230d7216c400685e3081a1ab4005844700520f1c084872c8053003c01186b9005216c42408179001e19b432786b30c2e159431b80e90196170c061802b0d0100e61d48399094500ae007858d001a178c207868f0562002c373840d0d5a0c5430b827101fe081c10284c30a0617042bf81a50c01008e00780290c9e16c430b800b08c2117c34d86b3028e008c39984248047003c30b8147001a178c207868f081a163400584470046032c2e183a70d020aac007800d0bc6103c347840d0d5a185c00582710156074c26084c3013e12cc1d084e30aa200cc0898601034a0672014c00f0b6200342f1840f0d1e1034356858d0016111c15a80290d7200ac01bc6a50f7a01fc36f402b84220c5429a8755069e12d438b80bd0aba120422887450522004c1ee81f9066100a600785b1001a178c207868f081a1ab430b800b08be1acc0a38029016a1a92014c3150a6a0fd43aa80bf017a16dc1d2873a801f0034005800f005600dc0cb861f056e0dd432d846508ba18e43a783870e5e0fcc01440378ae210342c4402b801e00341ad802b0aea1c142d183b30c1500ae007800d0056002a008c0110a0900ae015803906b6111c232845d006e013c0cb82b7076610842eb83db07ba1e6c3cc807d0a5e0144069872b0f4101f614a84cb092e05c40618069014e074c09d8111008602043f040698112023c039804300a9019e0d6813f0399014633f867b0c861954310854f0e560e1c13280ed0a5e1de406484cb029204fc2f6404f8b1e161c2c583870b020fcc1548028806f00ac01c835b006e065c12c4037862a0fc422e846708ca15f42bb85370ae2163c2c2857b0b1603b413280c30662160406185bf06fa10ec29784cb0a6e15dc2be831507e20aa41388205062e0b4401b8505009e16dc08283ec806f15fc3dc8036809f10ec29684ed0a46027c033816d052600dc17386d901760c0a015c35b007208442ae82b308ca1174063802b009e065c20c8581056609c42ac828303ee0bdc17c807c809f0acc1ad81cb0e520f6c1ee813280570d6c15980c7005608441f883150c821d5438b80eb020611441988291040209e40f6403986b600e40cb84e50f8500e62b8840f0b05003e006800b001e171438f845d0e9e02440a38467013a1e3a007c05100160034223804f07aa166422e8619001e1ef4308400f8b32181c007803908ba186422387510c16099418a834d07e20adc138820709ae13fc16c843d0a5e125c0b880c305060cb40f8837d07a20f2407d83ab0ee20872027c00b001a013c03484650b5d034e23284670d3101a622e846708ca1a6435a85610cd218cc2f087830a5e132c24b87d102e202740a2813d0ec1013e005800d00a211740078039056e0f1c03485950b66167c02785ab0a3e1cac29484f3064207c42d283f30f01013e29d859b0b420cdc18e83f1069a0c5423385a904ca03b4061832d06620df4127843b0a5e132c11c87d1009e04fc0a1848d0b2612941cc80d30486))) (q (ReplayFast.packedGroup 6 0x3600083fd0c361a7c00686a900660592006c00107fa1a7c00380a708021a4c2c8876d001a1adc342827107f2037c14082870ca5001e00083fd0b221004349802b00020ff42c8876d000e0624200869300ea0222003c00107fa100434985910eda001c35b800f0b6a00ac00f400f80ea15ac0c680f106ae028c007401f80020ff400f86a9019e00dc35e873502e207c43658529087a0b443c2403780020ff400f80070d6e00cc20082330d2500ce00083fd0b221004349876d00ea15ac34f80330b6a06340788357014600da019c00107fa1aa4067868500020ff420086930b221db413880df0ca60a8c255401f80020ff400386b70b221004349876d00ea15ac1a5801f0b6a003434f868500ea09c41fc8748803f063407880a30065003600083fd06960c5420086930eda007c1cd83f50d9e0034311825501b2194c2e382a3082a1b14371401f80020ff435e868500020ff4200869307f206d42a3875b0ca5003618a856b073616741fa86cf0c46007c25f87c90a15001e00083fd08021a4c2c8802b00020ff430d859108021a4c3b68075000e003401c400f83ae06040b384be801b00041fe86a9001a10041208692801b00041fe859108021a4c3b680750d3e1f6401c4007801e068c00083fd0b221004349876d00ea003417e8007007100ce0198236800f00041fe861b08021a4c00386bd0b82130c34282710fbd003600083fd0b221004349876d00ea003401cc5b5031a022201bc1b30067038c0c0400d80020ff434f800f0346186c20086930eda003407987550ca60a8c055870c801f00041fe859108021a4c3b68075003216d4007802b85561a1200cc18d01e2060a007c00107fa1004349861b028e003c35487bd019e1af421282330d3d003e000876d07fa1644200869300ea0b2c30d86730c7615a4006869f000e1af4007865301d2030c06585c70d0a0c5403a82710bfa0fe414982ef00320cec0c28023804a038a00cc3f9065e0cb41cc8376801f00041fe84010d260c24342400780020ff434f8401000e1a4a006c00107fa186c0a3859108021a4c3b6807507fe003435e800f0ca60a8c20a82650fae147428d8519015202b426584dd09b6021c2e083cf006204c40138220801f00041fe87bb0d0900360008147078e0ff42c8800d0faa194a006c31507fa1004349856b0eda143410881a9069e07b4172862a800f0284342400581e2180a000c0050b1a159c00080070bde1ab4202840d0d76178c23684630376062403a86b30d7205fc195800d0d4a0c3c061873301a216c42e18713007a0554088836f056a0234059805a801b001400080070d5a101435d858d081a178c0c485ef037601d40bf83e507be0fa40664007801e0014000800d08c61ae423686b308de1a6c2c685670d0200643528775000e0aac1388023014e02cc05781e100aa0b641e084390a5e14a4296849709e613b436f85b101de1724327826506060c8c17380c30ec60a4a011c0050002163435287bd0b6209c41558567011e0224034803d009201bc1e081bd01de140c104831b07b200861a4828f08b5001e002868f081e178c35286b30b1a001c2d8805d09e9006600286810002003423186b908da1acc237869b0b1a159c1fc8019055609c416c8021014e02cc05781d900aa0f0421e852d09da008c124864f04ca0c0c173845b085608541414023885a0bdc22d4021800a000400684630d7211bc34d800f08da1acc002858d04e20aac14483f9066e159c2b28637011e0224141803100de07c40fe820503d2193c05c8265040e135c10e81e7090a134200cc0050d020fe40078001001a118c35c846d0d6611bc34d858d0ace1a3c20785e30376008c14d87070c9e1cfc062802100320b1c2d84021816602bc041805501ea060a00cc00504ca05042e1858d0002103c2f1826503760fe418a801903c60b643c185290a5a136427682ff05161d64018808500da00ac0708021024214ca015c32b0a0600a6079817c8033159c09d814d0ef201c4390837d010a0cac00c8332804700340008005081e178c00784630d7211b4359846f0d36163401183f9016609ac1f5832b004b08141414023800a163420785e30046193c132829d05b21e0c294852d09b213b417f828b0a0e1d62011c3f9000a16340fe808f050601141f5826a801f00142c6800103921c142d8800d08c61ae423686b3001e0014000800d08da1acc23186b90b1a072438285b108de1a6c011864f04ca05042e181890bc6103c347868105560d9c0ef81d503ba076c2b3831507f200940378283040a07a406c802b085a0bdc2db845b01820eac3d88122804b0fe418a82ab05260bdc227845100720fb40128029040a0384299402b87f21d7408d84a280530fe40438283009a0ca402c8126804b0fe418a83430e4e009405f80f702320852012c3f90e4e154410a4023800a1634000868103921c142d886b90d661f14007c7bd0d490036002858d0d76101c347830b000a00042c686bb0812178c0c484070d1e01d401481890ace060c07a8089001702cc0578054800f1f042754005800211ec2348005000e109c2aa822d056e01d40d9802f041e00341ef800a801b158c24381b7008a0232005c2b708f611a403a81b3026e1082003c00108d2001c37582d7057e04d2003c00108d2001423c81c90016001c17a858b0812) (q (ReplayFast.packedGroup 6 0xaac15a80010cf21a0c32187eb0eb500b600a85850b1e160429b85770afa0c54007800d0002001c13882a707f215ec217875b0ae6144428e85130a8e027c26586d7069602640d3843b087a162c1c0838d05a608e438040278b0a0aac33c4015802a003c006829b0002009415584150a3a125c11a8170804b003414d800101f21ecc25540238ae20aac2eb401587ea0c5418e8437001e003414d8001002a0aac15a84150a3a125c0b886e30186008c12f86230cfd008e00084150a3a125c0b880c30dc6146426d851b09ba132c20083ff0fae170404d83f50cf216e43218239074e09941148333026207c4013821a802b0fd4006829b0002161420a851d092e05c437180c30ade0e9c31187a30b15003e00680010802160c00782b90ced003e0008401001a0a6c2488007001a0a6c00084010c1a1a1c2c183ff0cee0af43d187dc801b000400384030802003400780150c1a172c1798075052609c43054015801e003400080070806009400a80230bca17743de803a8047001c01682f300ea0a4c3d4827108d608d401840158002100c0068025001e00b401185e50bae03e40008403005e142418a80070dce0bcc13883f909720054103807309ee130c3ae804508d600fc2f081a30b810116215842d002500fe2bf845b077e02540098379059d00be00084030ba6173429f800702e21b2c294843b06fa00bc2e880e9007711ac2f0402f85e608441a787450522157409781f90c5d008e18a8007005a0bcc03a801f00460a4c14b83eb07ba0f8c017846b0062030c01f80b1076a068c341867f028e170407e803a807f0f040e0845a80770c4c02f808680631a0c32a86210a9e190c074867e805b000420086910cee0004200802d00761a22016c0010802189432c85530f4e001c1ff83150f761cfc32287dd01d2030c06585bb005a10ac2168030805b0fe418a802d00620bc4139801507da059c0b4823c806308541cb83a90a6500b61fc831506320e6401680f30a6608140fd84e6804b003c2308006801f003c012860f0c22033c01884410c3100c600780250c22033c00084010c1a1cd40f8860b005709c41b440258056003c00680010806009401885dd0bb606c42f2403180621a7434a86790077033c0b887350d9607c429486ef087900e60c981a300c500c603a8001006200dc138829305ce02ac01c82a305da1f3a01cc6490362194201bc0010cf600dc3214031800e08442fe83ad0cf61a0c3de87c70cfd0096015800f001a00040038403006217742ed80cf084a051c012403180621a5433c80cf006709c41fb86ff0e6900c603a8001006602ac018803905461d6c28e851b092e13b40b8823504e20fdc14982e705020b441804039800e117c3264031800203e420083ff00621ed201bc5f50eb500ce03a82110f5217f41d6867b000e117c228867f069203940b5402b801e00042008689019e0004200868700561104348402b819e00040038401084a051c22f868c804701d410880df03520d3c3aa87a90aba09dc01680f501e60be40f6805500760022007c00d000e00042018401001e18342e5801f0c15003e0068001000e100c20083ff001e008c2eb867900ea00cc341802b07ba0a5406f876b0526190c10682f90eb60a8c018851d0a26146c33f84970dae13741dd834b02e21b8c21d80c30b720df43d6814f03e20f5c130821a8057000420185d700ea0c54003840107fe00ac321875b0062151c1a5867e806701d433c83f50056190c018845f0cfd00c615181470eb6147428d85190e32132c26e84db014e02a405685c1079e021c0988031004e1d62015c21101be0d3c3aa855d01e608aa011c00d0002100c003801f0bb60fe413880230bca06d4014c2070ba2144c3ad40238002100c003801f0bb6008c012c45f0bc1008e0008403028e1f5421285d101861d2a00fc271002a0fe418a80750bfa0a4c071844f07d900561fc8024801f0004003840107fe19dc00787dd002a1eec348400f8002051c2008687001e0a843bb400d800203e400384010b06003400f85810bd211ac0d7401f8b0200042c280f9001a1ecc20185710802160c0038271003e162c014802300f20eec10885450f560d5437485050f260bdc0ff800903721532014c0010802160c38d80238a8212aa00fc57501f21ecc094400d800210042c180070aea03e4209819b001a0c74201858100f615ec00f846b0b15007e00084010b0609c41fc8007001a17a42c782070986100c2b882f3052601e437483150a6e15dc2be80e90b82030c06581a30ade007c140820505b60ec41cc8532803f14140718028801b16040008315080615c42008583000e003403c801f0b160eec1a584b50e2e1df41a1828f0a8214140bd845b040a117c1b0858e803f00042c28147001e15043bb400f8e96030c212400d87f20004200858304e20c542018571000e024c37a802307d9001e000840107fa1db42c8856b0d2601d400380a70016186c00685b5031a03c400c800f03ae060403086b702ce152c25f86a9007a143c08380db0b8d003600083fd0eda16442b584010d2601d4003800b00560032005c189001603d4388400d8002001c1fe8591001a007c35480cf0e6a07c434283fd08021a4c3b6807504e20a4c186827e803f00041fe8591000e003434283fd08021a4c3b6807504e20fe4149830d0501) (ReplayFast.packedGroup 6 0xc00083ff000a1a5c3b28589082617bc15884030bbe01d4179829304e219f2002c0010826000c2f783ff0806177c2c480050cfa063403a82ab0bfa083c024808a800b00041ff80030cfa000c00083ff0b5a001435087a5000e110435740078002104c00185ef07fe16241558032800b000c00083ff0cfa00041ff84030006177c2c48413027217ba001c0010806001c001800508d617842378001080600142eb80050002100c00485dd0b96001c3d385710016165400685d100060ac42e6853f07fe0ff413881d10bca0e1c39586c70a5e14a424b84f302e20c8406481f1043209fc3bc87bf05be0b6c09f862f06e60352004c0010806001400385710016165400185d7062a0d443cd87a705621b9c179840304e20fe425c838500e6035c2bf8331038a080c022803e800b000c003800501e20024179800f00ea063415885ea801f001c001846f08d6162c0008575000a03c40018009000e0bcc156857b0a6e15dc2be800f0b0e00442c783870e561b1c291852f0a520a6c04f849709e616040b88321019207c40f982190a2e1de43df81490756116c27c80388023000c12d8008801f00140018009000e160407886ed077e0d4418a83f904f90026001800700021004235868d08de001c0018001080218342c1800501e2003c0d181bf0be2006c39f82370d120024348872b0a4614bc04f84cb033e025c0e74009800e118400140058006002c0038001080215b42d3807505e60ac414982710b49000e0008403000600242ed80070f4e15c40058595001a174415186f10bc9000e0028009000e004c07880030376061c0c187b702fa01d4025804707d20f942c2858f0b0e15ec236858b070e09943df83ab0041000e00980f1000a004403a818d00060062008c01301e200140048007000216142c780110b0e0054363858b07760d5c2a185c9068e1e743be83430af60f841f4875b09fa1474289801d066a15bc24b86d7037e07040b081710876047c061837d002e049200ec45b051e061200ac54100821602008c0090b1e00540084013800a002400580070ada16cc2d48075002616640dd81890ac60b2c1ef83eb02d200ac2d24013801615b400080130346169413880df0b3e0a8c20a851d09961b32009c0010016166c2d0856d0046167c15180130b56169420a85fd0a3a144c28d820d092e1b5c26e81710876091418f8499043e015c01a40138016001c00f856c800b00240058007000210042c186910b4e063407880130376006419e87b702fa01b4038812d000a0fa401484e70166057c10b82dd0d1200741d5838700ca09843df40138002100400585a701e200243488583000e183400781a300360a8439f82370af21a22007c0010802160c00585a7031a001c00980190f6e1a34038812d0086054a004c00108060024003800f08c6172a007c0090002100c00387a70016165422f85e10ae200342e885db0002100c2b887a70bae0aac13883f70049003615a821100920d74290855d045e091c31782f70e85002600384630012003403a800f004e0634078800383ae06041ef83eb02ce037c015860b01e2063400381c10386068c33c802d031a13bc33f8003007a054a016c0010c8613bc38182a301ce10542dc851d09961afa015c075055617f43f381ea80530f7c1f480f100a61f8a013c007001a002400585990b52009c22f85ae804f002c00085a5055609c41fb80df0b3e009605582870501003e004800d00ea002c003800108020ffc00c845f0b3216bc2d480230b3e0a8c13284150a3a146c26584dd0472003c0f885a5055600aa011c0750032002c00087230bfa169200fc01f0b49003600484370016001c00084010c1a154c32c86250d0e169c3f2868d0026068c0df85f700360a84006401b81e20634024835d0bf2043c061813b0c6a05c2009c0010802002c2d380f1031a001c00c87b702fa0cf4036807107d20f7c273812d042e014c07383ab0d1212740ad85ba8013001c00484630ae900262c08007001206fc2b981a30002002c2b685850802160c29b85770afa01042a0800d882a144428e809f0996125c0e681cf017605c2004c5810002001c005856d08be162c07885850802160c21183ff04e20fdc02085410af61054132851d0a36132c26e8239001a003c0f882850e9a0b8c004400f8436088c0f3849b0069003613883bf0632116c106828d0dfe086a005c00d000e11bc007800d0002001c20180130016176c2f285d7003617743de846d0bc1006e00087a708060aac13887bb07f200a2005c013001e003400381bb03121edc01280750ac60b2c00583e907be0fac0b4802308da037c341867f04ae0004321868309de19e433f82650eb6050428985b90dae0214070843b00361dea012c001080219dc0008401001e1a44006800705ba1ef434486870f760a84378402380ea0aac044401f8556007a009c00f001a001c2c78013002a161c3de846d0b1500562c08007085a10ac00087bb042a15041b04013800e0034007858f08da162c3de85870023160418a8001080615c4200858304e20fe43dd83ed0a8205a40b384150a0a144c10286d70495002600480130021003e0038463001b0034007801505620a942c04015801e003400a85750556182a00ac00f001a0054013802505560ad401b4015801e0034000840300460054007800d005a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok505409 : (runProg 5 (evenMask 217) (s505409,get4 s505409 0) p505409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h59 h64 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s505409 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z1754,(R u59 (R u57 Z3002 57) 59),Z4062⟩,⟨Z577,(R Z2166 u74 74),(R u128 Z3316 128),(R Z4137 u42 42)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2458 u64 64),Z3828,(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1391 u123 123),Z2755,(R (R Z3951 u12 12) u42 42),(R Z1391 u123 123)⟩⟩,⟨⟨(R Z87 u74 74),(R Z1843 u52 52),(R Z3102 u123 123),(R Z4085 u42 42)⟩,⟨(R u71 Z740 71),Z2231,Z3388,Z4153⟩,⟨Z1122,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3868,Z1122⟩,⟨Z1535,Z2794,Z3988,Z1535⟩⟩,⟨⟨Z183,(R u101 Z1901 101),(R u128 Z3186 128),Z4104⟩,⟨(R u65 Z854 65),Z2266,Z3614,(R u65 Z854 65)⟩,⟨Z1195,(R Z2641 u123 123),Z3906,Z1195⟩,⟨Z1597,Z2850,Z4013,Z1597⟩⟩,⟨⟨(R u71 Z368 71),Z2011,(R u128 Z3293 128),Z4120⟩,⟨Z909,Z2367,Z3663,Z909⟩,⟨Z1227,Z2685,Z3931,Z1227⟩,⟨(R u128 Z1652 128),(R u121 Z2939 121),Z4046,(R u128 Z1652 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1761,(R u59 (R u57 Z3012 57) 59),Z4069⟩,⟨(R Z595 u74 74),Z2170,Z3321,Z4141⟩,⟨Z1018,Z2463,Z3832,Z1018⟩,⟨Z1426,Z2765,(R Z3955 u12 12),Z1426⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1865,(R u121 Z3138 121),Z4089⟩,⟨Z768,Z2252,Z3509,Z4157⟩,⟨(R u7 Z1132 7),Z2583,Z3876,(R u7 Z1132 7)⟩,⟨Z1556,Z2798,Z3992,Z1556⟩⟩,⟨⟨Z187,(R u101 Z1933 101),(R u59 Z3229 59),Z4108⟩,⟨(R u26 Z873 26),Z2276,Z3618,(R u26 Z873 26)⟩,⟨Z1202,(R Z2646 u123 123),Z3915,Z1202⟩,⟨Z1606,(R (R Z2880 u52 52) u64 64),Z4034,Z1606⟩⟩,⟨⟨(R u65 Z428 65),Z2050,(R u128 Z3297 128),Z4124⟩,⟨Z945,Z2385,Z3759,Z945⟩,⟨(R u121 Z1277 121),Z2690,Z3937,(R u121 Z1277 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),Z4050,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1799,(R u59 Z3024 59),Z4073⟩,⟨(R u14 Z602 14),(R Z2217 u123 123),Z3328,Z4145⟩,⟨Z1022,(R u128 Z2471 128),Z3858,Z1022⟩,⟨Z1430,Z2771,(R Z3959 u12 12),Z1430⟩⟩,⟨⟨Z141,Z1870,(R u121 Z3149 121),Z4093⟩,⟨Z791,Z2256,Z3563,Z4161⟩,⟨(R u7 Z1149 7),Z2591,Z3880,(R u7 Z1149 7)⟩,⟨Z1560,Z2811,Z3996,Z1560⟩⟩,⟨⟨(R u71 Z320 71),Z1958,(R u128 Z3245 128),Z4112⟩,⟨(R u26 Z882 26),Z2329,Z3644,(R u26 Z882 26)⟩,⟨Z1213,Z2677,(R Z3922 u42 42),Z1213⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z2885 u52 52) u64 64),Z4038,(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z525,(R u121 Z2093 121),(R u128 Z3301 128),Z4129⟩,⟨Z952,Z2411,Z3776,Z952⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2696,(R Z3943 u12 12),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1712,(R u121 Z2974 121),Z4054,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1829,(R u128 Z3091 128),Z4077⟩,⟨(R u7 Z707 7),(R Z2222 u123 123),Z3353,Z4149⟩,⟨Z1053,(R u121 Z2525 121),Z3862,Z1053⟩,⟨(R Z1441 u90 90),Z2786,Z3984,(R Z1441 u90 90)⟩⟩,⟨⟨Z179,(R u101 Z1895 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4098⟩,⟨Z811,Z2262,Z3570,Z4165⟩,⟨(R u71 Z1175 71),(R u59 Z2612 59),(R Z3896 u12 12),(R u71 Z1175 71)⟩,⟨Z1585,Z2833,(R Z4008 u42 42),Z1585⟩⟩,⟨⟨(R u71 Z361 71),(R u101 (R u71 Z1988 71) 101),Z3253,Z4116⟩,⟨Z897,(R u14 Z2345 14),Z3654,Z897⟩,⟨Z1221,Z2681,Z3926,Z1221⟩,⟨(R u128 Z1642 128),(R u121 Z2931 121),Z4042,(R u128 Z1642 128)⟩⟩,⟨⟨Z535,(R u121 Z2106 121),(R u128 Z3308 128),(R Z4133 u42 42)⟩,⟨Z970,Z2427,Z3820,Z970⟩,⟨Z1375,(R u101 Z2740 101),(R Z3947 u12 12),Z1375⟩,⟨Z1750,(R u121 Z2980 121),Z4058,Z1750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1755,(R u59 (R u57 Z3003 57) 59),Z4063⟩,⟨Z579,(R Z2167 u74 74),Z3317,(R Z4138 u42 42)⟩,⟨Z998,(R Z2459 u64 64),Z3829,Z998⟩,⟨(R Z1392 u123 123),Z2758,(R Z3952 u12 12),(R Z1392 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1844 u52 52),(R u121 Z3132 121),(R Z4086 u42 42)⟩,⟨(R u71 Z748 71),Z2240,Z3390,Z4154⟩,⟨Z1124,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3873,Z1124⟩,⟨Z1553,Z2795,Z3989,Z1553⟩⟩,⟨⟨Z184,(R u101 (R Z1904 u69 69) 101),(R u128 Z3198 128),(R Z4105 u42 42)⟩,⟨Z864,Z2268,Z3615,Z864⟩,⟨Z1197,(R Z2642 u123 123),Z3907,Z1197⟩,⟨Z1598,Z2856,Z4014,Z1598⟩⟩,⟨⟨(R u71 Z370 71),Z2023,(R u128 Z3294 128),Z4121⟩,⟨(R Z915 u90 90),Z2372,Z3665,(R Z915 u90 90)⟩,⟨Z1232,Z2687,Z3932,Z1232⟩,⟨Z1653,(R u121 Z2940 121),Z4047,Z1653⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1763,(R u59 (R u57 Z3013 57) 59),(R Z4070 u42 42)⟩,⟨(R Z596 u74 74),(R u59 Z2187 59),Z3322,Z4142⟩,⟨Z1019,(R u128 Z2464 128),Z3853,Z1019⟩,⟨Z1427,Z2766,(R Z3956 u12 12),Z1427⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1867,(R u121 Z3142 121),Z4090⟩,⟨(R u14 Z774 14),Z2253,Z3512,Z4158⟩,⟨(R u7 Z1139 7),Z2588,Z3877,(R u7 Z1139 7)⟩,⟨Z1557,Z2806,Z3993,Z1557⟩⟩,⟨⟨Z189,(R u101 Z1934 101),Z3231,Z4109⟩,⟨(R u26 Z875 26),(R u37 Z2278 37),Z3619,(R u26 Z875 26)⟩,⟨Z1209,Z2674,Z3918,Z1209⟩,⟨Z1614,(R (R Z2881 u52 52) u64 64),Z4035,Z1614⟩⟩,⟨⟨Z493,Z2056,(R u128 Z3298 128),Z4125⟩,⟨Z947,Z2388,Z3760,Z947⟩,⟨(R u121 Z1279 121),Z2692,Z3938,(R u121 Z1279 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),Z4051,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1813,Z3052,Z4074⟩,⟨(R u14 Z609 14),(R Z2219 u123 123),Z3333,Z4146⟩,⟨Z1023,Z2483,Z3859,Z1023⟩,⟨Z1437,Z2780,Z3980,Z1437⟩⟩,⟨⟨Z160,(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121),Z4095⟩,⟨Z801,Z2257,Z3564,Z4162⟩,⟨(R u71 Z1163 71),Z2592,Z3881,(R u71 Z1163 71)⟩,⟨Z1562,Z2815,Z3997,Z1562⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u7 Z1962 7) 37),(R u128 Z3246 128),Z4113⟩,⟨(R Z887 u2 2),Z2332,Z3645,(R Z887 u2 2)⟩,⟨Z1215,Z2678,Z3923,Z1215⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u128 Z2893 128),Z4039,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z526,(R u121 Z2096 121),(R u128 Z3302 128),Z4130⟩,⟨Z958,Z2414,Z3778,Z958⟩,⟨Z1341,Z2700,(R Z3944 u12 12),Z1341⟩,⟨Z1724,(R u121 Z2975 121),Z4055,Z1724⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1839 u52 52),(R u128 Z3095 128),Z4078⟩,⟨(R u7 Z713 7),Z2223,Z3359,Z4150⟩,⟨Z1056,(R u121 Z2529 121),Z3863,Z1056⟩,⟨(R Z1446 u90 90),Z2790,Z3985,(R Z1446 u90 90)⟩⟩,⟨⟨Z180,(R u101 Z1896 101),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4101⟩,⟨(R u1 Z817 1),Z2263,Z3572,Z4166⟩,⟨Z1182,Z2630,Z3899,Z1182⟩,⟨Z1586,Z2837,Z4009,Z1586⟩⟩,⟨⟨(R u71 Z362 71),(R u101 (R u71 Z1997 71) 101),(R Z3263 u123 123),Z4117⟩,⟨Z902,Z2356,Z3656,Z902⟩,⟨Z1222,Z2682,Z3927,Z1222⟩,⟨(R u128 Z1645 128),(R u121 Z2932 121),Z4043,(R u128 Z1645 128)⟩⟩,⟨⟨Z538,Z2145,(R u128 Z3309 128),(R Z4134 u42 42)⟩,⟨Z982,Z2432,Z3824,Z982⟩,⟨Z1384,Z2748,(R Z3948 u12 12),Z1384⟩,⟨Z1751,(R Z2998 u90 90),Z4059,Z1751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1758,(R u59 (R u57 Z3010 57) 59),Z4064⟩,⟨(R Z593 u74 74),(R Z2168 u74 74),Z3319,(R Z4139 u42 42)⟩,⟨Z1006,(R Z2460 u64 64),Z3830,Z1006⟩,⟨(R Z1393 u123 123),Z2760,(R Z3953 u12 12),(R Z1393 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1853,(R u121 Z3136 121),Z4087⟩,⟨(R u71 Z751 71),Z2250,Z3491,Z4155⟩,⟨Z1125,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3874,Z1125⟩,⟨Z1554,Z2796,(R Z3990 u42 42),Z1554⟩⟩,⟨⟨Z185,(R u37 Z1913 37),Z3209,Z4106⟩,⟨(R u26 Z866 26),Z2269,Z3616,(R u26 Z866 26)⟩,⟨Z1199,(R Z2644 u123 123),Z3908,Z1199⟩,⟨Z1600,Z2858,Z4015,Z1600⟩⟩,⟨⟨Z386,Z2028,(R u128 Z3295 128),Z4122⟩,⟨Z917,(R Z2379 u78 78),Z3670,Z917⟩,⟨(R u121 Z1274 121),Z2688,Z3933,(R u121 Z1274 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2941 121),Z4048,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1765,(R u59 (R u57 Z3014 57) 59),Z4071⟩,⟨Z597,Z2201,Z3325,Z4143⟩,⟨Z1020,Z2465,Z3854,Z1020⟩,⟨Z1428,Z2767,(R Z3957 u12 12),Z1428⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1868,(R u121 Z3143 121),Z4091⟩,⟨Z778,Z2254,Z3515,Z4159⟩,⟨(R u7 Z1146 7),Z2589,Z3878,(R u7 Z1146 7)⟩,⟨Z1558,Z2808,Z3994,Z1558⟩⟩,⟨⟨Z190,(R u101 Z1936 101),(R (R Z3235 u61 61) u64 64),Z4110⟩,⟨Z877,(R u101 Z2304 101),Z3620,Z877⟩,⟨Z1210,Z2675,Z3920,Z1210⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2883 u64 64),Z4036,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z522,Z2060,(R u128 Z3299 128),Z4126⟩,⟨Z948,Z2392,Z3762,Z948⟩,⟨(R u121 Z1280 121),Z2693,(R Z3940 u12 12),(R u121 Z1280 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R u121 Z2945 121) u123 123),Z4052,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1814,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z4075⟩,⟨(R (R Z646 u69 69) u78 78),(R Z2220 u123 123),Z3335,Z4147⟩,⟨Z1038,(R u121 Z2516 121),Z3860,Z1038⟩,⟨Z1439,Z2783,Z3982,Z1439⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),(R u101 Z1889 101),Z3155,Z4096⟩,⟨Z802,Z2258,Z3566,Z4163⟩,⟨(R u71 Z1172 71),Z2593,Z3886,(R u71 Z1172 71)⟩,⟨Z1563,Z2829,Z3998,Z1563⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u7 Z1971 7) 37),(R u128 Z3247 128),(R Z4114 u42 42)⟩,⟨Z891,(R u14 Z2339 14),Z3651,Z891⟩,⟨Z1219,Z2679,Z3924,Z1219⟩,⟨(R u128 Z1639 128),(R u128 Z2894 128),Z4040,(R u128 Z1639 128)⟩⟩,⟨⟨Z529,(R u121 Z2100 121),(R u128 Z3303 128),Z4131⟩,⟨Z961,Z2415,Z3780,Z961⟩,⟨(R u59 Z1359 59),(R (R Z2722 u49 49) u61 61),(R Z3945 u12 12),(R u59 Z1359 59)⟩,⟨(R (R Z1737 u2 2) u42 42),(R u121 Z2977 121),(R Z4056 u42 42),(R (R Z1737 u2 2) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1841 u52 52),(R u128 Z3096 128),Z4079⟩,⟨(R u71 Z736 71),Z2228,Z3384,Z4151⟩,⟨Z1058,Z2541,Z3864,Z1058⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2791,Z3986,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z181,(R u101 Z1898 101),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4102⟩,⟨(R u65 Z840 65),Z2264,Z3589,Z4167⟩,⟨Z1187,Z2632,Z3900,Z1187⟩,⟨Z1588,Z2839,Z4010,Z1588⟩⟩,⟨⟨(R u71 Z366 71),(R u101 (R u71 Z1999 71) 101),(R u128 Z3291 128),Z4118⟩,⟨Z903,Z2361,Z3658,Z903⟩,⟨Z1224,Z2683,Z3928,Z1224⟩,⟨(R u128 Z1650 128),(R u121 Z2933 121),Z4044,(R u128 Z1650 128)⟩⟩,⟨⟨Z540,Z2164,(R u128 Z3314 128),(R Z4135 u42 42)⟩,⟨(R (R Z992 u28 28) u52 52),Z2435,Z3826,(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1389 u123 123),Z2753,(R Z3949 u12 12),(R Z1389 u123 123)⟩,⟨Z1752,(R u59 (R u57 Z3000 57) 59),Z4060,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1760,(R u59 (R u57 Z3011 57) 59),Z4067⟩,⟨(R Z594 u74 74),(R Z2169 u74 74),Z3320,Z4140⟩,⟨Z1017,(R Z2461 u64 64),Z3831,Z1017⟩,⟨Z1425,Z2764,(R Z3954 u12 12),Z1425⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1854,(R u121 Z3137 121),Z4088⟩,⟨Z758,Z2251,Z3505,Z4156⟩,⟨Z1128,(R (R Z2566 u49 49) u58 58),Z3875,Z1128⟩,⟨Z1555,Z2797,Z3991,Z1555⟩⟩,⟨⟨Z186,(R u101 Z1932 101),Z3211,Z4107⟩,⟨Z868,Z2271,Z3617,Z868⟩,⟨Z1200,(R Z2645 u123 123),Z3914,Z1200⟩,⟨Z1603,Z2859,Z4016,Z1603⟩⟩,⟨⟨(R u65 Z427 65),Z2030,(R u128 Z3296 128),Z4123⟩,⟨Z940,Z2382,Z3756,Z940⟩,⟨(R u121 Z1276 121),Z2689,Z3934,(R u121 Z1276 121)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2942 121),Z4049,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1791,(R u59 (R u57 Z3015 57) 59),Z4072⟩,⟨(R Z598 u74 74),Z2214,Z3327,Z4144⟩,⟨Z1021,(R u128 Z2469 128),Z3857,Z1021⟩,⟨Z1429,Z2768,(R Z3958 u12 12),Z1429⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1869,(R u121 Z3144 121),Z4092⟩,⟨Z790,Z2255,Z3519,Z4160⟩,⟨(R u7 Z1148 7),Z2590,Z3879,(R u7 Z1148 7)⟩,⟨Z1559,Z2810,Z3995,Z1559⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1937 101),(R u128 Z3240 128),Z4111⟩,⟨(R u26 Z879 26),Z2325,Z3632,(R u26 Z879 26)⟩,⟨Z1212,Z2676,(R Z3921 u42 42),Z1212⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2884 u52 52) u64 64),Z4037,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z523,Z2061,(R u128 Z3300 128),Z4127⟩,⟨Z950,Z2409,Z3763,Z950⟩,⟨(R Z1282 u90 90),Z2694,(R Z3941 u12 12),(R Z1282 u90 90)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2973 121),Z4053,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1817,(R u128 Z3089 128),Z4076⟩,⟨(R u14 (R u10 Z653 10) 14),(R Z2221 u123 123),Z3339,Z4148⟩,⟨(R Z1044 u5 5),(R u121 Z2519 121),Z3861,(R Z1044 u5 5)⟩,⟨Z1440,Z2784,Z3983,Z1440⟩⟩,⟨⟨Z178,(R u101 Z1892 101),Z3158,Z4097⟩,⟨(R Z808 u78 78),Z2259,Z3568,Z4164⟩,⟨(R u71 Z1174 71),Z2594,(R Z3895 u12 12),(R u71 Z1174 71)⟩,⟨Z1584,Z2832,Z4000,Z1584⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R u7 Z1974 7) 37),Z3251,(R Z4115 u42 42)⟩,⟨Z894,Z2343,Z3653,Z894⟩,⟨Z1220,Z2680,Z3925,Z1220⟩,⟨(R u128 Z1641 128),Z2908,(R Z4041 u42 42),(R u128 Z1641 128)⟩⟩,⟨⟨Z532,(R u121 Z2102 121),(R u128 Z3307 128),(R Z4132 u42 42)⟩,⟨Z964,Z2420,Z3801,Z964⟩,⟨(R (R Z1362 u25 25) u28 28),(R u101 Z2729 101),(R Z3946 u12 12),(R (R Z1362 u25 25) u28 28)⟩,⟨Z1749,(R u121 Z2978 121),Z4057,Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1842 u52 52),(R u128 Z3097 128),Z4082⟩,⟨(R u71 Z739 71),Z2229,Z3385,Z4152⟩,⟨(R Z1075 u69 69),Z2560,Z3866,(R Z1075 u69 69)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2792,Z3987,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z182,(R u101 Z1899 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4103⟩,⟨(R u65 Z851 65),Z2265,Z3613,(R u65 Z851 65)⟩,⟨Z1191,Z2639,Z3905,Z1191⟩,⟨Z1592,Z2843,Z4011,Z1592⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u71 Z2000 71) 101),(R u128 Z3292 128),Z4119⟩,⟨Z906,Z2366,Z3660,Z906⟩,⟨Z1225,Z2684,Z3929,Z1225⟩,⟨(R u128 Z1651 128),(R u121 Z2934 121),Z4045,(R u128 Z1651 128)⟩⟩,⟨⟨Z541,(R Z2165 u74 74),(R u128 Z3315 128),(R Z4136 u42 42)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2456 u64 64),Z3827,(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1390 u123 123),Z2754,(R Z3950 u12 12),(R Z1390 u123 123)⟩,⟨Z1753,(R u59 (R u57 Z3001 57) 59),Z4061,Z1753⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p505409 ok505409)
