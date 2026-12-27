import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033172008) (lf 286725) (lf 286725)) (lf 3288719403) (lf 12765570287955625000986) (lf 17249067247)) (node (node (lf 1187975) (lf 125357748158536) (lf 1187975) (lf 1187975)) (lf 12685107357) (lf 123709622460577) (lf 3506473)) (node (lf 1269787) (lf 1646665) (lf 131957033566408) (lf 3211615)) (node (lf 3422855203) (lf 62128917192781) (lf 62129856946257) (lf 11543085063))) (node (node (node (lf 4630618117) (lf 125355869110316) (lf 4630618117) (lf 4630618117)) (lf 16040452263) (lf 68725718556749) (lf 3227907)) (node (node (lf 10805715085) (lf 16912449615) (lf 10805715085) (lf 10805715085)) (lf 12819325087) (lf 13134568226422340206660) (lf 3277117)) (node (lf 85837127663781805736230924) (lf 8560226109437932765320) (lf 62129722662957) (lf 3457381)) (node (lf 11611185285) (lf 123709085524113) (lf 9445818463007429755056) (lf 16107044871))) (node (node (node (lf 1368199) (lf 1597504) (lf 1368199) (lf 1368199)) (lf 97318457409680) (lf 123709890863261) (lf 3211535)) (node (node (lf 15944596496403) (lf 14362280022) (lf 15944596496403) (lf 15944596496403)) (lf 811075) (lf 130857454854342) (lf 3227975)) (node (lf 6375858207) (lf 1794243) (lf 139104396091597) (lf 3342703)) (node (lf 57727649128457) (lf 119311307415701) (lf 991350) (lf 15033171992))) (node (node (node (lf 9887797112474236461060) (lf 14362894422) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11584825526706189451290) (lf 105785658223678075989245982) (lf 3490073)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 125907571875973) (lf 57731273269289) (lf 3244369)) (node (lf 35736342732817) (lf 15906480325) (lf 69826438324271) (lf 3416479)) (node (lf 1053944579064430763) (lf 122060287959238) (lf 208915598770236) (lf 125354795368476)))) (node (node (node (node (lf 1204357) (lf 983080) (lf 1204357) (lf 1204357)) (lf 4228243499) (lf 1810525) (lf 140203773386943)) (node (node (lf 1433735) (lf 138551887888456) (lf 1433735) (lf 1433735)) (lf 16980091053) (lf 8302034753247350751392) (lf 3309867)) (node (lf 10404224882845128286226) (lf 44535120437257) (lf 7449960547) (lf 3318163)) (node (lf 11476967587) (lf 62127843385361) (lf 13577312605488510992464) (lf 1105984))) (node (node (node (lf 10000375941) (lf 138550008840236) (lf 10000375941) (lf 10000375941)) (lf 62126769446959) (lf 105180088500219139439820828) (lf 3326211)) (node (node (lf 11879587985) (lf 117661971955796) (lf 11879587985) (lf 11879587985)) (lf 1144019321196232862) (lf 13134568226422339960868) (lf 3309887)) (node (lf 8117288054694580748428) (lf 647245) (lf 68726792429613) (lf 3408231)) (node (lf 1368103) (lf 5839167571) (lf 811091) (lf 16912449543))) (node (node (node (lf 40133852209157) (lf 14362001472) (lf 40133852209157) (lf 40133852209157)) (lf 1378133375235407890) (lf 139103053717661) (lf 3326223)) (node (node (lf 46730922074117) (lf 126458870415456) (lf 46730922074117) (lf 46730922074117)) (lf 55530505183301) (lf 1071984270166769830) (lf 3424585)) (node (lf 14966595743) (lf 6241787981) (lf 139104127590573) (lf 3457393)) (node (lf 10920940892388331929608) (lf 120960574849172) (lf 2072811) (lf 983064))) (node (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 35738222026797) (lf 123710025162911) (lf 3326235)) (node (node (lf 14429642899) (lf 139654083887216) (lf 14429642899) (lf 14429642899)) (lf 7822338331541218279556) (lf 66527500738633) (lf 3391829)) (node (lf 53328528744465) (lf 8707854109071898083468) (lf 132507192090855) (lf 3539325)) (node (lf 33538393350181) (lf 999917878962077846) (lf 17249050861) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 11543248940) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 68725718605909) (lf 141304358904033)) (node (node (lf 1140957193) (lf 14362001487) (lf 1140957193) (lf 1140957193)) (lf 1564735) (lf 9445746396616225063072) (lf 3359023)) (node (lf 102814874558611) (lf 12101532526851584983048) (lf 1941739) (lf 3440993)) (node (lf 24741763391523) (lf 101553901283135817486237712) (lf 13577312604388730732592) (lf 1695879))) (node (node (node (lf 13221666949) (lf 13893058618) (lf 13221666949) (lf 13221666949)) (lf 35737416605713) (lf 123709890977949) (lf 3514795)) (node (node (lf 1543675923) (lf 131955623329876) (lf 1543675923) (lf 1543675923)) (lf 11806208975238779502624) (lf 129757741613220) (lf 3440961)) (node (lf 8117414157133615890572) (lf 745551) (lf 132507057873125) (lf 3359083)) (node (lf 10847144907794593103878) (lf 1744981) (lf 8523817079) (lf 327704))) (node (node (node (lf 40134926082057) (lf 16107044928) (lf 40134926082057) (lf 40134926082057)) (lf 12617810068) (lf 69825498701915) (lf 3277077)) (node (node (lf 14295408787) (lf 139653010145376) (lf 14295408787) (lf 14295408787)) (lf 55531042021381) (lf 66527500755045) (lf 3162443)) (node (lf 1318945) (lf 7315497029) (lf 1957999) (lf 3391859)) (node (lf 32438613270563) (lf 47834326425623) (lf 2089179) (lf 102265050841116))) (node (node (node (lf 918820095555379332) (lf 1597560) (lf 918820095555379332) (lf 918820095555379332)) (lf 68723570860077) (lf 53332690051153) (lf 3178785)) (node (lf 13745439023113) (lf 56630687899719) (lf 66528037642281) (lf 3539285)) (node (lf 123705863954589) (lf 909391) (lf 140203907735727) (lf 3441023)) (node (lf 90673421238059478307651596) (lf 123709622509769) (lf 2089087) (lf 524328)))) (node (node (node (node (lf 873787397950718084) (lf 13892943916) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 68725987057749) (lf 141304291786976)) (node (node (lf 5436088337) (lf 16107044943) (lf 5436088337) (lf 5436088337)) (lf 69823350956079) (lf 6913024035) (lf 3359035)) (node (lf 51129237069845) (lf 128107668906183) (lf 68726792478821) (lf 3539297)) (node (lf 55528088969221) (lf 132506252353741) (lf 9445818464107210014896) (lf 15033491552))) (node (node (node (lf 319495) (lf 131953878499386) (lf 319495) (lf 319495)) (lf 62126769446929) (lf 123709890928845) (lf 3178765)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 1441187618913386528) (lf 108203214782563847118798886) (lf 3547567)) (node (lf 2080595991) (lf 12175328519692063703106) (lf 130307900350637) (lf 3309933)) (node (lf 26940786663461) (lf 1531274456545771540) (lf 8523800663) (lf 13422362648))) (node (node (node (lf 24740152582149) (lf 13423370312) (lf 24740152582149) (lf 24740152582149)) (lf 1531963) (lf 69825364451415) (lf 3326231)) (node (node (lf 14295408773) (lf 138553766936676) (lf 14295408773) (lf 14295408773)) (lf 125907840344261) (lf 62129454243913) (lf 3293515)) (node (lf 53330676293663) (lf 14027432133) (lf 69826572574823) (lf 3187075)) (node (lf 96218878664867) (lf 12617996332616565440534) (lf 1144052859522465978) (lf 10469629980))) (node (node (node (lf 385055) (lf 13422420040) (lf 385055) (lf 385055)) (lf 68723839311901) (lf 1585320401323032608) (lf 3326247)) (node (lf 1261025489527685140) (lf 127008023060679) (lf 128108608659657) (lf 3539287)) (node (lf 123156108132496) (lf 1958095) (lf 9372026984762365821102) (lf 10469212167)) (node (lf 8707709976289488486540) (lf 123159866687688) (lf 1720444884563640382) (lf 647208))))) (node (node (node (node (node (lf 286739) (lf 15301640232) (lf 286739) (lf 286739)) (lf 3288719399) (lf 14967087323) (lf 17114718431)) (node (node (lf 1302673) (lf 126457259802696) (lf 1302673) (lf 1302673)) (lf 16980091067) (lf 141302345441441) (lf 3522857)) (node (lf 32437673631771) (lf 44535120453701) (lf 1925227) (lf 3244383)) (node (lf 2886000675) (lf 53331750395921) (lf 62129722695761) (lf 11543830572))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 51132995575837) (lf 3252619)) (node (node (lf 11879456909) (lf 16913129596) (lf 11879456909) (lf 11879456909)) (lf 17114325179) (lf 13134568226422340206628) (lf 3211583)) (node (lf 121506840682651) (lf 8560262138234951729288) (lf 68727060930637) (lf 3506533)) (node (lf 15369347237) (lf 132505178546321) (lf 974947) (lf 16107233392))) (node (node (node (lf 1630343) (lf 13422362688) (lf 1630343) (lf 1630343)) (lf 131953275027600) (lf 139103322218653) (lf 3244303)) (node (node (lf 46730922074131) (lf 138552827412566) (lf 46730922074131) (lf 46730922074131)) (lf 1614019) (lf 130857454854310) (lf 3342663)) (node (lf 10805829787) (lf 1053962173398220994) (lf 139104396091565) (lf 3375473)) (node (lf 10920688686960707141640) (lf 120960776315076) (lf 8121139304) (lf 15301640216))) (node (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11584834533905444192282) (lf 123710025195735) (lf 3522841)) (node (node (lf 47830836387863) (lf 139653412798566) (lf 47830836387863) (lf 47830836387863)) (lf 125908377247941) (lf 66528037642341) (lf 3260753)) (node (lf 53328528777233) (lf 13758931085) (lf 69826438291503) (lf 3441021)) (node (lf 1053944579064422562) (lf 999917878962077846) (lf 208915598639164) (lf 126454307012636)))) (node (node (node (node (lf 1335429) (lf 16912449576) (lf 1335429) (lf 1335429)) (lf 7449468971) (lf 53332555817045) (lf 1153061708313116862)) (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 16980091037) (lf 9445746397716005191840) (lf 3391789)) (node (lf 10404368998033204142098) (lf 57729259970569) (lf 7449960491) (lf 3342687)) (node (lf 11476983971) (lf 62128917192721) (lf 13577312605488510992432) (lf 1597575))) (node (node (node (lf 11074117765) (lf 139649520484396) (lf 11074117765) (lf 11074117765)) (lf 35737416605737) (lf 105181121531399715726917660) (lf 3350935)) (node (node (lf 14027071633) (lf 123159530176596) (lf 14027071633) (lf 14027071633)) (lf 35738356260913) (lf 129757943210180) (lf 3350935)) (node (lf 8117414157133615939732) (lf 630851) (lf 59930162339885) (lf 3424615)) (node (lf 56627600613411) (lf 6107603027) (lf 811059) (lf 16912539772))) (node (node (node (lf 22541666230281) (lf 15033172032) (lf 22541666230281) (lf 22541666230281)) (lf 1548453) (lf 139103053652125) (lf 3457297)) (node (node (lf 10182981046450943836164) (lf 131956428636256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 55531042054213) (lf 130857387475110) (lf 3457353)) (node (lf 10671579287) (lf 7315529805) (lf 130307497500845) (lf 3482023)) (node (lf 10920940892388331913224) (lf 990910679573102740) (lf 2072795) (lf 17046683672))) (node (node (node (lf 95118293049477) (lf 16107044931) (lf 95118293049477) (lf 95118293049477)) (lf 35738222026781) (lf 140202833862815) (lf 3391773)) (node (node (lf 14429708439) (lf 16912449656) (lf 14429708439) (lf 14429708439)) (lf 8412634141899923931268) (lf 66527500738601) (lf 3424597)) (node (lf 53330676293657) (lf 663631) (lf 140203907735787) (lf 3359103)) (node (lf 59926672416781) (lf 122060220711062) (lf 16980484285) (lf 139648446742556)))) (node (node (node (node (lf 1335443) (lf 13087637548) (lf 1335443) (lf 1335443)) (lf 91277957943850287122169894) (lf 51133398294557) (lf 141304224686305)) (node (node (lf 5435957261) (lf 15301640271) (lf 5435957261) (lf 5435957261)) (lf 35738356244527) (lf 6913040483) (lf 3178801)) (node (lf 120407060603027) (lf 12101532530700077023240) (lf 1941613) (lf 3473761)) (node (lf 55528088969251) (lf 101553901350691461298487312) (lf 141303419314385) (lf 14228185172))) (node (node (node (lf 13221798021) (lf 117660227125306) (lf 13221798021) (lf 13221798021)) (lf 62126769446957) (lf 139103053766869) (lf 3547567)) (node (node (lf 1812127763) (lf 14228062292) (lf 1812127763) (lf 1812127763)) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3473729)) (node (lf 1302559) (lf 876623) (lf 139104396091627) (lf 3391851)) (node (lf 15503515811) (lf 46734814781461) (lf 8121147495) (lf 11543085080))) (node (node (node (lf 79791760605864921497911300) (lf 983104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1564823) (lf 69825498701911) (lf 3211543)) (node (node (lf 10537312389) (lf 126459138850916) (lf 10537312389) (lf 10537312389)) (lf 97926090784102505085681668) (lf 57731273498697) (lf 3195211)) (node (lf 18144022470681) (lf 5167947789) (lf 62129856929895) (lf 3424627)) (node (lf 58827831877675) (lf 52232641372183) (lf 2089147) (lf 10469531676))) (node (node (node (lf 139271) (lf 16912449603) (lf 139271) (lf 139271)) (lf 68723570860061) (lf 1585320401457348688) (lf 3211559)) (node (lf 18143619768329) (lf 98530627489893313900199942) (lf 62129453998121) (lf 3359063)) (node (lf 123705863938193) (lf 1712335) (lf 140203773485287) (lf 3506559)) (node (lf 90673421238059478307602444) (lf 123709622493385) (lf 69826975096895) (lf 548904)))) (node (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (lf 16040468655) (lf 53332555767837) (lf 141304157569248)) (node (node (lf 5436219409) (lf 16107823216) (lf 5436219409) (lf 5436219409)) (lf 69823350956063) (lf 1876069) (lf 3391803)) (node (lf 51129237020685) (lf 128107668906181) (lf 59930565189677) (lf 3375461)) (node (lf 11611185315) (lf 123709085556881) (lf 8892402629997261095088) (lf 15301640199))) (node (node (node (lf 581639) (lf 12483231802) (lf 581639) (lf 581639)) (lf 91882494582086001678942224) (lf 139103322218709) (lf 3195149)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 565315) (lf 108203214755541699262988326) (lf 3178821)) (node (lf 4228112411) (lf 1679555) (lf 139104396091621) (lf 3211631)) (node (lf 22542605918217) (lf 1531270608053633044) (lf 7986798679) (lf 647192))) (node (node (node (lf 24740957921293) (lf 1597519) (lf 24740957921293) (lf 24740957921293)) (lf 11584834534455804051498) (lf 69825364418591) (lf 3375385)) (node (node (lf 954848892909928580) (lf 139653278580836) (lf 954848892909928580) (lf 954848892909928580)) (lf 112713432342661) (lf 62129454243881) (lf 3342667)) (node (lf 18143888220177) (lf 14832771277) (lf 62129856897071) (lf 3219847)) (node (lf 102816082665643) (lf 12618104422856248672278) (lf 2072701) (lf 13892812828))) (node (node (node (lf 647199) (lf 116561655005256) (lf 647199) (lf 647199)) (lf 68723570745373) (lf 123710025179345) (lf 3375401)) (node (lf 1261021641035644936) (lf 7896134315035445444742) (lf 132506789404873) (lf 3359067)) (node (lf 123156108116112) (lf 1712209) (lf 9372022478413690945710) (lf 10470088732)) (node (lf 8707709974640019669132) (lf 123159866671304) (lf 1720444884563509310) (lf 1695784))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874344) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 1810651) (lf 17114718399)) (node (node (lf 1433745) (lf 131954818023496) (lf 1433745) (lf 1433745)) (lf 103916399599773) (lf 141302345375905) (lf 3195179)) (node (lf 32437539397651) (lf 57729796874311) (lf 7449976939) (lf 3277151)) (node (lf 3422871587) (lf 62128917192777) (lf 62129722695729) (lf 12483354682))) (node (node (node (lf 11074084997) (lf 131952938975276) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 68725718556701) (lf 3260675)) (node (node (lf 10805715081) (lf 17046683727) (lf 10805715081) (lf 10805715081)) (lf 17114325167) (lf 13134550210374361710628) (lf 3244351)) (node (lf 88521223348365) (lf 8560262142083443769480) (lf 68727060930605) (lf 3539301)) (node (lf 15369281669) (lf 132506252353681) (lf 974931) (lf 983047))) (node (node (node (lf 1122313) (lf 647232) (lf 1122313) (lf 1122313)) (lf 3959840803) (lf 139103053717709) (lf 3260687)) (node (node (lf 15944596496389) (lf 139652339056726) (lf 15944596496389) (lf 15944596496389)) (lf 1630403) (lf 1071984270166769830) (lf 3375433)) (node (lf 10805829783) (lf 1679437) (lf 132507057627309) (lf 3408241)) (node (lf 10920940892388331929636) (lf 120960776315028) (lf 991336) (lf 15435874328))) (node (node (node (lf 9887797121271134789636) (lf 15301640259) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 855787295844155546) (lf 140202833862875) (lf 3195163)) (node (node (lf 10256777031044682629126) (lf 16107110512) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 117111747289221) (lf 62129454227529) (lf 3342673)) (node (lf 53330676293661) (lf 15906611405) (lf 110620845065368920025317422) (lf 3473789)) (node (lf 1417261) (lf 122060287959190) (lf 1711436585126035516) (lf 131951865233436)))) (node (node (node (node (lf 1597573) (lf 17046683688) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 68725987057755) (lf 141304359002353)) (node (node (lf 927837191354318982) (lf 14227767375) (lf 927837191354318982) (lf 927837191354318982)) (lf 139100905906333) (lf 9445746397716005126304) (lf 3457325)) (node (lf 87421711769747) (lf 12101532530700077023300) (lf 13355938164705535475754) (lf 3375457)) (node (lf 93469629776035) (lf 101553901350691461298487368) (lf 13577312605488510795824) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 13087752250) (lf 13221601413) (lf 13221601413)) (lf 26941055115281) (lf 123709890978005) (lf 3416479)) (node (node (lf 14027202705) (lf 125358553464916) (lf 14027202705) (lf 14027202705)) (lf 35738356260897) (lf 129757943210148) (lf 3375425)) (node (lf 8117414157133615939724) (lf 745549) (lf 68726792233005) (lf 3506535)) (node (lf 56628003282983) (lf 5704933395) (lf 679987) (lf 17046683655))) (node (node (node (lf 40133852274697) (lf 15301640256) (lf 40133852274697) (lf 40133852274697)) (lf 1548437) (lf 1826911) (lf 3490065)) (node (node (lf 10537312403) (lf 15033368672) (lf 10537312403) (lf 10537312403)) (lf 55530236715013) (lf 1908841) (lf 3490121)) (node (lf 12819095707) (lf 5436448781) (lf 139104127393965) (lf 3539313)) (node (lf 1400875) (lf 1761367) (lf 2072763) (lf 10469310492))) (node (node (node (lf 112711552966797) (lf 16107724912) (lf 112711552966797) (lf 112711552966797)) (lf 68723839311931) (lf 9371954918371161129118) (lf 3440925)) (node (node (lf 963857191810515078) (lf 17046683768) (lf 963857191810515078) (lf 963857191810515078)) (lf 8412670172895966150788) (lf 57731139051561) (lf 3473749)) (node (lf 53330676293649) (lf 647239) (lf 140203907735783) (lf 3383707)) (node (lf 90671650296583557193433100) (lf 123709622509781) (lf 141304224653533) (lf 11543085096)))) (node (node (node (node (lf 1597587) (lf 109962706092076) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 68725718605853) (lf 141304291885296)) (node (node (lf 3288473609) (lf 15302516836) (lf 3288473609) (lf 3288473609)) (lf 35738356244511) (lf 7181475939) (lf 3195187)) (node (lf 981886983952621714) (lf 12101532530700077006856) (lf 68727060930667) (lf 3490145)) (node (lf 24741763391493) (lf 123709085556937) (lf 141303419314353) (lf 14362001415))) (node (node (node (lf 73735) (lf 123157785346106) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 121510733455517) (lf 3178761)) (node (node (lf 3422740499) (lf 138552693194836) (lf 3422740499) (lf 3422740499)) (lf 1441187619047702560) (lf 1892455) (lf 3506497)) (node (lf 2214846487) (lf 876611) (lf 132507057873069) (lf 3539307)) (node (lf 15503581351) (lf 51132995510293) (lf 8121147479) (lf 524312))) (node (node (node (lf 79174032212100) (lf 17046683712) (lf 79174032212100) (lf 79174032212100)) (lf 1368215) (lf 53332690001951) (lf 3227927)) (node (node (lf 117108525670533) (lf 131956697071716) (lf 117108525670533) (lf 117108525670533)) (lf 97926681079912863791333380) (lf 57731273498665) (lf 3244363)) (node (lf 35736342749213) (lf 7315628109) (lf 69826572574827) (lf 3252619)) (node (lf 58827831894059) (lf 65427317907479) (lf 1925307) (lf 13087506460))) (node (node (node (lf 253969) (lf 16913031292) (lf 253969) (lf 253969)) (lf 35738221912093) (lf 1585320401457348640) (lf 3227943)) (node (lf 18143619751945) (lf 98531217785703672605851654) (lf 66527500509225) (lf 3408215)) (node (lf 88521290514576) (lf 1695943) (lf 140203773452463) (lf 3539327)) (node (lf 6936768500368374268044) (lf 123159866687700) (lf 69826438225983) (lf 1597480)))) (node (node (node (node (lf 4630585349) (lf 117659287601196) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 68725987057741) (lf 3187075)) (node (node (lf 82209907429036952849055752) (lf 983119) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 69823216705567) (lf 59930430971973) (lf 3440955)) (node (lf 85837127663781805736280084) (lf 8560262142083443769540) (lf 68726792478765) (lf 3391845)) (node (lf 125905692565667) (lf 132505178579089) (lf 9445818464107209818288) (lf 15301927012))) (node (node (node (lf 1122439) (lf 138550948364346) (lf 1122439) (lf 1122439)) (lf 132503030849709) (lf 123709890928797) (lf 3244301)) (node (node (lf 84672462880915) (lf 126458199326806) (lf 84672462880915) (lf 84672462880915)) (lf 581699) (lf 108203214782563847118569510) (lf 3227973)) (node (lf 4228112407) (lf 1794253) (lf 132507057823949) (lf 3285391)) (node (lf 26940786663433) (lf 12544200348022960848916) (lf 8121139304) (lf 14227767320))) (node (node (node (lf 24740957888517) (lf 14228676692) (lf 24740957888517) (lf 24740957888517)) (lf 11584834534455804051482) (lf 105784551419033653416149022) (lf 3408153)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 125908377215173) (lf 66527500755017) (lf 3178833)) (node (lf 35736342732825) (lf 15906513101) (lf 69826572574767) (lf 3375485)) (node (lf 102815948431523) (lf 12618104419007622332438) (lf 68726792364093) (lf 117658213859356))) (node (node (node (lf 647215) (lf 117661166649416) (lf 647215) (lf 647215)) (lf 11658900734477227884572) (lf 123710025179297) (lf 3408169)) (node (lf 1261025489527685128) (lf 8486430125394151096454) (lf 132506789388489) (lf 3490139)) (node (lf 1335331) (lf 53331750395977) (lf 1974385) (lf 327687)) (node (lf 8707709976289488437388) (lf 6376104027) (lf 1720444884026638398) (lf 14227767336))))) (node (node (node (node (node (lf 1106053) (lf 16107044904) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 14967070875) (lf 17114587327)) (node (node (lf 1302663) (lf 13422755912) (lf 1302663) (lf 1302663)) (lf 12684992669) (lf 9445746397716005191888) (lf 3244331)) (node (lf 50031738724379) (lf 57729796874309) (lf 7315742763) (lf 3293535)) (node (lf 3422904355) (lf 53331750363153) (lf 62129454063665) (lf 524295))) (node (node (node (lf 13221568645) (lf 11543707692) (lf 13221568645) (lf 13221568645)) (lf 35737416622121) (lf 68725718491165) (lf 3285391)) (node (node (lf 14026940553) (lf 17047347326) (lf 14026940553) (lf 14026940553)) (lf 17114325151) (lf 13134568224772871192612) (lf 3277119)) (node (lf 121508719763613) (lf 8560262142083443753096) (lf 68726792429645) (lf 3359079)) (node (lf 1026915284114751620) (lf 8265082710607389065360) (lf 974899) (lf 1106040))) (node (node (node (lf 22541666164741) (lf 1695808) (lf 22541666164741) (lf 22541666164741)) (lf 3959840787) (lf 121510330736797) (lf 3293455)) (node (node (lf 46731190542357) (lf 125359358771296) (lf 46731190542357) (lf 46731190542357)) (lf 1613893) (lf 127558852591782) (lf 3408201)) (node (lf 12819112095) (lf 5436448837) (lf 139104127590605) (lf 3441009)) (node (lf 10920940888539839889416) (lf 118761551593620) (lf 2089213) (lf 16107044888))) (node (node (node (lf 95118293082253) (lf 15302418532) (lf 95118293082253) (lf 95118293082253)) (lf 1548349) (lf 140202833862871) (lf 3244315)) (node (node (lf 10671546515) (lf 138554572243056) (lf 10671546515) (lf 10671546515)) (lf 125908377182341) (lf 62129454227497) (lf 3375445)) (node (lf 35736342700049) (lf 15906480269) (lf 110621361578709332299202606) (lf 3506557)) (node (lf 26941055131661) (lf 118761685827734) (lf 1711436585126035516) (lf 10469965852)))) (node (node (node (node (lf 1204359) (lf 102266124582956) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 53332555816989) (lf 141304359002337)) (node (node (lf 1187857) (lf 14228774996) (lf 1187857) (lf 1187857)) (lf 1135011022429847708) (lf 9445746397715736690848) (lf 3522861)) (node (lf 102815008792731) (lf 99135754491495030974873608) (lf 16040960235) (lf 3408225)) (node (lf 1351717) (lf 101553310987325458780586000) (lf 13577312605488242360368) (lf 1105999))) (node (node (node (lf 11074183301) (lf 109963645616186) (lf 11074183301) (lf 11074183301)) (lf 62125695672361) (lf 139103322218715) (lf 3449251)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 35738356162593) (lf 127558718357668) (lf 3408193)) (node (lf 8117414155484147122316) (lf 876621) (lf 110016382146554406048989228) (lf 3539303)) (node (lf 10846892702916925472774) (lf 6107619411) (lf 1666396739890462770) (lf 17046757502))) (node (node (node (lf 40134926016521) (lf 15435874368) (lf 40134926016521) (lf 40134926016521)) (lf 1351829) (lf 53332690034775) (lf 3490067)) (node (node (lf 117108525670547) (lf 138553498501216) (lf 117108525670547) (lf 117108525670547)) (lf 55531042086981) (lf 62129454243941) (lf 3539273)) (node (lf 14966579355) (lf 6241755205) (lf 9298240007368015970476) (lf 3359091)) (node (lf 32438747504683) (lf 52232641470487) (lf 2089195) (lf 94568469331996))) (node (node (node (lf 774704907479523460) (lf 983107) (lf 774704907479523460) (lf 774704907479523460)) (lf 33539064438813) (lf 1843297) (lf 3522845)) (node (node (lf 18143619768341) (lf 139654889193596) (lf 18143619768341) (lf 18143619768341)) (lf 1630279) (lf 66528037642313) (lf 3490133)) (node (lf 87046200935750735069642768) (lf 778319) (lf 132507192058031) (lf 3408255)) (node (lf 90673421238059478307651620) (lf 119311441764553) (lf 1153060608667254972) (lf 12482723880)))) (node (node (node (node (lf 1597603) (lf 11543371820) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 53332555767885) (lf 141304291885280)) (node (node (lf 5435957257) (lf 15436734566) (lf 5435957257) (lf 5435957257)) (lf 69823350956091) (lf 6778806307) (lf 3227955)) (node (lf 1286173) (lf 119310502125765) (lf 62129722712109) (lf 3514795)) (node (lf 55528357437477) (lf 132505178579145) (lf 9445818464107210014928) (lf 14362402902))) (node (node (node (lf 188423) (lf 126456320278586) (lf 188423) (lf 188423)) (lf 62126769446953) (lf 139103053766813) (lf 3326217)) (node (node (lf 82814444134824463330082835) (lf 139652204838996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1441187619047604256) (lf 108203214782563847118798918) (lf 3522881)) (node (lf 4228128799) (lf 876635) (lf 139104127639781) (lf 3244397)) (node (lf 1035923583015338118) (lf 1531274456545771588) (lf 8523800679) (lf 1597464))) (node (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (lf 12752044182) (lf 69825498701855) (lf 3277079)) (node (node (lf 14295474325) (lf 15301804132) (lf 14295474325) (lf 14295474325)) (lf 117111747322053) (lf 66528037642343) (lf 3260747)) (node (lf 35736342749209) (lf 7315496973) (lf 62129856929839) (lf 3449251)) (node (lf 10994736874783114616866) (lf 12618104422856248672326) (lf 1794235) (lf 109961632350236))) (node (node (node (lf 647185) (lf 17047249022) (lf 647185) (lf 647185)) (lf 68723839311917) (lf 1585320401457250336) (lf 3309863)) (node (lf 10330320810210796666888) (lf 98531217821735768159698950) (lf 132506789404901) (lf 3424599)) (node (lf 123156108132508) (lf 1827023) (lf 8855513644349823500462) (lf 1105944)) (node (lf 8707709976289488486564) (lf 119311374647496) (lf 1720444884563640414) (lf 13422362664)))) (node (node (node (node (lf 2483134469) (lf 123156845821996) (lf 2483134469) (lf 2483134469)) (lf 12819226795) (lf 68725987057693) (lf 3195139)) (node (node (lf 9731940489) (lf 1695864) (lf 9731940489) (lf 9731940489)) (lf 11732696719070832476190) (lf 59930162274341) (lf 3195197)) (node (lf 85837127663781805736280076) (lf 7969930299079227113608) (lf 68727060930661) (lf 3424613)) (node (lf 15369281699) (lf 132506252353737) (lf 9445818464106941382832) (lf 15436144742))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (lf 132503030833297) (lf 139103322218701) (lf 3162383)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 680003) (lf 131407277777063) (lf 3342661)) (node (lf 6375596055) (lf 1925325) (lf 132507057823917) (lf 3309935)) (node (lf 26940786647049) (lf 1531274456545656852) (lf 8121139304) (lf 14362001432))) (node (node (node (lf 42334217805837) (lf 14362001475) (lf 42334217805837) (lf 42334217805837)) (lf 11584834534455803985946) (lf 105785658228184424664121374) (lf 3424537)) (node (node (lf 17044108140563) (lf 15436021862) (lf 17044108140563) (lf 17044108140563)) (lf 117111478853765) (lf 66527500754985) (lf 3211601)) (node (lf 53328528777241) (lf 14832738501) (lf 69826438324327) (lf 3391869)) (node (lf 129204227498147) (lf 12618104422856248573974) (lf 208915598770268) (lf 123155772080156))) (node (node (node (lf 9961593105864873607174) (lf 123158724870216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685107373) (lf 141302345490593) (lf 3424553)) (node (lf 1261025489527668744) (lf 8486466157489704943750) (lf 128108541542600) (lf 3277149)) (node (lf 2617548835) (lf 62127843418185) (lf 62129856946281) (lf 1105960)) (node (lf 1433647) (lf 6376087579) (lf 14093884494345342271550) (lf 14362001448))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4a029c03500a50bde01d82f685eb00ec17a42f380760bca1c7c36b071d0e361b5839286f30dac1c640e5806e0392174c37912cd015616182e8807b00f402a437386e60e9a076c03f01d906de02081b688db0de42bb437786ee11b2175c2c305d515e61bc857885ff0b1417f42fb858a0bea2bdc3790af50bf616282fc804700f4011414f86ee053a511c559092612e2322c64500fd05ee002817b0ca524ae22e833912561c0230fc61f000928861658310943f13ac27888d4943b13dc26046998eda1a620a3c0a9028d286e27a85c29433119c488c39f07e2121a39dc76d122108f611f823d0119199e16383b683bf077c0c646218216001431086668da70ce42b286d30eb61cea50bc03f0082095a50ac95f0bc51e16418878486b70d6c1b2859c926716cc4994a138a7e12ca508c45b08b224b2507c3b3076d0c0e239830307ad0fa617c83e88c8b1cf432249ff8a8a1672287c9ff0a1d0bb616182ec941b13ec2b6859e941715ac29a859c9413119c1f883e4940f0be41f043b38b520ecc2524a0587520ee2287c59f0b420d942878342940715442fc49978b62265a500c35f06b60c72264c0410086132248bc7f5122e1f324fec9fd09ea137440249ff85860b1418e49fd8fee137c44149fb8efe13d43c649f9854a0a9c04649f786f20dcc2cf43dd87520f724fac3850b2127ce27885be93e313f425547858f0a02324f7c5a70b8127b627d84c293d70ebc22783d693d31d8c2ef46bd8eaa1af237bc56d098118be23a862f0ded008e052802300a9279e20f85e28db71b6c19c49e584fe09424f1c1a904ad278607e89830571277e1f783c493bb09b42f049db8e2211e24ecc41907711ba637483110ec21b1a4d3c2cb134d275e2d683b893ab17944afc95f0771274e0d584ba927f178449185908e430bc425d46938d2601fa0afc15f08f1198649f87208433086433046638a3e178232fc7570cbd18ce319866293a3138c2e246418c8201fa4e7c8db139b1714275880c937b26f444549cb85e2272624984b6843f01b40fd421d80da04bc0c481f91312087410f8256929f171c47685c7101a253c46d89c789d617124dfc391136b01fc36e87590c7d253e2e389bf111621dc453894f0a8e0b644da49c5810a06224e1c5b50b8526fe2e389bf11d9270647f81ca8cff1d5c33f49bf8b8e26f64b0880c9377068c12849b986c612c24dbc4f7095926d64d684aa9367031c4ce4925924a11e24d8c1cb056e23fe47f867e935f0e1423c49ab84d626aa4d6c4cd0b891b5636a83389357057415a4915922a1ba24d4c71d0cf9269e24984a0934b0b2c27284a8934705ac07c4989817626224d0c4a50b520eea4cfc2cb077d26760af899893370b1c1df499980a203fa4cbc5b311c526562d9899389ba170a4c8c2e30961263e13482b28daf1bfc313c3390c4e1b5a4c6c06d03f9262e10e818b03c526260a58114930f13ac2e1498585c212ba4c1c8ff0cbd26062c7830d0aa20bbc265497f85f213e426346f3920a0aca338c16b124e178230ec433079108363b686f282df02640e281cb041a01fc31f861d0ce21b740b78051071d25f603f829f0c8a1cf4353497b85c60f0a4bcc2dd09f212ba4bbc5b10b8125d62b484c092e7118c1f0496d8a6212aa3ebc96d0fae1f924b6c5c509e21f323ebc5c512da1f5c2e084cd0b6216cc2da87eb0fc61f744b8c56d12df0be4260496d8b8a13d43e6496b85ae0f0a4b4c5b10b7d259e054821b01191b4630e86d1067105ee3ad861e82ef05dc041817a880f141428484a0829f053c203846c92cb0ea41ed49638b4e17ea4b0c4f50b89257e3b186eb8eae1baa4aec2dd0955256e17c83ea92b3044405e49578da60ce2316c2b90b821abc2d2862d0dd20eea4aac4490789254e2e685d311dd254622985fa929f17242e58342929b16d42e0494b92421d724a4c1dd03ed19ae3b0866a928f121c248814902e925162d985b50f8a0be43df494385f20f9a4a0c5290bc11a360f9868d0bc124fe3a58764927b0b7425746ed8e421d2c37642198e2e1d9a0a3c219028e0232337c6330cdd1a363b2874b0d1924ee3a2871d8ec21c72317c62f0e2124e61d483ba926f194c332c75b0cc91a2e3b0868a9213242438e46858eb61a1249ac4d10b7d217642e80189267135c2df49318f26223c046471f8eae1c7a416c82d0f0a0062497c9210e1924b603f83390c8224ae3ad86d2925310f41e24927920a0ae2492c6b50e2b1c5c38a475f88ea1d7c3b0870e9247240c3a2491992421d0a3b5c9190ed51cae3ab872a92431db43b5491f8e561d5c3b8491d82ba0ae248dc7710eae1bda48cc76d0d59245e2208431068524563b0865c8e9f16bc2f1874f0eda1d72489c4250bc524463a785ae8c6b01fc029863f0eb218d2487c0d704a11926361862b80fe18ac32446ef8a7e068c25646318c621bba0c4c1fd03f206240f1490d82d6241a485c905056924263b086ae920f0ad42f189058d5e240e3b0875e92030e9424647278eda1c9a004c0090026069a47fc7570d610176090811d00ba041408188fd800a01fc30f875b0c8118f6090811d00c6041431e8623800a1886311862091f71d2c39046b78c661ada47cc7610dd123de05f825091eb001419c86210eaa1b52349c63f0eb21a4a479c17302e20232207c40f089e11d2478c2dd0785) (ReplayFast.packedGroup 6 0x4841df8479029b015c163837b06d102de14485c9113e172c3c9806d026204b4127885d019a262408a821f029a062c12b40938f9220ec44e87a5116621bc11b821311ae139c0fb882704d2292429081970d5e1ac435986b50d161c7433f869503e607bc25184a9038a16441a6809303a2073c2d585a909260b440d886730cee18ec30f807f00c2030405b41f78426235c27382370afa1f2441d889f11660a2443687e704d6057406382b90d5a1ac4490865f0cfe266444385c70b92172c4a785e90c321e4c14b8395149a07dc5258243099615442fc85fd0b72113446083f107c1090e18c82f9091223042268a3483ef06a40da81b3038a078c0c781f703f6028c1214a4b8986131c2a882f90bf224662dc88c090db15f4144889f0b92172c2f4879300da04c4096824f019a0454436808b0106090a2adc297044715644b382159232162a109c2370afa1f2441d889d0f4a22cc4378215104e09a452486ad0d5e1ac4335865f1496063c0c88a4f04460a2c3f3815d018e266444384f911be2884476860f119a21dc20d80ff00ba06ec0e782930ab6084a111c4cd0f9208dc35886c90cfe197c2be889f04a202fc2e485e90b8e172c4a784b10f26288416382d911be221c0288311039203ec17781a901ba095c26582230af1293e3e48a4b031e17a42564a4b846e09a452486b10cfe21d44438a4b09f2237c510894e949b288446f4a4b846e2924358867f10ea221c44f85e90b92172c25582d90f25292613487d505720a5c0b588ed0c1e233210ac89f0512068c2a482510b92172c258879300620d8c0fd81fd042a078c12180130106045409680da82df00340b74a47852e26aa522c1050c3d290e0f981ef00c2074c3688638948306a4430c0dd04ad02de08280df016d211e42388608f3300343cc4a3f806e00d407d4a2994520f9a51ec2ef0aa2130251dc2990536189251cc3910da21b7251bc71d0d8d28d62dc85fa94670a5c4a84a31832e128a517c0b901d920b611b816b105a0ada516c8f9144d28ae106865a927724ec2c54a2981d60ddc1f04a27818e106c1dc482d8d6a1c5435886c90cbe20b2512c4c1098e08842bc491b8bee246c1eb4a21852e27de159876b12cd263e1bd848c92a316e44a849678b6e15642fc49578c4a1b0417a47478d921d1a48bc4ed059626823cfc00d0f3d1ede2a185ee8f2700343c9454d913e15343db48f788a2115c4964877809605a407f487580a213cc0e54871899a13cc26082f9110d21b644f8251131a005c42e4869808e071a36cc00d0db1219e00a86fc90c70eb41dc4861802e0054006873090bb034c066873290b70e04496485985de01442768a208a9b17bc2e485cb0a9a0032420c131025a033408a482d82d620b236cc015002e1b62416c05109e60e144cc8315076a11e2409c22b04d21a6c15981010d5e04b4345805703e51a6e11582690566097434d86ae8feb063c47b47d58456263a3dbc5ef0b92172c2a687928f3f005c00a882c8f33005c00a870682df005c0b74793802e00543994791845e16423c7c36d0c920bda3c5c4af095a0d8402a4789930603fa31fc05b070e18fa3bdc19703951dde2b984c08edb231c27588008ec30e9430884908eb70e9430885a08eb3175400b4757880a111c2ea80148eab122c244839f0c290a861b283610791043e08782a104c91d4e24a873a8ea3125c39d416f802a1d2a038c02d00e104de09b816e80331e8c00c47498f321d2239ec7ab0e791cd63bb87348e671e9c39947318f121cc23a5c79310b91c5e3cb87168e131e7c38447078ef61c1a37ec79d0df91bee3d786fa8dc71dfc37146d98f061b62369c78d0da50d0e3c883428d571e3c35542c580860b1217fc37505fd0bee1ba82fa85fb0dd417e42f786da0bda17ac36d05e90bce1b682f285ef0af417b42f5857a0bd2179c2bd05e50d0e3c58342802f005c1a1400d801a0d0a00ac0150685006643680188e93218c00c473d90ea006239ac7b700311cce43880188e63210400c471790c20062384c86900311c1e3ea80188dfb219c00c46fb90ee0062371c7f500311b6640980188da7216400c46ab90b600621a0c34100310b16162801886770cec00c42c385860062314c6ab0c5119e635586788cd31aac33446598d56196231bc6ab0c6d0ce6384833880ff1c2403f46cd8e121c1a002c73d00091b2e39e86e284931d5412446758eaa19d232ac7550ca91b063aa86c08c871d6c32146b98eb6255a30fc75b0c3d1a7e3ad869e8c771d6c31d46358eb218d2341c6b90d051a3e35c868e8b5f1d5c2d746c98eae1b22327c7610c9d192e3b0864a8d371d8434d46478e2e191a05bc717016d18fe38b863e8d2f1c5c366409d8e96027234ac74b0e911a463a586ca8a1b1db428644018eda1002109c76d042516be3a985ae8c9f1d442d7450d8e621432326c7350a19192e399850c88031bec20046478dfa100219cc6d90671092634b82488c871a5412442138d22084a05bc64f016d0276325809c8c7f193404e407f8c8e01fa31ac63f00fd1896321807e800b189400246298c5200120b7c36b02dd0176137805c8a1f27dc287457786e21b4a2b3c0350c6915963fd891688c30dc42b341b1807206c20d7c039035d0e461b5839085ab0aec16a445f86e2159222ec36f08c10e9e1b7845c87270dbc22f42d38576)) (q (ReplayFast.packedGroup 6 0x13d426f83a1099a027c2e0435192ee1b5a15fc4190bc627bc3ae87690ec61d9c34c86b70c661bac38a82bf0b82295c2d28a2713b20edc3eb80bf018603241a8812b05aa040435f86bd04c2097439b8507041214bc4da81d10f0e18a230dc3a1129a186a3d6c4eb09ea137c2788aaf099a17843ae87690ec61a6435b86eb0b82169c2d285b1013e0afc4ea80bf018e030c06487d702560404130825d04122a8441587ad10aa22940e88a8d136623f2550c5e10ec617042da85a50ece1c5437587690c661adc27884df09ea133430d8a9394ae26d4421884f12e325c442449b5951a26cc0b58ab3149626d23aac22b0ce1027e2da85b10bb6109420c87d70dae186c30b8997111623141cf83f105f21d544b9831d064a11a442082e1013e00f230dc6110c2b22e443f897111910e862ed87a31136186c30a88d5110a23742e085b5154222fc0da846707e20be424483e307422a4a556c4eb09ea137c2788aaf099a2ac42f185e10832144c5568ab50dde2adc4bb88da956f133444088d30eda0e7c2b68596956b25dc37786d6955b23544428aad11b92ac627584f509be13c455784cd0ed21d8c3b386b70dd61c542e085a50b6216d4558884d1126235444a879d0f36234c46d88bb151a21b44d9856d0c6a1b74559876d0c2229e2559c16b083211e41db834707212ac60d189bb017e0eec16384ae955f09b4138884d1086213c42888110a7e2ab60d18a86955702fc4dd4135826a04fc23a4a7b94f6187a327c245092e193a554c247075a193a553c20f040e0712552c27312252a8e1cf8a0c9543221445f897f11b91f4e36a84970c451de63bc87d312592a7e2b68a78950b119c5424a9d84562a6e0b582b89533089c14c82b28d0b1a143204a9789f62a560d984c293431c7447c82d103322682549c0eb0119299e533825a8e7314bc19c8738952315842fc4a8f8f4221ac4964a8d846a059c15c48c78fca0a1c41247df8fbe0a1c40f46d791aa231c30888da88531b5c2144a8b82720972544c4210a46177a52bc36b06de11ca15fc2bf05760eda4cdc49714ad177628985dd133612c2543c4f9095928fe51f89f1125928d644988650f3624b202ec05d148a28d2542c3f1091528d651a880a9507013407f4a8182ce189253fca6b01f929f627e805494f706440e881ef03da0d5c0304a7988ce24044fc860a94eb011c0cc81ca948b01745228a7509be238427888e709ea22242668a7912ee23ba53cc6f705f229de4a688c294eb171402e4a73839605fc0e44a718a16075a537c04b14db06c40e44a6b94820722534c0c311e9299e123862294cb26d41c748a39146005c00680150e79223e0b582b482df223c0b74a638da222c252ec2c70961219e52e886694c308b40e54a5f8096056c07f4a5d8a76151c52dc89b002e003400a801890cf235444a8541002e00344334a59873e1232516c5c10d5e16945164a578326128a4f1c29113c52956025816701fd294e1358165056929460cd898d002d21660bf81b0885721641dc834f0855155e30f86230c82155c36a4a4f852e1f52526c40b08e9292e01b803501f929261c88478948b017451ac977129d28a6307860d11951d461a48347077d1b4627885c48d771b6c36886290d7609143a882d48dff0dac1b78476869f0ee41a783ba8857189c37f842a88030eac083841310b210024f8c2bf05760eea4d9c157052a0ad2436c22705260aca42cc3ab07fa0ee2409c3ab08161144200417b82f6039234dc6350c821aec30f83ad07720eec1a782d48cb30dc41b785f68bd709142ad409388ae024a2adc193092e0ecc39d405d80ba20221cac7fb001a005c00a86e2853b0a5c4b3405d80ba23aa121c675036105362ac85b70bed024e14e85fa80bb20ec44f889d0f4a1f24459886f0126053447281f704ce0a241458853104e1f9c115815d018e0ae435686af0d62248433588f90cbe19fc4cc88870b92172c4a785eb0f260a5c1cb821311ae065c12181c5039606a4025839511be16dc0d681ab0bf60174226841b091a23321cac4fb1495090e26684d50b2e168446f85510ade09042fe85f9089a16944808a271199084e16c89f083ef227c2f785330a82172c3c9414d9076227c3e488b30b92172c4a7879303ee099c144828b0bd6214c41387e7046e0a5c510815d018e26ac46f86af0d621acc345871d0cbe1a544cc8887016e235c2738521032e16440f9814d095107de41d80930b92227c2e58793129e17bc2a685130a8e209c46b8853032e139c11787a510de0a5c134855b0faa1abc358868b0e3a19fc0f981ef0952128c0e281d1039e00842d581b110261a6c3398a450fcd024e0498852816f0b6427c84aa812720ec44f889d0f4a1f24459886f01262394309860d119a23b414b80b7104e08ac52486ad0d5e1ac435a89210cd6197c33f86c90e2a28cc46081f70fce0a2c2e485cb0bd21e4c1a2821311ae065c121839511be16dc26a85f90bf6072c2af8563009623da1cac1b3072a133427d81cb00a2221a1caca4b098e2164443424390ba0944098802b034d084e3d3821309ee13f417e83fb1451084e25684ab033e0d8c42e813083ef09a40b580c7083626cc4d18877023a048423c8103020a017c1c880e50cb21b9205bc16b1076227c2a185c90b961e4c05b87e704d6031c20d89ab0d5e1ad433588f90e2a) (q (ReplayFast.packedGroup 6 0x2c2e1f6843b15092c2644f85370a8e1e4a299c89f0a8214cc3c949b986ce26e2137c26f04b92c1e143890e960b14642f047d3892a1f4a581c4150bc52c06102847908ea026c0a0862495ff171441d4afd8cea1892103c207040612e257dc4f709552be627b86ee95ef15a44b74af390762bc42d985b50b6220dc419883f15ea20e42b684cd107625bc5794af5907613c43f74af3905e13d43f74af18b8220ea577c4f70ded2bb62d98aeb89be16fa574c94b0bf12b9e28e85e08447133c1114ae592062b8e20c85e295c3157c4964adf8ed6223a56ec6b70df12b6e0b5841908e924be2fd892f08e924a606b8928842b08542fc4ad981f62b5e06180c90c3d2b56208892c8e8f16443a3831495a702fc07b4a37920619f2186c4a1146e0c32568c40d0bc52b3e2f185e106aa103436a4455846a05b415c444f88aa113c49642218442182a566c299053624b2565c5150bc12b262ae855512591d7e3af85e2958f24842fd4ac58a3224b2561c2b5130603f2558cab10e1d2b060c78aa2897b156414c81ad12ce247c25e49c9899e16dc2ac89c89447133c51149cb8b7215644e54abf84ee0aca55ec56d09952aee1c2847695730ea41eb4ab7853208a415b485b8716216a55ac5a9094d2ace17884b6956323e41dc4aaf82d60ada556c4b70e561dc44da4a2b8e4a1a0c43a491582ba0ee448a80f887b70f6c51580f88e271ac415846918d221c4a551c23710e927064e082b89543056415a4a9f8d2a1aca4afc0c7084a257c5524a95920a1782549c39706d11bb616584ed133e1bb4254413b823a048409d80630c761902324c4b9096e06b43244a8f8b4a289a324c64905e52a161e183c500620baa53dc439073212424ffc3c706be0f12062c047018a03fa47ec0e301c223f21cec23f073a27fa53cc46707c1249e49385e694af028c4204a3d8bc2248c2c54a13858e12aa4f7c9450a52276647d87650bc126d62dc84530bed16262f089230b11090628f824092e316e4106892107ae28f42fb4823831e070a2adc4190bc61d8c38f86eb0eba0b2c276899f10461e1c1db85270a3216b42d283ad07661b6c2ad81990c5125162948a30923b0eec48a80fa921b068c5094823859613b440fc4a10b520eda3f2c25d01661eb612d825d0a0e042c33486da8f3b031c0ae89988f0f0eac20887838412178a39bc525045e24fa35fc0e91285199e20c86bf0bbd186e11b891c82a7040c0a9811c874310641d0452f8d921d8a286c41912190e86136816b046e0afe49385e2848309b411b8670813f171426684f509be13c404f8837107220bc1208977107d090637b82f902272534419409f8b8a13c426f84f5099a14bc2e284f109be13d4266811300ba171426684eb09ea137c278809f0cce0e8415f82410c3614342e0461b8742176c30b85c1099316c42da89970f5e229c44588c5073e0fc44bf82f9036613041928973063a15a401382c305b200521a8c97711c5090627884df09ea13ac266861b06a2170426685b50c2a09044fe8a85117909062b682410dee132454a853d0a620dd453c887d14b2119400a800d05890d4626686ee857f133427584f509be13c41d0866706a20afc2e043a18cce22141d088cb12ee23a454286d7929a22fa35fc7630dd60efa333c2670b8225dc2d285b50cce210c427885112e22152333c4190bc61d9c38a8a570ec61bac3b486330d6e21b44da409f8b8a13c426f84f5099a027c297c8b1115e21ec4bb88b70b821bdc2da82f9115114362d885b50dad08263b186eb076d027e2e284f109be13d4266809f02271ee43e287c7022625dc3e541138dee25142e0409f80ba171427584f509be13c455784cd155a027c089852f0bc625dc3ae87690ec61d9c34c86b70c661bac38a85c10b4e16942da83b9017e031c3eb812b0202098412e82090a1a215445289b50dad143627584f509be13c455785e30ec6170437585a5077202fc06387d70262015c1db82c70b6a1da434784cd0226199c15f850d0c2a09440c786bf03e6144c25546bf844a08ac4218aa3109d199e2f1875d0d321d8c2e085a70dd616941dc80bf018e1f5c095810104ba098410485b50ece1c543b486330d6e13c426f84f5099a2a4a297c4cd09d613d426f84f10226109420c8411084214bc28985c10b6216d436b861504821afc4fe42418ada130c2cb8599074a085c120452f89d613d426f84f1155e17843b486b70d1e17043eb85b10b6a1b5c29788431096199c424452f951a26cc29746d791a2222c462839f07e21242297c86d09be13d4266850d04561f54148852f13fa232435fc8bd0ccf119c52c452f8ada1bdc30585d10a5e119c235885f11221e54420892d00ae074c0f8452f90fe0be445c450d8f06206440f8823153e207215fc5b50b6222543ce88d30eda236c54f88ba82272abc3d0886b1132214441288d5110a08ac08985e30ed21d8c35b868f0dd62a3443689b30572170431a864102ba169431c83b90186032453d411391ba25dc474889b0f46109420884210fca0afc2898a87095602dc0d2819f0586033409581130b9e005215fc97711321e842f0875d0ed21adc546886d1366170403f8a8f0b461cfc0e984610a19027e02e85c5155a13ac27a84df09e22abc26683a10f5a144c15f8351013e178c3b186eb0b8212ac2d28666813f01742e284eb09e2) (ReplayFast.packedGroup 6 0x12a25c9c577153223fc5534211842215dc2fb4a5394a61dac5194a8b8d6e0aca0a7c0e9017a053c59647e595161f925c8c16b083214342f9875e96c303a45b080bc93b71bac1bd89da971f0094019832092ab035c4aa4919923223b2257c031095d2e16006801717092e362e785d1002d2dc62898b7110f9227e01c889e8a7314e425842d9874628320fcc4f905f20b6419141e383c607e25c5c8270a8a14d43c94b898a7a14c43c94b878a9614e43c94b0996122a1a5c2c0150e692e0e0068015002e1bf25c0c4390f25284e2e882e6898f06cc26349e38a26284a4cbc2b313c6070a49bc99711d9112e09c8936886f10dc2258792917b2e042d985b511792e0646085bb11bd0c5e1e2831707911fa615182568f330ec43cc87e8897f04ac0978145014205e21cdc01500310d761cd835d06b2023425580eb097e095a5bfc00d002a005c38b4b7d802a003400b874890c306d44304b7b89ea13ac44042e785ce0b8c1a18b79802a005c1614b77802a005c006870896eb084c3c94b738ad61e4a06ac44701a92dc645e88bf16df0e7c5b548a9915222ba52cca59028e182a5b6ca0b0f252dae2b684fb0b2d22c62788615119522a645488b116d30be45774b6789f61bda442c4f509e222125b2c8db099223a25b1c2fd07c10dd61198a9a821f0dd4087479f86ea1e7a598c37516611f661ba87d8801b0dd4006401586ea00523abc3750ead005e1ba8016828f0dd40a349f986ea27e211ec375047902361ba808c91e70dd44794b61829e0f9206ac0d505ca0f2a5afc2e316bb17542eb879296b70f0c01883c4886710cc2228792944b147c2c44a018b922892201c83109f60be41f08a0108061e4a5acc3ef11e12d5e2e485cb0f2528c62d1852109ce28c25aac54d16a710fc21785c90f2524de059810b126e0392052c0a5007925fe4bf825507d12d4646f88c1110e25fc46b4b4d91661f9c22488ea869311d41a48476916b195407247e9916a1fa4223843511451e662248433088a1e622b3c01d0acd2d2e33a8a3a969305b411c82b88ff700cc175437586ea1fea5a3c2330a4a28f2586c2f107ad194629185e680d7034c035812e8197148c21385e6800b001432880ca95fb0d2449649ef84f2186a44fcafd0361008e011831e86eb227c36883749137063c4e043df81ba0f7a44ac27713dd0dd644d889f0ff617042e2837509d62252453c1a313c9225e01481fc8eb313342df457981ba0faa0dbc1b704ad0dd61ba85b10b66229c577889683eb16cc2df419d84ee2afc4828940821f15e414280110bae07745a3819d0eb2174c0878b4b168207d4112819b03f6063428981a9169e2c3446e8b0f95da2392586cb4d161e1d0c3938b4915da23b446b85b716192d3e406896910112d362c58b0f96922bb42ac88ec927724ec58741f5850a07745a381f4969708f42a281f89693237c4cb85be8eb3175c3ac4b3f89ce06641688b3e8af307740d9819b0319086e10d857883eb066c0fa4243848628ea5a1c8d711ca147c475419d833a2d0c0fd4991833a152c4c84b438a722d0a5a3c5d700da1d625a2c19b160d2d0e2a5801696832d045a188d309b623525a1c4d509ce23725a0c803100e133c4024b3f8a3e12a259ec8ed119a184447249a181922682431c0c310c524ee2ac893a967701b40fc45998b3e0d742cc4b3985fa0faa591c1a3160d1a3629481970d192c060cf8250842317ec10885f682d305a402580fc95f7240c2ef4a7d896212b41af8a7c95ef02c40724ac98c8a195c0724ac7911e2b1c35649f1960a17842f18527081a24b24d2c53d0a62228a389c67f0e2524564d489a48f3f0f145918b208ef713b43bd44738de21c941dd87f5094910ae4f8842a8607031c48a42f58ba6173c2e8879e813310642f1875d124226d410683a90b72114c1eb87630dd60edc3b38715060625441088965027a0dc401b847508e6026431286c105ea0d1c31a86dd0ab20e4235dc2bb0d751a6e4f8869a88570dbc215455786e2155a528c6ff160112f62db84bc859b0aec1664a1186e22b2242dc36b10b5113e1b7844e91fb00dc47e48f786de28423ecc28714a11de61b788f68c7f1f643bc416382c618fa438c4f110e1098e122826284e709cc4f349cb899e272a4d3c4d3134d084e29e82128f1f00ec3c7483189f62bda40cc53b15f51b6640c86d88f3f20c43cf4793913e1e4a038c36300e10bfe02182fe85fb010c17e426383a2098a48ac42512292cde34181c4966b0b741e34b33930603e2598c42d0872005a597c6b1056d0c661f5831907c90bee02182fa965b03a41f54b2b870e05b423c407980f2075a594c285022204ba390c4d309261c82593cb05159d0b3616482cd11e92c963f080d31629207e2f287630dd61c7c40f4b23888e10d40064b21878e0f141af82ea817302e41e44b1f80ce04b20a5c5250bc102ee05d814a963b147c20c858b1246177a58dc5b70532158c2fc4ab182ca106c55842238a3e088a58cc51f14792c5e063842514292c5637e80cd0fc12c4613b894093b3147c4ec8b1096270f141e180d105852c4628f8b0f8926133c2514ab1956211d2586c493099e12e2556c28310760a5c429491b82d626620a5c14b01d90bb626183190995075636a81d50c49009e01382ec8fb7107c3af47998fb61e622d4c2f10b72114c55685a91235)))) (q (q (ReplayFast.packedGroup 6 0x2f4407f83bf0ea20aec029401d803a0a5c2e0847080a70c241a48382803b01644bb87e70836050c063889d02d6007447280530eea1dbc3b986b70c6623e438a82b7156e03fc1df8b9917a626bc11b856680a725dc00e88e500b21f9c20d8143018e1e94437816b00a61ac435a865f0e2a03fc34e8b9908f20e042fc80971421014e0b582b7046e202200ec05912ee1f9c20d8143018e1e9444e816b0afa04cc3ba876f0ee61adc31988f90e2a0adc07f83bf173211e45e9801d0ea20c241c880530dba089c31a41338afa01644bb87e70836050c06387a510de22740b5830d0d5e1ac435a88f90cbe1c541df80ff0d3a2e6423c80970ea204ca186c97700b21f9c0a18a4708e104ce184838280b3050c099861912ee227443787a511ca07cc413823302d60adc35686af0d621ad4490868b0cbe1c5434e8381061a10242e685ef1076144c1a4826900b10c360b586b50e2a0e0434e86ad12422e6423c838b179507ce2a685c9086d01660f981ef00b202440e981d114d203fa099c13302d325dc4044133828605ac1d181330e1a1c6438789210d6e23e438e82b712ee08ac113823502d2221c18684170c6d0c364438bd1028605ac1d1857d061a0cbc2fd844d08ae114c03f83350e7e235c16783bf076e17e41d984d508bd0c361b9892e82d3050c0b581330e3225dc38689210c660c32099c143074604cc35686b11242197c33f89770656221c0b48417069a235c34d82350096072c0e184cd09aa06a446f8a0309851a6e44386378bf60dce22988c110de17e45d2855106e6237a1a6c5c90b962dd20b4c14302661ab449086b10cbe25dc195886f02d61a7437f83a30afa2e6423a8479089a114c0b4822b046a0cd41c1863111ad05a60a181330d6225dc0b5847508a62304226847917321ab4490865f0cfe0cac443886f0d3a1bfc1d1857d069a235c3188383009605a40e580dd09aa256c46f4631868e0d2c55a434d828604cc358897702d611d4229844d08f22e6435689210cbe19fc195886f0d5e1a2c34e86ff074615f424d8335069a0e0c43b804b02d2032406181c303522d440d5817a869b0d341a581f30b3709a4238c5cd10750e0e1c886df0dba1ae45488634865705ac186c30100a20fec07e80dd0bf6113422983e511810876115877a8267050c0b586ff0746045c2ed888f056e08941158227046a0cac2048417061a04cc22b86450d4209f412c897710de209c3bc85430a06172c3ec879310ba08721b9c4fb12dd0cd62e485cb066a13f410986ef0db10cd61fd881510fa2be45b141338dfe15f42ed847707221b7c36e869f0c6a09f40998259148a05e404280a112ee21bc4138b9b0a86140c0c4430d82860cac20b840902d60adc11a822707460cd41b985fb08ae114c23885f90b8221bc46b8779174a13b416585050a121e3c1864373882e05ac34e86ff0eea1dbc319871d123625dc06480c3076a21bc46b87d309da129219ac30100a205ac15b85db0a762e3c2f785cd0bf618dc522859301560dca195c16b056e08d4113869d0dfe0e8c2be8b9908ea11e431286350c82114c1bd86c10dba0cd41c882f306560cbc1a3834b0b3618c41c185f90ee225dc55a88d68c63170446b84d5092612a438d87230e4e18c425d83bf03562b5a2cdc2250a76219427e859b0aa217e43b788f90d360efa432c5c1110d0cd60b583a3056e08d411386250caa0dec229805106fa18dc19a87750c6603fc07e80c301c90cd61d18235044e01fc39f857d0bf2267c19a886f10ca24d422f499f8bf215441be8051074608d4113837b08a608ac1128ba50f1e286c2a1859b099a170446b82cb133e2eb250dca1b104d18de0b582b7046a089429d8637171f05ac3ba863301fe1a6e4bb80bf176118de1d185f90aa2166c27b897710de2e9446f43a38b821e92010c0c70cba197c33588f90d6204841df82b9056a2a64546802106a608ac09d41438b821f22015c02b171e04bc09883a3028605e2029c3bf08f203fc04b875106120e4402986370dc90d262fc8bd90bf50b56212890680071a6c00180e508a624e41a482d48d27011c07f423b8d2608ea1c0c417070211e25ecc45714212f5e22b8962974311445d085fa86ef05241bb4bd58ec62ad638f86eb156a0eda5ccc45717312f4e0b682b7013611e25e8c37106de17f25e7c16504ea0ad242dc16504f20ad21c1c85b08be15dc3a083830c552f360b2841f120d0b8617084b2979728442fc41db83b602324a4c19b12912f2613682771076209c4f2810f03421cca5d9c19917652f1e1288959178b067c0d28732978706841284bc18da2239a5dfc09708f12ef611582750565241e13c890686e712ac1ac8372977717242e582e7079100b601682ea97732a2450849fd93fa237c2708886976f08ac55f4bb58aa213160d484c497670b442524bb1845626ec4134baf964200cc1e34bad8d8e0c425cfc23714412e762a885fc949b2a645ce82b5173e0ae24a2c49309aa251234ec451149916be2d7869c9757150c0fe4ba982fe12ea5d3c2f106212e962fc8b1b0abe1de25d1c53f047a07f25d0c2ad08e91f6e0b282790fb51a1634281d6973f08d451d4b9d82aa05843124b9b88ea0d2420586b892af0db44ab4a0f8c4a28ec11382b6933f0b2c38e88f9141e267a5ccc15908e92e5e40c853b00aa00cc4db4b958cc2) (ReplayFast.packedGroup 6 0xa5c16584ed00a20164237822b032e1dec33d867d0d0219fc47c871d0d2e1ac448b84a9062a0ac42f58ad70a56059c36f838c895b1e744c18a4689431bc43b4893913c61782105c6230c421a1c12f820b14e10616367877506220f4c2fd41818d6e1a0c5468a990c82190c0c08185038d105e35b86330d062a34539864111fa2b621dec0510d5a1b143ae8a8d13662a6418a85e3160a2bf210cc15d018e08640f443b382ae2a021bfca7314d900860ae842500421e72167c7690ec61d9434186eb0d2a072401a8590842b085415b855d02ae059c1678bb90822177a029c23709ce1acc34a85910d5e1c744cd8b3f0d6219fc10a855d059e177c2088a890aaa016423780530db61ae433c86df14de0e3a167c4e7046e016423787690ec61d9435b86830dd61c7c34a82b7133616440ab8167006a227c0e44053846e139c10a855d0aaa014416582cf0e8e064c1bf83890766177c20886d5125a188c0ab805287671d743b4876312421adc36485fb056e0c4447b81570f1d0b3e48a8aa28487139c3b48763048618cc38f81a91336095c0d880dd0ce619dc56b807f009603da121c4e70ed21d8c3b286830dd61c7c34a8a750392266c2c8804b0766190421082cf15ae187c1d683bc81eb147c11b85e10ed21adc15c8a8d0ec61c7c375868305360a64273899b127e00d40e48039048500d601a80f50ea20eca1d1c111074604aa205c05103910ed60b38a8d00961ac432f867f14d603da1d9c04b00a229920ddc4a10bbe06ec1da80fe874710c422085d50029086610c80f885ab057416a438b892622521c1c277168d0d2e13c861b069324140f441af969606ba086c23713ed039e073810d01790cae48181e883ef2d4c0fb420987520822186c1a103361cca15fcb110a52065c5ca4209884a08240f442bb89ba138440442ab8bc21d8c38f89a70b7a235a0a5c277029507a613c891282ef0ea458641438822178a099c559099e2c62092c1670c81037e0cf84ac8133044425f80bc80b3000c2e088cc80a7030c06f8334800717044048143069602641c5800305120a2c4bb882702660caa001c3b1000602641a58143071605ac1d1818f04a202fc18680530812102c20b82ab148a05dc09280590d5a1ac4490865f133225dc437869b0692239202cc18f111e2abc11281e9046e25dc4138bab11c9014e186816b07460afc02c805301fe223c557865b0cba197c0f48237124223e43888bd117420efc23c847512ee0aec3a88383104e23945d282cb11be2be446b434b852e2bc4155c0990b9a0e2a04cc003076602641c0850d04ce05ac20c818f04a202fc15f80ff0cba0aac47c85dd15f506fe42e87e68133000c0c783b30132099c13b8279052e0d2c128409985360a644bb889d101205ac20c80990bc61da43b186b70c661bac5468a9b10c606fc2a6c27d01f90ece4bb87c88697170441d8097904e025c3f342bf861a06fc0298aae8557106432e88f915f60efc2e0849f11ad000e2f883b1000509f601b8ac884cb1f84410810f1629076e0648692821303a41f24097821e217200ec94b0bbd000e00e80970286000c1c0816b045609f420c8277057d000e1c0816b07460a6414d8109018e0e2c13c89e712ee2b943b1889d10de1abc32e870f0dd6293422a861b018a1e744d186bd0caa0d2c001410982d60e8c14c829b052e0e2c20c85c1113a21bc3f3882710760a04087885d1376235c08485e30ed21d9c35b87151536115411b834a82130a5c41d87e70502043c42e89bb11ae1e9c437889d02d60a6414d829105560714084808f179204444ac826501ce076a084c4190c8219941a5870d0e1e23e448188630bbe04242938519102624b21a5c62b0dca106434e8479069624b41c8851905962f542ef434b8a4e18c44f441c58832147c27385df163a1d9c2fa871515b5025e00e86170286025c0e2827d92ee23aa0e2c2770a19025e0b58381012e106c483838a812f025c0b583a304fa1ab435786b10d6a248447c89030cfe1c545e889770d3a21bc47588e5083217e42ef886308f21544282851306f60d2c2ce859706721b6c39c8225099a1cfc53a8aa7038a117c0d5862884fb09f42e087e684fb025c447827d071609b4578427d955e089c11a888f04ce05ac1d1827d0ede1dcc48187150dfe1a744bb886f104e23ac087841910ba177c5cc847917620d2c56288d684fb09645578227046a223c1d18bd10bf6115c32286a104fa0ecc2e0886e88a3170447243b382d60e8c5578227046a2f442fd84570c8a195c32085f912a2223c13385c1104e0ecc087885d1762235c2a684190bf6115c2288bd10cce2bec37682cf0e1e0e0c23c43b38832115c113823502d602fc0618ad701ca2ec446b83b30a9b141429387788767177c3b487630c661c7c07e81c113350e2e2e088ea812f025c1c0c5c11011025e0b583a30da208dc43788eb155e106435686af125e025c490890308a22a241a4437381e6070a19acb33056d007600e832f92ee233200ec01d02860a2c1958289065e04cc2e08aac8267106c063816b02650cbe4bb8826865725dc3f34133979e04cc029c6b50e2a05ac02c80528033033400c430d82d621dc11a865f165d0066069801882671ac435a865f0e2a2efc07f409784720e2c49282b680b3115c497405388f21a7435686af0d62248447c865f1496)) (q (ReplayFast.packedGroup 6 0xb2c10482bf857e16a63f38097104e175423bc5d70f262794220806d16520c321c3c53d09550a3622982f109c211dc14685a906fa0e1c57045b9888e0e522d7c22b1381163e5ad8b128b130d842acc19b03ba07ea23bc9eb081a18ba146c4770d220c4a0a6c2f109aa08dc146814d1391155628f8aa3146e1782298c4530fb5142628f8a950c350f5e0ae8ac313c203f411a865d12060f5c2f041d983b2178c1638769078e18cc56943d7960a2c0c2938acc875f0ff41d783d6895f09dc2948754890b10b45c04161846a058223fc4f7136e12ac263844380660b0a215c5d50bae108e17383c28713175c00b414d8ab21c9c39587430ee2162c2c7814d0a2a148c1c488f687d308ac11a8684871714c44ae433785120c34128430989ce065c2908bbd121212a214ec75701310a1629081970d5e1ac4359871d0cfe1a5425481cb061216420cec22b0339087e06c80d10e69076626a8493094a19842f1414b89aa0e2a078c5f90bf6117c19b850b0a120e9c12d83a90b5d036e142830c816704e4059827c807325dc011403187e20fa2011c809046e00e42c4857d0be203c42d285b70b62246446f814b0046233430c882d155e221c35782f911f21c7451387e703e6209c51888d709f22802011c14b01e216c443787a70f4a16dc46f85f1123216e42d38589046e00e42ed83b10b9a20ec0118443148a054447982b703fe06d435686af0d621a6438e865f0cfe00c441382691462096c5a881d109e60144257899880631e9c47981b505162d54241847f02120c34128885d03b20632011c0f10b6217c42c48039123216dc46f814b0b9a20ec2d385db07621f9c4d5826b095a1ab435788870d321c7417c83f10d7e096c4b981cd043e235c518882705122d54186825101b600c4014802303f617b402e4023890a008a10fcbc51611052e07885b1007203d614b847081e317040a580590b1208dc01c85db07621e9c10f80f501e20a743f3828b088629140a888f3056e06d435686b11242197c33f85f90aa20e0444389990fea21d21c0c2f90995071602881c4853b052c10f80f501e220ec02c8589135612b4356888712420be41f885fb089a0f82078c83b096a21bc3d387a500b211bc2c482370072176c1d888c107520a743f38443148a054447982b703fe06d435686af0d620834490865f0cfe17ec2fc845b0aa2155421180f109960e0426140f191f221bc3d288d70856139c32780f1095f2b5c339837e88470f7407e8051009600ea14ec589046e05744d5826b018e0cd435686af0d62038c490866b11f2197c2fd85f914be11642118a1104730efc1a98120843f052c02c82370072176c1d888df01ea20ec14e8a210eea09ac35b87e7056e110c0a88a44838b29fc1bf86750765052e14b80f5047220ea07ac5cd007101ae12884af0f1500e62be80390b6220242be80390b6216dc46f88eb0b4e16241d8823706961f9c07a883b052e09b40a582b3104e1ab435782870d32240c12e825b0bc2178c08081cd0a262d0c20481a300d62a1c258821f00a903d62be80390b621624475834b0fce17c448c825901ea052c4138097035e0c344f241af81d2256207ac5890afa00e42d888eb069608dc2db80f503ea06bc29282770ce103d62c482370afa00e42d888eb0b6e235c5a181c501e9108e2098423179517761d586468b13090c4b487c88aff08dc545440387de100a1d1c5b3074512f63088a58874713542df42c185821f4a146c4db09790a1614283a283ef184c0fb41f3851a07ca2b3c29714a505de2dd8176807700ec4ab455d8b761c82295c27f1291133e13c89e688a318445b7406b850e01aa1c1c53b134900b61b1802c870313e417d42ad802a0b0a121c7c909e21ec211ccaf50b7d06c601f80eb011905860b082b882ff057406380f8829709dc029c2330de6052a01cc039101623ac4f988e6807311441c0817f0072014c4f981b0842b290407e41b1869608dc02c846f11be1f9c0d781b10d5a1abc35886b31242240c36486950bf2052c41381f503460a1c13682510bc2217428985810afe2a1c2588887058e06cc4c041b1976e0acc13681f4835f237c1a5889d0f4a08dc14b8299053620ec0fa8277029614942eb875d0ed21d9435b8695151a0ae451d862b0cea1b940d781b1068a17543c941b189e613343d2886f071e16342a885f5142221c41d58971118106be3b186eb0ed21a0c2928737059e00d453981b080a727cc11b805908de21bc3d2889d11ae2d0c27380f500a6085207ac34b0fce22743d2886f046e0a4414b8299053603d441d8277055a025c2eb8827048617542ef8793081201b45948bc882ff1ec44f987c8826709e40fa4039807205fc099880b15da23aa099c133161e201a099c1330ab2136c1a58383035e27cc0fa4223951a2b542f141f5904e20ec04b88a6835f09b45cf417f8f8e1ec426d817e807306bc01c84b5168216fc4754039896a2d0401c85bf11c906ee21085270bbd00e625a8b41007206ec49988d6837717c45a7851f0926156411b82230b1624ec15687430e9a1d1439386330e3a240c0dd8a22807300e40fa88d6835f12d45a0817f8b7e1f22099c933101100e62ac8b19046e00e2092c157024900e626785590a3e17844ec81330b121d7411c822906d61c9c4908a230bf200e40bf81ae89bb259c48f89ca897f) (q (ReplayFast.packedGroup 6 0x9dc1158bb70d5a1abc49089030bf617e42f085e315ce116428983550d7200e447287a7113a1e943e4813f0bae054409281110ac6033423f88de80432024010800105320a6c44387c900a223ac44e8211104e08ac0f68277119a05ac54d89e10d5a1ac435a89210cbe1c5448d80bf01620a341e6827d165610245af83c8851b221c44e87a510de17c4460891905f6114c14689b51576237c2a88a1d11c907b60008211104e23ac29780b90fce07b4124c2490baa1212124c3ed0855084645380d901a217543998991071102e621e80d70502243c2eb8bc512b202e42ea82e683db08ac44387c911820144475889d0f4a21bc0ae89e10572038435786b10d16240c32f867f01fe03140c1c5e10bc62b9c581852d02361b6c31481910386060c0f640218f92000447588b30072239401088cd000616dc5c888df04ee2be44134021910e1f2445988eb052209644048051000222743d2886f0a5e00843f381f5050208ac2eb813f02a2059c08880bf019a2f1403584cd030a03ec3b48ae70bc214b456640fb8c661a0c53580fa830b10441d58a1482230a041288bc5022204ac2ea84410f2504fe140880900a20ae44f086b101ba197c4cc8097817e2f1a000c8870f9220240288001119a05ac47588d7113a21bc04b883b052e09b409f8bcd111e2b0c1e686ad0d5e1ac434c89211206197c59385e10bc6246c32a8527081a02c406ac7e517ae039204bc7c911d6235c00088cd101212bc44380d5030a2f343f380970f922f343f384af104e22743d2886f0ab6223c45986b10cbe246c05f81af061a2c1a0c2c3cd0f922024257889d0f4a21bc0c2827904171f9c04bc097041306bc5e4418585320a6c148805109da05ac0c286af0d62240c32f867f13e208d453f418585320a6c028816b08aa283c4f886550ed218cc48d8af701f903563e488eb11ae000446684af104e17c4460891907f214c402c87e71166033e5ae810f088e01b406a80ce816b0ea435686af0d32248447c89030c9e17ec2fc89391282116c06180c904150006404800110760a5c46b88eb0f920674413888704da17c405a88b3029a0ad435789030bc6102409f83ed07862d6c175833d067e176209fc89d0f4a1f242f888c1123204fa0a6c15102ba1f9c143843d01ae177c098413f80a209b414b82b515861ab43578921120617ec58285e307fa0f3c32782cc816b000441d829711ae23ac3e4819d104e221c02884ed04da11bc44e87a510de12b416587e70f0e0a1c1de8699124204fc0a683cd016a05440ab8167030a169c2d2825d0f0604042258409025602fc48e41858bf617e41d387030e0a1b0432282f70ac20c4431340b584da0ad456186af0896240c4d0825d03762c1405a824511e905363e4888711d609b444e84ed05961e944378787077a24841d88051052e17c4460891907ee0ea42fd85f90f06113422d8409084205340a8848906f60c5436786c70d6e1c744818a99080e088a0a6c26d052e0ad456186b7030904fe165878700a213b42db82ab163617ec29385190d721c0409282b515861adc0c2813f074d033e39980cf1651000640488d711d61f24104819d104e000444387a7029a22cc1f680db0a5e09fc15a86af120617842f1851308120f0c2c7802d0ab1082600088870f92202402888d709da23ac3d3852f029a22cc1f682110302209c13f85d5090a0f0c2c78b5b005a16241754181832e16ba0a6c52f09da22743d287c90596008415f40019012221c47588d7041222cc0a680010f92067406d852f056a1dac46085f1123217ec22c85f90f920144276886f056a2b0c2aa86af0d6e0f4c481818506222c142f0849f1725000646b889d0f4a21bc3e4852f00021ab43ae8a8d12822c142f085270baa06045664001842214bc2aa87c9118217c448c805109da083400083ae84231f2402882af01b62c4451b877a8003248429787c910de000435786b11206197c4a08b050bc203f429383d30baa08440c0cb0308ed0006490852f05320a6c3e48259113a1e944378a8d057228ec03f822b0e7e175423b83d701c20f4c1e881810bee000422f82490ea511de41387e7012e11da0c0c299053601fc39f892101c223f41e983d1092e17dc39d845f03021da458245558f9214242aa87e7031e0f7e140890e875f14bc3e488c10be2246402884ed08de22743d2886f07be0c440b380db075e065c2aa452f84ee09e42d443df85320a6c148805109da0c441ef86af0d62240c32f867f0d92178453f83130a3e17aa1efc4ed00a20c4454682b9046e0eba188c2c90a4e0c4429785e0875f0a6414d838d06261b1c4818b050bc60ebc566414d910e235c10488b30f92230402884ed08de23ac44e87a510de05340a582f107be157432d86ad0d8a0c4418982c901b603f415b80e3044e17ae11a838c8abb230444388eb11ae11bc1ef85f1123224842fd845909260bc42768727096e157c2ae81ab0296209c10488b3113a1e943e480db059a09e43f38097087a2f2459485df805a0f22166c05109da0ad456186b701c20b340c240db904e05440ae87e7012e036c58343df91821e94437814d0f9217c448c889d05320a6c14882f100a213b41ef865b0cf61b14188831305920e3411a816714fd0e3631a86dd07190f7e14882f109260834393855d096e06a42fa83df04ad082646084ed11d6) (ReplayFast.packedGroup 6 0xd7c5e281090b9a0ddc02e411190120144466816b09da0b2c23986330d06266405f825116c2063c18681cb0456209a081c7c9110e0134466800100060f3444e87a510de099c1418aad05120a2c41d88270fce202405ccbcf0d5a1a6449081030d62197c35a816b00a208ac4cc80c502c6278406080b88207040c22b896304dd02e613e80e5039e194c12d82450c3d01360008003009a07dc4728039116610ec1f681190f92013400081f711ca00e4459800307da24a43f3843b07861e9c2c785f1161600b419f83610b9a20ec14b89ab0d5a24844b388df0172209c0cd81fb03fa062c10d8501098502e60018001009a07dc472803911660fb449487e70b9a20ec14b87c91356221c46b84e504660a14404404d8002000c02680b9116610ec1f681188173000414587e7050620ec44387c9095a2022026c00105161f9c1448827050620ec556826700061f2446b89ab0d5a2484026843b07da2c2c1e18359058e0d8405c88e50c2629ec4a38487015211345ce859c8173000414587e7155a0a244138309101101363e489ab0d62197c35788f90d5a1a6446b815d00060f34443889d11660b2c063817f01fe0eec02685ad04b609740e780b280470a5c0884003830e20ec05c85f11232230400085db004623340018567116605363f38b4d01ae2eea011c001017206bc0fb88e5004622cc21d814d104e15240d1825109620f0408c414d800206bc0fb88e5004622cc0c3883b052e221c3e4826904660acc358867f029a1f9c06b8809158209420a6c187107609a40a641af80020a2c3f38267029b20240c3883b052e1f240ae82b50d62197c00080b9110e01443ce80ff116602fc21d8bba826708ac40440b9817223341fc80010be2246409983b11182176c0c3883b0ace1f9c5a680d7078902e600085f1123204cc44387c91012235c21d818710760a5c0a6861303ee099c02880d50516209c3f3815d017105360c3883b052e17c448c813311ae221c40484ed0f92014417d88c111ca140411b84dd11be06bc3ea82b7029a209a0d7c6ad0d62248433f85f9176a07220c3c5cd0001060e12883c905421fea099c80911ae221c3d2886f00021f24459803900b223940fb85cd04ce0a2441d84bf104d04662e485cb0845044656f8a3281ab0a243db40b984561c4c3bd405581b20344399402184da04ca000c0011012008441d805501720354413811911d609b414b88870f9201444d586ad0d5e1ac449089030cbe1b243e4815d000223ac44387a7179a17842f188cd0a2610241f683c30b1e0f1416380df017e133407b80dd07ce0f9417782fd089a0c3c57c85fd0b02239206ac055017223ac010883b110e202408887c9113a293c3f380d70d62197c35789030d5a248434c83cd04da0a5c028886f15ce17842f1835508120f141f688cd02d6246c567840d158602c432a80d4822323ac010883b101209b414b8182817301541d888eb004220ec44387c910120144000889d0f4a21bc2f888c112320bec05c88270222046659187e682231f24136829700a222743d2886f02ba26ac56186ad0d5e1ac407086991242240c32f85fb0bf2031407f84590bc2178c1aa850502321b6c12f825d030e18a205cc26d052e08ac52786ad0d5e1ac4490868b1206197c33f8a330bf617e422c85510222070c2f085e315ce0d54214405591d6008441d826d052e1f244048001110e22743d2886f116600e4256850d11ca1f9c46680b9079a06bc413853f0f4e068c143825110ba034c06f8a7d096201541b18359131a2e8c2ca846902e212320d7c29704da14342568a4f0d5a1abc35886991242240c32f85e10bc62b9c1aa84110db61ae4380809702ae04941d381cf12c6096a04bc26d00a22b0c04b844b04c502e6010883b0f92202444388b3095a1f9c01c88e500a200042f888c112320bec1fb80b9104e14fc1d48809110e068c1438af904a2237c4fe80bf05e212c416386e9077502e63e488eb004220ec14b880904da1434466803911ca221c028889d0f4a21bc1158a4f0d5a1abc35889211206197c33f85fb0bf217842f18ae7089a11642a88355027e102408886b9012e0544092848b09122c6c2c984c111bd025e4cc81db018618a2010c8090042025c12c87c9000223ac44381330172092446681af111e209c35888a70cbe02fc48d41af8f92221c00088eb04b204cc05c8249119a2edc358865f1236060c05f87e7035e0a045e2890e83071f240ae88eb176e1ac433f865f0d5e240c345822b110e014444e87a510de031456180ff0162060a099c277026502e644387c904b2014400080b9104e07d4453815d017e1e2415a40b9910e1f2446082fb0be22464028800111d622743d2886f04562edc35686af0d62248434589030cbe19fc4a885fb0bf2233422c85510222070c05c87e6838708ac0ae80c513c203fc0708629027e179c213811b0db6142c0f8413f8a5a147436d4111832229cc0e184cd098a27f204bc021101200044758887116604441e687c905aa1f9c01c88e504b2014444e87a510de07d413b822b176e143435686af0d622484481865f0cfe17842f18ae70a260d5420886b90e02025c0ab8125074e2c6c2fe88df041e208c4db4097850201444f0899901ba025a088c8eb004222cc44380010be2230448c82fb00b21f2440482d50fce096444e886f03ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2c46687c900e200f444786ad0d5e2484481895111822d641e3840901a2179c5e28513096100f63e4800100760174038880911d6008400588cd052e20ec108882704562a6c3578903007a02d2038c03b00ba23ac01087c90016233400085f107de230448c8453158e00ec000805d05ba0a5c41d80710fce035c1ef8bc50eae0f22038c00b119a00ec00083ef118214c4475405d91ae01c401d88eb00ba209c04c826d04f220ec06787e681330174413807111d6002c466803b0f9217c404c8bcd111e1f9c35680d7160e2484186895116c2230204cc05d104e01c401d88eb0f92002c466816b113a1e94000830105220a5c41d80cf0fce175420f89e70a6220243ae87691182142439386b711ca293454d86c1044a0bcc07880a70206100c46f40718076002c46688eb00020fbc46085310fce035c02e8827050e2c1c186807104da0a7441d40718016233447585310fce114c3e4816b0ebe008c20480991075017600588cd11d61f242578808801723ac0058021000200ec1f9807110120174472810d11be25e459a80d1178901761f9805c80e3042401d405d89fa23c41c58484807b14942f3840911e1002e46b8809007600041f9800b12521f9a005c8eb007602e4084800b107609b401e800107e60ec444e87a510de0c043e4815d148e1ab435786b10d32248438e89030cbe01c42f18b03160a102421386d506721af434480db0926135458d80c500b9036e2a888e50f4e237c54b858e80e317c42fc85fd0b6e24642268a0711bd00f611b86f30cc5002e01d80b9104e0424475800107e61f24297827f0b52036c08b82b510121abc284890311ca178c2f0839f0812144c081852b0016066c0ee823f03f600f44a380710b2a0c9a084c00107e60a5c41d85d5090a175c1e182d70f25040e3d3858e81e314ac2eb85450f2502e647580b9033a202205cc8eb04ee25043b486b700761f2414b883b101209dc115868d0572015c0a8815d0fce035c21e8281026100ee47587c9116600ec01080b9119a2e4402c40b991d600ec45980010072239427e80b91012040c41d80f10042000401c88e509fa2edc35686af1242240c2f0851302160fc408886bf0212237c22685b70bf5044606f8bc505c21cca085c86f113a00845db86af1206178c20885e1027e19a435689210d321f2416a87a50be2230448c85fb08b6044406180c90216098c3144111976e230401086b7000200e447284fd0941040e0008039016b02d447240f1807223940008297016a20ea05cc6ef104d02d62eb85d516e900ee45988eb0f92235c01d88cd00b202d405c883b04da2e4205cc8090be224643e484af17222f3410540b580b216dc46f80010072239427d85f112320be426387c9119a10640b582970be620ec3ed875f0fce2174104403b9166235c475803b016a00041f883cd116600e4472839f11ae009c46f88090f9216dc16a849308de22743d2886f00020c040ce84d50b5220ec13680b90d5a1abc393871d12062aa45d981bb0bc62c1420886d50d82188c17989d2817309b426a84930f922a3454c82b3136602e43ae8b05020502e600083010f4a227431586c305e61c2c13685b70d321c9c4908649097617ec2af81ab074e0fa41ff825e816b00041f883cd116600e4472839f11ae0a5c14c883b004e237c40484930b6e14bc44e87a500020c043e484d5029616a40ae81e9018e10943ae87690e4e1adc319866f151a0ae4526811d0d8202cc17980f7037a12ea013c2f90d7e13ec263831d064a1ccc16d8026807723ac40480b908de1f2416a819d0b5220ec13685f112321f2416a88c100721e94437811100761ab435786b11242240c33f85fb0bf206ec2f08b0508b202d42bb849d093e2a9a01dc5f11232230401c889d0f4a21bc00083010f922a3454c82b5136618ac312803b0e161d0407881bb160a088a078c75d0ec6083449086eb07ba03c407080ef048a188c1688938822317c448c87c905aa1f9c0ce8827050e23041d4889d0f4a21bc0008301092604445468a99136618ac32081190822108436d8b050abe2ba208cca150e9e091456b4111892613541d486ad0d5e1adc490890313422aa423985fb03762c1422c86ba820722743d2886f0f9206ec11140b98be2246446083a90f920004180829705360a6441d852f162e16a4115814b1282065c3ae8769041a1adc3418a8d057200ec1ee80dd01e6265a053c5b709aa124c25d81a9037206f412b80dd03b1009616e8323063a029c01e80251279024e546892c80bb0b4c252819303ae299a026c7cd050e1fb2001c28104fe1f3a000c103009a23343e4816b00060f34443889d0f4a21bc000880900ba024c2e6883b052e04444d5826b0d6202e432f882715562662088c3b10bb60532049c05d0762221c3e4880900a2040c02688cd02d600042ed88d709da044441385cd10760a5c04987e7169a035c0f983c904a217242f4802d031e0c3409889b101ce05e411289c481271f240008003009a040c466816b1012221c02884ed0222209c2e6883b052e0f3444e826b148e2b0c35686b101ba1a64490865f0cfe266405f80c104a2063c18681c7136202f41018235020209f412e85a7012504462cd818080bb040c02680010006221c2ed87c90be222cc1fd803900b223942d185a50b6e237c08888d70a7620645cb89b7067a) (ReplayFast.packedGroup 6 0x3ee46f8237113a1e941c08871038a221a030c29304da08dc2f087690d6e0ae41d98675024a0d2c14a84db059e03ec0d58ad700c102d61a587e70a4a209c14380b4827b119c12b83e503520fc444384f30815024e33e867f12061ac40a18acb012504ee233846f0016285c13685cf0ba21e9444e879311ca202459e83450c1615b42b8811901ba06c404786350c7204dc3f3815d018e2a9421287690d6e18cc33782b901ee0484099804700c504de4798441120104662338a09167103ee3b486830a2a28f449f82cf0aa6216409b40b9817217042e288d10b4a16d40b5841901f62b8c50a8769101a030c35b863308aa07042a6411184da15f4086c5c10b6a17042e2809d0b4a2b8c0b5841901f61da43b187670ebe18cc375871506de292c1db8479068e0c1c04d89be821716cc2e04109917e1b443ff410787e225fa081c00301e903ee54d8ae50d5d03d65798afe81e31b443f740db84da08cc29285e10ed21adc15c85c102ba169402e40c98f4e023406e80bb145e0c0c3f388f3088201a40944035846e17843b486b705721d8c375893f006a03ec0648416816b15f444e87a510de176c5a185230a2a26ec05f8061816a0614496405d84da17843b186eb0ed21a3c0b381250c7601740f88061003d01760e981d115ae017202fc44100d22102001c00b0006174c45240038016000c133827904ee174c41587eb021e036c37d80cd1376236c4e6805e81b7034c5e140cf8fae1f9a038c76d0b89000e038800302d6002c2e988d1017317042e284cd101a13c44b084eb16c902762e085c50b66133440089611161026642f8795125900f6210803c80c310841a983b6803f07c40f7801f00c1000e00180718016017e2e988ec807b14b42f340038006002c02f82b90b82171435784cd1206178457185250a5200f44b085d316ca234202fc003001608ac01e400380060cac357805f040a0ae202fc0030033006410c8037084a031c0f487690ec618cc33786eb01fe04841df809500360d4c09d401986920ae2001c019040a0ae4357800312062b8c04c400385721abc481800b0b8a1f5c2f084cd0a26000c05f80d30c5a0b1c24e84ab04c9000e00180708033006404e805e80e7050c582892d0842149c2f340658822177202fc00b0032202402f8259016a01ca02ec185069e24b202dc45d065a0e4200cc05f0006002c032813d01f2171432e865f099a23e448186b1057217043eb85a50bc20eec2c282c7093a016c02e810f00322434592406580be096400580650da202d44be87810f42171426684eb0dde1e6a05aca5513062a32032c00b0079017e02f8065013b050404c84190ebd02662d488cc80cb002c02f825900ca01ce3d2897c80cb002c02f80bf10122a34358867f0d5e240c356820d0d6608d402580c90186000c12c89e1053e1a9435186a70d52195433a863b0d961b3407280990832108403980650b76178404e837f0b060de42768827014f26ec46b40999206178a039c6cb028601cc20c842100ca0e4c55c809d057a189c3118acb14e60c141bc4071807a13ac02e405f817e000c005803d138e017602d89bb0ba6236a02dc5d3105501662108650807b174c406402b80561f0a01dc00f000e1cd2015c0010b6216fc013c4eb0f61008e41982810fb9002e4bb80018016009c1d885db000217c401587e7169a00ec011882703e618642f48b5705ae01b4549402380561f9c01d88cd0016009c00087c90b9a20ec134802311820fbc4aa402b807623340058027000200f4015844516ad00f6005802700020fbc460856708e100ee000800b004e0fcc21d802b92d62d5a013c001116600e44728027069a002a013c03b116600e4472800b000217c401387e7051607dc02c85b71232237c27d86bf05f220c4263843710ba00aa013c03b116600e447280010f9205740638027119a016420d85a50132276c1dc40278f92000400588b30072239401d803d03ee0a0c41d8289104e01c41cf809904ce031c0ae811711ae22742f8805d1182009c46f80a7081210fc21787930a0604cc15886ad0d5e1ac4490866b11f2197c2ff812102a610042b1805b00be28fa053c613090e12444a38463010a02a4299859d0b9215ea038c267073e184c0ae80710d5e04cc15840998be216dc48c802711bd01c647c866b08de031c44e886f089a121c204843f085e28140a9811d02421e4c083805f0a0624aa02ec03911ca002c0fb826705060a24145883b104e1f9c40487c9018e05741d4889d0f4a21bc000830104560ac435686af0d6223e4327865f07760d3c200817f14aa076c07088fd0d760b040e7851b0ac2192a01dc8b30072239400580010f9217c402e8267007a07dc02c83f50b4a16dc46f84fb05f220c4263803b00e21f9a01dc26703ee23340b58275144e00ec41386f1089a150c35b8b2d056e1ccc19b830d044a225a02ec8d7116600e4472800b000217c401e805d0fce0a2c0fb805907ea16dc46f84fb05f220c42638071886e21740a7802b84a200ac399405d8072239400580010f92057406382b50d5a1abc35888f90cbe03fc07c805d119a2a3c02c405d91f22484063889d0f4a21bc18085f107e207dc46089190bf20a0c1d48a051272038441d834f08260b4435d864f0ac223f40258808807b03d4005403b818e2ac2005c03b0002017416e88eb0042)) (q (ReplayFast.packedGroup 6 0x1663f38809000601b402c85d30126184440487a700f20a9c15289f911e604f41d284650c12029c35789030bc2178c289840914ae1672053c2b3176e08940928b6d104d024e00188e5046e0acc35788f91206178433185130a4a2d0c41381a3014e02fc52e893880f317443d385cf0f2601841cc844d0c06049415986ad0d5e083448185e10a26024c2cb88270a52235c10984f7110e05dc46f406d8006143446640598fce20243d38003001611bc0368b3d0c2208dc15986af1206174c41d85e10bc614945a18409104e26ec05f885d019a174402c82a7054a27e408a88f3163d0166001823705661abc48185e10a26149441381a309620b1c06f84cd00b221bc44e81430d62197c47c86ad0d320ed40018079077603e42d683ad02ae1eb2036c8c108ce1f9c40487a700da0a944fc88f3027a239411b82b30d5e240c2f085e30a2614945a18409104e068c2468067015a07f203cc00301de091c12281390d5e240c0a185e100b22b2c19c862708961494344865704be01e40724139856626cc114827c81df000c12e844b02720614077813e827b1e9c4798901026e10c4096c5cf0f2501b63f388c108ce174c3d380730c16174440485cf0afa08dc3c982b308821abc35889030cfe178409e85130a4a2d0c07580e91312209c5e2806d131a0ba4096413f80060ad435686af0d621a64481865f028617842f183550f5a1f9406180f8821b23ac57288cc81b7197c0bf40038016036c00180b3929e23ba048c0c70c6603fc063815d0c6619bc0bf811d0242024405941038ba2173c451880b0b8a258427884eb1112043447340b98da202e206dc11101b6253408140db81b60446005894e821b084c46c40db8006040c06d8003118602e605c88e68207000c47540f1919a1b4440040db8da2202a05cc80b0b8a258426f84eb111223845b488d88133171c2e9883c80e7173c2e888e511821f9c039879280ff224404c401990de1e9444e8793068a24b2001c00b00060064452883f04da0a4c14a80b911d900662e885cf003201fc0788293052a27442e2893309e213bc40287f90fe61df41ca88030fee036c05b854b0fd903c603f8019000603c203fc019000601fc081883904da0a4c14a810c820701fc00c810305260a54088407f8032000c148807f029a04fc36b414d8b9e17440068b8d073504fe41c813f100e285c1d88441013e23cc0a685c5099a137c442896f11b905362ba8aed11b901fe14880190b9e174400180b500fe052e4a68b7e80ff01fc05a80fb027d024e308846b0c06024a09fc5c10fae16944af40fb873201fc1368611142e0ec422080610c0603ec12b80dd129a1ffc04f81510226178428989ad0b2d044e3b486b70c660ae407e81c10b8903ee22080f3013e23cc10b81b50b3222f43ac40f3929a1ffa05ac6110b9e1744233860b0ada046407480b5001a0e545c68aed0e1102d630884670c1615b408c80dd043201cc3eb407f82260bd4308846700e6182c03f87d0812708f42ce407f8ada086406e811880e71844233860b00c215b401f811880c30e64220814a806b23041d4880911ca17442e7879307321e9c44e87a510de20ec220814b089a11ac301803504ae0374076813b015e1be437a863303b603f402580510c4a221c311821311ae193c4f688bc806b110408b8809068a23943d3889d0f4a21bc41d83b10352262c01a821311ae01844138529032e017446f8a97036a114442e88f3011a0d9c047812900fe040439f846100e61794208892d092a074c0f7868f0c9901ce3b487670c661a3c032c06503b6290a030c545047a03ea02ec4d5128a065c59b8724806b11041cc83f7092223cc10b81b50b32167429e84fe8033000c41d8035003223341d08808803300d4001883b052a0a4c13685cf0ba221bc3d2889d0f262334404834502d610642f187690ec61d9c35b86330dd61c5454d8a8d153a076c431847914a218d441380190c461b743f3817d07220a1c0df855b014d00d6148800310760a4c14a809300e611bc13685cf0ba221bc3d2889d0f2623044048345075208dc1a580b50bc200d4030876909ce13cc46f86b711ae221c15c80b700ba2e1c413407388de002c50b883b04da173c2e8886f0f4a22743c988c11012239459e83a90732257c3f3844102961134235860301e6095c06e8989145e049409d86f90dea1adc4818a8d0572050c2f080730c56054409f88d70252209c0d189b882770ea44b283d9117a0bbc55e4125844a08ac2ce8545104d03ce23588c1075220ec4af87e70ba2173c3c9826d0352262c09280f3028604ec2f040f38ba2173c3c988c10752257c3f38441073222743d2886f04da0ec43b486b70572054424883f701e628345b5823d0a26017441340f391be22f4079414b8c1612342b888f28277144c2e885cf0f260e6444e87a510de11ac301859d047a085c413808d027e023c31540f3873223041d8875d0ed2083435b8683057205442468491089a0fdc4b2821301e6235c26a81c8824b089411588270a8a03ee1438b3a8127000c41d8295052609b42e785d1052221bc3d2889d0f26202409d8345046e024c09e8255000620ec1368293052a21bc3d2889d10120a4409d85d10b9e1e4c1a2809306961f9c220823708ce11bc05a85e10ed21d9435b86330d2a0ae40a8806101f61544300898f0b19) (q (ReplayFast.packedGroup 6 0xad201ac0230032002c018c94f119a000c475810d0d5e216a00cc00b004600644a780310da2006c405403182ba000c01e88ea8033002c4a780230032006c063815d0006239c3d585d10b9e228c01888c3075216d401a88e10ada01341ce882900a6181c405822b05621abc35888f90cbe28143ce8409111212f416c40538ada16d400d815d0006182c226880b04560ac4356820d1572170c17784cd0ded01364fc860b089a11ac1ed8861011900d600d88c3006a2364109804c806b16d449a4031803617442e788a30f5605740018467006a15b4305880b13f20e74414822b05621ac432f817f0f3a03740188888806b006c2e880990f5623842d98057006a0e0c49a88d8806b006c47083cd10e622843d48053081200d202bc46713f2046430585710361014e2d980530b66031c0ae80030b5616b41dc86e70de21c9c35b80910562081c11284cd0eb5014e063815d0006015c02982b10d5e19ac47c823880af023c063815d0006014c02c82b080a708943ac875a806b238401a804d932a222200dc15d000600f200cc00b129e2394437889d0f4a008c063815d000623ac212801911820ea450283030dce1bc407186990d6e18cc33782b101fe048404a801b0ba6275441d81eb06ae18f403182450c72096c10086348033119c2e785d10f260e642e9883b079a008c475842510de22743d387a5018e057400180190ada182c40489f9024a023c02940198b9e17443c985d310760f3401188eb084a21bc44e87a70f4a031c0ae8117000600644fc8605011e0e74147804d00a70ac4357805711f2275a026c0230032181415288df08ce173c2e887930732174c212822500a60d6c0268035110d00662e9883b0ba2119c2e783cd084a21bc44e87a70f4a031c0ae80030232182c06e80eb0ae20c0c0bf808d0b5a0eac32d865d011e015c34c866b12060ac412d81530bca0804283801880af1094063815d0d5e0174335890302420d5c2f24053884a031c0ae822500a6168402b805f0242037406d866c80bf0fac18c82fc80bb1094063800300b31ab435786b10d3219ac32f825b02a605fc47c83b910c60eac45a81d480a708940c48133104d0136289853d11ae0b2c269881e807b0d2415a40238016253c01140358c222862011c059004623ac02f80591016008e01a87d7006a01344a680030da20a1c035803d1172008c40e88bf0c221f5435789030bc22bb44b08b70807b1b44143828100d600f43ef88c70c22119c06f80b4807b000c368806b076208ac5db86ad0d5e1ac434c89030cbe050c573803d0b822bb44b085a70bc2178c2898409013e054452581db00a6096c12e81d108960cd4061805d113221ac47a405d8d5e240c2f1840912c22bb4049861108ce037c488860b0ada220a029c835014e20dc228882e809b00d44a6805d009a000c029880680bb01ac400861100ba02b423387fe80bb1ffc30885d10efe119c03080fa806b000c3f38287104e202401a88e50a4a2a545db40358fce000c28688cd0f4e00d415289f90c0e02e201ac0030fce143446686110f4e174401a860b00c22dca01ac0030fce0a0441d850d119a17441438827101201cc1d483cd045621bc44e87a707621134235803511e6023404785cf0f260d1422080c900d21d8412b83f7049a06a4109812911ae0404294819700ba237c5b382ef00ca055c036868b120607bc2f281d3039e104400c406d8dea19f41b983d880cb08ac00182b10d5e1ac435a868b0cbe019201ac0030a1a233430885d10afa0f34115800b0b9e1e4c2208399006a01b4248815105622b7403c406d8ba2173c3c98571079a0ec41fb806d0426235a01ac0030a1a23340ff86110afa002c03a8167006901ce001850d119a1e94437889d0f4e002c4608467176e1ab435786b10d32240c32f814315ce00f42f085e30db6149420488e5167a2444443809702a224044fc80728173184409e40a7901e014c41c409d9216178202cc059020623aa02fc0b914ed016602c894d00d6017c04e40938b8a258457684cd0c2901ae001850c80bf1f5c02f86110212119c03580030da2119c30883b10ba603bc0a6809f02a2120c1f280dd158617145768045110a287c0fc88dc80d7201c001805307621fb44e885c51266200c26688050346041c035405f80060ec40498109014e0a94151805f0da21e8c47980ef013d017e15182a5054e1dfc4fc88f300be174407dc5cf0729017e19e805e814f119c00183b1142e182c2e980a701de027c3688aed11e615d446e40ef881211042f1814d0afe1da2053c5cf08ce182c2e88a17014e11b447983950aca201c24689d106ba200a053c575100e24cc402409380060ec404982a5014e02b406f879713f223cc09b89010862173c5bf40df81be00fc02183e307e225843c640df854a27e447983a5026e2404247843107e2173c5c68015001a258436940ad8efe0a944fc88f31202173c2b240a785460a9423386090f2e27e447983a50ffe027c20485e30ed21adc15985c5044a13342cf4093942e1744049860b00c215b42b5800d171a00543848aed0729024e2e884670ba6173c07d8b7e80f323943d385d10b9e1e4c030844d079a07fc01a80e312ca04ec0da88bc80db0ec41e683f710de22740ff806d11be13541e6894500ba1c6c39281a903560834341813b14ea23f2036c1b505d9) (ReplayFast.packedGroup 6 0x11e423a809b089d02ee1be841d08f101c6466810b119a01c440088cd065e234405d80c300221f04425800311560b74109896d0ba22df2026c34705a601341c740c381e2232a032c06501a22cd205dc96110fd017614a81550569001e003805c8173001c22140b7800e0cea05ac007028d02ce003823c811b001c0464037806e05ea056c3ef07c102ae39880698e6a018639989770df6018436989610dc5018600380030e960cec1a082c50b8217142d985b5099a018438b83ef00490186030806880cb019403440a992ea01a2053c4b51179029625a8936813f20c4034409995de01a204bc0b700d1025654b806881272834034409192f201a2047c1b300d1022e17c8068811315bc03440878aea01a2042c57300d102062b4806880f312d427f407589f201a2039c4fb00d1010e265806880831304034403f8ada01a201dc4b505fd00d625a82fc802313dc034400f834614e2003c07304b202240438041007e001c2f8803a800f00d40088007001e171c37d403b8552095a01ac0350f2e25343d340358f5601cc12c8089010e020402180410022001c01f800f04ae00ec14887310552000c498803500261d245e6870680e7022404380810f0a00fc02087e90f5e0044007800700161cc2036c5250f2101a6427807311be01a446f880500f201d4464808b0b9e021406c80d10e122cc41e182e300d902162e7808481170fcc4b08882810b0f141e3842d05cd01a6034880480f30d4446f407591be25dc471894f109e237c47087c5000622bc00d80130fc5006e00d8bcc80e722bc00187c480db17442e78b7680d7240c4a04069938e234a033c97710aa17042d985b5109e21244b085c5108613ac27882f9109a2bbc428405f883e015a02ec2df05ae2de202dc4e10815015e292827b0bcd013635e86e0807b059413a82b8803700f40f2827900362a6c102841f12ee05ac2e2894d099e1f6c3b4876706de05043198715149611e404d85870476191431a89610e0a1b7402d403d84f2006c54d8205083e25dc0b5803d046217044a685a7099e1f6c3ae876906de050434c86330cde292c322897d0e0a11741ff826103ce047a01ec27900362a6c102881704f2006c54d841f02d617144a684cf0ed21d9c319871508f21fb404d81c1022600f406080fe80371abc48184ce8027017406b85c70036202442988eb0f92174c2e885cf0792015c3c982c711ae0a8416b82e506c6221c028805f104e2d145838287002601a4026405f89da08ac0cb85290ef626a4254401b8036017406b8057879200ce2e78a128027015c02e80d7079224a42e8802d00d204bc09880bb022a05cc009848308fa003c046822104ad006e00d805700660164079403387e624a200dc03300ba035c1e283ef00b2200c00d87f680b32dec2e2404d80ba035c1258059034e004c0bc8a17010a02a4026403380ba035c1e483c507f20b7c16b803300ba035c1e48b45050e017c034812b0ba617442e78015022900ce01985c10b6a22e445d88c3103a1ffc25787be80c313342e78015001a005c5c182c509c61bdc0a6405d888e10d402e844700ce2e342238435087a102408b85cf05ea1e640308b7d108e2e143c9800d04da05ac162875f0bc611342bc811280cf111c21a85cf02961e4a032c979033e06941624063828a03b2019c8490fe2019c4264013854e0a94151824b01ae00cc031802d05d60cf419f844706c204bc08a800f0026051c0f181a680c70a9403188f30f4e27ec2e2406380c62d14019825301ae0f2402f8123017a0b1430383ea80c700cc06b81a70792111c5c6403381ae00cc1e48435088e01ca02fc0d700be243c03183f9175d018e031806d02f2019421a844700d601ce2e7800c80db022c1538145036d01ae052805f121e069c032806b088e10d403188bd05fe02ac190805d099a16fc186406b888e10d402f890f01ae00cc0348179010201741614069810e039c161406580be243c06b83c900660b5c2e885cf06860ab2031c0d70b9e018c1fc879e80c7173c06b806300ca10d42238b7f17061e4c033c5b5130d01962e783c9062e0b5c2e88b670f261b4452d40638ffe25344044061886a16e202fc0d7024e0f141e483f9062e0b7c18d82d700be1ddc1e485d100ba0d0c161405f81ae0f241e283f905ae0b7c02f85d100b9017e38486fd0dc60e8c399405d8b9e005202cc24b0261015e1f6892880a70b9c1c340238a4a008c1ba403587da29e2001c0350006002c029883f04da02ca029c00b006a000c02987eb04f2254a029c00b12a6014c0058035000609dc415810f00ae229c4e7405781a6033437d4053801600d4476404d8312019c0464035822200d4081800304da174c07a403d826a09f201ac00b129e23ac001826d0ba620ea001c00b000602cc0058003101a00d401e88da806b271c01a403d809a0c04001800b006a203436888e900d6234427e84c900790136001800b137a00d201ec5c1006b002c00188ec806329cc0e481ad11f9008e48285e6803713a42e240198a3e249a001c023018e057400180190062006c2e082b50b4a16cc2da86af0d6228b447c865f077605fc07f85c501ba0c2c01a803d01e228a201ac60f11c2230c44483f1128500c600c8023001600c4001815d056a1abc307832b11d500660058023003200d44a7803d8036057400188cf145a)))) (q (q (ReplayFast.packedGroup 6 0x1ed20b4c4050791053e21a80ce8283002c0c2411d81de25ea078c4991751037e2be8001167902262d0859d00f2022206bc5c7030a02964bb800081471fc400187fc810304bc001815280cf214c03387f080df035c0674013802605a40c2401390161fc43d888090006006c009402b87de2cd2009c7fd0026033a014c4e309d2134440387f70052202c4bb81850ba603c401587ef044a04743b486b710162afc148814f01e500a6271880709d2133406f80288057041c04040298fe21fdc01481530006029406b8449028100a63f887f7005e172401585cb014a0e540038541088a0e5c54983c90b4200a4051806e81d703ac067412b845e14940954185830a1f2a0c3ca9f13e904ae27989f481e31344271803f100d018606880d900c2087a06ac0f1006500be01780d5025600ac4a7897710a503562e485cb01aa111403b40e181c2030407c418591da0094406417f89c22aca056c0ad1159006611b80188297093c5d740c781c60b2406340ad82962132019c0ad006500260f2800882f7077c0194179861a00ca0bbc991006502ce059803282e707942a7406f83ca01ba0b8c1e503c105be2a5803282db079414741678a6a00ca0b2c5450065057e0d0803282af0a1c0194155809629820a9c7c9004f009c2e04151873a00ca0a7c0ed01ea182a04cc1a30065022e0d280751309009e2e2802704861f1a013c5b50f7e16cc013808b0f7213d43d840278b621f2c2d98099004e1f0a06ac0d50065003e0078032829b13ac5bd808b1175005600b800d002a0b120a5c0030f8501b6292806d1246179a066c227035a0334436411d8a5204720a3c11307c105160ac816d00f902560478095008505062e485cb000e0f2209fc41f02bd04f608983c48127044c1e1408181da024a019c033102a209c4b087ec8067209c01980810b62171c41540818b82209a019c7ed104e00cc40d87b301021f3c009802481031fb441488110066206c3d9813d103a209c00d813f01021b44412413f95da209a09ec94d104d010e17d8042817302e41e541398b560972015c003129e00bc015412181a6041c0904137820e165a05bc0d101b202da099c19910d1013634a88fb095201342c8412f8ffa22cc53180a5814a22ca066c8ff00b5029606687bd11661ff401280a5025615f44a688a882571ff445689c71165047613885e082330a5455040cd8b662bac3fe40ad81661672052c96110f500960528977015a17042da85c512c2231426684eb11160fbc045802511b502b64bb80cd116d020604580ad00e60202052c4df014a170a082c10501820472066c00310a9025e16e80cd0c3a0052017c1110232214c3f8802f0b92172c4a78077012e210c27a8968823304443f8811115da214a00ec01d113d032600e8a388063007401840c7803a0e32061c01d04f902d600e892c8157007436d407f803a18aa03ec01d0c8101ee00e8624807303c4090402f805e253c2e585c90936151c433816f002a005c00680390e6100060008852805f172c2e482e7005e01ec258402f8b92172c173802f00fa11141e4819f01a202da03ec5c90b960b9c0178015002e02aa017c5cb0b9200bc0068445079101ee2a38077908e01a600a8017001a01a2019c7b30006204200ec0c7113a007409588a106660cc4194807d00f601dc1b785c10b622294009863f0fb6211200ec12b114200741998331065201f403d807706e20dac422807f114a03b444c8141027a004c09c863f006609e4512889280ff02d444e833306620ca403e807b00ee1fe4275807f146902d64b4889c803b227405a8893003a13ac3fc4081820e034c08c808b013e001c18e401d803a02042de40b5803a227405a887900ca2bb43fc40b5827e02061998331065201f403d80770b6216d409788a4803b04cc0a0801d113a050c04088a50ba204da040c9690ff201fe26f84f500ca21e200ec89d003a05041998331065201f403d8077010221e4094803507c201fa040c12b003a16cc44984d10926030c39587710cb22294394871d026605040a188a1020e048c0388115019215ac30580b51416205c4a287f8803b04ac45081330282050c0a28073020e2274091807108120454064850f013e020405a88910b2e182c2da8513114a007432c414590f2224c0a08133113a13a40a18a85026605040a181150192173c4b488a4828703c407781228283044c069889d112221e42da813f8b7a13d43fc4133913204cc44e88910b6a04f42de406580ea019209ec13d1126138c44e413d827a135c44e413d899a019443c84f30ff101960698064827701d44ae41338266226209cc3c301de045409bc5cf019104ce44e811307c204cc26b84ef011621e2099c5c51139031e0638844825f03d403f412b825625dc44e412b8b8e2292032c0650049014e19e8052804709dc011405d84d60172094c5bb1325049e13b8a9c814b16dc052412588de0fe2038c48f00e1048e243807082431244038411f82e201c208cc46300e10456216807082270fb4038410f88f601c2086c48100e104261d28070820f0e7c038410388d601c207dc46500e103d6233807081e30e6403840ef887201c2076c61100e103ae21e807081cf05cc03840df8c2601c206dc60f00e1034e1f98070819b14dc4ae40c9802e005400686aa818f1eec001888c81870db41b884b68137) (q (ReplayFast.packedGroup 6 0x102402c83c8806709b43d2816b0bc61da43b386b70e2a26cc4368a8d00fe1b94524402f8016063c057801d0a4e1464136816b060201440a589c1024a089c11a83cd01d202f4080802f0e4a1da456885e3016a10241e48119052a0b1c35684a50d3204e2017c16b0d6e18cc0c4401d84da05ac33889dd013a089c11a87690ec60a5403d86830e3e266c251862309260074099402d8f62002c4e387c8805303bc08a8792801305643c94007800e2024005800901da27444034009800e20243d880a300162744403807901e5001e014800b005a02041d8800702a60574019800904ea00bc01d800b0762054c0ae8275005e253c00584eb11ce01e40d340098066001c004805301da2f02004c033000e00b40408029129e1b444738079118600240cd812900c60282004c007129e00cc368800911cd00ee02980ed11cd00ce00380328073035c4754033929e23aa017c52109ce08ac0cb81810572012c0288047009a1aca004c0330011001e00589c7000d0026040802d005206140068103005e03bc01c815102ad001e014802d04f2020400580a90f922cf400381970456239403c800909aa251401d806b0e4a221c34180d3020e072c022831f00b30b5c006c17f02b201a2004c081005200b400580a9167a239403c8279000e1f242ed803f029a025408b8061011209440698073001206b405c4007967a00a401687c902ba1e94040800b11ca01e4460800d092601642a8819b00c6135444380070282089c11a872f0e5a18cc34b805105e22e9c07e80c7062501660198082800f2cf4472807911821f240ae8007052206840d182b1011a1ab40848727006615440cd81990282221c0698143012e048a019c1a303420234084805901b600ca003cb3d11ca01e43e4815d010615440cd80070e5e18cc341805b110e018e0698063028605fc034406381b603ec04f405b80a2085402d4007814e23044728b3d028212e444381a901a6041c12b800701a228bc031810300e1001e069819d00d2001c07783ca810706140bf815902062e2c06a8068801b020459e802d11ca01e40c9803f00e60254030800d0342068c059808301190036040818502b200bc00640a984f214243e44081810200b2050c94f1111027e09081070292055c06d80a100b2066c03b800702ca0da203cc0f50226050c0d74059821e054403b4033830a05fc0ac81a1006500be08180db016601e40b3802e806700cc017c16500ed00b600589c710a500a6005802f0fe21ec405180eb00de04f440487ff0b6a00a401787b11012028c075806f027a1ffc2da800b005a06d2017c00b138e253c475802f02c61f2409780eb00de0164044c00b00d6221a02cc0d3078901060a6883a805b03b407580cf00de0f1401680d3021a047c073818302da00ca017c00b138e253c0b1802f025e037c075806f019e0f1401680d3021a047c0738183011100be0058163025e03ac429806f019e0f1412883c90f9223945a180d3031e0b1c2738237095228ac443400b80162132016c06f026203ac1e480d30059002e46b80ad12ee002c40189611102253445d83ef07860b5c020400b801603bc4bb80408017002c3e1801b005d002e00587c3015a200c46b802f01e21024075814f034a008c5768b8311aa170402c809f015103c646b8803015a03c402c85c113be02a62da88ba805f044446c400b91ae002c40186d111a9002e46b80ad0016033c078825102be200c0178175078e2c8400385c10b8a16cc2da84cd025a02a2017c8d7015a06ac1f7802e8357200c46b8961110106264d980c2811302340598088805f253445d400b8f86235c005801b100602b401788bb031216c40a3812d0b8906262e088d6805f253446b400b91b2002c01788d510061b4446b40f180de02b2017c189005d0396072862305e206ac07881c6830f08cc0c38374836b16fc271880683671254253413180de03ac1e2402d805a04c20d8c003025d06be0bf815900ed06b62028511035900a601485be835b0d9403b41a79386230a0a3c0f5028d058e3e4800310a501060bf8159170500560bf8159002a0102027c04f045a058a09bc11301ea0f92039c073026d067608a83c482eb053c1e2410f82ce00ca03cc0d3021e167403c85a0825304a401f416d833a023203cc079007d045e08b816c82af045c0ba40cf82ae033a08fc11f019d039e07380ce834b111c06741858c160612081c10303090216042818483470a940c241a1854e0612043c087030906762b88184833715ac0c2403f807e06120ccc60903090626306818482ff17440c241598b9e06120a6c5d3030905062dd817e805313ac014412d89be053205bcb7b031100361e28b2113fe04540064065816e0a82021c065008503ee077806881b703ec0c24097822a01a2029c0db0309009601284cd00a6174401e812c80a7009426688e50282136c048818b02762f1404c80550542025c2e78172807b0cfc029401f84660acc149803d1692046405a8517003d051614080ce803f0ae40ac845510da051405a863b03a6007a061c051133203f405880c281db03b40c240f581ea0612035c85304ee014410e806b0cf9064e0c288e50ba22e2a041c8e50106061459e81090066168403c803e826304c4067418b833e24f20c4c88709da235a0a0c88709e62392012c0250282214a012c141004a) (ReplayFast.packedGroup 5 0x41452883d5002e000a009c01500ce1f240d88069003e003c009400180ce0294000800c804f02940a6401d80061adc319868305620a4402d40178caa039200ac10b0005002e00583c8802702940094011860200f400f80c9005a063c0aa400782b62a0a001c0070006058c4594003800e04bc0338003004d001e06b8011000e21bc00a804510ae25843f9401382fe00ea008c01112ee21ba008c0d7000f001c4758011008a202c444896111d50046008888912c2202a003c0a502fe00540228007007e023c0c681cd003a004c42988090f9200944728887004208dc2928051030e012c0ae89ef0d5e1ac4359868b1206197c34a81f10bce162c08d855101ee010c06e8136802705fc01f808f003a00540098159011e00fc0c6817f002e011c07780930086021c0a68170809701bc075806d027a05140218087010a05c200ec17b0075001e0528015008a001c02687a510a620243e4802511ca221c010823700a2012c00e805900c6057444d404d814a001c00a801302fe01340ac80ef00ed001e06c800680c70164128814d022d01660bf806f01d601361e48159008d004e0228013110a1712025c06902fe056401dc04700ee00ec017400781a2001a022c05900960134038806900ca14440b940118022007c02c807100c6011439e80d102d1000608e8000804b0094000404380860002038c18b000101b65808000805700ac000406b97120002034c0990001003e007800080c7022c000405982760002029c96d0001013603a800080970244000401180220002010c0210001011e1738000808b0e0c000404182ee000201fc19f000100f627e8000807705bc000403385c60002017c4b1000100b62598000803f0b74000401d870a04ac036874d083a103435b868f003e010200ac001002200fc01e80148037000404c806f019e0942002c0b10009001e03087308003001c4bb8001000d00260bf80088033107c13c85e6801706940a78076800f253c00380130032002c4e388ea803300b4033801d000e006c20f816b001609e400c87a510de053441d82730ed21d8c3b386b70c661c7c38a8a9b151a01744368033005e006c3d2827904e61da435b8a8d10da017403f86e50ece1c541c8813e806701f420f84ed0176266406180c50182026c30f85191335007601680670016271c003800b095e000c097806f0016001c0678251031e053441d8241003a02dc27680330a4e00ea019c26d0f4a21bc0b5867113ba027411382350ec60a5438f807f0066102420e840d079202ac16381b280670904019802f868a003200ec00b000e09040bc80af031e1e94437801d0a4e00bc443803b8066))) (q (ReplayFast.packedGroup 4 0x44438005006a051c460800f00a2019c004822b004a09dc008815d003a1b3c5d382c7079203bc0064011800a03ac00a80a5002e0f22007c0151011000600280d30001001600a8067000a002e0d887c8800b00543e48003002a21bc002800b110e202415d8039000601440338009045609d40b5841f024e27844e086b10d6a06440ca865f0cfe1c54027899d026a00c405880368017019c004800504ea005400588e506ea1abc481805f0071002e00f8005002a21bc033816b001215f401e807100a6018401588c1101200941e4843311d6049c35786b10d6a240c33f8715003204fc20785130a3a14b400840058006019c004801501ae001400588eb11ca221c010852509b2061a005c01500ce035c4758009000a2394037801f004610241e440058006019c00a80d711d6008443787a502d60ec4004800b110e202415d822b024e014435889c113c2197c0c88195000a246a005c06f003e00f4029800a8013029400a87c900ce06c400780410011003e0098067002a1f240d880610036003c01483c88037029400a87c900ce06c400bc0330011004e00a80670f9206c4013883b01ae23ac00d8809004a008443787a50026221c00180cd00a2107c0ae82730fb61d743b487670e4e1adc319866f0d061c540b082b9056a017406280fd0186) (q (ReplayFast.packedGroup 2 0x51c460800f0466149426c800d017e0154037817d02ba0ae435786b10d66240c32f86950196015c07c80e1000e03fc2c5841501c601242ab400f800600540008887014a001401a81471182019c004827711ca003c012822b00a2003402a806f007e05740bf801d00d61b3c01782c7174d003600180a5002a) (ReplayFast.packedGroup 1 0xce00540058001002a00e2000c0150f92000c004806704ee001400a80a50f4a21bc0008035110e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h44 h58 h64 h90 h91 h92 h122 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3992 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1132 7),(R Z2299 u61 61),(R u125 Z3239 125)⟩,⟨⟨(R u71 Z319 71),Z4108,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u90 Z1532 90),Z2479,Z3514⟩,⟨Z599,Z1818,(R (R Z2699 u84 84) u124 124),Z3752⟩,⟨(R u1 Z819 1),Z2025,Z2862,Z3901⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4011,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1174 71),Z2346,Z3321⟩,⟨⟨(R u71 Z362 71),Z4128,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1591 91),(R Z2562 u58 58),Z3602⟩,⟨Z678,Z1867,Z2766,Z3780⟩,⟨(R u90 Z907 90),Z2055,Z2911,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4066 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1229 u84 84) u96 96),Z2370,Z3384⟩,⟨⟨Z441,(R Z4144 u124 124),Z441,Z441⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u113 113) u123 123),Z3645⟩,⟨(R u7 Z725 7),(R u101 Z1898 101),Z2793,Z3825⟩,⟨Z989,Z2158,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4088,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1472 u61 61),Z2408,Z3437⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,Z1754,Z2657,Z3691⟩,⟨Z772,(R u101 Z1937 101),Z2821,Z3875⟩,⟨(R Z1073 u69 69),(R (R Z2217 u105 105) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3996 u84 84) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1143 7),Z2329,Z3257⟩,⟨⟨(R u71 Z328 71),Z4112,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u90 Z1544 90),Z2483,Z3524⟩,⟨(R Z620 u5 5),Z1831,(R u37 Z2712 37),Z3756⟩,⟨(R u65 Z843 65),Z2030,(R Z2880 u64 64),(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4015,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1191,Z2351,Z3327⟩,⟨⟨(R u71 Z368 71),Z4132,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1603 u96 96),(R Z2567 u58 58),Z3611⟩,⟨Z700,(R u37 Z1873 37),Z2771,Z3786⟩,⟨Z917,(R u57 Z2067 57),(R u57 Z2926 57),Z3935⟩⟩,⟨⟨⟨Z156,(R Z4071 u96 96),Z156,Z156⟩,(R (R Z1256 u26 26) u27 27),Z2374,Z3390⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,Z1724,(R Z2645 u123 123),Z3654⟩,⟨(R u71 Z740 71),(R u37 Z1907 37),Z2797,Z3829⟩,⟨(R Z995 u28 28),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3136 121) 125),(R (R Z3957 u76 76) u124 124)⟩⟩,⟨⟨⟨Z288,Z4094,Z288,Z288⟩,Z1502,Z2415,Z3449⟩,⟨⟨(R u91 Z535 91),Z4164,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1760,Z2661,Z3708⟩,⟨Z776,Z1957,Z2833,Z3879⟩,⟨Z1087,(R Z2221 u123 123),(R u125 Z3186 125),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4002 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1149 7),Z2335,Z3298⟩,⟨⟨(R u7 Z335 7),Z4116,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1553,Z2487,Z3536⟩,⟨Z631,(R Z1842 u44 44),(R u125 (R u101 Z2734 101) 125),Z3760⟩,⟨Z865,Z2034,(R Z2885 u64 64),Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1196,Z2359,Z3337⟩,⟨⟨(R u1 Z389 1),Z4136,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1627 u28 28),(R (R Z2592 u113 113) u122 122),Z3616⟩,⟨Z704,(R u37 Z1879 37),Z2780,Z3801⟩,⟨(R Z943 u27 27),Z2117,(R u57 Z3000 57),(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4075 u96 96),Z161,Z161⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2385,Z3417⟩,⟨⟨(R u90 Z476 90),Z4152,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1732,Z2649,Z3661⟩,⟨Z758,(R u37 Z1911 37),Z2806,Z3835⟩,⟨Z1028,Z2185,(R u125 (R u121 Z3143 121) 125),Z3964⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4098 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1509,Z2437,Z3469⟩,⟨Z548,Z1773,Z2665,Z3715⟩,⟨Z788,(R u37 (R u7 Z1974 7) 37),Z2841,Z3883⟩,⟨Z1100,Z2254,Z3211,(R (R Z3984 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1163 71),Z2341,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u7 Z343 7),Z4124,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1562,(R u57 Z2503 57),Z3589⟩,⟨Z659,Z1852,Z2758,Z3764⟩,⟨Z880,Z2051,Z2907,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4061,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,Z2366,Z3372⟩,⟨⟨(R u65 Z415 65),Z4140,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1632 u28 28) u64 64),Z2616,Z3620⟩,⟨(R u7 Z716 7),(R u37 (R Z1888 u5 5) 37),Z2786,Z3816⟩,⟨Z971,(R (R Z2140 u44 44) u58 58),(R u57 Z3011 57),(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z259,Z4080,Z259,Z259⟩,Z1447,Z2394,Z3430⟩,⟨⟨(R u90 Z486 90),Z4156,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1750,Z2653,Z3668⟩,⟨Z768,(R u101 Z1932 101),Z2811,Z3866⟩,⟨Z1050,(R Z2192 u44 44),(R u125 Z3155 125),Z3969⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4103,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1516,(R (R Z2461 u44 44) u64 64),Z3506⟩,⟨(R (R Z569 u28 28) u44 44),Z1799,Z2676,Z3724⟩,⟨(R (R Z809 u76 76) u96 96),(R u101 (R u71 Z2000 71) 101),Z2856,Z3897⟩,⟨Z1126,(R (R Z2274 u76 76) u124 124),(R (R Z3233 u61 61) u64 64),(R Z3988 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3993 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1135 7),(R u101 Z2304 101),(R u125 Z3251 125)⟩,⟨⟨(R u71 Z320 71),Z4109,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u90 Z1533 90),Z2480,Z3515⟩,⟨Z602,Z1819,Z2700,Z3753⟩,⟨(R u1 Z823 1),Z2026,Z2871,Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1175 71),Z2347,Z3322⟩,⟨⟨(R u71 Z363 71),Z4129,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z1592 91),(R Z2563 u58 58),Z3608⟩,⟨Z682,Z1868,Z2767,Z3782⟩,⟨(R u90 Z908 90),Z2056,(R u57 Z2920 57),Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4067 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1233 u84 84) u96 96),Z2371,Z3385⟩,⟨⟨Z444,Z4145,Z444,Z444⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123),Z3651⟩,⟨(R u71 Z733 71),(R u101 (R Z1904 u69 69) 101),Z2794,Z3826⟩,⟨(R Z991 u28 28),(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4090,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1473 u61 61),Z2409,Z3439⟩,⟨⟨Z500,Z4161,Z500,Z500⟩,Z1755,Z2658,Z3692⟩,⟨Z773,(R u101 Z1938 101),Z2824,Z3876⟩,⟨(R Z1075 u69 69),(R Z2218 u105 105),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3997 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1145 7),Z2330,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z330 71),Z4113,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1545 90),Z2484,Z3528⟩,⟨(R Z621 u5 5),Z1834,(R u37 Z2716 37),Z3757⟩,⟨(R u65 Z849 65),Z2031,(R Z2881 u64 64),Z3914⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1193,Z2353,Z3328⟩,⟨⟨(R u71 Z369 71),Z4133,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1608,(R (R Z2588 u113 113) u122 122),Z3613⟩,⟨Z701,(R u37 Z1874 37),Z2772,Z3787⟩,⟨Z921,(R u57 Z2070 57),(R u57 Z2927 57),Z3936⟩⟩,⟨⟨⟨Z158,(R Z4072 u96 96),Z158,Z158⟩,(R u92 (R u90 Z1325 90) 92),Z2375,Z3395⟩,⟨⟨(R Z465 u26 26),Z4149,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1726,(R (R Z2646 u113 113) u123 123),Z3656⟩,⟨(R u71 Z742 71),(R u37 Z1908 37),Z2798,Z3830⟩,⟨(R Z996 u28 28),(R Z2169 u122 122),(R u125 (R u121 Z3137 121) 125),(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z290,Z4095,Z290,Z290⟩,Z1503,Z2418,Z3452⟩,⟨⟨(R u91 Z538 91),(R Z4165 u124 124),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1761,Z2662,Z3710⟩,⟨Z777,(R u37 (R u7 Z1962 7) 37),Z2834,Z3880⟩,⟨Z1092,(R (R Z2222 u105 105) u123 123),(R u125 Z3193 125),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1151,Z2336,Z3304⟩,⟨⟨(R u7 Z338 7),Z4120,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1555,(R u57 Z2490 57),Z3545⟩,⟨Z632,(R Z1843 u44 44),Z2753,Z3761⟩,⟨Z868,Z2035,Z2902,Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4057,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1197,Z2361,Z3339⟩,⟨⟨(R u1 Z398 1),(R Z4137 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1628 u28 28) u64 64),(R Z2593 u122 122),Z3617⟩,⟨Z705,(R u37 Z1880 37),Z2781,Z3803⟩,⟨(R u91 Z958 91),Z2126,(R u57 Z3001 57),(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4076 u96 96) u124 124),Z164,Z164⟩,(R u92 (R u91 Z1373 91) 92),Z2388,Z3424⟩,⟨⟨(R u90 Z483 90),Z4153,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1734,Z2650,Z3663⟩,⟨Z759,(R u37 Z1912 37),Z2807,Z3837⟩,⟨Z1032,Z2188,(R u125 (R u121 Z3144 121) 125),Z3966⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4099,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1510,(R (R Z2456 u44 44) u64 64),Z3500⟩,⟨Z551,Z1787,Z2666,Z3716⟩,⟨Z799,(R u101 (R u71 Z1988 71) 101),Z2843,Z3885⟩,⟨Z1102,Z2260,Z3230,(R Z3985 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1165 71),Z2342,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u7 Z344 7),Z4125,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1563,Z2541,Z3591⟩,⟨Z670,Z1858,Z2760,Z3775⟩,⟨(R u90 Z895 90),Z2052,Z2908,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4062 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1205,Z2367,Z3373⟩,⟨⟨(R u65 Z424 65),Z4141,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2618,Z3632⟩,⟨(R u7 Z719 7),(R u101 Z1890 101),Z2790,Z3820⟩,⟨Z973,(R (R Z2141 u44 44) u58 58),(R u57 Z3013 57),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z261,Z4083,Z261,Z261⟩,(R Z1469 u61 61),Z2401,Z3432⟩,⟨⟨(R Z488 u76 76),Z4157,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1751,Z2654,Z3670⟩,⟨Z769,(R u101 Z1933 101),Z2813,Z3868⟩,⟨Z1051,(R Z2193 u44 44),Z3158,Z3970⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4105,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1520,Z2466,Z3508⟩,⟨(R (R Z570 u28 28) u44 44),Z1813,Z2679,Z3733⟩,⟨(R (R Z810 u76 76) u96 96),Z2011,Z2858,Z3898⟩,⟨Z1127,(R (R Z2275 u76 76) u124 124),(R (R Z3234 u61 61) u64 64),(R Z3989 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3994 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1137 7),(R u125 (R u101 Z2310 101) 125),(R u125 Z3252 125)⟩,⟨⟨(R u71 Z321 71),Z4110,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1534,Z2481,Z3519⟩,⟨Z605,Z1824,(R u37 Z2703 37),Z3754⟩,⟨(R u1 Z825 1),Z2028,Z2872,Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4013,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,Z2348,Z3323⟩,⟨⟨(R u71 Z365 71),Z4130,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 Z1597 91),(R Z2565 u58 58),Z3609⟩,⟨Z689,Z1869,Z2768,Z3783⟩,⟨(R u90 Z910 90),Z2057,(R u57 Z2921 57),(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4068 u96 96),Z141,Z141⟩,(R u57 Z1253 57),Z2372,Z3386⟩,⟨⟨Z451,Z4146,Z451,Z451⟩,(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113),Z3652⟩,⟨(R u71 Z736 71),Z1905,Z2795,Z3827⟩,⟨(R Z992 u28 28),(R (R Z2166 u105 105) u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4091,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1494 u89 89),Z2411,Z3443⟩,⟨⟨(R Z519 u27 27),(R Z4162 u124 124),(R Z519 u27 27),(R Z519 u27 27)⟩,Z1756,Z2659,Z3696⟩,⟨Z774,(R u101 Z1939 101),Z2829,Z3877⟩,⟨Z1076,(R (R Z2219 u105 105) u123 123),(R (R Z3183 u58 58) u61 61),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3998 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1146 7),Z2332,Z3292⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4114,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1546,Z2485,Z3531⟩,⟨Z626,(R Z1839 u44 44),(R Z2722 u61 61),Z3758⟩,⟨(R (R Z859 u89 89) u113 113),Z2032,(R Z2883 u64 64),Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4052,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1194,Z2356,Z3331⟩,⟨⟨(R u71 Z370 71),Z4134,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1609,(R (R Z2589 u113 113) u122 122),Z3614⟩,⟨Z702,(R u37 Z1875 37),Z2773,Z3791⟩,⟨Z924,(R u57 Z2074 57),(R u57 Z2928 57),Z3937⟩⟩,⟨⟨⟨Z159,(R Z4073 u96 96),Z159,Z159⟩,(R u92 (R u90 Z1326 90) 92),Z2382,Z3397⟩,⟨⟨(R u90 Z472 90),(R Z4150 u124 124),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1728,Z2647,Z3658⟩,⟨(R u71 Z745 71),(R u37 Z1909 37),Z2799,Z3832⟩,⟨Z1023,Z2170,(R u125 (R u121 Z3138 121) 125),(R Z3960 u84 84)⟩⟩,⟨⟨⟨Z293,Z4096,Z293,Z293⟩,Z1504,Z2432,Z3454⟩,⟨⟨(R Z541 u76 76),(R Z4166 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,Z1763,Z2663,Z3712⟩,⟨Z778,(R u37 (R u7 Z1971 7) 37),Z2837,Z3881⟩,⟨Z1097,Z2250,Z3198,(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1158 71),Z2339,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u7 Z340 7),Z4121,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1556,(R u57 Z2493 57),Z3555⟩,⟨(R Z651 u69 69),(R Z1844 u44 44),Z2755,Z3762⟩,⟨Z876,Z2048,Z2903,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,Z2362,Z3351⟩,⟨⟨(R u1 Z401 1),Z4138,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1629 u28 28) u64 64),Z2594,Z3618⟩,⟨(R u7 Z710 7),(R u37 Z1883 37),Z2783,Z3809⟩,⟨(R u91 Z961 91),Z2135,(R u57 Z3002 57),(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4078 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u92 (R u91 Z1375 91) 92),Z2389,Z3425⟩,⟨⟨Z484,Z4154,Z484,Z484⟩,Z1735,Z2651,Z3665⟩,⟨Z761,(R u37 Z1913 37),Z2808,Z3854⟩,⟨Z1038,Z2189,(R u125 (R u121 Z3149 121) 125),Z3967⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4100,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1514,(R (R Z2458 u44 44) u64 64),Z3501⟩,⟨Z557,Z1788,Z2667,Z3718⟩,⟨(R (R Z805 u76 76) u96 96),(R u101 (R u71 Z1997 71) 101),Z2850,Z3886⟩,⟨Z1123,(R (R Z2272 u76 76) u124 124),Z3231,(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4009,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),Z2343,Z3318⟩,⟨⟨Z360,(R Z4126 u124 124),Z360,Z360⟩,Z1569,Z2553,Z3593⟩,⟨Z675,Z1865,Z2762,Z3776⟩,⟨Z897,Z2053,Z2909,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1212,Z2368,Z3375⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4142,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u37 (R u1 Z1672 1) 37),Z2619,Z3635⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),Z2791,Z3823⟩,⟨Z976,(R Z2142 u58 58),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z264,Z4086,Z264,Z264⟩,(R Z1470 u61 61),Z2404,Z3433⟩,⟨⟨Z493,Z4158,Z493,Z493⟩,Z1752,Z2655,Z3689⟩,⟨Z770,(R u101 Z1934 101),Z2815,Z3873⟩,⟨Z1054,(R Z2194 u44 44),Z3178,Z3972⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4106,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1525 u26 26),Z2468,Z3509⟩,⟨(R (R Z571 u28 28) u44 44),Z1814,Z2685,Z3739⟩,⟨Z811,Z2022,Z2859,(R Z3899 u84 84)⟩,⟨Z1128,(R u37 Z2278 37),(R (R Z3235 u61 61) u64 64),(R Z3990 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3995 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1139 7),(R u101 Z2317 101),(R u125 Z3253 125)⟩,⟨⟨(R u71 Z327 71),(R Z4111 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u90 Z1543 90),Z2482,Z3521⟩,⟨Z609,Z1830,(R u37 Z2710 37),Z3755⟩,⟨(R u1 Z828 1),Z2029,Z2878,(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4014 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1187,Z2349,Z3324⟩,⟨⟨(R u71 Z367 71),Z4131,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u91 Z1598 91),(R Z2566 u58 58),Z3610⟩,⟨Z694,Z1870,Z2770,Z3784⟩,⟨(R Z913 u84 84),Z2059,(R u57 Z2922 57),(R Z3934 u124 124)⟩⟩,⟨⟨⟨Z155,(R Z4069 u96 96),Z155,Z155⟩,(R u57 Z1254 57),Z2373,Z3388⟩,⟨⟨Z453,Z4147,Z453,Z453⟩,Z1712,(R (R Z2644 u113 113) u123 123),Z3653⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),Z2796,Z3828⟩,⟨(R Z994 u28 28),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3132 121) 125),(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z287,Z4092,Z287,Z287⟩,Z1500,Z2414,Z3445⟩,⟨⟨(R u91 Z531 91),Z4163,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1758,Z2660,Z3707⟩,⟨Z775,(R u101 Z1941 101),Z2831,Z3878⟩,⟨Z1079,(R (R Z2220 u105 105) u123 123),(R (R Z3184 u58 58) u64 64),(R Z3977 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1148 7),Z2333,Z3293⟩,⟨⟨Z334,Z4115,Z334,Z334⟩,(R Z1550 u96 96),Z2486,Z3534⟩,⟨Z628,Z1841,(R u101 Z2729 101),Z3759⟩,⟨Z864,Z2033,(R Z2884 u64 64),Z3919⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4053,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1195,Z2358,Z3333⟩,⟨⟨Z387,Z4135,Z387,Z387⟩,Z1614,(R (R Z2591 u113 113) u122 122),Z3615⟩,⟨Z703,(R u37 Z1876 37),Z2776,Z3792⟩,⟨(R Z938 u27 27),(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3938⟩⟩,⟨⟨⟨Z160,(R Z4074 u96 96),Z160,Z160⟩,(R u92 (R u90 Z1328 90) 92),Z2383,Z3408⟩,⟨⟨Z473,Z4151,Z473,Z473⟩,Z1729,Z2648,Z3660⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),Z2803,Z3833⟩,⟨Z1025,Z2183,(R u125 (R u121 Z3142 121) 125),Z3961⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4097 u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1508,Z2435,Z3458⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,Z1765,Z2664,Z3713⟩,⟨Z780,(R u37 (R u7 Z1973 7) 37),Z2839,Z3882⟩,⟨Z1098,Z2251,(R Z3210 u122 122),(R Z3983 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4006,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1161 71),Z2340,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u7 Z341 7),Z4123,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1557,(R u57 Z2497 57),Z3557⟩,⟨Z652,Z1846,Z2757,Z3763⟩,⟨Z877,Z2049,Z2906,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4060,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1200,Z2365,Z3359⟩,⟨⟨Z410,Z4139,Z410,Z410⟩,(R (R Z1631 u28 28) u64 64),Z2615,Z3619⟩,⟨(R u7 Z713 7),(R u37 Z1885 37),Z2784,Z3813⟩,⟨(R Z966 u84 84),(R (R Z2138 u44 44) u58 58),(R u57 Z3010 57),(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z247,Z4079,Z247,Z247⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2392,Z3427⟩,⟨⟨(R u90 Z485 90),(R Z4155 u124 124),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1749,Z2652,Z3666⟩,⟨Z764,(R u37 Z1915 37),Z2810,Z3861⟩,⟨(R Z1046 u5 5),(R Z2191 u44 44),(R u125 (R u121 Z3150 121) 125),Z3968⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4102,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1515,(R (R Z2460 u44 44) u64 64),Z3505⟩,⟨(R Z567 u28 28),Z1791,Z2674,Z3719⟩,⟨(R (R Z807 u76 76) u96 96),(R u101 (R u71 Z1999 71) 101),Z2855,(R Z3896 u76 76)⟩,⟨Z1124,(R (R Z2273 u76 76) u124 124),(R (R Z3232 u61 61) u64 64),(R Z3987 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1169 71),Z2345,Z3319⟩,⟨⟨(R u71 Z361 71),(R Z4127 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1579 u27 27),Z2560,Z3599⟩,⟨Z676,Z1866,Z2764,Z3778⟩,⟨(R u90 Z899 90),Z2054,Z2910,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1224,Z2369,Z3382⟩,⟨⟨Z440,Z4143,Z440,Z440⟩,(R u37 (R u1 Z1677 1) 37),Z2627,Z3641⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),Z2792,Z3824⟩,⟨Z982,(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),(R Z3952 u76 76)⟩⟩,⟨⟨⟨Z267,Z4087,Z267,Z267⟩,(R Z1471 u61 61),Z2406,Z3434⟩,⟨⟨Z494,(R Z4159 u124 124),Z494,Z494⟩,Z1753,Z2656,Z3690⟩,⟨Z771,(R u101 Z1936 101),Z2817,Z3874⟩,⟨Z1056,(R Z2195 u44 44),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3973⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4107,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u90 Z1531 90),Z2471,Z3510⟩,⟨(R (R Z572 u28 28) u44 44),Z1817,(R (R Z2697 u84 84) u124 124),Z3746⟩,⟨(R u1 Z814 1),Z2023,Z2860,(R Z3900 u84 84)⟩,⟨Z1129,(R u37 Z2291 37),(R Z3237 u61 61),(R Z3991 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
