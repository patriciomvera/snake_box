import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2469158 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716705222823) (lf 14832771277) (lf 3506485)) (node (lf 927837191354318982) (lf 97318524526761) (lf 105784551419033653416149022) (lf 3441023)) (node (lf 10404368998033204142098) (lf 34638576050203) (lf 15906726061) (lf 11274936360)) (node (lf 123705863905425) (lf 140200551866527) (lf 1153061708313116862) (lf 126456722931776))) (node (node (lf 4630814725) (lf 129205167038635) (lf 12396644407632502292552) (lf 3522881)) (node (lf 7674638256168252833928) (lf 7084346957107568115856) (lf 1153045214564941984) (lf 13422362631)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 17114718443) (lf 11543429164)) (node (lf 55528894275619) (lf 141300197744829) (lf 3252619) (lf 139651399532616))) (node (node (lf 1368199) (lf 130303739076749) (lf 1540282755446259734) (lf 3318163)) (node (lf 12147957909) (lf 103916265447589) (lf 7449927719) (lf 94568200896536)) (node (lf 12819112095) (lf 9298023808194401697948) (lf 1007715) (lf 126455917625396)) (node (lf 125906229469349) (lf 11953832472922519257092) (lf 3490065) (lf 17046683734))) (node (node (lf 95118293082253) (lf 12819243183) (lf 68725987057693) (lf 3359091)) (node (lf 1677910037) (lf 104465954168998) (lf 7449976939) (lf 94568469331996)) (node (lf 35736342700049) (lf 69823216705583) (lf 139104127525053) (lf 12482797626)) (node (lf 100617059377319) (lf 110514207752328) (lf 3227943) (lf 100617059377319)))) (node (node (node (lf 9518817198302440767492) (lf 828759099802173604) (lf 15906611405) (lf 3424567)) (node (lf 3288473609) (lf 11879702697) (lf 139652943691934) (lf 10470088732)) (node (lf 12483543195) (lf 105016045559979) (lf 16980484325) (lf 125355600674856)) (node (lf 8264866511433774596240) (lf 9371810785588751483038) (lf 17249067201) (lf 704579))) (node (node (lf 13221568645) (lf 1053937981860438178) (lf 123709085556881) (lf 3195211)) (node (lf 1220629) (lf 3557187603) (lf 7181475939) (lf 1106006)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 17114718383) (lf 138550008840236)) (node (lf 55528894341157) (lf 106115557171361) (lf 3350935) (lf 15301640271))) (node (node (lf 22541129293829) (lf 8707709976289488486540) (lf 794697) (lf 3514795)) (node (lf 810733705035423876) (lf 103366442524820) (lf 15973802150) (lf 105563317338136)) (node (lf 14966579355) (lf 1564735) (lf 8523849851) (lf 105565330604086)) (node (lf 125905692565637) (lf 13490495621) (lf 3277079) (lf 139653010145376))) (node (node (lf 918828891648401540) (lf 12819226791) (lf 16980386013) (lf 3187075)) (node (lf 88520954929301) (lf 106115288719541) (lf 16040943787) (lf 13892812828)) (node (lf 106113677910173) (lf 106115691405487) (lf 1153060608667254972) (lf 12482953274)) (node (lf 127005338427555) (lf 745549) (lf 3457321) (lf 127005338427555)))) (node (node (node (lf 10872733828) (lf 828759099802157192) (lf 663631) (lf 3391803)) (node (lf 82209907429036952849055752) (lf 11879686313) (lf 6510321697) (lf 11543830572)) (node (lf 51129237069837) (lf 855787295844155546) (lf 16980484269) (lf 98967589650476)) (node (lf 2885984291) (lf 1441187619047604256) (lf 141304224555201) (lf 17046683715))) (node (node (lf 13221666949) (lf 59926403964965) (lf 14027399313) (lf 3342667)) (node (lf 29138736029701) (lf 1482805) (lf 7315693605) (lf 15301927012)) (node (lf 4228128799) (lf 106115557073053) (lf 17248919761) (lf 105565196386356)) (node (lf 125905424130211) (lf 9445602264933595545776) (lf 3490053) (lf 16912449615))) (node (node (lf 110512261111941) (lf 3288719399) (lf 6241869851) (lf 3178861)) (node (lf 47832447049751) (lf 30239992635415) (lf 843877) (lf 13892780056)) (node (lf 8191210140627843104918) (lf 69823350956091) (lf 8523833451) (lf 13893025846)) (node (lf 1368103) (lf 15369543813) (lf 3277083) (lf 138553901154406))) (node (node (lf 385041) (lf 1450033) (lf 14832738461) (lf 3416479)) (node (lf 720660063086346376) (lf 106115288719513) (lf 68726792478765) (lf 126454307012636)) (node (lf 123708011454623) (lf 106115691372703) (lf 1720444884832075870) (lf 138550948364346)) (node (lf 8486322024707295297670) (lf 876635) (lf 3440941) (lf 8486322024707295297670)))) (node (node (node (lf 2483101701) (lf 10994736874783114616866) (lf 1695943) (lf 3375425)) (node (lf 14026940553) (lf 106114751733905) (lf 141302345474257) (lf 12214919222)) (node (lf 10478164982626875768844) (lf 106115557187757) (lf 1957999) (lf 11543273516)) (node (lf 11476983971) (lf 1441187619047604256) (lf 3187075) (lf 123158724870216))) (node (node (lf 188423) (lf 97318390292621) (lf 1810581) (lf 3277149)) (node (lf 99516339658901) (lf 169328347856916) (lf 15369535652) (lf 17046683655)) (node (lf 4228112407) (lf 139100905971885) (lf 130857723101360) (lf 13893009460)) (node (lf 99517413531813) (lf 9445602263833815416992) (lf 3211535) (lf 15033172054))) (node (node (lf 110512261243017) (lf 7449468971) (lf 1810525) (lf 3285391)) (node (lf 100615985504407) (lf 1396146124410372118) (lf 827465) (lf 126454038577176)) (node (lf 53330676293663) (lf 69823350956079) (lf 208915598884972) (lf 126456051843126)) (node (lf 88859811084653856798556166) (lf 1035941177416278150) (lf 3473693) (lf 88859811084653856798556166))) (node (node (lf 9961593105864873607174) (lf 26941055115281) (lf 1826911) (lf 3539325)) (node (lf 828750302635262088) (lf 101716973658265) (lf 13429788191944845590604) (lf 102265856147496)) (node (lf 106113677893777) (lf 105015911309487) (lf 141304358756543) (lf 13893107776)) (node (lf 3288670247) (lf 1679437) (lf 3375413) (lf 3288670247))))) (node (node (node (node (lf 155653) (lf 97318121824393) (lf 15906513101) (lf 3522869)) (node (lf 1187857) (lf 106114751783085) (lf 105785658223678075989245982) (lf 3539327)) (node (lf 10404369013426501148690) (lf 67623924883483) (lf 139104127639781) (lf 13892911144)) (node (lf 123708011454617) (lf 140200551833775) (lf 140203706269886) (lf 138551351017536))) (node (node (lf 78582687194285503361908741) (lf 102816082649251) (lf 123709085556937) (lf 3547567)) (node (lf 1543675923) (lf 3691421747) (lf 1153045214564843680) (lf 13422878792)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 16040943791) (lf 123156845821996)) (node (lf 29140078370853) (lf 141300197744825) (lf 3285391) (lf 704591))) (node (node (lf 1630343) (lf 6936768500368374268044) (lf 794711) (lf 3342687)) (node (lf 10537312389) (lf 103915996881045) (lf 61029808365607) (lf 98966247473176)) (node (lf 14966595743) (lf 9298023808194401632412) (lf 1007667) (lf 138550545711156)) (node (lf 125905424130181) (lf 13758963909) (lf 3178773) (lf 125359358771296))) (node (node (lf 95118293049477) (lf 11745452199) (lf 68725718491165) (lf 3539315)) (node (lf 2214797335) (lf 104465954168982) (lf 7315742763) (lf 98966515908636)) (node (lf 53330676293649) (lf 69823216705567) (lf 140754468831452) (lf 109963645616186)) (node (lf 127005338443943) (lf 114362699792520) (lf 3260711) (lf 127005338443943)))) (node (node (node (lf 1106053) (lf 792726454291169416) (lf 14832738445) (lf 3506487)) (node (lf 5435957257) (lf 12953460911) (lf 1843297) (lf 11274616839)) (node (lf 1286173) (lf 105015911211163) (lf 15906676941) (lf 126455112319016)) (node (lf 8265006124671624773776) (lf 9371810785588483047582) (lf 141304358772929) (lf 15033172035))) (node (node (lf 10000375941) (lf 1053944579064422562) (lf 14027432081) (lf 3244363)) (node (lf 29138736029715) (lf 3959873587) (lf 1876069) (lf 15033171975)) (node (lf 1302559) (lf 106115557138605) (lf 140203773485287) (lf 139649520484396)) (node (lf 55528894275589) (lf 141300197728441) (lf 3416479) (lf 15302516836))) (node (node (lf 40133315338245) (lf 8707709976289488437388) (lf 794649) (lf 3539297)) (node (lf 1237015) (lf 101167217803412) (lf 130857387475110) (lf 10201096216)) (node (lf 12819095703) (lf 35738356244535) (lf 8389615723) (lf 12214362166)) (node (lf 125906229436549) (lf 125907571875973) (lf 3522841) (lf 126459138850916))) (node (node (lf 918828892453732493) (lf 16040452263) (lf 15101304989) (lf 3219847)) (node (lf 84122774184073) (lf 101717107974313) (lf 130857723322538) (lf 10469687324)) (node (lf 123705863954589) (lf 106115691405471) (lf 139104060407996) (lf 123157785346106)) (node (lf 127005875298467) (lf 876621) (lf 3195179) (lf 127005875298467)))) (node (node (node (lf 1089541) (lf 1400875) (lf 778319) (lf 3440955)) (node (lf 9731940489) (lf 106114751766673) (lf 12986944728738600452128) (lf 12080021511)) (node (lf 51129505521685) (lf 103366643761306) (lf 15906480301) (lf 100067101294636)) (node (lf 2886000675) (lf 175926223028272) (lf 17248821441) (lf 13422420040))) (node (node (lf 13221798021) (lf 59926672416805) (lf 15101206673) (lf 3211601)) (node (lf 29139004465157) (lf 29140480991253) (lf 13134568224772871192612) (lf 15435874311)) (node (lf 6375612447) (lf 139101174472877) (lf 17248919729) (lf 12080144436)) (node (lf 99517413499043) (lf 9445602264933595545760) (lf 3547567) (lf 16913129596))) (node (node (lf 92919001391241) (lf 4228259887) (lf 6376087579) (lf 3309933)) (node (lf 84022336846697872777953286) (lf 34638307581975) (lf 6913040425) (lf 10201251864)) (node (lf 1318945) (lf 35738356211759) (lf 8523833403) (lf 12214517814)) (node (lf 30239724216359) (lf 1026932878649892996) (lf 3326235) (lf 139653412798566))) (node (node (lf 647185) (lf 35737416622125) (lf 16980353181) (lf 3441021)) (node (lf 828750302635278484) (lf 101717107875993) (lf 68726792429645) (lf 94569274638376)) (node (lf 88521223381137) (lf 140200686117047) (lf 1720444884832075838) (lf 139650460008506)) (node (lf 1384489) (lf 12175328519692063703106) (lf 3457325) (lf 1384489)))) (node (node (node (lf 4630585349) (lf 10994736881380318601250) (lf 1827023) (lf 3408193)) (node (lf 11879587985) (lf 12953460905) (lf 123709890896033) (lf 12482723847)) (node (lf 121508719763613) (lf 106115557187741) (lf 69826438324327) (lf 109962706092076)) (node (lf 93469629776035) (lf 175926222913568) (lf 3195139) (lf 125357748158536))) (node (node (lf 319495) (lf 130303739125925) (lf 14832672917) (lf 3211615)) (node (lf 10537345173) (lf 1387137825643986964) (lf 129757741613220) (lf 17046757502)) (node (lf 6375596055) (lf 139100905971869) (lf 1153052362329948336) (lf 12080300084)) (node (lf 95119098552453) (lf 565315) (lf 3244303) (lf 15301640278))) (node (node (lf 6198790635083801870468) (lf 7449468967) (lf 68725987057755) (lf 3309935)) (node (lf 86871620378758) (lf 1396149973036613654) (lf 827433) (lf 138548666662936)) (node (lf 35736342732825) (lf 69823350956063) (lf 208915598884956) (lf 138550679928886)) (node (lf 96218610196643) (lf 126457663250566) (lf 3522845) (lf 96218610196643))) (node (node (lf 1302673) (lf 35737416605713) (lf 69825498701911) (lf 3359103)) (node (lf 1269787) (lf 106115288604825) (lf 13429720636300764741676) (lf 105564391079976)) (node (lf 123705863938193) (lf 105015911309471) (lf 140754603065566) (lf 12885606464)) (node (lf 3288670245) (lf 6241755205) (lf 3391797) (lf 3288670245))))) (node (node (node (node (lf 286725) (lf 101716168335497) (lf 14832738501) (lf 3359031)) (node (lf 3288473613) (lf 11879702701) (lf 140202833862815) (lf 10200743943)) (node (lf 102815008792731) (lf 11585104751532957909034) (lf 130307900350637) (lf 11274993704)) (node (lf 123708011454609) (lf 140200551833759) (lf 17249067261) (lf 139650862661696))) (node (node (lf 10000343173) (lf 129205167022243) (lf 14027432137) (lf 3178821)) (node (lf 1812111379) (lf 3959857203) (lf 1153045214430625952) (lf 1105999)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 17114718439) (lf 125355869110316)) (node (lf 29139809902597) (lf 141300197744817) (lf 3293443) (lf 1695830))) (node (node (lf 1122313) (lf 8707709976289488486564) (lf 712777) (lf 3408225)) (node (lf 12147990677) (lf 846777897163456660) (lf 131407143297191) (lf 100065759117336)) (node (lf 10671579287) (lf 9298010295745849426076) (lf 811059) (lf 139650057355316)) (node (lf 99517413499013) (lf 125907840344261) (lf 3211543) (lf 126458870415456))) (node (node (lf 112711552966797) (lf 12819226795) (lf 12839366271999406604316) (lf 3252619)) (node (lf 2214797333) (lf 101167352037526) (lf 7449960491) (lf 105563585773596)) (node (lf 87046200935750735069642768) (lf 69823216672815) (lf 140754468831420) (lf 12482895930)) (node (lf 127005875314855) (lf 114362699776136) (lf 3309863) (lf 127005875314855)))) (node (node (node (lf 1335429) (lf 828755251310133384) (lf 15906480269) (lf 3522871)) (node (lf 3288604689) (lf 106114751766697) (lf 6510338141) (lf 11275395112)) (node (lf 51129505521691) (lf 104466222637226) (lf 15906676909) (lf 138549740404776)) (node (lf 1335331) (lf 1581121) (lf 17249050849) (lf 15301640259))) (node (node (lf 13221601413) (lf 1417261) (lf 15101206729) (lf 3260747)) (node (lf 29139004465171) (lf 3691405347) (lf 7315693667) (lf 15033491552)) (node (lf 2214846491) (lf 106115557138589) (lf 9372022478413690945710) (lf 100067638165556)) (node (lf 95119098552483) (lf 141300197728433) (lf 3449251) (lf 15435874383))) (node (node (lf 92919001325701) (lf 1433647) (lf 598041) (lf 3424613)) (node (lf 30238650343447) (lf 103366241058964) (lf 15503769766) (lf 109961363914776)) (node (lf 14966579351) (lf 35738356244527) (lf 8389615707) (lf 109963377180726)) (node (lf 8412490009117514285188) (lf 15369609413) (lf 3195163) (lf 138553766936676))) (node (node (lf 918828892453707908) (lf 16040583343) (lf 139103322218701) (lf 3375485)) (node (lf 88520954929289) (lf 101717107974297) (lf 1941613) (lf 123155772080156)) (node (lf 106113677910169) (lf 140200686117051) (lf 1153060608667254972) (lf 125356808634426)) (node (lf 127005875364007) (lf 745551) (lf 3309867) (lf 127005875364007)))) (node (node (node (lf 872488965) (lf 32438747504683) (lf 909391) (lf 3522875)) (node (lf 14026940557) (lf 12953460909) (lf 123710025212113) (lf 12080701492)) (node (lf 10477894764999764770828) (lf 104466155389082) (lf 139104127590605) (lf 102266124582956)) (node (lf 11208532131) (lf 175926223028256) (lf 1157564759124213952) (lf 13893173320))) (node (node (lf 7231862348606289805445) (lf 11068262641749675245580) (lf 8265082710607389065360) (lf 3490135)) (node (lf 10182728842672787832836) (lf 1387137825643986964) (lf 15839568068) (lf 15436144742)) (node (lf 2080595991) (lf 139101174472861) (lf 140753462198480) (lf 109963242962996)) (node (lf 125905692565667) (lf 9445602264933595480224) (lf 3383707) (lf 17046683727))) (node (node (lf 110511187435657) (lf 7449485359) (lf 8255135771) (lf 3211631)) (node (lf 84023517438318590189256710) (lf 1396149973036711974) (lf 843849) (lf 123155503644696)) (node (lf 35736342749213) (lf 35738356211743) (lf 2072701) (lf 123157516910646)) (node (lf 56628540153895) (lf 1630279) (lf 3391773) (lf 139654889193596))) (node (node (lf 647199) (lf 35737416622121) (lf 139103053652125) (lf 3473789)) (node (lf 828746454143238280) (lf 106115288703145) (lf 68726792429613) (lf 98967321215016)) (node (lf 106113677893785) (lf 140200686117039) (lf 1720444884831944766) (lf 12885450816)) (node (lf 26940786663461) (lf 1925325) (lf 3522861) (lf 26940786663461)))) (node (node (node (lf 2483200005) (lf 102816082665643) (lf 1958095) (lf 3440961)) (node (lf 14027071633) (lf 11879653521) (lf 1153045214564942032) (lf 12483354682)) (node (lf 121506572181645) (lf 139101174472891) (lf 13503516619794991923246) (lf 11543371820)) (node (lf 1351717) (lf 106115691421873) (lf 3219847) (lf 126457259802696))) (node (node (lf 1122439) (lf 103915460059277) (lf 14765555860) (lf 3244383)) (node (lf 99516071190661) (lf 1387137825643986964) (lf 129757741613220) (lf 85772107743256)) (node (lf 10805829787) (lf 139100905906333) (lf 140753461969072) (lf 123157382692916)) (node (lf 125905692598437) (lf 811075) (lf 3293455) (lf 15435874390))) (node (node (lf 24740957921293) (lf 7449600047) (lf 68725718605853) (lf 3342703)) (node (lf 100066162565254) (lf 105015642742935) (lf 598057) (lf 139648178307096)) (node (lf 35736342732817) (lf 34638576148511) (lf 1711436586065690716) (lf 139650191573046)) (node (lf 100616656707747) (lf 114912455614601) (lf 3178785) (lf 100616656707747))) (node (node (lf 1433745) (lf 35737416572945) (lf 69825364451415) (lf 3383707)) (node (lf 50031738724379) (lf 864792845495894168) (lf 15906726117) (lf 11274838056)) (node (lf 123708011454621) (lf 140200551866551) (lf 140754603065534) (lf 123158187999296)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 3424565) (lf 10920688686960707141640))))) (node (node (node (node (lf 548869) (lf 6789194545579406164104) (lf 13758931085) (lf 3408183)) (node (lf 2214731785) (lf 106114751783081) (lf 123160269275294) (lf 10201653272)) (node (lf 10604478619) (lf 11585104751532957909018) (lf 139104127639725) (lf 123156577386536)) (node (lf 7084274890716363292816) (lf 7084410014100092207262) (lf 17249067233) (lf 13422362691))) (node (node (lf 11074084997) (lf 837765199746654370) (lf 15101206733) (lf 3162443)) (node (lf 1812127763) (lf 3557187619) (lf 6913040483) (lf 704519)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 16040911023) (lf 126455380754476)) (node (lf 55528894308389) (lf 141300197744801) (lf 3318163) (lf 15033172047))) (node (node (lf 13745036271621) (lf 8707655931444491223180) (lf 712729) (lf 3490145)) (node (lf 12147925125) (lf 103366442524836) (lf 15973802182) (lf 102264782405656)) (node (lf 12819095707) (lf 9298023808193998979228) (lf 203417839222834) (lf 102266795671606)) (node (lf 125906229502117) (lf 15369576645) (lf 3227927) (lf 138553498501216))) (node (node (lf 918820095555379332) (lf 16040452267) (lf 15101305037) (lf 3449251)) (node (lf 10330320810210796666888) (lf 855785096552431766) (lf 16040960235) (lf 109961632350236)) (node (lf 88521357631641) (lf 106115691405495) (lf 140754468700348) (lf 13893058618)) (node (lf 100617059360931) (lf 647245) (lf 3326247) (lf 100617059360931)))) (node (node (node (lf 1335431) (lf 828759099802173576) (lf 8707854109071898083468) (lf 3359035)) (node (lf 5436219409) (lf 97318390276241) (lf 6510338081) (lf 11543085063)) (node (lf 15944730714125) (lf 104466222637210) (lf 16980484301) (lf 139649252048936)) (node (lf 2617548835) (lf 35738356162593) (lf 17249050817) (lf 15435874371))) (node (node (lf 11074183301) (lf 59926672416811) (lf 123709085524113) (lf 3293515)) (node (lf 29139004497941) (lf 3691405331) (lf 6778806309) (lf 15301640199)) (node (lf 2214846487) (lf 139101174472885) (lf 16040960177) (lf 102266661453876)) (node (lf 99517145063587) (lf 7121298999747529801888) (lf 3482023) (lf 15436734566))) (node (node (lf 110511187370117) (lf 3288719403) (lf 6376104027) (lf 3457381)) (node (lf 47832447000599) (lf 1499191) (lf 130857387475110) (lf 10201194520)) (node (lf 14966841503) (lf 35738356244511) (lf 8389615675) (lf 12214460470)) (node (lf 8412526040113556504708) (lf 13758931077) (lf 3244315) (lf 139653278580836))) (node (node (lf 253969) (lf 8781505959783715651750) (lf 16980353229) (lf 3391869)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 68726792478821) (lf 125354795368476)) (node (lf 123705863954585) (lf 106115691372719) (lf 2089087) (lf 126456320278586)) (node (lf 6715398561535624495238) (lf 876623) (lf 3391789) (lf 6715398561535624495238)))) (node (node (node (lf 1409359877) (lf 58827831877675) (lf 1712335) (lf 3350935)) (node (lf 11879456905) (lf 11879686289) (lf 123710025212065) (lf 12214255623)) (node (lf 10478164982626875817996) (lf 106115557187765) (lf 9298226494919463764140) (lf 105564659515436)) (node (lf 11476967587) (lf 1441187619047604256) (lf 3162371) (lf 13422477384))) (node (node (lf 73735) (lf 11068532859376786243596) (lf 1810629) (lf 3359067)) (node (lf 86321931657349) (lf 169328347856932) (lf 15839568036) (lf 16912449543)) (node (lf 6375596059) (lf 103915996946589) (lf 140753462198448) (lf 12080242740)) (node (lf 125906229436579) (lf 9445602264933327044768) (lf 3162383) (lf 17047347326))) (node (node (lf 110512261177481) (lf 3154468903) (lf 12765696389844770185242) (lf 3244399)) (node (lf 84023517546408279781031942) (lf 1396149973036711958) (lf 843817) (lf 125354526933016)) (node (lf 35736342749209) (lf 69823350956087) (lf 1711436586065690716) (lf 125356540198966)) (node (lf 88858040197222780681601030) (lf 113263121064070) (lf 3440925) (lf 88858040197222780681601030))) (node (node (lf 647215) (lf 35737416605737) (lf 1135030266232406172) (lf 3506557)) (node (lf 828750302635278472) (lf 106115288703129) (lf 68726792233005) (lf 100066832859176)) (node (lf 123705863938201) (lf 140200686117023) (lf 1720444884026638398) (lf 109964048269376)) (node (lf 2751782949) (lf 15705161932) (lf 3178801) (lf 2751782949)))) (node (node (node (lf 4630683653) (lf 102815948431523) (lf 1712209) (lf 3506497)) (node (lf 14027202705) (lf 12953460881) (lf 1013431976714698912) (lf 12886007872)) (node (lf 6936696433977169445004) (lf 103916399665325) (lf 16040943847) (lf 13892943916)) (node (lf 29139809902627) (lf 106115691421857) (lf 3227907) (lf 138551887888456))) (node (node (lf 1237127) (lf 103915728511117) (lf 6376054807) (lf 3293535)) (node (lf 10268876933) (lf 169328347742228) (lf 1892455) (lf 92369177608216)) (node (lf 10805829783) (lf 7084401006900703232156) (lf 140753327751344) (lf 125356405981236)) (node (lf 99517145063557) (lf 1613893) (lf 3326223) (lf 16912449622))) (node (node (lf 42334217805837) (lf 11879702695) (lf 68725987057741) (lf 3482023)) (node (lf 1253401) (lf 855785096552431766) (lf 1925227) (lf 92369446043676)) (node (lf 53330676293661) (lf 69823216705591) (lf 208915598770268) (lf 105565599039546)) (node (lf 127004935774371) (lf 114362699792580) (lf 3211559) (lf 127004935774371))) (node (node (lf 1433759) (lf 11215841098488869093392) (lf 69825364418591) (lf 3408255)) (node (lf 10404224882845128286226) (lf 1531963) (lf 16980484331) (lf 109962437656616)) (node (lf 106113677861009) (lf 140200551866543) (lf 140754602934462) (lf 125357211287616)) (node (lf 101716168335525) (lf 14027432133) (lf 3473717) (lf 101716168335525))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5e3a984430ea9 0x1f66221844b0da5 0x1f6e3dc84450f31 0x110c3eec4490f2d) (w 0x6fc00847db8fb6 0x1f8617c82c70fbf 0x1f7a3f1c1e5041d 0x5ac04047df835e)) (q (w 0x19a42fb47e582f6 0x1f9e03c827f0b6e 0x14f23f4c6710bf5 0x15623f5c433053a) (w 0x16b42fe47ed8a9e 0x1fc619785648fdf 0x18aa3f9c4690ac5 0x241f9859f0cca))) (q (q (w 0x1fde29083f68feb 0xae2310c5b30c41 0x143c1fb47f98546 0x1ff615282b68ff7) (w 0x167a3ffc65f0c9d 0x16e22cfc0090b42 0x2403c859b0cd6 0x200e33e86049003)) (q (w 0x6cc00848058c32 0x2026338866e900f 0x19c430d480b8c36 0x203e4058394901b) (w 0xae2408c46707ed 0x1fbc3394813854a 0x205e0d382b6902b 0x206614e8053041d)))) (q (q (q (w 0x12da40dc50d096d 0xe4a40ec50d038e 0x8be1828559045e 0x207e14d82fb0411) (w 0x20860b881850101 0xada0f8c19903e1 0x18405048238352 0x209e0d182b6904b)) (q (w 0x16a603c85a90b7d 0xb322dfc19b0021 0x31416648298642 0xa6c0b683b69057) (w 0x16d43308546905b 0x20c626b879c905f 0xb2a419c1810101 0x6c400848358182))) (q (q (w 0x20e633e866c906f 0x1e5a41dc4ed0ab1 0x16cc301483d888e 0x6dc0e580108c07) (w 0x210633e8618907f 0x1822421c1e50999 0x211634086098cce 0xb1a25dc4370975)) (q (w 0x19f433d48478fbe 0x18362d9860c9093 0xe6a420c8410cf5 0x1924323484b8c36) (w 0x2136405839a8c8f 0xe54427c80505ad 0x16e4335862890a3 0x15d2429c07907e6))))) (q (q (q (q (w 0x524083485586be 0x172432c85e290af 0xc00080d303ae 0x138c1f941d7800a) (w 0x46411b83fd08a2 0x17f42d685d70be2 0x85c1f94659856a 0x1bc00380030206)) (q (w 0x85e31485cd00e6 0x3f61f880fd0435 0x14f2261c4c30ae5 0x70410648598536) (w 0xbe437d485b85f2 0x30407a485d85ee 0x83a430c85d10bf 0x219617d88638536))) (q (q (w 0x1c1a433c7310dea 0x219a434c6fb0306 0xa6c29b486790c2 0x21b62c884a490d7) (w 0x21be36182f510c5 0x21c643386c90d7e 0x21ce08c83fd046d 0x21ca43ac5d50bde)) (q (w 0x17f42d685d70be2 0x186c1c88871056a 0x5402288750b56 0x1240238019002e) (w 0x1f0a439c089010e 0x12d243bc77f0306 0xcbc4234879878e 0x21f643b80f690f7)))) (q (q (q (w 0x17c4326c6670c99 0x21c243fc2370966 0x7440238049008a 0x1a7c00848718196) (w 0x83c10681b10536 0xf6c1f1487d90fa 0x1de434f8881885a 0x21f643e82fb0efa)) (q (w 0x219643e88650eed 0x164c43ec42d0949 0x1bfc37d870710d2 0x116427c846110ca) (w 0xf6c1f04865897e 0x1b5c34386d1078e 0x74406588650d9a 0x129c2a34865897e))) (q (q (w 0x138c081830310ca 0x46411b81d901fa 0x19442ef85d10bda 0x169c33085d70be2) (w 0x16b42cc859d0b46 0x18a4316862f0b6a 0x19642fc85fd0c4e 0x1c0028871056a)) (q (w 0x5c00a80450026 0x21c02580730032 0x400188730112 0x1240eb82d305a2) (w 0x7440378071008e 0x7043cd43038196 0x10b41f145a78e6a 0x1986440873c8cb3)))))) (q (q (q (q (q (w 0x219642f87390d2a 0x219643285a70419 0x1ce434a86610e69 0x198417c88648cc3) (w 0x1bfc44087068cc3 0x118433087030d1a 0x12f227cc4bf09f2 0x1b0c330c3c70382)) (q (w 0x13e436686d70d7e 0x76432884d109da 0x167431385df0b32 0x1144271821707e6) (w 0x17ec08c8237056a 0x186c2d585d50bde 0x1c00283030722 0x6400b8015008a))) (q (q (w 0x224043804b00e6 0xb4c168800110e6 0x1c4023804903ae 0xc0e06581d100de) (w 0x142f580fd042d 0xbd442340fd80e2 0x13e634386c3042f 0x166617c82fb0e61)) (q (w 0x189e42d81b90e49 0x189c39f81bd0e21 0x194640685d48c4f 0x1bec42e832b058d) (w 0x211e1468206901b 0x12e242dc2f910bd 0x216c39f8865878e 0xbe410646278c4e)))) (q (q (q (w 0x189e31387350b4e 0x21c61e381bd0971 0x189c36686c10dae 0x1bd40e385be8c4f) (w 0x189c34686f30e12 0x32c02580450026 0x84c023804903a2 0xbec42345bf8606)) (q (w 0x17aa313c77f0e4a 0x21ce2e288478cd6 0xbec14681bd040d 0x22063bb879b0e36) (w 0x42313c8650c4d 0x1c943588883835a 0x221e3488010910b 0x221644281bd0362))) (q (q (w 0x186a313c8810c4e 0xe4415a88818fd2 0x11400986269113 0x222418181d10096) (w 0x75c16982d10b7e 0x1bc03880470092 0x5c00c80870112 0x222e0de820a8c4f)) (q (w 0x1b0436b86c9051a 0xc0c0e880450c4e 0xb4c16885bf1112 0x1c4023804903ae) (w 0x64043808900de 0x6d40cd45bf802e 0x1bcc384868d0022 0x1240e880130b7e))))) (q (q (q (q (w 0x177a2dfc3030426 0x12a40ec8219108e 0x12a60028001094e 0x189e2ce85c501a9) (w 0x1cc2446c85f0e21 0x1a54008488f90be 0x224e0dc81ad1123 0x2234447828d040e)) (q (w 0xa6c38b488f8b32 0x13440ec48958522 0x8642f5859d0bbe 0x16bc32784b309c6) (w 0x223c327c2bb0bfe 0x11400980050002 0x74400c80170036 0x223e03880490952))) (q (q (w 0x225e44688930419 0x1c4414888830415 0x225c44cc2f90d2a 0x114009888f1112) (w 0x2240438019002e 0xb4416981d10196 0x16fc037804703ae 0x223e03880490606)) (q (w 0xa340dc82f5040d 0x225c32786c2912f 0x6c02280050002 0x12a40e88019002e) (w 0x11c36080710092 0x6e4148820a912f 0x1b24444889b8d86 0x11444786c1112e)))) (q (q (q (w 0x2240438019002e 0x75c16882d303a2 0xc0c2df806f008e 0x2032447c0710092) (w 0x1bd2403c68d100e 0x1400088070c9e 0x6400b801b0026 0x12a403781d705a2)) (q (w 0x11c35f86f300e2 0x6cc0cd44a98092 0x12a444486f50022 0x16fc447868d0de6) (w 0x5c00982130606 0x74404480870032 0x1240eb82d105a6 0xc0e0378071008e))) (q (q (w 0x3da254c7df0419 0xa1c2dfc08102da 0x201e33385f08c9f 0x2036433886f0d91) (w 0xad411a88070bf9 0x186c33885ee900f 0x20341c8c391046a 0x19ac2e6480d900e)) (q (w 0x1c7c2df486f8b8a 0x223e14682870d22 0x223c34f88830e2d 0x82a447c20d041e) (w 0x440d68897912a 0x223c17d87170d3e 0xb4c1688303101a 0x1c40eb80130112))))))) (q (q (q (q (q (q (w 0x21c06581d100de 0x6404180470092 0x223e0228015002e 0x168c2e4844301a9) (w 0x426881d90bc6 0x1242e4c0050006 0x178e0378071008e 0xf0c44ec4e707ed)) (q (w 0x164c29e83e50a7e 0x1142f186d5085a 0x11c368804b0d9a 0x1b24146888b0dae) (w 0xc0c406888f0d82 0x1c40eb82d305a2 0x22406581d100de 0x640238049010e))) (q (q (w 0x178e0228015002e 0x224c34887df0e21 0x4c445c899041a 0xb4444481d1008a) (w 0x11c02481d705a6 0x21c044806f00e2 0x1b02447c0170032 0x178c444888f1136)) (q (w 0x5c00a8045101a 0x32c04480870032 0x75c16882d303a2 0x1bc03880470092) (w 0x218437a45e38606 0x164c29f4807900e 0x118408c480d885a 0x224e2888564911f)))) (q (q (q (w 0x1c3444cc3330b1e 0x10ec252489b911e 0x227e216859307ca 0x2286383886901e2) (w 0x16b42eb86fb1136 0x218437a82bb0bfa 0x5402288070de6 0x2240438019002e)) (q (w 0x1c40eb82d10196 0x1afc02586ff00de 0x2192403c049008e 0x149c1ed41c7838e) (w 0x14041fb489b8a72 0xf0c142889b1147 0x5bc1f183e50102 0x3c42e48707085a))) (q (q (w 0x32c04180450182 0x12c37f868d0e06 0xb4444486f50d7e 0x1c402381d705a6) (w 0x64043808900de 0x71c0248709002e 0x222437a83910de6 0xc0c2f186ff100e)) (q (w 0x540eb82d305a2 0x1c40378019002e 0x21c024804b008e 0xc0416a41c78112) (w 0x6bc16341d78556 0xb4e17c87e105a3 0x8441078195039d 0x34c0eb81028607))))) (q (q (q (q (w 0x16742d185c50ba2 0x138c1f980fd0c5a 0x8dc11a845107fa 0x18142eb85f10232) (w 0x17e42fe85b50b5a 0x1c0018001057e 0x1bc00c8017002a 0x224043804700e6)) (q (w 0x20dc25c4007838e 0x97c2df41d7878e 0x1a5439c820d0422 0x193a1c8c695106e) (w 0xe4418186950e72 0x216c00385990e62 0x32c04180450026 0xbec158888c8723))) (q (q (w 0x174614380808b7f 0x1c5c17d864f0605 0x21922f1c6910e3e 0x16fc2f184ab110a) (w 0x11400983910e2e 0xb4a1c8c0cb0106 0x78c04042d3865e 0x129c077879d02da)) (q (w 0x1e5427a887f0182 0x20d22dfc2fb0d46 0xbec25485bf0b4e 0x1a8c39a82d30f3e) (w 0xe443bb871b000e 0x6400d8015008a 0x32c044804b0106 0x19d432f85f28037)))) (q (q (q (w 0xe462d985da85a7 0x12a620b841907c5 0x83a2d3c5af0bfd 0x75a2dfc28703c2) (w 0xdbc16f45db8026 0x193e0a080808bc7 0x77416f465f84c2 0x178a348c0110ceb)) (q (w 0x5b404087e183c2 0x104008480781ee 0x84410781ad10ff 0x202442c2fb051a) (w 0x21bc06a436b86d6 0x22261b9857c90df 0x6c02280131109 0x223615182ba910b))) (q (q (w 0x84244dc1db040d 0x8b400881ad112a 0x76c10548a58d3e 0x22a60d68281114f) (w 0x1e0426888650efd 0x440d6889703be 0x12c3bb869f045a 0x4c022801b110a)) (q (w 0xa340dc82108037 0x8dc1698558910b 0x225e14d821085a7 0x1b0c17a86870fbe) (w 0x1c36048ab8d92 0x114023801b1156 0x1b5444786da915b 0x42457c5930b1e)))))) (q (q (q (q (q (w 0x22c61078211032a 0x4c02288b38d0e 0x6c36488ad051a 0x219436648b5808e) (w 0x22de023801b0096 0x1b5444788930db5 0x224e45783b502e2 0xd7c36a84850db9)) (q (w 0x1b6c3638151111e 0xd2419983190752 0x78c0a8c0811126 0x22dc36b84d10db2) (w 0xa3436886870416 0x17f42d685d7115a 0x16d430282d50692 0x22ac151888d0bf2))) (q (q (w 0x20c04380cb01f6 0x11400a80170032 0x22d417786c5038e 0xea6023801b0d92) (w 0x149c29b823b04dd 0x134436c8151115e 0xea40de81ff0dae 0x18142eb82d50692)) (q (w 0x17e42fe85b50b5a 0xbbc36282a3111a 0x22ac3688687116a 0x21c06580fb038e) (w 0x5400b80190106 0x1b24456828d008a 0x21fa00dc0470036 0x75c39f4151832a)))) (q (q (q (w 0x8ee2a7855a838f 0x114009885f038d 0x13443a043a98196 0x224e008887f83be) (w 0x3f4313c4430c4d 0x16ac2f78875046a 0x1cf407ec39b0c36 0x5c00a80030002)) (q (w 0x21c023806f0032 0xa2404048758112 0x1ce443a816f1157 0x217c38884ab0606) (w 0x11404180cb0752 0x11407b801b0026 0x407e43a98196 0x6400b80150006))) (q (q (w 0x224043804700de 0x152427a855881fb 0x1d143a1866f10eb 0x186c2c3858d0b56) (w 0x3c421d839b094a 0x149c29c48ad82de 0x8dc26884ed0e82 0x16ac42548af8bde)) (q (w 0x22be14488af1097 0x22bc1f288ad0101 0x1cfc07e873d085a 0xbe438887390bb6) (w 0x6400a80450752 0x32c04480870106 0x224c10643a98036 0x75c39f8011035a))))) (q (q (q (q (w 0x7c4033824683af 0xf8c13584c5078a 0x1434216853907ca 0x176e43f820a83e3) (w 0x442ed82011115 0x216c0eb81c71106 0x11400983a9045a 0x1f7c16541c78196)) (q (w 0x80617c80c103af 0x71e02581c70e6a 0x1140e3885b0d29 0x11442f41c78196) (w 0xe6a1d4c2f90196 0x212c2fd45db8ca2 0x6c0448651857e 0x5c00c8087038e))) (q (q (w 0x21fe292857c838f 0x21c00c80170ca1 0x222e00d88838112 0x842449c1e50419) (w 0x61a456c1b90522 0x61e24e84a50286 0x22be14885110a7d 0xf941e384d10dad)) (q (w 0x142425b48b5885a 0x22e607e86d4916f 0x1b6445686c1116a 0x1f7c106801103be) (w 0x12c366801b008a 0x222c36180130d0e 0x14e245ac047038e 0x13142ac88bb89da)))) (q (q (q (w 0x1b7436d86d90a92 0x1b5c2c3858d09a2 0x10b40f883e3030e 0x1f6436a41f18d0e) (w 0x19bc08c845903e2 0xe6c30d85ab0baa 0xa44105838d0216 0x163436d41f18372)) (q (w 0x8dc22c84f5030e 0x42c2ea85ef0232 0xf941e386d71096 0x1b0445c838d085a) (w 0x1b0c45a82eb03e2 0x5402280131116 0x21c0418019002e 0x12c366801b0112))) (q (q (w 0x1bd200dc047038e 0x6cc16641c78ca2 0x71a425c33903e3 0x5c00c80870112) (w 0x1c1a0e3c01b0092 0x13b42b1858d01fa 0x17bc08c823708b2 0xe6c30d85ab0baa)) (q (w 0x5c00a884b0de6 0x4404480870032 0x1a3402386bf0182 0x3f6024801b0026) (w 0xf6c29181e90991 0x5bc1fb83e30102 0x10f438383c3085a 0x175408c845908c2)))))))) (q (q (q (q (q (q (q (w 0x1c341cd861b0b56 0x304078801101fa 0x1afc0e3868d0e06 0x6c02586ff008e) (w 0x12404380890196 0x11400a80170106 0x223c45040fd8026 0xafc2fe85ad0bae)) (q (w 0x1c37988990e1a 0x1afc07e86fb0dea 0x6c02586ff008e 0x6402480870196) (w 0x21840228015002e 0x1afc065804501fa 0x1e02480470036 0x20200dc1b10419))) (q (q (w 0x6f410840fd84ca 0xa2410741c78522 0x222e05d80f490c3 0x3da447c1e10101) (w 0xd9c17148a182ea 0x83c0ca8210916b 0xdd41bb80809173 0x22fe424866c917b)) (q (w 0xd2c221886f01fd 0xc000861b0732 0x21be221873a8733 0x3c40bb88c18e7a) (w 0x1b8c06580450176 0x173a461c883000e 0xa942e380ff0b42 0x444682bb01a6)))) (q (q (q (w 0x1bc00c80170006 0x22e207fc007008e 0x440b68081050e 0x1a2437486e501ee) (w 0x110c3bd42bb9116 0x3c40bb877d0b43 0xaec17d86e50176 0x1b9c17d88a08577)) (q (w 0x4c15d45c78eee 0xaee0658083008a 0x1a22e7c8c3000e 0xee4092840d051a) (w 0x5f419a85910ada 0x227c091412588d6 0x218a206c46b02fa 0x8d418082d503a2))) (q (q (w 0xcc418d86c10d8e 0xc0607d82a3081a 0x40422a84510ab5 0x34c2e2859d0b9a) (w 0x409286db0602 0x5402280130006 0x224041806f0032 0x1af402586cd01f6)) (q (w 0x181444186c9000e 0x19cc2f885f90b6a 0x1b0c07f85fd0b5a 0x124a092c5cf008e) (w 0x1732180c45308a2 0x418081010c4e 0x49436a43018006 0x22c043806f0602))))) (q (q (q (q (w 0x17ec2d58645000e 0x173c02386c301fe 0x10360be889e824b 0xeac03484230949) (w 0x103409181210662 0xc0436a817d08d6 0x20c03780450026 0x1b3407d808b010e)) (q (w 0x191400386bd0096 0x49407f85fb0b56 0x173c36188830d92 0x11442d808b808e) (w 0x3140eb40ff8196 0x22c00386bd0d0e 0x66a092c04701fe 0xb5418281d10426))) (q (q (w 0x16d4302860f0603 0x18642a7834b0556 0xc841cd86db0d8e 0x1f7c00882cd0676) (w 0x1b243438089018a 0x49417586c505ea 0x21c04580070d7a 0x22e02380ff0026)) (q (w 0x86a07fc3c70879 0x49611a823709c6 0x11410dc0bb01e1 0x220c37d81750196) (w 0x22c35f80070dbe 0x86a206c049008e 0x1a222ac6fb02ea 0x1a6093843d0786)))) (q (q (q (w 0x1c34093c4f50abd 0x19bc034845908e6 0x1bcc38483990b56 0x4416681b3036e) (w 0x3ec36f86bf0172 0xb52034c0130d1a 0x16d438486050b92 0x18641a582ab078e)) (q (w 0x46c1cd86f9087a 0x1bdc38380690642 0x217c10d82ed02ee 0x21c041807100de) (w 0x1c36f80b90112 0x11c35f840d0dea 0x32c045804b0dfe 0x3ba034c0450092))) (q (q (w 0x2e437d885d02ea 0x1afc20686f500d2 0x114003808b0dbe 0x1e0658049008e) (w 0x175a034c5db0229 0x45415a808b8fde 0x7841bc82de8237 0xb8a1ccc081056b)) (q (w 0x22c15f440d86fa 0x50407e408b822a 0x226a07ec30f0626 0x2040088281035a) (w 0x15b607b80fd027a 0x172603486510dc5 0x1d9c3a388070ebd 0x15b418c88a48b9b)))))) (q (q (q (q (q (w 0x8d410983148adb 0x1d24389839f046b 0xdec11a8716873f 0xe7c15a808102da) (w 0x4f41cc40fd81fa 0x3f62b680fd0e26 0x3f209ec47b0ae9 0x173409280f70952)) (q (w 0xa942e2859d0bd6 0x17cc44682bd01a6 0x17642d685af0bfa 0xc00081150bae) (w 0x11c038806f000a 0x22406580070b92 0x5c00c8083010e 0x3f60098045002a))) (q (q (w 0xdaa11ac8a90021 0xa9408d436986d2 0x1a641b382de86d7 0x175c2d685fd111a) (w 0xdac34e8041022a 0x1c2e480fd0d3e 0x6404380890196 0x219a07ec015002e)) (q (w 0x20434a801103b6 0x1a5439c80f702da 0x172402480fd0e62 0x21c04480cb000e) (w 0x5400b80190106 0x46a07ec013008a 0xbec2cc87490546 0x1c2e480fd05e6)))) (q (q (q (w 0x5c00c80870112 0x542e482bb002a 0x2240438019002e 0xdec17140fd800e) (w 0x76e0bb821a8237 0x1dac10dc4430ed1 0x32c0ed80fc8733 0x22432888c1008a)) (q (w 0x76e00b8019010e 0x20215dc10b0575 0xaea1cfc37f0702 0x1d3207ec0fd03b6) (w 0x16b42fe888d0d22 0xda417d81150bae 0x1a8c3ca836b0ec6 0x1cd432885c70eee))) (q (q (w 0x54022801301fa 0x12c0418019002e 0x1c0658089010e 0x8d404040fd8752) (w 0xde418641db820a 0x21c044839a846b 0xaee2ea85ab0c36 0x1a1c06287df0599)) (q (w 0x22432886c30676 0xaec08a86bd0032 0x5c00a8007010e 0x8da1d4c0fd008e) (w 0x1b5c2d584f50bde 0x6e40e0861b0d82 0x1b0c06282cd0736 0x1af400c80890ca2))))) (q (q (q (q (w 0x1c04382bb022a 0xea436d8017002a 0xfca2b6c0fd008e 0x198436b45998c52) (w 0x153c16984ed09ea 0xc8419b86c70d82 0x1af432886c30ada 0xea436d82bb022a)) (q (w 0x224003804b0d9a 0x5400b8019010e 0xc0a15dc04701fa 0x88c04042d38536) (w 0xc3418781050022 0xa3445843a986d2 0x13b425a456d8d0e 0x15aa2d5c3c70b3b))) (q (q (w 0x2264360823709da 0x17f42d685f108e6 0xea436382a5057a 0x22c35e86d10d0e) (w 0xaec36480890d86 0x640418087000e 0x11c0098015002e 0xdac35e43a981fa)) (q (w 0xea418e83350d8e 0xaec36480070d86 0x5400b8019010e 0x21ea1d4c04701fa) (w 0x1b2434383a905ea 0xea602380fd0576 0xeba27cc08b09f1 0x183c18383490536)))) (q (q (q (w 0x153c15e85f90b6a 0xa1c45845c7854a 0x1a1c2e381690102 0x167411b41698da2) (w 0x1f8408d80808b8f 0x16b42fe888d0d8a 0x5a436385c70be2 0x15b436082d3078e)) (q (w 0x13e435e86d10d0e 0x16242be411b8d86 0x5a626886d90a4a 0xf1c0de883b0979) (w 0xd7c36e81690dae 0x5a62a783070692 0x1b1c1b481db061d 0x5a6368868702d2))) (q (q (w 0x13b427a88790dad 0x1af40b486c1046e 0x1b241d486db09f2 0x22415d80070d9a) (w 0x64041804b010e 0x4c0228015002e 0x17c4339804701fa 0x17f42da85ad0c1e)) (q (w 0x1b14151888d0bf2 0xea436d811b05de 0x12c36682bb0d92 0x21c04480cb000e) (w 0x5400b80190106 0x3f43618013008a 0xbd4442411b808e 0x1a1c10b811a82d3))))))) (q (q (q (q (q (q (w 0x11c07e82bb0d92 0x49443980d28237 0x17f42f986c1111a 0x1b1c2d685af0632) (w 0x4541b585d70bb2 0x1bc00280030002 0xaec364800700e2 0x5c00c80870112)) (q (w 0x46c02380fd002a 0xe14d88b28003 0xd7c21287f70db9 0xeac362853f0a6e) (w 0x13b414d800305de 0x183c2f88307046e 0x17e42fe85b50b5a 0x1b1c152854f057a))) (q (q (w 0x1af4198831b0d82 0x1b4400386c30002 0xaec1d486db0d92 0x4c0228015002e) (w 0x22407e804b0d9a 0x608d8019008e 0x13d436b81c1112d 0x17642d785f3046e)) (q (w 0xcb436086bd022a 0x46c00082f502d2 0xaec36483a90db6 0x5c00a804501fa) (w 0x22404380470032 0x87411a4001800e 0x1b7c32884548007 0xdec18740058116)))) (q (q (q (w 0xe0018081020a 0x5c00a80450009 0x32c04480870032 0x1bd402386bf000e) (w 0x156a002c0010092 0x110c38240138a86 0x3c40bb87070033 0x217403486df0172)) (q (w 0x435f800510be 0x5402280cb000e 0x21c0248047002e 0xd7c16b40018112) (w 0x5d40bb877c800b 0x14a4144853c800f 0x5e2a18574802b 0x19ca023c5530609))) (q (q (w 0x15242ac40498cce 0x1a6335859a8097 0x202037c4330945 0xa2c04040718862) (w 0x1114375408b853e 0x3f61b9887e81a7 0xf8208ac4430dd5 0x12d208dc04f0792)) (q (w 0x200c336412589fa 0x19ec33e85f882d3 0x85e0d884b683b7 0xf6c11ac3c707bd) (w 0x1bc426886ef085a 0xaee37686e90d12 0x12d428584fd07ed 0x147c26442d3878e))))) (q (q (q (q (w 0xfdc1d4c1df06d7 0x205402543ab8022 0x13e641c860e88ab 0xeaa2b6c3570725) (w 0x1641f283c30792 0xb4c37784db0dbe 0x1bb43748689085a 0xaee22386bd0576)) (q (w 0x1baa169c51f098d 0x13fc29a42bb8576 0x45608a82ba8757 0xaee27f851f0a69) (w 0x1b9a2d6c5090ac5 0x12e2069c11501a6 0x16d60e1811587a2 0x2d42cb86690b85))) (q (q (w 0x26c04040b58012 0xbec1db45c38286 0x15622e3c17f0532 0x22fc2ad45c98a82) (w 0xec16c45cd8aea 0x75416a45cf8072 0x175e0b788328bab 0x4222ecc2a5104d)) (q (w 0x66411545db828a 0x168c316422b84c6 0xb822d1c63907e6 0x3b410345eb83ba) (w 0x17be0ad839481db 0xb822f8c62b07e5 0x16bc2f445f383ca 0x4260a481088b5f)))) (q (q (q (w 0xb222fdc0c50591 0x16e403c46058182 0x16ce2d985ca8b73 0xa0e14982830101) (w 0x17a22e5c0cf05ad 0xa8c15b45a78b4e 0x189e0f082e08bd3 0xb9417182690c9d)) (q (w 0x18b6235843c8c57 0x1f0231cc50910f1 0x193e3e486458886 0x198636e84470f81) (w 0x12f2333c2a305b1 0xc7c16644bd8a1a 0x19ee273853c8cdf 0xfca344c8050729))) (q (q (w 0xbd416246318c62 0x1a56230855a8d23 0xbbc3f046998a9e 0x1b9628785628d3f) (w 0x83a373c525098d 0x165c00446e980b2 0x15242ba45978cd2 0x1f8602b820e8ddf)) (q (w 0x87c0cd47f7853a 0x17f4024855a900f 0x107420b853c8093 0x20ce02980a08bfb) (w 0x20e61c183850101 0x1bfa2e8c2990ba1 0x135438548319062 0x209a418c83109ba)))))) (q (q (q (q (q (w 0x12542c0483b8546 0x68c384485b8a6a 0xdbc04048638352 0x14642b9486786e2) (w 0x102444e48738692 0x12243dc53d0a7e 0x36444740498a92 0xee2441c2e305c2)) (q (w 0x140429d488585f6 0x149429e488b8a42 0xc641b683b4911b 0x14ee289853a911f) (w 0x1da2412c4311049 0x11ee3b5877308f6 0x156a44bc1a70e49 0x105c25148998a92))) (q (q (w 0x19a42ee489b8836 0x14da2eec0790b6e 0x214a44ec5890a4a 0x11f62b8847f08fa) (w 0x15f223fc5db01e1 0x14842be45db89ce 0x2286110830c913f 0x1b2452c05901f1)) (q (w 0x20cc07c840b0056 0x10b424f402b80a6 0x18a4335865480db 0x2092205c3f30a3a) (w 0x87c186462980aa 0xa5c1428080904b 0x197e04d865e9067 0x1852307c67d0c1d)))) (q (q (q (w 0x19e418386158c46 0x84c27682449153 0x166e2cd80089163 0x1a600480690b89) (w 0x22ce1b98589076d 0x14b2217c42f0101 0x106c243452d883a 0x122620d8488890f)) (q (w 0x3720f7c04103dd 0xfc06d40dd807e 0x105e20b843481b7 0x170a02dc03d00b5) (w 0xe406a441b8836 0x35e01c80d681ab 0xf02208c4110841 0x104c24043c18776))) (q (q (w 0x10d620984828843 0x762240c4150a39 0xbbc2df41d98076 0x1615580048907) (w 0x102a28ec2fb1059 0x17f443d440b882a 0x170e17988828b7f 0x8a004c5a50011)) (q (w 0x16ec03c40238b62 0x16c62db80788b4b 0x24203cc5bd00f1 0x18bc1f940918b82) (w 0x115e31b845687e7 0x115a2a3c6630a8d 0x192431a44578cfa 0x8e32480228b6f))))) (q (q (q (q (w 0x1842048c6490121 0x188c2fa45bb8ce2 0x16c633485b08b7b 0x16622cdc66b0b35) (w 0x19942f045998cd6 0x1786320863e8b83 0x1e2004c6410011 0x19041f940798c82)) (q (w 0x174e30b85d287e7 0xf622f3c6170bcd 0x10641eb43d98832 0xf6e20c83da87af) (w 0x422fac0430021 0x1a8c00845fd8d4a 0x185e34680108c23 0x42311c6bb0021))) (q (q (w 0x1ad4008462f8d62 0x18de35480108c6b 0x4231fc6870021 0xc9400146418d5a) (w 0x192645182488007 0xb52033c02d00cd 0xa8c16b46638546 0x19a606e80ee8ccb)) (q (w 0x1174231854b0be1 0x167a335c55f0ab2 0x103a338c2a70552 0x108e1e1842308ce) (w 0x19f622584490d99 0x1b54346c44d0f31 0x1134369467d8cfa 0x20f436646a5888a)))) (q (q (q (w 0x1fa430346a58d4a 0x1ac615186650572 0x1f643dc84470da9 0x18fc22386368d77) (w 0xa3417d83ae8f73 0x12942bc849e905b 0x21ee29584ea907b 0x816078820501e5)) (q (w 0x220e0e882d90196 0x228e21985870a7d 0x230621985870949 0x1e2c3d386ab1001) (w 0x372400c7c30342 0x136c3834145828a 0xe4a462c7c31187 0x11ec00b48c784ee))) (q (q (w 0x242f6821888f7 0xb1a2f6c4e50013 0x196c24048c98366 0x186c3f488269197) (w 0x233e4228572919b 0x8da468c71f0ff5 0xfda02ec27900ba 0x1ce41fb42798ea2)) (q (w 0x154c1a8813c8e73 0xd641ad85a48ea3 0x2356440839491a7 0xe4a44bc1a3112d) (w 0xd4446a48d79102 0x1de41fb48d59026 0x236644082b68ef3 0x15d21e2c3c50969))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c1fb48db86a2 0x237e1de882e91bb 0x238620a84130ae1 0x4ce09881330ae9) (w 0x1082034c06901ad 0xd341c940d78c76 0x16343e448e384ea 0xba416448e58b0a)) (q (w 0x237c155874a91cf 0x237e1a888c68e97 0xb1a474c15f0729 0xd242be42c785d2) (w 0x1eae3d587fa91d7 0x1eaa476c50f0ef1 0x1ecc1fb47ab8a12 0xd761ae82d68f67))) (q (q (w 0x1692477c1570729 0x143c46e416182c2 0x1e34357885291e3 0x6dc44348f38f52) (w 0x11962d1846491eb 0x168e3e185870f9d 0xfce27d83f30ca5 0x175227dc35f0ae5)) (q (w 0x7ac26446538556 0x9d41ac839291ef 0xaac066835c91f3 0xd7612a840a819b) (w 0x120247dc12d060d 0xe5232ac8470caa 0x15c2423c34f11f6 0x72c47a48fb8a32)))) (q (q (q (w 0x4042e9863091eb 0x406182830709c6 0x23f614a832b0771 0x227a426c84d0abd) (w 0x19ba47fc58706fa 0x10ac29d49018182 0x150c2b9442b852e 0x240e05782b88a77)) (q (w 0x12842528485085d 0x119c21384a4885f 0x241e21683e4920b 0x2426151835705ad) (w 0x103a455c29d1155 0x5641ca440f884a 0x724008490b86aa 0x6d425b41c9836a))) (q (q (w 0x243e0a18488921b 0x199240bc2a3102d 0x53c2434805900a 0x124a488c57b0afa) (w 0xcf42b5491382be 0x12c1ab880e922b 0x246645f804a922f 0x19c248dc4ef0be1)) (q (w 0x247615f82b70162 0x242c1a9816310a5 0xada48fc3930736 0x156a0fac2d503ea) (w 0x248e22d89218a9a 0x198a492c0bb0879 0x131c0e88519119e 0x7d41c948cf899a))))) (q (q (q (q (w 0xa8c31086030c1a 0x146c22783f283eb 0x1bbc40b882707fa 0x1fa42ac855b0ae6) (w 0x7d430386790d06 0xd5c2a482a30cc6 0x13dc13f451b83aa 0x157c2a5854d10a6)) (q (w 0x249e2d885f70ab6 0x24a62a584f10ab1 0x116c22f863104fe 0x16a42d885f7124e) (w 0x14da13fc35306aa 0x1d9c40845b18522 0x15ec0a7857c8bef 0x5d444249278a4a))) (q (q (w 0x223449380709257 0x14340de84b680e3 0x164c216853c925b 0x24c62868878925f) (w 0x82245bc1c1116d 0x15aa499c29b05ea 0x167a49ac4750a1e 0x2b415c49378342)) (q (w 0x22be2c688ae9273 0xada49dc4450ed1 0x19e4301893d895e 0x12b42ac493f8a8a) (w 0x108a256c541127e 0x14fc2b4833f047e 0x42c158850f08da 0x12b43b8858d071a)))) (q (q (q (w 0x108c15d83f68847 0x129c3b787670b1a 0xaee21684ad0ee2 0xe62211c58510fd) (w 0x13643b142bb8576 0xbcc17042bb8576 0x17042d2446d83ca 0x15a62c28562895b)) (q (w 0x22aa49dc93b0ec5 0x164172820f01b2 0x1be43b782f303ca 0x1d1c36384db09a2) (w 0xadc15f82a3015e 0x24fe49d87670d3a 0x3e407a813f1155 0x250617981e5041e))) (q (q (w 0x250e07c813f01e9 0x1dcc4a2c5250991 0x220c06582d706ae 0x1644a0874701e2) (w 0xe624a3c69d0ece 0x22ec259494982de 0x241c2eb83bf0a4e 0x1a744558399085a)) (q (w 0x164268876f0ece 0x1f8a4a5c4db0df2 0x25244a5494d85e6 0xbcc06c80f69297) (w 0x1dc41ab86ee929f 0x11e4242858d0ee6 0x241c21d806d094a 0xa8c4a38399085a)))))) (q (q (q (q (q (w 0x2124401894f0e8e 0x11f2036c0590bf2 0x13bc2b983590106 0x1dcc040854909e6) (w 0x161c28c85270ee2 0x13b429f85390b1a 0x241c1df84b30ed2 0x22ac10d876b085a)) (q (w 0x1d9402c894b00da 0x1d9c34e869b0ec2 0x17fc3ff85f91092 0x13443b784db0df2) (w 0x252e223876888fb 0x24ec15d847d0d8e 0xbcc44942bb927e 0x1b64a4806c88fb))) (q (q (w 0x2043b585870fd5 0x1dcc292806d0436 0x7440f1866306ae 0x17e440182910416) (w 0x11f43a387670d3a 0x5a44a3406d80b2 0x78c3b885d70cd6 0xa44216820b115e)) (q (w 0x1a743b087650962 0x2a402c819d0ece 0x1b415c80ad0b3e 0x1d1c15181a90e2a) (w 0x252c363805908fa 0x1be4268876f1276 0x1a6c3b0819d034e 0xe6415d81a10356)))) (q (q (q (w 0x165c31283c080db 0x22c1ba8070834f 0x222210dc92710fe 0x136c37c42bb8a42) (w 0x203428f87fa8733 0x1d8c3b7829b125e 0x246a1e0c4d909a2 0x167c2ac845d08c6)) (q (w 0x2cc2a182a70026 0x165e15f82b7015a 0x129222ec45d1241 0x140429388210bee) (w 0x10b42c9880d125e 0x136426887630ede 0x17de3af87670d3a 0x145c41084090949))) (q (q (w 0x24bc2fb851f0a4e 0x10b42c9829b101a 0x136426887630ede 0x1d7c25587670d3a) (w 0xf022fbc39900da 0x1d7c1cc85f70ece 0x22743b943c180da 0x157c2ad84ed0a92)) (q (w 0x6742f487468bef 0xbec02c82110fc6 0x112c36346258536 0x17dc33c86030c4a) (w 0x13443b1876f0536 0xe64036875f09b2 0x17de1e0876b08c2 0xedc173813f0311))))) (q (q (q (q (w 0x1f8c3fb805910ce 0x62614d82ef03ca 0xd242e3851d0101 0x7440f188030cc6) (w 0x164312820f0bf2 0x1d1c22586c705f6 0x1dbc2c7829b0312 0x1a7426c84d10ec6)) (q (w 0x1b43af810b0ece 0x1dc41e0876b0732 0x364173406d8bee 0xa1c43380810313) (w 0x158a14cc2fb0532 0x79417242e78b1e 0x152c27785588783 0x994134819a8a97))) (q (q (w 0x17de01980108337 0x70c0d885f50999 0x19ae2a486948c4b 0x1a5610480970419) (w 0x3da34ec4790b99 0xb923afc0f3004a 0x147c267476783d6 0x1fae02c8210899f)) (q (w 0x14b23fdc80910e9 0xcdc162480d89ce 0x2226276853e9043 0x2192449c3210591) (w 0x6fc31f41c18382 0x22be0e18210913b 0x6ec108491b80a2 0x24be27684b69243)))) (q (q (q (w 0xb9249dc0c70021 0x18fa020c03f0082 0x6a415e493f818e 0x251e1be857c857b) (w 0x14f4201809d082d 0x52c170409d8a6e 0x20242af441785ca 0x1fee3fd867e9293)) (q (w 0x15aa4a5c1df0991 0xde417049518652 0xd9c170495383c2 0x255e2da863492ab) (w 0x13341ebc04307ad 0x1ede3db83f692b3 0x1ec02980dd01ed 0x257640a855e92b7))) (q (q (w 0x198a4afc4ed0abd 0x6fc16546898d12 0x18c3114961817a 0xf624b1c3250252) (w 0x10c1ed43d98086 0x19e203806687b7 0x234238fc71f07ed 0x142c1e248d18a22)) (q (w 0x240e1528902878b 0x86a315c0410c55 0xeec0d3421b8b0a 0x10be44d842e834f) (w 0x226e17d805301dd 0x14044b2c51f09d5 0x14043d949678442 0x14a429b49698a26))))))) (q (q (q (q (q (q (w 0x201e0d6880692d7 0x1eca0b2c5dd02c9 0x167a2eec50b09fa 0x224a0cfc1a5033e) (w 0xd5c3ab41a58172 0x13f425b48938f9e 0x15d412e857092db 0xaf615282bc92df)) (q (w 0x25c63f7867310e9 0x156213cc4fd04f1 0x2cc33842318462 0x25ce1af82d48ce3) (w 0x25d62b284090acd 0x236615188d90ad9 0x25de057815b0ca1 0x92612485130c91))) (q (q (w 0x66c136824109d5 0xc4c0a380030716 0x1841fb8369073e 0x87c007832500ca) (w 0x87c19282488007 0xc9418940038006 0x152409e419b843e 0x66c0a388328483)) (q (w 0xc94412800f0006 0x66e235849e8007 0x1fe21c5c1df100d 0x136c37a46499102) (w 0x202c43a48078e7e 0x254c04049798726 0xbd4168497b882e 0x25fe2dd860692fb)))) (q (q (q (w 0x1b4636884470f49 0x26062b6880b0095 0x21360af84611099 0x1664139827b0b71) (w 0xa8c1ab82d49307 0x1ebe26387ae930b 0x12a24c3c27b10a5 0x28c16c44a980b2)) (q (w 0x1e9622287a49313 0x1eba4c5c2771301 0x106620c841d09ae 0x20a220ec2ab12e5) (w 0xc8c16447af818a 0x25ce17686049053 0xafa4c6c2ed0591 0xbb4165498f8346))) (q (q (w 0x12a43d287949323 0x106636884190e06 0x2262254c19903dd 0x19c415f46d188b2) (w 0xbc40ba83ae8ce3 0x1c0e17b8604875f 0x423cac4630abd 0x20b23d2c2cb035e)) (q (w 0xd2c1c9499382ea 0x265e193856a932b 0x15aa4ccc3510729 0xf2c008499b8a22) (w 0x12602482b6933b 0x10f24cfc3c907bd 0x6ec1058029004a 0x106445083f68053))))) (q (q (q (q (w 0xfde20c83f69143 0x30c1e7c3cf0879 0x1f9620c87e49343 0xda2040c4190101) (w 0x10642eb43698832 0x22e20c808a8baf 0x20ca315c4190c55 0x10642e148338832)) (q (w 0x22f620c88bc8b87 0x20e21cfc419073d 0x106432f48398832 0x219e20c88668cbf) (w 0x22aa141c4190505 0x106410d48ab8832 0x250620c89408437 0xa62038c41900e1))) (q (q (w 0x106400142998832 0x204620c88108007 0x1742124c4190491 0x10644bd45d18832) (w 0xf361e683f68833 0x225e43188970de5 0x23424bdc46f07ed 0x1f9421748d189fe)) (q (w 0x268e2948080885f 0x269628784250a69 0x23b24d3c5850b59 0x30c21e48ed89fe) (w 0xf2421e49a98792 0x26b629285349357 0x268207ec58901f9 0x10c42df49a188e2)))) (q (q (q (w 0x14542b149af853e 0x136c3cd49b188de 0x140c1fb49b389ba 0x1ff24d8c9b10fe6) (w 0xf3425c49b5833a 0x26de2c285668973 0x132a4dcc0a90879 0x13841ae49bb8a4a)) (q (w 0xf0617983c086bb 0x26f602a817301f1 0x170a00dc1dd0035 0x13324dfc0411072) (w 0x27c29b44cd83d6 0x5cc314409f8a6a 0x11cc4924297852e 0x270628c84c88c53))) (q (q (w 0xb924dfc2f3137d 0x22ac3f149c385e6 0x271e1938564938b 0x2024e4c1730101) (w 0x83a4e5c17f02da 0xa624e6c1e50532 0x79416f429983ca 0x7b42f149cf85e6)) (q (w 0x24522f1c2f11396 0x220446f491588e6 0x1ff24e8c1a30ffa 0x102c2b848819102) (w 0x23442b549d392de 0x19c633882b693ab 0x19c24ebc50d0f85 0x5742d2419f833e)))))) (q (q (q (q (q (w 0x9f446949d982aa 0x2776476856a93b7 0x1db24efc06d0ed9 0xe6a3a8c7bb0ea2) (w 0x5742d449e184ee 0x2784318815513c7 0x13224f2c45d1252 0x13fc1fb49e784da)) (q (w 0xca42b5893513d3 0xcf44cd493588e6 0x2341c9433d88e6 0x238c423816506a2) (w 0x27ae2a982a51332 0x27aa043c08702c9 0x19b433c860f0c42 0x27b62a988da93d7))) (q (q (w 0x3ba4e4c1671391 0x27a24f7c05302e6 0xbcc17149f18a1e 0x3bc0b3808093e7) (w 0x27d602680b713de 0x27de0d781bf0c6d 0x19024fcc37b0ce9 0x9cc0b240b7816e)) (q (w 0x27ee1ca8393011a 0x27f60d781bf0c81 0xa04147c28f0101 0x26624ffc1ad040e) (w 0x123c1ca48819102 0x280e0a980f09403 0x27641ca89db0735 0xaa449c49db91f2)))) (q (q (q (w 0x24e64ed819f833e 0x1eea4edc4d70e0d 0x13f41fb4a058c72 0x282643c83c5140f) (w 0x136c3ed8a0b8f76 0x136c5024a0d8886 0x281626e84430f2e 0x1eec0e581b70c6d)) (q (w 0x62507c44309b6 0x110c3de4a0d941a 0x188430189389423 0x231431c87989273) (w 0x1e62509c70709ba 0x1c1c26e88c51412 0xf8a506ca0d142b 0x5c15b4a178862))) (q (q (w 0x186430d88490fd2 0x110c3dd4017872a 0x6c4ce83e09433 0xf824cec05905e6) (w 0x287602c8a1b878e 0x2a420c809b01f1 0x9c444086510ed2 0x16423e820f033a)) (q (w 0x1bac39d815f0fb6 0x194622181e505e6 0x18960f2862508f9 0x18aa50fc0d91389) (w 0x2ec17980f313de 0x286c26887ba8c57 0x110c3ed87bd00b2 0x1da2510ca0d07b6))))) (q (q (q (q (w 0x6740a989531102 0x26f423e80f90102 0x110c3ed873b00b2 0xbcc05d862b01b2) (w 0xbcc51080410ca2 0x1f0a23ec5a1141a 0x1f6c02c8a1b09a2 0x11f43e28a0d07b6)) (q (w 0x194605f86408c57 0x190404089e70bd5 0x13402982e501b2 0x22060f286ad05e6) (w 0x7944408a1f05c9 0xbcc23e86ad0c56 0xfc3ef447d941a 0x30401fc0f50596))) (q (q (w 0xf406087a48c57 0x18ae31587a5809a 0x283423e87df85e6 0x22060658a0288fb) (w 0x2d24a9c1a9057d 0x193a4dec2a70552 0x13f43db447d88fa 0x1f3c4f3c879078a)) (q (w 0xd5c1a887469407 0x286e2e081d8941b 0xf4a466c8cd118d 0xec16d402d805a) (w 0x203c44c4a1f8072 0x288612d82d4901f 0x6de0db81cb0c69 0xb520e5c6490729)))) (q (q (q (w 0x14ee12882550a76 0x288e2b284ff0e71 0xd5c0fa86830ddd 0x10744228574944b) (w 0x51c08348458aa6 0x28a62218752944f 0x62515c47d0fad 0x123444c4a05940a)) (q (w 0xd5c51281f50cf2 0x28be22187be945b 0x281400c87d7145a 0x11844074a0588fa) (w 0x21943ed480f82be 0x1eea507ca0f145b 0x110c5078a3189b6 0x2816502801910de))) (q (q (w 0xc4e1868a270625 0xc344d0822107ed 0x268600183250022 0x284c502ca050b41) (w 0x187447c840a941f 0x17c4232819f0fde 0x15cc27083fd089e 0x19e4341804b1132)) (q (w 0x152428d8a2503ea 0x1e2c3d38a0f0f8e 0x11f43aa83570d56 0x146e502877d0e0e) (w 0x2896391881d1189 0x13b443c84dd0f31 0x9dc4bc89810f86 0x1f1c3838357144a)))))))) (q (q (q (q (q (q (q (w 0x1df428d873d141e 0x146e23e8a050eaa 0x104e20a84130aed 0x26c06a812b0315) (w 0x3c42cd820b0b8a 0x67400e818f0152 0x17a43fc80cb0146 0x74440187e91212)) (q (w 0x23a434486190c36 0xd5c06f810b02be 0x35602680f48137 0x21243108a010ddd) (w 0x1ef220ac66d0cf2 0x1eec1fb84d10752 0xf1c1e483c30c6e 0x16404d80d30c52))) (q (q (w 0x110c3ed86a70f12 0xb2204dca2b0a36 0x26c43743a985f2 0x166e17c862a8137) (w 0x212416b800508f5 0x54c1ca86191006 0x16442f80f90196 0x11f43eb83570fb6)) (q (w 0x30428d82f91052 0x123400b409b8136 0x12c44c84b10922 0x16ac3dd4017882a) (w 0x1efc20a80170096 0x1f5c1ab84430fb6 0x5e04d847d10de 0x3043ed8059007d)))) (q (q (q (w 0x168428d801705f2 0xfe4b88822802f 0xc8c16889610c81 0x85c320409b85f2) (w 0x13643e185090b6a 0x105600b87990a36 0x190223dc4bf07b5 0x171643281c30362)) (q (w 0xd404081ff1285 0x10c41b5806b03c6 0xf94237897b12ce 0x1ab405f83c9087a) (w 0x6340ec41ff80b2 0x82c2d281cf0b82 0x9c4128827b02aa 0x26141c9839503a2))) (q (q (w 0x17e43f788030c3a 0x7cc39181a90bd2 0xac41ab86ab0f4e 0x8844b2418d8f86) (w 0xc9c4cd851112f6 0x13443e281ff031a 0x24d437685c50f86 0x5c3be847d0eaa)) (q (w 0x73e28d841500b2 0xfdc1b581df0be9 0x18a41e183c9119e 0x26144bf804683ff) (w 0x147c27581d10426 0x10f44bd836b09fe 0xa8c1ab80bf0792 0x6b40ef820a8b83))))) (q (q (q (q (w 0x63414886410c53 0x1f140ff86ed0b82 0x154c2e287c309a2 0x105402c81cf0ed6) (w 0x1d543be83570a36 0x21420c6c47d002e 0x3e407a81530196 0xbe406083570f4a)) (q (w 0x26c3b582ab0efa 0x1d5428d818d0e7a 0x261204dc47d002e 0x200c424882f0986) (w 0x27020c6c2a306ae 0x21244c2857303a2 0x6320e7c3571006 0x21e43e1418d8a92))) (q (q (w 0x135426884ed0f32 0x6360c6866d0096 0x1c8a0e7c549039d 0x12c411987c3125a) (w 0x19b42f4856d0096 0x1f140e785f90c32 0x11f43aa851b031a 0x5c04d87c70efa)) (q (w 0x63627a89168137 0x1ab404d82010e79 0x5e327851b002e 0x257204dc83f10c9) (w 0x247a0e7c82309ea 0x2e441041ff9306 0x7fe48581fe8403 0x91220ac9e90ac9)))) (q (q (q (w 0x261a23ec5070442 0x6bc44e44c39252 0xeec259878c8a0f 0xbac16443bb877a) (w 0x171645f85568b83 0x14fa327c5191175 0x65432046898a1a 0x1e9628083f68d5b)) (q (w 0x1bcc0e281b30c2d 0x6bc0df88868c2f 0x185e30b87d78372 0x960128031120d) (w 0xe5a018c1b90401 0x3e2100c15d04f6 0xf6c32c439780a6 0x20a60c981d89043))) (q (q (w 0x55c0b04851860a 0x5860e2866e82af 0x22762b2897513d1 0x145438f48bb8646) (w 0x22fe28889c68a2b 0xc201bc037010d 0xa04040403185f2 0xa0606580f0810f)) (q (w 0xae2467c15d0735 0x98c25449358552 0xb6203802c84c7 0x25a2203c5090bb9) (w 0xcbc4be44a98a22 0x25760f988308bbb 0x285a44dc17f1135 0xc9c23e496180ae)))))) (q (q (q (q (q (w 0x11f600789fe864f 0x258a4b2c00b13e9 0x10420c49638006 0x10661af88448083) (w 0x2732422c58d1175 0x9cc26148bb85de 0x154c428841c8987 0x150c16b48518556)) (q (w 0x19ba099c12f0266 0xbac2f9466f8372 0x1d842a9874a92d3 0x25c602c86588e97) (w 0x214424085e70cb9 0x11c2b9825b09ca 0x200c3078849083a 0x13443cd45e78556))) (q (q (w 0x13b44c5497d89aa 0x105623784149303 0x18fa06dc13f01b5 0x674497463f8186) (w 0x17e433685e90096 0x25be424896e925f 0x12ea3d5c4ff0f55 0x22620e4c5050392)) (q (w 0x241a4c1c56d1016 0x2082483c04f0796 0x208617980590be6 0x1fbc30e88c707e5) (w 0xff427085f1033e 0x12c2ad845d0ae6 0x152449c86790d06 0x262e05f843c930f)))) (q (q (q (w 0x262a13ec27d119d 0x2fc4d548cf87a2 0x266e0b7894e9317 0x203a25cc96d0971) (w 0xc842fd480f86ae 0x17ee06186408643 0x19e42d286031239 0x4a24d5c87504f6)) (q (w 0x2bc0e549c18186 0x18641ca41cb82b6 0x2bc35849c782a6 0x56c05788d4939b) (w 0x27fe28584b493eb 0x55a500c5b50c81 0x1884301839b123a 0x21d40d486791356))) (q (q (w 0x23ba502c35906b6 0x19e413989ab0c42 0x23be43a81a912f2 0x18c2049c0930241) (w 0xd72278c4f709e2 0x12c44c83fd089e 0x25e64f887f286bb 0x1bca4bac9751445)) (q (w 0x26a4d5c6df066e 0x9c4324a0f8086 0xf841ef809900b6 0x281447743e1878e) (w 0x28162a284b291df 0x13643ce846d0dfd 0x274a236c4d109b6 0x35e470859901ae))))) (q (q (q (q (w 0x1f9a456c0591159 0xe540ae81550a76 0x104e2098a1f0726 0x12a456c2f91159) (w 0x193c2b94a178962 0x152433c86830096 0x196400d85f48c9f 0x241e179890700b2)) (q (w 0x15ca511c47913a5 0x15243d8425b84b6 0x1a9c42948e191c2 0x12144d14a258f12) (w 0x289e2c3857f0afa 0x121a515c7a31449 0x11d42b14a338292 0x10b424e44758a1e))) (q (q (w 0x68c25e8726946b 0x11d44f44a37833a 0xa8c152874688eb 0x21ee27f887a9473) (w 0x14fa51dc839144d 0x6ac49b4a3d8862 0x20164028394926f 0x8ba217c015085d)) (q (w 0x200c2dd88090c32 0x17a2117c54f0c0e 0x6c41044a3f8352 0x8ec40a88129483) (w 0x26ee0f289ba9487 0x23a24ffc3cd13fd 0x202e1a586991016 0x21e34a80870411)))) (q (q (q (w 0x10ba522c0af0ff1 0x124a217c42d08d6 0x142c29f4493886a 0x111c2318a2a948f) (w 0x15642af854d01a6 0x134443f87bc9493 0x111c35281c10f76 0xf6c4b041c181be)) (q (w 0xdfc1cf88ab00e2 0x1a9435487690702 0x1d4a038c0df088e 0x1c40e0487f888e) (w 0xd4c139839280e3 0x10bc04181868383 0x13dc3528a25085a 0x156410a845108b2))) (q (q (w 0xc1418389290ab6 0x183c40487a30d52 0x186430d85cb019a 0xaac1a58395045e) (w 0x21fc2a7838d01be 0x8bc07182d6819b 0x33443f82ab0696 0x111c390407180e2)) (q (w 0x2922038c071019b 0x24a4138827b1112 0x1fbc30e86730736 0x72c3fc835306aa) (w 0x10b421786eb015e 0x37c354873b0d4a 0x10bc3524187888e 0x111c06f86a90dd6))))))) (q (q (q (q (q (q (w 0x33443f818702b6 0x111c3df407180e2 0x1922038c071030f 0x72e402839501c2) (w 0x72c07180e50d61 0x85606f86ba8397 0x161c10a407180e2 0xba4170407180e2)) (q (w 0x6044e58016845f 0x22cc0c28a3a84e7 0x24a4392442f8536 0x136c37d45cb8a96) (w 0x1c12358c77f0c93 0x21fe35f86eb888e 0x1b02444c4db0e19 0x258639088b3888e))) (q (q (w 0x1fb2329c34b0ca5 0x116434e4a2589ea 0x1a7621984a50946 0x1dea23ec1dd08f9) (w 0x9642b94a49888e 0x1b2212cc361060a 0xf0c1fb43619492 0x193450282b69497)) (q (w 0x21d433c86730c06 0x147c1fb4a0589ea 0x208a526c6a50786 0x289c2964a4f854a) (w 0x13a413383410612 0x10cc03382470496 0x143434484bd0a6e 0x2542033c1bd0522)))) (q (q (q (w 0x4dc2ba424b88e6 0xc0209bc363060e 0x99e15586150c1a 0xc0627e850b07ed) (w 0x137436b8a090d99 0xfda1a0c6bf09b6 0x12f6233836386d6 0xf0c21e80250191)) (q (w 0x1b3425e810b0562 0x27c42b5402589b2 0x21f4487849c8193 0x13a6234842d0b1a) (w 0x15ae43285b5106d 0xadc02584b10dad 0xa8c2fc866d125e 0x285c15b46898db6))) (q (q (w 0x1bba41bc5f90cda 0x200c42482d7087e 0x1b6c344890f86ae 0x1b4c35284e90546) (w 0x1a2636286bb0ade 0x21f42a985e7138d 0x1b34422858d0d8e 0x7cc1ab84bf09b2)) (q (w 0x211635d84690682 0xd0442288b70dad 0x1a1c04d86a4908b 0x21d41c586c0916f) (w 0x19fc13388090d8e 0x99e2a483570d06 0x99c2b985191295 0x1afc2a48357035e))))) (q (q (q (q (w 0xab450d89d884cf 0x10fc48781c105b6 0x18843698413072a 0x19b433c88031092) (w 0x1164235855b0d7a 0x1aec25f86cf0d0a 0x1ee2156c54906ae 0x1732209c43d0792)) (q (w 0x24fc2098459055a 0x1b342a4835704ce 0x22dc36b84d909b6 0x1a2436188450db6) (w 0xbac0eb42678d8a 0x24fc156c6870682 0x1736133851911ee 0xbac0f286170411))) (q (q (w 0x118c1a084c303e6 0x117444c827102aa 0x18844048393072a 0x17342b986830cfe) (w 0x99c36786cb0d0a 0x25a41a045cd8a92 0x173613385cd0692 0x173435e80c50559)) (q (w 0x15ac35242ad84ce 0x19c42f845cd8d0e 0x1a2625884ef09e6 0x173436b802506c5) (w 0x79436d82ad0d86 0x9613386bb0682 0x180c4048a17057d 0x11e42b886830cfe)))) (q (q (q (w 0x149c21687e50336 0x1524343856b0dae 0x2a436d82ad0d86 0x1af431f894b0a32) (w 0x1a9435d8341004a 0x10f452684c8804b 0x99c1a081e5004a 0x1afc0f284bc804b)) (q (w 0x156c35e86791272 0x1b0c012845908d6 0x1a1436d8549055a 0x99c35d86cf0d96) (w 0x942b784e8804b 0x14f2012c6a50d76 0x2054411419b8862 0xab6292894684cf))) (q (q (w 0x13ea1a0c26509d5 0x16344bc43638aa6 0x13a60e88662897b 0xc42067c0cf1399) (w 0x215c18844fb820e 0x292c408843c8ad7 0x28c0c785ec8b9b 0x1420e80470ae6)) (q (w 0x17b612c801d06be 0x13940c880a50011 0x7402383070ae6 0x9436c400984b2) (w 0xec40bf8368804b 0x12c42af41918772 0x2ae05589348c7f 0x2492316c3c70c59)))))) (q (q (q (q (w 0x14da343c4710786 0x24dc48e46bd8a3e 0x1f9622387bc8f73 0xf1c21e81c90b99) (w 0x173626d87ca8393 0x5c2a484690fa1 0x25bc33648118fa6 0x2702422c5491132)) (q (w 0xc31a88b780c6 0x86632a8218921f 0x13e618384f90ab1 0x2340fc84ad1051) (w 0xb54182884704a2 0x183430a8995072a 0x12b61a582ab0c42 0x1f9c0b2845d0985))) (q (q (w 0x234071812f0922 0x26541ca825103f2 0x153c2ac855b07fa 0xd2c15582d505ae) (w 0x7e4208809082cb 0x18cc00081d909ba 0x202c08681110bbe 0x4043fa859910a6)) (q (w 0x114412b819309c6 0xc1c1828135014e 0x59430c861f0c1e 0xd2c15582d705aa) (w 0x19e42ac855b07fa 0x1192000c54f095a 0x11442718491021a 0x18641838305072a)))) (q (w 0x430388030b76 0x19e42ad855907fa 0x153c1a582ab095a 0x1eb43c786b30123) (w 0x223 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287856492972325566014228819009542),(1,102815948365981),(2,1396185707433091094),(3,725165861937872960),(4,4259869748676170769227442887537657904850182150),(9,208915598639155),(10,1153061706299465897),(11,139653010686105),(12,11275083816),(13,8449437548707067486344),(17,129659803073003585993244677),(18,684616969194315800),(20,8117360121085718478981),(21,36724142580370994075939993579588624529),(22,125357748953229),(24,815246651652546713),(27,237708063293524588113074257929),(31,4686036000204541804589),(32,6899911046515465175184),(35,11585127269531094761514),(36,4686035995256739479588),(37,208915733127276),(45,756688309946753156),(46,90673421170501635002310673),(51,348491019074429464823530683396548644274310),(52,1744450650320982405170890815881220),(54,837725059920863261),(55,1153045214564450449),(56,77078318979195461024882713),(60,14942214005766452543494),(64,95668115996806),(67,55616971036922053039210630),(69,106114751643782),(72,309515840307734590580920344582),(73,66496823744058005491163273),(77,125907571744902),(78,9445804945609330131105),(79,140753462198417),(85,169328347652115),(90,163418362088262686699541282820),(91,8264871014483444801632),(100,16980345020),(102,11543085081),(103,3210012722242485723161),(105,1277980),(106,6789163011584847675525),(107,519972560624343503476501620839113801875486),(109,10805772439),(110,12215107735),(118,455615133428830169469295992983),(126,140203236270263),(127,125908846977172),(128,28683330126454147512456834814838538996538088325138),(132,14966800539),(136,8486065279939270631479),(138,15369273477),(141,110514207400069),(146,15772459204),(147,1711436584656273453),(153,115463853326514027334213663),(155,115464000900499602628034591),(158,14093884496543493054526),(162,12215083159),(168,11208532100),(171,119686534126683053747281926),(176,842272647731642501),(178,63144820938417278664254574895078760454),(180,3121463),(195,16912449561),(196,7010591510957521100953),(198,38388006913682203868504096),(200,633883637721729152618023035014),(205,1153052359980875921),(207,119997251088368065889673222),(210,842274297536028825),(211,22972247214591635689095172),(219,1035953820524650598),(224,1441187618577834029),(227,1031425481348817032),(228,8449622206187662639238),(229,292768064330965017),(231,4612140932570844381229),(235,828761848581095558),(237,3137845),(247,819750800968704162),(248,846776247359135892),(250,15975173135896802664489),(255,435579043897361967706576557386363226660870),(256,11806208975237772714001),(258,6235751686022798426260),(266,1835033),(267,129757741392035),(268,33551602663442039735410722),(269,9408979015304679530630),(277,128655344099495),(279,869299193969549478),(280,14020088513045910085669),(282,125908041670854),(285,208915598639163),(288,14093884498192760496190),(292,846773498580123788),(293,139104060137629),(300,115464000900499602628034607),(301,14093884496541143916583),(305,100067035119783),(307,1715926986922541101),(313,9371729704300569567366),(316,1067479019459887158),(318,1441187617638162449),(319,4237311745022750506392440503135045280143114246),(320,720660062952030231),(321,869292046472691846),(327,6530931123547442233478),(331,905318643394617489),(332,69822587350213336656715910),(342,1153061707843068087),(346,6899911046515867852950),(349,1153061708111552695),(350,11363649245406598373396),(355,869298094457921700),(360,846777897163497635),(361,15772475590),(371,139104060408001),(384,1941733),(385,564556275143456272935235420292),(393,103366643761308),(400,102816686710941),(403,9335110950025614958756),(414,16979959965),(416,1071986469458403503),(430,940872817863847747467126259761),(432,12886147136),(433,1720444884026351671),(436,869299743993495686),(437,15772475558),(453,1040434329870999715),(456,3547421),(459,6789163015433339699345),(460,102265856499770),(463,1148522920890466438),(468,846776247090618516),(469,1153060608801595600),(471,58337681405931214381228185),(477,1603406818917769252),(480,1040432130579177622),(482,15369609417),(486,15705350341),(487,120960037585029),(491,1638599),(492,15436677319),(493,1884359),(496,1031434828875366552),(505,269902968788186869195566759980),(507,1917132),(515,15906676860),(517,33551602663466231138893870),(518,1148520721666203798),(519,8707854107422362206348),(521,990902429812981908),(522,140754468708540),(523,101167352037535),(524,572008833682432038),(525,1004400035360940166),(526,1396185707433091110),(528,12913153249393756520478),(529,140204712976574),(533,1153052360249286801),(535,77077322904561674620313734),(538,12913288357382577635358),(554,169883070341228),(555,15237560095721850101786),(558,208915598630941),(562,262472305979671133941301526556),(566,900824391360913509),(570,140754468839581),(573,1630311),(574,55617339989819574940057736),(575,6862909456582752501896),(576,1648378493627318318),(577,869295345141883016),(579,15034212510),(580,17047478430),(585,58493130969887786238063657035741003806),(596,15906218108),(598,1072092950022124671798241320966),(604,1876132),(605,129757741818020),(606,2072801),(609,517249968732870609721648218416342255255558),(614,127006882062499),(615,129208120033446),(628,1396207697866973237),(632,123315045777652445849600045),(636,37783433354933995416469530),(637,7010609527555322265756),(643,815244452360814616),(650,9335119983066949713964),(653,9371954901325375021183),(654,9445602264932320272537),(662,1144045712696983726),(669,115463853326514027334344751),(675,237502699683890),(677,208915598762085),(692,140204713017564),(693,8228103644170304176284),(694,1441221704109449264),(715,63144577091456966753701091441725644806),(716,14499618272979467206722),(717,12148088985),(718,15369535597),(719,14647012050793696116740),(720,12885696576),(721,1157550457016320096),(722,14610172612439680614406),(723,2531625),(724,15089787958356128956422),(725,15369576557),(726,140754468774108),(727,3481897),(728,1153052362329661609),(729,3547417),(730,15369314437),(731,3514711),(732,14462598659850004201478),(733,3416379),(734,3547437),(735,140752321118384),(736,846777347407683732),(737,7010586999660439797894),(738,1724947384947802204),(739,9445602264932320223377),(740,208915598770275),(741,1711493214270103659),(742,126459138850857),(743,170427993702407),(744,869292046204256390),(745,3350811),(746,11437445230550093021225),(747,1013405584475758726),(748,1387141124380270633),(749,1153061708246114494),(750,1139516820744904867),(752,3318111),(753,69822587350204539489927302),(755,1022576860345961826778916249640),(756,169328482099236),(757,855785096552456355),(758,34896853230242715430960374287311592325429187485702),(759,1441187619047448601),(760,14610298737421724516418),(761,1040435979876753577),(762,13355991172),(763,108312969625734),(765,1008895387510153312),(766,10872717391),(769,3547445),(770,103366442524825),(772,3449143),(774,3547447),(775,3383611),(776,109962035494984),(778,3547451),(779,99516875636776),(784,3547457),(785,139648849444990),(786,8523427186985137283208),(787,855785096552505513),(788,8523188490707328589960),(789,101167217844377),(790,1031448023216136340),(791,125355198283876),(792,15053020595190753755202),(794,126454709911654),(795,10872717398),(796,16980418761),(799,1711436584656273445),(800,123156175028320),(802,17046683745),(803,3514721),(804,105564391383104),(806,3449189),(807,15938923725173092753470),(808,1008895387241717856),(809,11437445232199628939305),(812,123708548628616),(815,105015240040582),(816,17046896766),(817,1396149973036736550),(818,1396149973036736534),(819,1396146124611698710),(820,55617303037778584380014728),(821,1711437685778554909),(823,842272647731814548),(824,119997251088368065554128902),(826,7010591510957722460310),(829,1153051812507025584),(830,15034024088),(835,112713432015001),(836,51177813408821174827522984867969343494),(838,123158724870169),(840,7121289988698977632404),(842,828755251310133393),(844,1711436584387567645),(846,633893308095079218999832035390),(847,869295345141883030),(850,1638552),(854,1008898136825954400),(856,125357211844672),(861,1835160),(862,1153051262751400112),(872,208922041376893),(882,140754468700365),(883,17114652870),(884,7416419876731041923225),(885,11274616857),(887,1720444885033271358),(897,106115490029721),(911,128656552067116),(924,128656552132660),(933,1860088912900251715),(936,115460828326234054130933825),(943,828750302635278469),(947,1040432681274597526),(956,128656552230976),(970,1711436585125912605),(978,15906472109),(981,16980484196),(983,102816485245085),(985,138554170245244),(987,139653681873022),(988,983017482207241834319828893702),(1003,99517145063468),(1004,1245281),(1005,1835208),(1006,13422567510),(1007,100617462030489),(1008,7416419876731041923217),(1009,8523224525002375504008),(1010,15435874329),(1011,193133457167108237248782532614),(1012,3416373),(1013,7416419876731041906841),(1014,208915598770235),(1015,3449141),(1016,1153060608667033781),(1017,140754468831457),(1018,2150158270771006118228631549427716),(1019,905324691513983121),(1020,169328482099220),(1021,1724948484660699181),(1022,169328750534692),(1023,3481957),(1024,37887541377321827859103476480848560132),(1025,3383607),(1026,2398355982999265476630),(1027,125356406538292),(1028,3416445),(1029,4612122903329330618397),(1030,1144045712898310318),(1031,4686035998006323896349),(1032,76775276043203940021395558),(1033,169328750534676),(1034,3121461),(1035,1387164214258737193),(1036,828755251310043281),(1037,15369347236),(1038,15369412781),(1039,869287647956467865),(1040,8301940161160286642329),(1041,1387164214124494893),(1042,855787295844180131),(1043,1387137825644060713),(1045,103366241058973),(1046,58337681405925716353351833),(1047,227057339220018),(1048,15436677288),(1049,97318390186118),(1050,101167217803417),(1051,15200689142615601750066),(1052,1148522920622030982),(1053,1387138925357015081),(1054,9408852908468268949664),(1055,125906229436550),(1056,3137857),(1057,127006882062505),(1058,572025878461775919),(1059,96725650673923516201844767),(1060,3383679),(1061,1139510223138218132),(1062,4612172460517820334109),(1063,1445689568937787414),(1064,52178487109482210287297263533814038568),(1065,2150158270771006118235229424582662),(1066,14093884496543291498551),(1067,14966554779),(1068,1153052360450777257),(1069,77380661366800327840080062),(1070,833265447134036008),(1071,828761847507370120),(1072,828758550046359688),(1073,1026913077574344741),(1074,15369576612),(1075,869299743725060230),(1076,6198831172425498492968),(1077,1153052362329825449),(1078,9335065932173430759584),(1079,12080390196),(1080,125907571679401),(1081,1720506462113882234),(1082,1711437685778587693),(1083,8412440461270913384512),(1084,15839568073),(1085,1148557008972865706),(1086,1153045214430568608),(1087,11275534376),(1088,689132115975217175),(1089,767573907634747669202029961266),(1090,77378373745322217379725465),(1091,94568872706092),(1092,138549740404837),(1093,9445881512850846253229),(1094,1153061707843240112),(1095,77380661164111403284799648),(1096,98966919217204),(1097,9371972910221762240575),(1098,97318120980524),(1099,1026915284315185189),(1100,208915733127260),(1101,7121204404911619604625),(1102,17181941948),(1103,140754603040958),(1104,918838790206218413),(1105,1148547662452490385),(1106,7416419872882147139732),(1107,6494042136800291741832),(1108,14056968457410037825562),(1109,97318121750662),(1110,905323042515001497),(1111,8449437544858776567941),(1112,6936768500367971164203),(1113,94568201248812),(1114,869297544769233046),(1115,8117414164280642871429),(1116,828759099802149000),(1117,69822587350208937536323718),(1118,1148524020670529670),(1119,140754468429997),(1120,1148541614802862225),(1121,123156577427552),(1122,125359359328352),(1123,1441187619047579689),(1124,846777897163530403),(1125,1819515279467397166),(1126,2398355981899552628777),(1127,125908846583941),(1128,16980484140),(1129,119688341966159519812812806),(1130,4685765761137155244052),(1131,169878909075504),(1132,4685765758938132119588),(1133,14093884496543291547707),(1134,128656552034344),(1135,11806488200064876781609),(1136,210023633379407),(1137,1441187618846269481),(1138,141304223744096),(1139,869298094457921684),(1140,1441205211435089949),(1141,140754603065407),(1142,139104127287360),(1143,21104029984373460365543212132409221126),(1144,1139541013557477416),(1145,564532698138107373520033136656),(1146,1031423832014233644),(1147,130857387352227),(1148,1441221704109383721),(1149,1720506457818873950),(1150,9445602261634590810272),(1151,1148547112696766647),(1152,842272647731773593),(1153,1387141124380139545),(1154,140752589529248),(1155,8449622206188333899929),(1156,11437553318590417379350),(1157,1441205211435032607),(1158,129757741424803),(1159,569518915928171771021810180198),(1160,140754603065568),(1161,106389051217826614904102941),(1162,139104060022941),(1163,4686036004053637849120),(1164,210565000568940),(1165,8449514110450958409861),(1167,435579043897361967706576557386363226685446),(1168,6789194547778630516869),(1169,208915598680155),(1170,120959433679001),(1171,140754603008159),(1172,208915598762029),(1173,77378373745322217379700889),(1174,15369347241),(1176,15369576621),(1177,869294245227577508),(1180,8782597818727640525625098340900870),(1181,99516675170438),(1182,1387164217211527218),(1183,815240603197677592),(1184,69822218352268272133537926),(1185,828749752879448200),(1186,17114652838),(1188,229256563884124),(1189,130857387237539),(1190,8523220017553987543176),(1191,6752269527286323290248),(1193,1387164214124453908),(1194,869297544769233062),(1195,1035953819719319654),(1196,15503786150),(1197,6789221567176767643793),(1198,15436677161),(1199,208923115102300),(1200,11543969836),(1201,628940037776913478527738871934),(1202,55617007930405251917725829),(1203,129208119943341),(1204,1040435979809628329),(1205,1153061708178522287),(1206,15772459172),(1208,1013420430365892761),(1209,103366375415961),(1210,1153060605445701684),(1211,2398315446753187569689),(1213,16980459741),(1214,15302459495),(1215,2580791),(1216,71633540848147192068022313),(1217,4686035995257544826928),(1218,11437553318590417379366),(1219,172884213611704977710878363901544854953990),(1220,11437229051169768382483),(1221,120959769190533),(1222,846777347407552660),(1223,1387137825308483604),(1224,824258248618221716),(1225,58337681405925716353327257),(1226,1441187618846335024),(1227,1139540462862295213),(1228,1441221704109482016),(1229,8301859084820511137928),(1230,69218419655868494367629446),(1231,114362699792517),(1232,855786745148711046),(1233,1148549307223376006),(1234,1153060608801349833),(1235,140204712960220),(1236,120959769223301),(1237,6973684503756694421532),(1238,1153061708178972880),(1239,1153043014132179089),(1240,140754468774113),(1241,15302459433),(1242,169335864123445),(1243,140204712886460),(1244,14765555733),(1245,1148544911861538985),(1246,163424105334474099626738761732),(1247,1148518521636069520),(1249,824251651682672790),(1250,69822255308815611099938950),(1252,783714856385847430),(1253,869290396399902854),(1255,8523251546599669833878),(1256,4685765761137155350569),(1257,7748194942241065255946335701008450),(1258,139102986403884),(1259,1067476268599771232),(1261,123156577443936),(1262,1139531664890232896),(1263,1026922973514604573),(1264,1441187617906696224),(1265,1012658528587207463445446500358),(1266,4237577169921246848400250581401117624841248774),(1267,139653346304126),(1268,16980484300),(1269,518611430629247764101575652936661025882118),(1270,1720444882952659003),(1271,55616823408919120069165201),(1272,2072813),(1273,855784545856987286),(1274,4685765761137155219481),(1275,99517145063510),(1276,56524071293054690513903766),(1277,53171067135856878937199985573459329030),(1278,1008905833676054624),(1279,15705350349),(1280,1031447471312879712),(1281,139651466641508),(1282,38388006913683853001728036),(1283,15906676940),(1284,1876169),(1285,13489700950),(1286,837769594772398143),(1287,125907571892405),(1288,15435874401),(1289,139103254675552),(1290,15033761888),(1292,15301640289),(1294,1031434828875374745),(1295,170428463505415),(1296,11437481259347111985199),(1297,7748432628240355637306558062886978),(1298,1711436584656003117),(1299,1148541612789465222),(1300,12214607926),(1301,32039855021072293331976208),(1302,15369765028),(1303,16912449633),(1304,15301525545),(1305,15034212507),(1306,1153045214564942025),(1307,69521684119388542134984741),(1308,102266795630643),(1309,1148541612319703174),(1310,1153051260469248145),(1311,1387164214258737197),(1312,8449437544858776813731),(1313,563000534916046868),(1314,1387138925356883993),(1315,1153047412648550576),(1316,12885426201),(1317,15705120965),(1319,1387164214527172653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2469158,get4 s2469158 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2469158 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7663ce84450f79 0x1524377835d0ae5 0x1e74456874084af 0x23e426c86890e16) (w 0x1e3c359885307e6 0x1c9c0aa815d0f5a 0x233c486863486bb 0x1f2c2a5835c8823)) (q (w 0x1a0c31084110c06 0x13b4261872704ae 0x156c2ac845907fa 0x1eb43c786b308ba) (w 0xf7a12bc1550a92 0xf6c3ce842d1496 0x137c1f88421088a 0x16a4321865d0902))) (q (q (w 0x2124377857304aa 0x1eb435982570cda 0x5540ae85490f8a 0xe3400b848b071e) (w 0x208438542578ade 0xd763e585cd08da 0x1c2a208c50d0821 0x1b620dbc1b70b9a)) (q (w 0x27c42b1446d8fca 0xecc1b885d08bbf 0x31c162461f8772 0x1dbc1b687d28c67) (w 0x21d2321c54f0a92 0xd7c26d85e70cda 0x10b411a46558a9e 0x1ef6197889c846b)))) (q (q (q (w 0x1e72410c55310a9 0x136c26c870b12e2 0x1f942cd86d88f3b 0x25720dbc1b70db3) (w 0x1b6438585cd10ca 0x16343e241b7836e 0x1e9628987a48db3 0x11bc1fb85211221)) (q (w 0x28dc3a047e58ad2 0x19cc4af4829836e 0x2a415f87ef096a 0x21560ce804890a7) (w 0x22ba486c1dd1481 0xd9c1d748af809a 0x203451e43af8636 0x2036218807d0a7a))) (q (q (w 0x6422f3c35f0bcd 0xa7c1b4491d85f6 0xda2497c3b30772 0x24d61dc83b30526) (w 0x24de02c82fb0421 0x22487c325121d 0x154c2f640098aa6 0x2bc25882be928f)) (q (w 0x20c41ed823492a3 0x14b6136852c92bf 0x20c24b5c28512d5 0x14dc29a8291085a) (w 0x28443f987c492df 0x284436c47f393e2 0x60403746d98fe6 0x1e7403387ca80df))))) (q (q (q (q (w 0x6dc35a83d91062 0xe342368a110f8a 0x197c2df40678db2 0x19c2168a350946) (w 0xf6650887c50d6a 0x175c0b7821d09f5 0x10b403344fb8946 0x1ad41ec84fb00cf)) (q (w 0xf662368a110f8a 0x8861fb82210ad5 0x19e50880670f89 0x1ad4040826d0a79) (w 0x1f4c408869c84db 0x60425283f71116 0xd240a7883304da 0xe3436c87d10d6a))) (q (q (w 0x8842368a110f8a 0xe4a033c3d900ce 0x1f44236839504ae 0x1a241f942218db2) (w 0x226402584e108c6 0x1fa4404857308ba 0x88430c861b1092 0x1e3c35987d30a92)) (q (w 0x1f440db87410f5a 0x28443e285870db2 0x228412bc349045a 0x18d2033c6f100ce) (w 0xf3a136c46d119e 0x119c4128635017e 0xf3e2368a110f8a 0xe7c0c084291079)))) (q (q (q (w 0x14b4289896e87b3 0xf3c233825707b2 0x1f1435a806707ea 0x19e378846d1422) (w 0x13b413682170e15 0x12c3e5898708b2 0x186c40488751132 0x1eb43c786b30442)) (q (w 0x6dc3a086d90fa2 0x11b40c088c08443 0x14da12bca110f8a 0x161c14e852109fa) (w 0x23340e7870b0f96 0x1b643e88a110f8a 0xfdc1e7c1b70e82 0xa8c12b845908ce))) (q (q (w 0x1f4c1be839f0eb2 0x1f1435a83490442 0x8860db87411422 0x161c29084fd10b5) (w 0x25b442a87d284af 0xa8c0e787cb04ae 0x1f1423383f708b2 0x1f440db87411422)) (q (w 0x255c1ae42578db2 0x226433c89390e16 0x1e3c35988ff0fa6 0x11b450887c50f5a) (w 0x1b643e881b70e82 0x95c3ac830d044a 0x1f1422c846707ee 0x12da112c2211422)))))) (q (q (q (q (q (w 0x175c250849f0a62 0xc3c0cb822310ae 0x1f1435a826d061a 0x894110846d1422) (w 0x19e37880670e4e 0x1f2c110c3db0f39 0x11b450887c500ce 0x88e22c841080cf)) (q (w 0x18fc0d084630fe9 0x1fe42f480b3015a 0x1f12056c54b08ba 0x2ce2368a110442) (w 0x6f428684bb0821 0x1c2c23680b30f96 0x7cc4af85cc8443 0x28443e28221044b))) (q (q (w 0x1b640db8067068e 0x11ac43e4067871a 0x11b4033817712ba 0x1c2c50887c50b0e) (w 0x228c4d185368443 0x289a12bc5871156 0xc0412b807b0702 0x1ad411080b30f96)) (q (w 0x762110ca110f8a 0x1f1423680bb0c5a 0x281212bc0671422 0x95c3e5826d8352) (w 0x10f448783bf0e4e 0x8843e9846b0176 0x28443e2806702ee 0x1d0436c87d108da)))) (q (q (q (w 0x241c0ec4067836e 0x44438587cb0eb2 0x28443e289d1007e 0xa9436c87d108da) (w 0x6dc3a080670ede 0x148447583ce8443 0x2304482845907ee 0x1d642c38a3b0302)) (q (w 0x28443e286b50222 0x6dc3a082a508da 0x1b643e880670ede 0xa3a110c2210fa6) (w 0x266c106821104be 0x1640ec420d85e6 0x1ad4106425788da 0x6f42368a110f8a))) (q (q (w 0x4443ac82210e4e 0x1b643e880b30f96 0x44612b80670ede 0x884393822308d9) (w 0x25720dec0b30f96 0x6f452180a90392 0x1dbc50887c50d6a 0x1d04088870b00ce)) (q (w 0x1c9c36c87d1036e 0x19e05987cb0442 0xdc4433848900dd 0xbec1db86b5085e) (w 0x11b40c185930536 0x19c3c08a110f8a 0x1bc3fc875880df 0x190c2ad86790c06))))) (q (q (q (q (w 0x60c17d829b076e 0x6dc3a087d108da 0x116403387810b26 0x214a059ca110f8a) (w 0x1c2c26d87cb1052 0x1f44054843b0166 0x2ce22c81b70e82 0x44650882250f89)) (q (w 0x32c2ad81690cc9 0x3cc3ac83490c86 0xbec14d806f076e 0x116405981110e16) (w 0x1d043e8846d0306 0x28443e28593036e 0x762037c0670f02 0x60c2c9806f10fa))) (q (q (w 0x28443e280670f02 0x100c4f4406f88da 0x11a443685910ac6 0x28443e2846d0306) (w 0x19e033878100de 0x1be1fb84ff0ac5 0x1a8a059c4430d51 0x1962088c6a9088a)) (q (w 0xf60888043007a 0x2c01e80b30c81 0x1f8c033400b801e 0xf62928066801f) (w 0x19a021c4c700cd 0x132c03340b38992 0x5a60f280668223 0x19a0dbc51f00cd)))) (q (q (q (w 0x149c03341bd8a56 0x7660f580668393 0x19a0efc1df00cd 0x78c03341e5898a) (w 0x7ae0f6806683c7 0x19a0f4c1e900cd 0x223403341ed8dce 0x88625f8830841b)) (q (w 0x19a111c8f700cd 0x249c033421b8436 0x95e2118066844b 0x19a147c36b00cd) (w 0x133c03343019282 0xdae1c5806686bb 0x19a1c5c96700cd 0x22ec03343c18782))) (q (q (w 0xf662668066879f 0x19a07ec0fd00cd 0x178c03343db935a 0x10464e780668807) (w 0x19a211c9c500cd 0xa6403344298be6 0x10be3b380668533 0x19a236c62500cd)) (q (w 0x210c03344c592b2 0x13263148066898f 0x19a265c96900cd 0xb4c03344cd9296) (w 0x133e4a6806685a7 0x19a27dc9bb00cd 0x2514033451f90f6 0xab615680668a4b))))))) (q (q (q (q (q (q (w 0x2032033c6bd00cd 0x2c00844bf897e 0x1a601c80688023 0x202293c25f03dd) (w 0x2c1b440818016 0x106e005841a86d3 0x20ca045c00b0115 0x2c2e1452b8016)) (q (w 0x14c600588bc8a5b 0x20e21cfc00b073d 0x2c32f456b8016 0x170e00588668b23) (w 0x22aa141c00b0505 0x2c10d45cd8016 0xc0600583008437 0x24ea2e8c00b0ba1))) (q (q (w 0x2c1e745d78016 0x100e0058402879f 0x272a211c00b0845 0x2c14c45e38016) (w 0x17ce005899c8533 0x26a0ebc00b03ad 0x2c4d0409b8016 0x21e00580868c4b)) (q (w 0x17da0c8c00b0321 0x2c4e445f78016 0x18b6005883e8c53 0x2472139c00b04e5) (w 0x2c49746358016 0x190e00589348c7f 0xc4a005c00b0c3d 0xa0a189c21f0006)))) (q (q (q (w 0x646321819102da 0x764111887305c1 0x187e06c808085c3 0x1742321c2f30851) (w 0xe9617d83a50312 0xecc1dc829f0b85 0x170c1db465985e2 0x10a402985c28cbf)) (q (w 0xec41b785e28d13 0x15ac1c3436f8cb2 0x27c0a7839f04c2 0xf42be857b0a6e) (w 0xe1e00185fa813f 0x12dc25a82170bed 0x1a7600b86ba8bf7 0x1bb204fc585013d))) (q (q (w 0x27d436a46a3922a 0x1aa61c687c9002e 0x1dac35485850fc9 0x1ace19e86ed0a22) (w 0x1ad60dd81ad0c81 0x1acc4cb897b064e 0x13aa193c5110522 0x14842b2857d0612)) (q (w 0xe3400b858509fe 0x25ec4f885688a23 0xe3435d80170a22 0x26dc2c284148a23) (w 0x14443b5833f0d52 0xc9c1c682b10216 0x161423a8568864f 0xc9c376869d08e6))))) (q (q (q (q (w 0x1bb2193c38d0f8e 0x1b543b589770496 0xe342b7801713a2 0x1a8a125c1a304ee) (w 0x25ea20ac56f0d52 0x244223ac9970716 0x10543e488e5007a 0x1c1c26b84750ed6)) (q (w 0xcfc184851e882b 0x15a42b2897b08e6 0x92c3e488e504ae 0xac426b84150e46) (w 0xc9c4f88707071a 0x163c372424b8f8e 0x163c03742578efa 0x14b212bc77d04ae))) (q (q (w 0x19a184c0530b86 0x19e2c7829b09fe 0x1e643e187ab10f1 0x25ec03384d509a2) (w 0x13aa033c77d04ae 0x19c5094257836e 0x18ca033c24b0f8e 0x20d2125c64113fa)) (q (w 0x19c39e86bb05f2 0xc9e033873d13fa 0x18b425d44159186 0x1cf43e38509134e) (w 0x105620a87c300ce 0x10543e4851b0d75 0x1df2193c327071a 0x19c39e83270f7a)))) (q (q (q (w 0xc9c3be858f0f8e 0x5b404540678f8e 0xe1c376432786de 0x47c185824886df) (w 0x5e418d806106de 0x1e520bcc6ed06d2 0x27ec22e863109e2 0x23409780e30b52)) (q (w 0xe4c1ca81c11252 0x153c118830481c7 0x1fa415b88090b76 0x19c39182a30c0e) (w 0x92607f87da8463 0x922185c03d0af9 0x208c3e182b90152 0x92622c87230546))) (q (q (w 0xedc04e826b0bc5 0x824108805306d2 0x27614d82fb126e 0xfdc1e684710879) (w 0x1b5405786ed12da 0x22643e442118152 0x924108809d0b12 0x208c3e182b91012)) (q (w 0x209c38382b7033a 0x19c39186070fd2 0x276118876b0546 0xe4c11982490abd) (w 0x181c3f482b71012 0x19c04e877d0546 0x27640186190e46 0x102a118c5490ae5)))))) (q (q (q (q (q (w 0x2264025844f07fa 0x152437785731252 0x8cc29287c88467 0x17e43f788490ce6) (w 0x1c1c41d85d503a6 0xa8c03387230f16 0x74e04e866303a2 0x19cc340825b0465)) (q (w 0x207c00b42498a92 0xae40ce80e10daa 0x1f2412487ef056e 0xa8c033878b0a4a) (w 0xbec37440e183a2 0x1f6c14d86bb0493 0x187433980e30efa 0x1e2c35585e90fde))) (q (q (w 0x198c0e981d10f4e 0x1c8c151809d05ae 0x13543cc40e380ce 0x38c0ce8a2c84b7) (w 0x74c07084d10f86 0x1c8c04e82d70cc6 0x7cc50a409d8546 0x130c4f1839a81c3)) (q (w 0x11943be835506a6 0xc2c1fd85890c62 0x15042a687c90966 0x24a42ac803f039e) (w 0x1ffc3d3878b0d56 0x1fbc339861d0bfe 0x6a4151882309a2 0x1f0c033834909ea)))) (q (q (q (w 0x1f6a071c723013a 0xae40ce8211126e 0xa6c07182a30bd2 0x1c1c04e83570efa) (w 0x13b42fd409d81c2 0x2743f786730ab2 0x1c1c07180670a92 0x1334500409d81c2)) (q (w 0x38c04e87c9007a 0x287204ec0e10e0e 0x1c1c35d81d388f6 0x1f6c071809d01c2) (w 0x101420083e4813b 0x243448d864081c3 0x1fdc2e1842881c7 0x276a108c16905de))) (q (q (w 0x2743aa86bb0be6 0x13443e1847b04b6 0xdc27b89e484b7 0x19cc0fe89e10fda) (w 0xd341a785af0c3a 0x176446685ff0fde 0xde13b81a3054a 0x1541ee82a10a71)) (q (w 0x18a405b84fd01e2 0xc3c18a83470452 0x88c15885831466 0xdc3b583d703d6) (w 0x74407e877d0aaa 0x1aac3c587a701be 0x1c1c292803d03da 0x2743aa86bb0782))))) (q (q (q (q (w 0xdf412d80670e46 0x3f43be80370ed6 0xf04383852503a2 0x19c3d3878b0d56) (w 0x37c04e87550e46 0x231201bc25b0d76 0x1d5435d80370782 0x108a01bc25b013a)) (q (w 0xbcc26c879900b2 0xc5602c83d68453 0xd1e17984fb0846 0x1f0c263831508d9) (w 0x10c41f242298452 0x14941e581eb0102 0xf41118641009e 0x36411488c501b2))) (q (q (w 0x1d5412d80370fb6 0xf3a01bc6bb013a 0xebc23b422980b2 0x1dac04580ff078a) (w 0x68c15f87fd0152 0x19e430182290e0e 0x15242aa85ab0ab2 0x68e3ed80d900ce)) (q (w 0x1f6c0d182291189 0x276c2e880e28347 0x1f0c3ed80e385e2 0x68e06c81a309a2) (w 0x100c217875f0c81 0x5c0d182f101c6 0xdc3ed87550f92 0x38e391809d0d76)))) (q (q (q (w 0x8a6432875f0d59 0x2a40fe85a7057d 0x11607b80f3008a 0xb7c0b682290fb5) (w 0x1f240d180e306e2 0xdc00b82f10e46 0x38e35d809d0eaa 0x1dac44d80a90579)) (q (w 0x104430188b50b86 0x231443a84d10cf2 0xbc40d180e30f86 0x1aec01b87c9002e) (w 0x1c8c033809d0eaa 0x1f6c04d88c4806f 0x18aa04ec0370e7a 0x1cf400b80e385ee))) (q (q (w 0x1e6204ec09d006e 0x137446281ed141e 0x1cf4383809d09ae 0xf141fb409d806e) (w 0x7f617c81d68347 0x27601b873d013a 0x272114c17f072d 0x1aec01b873d0182)) (q (w 0x27617a81d6806f 0x24ca0ebc1df0a49 0xb2a0d7c1af03be 0xbac16541df85d2) (w 0xaf6496803684b7 0xda18ac6b5006d 0x1fac3cc434d9036 0xd343e184d90522)))))))) (q (q (q (q (q (q (q (w 0xd3610a86d5006e 0x13443cc88710f85 0xbcc3aa809109aa 0x1e9c3c586ab069a) (w 0x19c18a876b006e 0x1e621a6c2150daa 0xa4418a87eb09b2 0xc5610a86d5006e)) (q (w 0xe6c0c580830fcd 0x220c0a986290286 0x1e9c35587ef0c3a 0xe340f98037045a) (w 0xb6409c82150daa 0x74433183530546 0x2040a18882869f 0x17a400e88010106))) (q (q (w 0x4e41a980a3069e 0x78c151866305b2 0x1b543e181d109a2 0x202041c0a9042a) (w 0x18a414b8205029a 0x1fa440480ad0dda 0x1e9c05480830c0e 0x1d5426881e3006e)) (q (w 0x85436a831505e6 0x1e64355878b00ce 0xd3a041c7c309b2 0xae42fc88030ca2) (w 0xf40f185830106 0xe3400b84d103ae 0xc5417987550546 0x20e10a86d50f86)))) (q (q (q (w 0x136410580590f31 0xdc14880830273 0x20e10a86d50f86 0x181c3f488090159) (w 0x74414b86630dda 0xe7c26c81390f32 0x1e2c35580830692 0xdc148834d0f4e)) (q (w 0x1d54033838d002e 0x1b543e1831505e6 0xaf401b86b5042a 0x1cf40dc8900802f) (w 0x85436a8037002e 0x22a411d4017869a 0x4a408f845901f6 0x17b2041c2a50a9e))) (q (q (w 0x19b4401860f1092 0x153c11d8a430092 0x26d412240ad854a 0x13b430982650fde) (w 0x51c27c83070102 0x2b422c812301f6 0x14c42e187c90eaa 0x1e2c355808300c2)) (q (w 0xd2401b8331045a 0x20e15280670a9e 0x19cc18288b10fd9 0x6b42fc87ef0c1e) (w 0x20c05480b71026 0x5e43b5854f054a 0xc44c9873d0692 0x42c1468067000e))))) (q (q (q (q (w 0xdc00b877d0662 0x13442f340078d76 0xb5c40188368063 0x226c0e380cb0f86) (w 0x5c3be803700a6 0x193a041c2a300ce 0x1fe4301867d0862 0x1d5403386d5015e)) (q (w 0x2dc3288082816f 0xd9c1b487c90eaa 0xa341a483a306da 0x1bb401b80170efa) (w 0x20b435d4083800e 0x1df401b83190106 0x2dc1b44083802e 0xed43e4834906ce))) (q (q (w 0xa340418635111e 0xdc18c80070dda 0x41a041c0170efa 0xe9c10e8311000e) (w 0x1aec31a816d0bc6 0x1df401b8319051a 0x92a003c083002e 0xc64003873d05ea)) (q (w 0x1e00b877d006e 0x91401b84d113ad 0x1c1b581ad043e 0x5c3be828d0632) (w 0xcac4644007806e 0xcac17a824b05ea 0x20e01b80170efa 0x134426c82110f31)))) (q (q (q (w 0x20da05bc0170efa 0x1d54155854f0062 0x1c3b581f3016e 0x20c39e87c900ce) (w 0xc449687c28063 0x8ac1054031806e 0x19e04a8099048e 0xfdc36a84250d19)) (q (w 0x19c29880810a3a 0x25ac29b853f0a42 0x16240038037051a 0x1e9401880170efa) (w 0x1e01b86b5006e 0x1a7a007c689001d 0x5e2f181e101da 0x2852018c0c702c1))) (q (q (w 0xc640c84007800e 0x19e4d88006806f 0x11343c9847b0469 0x11143d14083842a) (w 0x74c05bc793012b 0x135c38080830d9e 0x3b626887a88107 0xf5c0f640838106)) (q (w 0x47e22187a2820f 0x1a7209cc4bd000e 0xeaa0a3c5850b1a 0x5f40034161836e) (w 0x5e62c5800682db 0x1a0bec58d000d 0x164c003419188d2 0x5ee0bd80068373)))))) (q (q (q (q (q (w 0x1a0bbc177000d 0x161c00341c788d6 0x816233800683af 0x1a10ac427000d) (w 0x1254003422b890a 0x8ee24b8006846b 0x1a123c42d000d 0x126c003424b8866)) (q (w 0xae624c8006852f 0x1a0c1c183000d 0x5bc003417182e2 0x5ae0b5800682df) (w 0x1a0c2c185000d 0x129400341818302 0xb6624e8006857b 0x1a18ac4a1000d))) (q (q (w 0x128c003434d893e 0xd3e2458486800f 0x62a1b7c48b08ed 0x122c2ca418b8916) (w 0x51e2c78146870f 0x2a03ec07d04e5 0xbec114400b85de 0x9ce17883268453)) (q (w 0x5a007c2fb001d 0x4c4099401785f6 0x4ce2a981368263 0x13e209bc55304b1) (w 0xd7c42842598a9e 0xe5e0e4853c864f 0x6141cfc0810116 0xe8e16c82bd0286)))) (q (q (q (w 0x14fa1d3c1910acd 0x2f434843ab848e 0x81416c40bd837e 0x13643d441bf842a) (w 0x171447043af8f26 0x160427687b50a92 0x16fc0db85910a6a 0xb64003845907ee)) (q (w 0x1ec40df83af048e 0x1e4a076c0ed0272 0xfda1d7c4dd0136 0x3b40df83c7024a) (w 0x282405b40ed816e 0x53404585be816f 0xbdc0c180f3057a 0x14c20dfc2470182))) (q (q (w 0x3ca02ac3b700aa 0x6dc1fb43c18306 0xf3e10282bc8797 0x15c040814307ee) (w 0x292c1f2405781da 0x91c0e4805780ae 0x14f4144805687bb 0x238202bc24707ba)) (q (w 0x8ac38e87b50ff6 0x6dc29e85cd0522 0x1c043c9824700ae 0x1ec426d84d909a2) (w 0x3b405b87a90272 0x1b3c2238a2a80af 0x1dc03a80730b36 0x2de1f783ed07ce))))) (q (q (q (q (w 0x1c0426d83af11e5 0x1dc03a8073016e 0x1ce1f783ed07ce 0x5a41b580290bf9) (w 0xa94148874f0eca 0x20dc38e87010546 0x21e43d4887509b6 0x1e4c44c84ed08b2)) (q (w 0x1cdc04a80830096 0x202442487b100e6 0xa609c88e10cfe 0x15c01481d70f69) (w 0x6dc2664029823e 0x15e1e480111496 0x1ce003822b0115 0x196203ac24707bd))) (q (q (w 0x85415e407784e6 0x25601485a48107 0x1e205bc0290be1 0xa42dc40798052) (w 0x47e01485a881db 0x166209cc0290c61 0xa423242738052 0xf7601483f2875f)) (q (w 0x4021efc02911a5 0xa413f41018052 0xf9e014891e84ff 0x27aa1f6c0290b2d) (w 0xa449c43ef8052 0x100601489fa87e7 0x1f9a0ffc02903fd 0xa426144038052)))) (q (q (q (w 0x55e01481568817 0x23ba208c02909e1 0xa400044158052 0x109601484ac8003) (w 0x2420b2c02902c9 0x167c04a40298052 0x109e19786908123 0x1a92216c4471461)) (q (w 0x10b4217c0df1412 0x6140b8839e885b 0x136c501439f8372 0x1e8422287c08863) (w 0x3ca218c4310867 0x1222232c0c105ee 0x1a233c0f301b2 0x18b416544698912))) (q (q (w 0x72429c446b8182 0x13ac0cb85f688eb 0x6dc4b6812509fa 0xff427083dc832f) (w 0x1216230804888ef 0x1ffc33985c90965 0x121e2f485ff0fde 0xf8a245c5cd0a79)) (q (w 0x134432a4495848e 0x5c40c28080892f 0x124408683ae8933 0xe541fe845109c6) (w 0x18642ad8305060e 0x181c40186790b76 0x153c1a58001084a 0x13441ee410d8556))))))) (q (q (q (q (q (q (w 0x11742ad84e307fa 0x186c3078809060a 0xd2c155854f0c32 0x12461eb804287bb) (w 0x179422985e10841 0xaac2a98327060e 0x170c0c2800a864f 0x126e14d85be88a7)) (q (w 0xc3224ec29d097d 0x5ec040449f86d2 0x12860c8856282f7 0x1b72251c1910bbd) (w 0xafa252c059088e 0xa3a010c021003e 0x78c43044ad82d2 0x12fe03e8080897b))) (q (q (w 0x23f2261c24707c9 0x166c33044e38372 0x13de0e1862289e3 0xf9227cc4170b99) (w 0x91c3e083bf094a 0x157c2a084610966 0x1fbc3ff86730ab2 0x1e8426d870f0bfe)) (q (w 0x16418044a589b2 0x2a4057875d0dba 0x129415b82bf0546 0x136c26c870f0f42) (w 0x16433044a589a2 0x191426144fb8992 0x13ea028c0510792 0x13d425244fb8522)))) (q (q (q (w 0x13ec31144a58352 0x136426887a100a2 0x129439584310e1e 0x91c0bb82bc80a3) (w 0xbbc0b48954894b 0x14260dc886a89f7 0xec2229c1b908a5 0xbbc14d84530372)) (q (w 0x14460a388be88a7 0x146e0dc8183076d 0x217436482f50d7d 0x147620483f685eb) (w 0x1b7a28fc2870bc5 0x14d2190c6f90642 0x91c15e4531848e 0x150612583688a7f))) (q (q (w 0x9442b1c08d0805 0x198c0688393072a 0x18742fc88030cca 0x94420145658fde) (w 0x161e116833e8ad3 0x16450e847b08d9 0x162e0b7808088db 0x5a4059458d8302)) (q (w 0x5c029865e8b27 0x3a2cac2f3040e 0x110c0dc400f8532 0xe9418482068533) (w 0x187c07943a585e6 0x8a62f182f30452 0x422cbc0bf0c6d 0x78411481dd017e))))) (q (q (q (q (w 0x147c00b4229874a 0xb742e38080802f 0xe740c443a581b2 0x2c17985950ba2) (w 0xe92005c229002e 0xe7600581e10452 0x197a1d2c05901ed 0x8a417980530406)) (q (w 0xbcc07b800b002e 0x3ba005c017073a 0x5e179869f0bc6 0xaf2101c18301f1) (w 0x174445c42298056 0xbcc08d894f0022 0x3c23d84830bc6 0x6261b881888237))) (q (q (w 0xbcc0ca88b90ba2 0x13543cb439d8016 0x83c16e85c70532 0x5c06c85d10102) (w 0xbcc08d8011005e 0xe74241800b001e 0x13e4486400b8612 0x1842007c2f303ba)) (q (w 0x3d200bc00f009a 0x173406c811b817e 0x3c00b8611115e 0xbcc26a84d10f36) (w 0xa660268920802f 0x35631b859701a9 0x259404089f90c6d 0xbcc15a80bb13de)))) (q (q (q (w 0x62c4fc80d485bb 0xbcc07a80f300a6 0x162a06ac2dd0016 0x35407a80f300a6) (w 0x3da06ac2f3056a 0xdec040805300fa 0xad406a85970cea 0x1eea03ec2f3081a)) (q (w 0x108c17984d10036 0x364179859701d6 0x13643cb407d80fa 0x134418040d580b2) (w 0x253c21140eb81aa 0x1da446a815309a2 0x3ac06a80a900fa 0x2c3bd87c105e6))) (q (q (w 0xf5c00b84c680fb 0x1f43dd80d588da 0x3044fb82ca80fb 0x1f6179807d0e76) (w 0x1f44df807b068d 0x1ee06a87bb09a2 0xe240a083a5002d 0x3ba03ec00b05e6)) (q (w 0x13405f837b097e 0x784179889100fa 0x1f64e1816903ba 0x15ac029811b1121) (w 0xbcc4e181dd00fa 0xf440e1803480fb 0x1f603e89f2806b 0x83a06ac44300f5)))))) (q (q (q (q (q (w 0x3ae0f082f30b9a 0x1252077c4450e69 0x3c44840f380b2 0xfdc282806a801f) (w 0x12ec10281c70302 0x2fc46780f9006a 0xbcc007804d0386 0x3ac040400f81aa)) (q (w 0x250c07c8181006b 0x1cfa035c0d505e6 0x16439a800f09b2 0xd2035c06b001f) (w 0xd6007807d01b2 0x8a41a685790911 0x17ac125829d0056 0x364074847d006a))) (q (q (w 0x2ec448800f00fa 0x354179806b017e 0x8a408e82bc801f 0x60402980a101f2) (w 0x7140d980108057 0x1ae26b8524806b 0x1faa03ec3d70221 0x17443f040a18522)) (q (w 0x2fe17783710b86 0xbbc16f80db076d 0x36e06d82e281d3 0x3ae2e183a10939) (w 0x3d60dc8499076d 0x3de0bb81c70629 0x46e26d809b0e49 0x221a08ec5030a29)))) (q (q (q (w 0x46c30b4141818e 0x1c6c26c87248303 0xc2a0c0c8f50302 0x136c392422983ae) (w 0x1f7c08d86f2856b 0x170208dc9610e22 0xb4617582d10282 0x1c8216ec43913a9)) (q (w 0xc0638d82df888a 0x1134360411b8236 0x3e404989be8613 0x2ec07b81770212) (w 0xbcc2c283a7067e 0x5dc23340938322 0xe9c19f80bb01ee 0x1b041798093028e))) (q (q (w 0x1ec221811b0562 0x24e37980cd0d82 0x13444df829d099d 0x88c44340f780b2) (w 0x130c28c847b0792 0x2124120857301e6 0x3dc3958351106e 0xa9426c871b00b2)) (q (w 0x153c38b807b0236 0x111438d40f78e2a 0x1ca407b872508da 0x334360807b0126) (w 0x111403d40938de6 0x5a440c804081ef 0x1bcc179809309a2 0x6c0e188868237))))) (q (q (q (q (w 0xbcc02080530d2a 0x46c39286f30126 0x1c942da88868037 0x1bcc00d81dd0236) (w 0x9541c9401b92c2 0x75c106404184ba 0x24e114872a80a7 0x1c6a08dc4db0035)) (q (w 0x6c106c4dd1412 0x25200dc11b0e4a 0x211c471827d033e 0x19e430786210c06) (w 0x1c7a04ac2a50cda 0x46e1e3812513fe 0x3f20cfc5890575 0xc0207ec01b09a2))) (q (q (w 0x3f4392850b10f2 0x3f600d819f0e3e 0x136c26884fb0de5 0x834379419f8036) (w 0x114c22586c0841b 0x2582120c01b0016 0x67c392820d0016 0x78407a419f8036)) (q (w 0xbbc36082090896 0x6c1c6800b112a 0x784106889683c3 0x19e430187fd033a) (w 0x67e0cf87150fda 0x786379820d0569 0x6e40b681c70a7d 0x8360dc83aa8413)))) (q (q (q (w 0x2c36084ed0896 0x95600d838d112a 0x10a412a84d50e35 0x6c0cf81e105de) (w 0x6c0058308833f 0x95426e86f284ab 0x1bca12ec71b04ab 0x49438f42b5856a)) (q (w 0x4962d683c708de 0xad215dc1830a7d 0x1ca40a3825d024a 0x36c1db42b5833e) (w 0xad4005889505de 0xe340cf8729028e 0x5a405f40db8036 0x2fc0758240817f))) (q (q (w 0x36c12e81e10036 0x10b437940db81fa 0xba430282d10d82 0x3ae00d80db0e22) (w 0x170c1b9849d017d 0x1c6c07583a103c2 0x22ca05fc01b04aa 0x22c39082e301b2)) (q (w 0x36c388801b05d2 0x6540a040eb817e 0x1c4400d88e7058e 0x9c44340fd81b6) (w 0x79c07a41418406 0x31c36088870896 0x2fc17481df0182 0x6c06d871101d6))))))))) (q (q (q (q (q (q (q (q (w 0x110c0a086c081d7 0x6541618721088e 0x6c17480fd01d6 0x2fc11780db0e22) (w 0x6e00d80db0e22 0xecc1d881710115 0x12d439240bf8372 0x3ae23c834c81b7)) (q (w 0x9ba07ec2af1311 0x110c39041418392 0x1c440c087ae833f 0x6c4ca87128303) (w 0xe540a9853e83c3 0x1c4c1a582df0e36 0x67c0c8817d0036 0x1c6c0e986f283cf))) (q (q (w 0x135426b86c10e4a 0x1a3c01481cb09a2 0xd2c0f387290e32 0x22920e9c01b0e26) (w 0x10f2117c0c105f2 0x71c120c4d100ae 0x112c2f786e1018a 0xe540a9822f0d82)) (q (w 0x1bcc0e987110696 0x74e00d871309b6 0x74e0e984d90e35 0x109416a86530ad1) (w 0x4b433686791006 0xd2c15582590ab2 0x1c6a096c08d0a9e 0x43406d84d5078e)))) (q (q (q (w 0x74c392812d09da 0x7840f38729072a 0x1c4c1a587190d1e 0xff408040db8036) (w 0x4d405383dd08a2 0x418385590ab6 0x186c404860f0a9e 0xaac30c880305ae)) (q (w 0x161409240018696 0x1c9438d83630e56 0x212426884d50982 0x1c64000872905aa) (w 0x36c30c88030d1e 0x6c389834b0556 0x13940c98218814f 0xaac1b18137008e))) (q (q (w 0x1cac468809e8203 0x2124307838d0202 0xaac30c880305aa 0x36c00087290696) (w 0x1a3c38c801b0e26 0x67c250409f814e 0x67c0be40a791a2 0xd5416b40a7814e)) (q (w 0x4061a98a2081b7 0x1b0208dc11b0601 0xc2c038847b01e6 0x1cac26d81d70de6) (w 0x1c94053834906ae 0x49600d87130236 0x2522096c4db0805 0x198c2f486070962))))) (q (q (q (q (w 0x1bcc11787110aca 0x1b04096825104ea 0x17bc0a9808d02aa 0x110c0928393072a) (w 0x6c389811b0e4a 0x1c6c05387290d1e 0x1bca092c72105be 0x1fe438884db045e)) (q (w 0x1cac37786830c06 0x14fc1a681d708f2 0x17bc0a981130d82 0x11841238459072a) (w 0x46c39280a70e52 0xc2a089c01b0e26 0xd5c39581d709a2 0x49423081130692))) (q (q (w 0x46c39280a70e52 0xb7c38d801b0e26 0xd5c04941138dc2 0x24e00d87130692) (w 0x75c00a858d0a7d 0x16341a64015848e 0x1bbc32784790512 0x1ca412380150e56)) (q (w 0x75c29a4125814e 0x292c39584ed0a42 0x49422c88990abe 0x1bcc02c84c30126) (w 0x134426d82470d82 0x21244048443088e 0x44c30c861b0c42 0x29c39482df0e36)))) (q (q (q (w 0x24e390811b0e4a 0x24c04f81810e29 0x1b040eb84a4813f 0x24c0e38721088e) (w 0x24e0cf82df0e36 0x1994377843f0e41 0xa8c41b88031092 0x24c3958357013e)) (q (w 0x29c394811b0e4a 0x14fa049c01b0e26 0x6e4123839f0936 0x136426d871b0de6) (w 0x110c049871709a2 0xf1c03a409f8e42 0x44e26a847b0e36 0x6742768455056d))) (q (q (w 0xb7c38d886510f2 0x1c9400d87130546 0x29c394411b813e 0x47425a40a78236) (w 0x47643283008237 0x110c0ca81130a49 0x3fc0178721110e 0x11642ce855e8227)) (q (w 0xadc3f786730226 0xa8c1e3811d033a 0x29c395801b0e26 0x27c392401b8602) (w 0x134410d401b8036 0x1cac04987170e4a 0x6c3948301014e 0x27c1e3811a813f)))))) (q (q (q (q (q (w 0x6e180801b0e52 0x1b040c181bf000d 0x67c0dc8247019a 0x6c38880930e2e) (w 0x78c124401b8602 0x15f41bb834e8127 0x110c369409f8af6 0x3362218796814f)) (q (w 0x3b2089c16b02f5 0x254a08dc15902c6 0x240c4ef411d815e 0xee41bb85d0824b) (w 0xccc00d412d8766 0xdd414383b0826b 0x4b617d812d0bc6 0x14a429e82610af9))) (q (q (w 0x58e230891282b3 0x6a0b5c3190035 0x111c39d417b852a 0xaac1af80468303) (w 0x1cfc26c87348327 0x74e2c68006833f 0xe541cd83550815 0x13d443c873e83c3)) (q (w 0x282440341e389da 0x1d1422c8015802a 0x1b0c0f1804b0abe 0x79e39d84430302) (w 0x245c377815301d5 0x91c00a874506ae 0x120200ac1810d86 0x1e4079865b08f6)))) (q (q (q (w 0x231c10081310dea 0xd5c2a48573122e 0x19e431081c11006 0x71c37181810d86) (w 0x54102873909be 0x110c336884903c6 0x1cec39881e70d26 0xe4c1a485da8403)) (q (w 0x14842df853504e2 0x91c100874503ae 0x81439c86790c42 0x19b442481e3002a) (w 0x1cec39881e70886 0x10443ca8138802b 0x24a4200811f08ba 0x3ba0f1c39304f6))) (q (q (w 0x1ca00ac73b002a 0x6a039c179048e 0x6f452540ef8c4a 0x14920f3c43d0166) (w 0x6a100c1d103aa 0xa8c24241b5836a 0x152427a855c8433 0x144bf83068437)) (q (w 0x9262a482ab06be 0x9560ea81d10989 0x7443cb828f0345 0x136c3dd81d509ba) (w 0x966498801a8347 0x1b5a12aca0904a9 0x1cfa12ec0c1088e 0xa3c525427591b2))))) (q (q (q (q (w 0x74413a825d087a 0x26cc0fc81f703aa 0x136c12a82010f9e 0x260c3e641f78346) (w 0x7dc22184590322 0x95410087cf03f2 0x14fa0fbc1a309b6 0xfda0fcc4430372)) (q (w 0xe7c0fc8205051e 0x110c12381f70efe 0x136c0d182551366 0x1cb20d1c1d503a2) (w 0x91c0e941d5801e 0x7de286801a83a7 0x1a9423d87d900e9 0x7e6268802480eb))) (q (q (w 0x1b5c03a83c70d49 0x128a012c02503f2 0x5f42d6407582fa 0x8064ff83f683f3) (w 0x95614e824b0a71 0x59212ec42b0035 0x184c30786090cda 0x9d6127840282cb)) (q (w 0x2340b28305108e 0x153c0008395132a 0xe7a000c2ab0696 0xcf400d4165848e) (w 0xa1e053807484f7 0x6a144c44900e9 0x9436442958672 0x183c42489468557)))) (q (q (q (w 0x141c21342af9006 0xad635f85dd127e 0x2272161c1d10221 0x111c3dd42c78b1e) (w 0xb7e10287b285a3 0x6a0fcc19103f1 0xbdc23542e38a22 0xb640b784888603)) (q (w 0x91c0be81910a7e 0xbdc271801a860f 0x60436143098306 0xc6622287be8617) (w 0x6a121c2430035 0xc5c302421d843a 0xcae195801a8667 0x6a19bc3370035))) (q (q (w 0xcc400d4325864a 0xa4e149801a8663 0x6a148c2910035 0x6cc00d41c5838a) (w 0x6b60d6801a8367 0x6a0ddc1bb0035 0x144c00d431f863e 0xcf6280801a8673)) (q (w 0xd0a19fc22d0689 0x91400d4343845a 0x196032801a848b 0xa82113c22d044d) (w 0x8b40e642a1845a 0xa36146801a839b 0x6a10fc21f0035 0x8b428b406380c6))))))) (q (q (q (q (q (q (w 0xa16142801a868b 0x6a11cc2390035 0x8f400d423f847e 0x186030801a847b) (w 0x6a181c22d0605 0x14ac00d43479096 0xa0e141801a8697 0x6a1a7c8fd0035)) (q (w 0x12a400d439d92c6 0xe001801a873f 0x6a1d0c8ad0035 0x7c400d4087810e) (w 0x1c6116807083e3 0x6a1d3c22d0b95 0x16c400d43b3916e 0xf4640e801a878f))) (q (q (w 0x6a1c5c38b0035 0x132400d436b86d6 0xc4e189801a87bb 0x6a018c0310035) (w 0x19bc00d4037806e 0x286050801a8803 0x6a015c22d0055 0xd400d422d8532)) (q (w 0xc418980108037 0x99413082428063 0xb340e28010806b 0xc7c01841f183e2) (w 0x90e060893e8063 0x31e06381c50599 0xa5406383470021 0x98610283f6818f)))) (q (q (q (w 0x36a132c215079d 0x61431f40db81a2 0x1464161429986d2 0x100c133827e868f) (w 0x99e1aa83530546 0x10d21a9c215148d 0x25b43db413b8276 0x102e0d88010879f)) (q (w 0xeaa15dc1b90575 0xd2407a440d8522 0x152428c81c90ae6 0x10a606081f0884f) (w 0x1006200836b0bad 0x1282100c1970401 0x113c23b442b8b0a 0x12c2a485730dde))) (q (q (w 0x127c149824488a3 0xf3210fc16b043e 0x2fa122c4b5032e 0x1fb2149c1b90532) (w 0x64a14cc7fd0962 0x134401e41938426 0xf3606080c68427 0x14fa0b6c16d01a5)) (q (w 0x10c4387445382ca 0x34a233c4f108ab 0x11143d0446b818a 0x10c4387875d00f6) (w 0x120e0e380d288fb 0x1c3c23e846d0eb9 0x2ec452446d8862 0x1f3c02880d302ee))))) (q (q (q (q (w 0x1d74179847d08da 0x1d143ea84310e1e 0x106a236c66108ce 0x133c29f82d9097a) (w 0x239402c8191048e 0xbcc26c84d10f42 0x11b4218870f0eba 0x11b223ec7cf0cc2)) (q (w 0x11b4472847d00ce 0x11b626c87a080cf 0x1d7403d844300cd 0x19e33084310e1e) (w 0x34a0fcc64503f1 0x10143db44318006 0x16342e68396880b 0x101416c82bd0286))) (q (q (w 0x16412384c302c2 0x1f3c26884d90f42 0x7e632288e503f2 0x3c21a9c353079d) (w 0x16fc2e6814d0876 0x91c2618007057a 0xe5e322843300b2 0xd4a1e7c1b1114d)) (q (w 0xf3c27b816f0b9a 0x1f3c2c6816f0b9a 0xe5c0bb80d300a2 0x119c3a281f90faa) (w 0x102c1a943cf8c8a 0x1443e783cf009a 0x5dc0b780d30b9a 0x7e43ea8645072e)))) (q (q (q (w 0x121a1a9c4670e8a 0x71c1ce81a909ea 0x134401487730176 0x6e42618785077e) (w 0x5dc3c886b900b2 0x1f541a9805101a6 0x19c233874503f2 0x10ca014c46d0c8a)) (q (w 0x115401487cf13ce 0xcc406940298cc2 0x44c019803480a3 0x30c03183b3087a) (w 0xc19280ef0022 0x2ec0694003838e 0x1164230843d0067 0x1bfc40b874c806b))) (q (q (w 0x3be02685f480cf 0x34a089c14b01b9 0x23c4250414b82ee 0x1bfc12384d102c2) (w 0x78a0b0c17d09b2 0x7041ca85ef02aa 0x181c40188090c32 0x1bbc029802882fb)) (q (w 0x78c138866d1092 0x7e612381c10726 0x1bd422c80c103cd 0x1bbc51f81270052) (w 0x186c42487e91012 0x111c35f81f90c32 0x1bf4382843f01a2 0x136437f84d10d16)))))) (q (q (q (q (q (w 0x79e26c86fe81a3 0x5540eb80d3094a 0x21d40f184590052 0x1afc34586fd024e) (w 0x14a093c3950382 0x137c1a24053848e 0xd3432e84090902 0x146423c811f0a72)) (q (w 0x15242b986ef0262 0x1bfc12380530052 0x200c42484d909a2 0x23413881270cda) (w 0x7041ca839302a6 0x49e38684ab0d16 0xb5416b81d101a1 0x200c40485590a86))) (q (q (w 0x34627a86190c36 0x125c20a83210de9 0x56c02982fd0052 0xe4c093827101be) (w 0x1a2c37e80d1072a 0x136437f84d1071a 0xa2068c70d0dee 0x49e1a483570452)) (q (w 0x1bdc093816101a1 0xfe446e40d189a2 0xa9c154801f034e 0xfc0d4826d057e) (w 0x13c1f2401f8d16 0x264417081cd0bee 0x42093c0c105da 0x6dc1f28223009e)))) (q (q (q (w 0x1bd4136801f077e 0x1c1422386bf024e 0x19b433c88490c06 0x91c25588750a92) (w 0x134406884d90dfe 0xaf200fc1610e1a 0xd2444f83450812 0x75c1cd839302a6)) (q (w 0x9c451286790c42 0xab41ed80530df2 0x1c3400f802903ae 0x1bfc12380d102c2) (w 0x7e25584d909a2 0x146a027c6171321 0x7c38440d18116 0x11140e386ff01fe))) (q (q (w 0x31437d87050886 0x31606989ab065a 0x304000804f0ded 0x1a2c37e84470d7e) (w 0x31408585550686 0x13e38282ff071a 0x10aa07fc56f060d 0x292c07f802909fe)) (q (w 0x1bfc35f80c1087a 0x6443828445088e 0x13e00c804f0e1a 0x3fe37f84450e09) (w 0x1c22098c4d90e11 0x1be418f801f0136 0x13e00c80ff009e 0x21a407c807300a9))))) (q (q (q (q (w 0x1bec35f82f50182 0x110c37d85890dd6 0x41c02ac705009e 0x1c2202ac0550442) (w 0x1ce07f809b09a2 0xf94070836f048d 0x7342fb8027087a 0x212417085d703be)) (q (w 0x42c38488750cda 0x1c342a7832b018a 0x1bec18b86f9065e 0x3fc02a8029009e) (w 0x283c1f040c580e6 0x59400340e18602 0x1c1422181b9048e 0xd7c42486ef08f2))) (q (q (w 0x31443a86f70cda 0xcac03980e10e12 0xc5c37c832f0e1a 0x154014804f0df6) (w 0x2194384407381fe 0xba416086f7092e 0x15401480ff00e6 0x1be4197870d0656)) (q (w 0x13e02786fb062e 0x1d0a02ac82b01a5 0x2212039c72d002a 0x148c1a040c58306) (w 0x134426b870881c3 0x26cc09886fe81f3 0x14f40f2820e81ff 0x41e12380f300b2)))) (q (q (q (w 0x1602098c1c90a6d 0x20da0b0c22b070a 0x152446d82a51092 0x37e06f86a4839b) (w 0x19c14d82fb0459 0x67430881150f36 0x1b3416782a3056e 0x25f41b58066822b)) (q (w 0x87a033c2cf0f36 0x67408a806703ee 0x1e6a033c2a3056e 0x12c14c84ed096e) (w 0x454157866c822b 0x1e1c35080670ec6 0xa8c15b819d0ff2 0x10fc260832680cf))) (q (q (w 0x4cc09b83631042 0x161af8005083a 0x143b1816b0525 0x33437f82fb0546) (w 0x17e4424860f1006 0x1606f86cd00ce 0x233c25b81b50c21 0x116427680051366)) (q (w 0x1fbc33988990096 0x1cd406f86cd00ce 0x12c2768244800b 0x135c41d87ef0ce6) (w 0x1cd4151803f0f36 0x22bc10b861080cf 0x1e6c02584ed0536 0x37c36682fb007e)))))))) (q (q (q (q (q (q (q (w 0xfc25c879a822b 0x19e430182b7033a 0x19c37f82a3022a 0x1e5a002c735000a) (w 0x19e26d84dd1416 0x21e412c89810f7d 0x13743cb87bb0c72 0x7a4008411589b6)) (q (w 0x1b441a6898b0b1a 0x15cc23c85190166 0x182440486810dde 0x2262099c5490c0e) (w 0x6d6341813788a2 0xa8c0fa88cd0cf2 0x4ca0efc7cd0f1a 0x110c03a87cd048e))) (q (q (w 0x4cc21f82da8267 0x188446380308267 0x1064377876d0d06 0x940ef88070266) (w 0x110c03a87cd085a 0x1e6c3ab88930346 0x136c26b84dd03e6 0x1cd2099c0670052)) (q (w 0x7d446383d104b2 0xd5c26e86830c42 0x233433c813683bf 0x1e1c39a82a303ea) (w 0x136c26e83571412 0x26c248413783be 0x77c2b98519026e 0xd5c09984d70a92)))) (q (q (q (w 0x1d43cf41378052 0x110c04d81df89ba 0xa8c46682588137 0x77c04d80750e86) (w 0xa42218357026e 0x9e204dc13300ce 0x26c3a68879078a 0x80204dc4dd0266)) (q (w 0x110c03a413389ae 0x11c4032840e826f 0x10441ad811e80cb 0x231c13e88f90ab2) (w 0x34c310880908ba 0x49c0d286830cfe 0xc4216802505da 0x15243c686af03e6))) (q (q (w 0x49a0d2c2470052 0x6c0f988df1082 0x10b401280c11322 0x110c12381a50eda) (w 0xa409b87cd0a92 0xfcc04a81b48037 0x2564e883510a92 0x13ac091823d0241)) (q (w 0xfdc0db84890292 0x1a1c3f6834d09da 0xfbc0e381770176 0x10b4012809501a6) (w 0xa43c686af13a2 0x8740a040bb848e 0xd342c681eb050a 0x11dc1a4857108f2))))) (q (q (q (q (w 0x226422e802508a2 0x1a0c21686d10ab2 0xc06983f30cf2 0xa42a4878d0d5e) (w 0x54c4f04003848e 0x11e43f7834d0c3a 0xff405b89d30ce2 0xe9c2ac889908ba)) (q (w 0xfcc33c86830da2 0x2de0f988630a92 0x4411181b71495 0x34c0e389a9124a) (w 0x50421686d68283 0x2ec3b68003016e 0xa43c686af048e 0xe221801b0e7e))) (q (q (w 0x1e6c00181370f99 0x136c033809b0266 0x2862001c4dd09ae 0x218c02e401b89b6) (w 0x19740df811f0e7e 0x15c421684810dae 0x19b433c88490b7a 0x14d444c884509da)) (q (w 0xfdc0bd84df036e 0x81423c812b0b7e 0x34c003846908b2 0x1abc0f982090a7e) (w 0x152412381650372 0x6c01480750f9a 0x1374001879b0efe 0x135c10084db09ae)))) (q (q (q (w 0x6e1e180648007 0x114a02ec98b0021 0x56404040658372 0x4a40694067844a) (w 0x2ee0a280f08137 0xa401e8589013d 0xb6c0608280813f 0xd242c886d7012e)) (q (w 0x28c4114844700ce 0x26cc2d1824700a6 0x20ec26b873f0346 0xc2b787ef0c12) (w 0xd2426b822880cf 0x9dc033861d0726 0x263a033ca190006 0x9ec06940af815e))) (q (q (w 0xa42c4812c823f 0x24ac50c81b88253 0x6e4062412b8536 0x1fac0ce8485018b) (w 0x4a415182fb0536 0x34c00587570e7e 0xa6c06241298256 0x4a43cd8449018b)) (q (w 0x4ae02084808253 0x1a425982b301cd 0x1a615182a7034e 0x6ac05880210045) (w 0x224042802380d2 0xd6c1ef81570736 0xfc4095857306b2 0x1a632b80ab07d2)))))) (q (q (q (q (q (w 0x15c424083eb0045 0xf7c2108089010a 0x37c029802906b6 0x1364424864d0896) (w 0x156433686730cee 0x195c31e84d10a86 0xe5430180ab0b66 0x18840ab839b04e2)) (q (w 0x152441788368047 0xa422582288113 0xd2426880230112 0x8e3108157072a) (w 0x1c2058c5451279 0x14c14885cd02c2 0x1c62aa821303ae 0xd6401180690111))) (q (q (w 0x212433b84d10ae6 0x19342d986210cda 0x2c405587b90ce6 0x1a62ac86790c06) (w 0x10424083f10045 0x1c432b802900d2 0x1bac05587b90162 0x19e426d86210c06)) (q (w 0x113406f86a70ab2 0x1d4a011c4d1088e 0x1da41a4837d0396 0x15242a780290452) (w 0x112c26884470046 0x6dc00d83f68047 0x34c1cd82710a72 0x180c15f895101ca)))) (q (q (q (w 0x91c27a84ed0c42 0x112c06f80230962 0x23ec014401b89a2 0x10612380530a72) (w 0x1041ad844f01ad 0xa42a4864f1132 0x1a0c38280710522 0x136c268801b0cf2)) (q (w 0x13d427984ef048e 0x111c06f802309da 0x111c3c4401b8896 0x75c014401b8036) (w 0x9440c780908047 0x234051801d025e 0x1fe42f486650cc6 0x180c306856d072a))) (q (q (w 0x8ca00ec3570c42 0xa8c33181010982 0x14e2a483570ae6 0x14c246817d075d) (w 0xff422884e1089e 0x12c2ad85730dde 0xd5c00e86790d06 0xa4411640538a92)) (q (w 0xafc4de82b680d3 0x24619280d280e3 0x173c16a82510235 0xec33386968147) (w 0xfd44ff40398072 0x17a440a821a8077 0x188432740ab8352 0x111c03a87be8163))))) (q (q (q (q (w 0xb4400d844b01af 0x39619c83f68037 0x95a00dc42f0035 0xbc40c440e789fe) (w 0x46e14e8a3c8203 0x832035c06b0005 0x7b4001412b8536 0x7e26d801e8007)) (q (w 0xa2096c3650a75 0x1624014412f8b0a 0x4de1be80288267 0xa201ec03d0051) (w 0x14a401441458a42 0x5661b9802882af 0xa20b0c36d0051 0xdd401441778706))) (q (q (w 0x6261bb802882fb 0xa20c7c3810051 0x6f401441a386fe 0x5e60bc8028834b) (w 0xa20d3c22b0051 0x15f401441b58b02 0x71e2bf8028837b 0xa20e5c57b0051)) (q (w 0x15bc24440298b06 0x78e2b7838883af 0x34a0f2c56f070d 0x11c40694105820a) (w 0x2e605c80d283d3 0x34a0f6c32d01a5 0xcec06941f5866a 0x7e618d80d283ef)))) (q (q (q (w 0x34a104c32901a5 0x5d4069420d88e6 0x5ce0b980d282eb 0x34a061c0c301a5) (w 0x184069406380c6 0x59e0b380d280c3 0x34a107c33701a5 0x48406941238246)) (q (w 0x486085833e81a7 0x62a109c10b06dd 0x42c2c3418b8216 0x8c01e85348217) (w 0x173433d8a4a842f 0x91c29f82d90286 0x86e26a803c8287 0x1f210fc1570379))) (q (q (w 0x8342b3407d834a 0x896241843c834b 0x4dc0de42298066 0x8ae1eb82d2826f) (w 0x1dfc01d81970ef1 0xf4088403b89b6 0x65e03a87828223 0x8b617d81750771)) (q (w 0x33603a82890199 0x6dc07381990165 0xfda119c46f07ee 0xc74119822701ce) (w 0x4d623782c7026a 0x158409a828b0261 0xb9c098c2c70b1e 0x4d428783ca826b))))))) (q (q (q (q (w 0x8ce1ec8010826b 0x4c409a89a500dd 0x152037c58f019a 0xf5a02ac21303da) (w 0x6540218055048e 0x1f6202ac53d00de 0xed41d8829705ee 0x8ac1fb41318a7a)) (q (w 0x4c40f68213048e 0x1bc02a81ef04d2 0x5640e340558a7a 0x92c0eb80068263) (w 0x4d60ac85c306e2 0x3d411d81570369 0x7be0dc8159076e 0x122a109c409140d))) (q (q (w 0x72c0de8235029e 0x81c01786688477 0x10ec2614207809a 0x216211ec059114a) (w 0x202122c2470372 0x14720bec18902fa 0x130c115418989ce 0x88c1658011004e)) (q (w 0x6241748439086e 0xb4c28e42518a3a 0x156293805484af 0x130c02dc1bf00b5) (w 0x1544d7800d086e 0x91c0b28245000e 0x102412b80b307ae 0x3612881b90312)))) (q (w 0x26bc003805b07c5 0xfda02ac1b9048e 0x267c02a405b867a 0x14f4145849908f6) (w 0x3412282470372 0x10dc26140558312 0x2cc12f82a1012e 0x4bc2470a7a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,309504959495711182305943158790),(1,13288390697),(2,60453412234661670926483511),(3,1153043564357484640),(4,520003631430057976609522833652068470923270),(5,106115154387097),(6,8744752092570995966048),(7,824257699197952052),(8,1327236),(9,208915598639155),(10,7084360440960562659373),(11,900820542130692199),(12,11275083816),(13,4362510361),(14,130870905743551643613831174),(15,756660269178429485),(16,169329421623301),(17,17248010336),(18,83571407069208),(20,130856783429758),(21,5192811897208252064104201560260653),(22,125357748953229),(24,12550840364),(25,10268876828),(26,882789647993544797),(27,9445602263284059414572),(28,170436516552711),(29,105559961894953),(30,16040050790),(31,4686036000204541804589),(32,945857524053771611386950713438),(33,15973531750),(34,3732359554131425541893112035852324),(35,11585127269531094761514),(36,4686035995256739479588),(37,208915733127276),(39,103915996905512),(40,106115556016156),(41,314474552599995635041223221254),(42,8744752096969848430688),(43,110514140422246),(45,15906471980),(46,120959769264281),(48,79724055724060),(49,77524495597596),(50,990902431892947040),(51,8412165693312111845417),(52,828755250437464108),(53,1359913),(54,837725059920863261),(55,16980123750),(56,762591013431334907513814433796),(57,9298023804345707298861),(58,2072672),(59,1153027620096893081),(60,1823983139865886726),(61,100616656592982),(62,1058455874735947878),(64,11678236816),(65,1153042464644530272),(67,6789163018732612861996),(68,4686036000207561728050),(69,12953460894),(72,103916398542876),(73,60755643671577320943198310),(74,21104029981893953472593097949635125254),(75,5192886184794095459150735732375597),(77,8117414157133011845148),(78,106115020169364),(79,106111328632929),(80,7416419872882415575084),(81,7951472116774661223595516512051233),(83,10201341976),(85,38388006913697047275544621),(86,2576175532481312576006844515188742),(87,11363433064927097757721),(88,11843746540809572294718),(90,163418362088262686699541282820),(91,20828717782350227421523591340503326362234693853190),(92,99516071190556),(93,6715335503993076088968),(94,7121289988698977542277),(95,869299194305118304),(97,10000310300),(98,869298093518168160),(99,139100368830508),(100,16980345020),(102,2072776),(103,3210012722242485723161),(104,7121298997546761527392),(105,8117288053044910587932),(106,100616656592993),(107,8322285593),(109,11437373174605322534943),(110,12215107735),(111,1638425),(112,129758144225455),(113,106115020169369),(114,15906717740),(115,139103992889446),(116,633883637795498110115835592856),(117,990906277969002591),(118,1765436344710070278),(119,896309245452165257),(121,905332388095271008),(122,7121298997547969658976),(123,100616656592969),(124,15302197351),(126,1396146123604926483),(127,15302459560),(128,869295344537821337),(130,102815008776220),(131,633886055425744881442913828960),(132,14966800539),(133,7084401006900702191645),(134,309517956813362631720034557958),(136,108862792253542),(137,12819284119),(138,572004436038574121),(141,1153051260469190801),(142,11363649242107526488089),(143,16978903068),(144,9298010295745848385565),(145,8117414157133414563868),(146,11364221272378262659097),(147,4259752705001986023790911939553883704856985645),(148,564558995521716323778399543396),(149,1062960025931423840),(150,14094708658021262041135),(151,17249050750),(152,1153043563351040126),(153,17248559230),(154,9445602265483015618656),(155,1153052359041409150),(156,1837526928123854914),(157,12913288357382577635351),(158,14093884496543493054526),(160,7416415360482533965852),(161,77379997202929637670592608),(162,16040943742),(163,2105597),(165,88520954478620),(168,11208532100),(171,16040452222),(172,106115691372670),(176,106115691405438),(177,106390084249006641032732701),(178,905329638778912864),(179,88521357598748),(180,100616656707686),(181,106115557187628),(182,106113677393948),(183,88521357598816),(184,106113677910112),(185,88520954880028),(186,106113677860892),(187,105015642808446),(188,141300197212256),(189,12953460780),(190,106115691053182),(192,12080021529),(193,106113677860960),(194,106113677795424),(195,16912449561),(197,7084274890715557535773),(198,38388006913682203868504096),(199,105015911112830),(200,16980353120),(201,1414224299761819703),(203,105561438552128),(205,1153052359980875921),(207,125357748813876),(209,105015911243902),(210,140754468438044),(211,122606217838688),(214,92919806844972),(215,869294245227552870),(217,99516876611628),(218,1153052361390276734),(219,16040943718),(220,17248559200),(221,92919806599212),(222,140753461821566),(224,1441187618577834029),(226,99516876365868),(227,140752388079742),(228,16040452198),(229,140753462083710),(230,38388006913698147458310197),(231,4612140932570844381229),(233,9445732875369163464800),(234,810740851927334964),(235,14966571135),(236,100616522457190),(237,3137845),(239,109959485063209),(240,517282369375181913734801562681486497546246),(241,7084410014099555205247),(242,1157563655585259617),(243,109962437894184),(244,14832738332),(245,100617059360870),(246,106115557138460),(247,66800272805683662351745120),(248,103366240927788),(250,139101174472732),(251,139100905971740),(252,106115557187612),(254,99517144965268),(255,53171270007002193249724695823788646406),(256,1876070),(257,7121271958905895845984),(258,14832738400),(259,3732414030445179046652464711540869),(260,139100906020892),(262,16980353052),(263,103915995889692),(264,905329640255856742),(265,15906676957),(266,14027432032),(267,1062963869725278304),(268,38388006895662307666591773),(269,16040050761),(270,102816082649132),(271,140750240473214),(272,13423149159),(273,130854165962854),(274,107762072420380),(275,837765199679471661),(276,107762407964700),(277,15772221542),(278,77378373745322217379667996),(279,905323042246492313),(280,1720444885033402430),(281,108863933153382),(282,122610379268192),(284,97318255829036),(285,9445804943957981904992),(286,66800567953581144049655904),(287,103915728248876),(288,990902430282711141),(289,99516675170328),(290,1071967225186164832),(291,14027399264),(292,4686035977114931642390),(293,14026940512),(298,1071986465028841568),(301,824258248953856148),(302,1153052360249057324),(304,15705284704),(305,100067035119783),(306,140751246983264),(307,1393934065102628254362415282727498128373710854),(310,4686036000205548462125),(313,1769972933713297474),(314,14810964797434470053576710),(319,517249968874817763061610332816706338160646),(321,106114751643692),(322,11879702572),(323,16979787800),(326,106114751733804),(327,15771943014),(328,11879653420),(330,139100905971756),(341,105563317854232),(346,9334921795541118812184),(348,141302076940384),(349,990902431893364832),(350,1153042464845856864),(353,130855172096039),(360,15301640217),(364,1153043565163184224),(366,139100838600748),(367,1135035763789889632),(369,16980074540),(378,833265441161150488),(385,564556275143456271283753353261),(388,869294244153262124),(389,12080840756),(393,103366643703852),(394,1153043565162791008),(396,16912449609),(405,106115557138476),(409,869297544769216665),(412,15906480172),(414,15906725932),(418,9298226494919463764013),(419,108859101069351),(421,11879563308),(422,999920077515260000),(423,9445602261634590703660),(430,129205905178726),(432,12886147136),(436,106115691405456),(453,129205166456876),(456,3547421),(460,102265856499770),(463,15905816620),(464,905323042246434860),(465,9445723872019474071648),(466,7416419872882147139734),(468,846776247090618516),(469,1153051260469248096),(471,32040076413534073833144348),(477,1603406818917769252),(480,7121271958906030162016),(483,1153052362329628716),(485,16040689766),(486,139100368871468),(491,1638599),(494,6494015111902113087532),(499,53171270007002193249724695823788670982),(502,7708078258234492957876059268947974),(505,1072094459851175063384188231686),(507,1917132),(512,842272647462830124),(513,14811038588914364519153670),(515,15906676860),(518,9445795925763610640428),(519,8707854107422362206348),(521,990902429812981908),(523,101167352037535),(525,122607426191521),(526,1396185707433091110),(529,6789226070776260657254),(530,130870721438240493372104710),(531,7748472262271176504647596362219616),(532,103366240968748),(536,102815276302364),(538,12913288357382577635358),(553,9445723868171183374432),(555,15237560095721850101786),(558,208915598630941),(562,869294244623491222),(565,12147925020),(570,1062963873081319526),(571,33551713334925124348428332),(573,1630311),(575,6862909456582752501896),(577,14831845404),(579,37782916814578032423903268),(581,1153052360450580638),(585,58493130969887786238063657035741003806),(588,106114550341728),(589,1153043014601941161),(598,129204898570342),(604,1876132),(606,828758550046113894),(609,110514073043040),(613,855784546662424678),(614,130853226438758),(615,6752301057431114416230),(628,1396207697866973237),(637,869297544702009446),(644,1071986466639650912),(653,7121298997547969486944),(654,15906717917),(662,855784545856987280),(664,1153052362329890912),(671,1153042464376094816),(672,941358437811839072),(675,237502699683890),(677,208915598762085),(689,14811038588914364720594950),(692,14810964783923121415651334),(710,95668317397088),(713,130854166012006),(717,12148088985),(720,12885696576),(721,1157550457016320096),(731,3514711),(734,3547437),(735,140752321118384),(742,11879653534),(744,106114751733918),(745,3350811),(747,12148031637),(750,1139516820744904867),(751,17181941980),(753,106114550341785),(756,169328482099236),(759,1441187619047448601),(762,13355991172),(763,13221798050),(769,3547445),(774,3547447),(775,3383611),(778,3547451),(779,99516875636776),(784,3547457),(787,855785096552505513),(789,101167217844377),(791,125355198283876),(801,855784545856987238),(803,3514721),(804,105564391383104),(806,3449189),(807,15938923725173092753470),(817,1396149973036736550),(821,1711437685778554909),(844,1711436584387567645),(850,1638552),(856,125357211844672),(872,208922041376893),(885,11274616857),(887,1720444885033271358),(897,106115490029721),(924,128656552132660),(933,1860088912900251715),(936,115460828326234054130933825),(956,128656552230976),(981,16980484196),(985,138554170245244),(1003,99517145063468),(1004,1245281),(1006,13422567510),(1007,100617462030489),(1012,3416373),(1013,7416419876731041906841),(1014,208915598770235),(1015,3449141),(1016,1153060608667033781),(1020,169328482099220),(1022,169328750534692),(1023,3481957),(1025,3383607),(1026,2398355982999265476630),(1027,125356406538292),(1029,4612122903329330618397),(1031,4686035998006323896349),(1033,169328750534676),(1040,1720444882952609847),(1041,1387164214124494893),(1051,15200689142615601750066),(1059,96725650673923516201844767),(1060,3383679),(1062,4612172460517820334109),(1063,1445689568937787414),(1070,833265447134036008),(1071,828761847507370120),(1073,1026913077574344741),(1079,12080390196),(1082,1711437685778587693),(1083,8412440461270913384512),(1087,11275534376),(1088,689132115975217175),(1092,138549740404837),(1100,208915733127260),(1106,7416419872882147139732),(1114,869297544769233046),(1116,828759099802149000),(1125,1819515279467397166),(1128,16980484140),(1131,169878909075504),(1140,1441205211435089949),(1142,139104127287360),(1156,11437553318590417379350),(1157,1441205211435032607),(1163,4686036004053637849120),(1164,210565000568940),(1169,208915598680155),(1179,7416460409127688241305),(1185,828749752879448200),(1197,6789221567176767643793),(1209,103366375415961),(1210,1153060605445701684),(1214,15302459495),(1218,11437553318590417379366),(1221,120959769190533),(1222,846777347407552660),(1224,824258248618221716),(1228,1441221704109482016),(1241,15302459433),(1244,14765555733),(1257,7748194942241065255946335701008450),(1262,1139531664890232896),(1264,1441187617906696224),(1270,1720444882952659003),(1283,15906676940),(1284,1876169),(1286,837769594772398143),(1292,15301640289),(1295,170428463505415),(1297,7748432628240355637306558062886978),(1300,12214607926),(1303,16912449633),(1304,15301525545),(1308,102266795630643),(1311,1387164214258737197),(1314,1387138925356883993),(1316,12885426201),(1317,15705120965),(1319,1387164214527172653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2469158 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2ce011823b0e09 0x8c11d84450dfd 0x1d4204834509ce 0x10241a284e70166) (w 0x26cc204805b00ea 0x5dc0de405b8426 0x1d5c033877e8167 0x62600f86fa80cf)) (q (w 0x6fe011823b0e12 0xcf402d8023012d 0xcf40df84d703e6 0x5f40d381b4812f) (w 0x14f404b829f0116 0x16c12380230a3a 0x8c2df40978426 0x25c297805b048e))) (q (q (w 0x11e422b89d280b7 0x137c003810f00be 0x126411b83bb057e 0xa2c07c8863068a) (w 0x126c403827102f6 0x1d40dc80550b7e 0x180c33688490812 0x19cc32686790b7a)) (q (w 0x13b422c85490aae 0x2824123848300b6 0xee01d86fa80bf 0x136c357878d07e5) (w 0x1c2400f833c812f 0xec04b810f87ee 0x19c09382aa8077 0xfdc3dd833d088e)))) (q (q (q (w 0x43c37d409789b6 0x152401d8807012e 0x163204bca09048e 0x16417c822f097a) (w 0x111c48b8752821f 0x14c3ab415b82b6 0xefc01c826d0f1a 0x16408784c300e6)) (q (w 0xcf4256815b0556 0x2824276807507ee 0x2ac0878014836b 0x12b422387490556) (w 0x1de43bf877b067a 0x200c33c8097036a 0x15242ab866d1092 0x3ca04bca0909da))) (q (q (w 0xb4415540ab88f6 0x25c26880f90156 0x11642048a0900be 0x25f202fc48300b6) (w 0x13643dd4097940e 0x166c00a40ab888a 0x1e1c350874d003a 0xcf425680ab0eee)) (q (w 0x19e4155821307ee 0x155c02f809701be 0x16c27684590a92 0x143a641b58812) (w 0xfdc25680ab000b 0x25c0da800d140e 0x36204805b00be 0x341fb84fd01fd))))) (q (q (q (q (w 0x1e7a006c40900be 0x92c015405f89b2 0x146c09083690057 0x101c02f87cc812f) (w 0x1f3207fc075001a 0x1c3420381b589b6 0x1ecc27380ff048a 0x6fe00680750812)) (q (w 0xe52109c1870db5 0x200c30e89091102 0xd5c51f85f90fde 0x43c25687430eb6) (w 0x10ec268805900ea 0x10243d9805907ca 0x1e0c26d870d048e 0xe7c20387cd037e))) (q (q (w 0x3fc006807500b6 0x3fc0c382aa81ff 0x1d402d800d037e 0x14dc15c853880b7) (w 0x111c15540ff80b6 0x13643cf87bf021e 0x186c3f48a3f0e86 0xd5c07f82710726)) (q (w 0x1ecc0db84ad0eb6 0x7c1c68075040a 0x136c284870c830f 0x6dc02d81870f06) (w 0x61e03a82050f66 0x98c0cc8137044d 0x6f403e84eb01c2 0x61c011823b0a62)))) (q (q (q (w 0x1d410287b3036e 0x1d4444407d80b6 0x22c0eb81ee81c3 0x1d450481b4826f) (w 0xa4407f418783be 0x1c3426881b700fa 0x64410287b3030e 0x28bc087821281ff)) (q (w 0x136c26c870d0f3e 0x7c2087c7cd09a2 0x1c120c3c46b041e 0x45603a8443022a) (w 0x263437b84db0ead 0x1d4208ac1150182 0x278430c884909b6 0xc8c0fb804f02be))) (q (q (w 0x4561e68075022a 0x454012c44b0049 0x4560878075021e 0xaaa0ccc46b0591) (w 0x1d41c6844b0b36 0x6fe50c8074836b 0x43e08781b50229 0x456424813d0f75)) (q (w 0x4f63a684d90ead 0x1d20dac4450f75 0x64c3a941df91d2 0x183c22180e70ed2) (w 0x57c1ca861909a2 0x2834237820d07ee 0xa94527800881cf 0x1da439d87fd1026)))))) (q (q (q (q (q (w 0x21243a587e9143e 0x186430d88030c1e 0x110c506815f072a 0x2401982408013) (w 0x2606a8a2901ce 0x24073c4db0031 0x322004c10f1432 0x39a064c20d0412)) (q (w 0x7be221819380f6 0x186c3f48a3f05c5 0x7bc3a9835711d2 0x286443780c90886) (w 0x1d4012810f0012 0x20143ad4009819a 0xd342998153099e 0x1b6c23c843f05b2))) (q (q (w 0x9d2064c05b0036 0x211c4118047011a 0x180c30a89990726 0xa942a983510c42) (w 0x9c446b82b6808f 0x14642a38539095e 0x1a0c4f685730192 0x1efc2218247008e)) (q (w 0x1364386879f00b2 0x154c15284db09a2 0x6c36d86b706a2 0xdec29640cd8e86) (w 0x242412a85cd0eb6 0x146421f80c90a72 0x6c36d85730aea 0x82c274875a83e3)))) (q (q (q (w 0xadc148819d099e 0x1fa40f885431046 0x1b6c30c861b1006 0x232c2bb41f18036) (w 0xb5c096843f00f2 0x11e4220407981b6 0x3fc078834d0196 0x1fa42db87f90152)) (q (w 0x154403c86070c16 0x32429c40798546 0x1e42b985750a32 0x9c404684cf0eb6) (w 0x7c41ca839302a6 0x110c12380f307aa 0x16406687710d6e 0x1b6c26c879f0f7e))) (q (q (w 0x136c38684d10036 0x190c3ad40798e86 0x15a2064c34906ae 0xa8c06d8663147e) (w 0x9c404684cf0eb6 0x180c30683950726 0x32403c86830c42 0x1c343cf80590f7e)) (q (w 0x1adc26d84d109b2 0x1f343a1801b0db6 0x178a004c10f0012 0x87418640798126) (w 0x5640bc83b68127 0xf409981bc8193 0x36e01e81bc819b 0x372078c1450379))))) (q (q (q (q (w 0x1f7c117885f027e 0xb1207fc2f900b2 0x5f4066410f8172 0x742568746819b) (w 0x4b602387610df2 0x1db202ec48300b9 0x17405b80950716 0x26cc5188443048e)) (q (w 0x1d5c25682230e12 0x6dc357878d00a6 0x1b44075405d8012 0xe6433c868313da) (w 0x7ac1c5858d025a 0x256256828f003e 0x9b419e82910a71 0x91c02c84c3077e))) (q (q (w 0x41c586f881d7 0x3ac37e86f7003e 0x7e0db8247012a 0x110c11580eb0d16) (w 0x17426d8009036e 0xfc19e83c6812b 0x12b40f28a290546 0x6dc3538705003e)) (q (w 0x1e5c00d82ab0aaa 0x17426d84d9012a 0x7e004801b0556 0x1e0c22380eb0555) (w 0x1bec3bd844300ea 0x6dc26c84db0eee 0x20200fc01f0efe 0x184040403f84ba)))) (q (q (q (w 0x244082830e80bb 0x26c031862e812b 0x31e06387cc80c7 0x31c3e6829505b9) (w 0x24e0d18092818f 0x14f2075c18f0129 0x3e41238105807a 0x4b601181f31366)) (q (w 0x6f41fb818f007d 0xfe011803d0716 0x26440e281b30c5d 0xb4436b413f8182) (w 0x1db209fc13f02a7 0x19e43f641b38062 0x153c26b8425021a 0x6de3ab878d0d5e))) (q (q (w 0x31c384813f0366 0x77420b8086827f 0x1f5c175825b0bae 0x21c0008756810f) (w 0x7cc063878d0d5e 0xc6018876d027e 0x1b5a063c19500d5 0x8d429a413f8896)) (q (w 0x16c2d181450396 0x65650c820507ee 0x19c4d98247024d 0x21242cd870901f2) (w 0x6542a488990cda 0x28640c887cd02a6 0x49e018838d08b2 0x264421e80c70bed))))))) (q (q (q (q (q (q (w 0x3042cd870900ce 0x54c0938031071a 0x135c22989b28063 0x14f412580cc818f) (w 0x135c01e4127807a 0xa7c0cd89b28323 0x4cc26b8191019a 0x146a066c0310efe)) (q (w 0x1b5c0cac2f71432 0x334384829b05a2 0xaa0d9c0310efe 0x5f40bf834f1432) (w 0x334384829b0366 0xb4436b813305ee 0x1192015c0310efe 0xb4436b828b0bc6))) (q (q (w 0x26ca066c0310efe 0x2864066814d03a6 0xa2c14d87090116 0xc43bf82d10dae) (w 0xb4438186d68117 0x22c1d680310efe 0x1dfc0ca80310efe 0x22e16886d70062)) (q (w 0x662066c1150cd9 0x7b416886d705ee 0x1a6208ac0310efe 0xd240158549019a) (w 0x1db2015c1150116 0x1b5c17b802b0666 0xae018877f05a2 0x22c167811308c9)))) (q (q (q (w 0xb4436b802b0306 0x1d5a066c0310efe 0x6e404580cd026a 0xb4436b802b0306) (w 0x1fc2015c0310efe 0xc43bf858f0f56 0xa0a015c02b0f9a 0x18ba018c3b5012a)) (q (w 0x18404d80c30626 0x22c1b480308117 0x1dfc0b680510906 0xc5408481228063) (w 0x1440a984830066 0xc63bf816d0062 0x18e218809100c5 0xb3c045c1b70001))) (q (q (w 0x18c3b6878d0d5e 0x1b5c0a584830066 0xac39f80310036 0x34a04ac1bf0f9a) (w 0x204030809908fe 0x1860a7814b02ee 0xe541c988470ac5 0x9a4310861500d6)) (q (w 0x27b40f18683049a 0x53c04a875700c2 0xaf41c686af0692 0x153c152831508f2) (w 0x120c01980630eda 0xc400d86d70296 0x6fc3e6802b0e7e 0x25607883f680c3))))) (q (q (q (q (w 0x23412781fb0805 0xe4c15b8847060a 0x18843018615072a 0x2541a889ed0d06) (w 0x1db4152854f00c2 0xaf423c83ff00c6 0x120c0198229062a 0xc400d86d70296)) (q (w 0x1cfc0df87cd0d5e 0x6e43bf40318056 0x168c01840618062 0x2294222879a8063) (w 0x17d2031c07b05e6 0x1ac001898b03b2 0x18c38480f91366 0xcc01880530eae))) (q (q (w 0x6c36b814b0906 0x1f343c686af00c2 0x2864015873f037e 0x20404880928007) (w 0x1d5a018c17302ce 0x1f343c686af0116 0x5f40de4061837e 0xffc1fb824b028a)) (q (w 0x5e42418229057a 0x2ea035ca1902ea 0xb41e980d3009a 0x1c242d1853f0106) (w 0x52c241822900ce 0x286403580330006 0xa6c0bc8126809b 0x20e29f80de80d7)))) (q (q (q (w 0x1dfc0bc816d0906 0xac39f86d70036 0x13602686d70896 0x6e4045c459018d) (w 0x1c2443180670092 0x1d5c15181bf0f9a 0x1dfa024c02b0e7e 0x1f343c686af00a6)) (q (w 0x14e015873f037e 0xb412480fb01a5 0xf04452843d0196 0x7e43b680330906) (w 0x12402982fb0252 0xac0df87cd0006 0xe0a5804d0eae 0xb624181b90105))) (q (q (w 0x1b5c00d877f02da 0x2864015873f0006 0x6c06a86d68007 0x20e005813e809b) (w 0x1b5c4d980f90281 0xac39f877f0036 0x31a046c7090006 0x1c2404681b90906)) (q (w 0x26cc384408d9432 0x52c0198062812b 0x1cfc3bf801b0dae 0x18e04680030056) (w 0x5b4005802d0dad 0xb6046800300c6 0xc015804d0e7d 0x1dfa026c02d011a)))))) (q (q (q (q (q (w 0x234016804d0106 0xa1401f40038006 0x1843b680f9025a 0xb63bf870900ce) (w 0x163201fc1a703a5 0x14c400682bd0166 0x26cc07c8247007a 0x6c36b802d0b46)) (q (w 0x1cfc0df87cd0efe 0x392016c7090056 0x341d1404d867a 0x135c030c2470a62) (w 0x6fc3e680950322 0xb601681790e12 0x34409080d91169 0x1e6a031c2f100ee))) (q (q (w 0x50c2614067836a 0x20e2068059001a 0xf410b823b0285 0x3416c408d848e) (w 0x130c23d808c801b 0xb4033805901e6 0xac39f801b0dae 0x134095408d8b46)) (q (w 0x2343bf802d00ce 0x71c0d380dc809b 0x21dc1d2812102c2 0xac00182fb0252) (w 0x5e401681bf0f9a 0x19c026808d0efe 0x3dc36b404d82a6 0x19e015873f0036)))) (q (q (q (w 0x2c04cc0df0dad 0x6ec31740b38efe 0x189c24c40bb835a 0x4c2061c15905de) (w 0x30c06485d1034e 0x2343bf82ef02f2 0x16fa016c02d009a 0x5ec063804d848e)) (q (w 0x1c2404a808d8372 0x30e016875700a6 0x180c1e989b90ff1 0x20841348683040e) (w 0x85423c814f0102 0xedc15e83150496 0xe3443b82fb051a 0x5ac3b680ad08b2))) (q (q (w 0x1abc3c680530252 0x6fc3e6802d0186 0x6e43ab802b0e7e 0x2643ab802d00a6) (w 0xbec05d87ea815b 0x30c0568153051a 0x2b6016875700a6 0x12605680490059)) (q (w 0xa6c17d80970251 0x14c05681b90092 0x1d5c0158003005a 0x26404bc1bf0f9a) (w 0x2b611e82ba8133 0x19cc02584ed0255 0x1b5c52280bb8fde 0x14c0248099012e))))) (q (q (q (q (w 0xac39f80030eae 0x12601681bf0f9a 0x2cc04a879b00ce 0x11d2029c049012a) (w 0xd340b7858d0696 0x2dc23b857108f2 0x1b4422e824709da 0x19e4341804b1132)) (q (w 0x6c26b83f30dae 0xc3c686af0efe 0xb42a4802b0e7e 0x19e02981bf0f9a) (w 0x40443181d10089 0x4dc138817b01b2 0x21dc15d8007009a 0x6e41c6804905e2))) (q (q (w 0x1cfc384824700ce 0x19a022c0530056 0x2360298709011a 0x1fbc339808b1131) (w 0x11436b808d015e 0xc38480670372 0x6fc3e6802b0e7e 0x3641724045805a)) (q (w 0x11ec033c1690846 0x1b5c179805901e6 0xac39f877f0036 0x22e02280530092) (w 0x1cfc00180bb0249 0x1f3401680530056 0x22c00586d7037e 0x3a2001c049008a)))) (q (q (q (w 0x6e412280f504d6 0xbbc00183670536 0x14c022808b0016 0x87a001ca190092) (w 0x17404d402b8346 0x1b6a016c0eb0126 0x136c001404580ea 0xfe03f803e8093)) (q (w 0x16343cf82df0a7d 0x1d40a281570436 0xd2c29e40538046 0xf437f8247007e) (w 0x12401184d109b2 0x176024887f0006 0xc02e80490311 0x1fe01e83c680bb))) (q (q (w 0x1dea045c1690221 0x122a046c777088a 0x91c01e803f807e 0x23402e800309a2) (w 0x43a046c3610046 0x24e3eb82f9041e 0x256148839f0755 0x36123800d0755)) (q (w 0xfa04bc15501d9 0x5c045403f848e 0x106c29f408b87ae 0x414015823b0396) (w 0x10a04cc247007a 0x10e1eb84d1007a 0x8c02e80030106 0x8c04a805e8107)))))))) (q (q (q (q (q (q (q (w 0x20e02e80030106 0x784139815d012d 0x121c2a683fb075e 0x152c2af85590776) (w 0x1ffc0d484f50382 0x1fbc339861d0bfe 0x28fc2fc88030072 0x1e7a04ac2cf0006)) (q (w 0x1efc2228053007e 0x20c0398023012a 0x14e04682cf00ba 0x1d32041c59b00b9) (w 0x136401e803f0116 0x20c029802309a2 0x10a01fc05d0006 0x8c36384d10132))) (q (q (w 0x1740f980030002 0xfc36d86850d96 0x175c2094043811a 0xf429884cd00b6) (w 0x1cc01186a509a2 0x1741678043012a 0xfc36d8003011a 0x134401e85928087)) (q (w 0xfc02186c500a7 0xb6201fc00300ba 0x14c4245805b034e 0x13441238023007a) (w 0xfc001805d01be 0xfe00d81808047 0x79a011c0750045 0x5e4268803d00c2)))) (q (q (q (w 0x222401180030092 0xbec4ad40438006 0x1344035405b830a 0x8e01180430006) (w 0x112021c06d0e5d 0x1d6c3df80cf00b6 0x8e03a802280b7 0x83c214405d8b42)) (q (w 0x19cc01a855e80d7 0xadc24387ef077e 0xd60d484f50546 0x8c036c0e70005) (w 0x30430b82cc8107 0x112c011408b809e 0xb6018802c811b 0x17da018c0910066))) (q (q (w 0x11e40b140959172 0x2661c780a2812f 0xcc39780910059 0x246230855e805b) (w 0x74408880ef0415 0x26e01e84cd01fa 0x68404d87890169 0x17a4221819d0356)) (q (w 0x200c30180390ff2 0x26e167866d0cf2 0x116422180310ed1 0x26c3f6855f0063) (w 0x1ec51440a38522 0x28e05180af8886 0xf9c31d80990925 0x434018809984e6))))) (q (q (q (q (w 0xe448584430f12 0x1fbc40186470c3a 0x17a449185f90c02 0x13bc16782a30136) (w 0x13b429c841f09e6 0x2bc148803d0146 0xc626880a30962 0x1cbc0f4838b0e71)) (q (w 0x7543998001005a 0x7cc04980310d26 0x23c04b400189a2 0xd2413380298052) (w 0x1884323803911d2 0x19e433b87891006 0x213404884430cda 0xb6167803d03e6))) (q (q (w 0x242c49187890131 0x187433984430072 0x18043f788030c8e 0x14e42f4841f0bf2) (w 0x13b427784f30962 0xf416782a3005a 0xb6057846109a2 0xc634984010d35)) (q (w 0xd2412980290805 0x191c474890b0053 0x24433c86770c42 0x294081408f909a) (w 0x9fc0428119022e 0xe44474890b0736 0x202c0af84610c42 0xd5442740859246)))) (q (q (q (w 0x58c21a813b1216 0x174c31d80850c96 0x248c009813904e6 0xe6a009c4610886) (w 0x191c474890b0052 0x4c33c86770c42 0x14e420f84430f12 0x23c27684ef09e6)) (q (w 0xa440f9880b0062 0x1d32009c15f007a 0x4c0ea80870742 0x13441488001005a) (w 0x8c00180a709b2 0x8c517805d0106 0x134403f4001811a 0xc00088d1025e))) (q (q (w 0x152c0ff40018106 0x1874339845f08b6 0x1ca009c7ef039e 0x2e40fe400f801e) (w 0x28bc01a80ae8053 0x4014800f801e 0xb604180030046 0xa8c36586850025)) (q (w 0x4e00a801b147e 0x1cb200ac4d90d99 0x4c02986c50036 0xc622586da8027) (w 0xb6011802d0fb1 0xb4106812f0bbd 0x36c1a481de805b 0x17a43f784d10c3a)))))) (q (q (q (q (q (w 0xd605781a9025e 0x67a029c4d10005 0x63c2e680810336 0x14c01e80db0056) (w 0x401a89750216 0x4bc0118003005a 0x6c143402b8106 0x1d0a015c02b0616)) (q (w 0x3c00986db0036 0x20c01180030056 0x46c0c540018002 0x42cd8082801f) (w 0x20c07f80008027 0x1b32000c0230fb2 0xc00984d90896 0x602e80010046))) (q (q (w 0x8bc4a188ed001d 0x7cc42e80590182 0x5d401988a4801f 0x2f4008401385f6) (w 0xb60f687028057 0xce0fa858f12e9 0x22944a185d100f1 0x14c04f8022806b)) (q (w 0x16401a40018002 0x144146822c8047 0xf61958702806b 0x1dc03183670241) (w 0x16403340518372 0x242d0405d85e6 0x1bc51740638002 0x1e7a033c05300c6)))) (q (q (q (w 0xa6c17d81070632 0x1d43c1870d0372 0x4004805300ce 0x1de22582aa80cf) (w 0x1bc3df40798002 0x19c221807900ff 0x19402f406780a6 0x1d400080090f06)) (q (w 0x14c033800300fa 0x19e070800280cb 0x1a2a032c04900c9 0x110c514807100f6) (w 0x180c2f4826d0042 0x6a432683bb0cf2 0x21d4339844b09ea 0xaac010c0010006))) (q (q (w 0x1b32038c0010896 0x1afc36280798422 0x17a426880710042 0x112c0d486790c06) (w 0x194001887509b2 0x2a411240218002 0x6a413682bf077e 0x443a86790c06)) (q (w 0x19426d80210006 0xcc39840218006 0x8400080090e86 0x1c6010886e8067) (w 0x1cc0dc849b0575 0x67c403824700ba 0x155402ec00309a2 0x1c401980210616))))) (q (q (q (q (w 0xc0c01787ea8043 0x16414d82fb0046 0x136c037879f0e1a 0x18c00184d109b2) (w 0xc4268806e8047 0x4001802300ee 0x1dc03c86be8047 0x112c2688a2903de)) (q (w 0x180c2f4844909b6 0x6a4000866b0cf2 0x21bc01080230006 0xd2402d83688047) (w 0xbec03a81210a36 0x19c00580c50536 0x400481970042 0x98421e402f8046))) (q (q (w 0x9b415f83bf0152 0x21d433c86030352 0x400184d1003e 0x146c2a0853c8063) (w 0xa6c17d8121084e 0x6e402886f7018a 0x212430185e90062 0x21d426d866d0cf2)) (q (w 0x4017855509a2 0x8400181a90046 0x8c06b8044805f 0x13ec3624033805e) (w 0x1ff408e80430d7e 0x180c2f480310352 0x134443a84db0cf2 0x40d4802f0066)))) (q (q (q (w 0x8601180210006 0x84185807500b9 0x8344ee40218046 0x24010878303ee) (w 0x163c0d240238002 0x840118a2f03da 0xbe26d804e8047 0xc017802900ed)) (q (w 0x123c37740298002 0x1bdc424818d06ae 0x168443a84db0cda 0x4001898d0752) (w 0x403b802908d6 0x29a011c0230042 0x112c0108023005a 0x3c26c87768047))) (q (q (w 0xc3c182ab028e 0x400480210046 0xa631586da801f 0xcbc2ee802b0569) (w 0xbd4007802903e6 0x84000800903e6 0x400486b0801f 0x25cc37b400f801e)) (q (w 0x1fa014c6bf009e 0x112c007844300a6 0xc4078648801f 0x136c014402b8002) (w 0x112c155859b0056 0x272014c0030002 0xa402981af0486 0x8c007806d0896))))))) (q (q (q (q (q (q (w 0x5c40eb400f8042 0x4ac02a853f05b2 0x6e40108001048e 0x166c0104023801e) (w 0xae511834c8053 0x3c016c4db0311 0x415580290006 0xa407180208053)) (q (w 0xbc0118014805f 0x13a017c0290006 0x146405f806109a6 0x11e437785710692) (w 0x60c2a48247000e 0xbdc43a866d1092 0x8401780290372 0xc0328001001e))) (q (q (w 0xd740138150800f 0xf5c02982cb07ee 0x1c06082650406 0x6e4010818305ee) (w 0xf2a003c00f0052 0x1940b2806104ca 0x14c00780290372 0xb2003c0070d4a)) (q (w 0x120c235843d00ae 0x14c00780210006 0xd24265815a804f 0x18840168a490bde) (w 0x14c01388750cf2 0xc27a800f0042 0x37c0328001000e 0x136c375400f800e)))) (q (q (q (w 0x3c00380030046 0x4aa003c00701be 0xc02f8007073e 0x240cb870d00ea) (w 0x52007c0750002 0x15c200ac00301be 0x13b428c84791232 0x540958245001a)) (q (w 0xa44000800f0a92 0x67a006c1b9000e 0x22200ac0070612 0x28e40008003094e) (w 0x1c01b800b002a 0xb0a010c1b905f6 0x212420e842707ae 0x8409e88371006))) (q (q (w 0xa4400580151472 0xc2417d80370086 0xc0dc8007006a 0x60c056400b8002) (w 0x3c006800b05f6 0xde410e826e8017 0x406f82aa801b 0x292415540158016)) (q (w 0xc2a010c00b0002 0x1c010801b010e 0x86000800b0556 0x17ba011c03f0555) (w 0x10040c38a0d0162 0x8452480530046 0xa441558015048e 0x3c000800b000e))))) (q (q (q (q (w 0x860558776802b 0xf5c00b80690465 0x5e00a82f3000e 0x16405080950985) (w 0x1c14882f3002e 0x2c0104017802a 0x26141a382308017 0xa8c41b88031092)) (q (w 0x14c0cf813d06ae 0x166c000800307ae 0x5c00a800f0016 0x13441ee80108017) (w 0x2c02c84c30792 0x1c0018291002a 0x5600181e70017 0xc268804d0745))) (q (q (w 0x6e4003817b048e 0x2c43f4017802a 0x2c00b86fa8043 0x11c1a8864e802f) (w 0xaa011c0030002 0x7242fc858d1092 0x13b4258853907da 0x12c2a5845d08c6)) (q (w 0x134400085491132 0x7ac00640278006 0xce401d400d8392 0x16341a684790082) (w 0x91c0008549000e 0xa600184d1071a 0xa400e800d0ded 0x9c33686791092)))) (q (q (q (w 0xc26886fd000e 0x412380230df2 0x292c114400d8d16 0x984010800f001a) (w 0x1bd400184d1003e 0x5c000838d0016 0xc4437c400d802a 0x103c0e6823f0472)) (q (w 0x14cc23c814f0292 0x14fc1a68a4b07ee 0x984006834b02de 0xc37a84d1003e) (w 0x91c00780070002 0x5c1c68021002a 0x2c010808b0016 0x1c0c3400b800e))) (q (q (w 0x2e024800a801b 0x2a007c28d126d 0x4c3ee40158886 0x12400584430e0a) (w 0x4c053800a8027 0x5e225800a8027 0x21bc00540138026 0x110c0c3873a803f)) (q (w 0x1e0a010c00b000e 0x21ba011c0010012 0x9e00580070126 0x9c003806b0de9) (w 0x17a40ed8230804f 0x110c3bd875306ae 0x79400383c70a32 0x6401180010016)))))) (q (q (q (q (w 0xc276800b0962 0x400b82ab004e 0x168400540198026 0xe400e80ae8053) (w 0x12c33686791006 0x19e2015c00b0002 0x1bdc345804b003a 0xac2d0401d8df6)) (q (w 0x5c1558027003a 0x8c00580010032 0x6600184db0026 0x6200ec0130051) (w 0x39a00cc007023e 0xb3c0058003015e 0x7400d82ab0047 0x4c00c80010042))) (q (q (w 0x2c01280008033 0xa8c057401b803a 0x1ccc26d80890dfa 0x1dd4004801b001a) (w 0xc0098019077a 0x29a006c00b0002 0x7a009c00b002e 0x16840098007007a)) (q (w 0x67400740178016 0x1efc2248219000a 0x110c158800d000e 0x110c38280010016) (w 0x1bc0058a290016 0xc2688013002e 0x2c2d0800309b6 0x2a002c0130046)))) (q (q (w 0x4004800d101e 0x540c980150ea6 0xc1c6844b0556 0x6002800b0002) (w 0x80400040039412 0x1e0e18000800b 0x2004c1b10001 0x1c00840018972)) (w 0xc11080010012 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h56 h58 h59 h60 h64 h73 h105 h107 h109 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u44 := (R (R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2469158 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1001,(R u101 Z1933 101),Z3569⟩,⟨(R u71 (R Z333 u69 69) 71),Z1209,Z2404,Z3883⟩,⟨(R Z621 u5 5),Z1461,(R u120 Z2783 120),Z3988⟩,⟨Z802,Z1595,(R Z3262 u123 123),Z4074⟩⟩,⟨⟨(R u1 Z45 1),Z1058,(R Z2032 u56 56),Z3619⟩,⟨Z386,Z1229,(R Z2484 u108 108),Z3915⟩,⟨Z700,Z1532,(R u120 Z2834 120),(R Z4009 u107 107)⟩,⟨Z873,Z1636,Z3322,Z4113⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1121,(R (R Z2196 u41 41) u59 59),Z3756⟩,⟨(R u106 Z482 106),Z1325,(R u52 Z2601 52),Z3941⟩,⟨(R u71 Z739 71),Z1549,(R u57 Z2923 57),Z4029⟩,⟨Z905,(R Z1734 u42 42),Z3397,(R Z4146 u107 107)⟩⟩,⟨⟨Z287,(R u71 Z1163 71),Z2345,Z3833⟩,⟨(R u44 Z550 44),(R (R Z1389 u89 89) u123 123),(R u37 Z2703 37),Z3961⟩,⟨Z775,Z1568,Z3204,Z4051⟩,⟨Z948,(R (R Z1868 u108 108) u116 116),Z3501,Z948⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1018 u116 116),(R u101 Z1939 101),Z3575⟩,⟨(R u7 Z340 7),(R u120 Z1215 120),(R (R Z2434 u107 107) u109 109),Z3898⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1475,(R u120 Z2790 120),Z3993⟩,⟨Z806,Z1603,(R u120 Z3299 120),(R Z4087 u107 107)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1072 u69 69),Z2052,Z3663⟩,⟨Z440,(R u57 Z1245 57),(R u57 Z2493 57),(R Z3924 u107 107)⟩,⟨Z704,Z1536,(R u120 Z2841 120),Z4015⟩,⟨Z882,Z1644,Z3328,Z4120⟩⟩,⟨⟨Z153,Z1126,(R u60 (R u44 Z2240 44) 60),Z3763⟩,⟨(R Z487 u73 73),(R (R Z1337 u89 89) u122 122),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3945⟩,⟨(R u71 Z746 71),Z1553,(R u57 Z3106 57),Z4035⟩,⟨Z909,(R u106 Z1753 106),Z3427,Z4152⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1172 71),(R u106 Z2367 106),Z3866⟩,⟨Z573,Z1421,(R u101 Z2742 101),Z3970⟩,⟨Z787,Z1581,(R Z3208 u125 125),(R Z4057 u107 107)⟩,⟨Z956,(R u37 Z1875 37),Z3512,Z956⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z1022 u116 116),(R u37 (R u7 Z1962 7) 37),Z3591⟩,⟨Z360,(R u120 Z1221 120),(R u44 Z2448 44),Z3902⟩,⟨Z661,(R Z1497 u125 125),(R u120 Z2794 120),Z3999⟩,⟨(R u1 Z817 1),(R (R Z1627 u28 28) u30 30),Z3306,Z4101⟩⟩,⟨⟨(R u65 Z70 65),Z1083,(R u120 Z2056 120),Z3670⟩,⟨Z454,Z1288,(R u52 Z2554 52),Z3928⟩,⟨(R u7 Z713 7),Z1540,(R u120 Z2899 120),Z4019⟩,⟨Z894,Z1654,Z3336,Z4128⟩⟩,⟨⟨Z183,(R u7 Z1135 7),(R u37 Z2285 37),Z3810⟩,⟨Z512,Z1355,(R u60 (R u52 Z2649 52) 60),Z3950⟩,⟨Z754,Z1557,(R u57 Z3116 57),Z4040⟩,⟨Z917,(R u106 Z1758 106),Z3446,Z4160⟩⟩,⟨⟨(R u7 Z305 7),Z1182,(R u106 Z2373 106),Z3875⟩,⟨(R Z594 u108 108),Z1426,Z2762,Z3975⟩,⟨Z794,Z1585,(R (R Z3232 u59 59) u64 64),Z4063⟩,⟨Z969,(R u37 Z1885 37),Z3530,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),Z3614⟩,⟨(R u71 Z367 71),Z1225,Z2475,Z3906⟩,⟨(R Z678 u30 30),Z1528,Z2806,Z4003⟩,⟨(R u65 Z849 65),(R (R Z1631 u28 28) u64 64),Z3318,Z4107⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1105,(R u106 (R u105 Z2150 105) 106),Z3746⟩,⟨Z478,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3937⟩,⟨(R u7 Z722 7),Z1544,(R u120 (R Z2908 u116 116) 120),Z4024⟩,⟨Z901,Z1658,Z3384,(R Z4140 u107 107)⟩⟩,⟨⟨Z187,(R u7 Z1145 7),Z2329,Z3823⟩,⟨Z525,(R (R Z1365 u28 28) u59 59),(R u60 (R u52 Z2661 52) 60),Z3955⟩,⟨Z768,Z1562,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4045⟩,⟨Z940,(R Z1814 u97 97),Z3455,Z940⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1194,Z2382,Z3879⟩,⟨(R Z598 u108 108),Z1434,(R Z2774 u56 56),Z3983⟩,⟨Z798,Z1590,Z3247,Z4069⟩,⟨(R u52 Z977 52),Z1905,Z3563,(R u52 Z977 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1002,(R u101 Z1934 101),Z3570⟩,⟨Z334,Z1210,Z2408,Z3886⟩,⟨(R Z625 u5 5),Z1467,Z2784,Z3989⟩,⟨Z803,Z1597,(R (R Z3263 u123 123) u125 125),Z4077⟩⟩,⟨⟨Z61,Z1060,Z2048,Z3620⟩,⟨(R u1 Z389 1),(R u57 Z1239 57),(R Z2486 u108 108),Z3916⟩,⟨Z701,Z1533,(R u120 Z2836 120),Z4010⟩,⟨Z875,Z1639,Z3324,(R Z4116 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1123,(R u60 (R u44 Z2229 44) 60),Z3757⟩,⟨(R u106 Z484 106),Z1331,Z2607,Z3942⟩,⟨(R u71 Z740 71),Z1550,(R u57 Z2925 57),Z4032⟩,⟨Z906,(R u106 Z1749 106),Z3412,Z4147⟩⟩,⟨⟨Z290,(R u71 Z1167 71),Z2349,Z3841⟩,⟨(R u44 Z553 44),(R (R Z1390 u89 89) u123 123),(R u37 Z2710 37),Z3962⟩,⟨Z778,Z1569,(R (R Z3205 u122 122) u125 125),Z4053⟩,⟨Z950,(R (R Z1869 u108 108) u116 116),Z3503,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1019 u116 116),(R u101 Z1940 101),Z3578⟩,⟨(R u7 Z341 7),(R u120 Z1217 120),Z2435,Z3899⟩,⟨Z652,Z1487,(R u120 Z2791 120),Z3994⟩,⟨Z808,Z1604,Z3300,Z4089⟩⟩,⟨⟨(R u65 Z66 65),(R Z1075 u69 69),(R u120 Z2053 120),Z3665⟩,⟨Z443,(R u57 Z1248 57),Z2541,Z3925⟩,⟨Z705,Z1537,Z2843,Z4016⟩,⟨Z884,Z1645,Z3331,Z4121⟩⟩,⟨⟨Z154,Z1128,(R u60 (R u44 Z2242 44) 60),Z3764⟩,⟨Z493,(R (R Z1338 u89 89) u122 122),(R (R Z2643 u113 113) u116 116),Z3946⟩,⟨(R u71 Z748 71),Z1554,(R u57 Z3110 57),Z4036⟩,⟨Z910,Z1754,Z3439,Z4153⟩⟩,⟨⟨(R Z297 u69 69),(R u71 Z1174 71),(R u106 Z2368 106),Z3868⟩,⟨Z574,Z1422,(R (R Z2748 u113 113) u125 125),(R Z3972 u107 107)⟩,⟨Z788,Z1582,(R (R Z3209 u122 122) u125 125),Z4058⟩,⟨Z958,(R u37 Z1876 37),Z3519,Z958⟩⟩⟩,⟨⟨⟨Z35,Z1023,(R u37 (R u7 Z1973 7) 37),Z3593⟩,⟨(R u71 Z361 71),Z1222,(R Z2459 u64 64),Z3903⟩,⟨Z665,(R (R Z1498 u89 89) u125 125),(R u120 Z2795 120),Z4000⟩,⟨(R u1 Z823 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 Z3310 120),Z4103⟩⟩,⟨⟨(R u65 Z71 65),Z1089,(R u120 Z2057 120),Z3690⟩,⟨Z457,Z1296,(R Z2566 u58 58),Z3929⟩,⟨(R u7 Z714 7),Z1541,(R u120 Z2900 120),Z4020⟩,⟨Z895,Z1655,Z3339,Z4129⟩⟩,⟨⟨Z184,(R u7 Z1137 7),(R u37 Z2291 37),Z3816⟩,⟨Z514,Z1358,(R u52 Z2651 52),(R Z3952 u107 107)⟩,⟨Z758,Z1558,(R u57 Z3118 57),(R Z4042 u107 107)⟩,⟨Z922,(R Z1761 u97 97),Z3449,Z4161⟩⟩,⟨⟨(R u7 Z306 7),Z1184,(R u106 Z2374 106),Z3876⟩,⟨(R Z595 u108 108),Z1428,Z2770,Z3980⟩,⟨Z795,Z1586,(R (R Z3233 u59 59) u64 64),Z4064⟩,⟨Z970,(R u37 (R Z1888 u5 5) 37),Z3531,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1049 u5 5),(R u101 (R u71 Z1999 71) 101),Z3615⟩,⟨(R u71 Z368 71),(R u120 Z1226 120),Z2476,Z3907⟩,⟨Z694,Z1529,Z2817,Z4005⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3319,Z4108⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1109,(R u106 Z2161 106),Z3752⟩,⟨(R u106 Z479 106),(R (R Z1312 u28 28) u58 58),(R (R Z2592 u113 113) u122 122),Z3938⟩,⟨(R u7 Z723 7),Z1545,(R u120 Z2909 120),(R Z4026 u107 107)⟩,⟨Z902,(R u37 (R u1 Z1666 1) 37),Z3385,(R Z4141 u107 107)⟩⟩,⟨⟨Z188,(R u7 Z1148 7),Z2332,Z3824⟩,⟨(R (R Z541 u73 73) u107 107),(R (R Z1366 u28 28) u59 59),(R u60 (R u52 Z2662 52) 60),Z3958⟩,⟨Z770,Z1563,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4048⟩,⟨Z944,(R (R Z1817 u97 97) u107 107),Z3458,Z944⟩⟩,⟨⟨(R u71 Z320 71),Z1196,Z2388,Z3880⟩,⟨Z599,Z1437,(R Z2776 u56 56),Z3984⟩,⟨Z799,Z1591,(R (R Z3258 u123 123) u125 125),(R Z4071 u107 107)⟩,⟨(R u52 Z983 52),(R u37 Z1910 37),Z3564,(R u52 Z983 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1004,(R u101 Z1936 101),Z3572⟩,⟨(R u7 Z337 7),(R u120 Z1212 120),Z2418,Z3895⟩,⟨Z628,(R Z1469 u30 30),Z2786,(R Z3991 u107 107)⟩,⟨Z804,Z1598,(R u120 Z3292 120),Z4078⟩⟩,⟨⟨(R u65 Z63 65),Z1067,(R u120 Z2049 120),Z3632⟩,⟨(R u1 Z392 1),(R u57 Z1242 57),(R Z2487 u108 108),Z3919⟩,⟨Z702,Z1534,(R u120 Z2837 120),Z4011⟩,⟨Z878,Z1641,Z3325,(R Z4117 u107 107)⟩⟩,⟨⟨Z141,Z1124,(R u60 (R u44 Z2231 44) 60),Z3759⟩,⟨(R u106 Z485 106),(R Z1335 u89 89),Z2639,Z3943⟩,⟨(R u71 Z742 71),Z1551,(R u57 Z2927 57),Z4033⟩,⟨Z907,Z1750,Z3424,Z4148⟩⟩,⟨⟨Z293,(R u71 Z1169 71),(R Z2351 u42 42),Z3854⟩,⟨(R u44 Z559 44),(R (R Z1391 u89 89) u123 123),(R u37 Z2716 37),Z3965⟩,⟨Z780,Z1571,(R (R Z3206 u122 122) u125 125),Z4054⟩,⟨Z952,(R (R Z1870 u108 108) u116 116),Z3505,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1020 u116 116),(R u101 Z1941 101),Z3579⟩,⟨(R u7 Z342 7),Z1219,(R u44 Z2436 44),Z3900⟩,⟨Z656,(R (R Z1495 u89 89) u125 125),(R u120 Z2792 120),Z3997⟩,⟨Z811,Z1606,(R u120 Z3304 120),Z4091⟩⟩,⟨⟨(R u65 Z68 65),Z1076,(R u120 Z2054 120),Z3666⟩,⟨Z446,(R u57 Z1250 57),(R u52 Z2542 52),Z3926⟩,⟨(R u7 Z707 7),Z1538,Z2858,Z4017⟩,⟨Z891,Z1647,Z3333,Z4122⟩⟩,⟨⟨Z181,Z1129,(R u60 (R u44 Z2243 44) 60),Z3778⟩,⟨Z499,(R (R Z1339 u89 89) u122 122),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3948⟩,⟨(R u71 Z749 71),Z1555,(R u57 Z3111 57),Z4038⟩,⟨Z913,(R u106 Z1755 106),Z3443,Z4156⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1175 71),Z2369,Z3873⟩,⟨Z577,Z1423,Z2753,Z3973⟩,⟨Z790,Z1583,(R Z3210 u122 122),Z4059⟩,⟨Z961,(R u37 Z1879 37),Z3524,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1025,(R u37 (R u7 Z1974 7) 37),Z3596⟩,⟨(R u71 Z364 71),(R u120 Z1223 120),Z2463,Z3904⟩,⟨(R Z673 u30 30),(R (R Z1499 u89 89) u125 125),Z2796,Z4001⟩,⟨(R u65 Z840 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3313 u124 124),Z4104⟩⟩,⟨⟨Z87,(R Z1097 u30 30),Z2059,Z3722⟩,⟨(R Z462 u42 42),(R (R Z1309 u28 28) u30 30),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3930⟩,⟨(R u7 Z716 7),Z1542,(R u120 (R Z2906 u116 116) 120),Z4022⟩,⟨Z897,Z1656,Z3341,Z4130⟩⟩,⟨⟨Z185,(R u7 Z1139 7),(R u37 Z2296 37),Z3820⟩,⟨Z515,(R (R Z1363 u28 28) u59 59),(R u60 (R u52 Z2655 52) 60),Z3953⟩,⟨Z761,Z1559,Z3158,Z4043⟩,⟨Z926,Z1765,Z3452,Z4167⟩⟩,⟨⟨(R u7 Z315 7),Z1187,Z2375,Z3877⟩,⟨(R Z596 u108 108),Z1431,Z2771,Z3981⟩,⟨Z796,Z1588,(R (R Z3234 u59 59) u64 64),Z4065⟩,⟨Z971,(R u101 Z1892 101),Z3534,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1051,(R u101 (R u71 Z2000 71) 101),Z3616⟩,⟨(R u71 Z369 71),(R u120 Z1227 120),(R Z2482 u108 108),Z3908⟩,⟨Z696,Z1530,(R Z2829 u56 56),Z4006⟩,⟨Z864,Z1634,Z3320,Z4109⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1110,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3753⟩,⟨Z480,(R (R Z1313 u30 30) u58 58),(R (R Z2593 u116 116) u122 122),Z3939⟩,⟨(R u71 Z733 71),Z1546,(R u120 (R Z2910 u116 116) 120),Z4027⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),Z3388,(R Z4142 u107 107)⟩⟩,⟨⟨Z261,(R u7 Z1149 7),Z2339,Z3825⟩,⟨(R (R Z545 u73 73) u107 107),Z1384,(R u60 (R u52 Z2667 52) 60),Z3959⟩,⟨Z772,Z1565,(R (R Z3183 u30 30) u58 58),Z4049⟩,⟨Z945,Z1851,Z3469,Z945⟩⟩,⟨⟨(R u71 Z321 71),Z1199,Z2394,Z3881⟩,⟨Z609,(R Z1445 u124 124),(R u120 Z2780 120),Z3985⟩,⟨Z800,Z1592,(R (R Z3259 u123 123) u125 125),Z4072⟩,⟨(R Z991 u28 28),(R u37 Z1913 37),Z3566,(R Z991 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1017,(R u101 Z1938 101),Z3574⟩,⟨(R u7 Z339 7),Z1213,(R (R Z2430 u107 107) u109 109),Z3896⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z1470 u30 30),Z2788,Z3992⟩,⟨Z805,Z1600,(R u120 Z3298 120),Z4079⟩⟩,⟨⟨(R u65 Z64 65),(R Z1070 u69 69),(R u120 Z2051 120),Z3661⟩,⟨(R u1 Z398 1),(R u57 Z1244 57),(R u57 Z2490 57),(R Z3923 u107 107)⟩,⟨Z703,Z1535,(R u120 Z2839 120),Z4012⟩,⟨Z879,Z1642,Z3326,Z4118⟩⟩,⟨⟨Z152,Z1125,(R u60 (R u44 Z2233 44) 60),Z3762⟩,⟨(R u106 Z486 106),(R (R Z1336 u89 89) u122 122),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3944⟩,⟨(R u71 Z745 71),Z1552,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4034⟩,⟨Z908,(R u106 Z1752 106),Z3425,Z4151⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1171 71),(R u106 Z2366 106),Z3861⟩,⟨(R Z567 u28 28),(R Z1392 u123 123),(R u101 Z2729 101),Z3968⟩,⟨Z785,Z1580,(R (R Z3207 u122 122) u125 125),Z4055⟩,⟨Z954,(R u37 Z1873 37),Z3506,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1021 u116 116),Z1957,Z3589⟩,⟨(R u7 Z344 7),Z1220,(R u44 Z2442 44),Z3901⟩,⟨Z657,(R (R Z1496 u89 89) u125 125),(R u120 Z2793 120),Z3998⟩,⟨(R u1 Z814 1),Z1614,(R u120 Z3305 120),Z4093⟩⟩,⟨⟨(R u65 Z69 65),Z1080,Z2055,Z3668⟩,⟨Z452,(R u57 Z1251 57),(R u52 Z2545 52),Z3927⟩,⟨(R u7 Z710 7),Z1539,(R u120 Z2889 120),Z4018⟩,⟨Z892,Z1653,Z3335,Z4123⟩⟩,⟨⟨Z182,(R u7 Z1132 7),(R u37 Z2278 37),Z3780⟩,⟨Z503,Z1341,(R (R Z2646 u113 113) u123 123),Z3949⟩,⟨(R u71 Z751 71),Z1556,(R u57 Z3112 57),Z4039⟩,⟨Z915,(R u106 Z1756 106),Z3445,Z4157⟩⟩,⟨⟨(R u7 Z304 7),Z1177,(R u106 Z2372 106),Z3874⟩,⟨Z593,Z1425,Z2758,Z3974⟩,⟨Z791,Z1584,Z3211,Z4060⟩,⟨Z964,(R u37 Z1880 37),Z3528,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1032,(R u101 (R u71 Z1988 71) 101),Z3613⟩,⟨(R u71 Z366 71),(R u120 Z1224 120),Z2465,Z3905⟩,⟨(R Z676 u30 30),Z1527,Z2804,Z4002⟩,⟨(R u65 Z843 65),(R (R Z1630 u30 30) u64 64),Z3317,(R Z4106 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1102 u30 30),(R u106 (R u105 Z2148 105) 106),Z3733⟩,⟨Z477,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3935⟩,⟨(R u7 Z720 7),Z1543,(R u120 (R Z2907 u116 116) 120),Z4023⟩,⟨Z899,Z1657,Z3382,Z4131⟩⟩,⟨⟨Z186,(R u7 Z1141 7),(R Z2299 u41 41),Z3821⟩,⟨Z519,(R (R Z1364 u28 28) u59 59),(R u60 (R u52 Z2656 52) 60),Z3954⟩,⟨Z764,Z1560,(R (R Z3179 u58 58) u64 64),Z4044⟩,⟨Z938,(R (R Z1813 u97 97) u107 107),Z3454,Z938⟩⟩,⟨⟨(R u7 Z316 7),Z1193,(R Z2379 u109 109),Z3878⟩,⟨(R Z597 u108 108),Z1432,Z2773,Z3982⟩,⟨Z797,Z1589,(R (R Z3236 u59 59) u64 64),Z4067⟩,⟨(R u52 Z974 52),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3545,(R u52 Z974 52)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1054,Z2011,Z3618⟩,⟨(R u71 Z370 71),(R u120 Z1228 120),(R Z2483 u108 108),Z3910⟩,⟨Z699,Z1531,(R u120 Z2833 120),Z4007⟩,⟨Z866,Z1635,Z3321,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1116,(R u44 Z2177 44),Z3755⟩,⟨(R u106 Z481 106),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2594,Z3940⟩,⟨(R u71 Z736 71),Z1547,(R u120 (R Z2911 u116 116) 120),Z4028⟩,⟨Z904,Z1712,Z3390,(R Z4145 u107 107)⟩⟩,⟨⟨Z267,(R u71 Z1161 71),Z2343,Z3830⟩,⟨Z546,(R Z1388 u89 89),Z2700,Z3960⟩,⟨Z774,Z1566,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4050⟩,⟨Z947,(R (R Z1865 u108 108) u116 116),Z3500,Z947⟩⟩,⟨⟨(R u71 Z330 71),(R Z1205 u56 56),Z2401,Z3882⟩,⟨(R Z620 u5 5),Z1447,(R u120 Z2781 120),Z3987⟩,⟨Z801,Z1594,(R (R Z3260 u123 123) u125 125),Z4073⟩,⟨Z998,(R u101 Z1932 101),Z3568,Z998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
