import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2446945 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 14430134419) (lf 2007219)) (node (node (lf 99516071190661) (lf 131956831289446) (lf 99516071190661) (lf 99516071190661)) (lf 93696104703966975552176150) (lf 1008925627905540248) (lf 140203706269886)) (node (lf 1302683) (lf 35738221977629) (lf 1053968771944571042) (lf 3490121)) (node (lf 30239724216359) (lf 12953575613) (lf 15906726115) (lf 139648178307096))) (node (node (node (lf 92919001325701) (lf 109964048269376) (lf 92919001325701) (lf 92919001325701)) (lf 132503030849709) (lf 9003002018649834291348) (lf 7852564565)) (node (lf 100615985504407) (lf 35737953558569) (lf 139103053766869) (lf 3416479)) (node (lf 12953297049) (lf 139100906021037) (lf 1892455) (lf 3342687)) (node (lf 1384489) (lf 1026932878649892996) (lf 139104396091621) (lf 139648446742556))) (node (node (node (lf 1302673) (lf 2064508) (lf 1302673) (lf 1302673)) (lf 3959857203) (lf 53332287348821) (lf 7986798647)) (node (lf 12416393367) (lf 106115288719529) (lf 1826911) (lf 3408153)) (node (lf 12013854883) (lf 35738356244527) (lf 57731273498697) (lf 3359091)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 132507192090799) (lf 98967589650476))) (node (node (node (lf 12013707411) (lf 139652204838996) (lf 12013707411) (lf 12013707411)) (lf 93091568007182266614972436) (lf 6510288969) (lf 2072701)) (node (lf 10478164998020038606868) (lf 855787295844221098) (lf 123710025212113) (lf 3473717)) (node (lf 99517413531813) (lf 140200686117023) (lf 132506789404901) (lf 3383707)) (node (lf 59926403915789) (lf 1712209) (lf 132507057856721) (lf 116560312827956)))) (node (node (node (node (lf 10000343173) (lf 105565599039546) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 1531287651155116117) (lf 1859795)) (node (node (lf 117108525670533) (lf 139654083887216) (lf 117108525670533) (lf 117108525670533)) (lf 105015642742935) (lf 14967070931) (lf 1040497)) (node (lf 10671579287) (lf 68723839311901) (lf 1603340847951945764) (lf 3391829)) (node (lf 100616656707747) (lf 12953559217) (lf 15772442795) (lf 100066027552796))) (node (node (node (lf 110512261177481) (lf 125357211287616) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766697) (lf 1540295949653041174) (lf 16980549845)) (node (lf 118209782210711) (lf 3825655833) (lf 123709890928797) (lf 3547567)) (node (lf 15101075613) (lf 139101174472885) (lf 13208400242012188368934) (lf 3457381)) (node (lf 89464347826477860678582280) (lf 15436677319) (lf 139104396091565) (lf 102265856147496))) (node (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (lf 12148170915) (lf 53332287348809) (lf 17114783927)) (node (lf 1269787) (lf 106115288703129) (lf 123710025195735) (lf 3522845)) (node (lf 8338730055520019054755) (lf 34638576148527) (lf 7047274569) (lf 3375481)) (node (lf 102816082665643) (lf 8560262142083443753096) (lf 140203773485287) (lf 1409068))) (node (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 103916265447573) (lf 123709622509781) (lf 139104597410012)) (node (lf 14832345243) (lf 855786745484361882) (lf 15101321425) (lf 3408183)) (node (lf 125906229469349) (lf 140200551866543) (lf 132506789404841) (lf 100065759117336)) (node (lf 130303739076749) (lf 132506252353741) (lf 1085498367919390896) (lf 126455917625396)))) (node (node (node (node (lf 13221666949) (lf 117660227125306) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 121510330785989) (lf 2007157)) (node (lf 7822230220957885309074) (lf 9076626847213796245654) (lf 1810525) (lf 1024097)) (node (lf 14966579351) (lf 68723570745373) (lf 130307497681093) (lf 3539285)) (node (lf 127005875314855) (lf 112713432342661) (lf 68727060930605) (lf 109961632350236))) (node (node (node (lf 900812294652559497) (lf 139650862661696) (lf 900812294652559497) (lf 900812294652559497)) (lf 132504104607917) (lf 122609976533143) (lf 16443416757)) (node (lf 963870386419851410) (lf 3825639465) (lf 139103053717709) (lf 3326217)) (node (lf 15101075601) (lf 139100905971885) (lf 9076870068535266394278) (lf 3408231)) (node (lf 128104447402149) (lf 1477237858288345096) (lf 130307497500845) (lf 116559507521576))) (node (node (node (lf 1187977) (lf 138551887888456) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 48934106505241) (lf 1144050110474928310)) (node (lf 102814874558611) (lf 833265998702641304) (lf 140202833862815) (lf 3375401)) (node (lf 55528894308389) (lf 106115691405495) (lf 62129454227497) (lf 3473785)) (node (lf 129204361715875) (lf 15705260236) (lf 1080995317913796782) (lf 131952938975276))) (node (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 9002857885867424759956) (lf 123709622509721) (lf 1139544861982818492)) (node (lf 14832345229) (lf 35738222026781) (lf 15101272273) (lf 3359035)) (node (lf 125905692565637) (lf 7084410014100092207262) (lf 128108474212521) (lf 109961363914776)) (node (lf 1433647) (lf 132505178546321) (lf 1007733) (lf 102266795671606)))) (node (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605713) (lf 8117540287063797563540) (lf 958517)) (node (lf 47832447049751) (lf 35737953558581) (lf 68725718556701) (lf 925761)) (node (lf 12953313433) (lf 139101174472891) (lf 9003074085041039229124) (lf 3490135)) (node (lf 819750800968704162) (lf 125908377247941) (lf 132507057873069) (lf 125354795368476))) (node (node (node (lf 112711552966797) (lf 1835104) (lf 112711552966797) (lf 112711552966797)) (lf 132503030800529) (lf 9076770979996205891734) (lf 974935)) (node (lf 84628054252196339615170568) (lf 3825541145) (lf 8265136760400524181660) (lf 3293455)) (node (lf 11476967587) (lf 9298023808194401632412) (lf 9076870067985174806694) (lf 3285391)) (node (lf 128105521160357) (lf 110514274869385) (lf 1957999) (lf 126455112319016))) (node (node (node (lf 1712273) (lf 125358553464916) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 53332287332377) (lf 958553)) (node (lf 837756402579759250) (lf 105016045559987) (lf 1008928926708973726) (lf 3309873)) (node (lf 125905424130211) (lf 106115691372719) (lf 7584161865) (lf 3391869)) (node (lf 1053944578930204834) (lf 14832738501) (lf 132507192107241) (lf 102266661453876))) (node (node (node (lf 117108257235091) (lf 126459138850916) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 119311307448473) (lf 140204310388927)) (node (lf 4228112407) (lf 68723570860085) (lf 15369789603) (lf 3522881)) (node (lf 8412490009117514285188) (lf 4362592317) (lf 1049465172316979368) (lf 125354526933016)) (node (lf 7449468967) (lf 14430150867) (lf 1666398940256174130) (lf 116560447045686))))) (node (node (node (node (node (lf 1335429) (lf 131953610063926) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 14698569875) (lf 2023651)) (node (node (lf 117108257235077) (lf 138553901154406) (lf 117108257235077) (lf 117108257235077)) (lf 93696104730989123407757334) (lf 14967087323) (lf 1148553160883421374)) (node (lf 1302679) (lf 68723839311925) (lf 1876069) (lf 3178833)) (node (lf 56628540153895) (lf 12953575609) (lf 15906726059) (lf 92369446043676))) (node (node (node (lf 110512261111941) (lf 116561118134336) (lf 110512261111941) (lf 110512261111941)) (lf 106114751783081) (lf 1761367) (lf 7852564533)) (node (lf 118208171548823) (lf 35737953558553) (lf 139103053766813) (lf 3449251)) (node (lf 15100780697) (lf 139100906021021) (lf 1612353545167503463) (lf 3514795)) (node (lf 57727649128457) (lf 1026937276964839556) (lf 132507057823949) (lf 94569274638376))) (node (node (node (lf 1433745) (lf 2080894) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 48934106603593) (lf 7986667575)) (node (lf 14563877015) (lf 106115288719513) (lf 69825498701911) (lf 3490073)) (node (lf 15235080355) (lf 35738356211759) (lf 57731273498665) (lf 3391859)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 140203907735783) (lf 100067101294636))) (node (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (lf 93091568025196665124454420) (lf 53332287234073) (lf 8389500989)) (node (lf 10478164998020038557708) (lf 855787295844221082) (lf 15101321437) (lf 3506485)) (node (lf 95119098552453) (lf 105015911309487) (lf 128108608659657) (lf 85772107743256)) (node (lf 103915728511147) (lf 1513271053890756624) (lf 132507057856689) (lf 117659824472116)))) (node (node (node (node (lf 11074084997) (lf 1523770) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 1531274456747122708) (lf 1859763)) (node (node (lf 117110136283269) (lf 139654889193596) (lf 117110136283269) (lf 117110136283269)) (lf 7010591510958326464662) (lf 14967070875) (lf 1040481)) (node (lf 12819095707) (lf 33538661785629) (lf 1603345245998456868) (lf 3424597)) (node (lf 127004935774371) (lf 869299194305118384) (lf 1071986469458690218) (lf 102265050841116))) (node (node (node (lf 110512261243017) (lf 126456722931776) (lf 110512261243017) (lf 110512261243017)) (lf 97318390276241) (lf 12618104422856315822102) (lf 16980549813)) (node (lf 819742003801809042) (lf 35737953542169) (lf 139103322218701) (lf 3383707)) (node (lf 12953264273) (lf 106115557073053) (lf 131407277777063) (lf 3506533)) (node (lf 89464347826477860678565896) (lf 15436792007) (lf 132507057627309) (lf 105564391079976))) (node (node (node (lf 3288473609) (lf 125357748158536) (lf 3288473609) (lf 3288473609)) (lf 12148170899) (lf 6510288983) (lf 16577781975)) (node (lf 32437673631771) (lf 101716973658265) (lf 140202833862875) (lf 3490079)) (node (lf 1351717) (lf 34638576148511) (lf 7047274537) (lf 3408249)) (node (lf 102815948431523) (lf 1794253) (lf 140203773485231) (lf 117659287601196))) (node (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 119311441764553) (lf 139104597409980)) (node (lf 121506572230805) (lf 1548349) (lf 123709890961617) (lf 3473719)) (node (lf 125905424130181) (lf 140200551866527) (lf 128108608430249) (lf 102264782405656)) (node (lf 8707655931444491223180) (lf 132505178579089) (lf 1085498367650955440) (lf 131953475846196)))) (node (node (node (node (lf 13221798021) (lf 123157785346106) (lf 13221798021) (lf 13221798021)) (lf 35737416605737) (lf 121510330785941) (lf 1024117)) (node (lf 7822230220957885309060) (lf 9076653869361651826838) (lf 68725987057749) (lf 1024065)) (node (lf 14966841503) (lf 106115557187765) (lf 130307766132901) (lf 3359063)) (node (lf 127005338427555) (lf 125908377215173) (lf 68726792429613) (lf 116558702215196))) (node (node (node (lf 24740957921293) (lf 1638472) (lf 24740957921293) (lf 24740957921293)) (lf 132503030833297) (lf 9076798002144061571270) (lf 2023543)) (node (lf 1253401) (lf 3825639449) (lf 139103053717661) (lf 3162383)) (node (lf 864778000343957648) (lf 139100905971869) (lf 8781695141208057757862) (lf 3457383)) (node (lf 101716705222823) (lf 12101532535098593320968) (lf 139104127393965) (lf 117659019165736))) (node (node (node (lf 11879456905) (lf 139651399532616) (lf 11879456905) (lf 11879456905)) (lf 12550824099) (lf 5973401625) (lf 974953)) (node (lf 120409073885339) (lf 864792845495894168) (lf 140202699612375) (lf 3408169)) (node (lf 55528894341157) (lf 106115691405487) (lf 7047258185) (lf 3506553)) (node (lf 129205167022243) (lf 14027432133) (lf 1144045712696983726) (lf 138550008840236))) (node (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 9002839869819446395028) (lf 119311441666201) (lf 2089087)) (node (lf 8117414155484147122316) (lf 68723839311931) (lf 1013431976714764496) (lf 3277119)) (node (lf 125906229436549) (lf 9371810785588751483038) (lf 132506789159081) (lf 116558433779736)) (node (lf 4228259887) (lf 132506252353681) (lf 958515) (lf 105565330604086)))) (node (node (node (node (lf 1188972293469110281) (lf 138550948364346) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 62126769446953) (lf 9003002018649834406036) (lf 8389566565)) (node (lf 1252047979033116695) (lf 31339772813353) (lf 123709890978005) (lf 794689)) (node (lf 15100797081) (lf 103916399665325) (lf 9003074085041039229092) (lf 3539287)) (node (lf 1035923583082487970) (lf 125908377182341) (lf 139104127639781) (lf 126454307012636))) (node (node (node (lf 918820095555379332) (lf 1867876) (lf 918820095555379332) (lf 918820095555379332)) (lf 132504104607889) (lf 9076798002144061472918) (lf 974903)) (node (lf 10330573028832560971784) (lf 106115288719541) (lf 9298167940976811344028) (lf 3326223)) (node (lf 12013838499) (lf 9298010295745849426076) (lf 1908841) (lf 3309935)) (node (lf 6789194545579406164104) (lf 119311039013063) (lf 1648386740367253550) (lf 131952670539816))) (node (node (node (lf 14027202705) (lf 126458065109076) (lf 14027202705) (lf 14027202705)) (lf 93089501971846011145191444) (lf 5973385289) (lf 13872483031964266987576)) (node (lf 981871590655615122) (lf 105016045559979) (lf 1144036915530088606) (lf 3375413)) (node (lf 99517413499043) (lf 106115691372703) (lf 7584161833) (lf 3416479)) (node (lf 1053944579064422562) (lf 15906480325) (lf 132507192107217) (lf 105565196386356))) (node (node (node (lf 99516339626131) (lf 131956697071716) (lf 99516339626131) (lf 99516339626131)) (lf 93694038668630720082395158) (lf 123709622395033) (lf 140204243271902)) (node (lf 6375596055) (lf 33539064438813) (lf 15772475619) (lf 3547567)) (node (lf 8412526040113556504708) (lf 11806208975238779568176) (lf 1080992019110232232) (lf 126454038577176)) (node (lf 11879702699) (lf 14698586323) (lf 2023669) (lf 117659958689846))))) (node (node (node (node (node (lf 1335443) (lf 138550679928886) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 981902380739747986) (lf 2023635)) (node (node (lf 117110136316053) (lf 139653412798566) (lf 117110136316053) (lf 117110136316053)) (lf 105015642841255) (lf 14832853203) (lf 1148553160883421374)) (node (lf 1564831) (lf 35738221912093) (lf 1603345246266916965) (lf 3342673)) (node (lf 1324087980348211239) (lf 106115557171377) (lf 16040943843) (lf 94568469331996))) (node (node (node (lf 92919001391241) (lf 117660629778496) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 1540295950055702615) (lf 7852433461)) (node (lf 118209782161559) (lf 4362543159) (lf 123709890928845) (lf 3482023)) (node (lf 12953297041) (lf 106115557138605) (lf 13208400242012188368934) (lf 3375461)) (node (lf 89464347826477860678582308) (lf 127008023060679) (lf 132507057823917) (lf 98967321215016))) (node (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 12282405043) (lf 5973401685) (lf 17114783975)) (node (lf 10268876937) (lf 101717107875993) (lf 53332690001951) (lf 3522841)) (node (lf 12013887651) (lf 35738356211743) (lf 7584161895) (lf 3473779)) (node (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 132507192058031) (lf 102266124582956))) (node (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 93091568025198314593222676) (lf 6510288921) (lf 114852565098911132447113276)) (node (lf 10537361557) (lf 855787295844155546) (lf 123710025179345) (lf 3522869)) (node (lf 125905692598437) (lf 105015911309471) (lf 128108608659625) (lf 92369177608216)) (node (lf 103915460059301) (lf 123709085556937) (lf 1085498367919587536) (lf 123157382692916)))) (node (node (node (node (lf 13221568645) (lf 109963645616186) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 12544308438262711230484) (lf 1728691)) (node (lf 6641530511650192507012) (lf 9076653869361651925158) (lf 14698569883) (lf 1040449)) (node (lf 14966579355) (lf 68723570810925) (lf 1603345246266892324) (lf 3473749)) (node (lf 100617059377319) (lf 117111747322053) (lf 1941613) (lf 105563585773596))) (node (node (node (lf 756688309946753156) (lf 131954281152576) (lf 756688309946753156) (lf 756688309946753156)) (lf 132503030833321) (lf 122610110881943) (lf 16443547861)) (node (lf 963857191877664914) (lf 4362543157) (lf 123709890863261) (lf 3227913)) (node (lf 15100747921) (lf 139101174472877) (lf 128108608413863) (lf 3539301)) (node (lf 97318121824421) (lf 1646665) (lf 139104127590605) (lf 1376296))) (node (node (node (lf 5435957257) (lf 126457259802696) (lf 5435957257) (lf 5435957257)) (lf 12550856883) (lf 53332287348761) (lf 16577781943)) (node (lf 102815008792731) (lf 106115288604825) (lf 140202833862871) (lf 3309863)) (node (lf 29140078370853) (lf 69823216705591) (lf 57731273269289) (lf 3424633)) (node (lf 129205167038635) (lf 1925325) (lf 140203773452463) (lf 123156845821996))) (node (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (lf 6936804533563976614036) (lf 119311441764505) (lf 139104597278908)) (node (lf 121506572230797) (lf 35738222026805) (lf 15101305049) (lf 3506487)) (node (lf 99517413499013) (lf 140200551833775) (lf 132506789388489) (lf 105563317338136)) (node (lf 8707709976289488486540) (lf 132506252353737) (lf 1085497268139327664) (lf 138550545711156)))) (node (node (node (node (lf 7231862348606289805445) (lf 125356808634426) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941055115281) (lf 121510330671253) (lf 958565)) (node (lf 1237015) (lf 9076653868811560468630) (lf 53332555767837) (lf 8389533761)) (node (lf 12953313437) (lf 106115557187757) (lf 128108474179749) (lf 3408215)) (node (lf 127005875298467) (lf 117111478853765) (lf 132507057873125) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 1736788) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 8191327264458147414166) (lf 1040503)) (node (lf 48929945346057) (lf 4362543145) (lf 139103053652125) (lf 3244303)) (node (lf 1008893188419813520) (lf 139100905906333) (lf 9076843046387410583718) (lf 3506535)) (node (lf 101716168335497) (lf 114912455614661) (lf 8855504637150434525356) (lf 123156577386536))) (node (node (node (lf 14026940553) (lf 117661971955796) (lf 14026940553) (lf 14026940553)) (lf 12550824083) (lf 53332287332425) (lf 974937)) (node (lf 120409073901723) (lf 864792845361676440) (lf 140202699612319) (lf 3457321)) (node (lf 95119098552483) (lf 106115691405471) (lf 7047258153) (lf 3539321)) (node (lf 837765199746654370) (lf 14832771277) (lf 1974385) (lf 139649520484396))) (node (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 9002857884217955877012) (lf 123709622493385) (lf 8523833407)) (node (lf 1302559) (lf 33539064504365) (lf 15504023779) (lf 3350935)) (node (lf 6641602578041397330052) (lf 9371810785588483047582) (lf 1080992019110461640) (lf 117657945423896)) (node (lf 7449485359) (lf 1008921229187940496) (lf 974899) (lf 1490998)))) (node (node (node (node (lf 1188989885655154697) (lf 139650460008506) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 91882494649641645491191824) (lf 9002984002601856041108) (lf 8389566549)) (node (lf 100615582834835) (lf 31339772813337) (lf 139103322218715) (lf 7584096321)) (node (lf 15101075615) (lf 139100906021045) (lf 9003056068993060733092) (lf 3277151)) (node (lf 1035927981128999074) (lf 1026937276964864197) (lf 130307900350637) (lf 131951865233436))) (node (node (node (lf 918828892453732493) (lf 1884262) (lf 918828892453732493) (lf 918828892453732493)) (lf 1466419) (lf 9076798001593970114710) (lf 8523800631)) (node (lf 10268893333) (lf 101717107974313) (lf 9298154428528259072156) (lf 3277079)) (node (lf 15235063971) (lf 1564735) (lf 62129454243941) (lf 3342703)) (node (lf 8560118009301034123428) (lf 128107668906183) (lf 132507192090855) (lf 138549740404776))) (node (node (node (lf 10134659219) (lf 131955623329876) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593337380) (lf 48933972287513) (lf 8389615675)) (node (lf 1286173) (lf 105016045559963) (lf 1843297) (lf 3391797)) (node (lf 125905692565667) (lf 140200686117047) (lf 62129453998121) (lf 3441021)) (node (lf 1417261) (lf 15906611405) (lf 132507192107185) (lf 1474612))) (node (node (node (lf 117110136283283) (lf 138553766936676) (lf 117110136283283) (lf 117110136283283)) (lf 93696104730989123407855654) (lf 1008925627905638552) (lf 140204243271870)) (node (lf 6375858207) (lf 68723570860061) (lf 15504007331) (lf 3408201)) (node (lf 8412526040113757855876) (lf 106115691421881) (lf 1080992018976014504) (lf 131951596797976)) (node (lf 11879702695) (lf 14295916691) (lf 2007267) (lf 123157516910646))))) (node (node (node (node (node (lf 10872832132) (lf 139650191573046) (lf 10872832132) (lf 10872832132)) (lf 16040452267) (lf 1744981) (lf 2023603)) (node (node (lf 99516339626117) (lf 138554572243056) (lf 99516339626117) (lf 99516339626117)) (lf 100617327796375) (lf 14832853147) (lf 1040509)) (node (lf 1826975) (lf 68723839311917) (lf 13134604257418583777316) (lf 3375445)) (node (lf 96218610196643) (lf 12953559225) (lf 16040943787) (lf 98966515908636))) (node (node (node (lf 110511187435657) (lf 123158187999296) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607919) (lf 12618104422856315822102) (lf 16980549861)) (node (lf 118209782145171) (lf 3825655849) (lf 139103322218709) (lf 3514795)) (node (lf 15100780689) (lf 106115557138589) (lf 1612353544764842022) (lf 3391845)) (node (lf 89464347826474012186542088) (lf 14362935495) (lf 139104396091597) (lf 100066832859176))) (node (node (node (lf 11678236816) (lf 117661166649416) (lf 11678236816) (lf 11678236816)) (lf 12550840499) (lf 48934106603545) (lf 17114783959)) (node (lf 7969822186296669536392) (lf 106115288703145) (lf 1576329145255452702) (lf 3391773)) (node (lf 15235113123) (lf 69823350956087) (lf 62129454243881) (lf 3252619)) (node (lf 1400875) (lf 8560262142083443769480) (lf 140203907735727) (lf 105564659515436))) (node (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 99517816152213) (lf 5973286937) (lf 139104127525053)) (node (lf 12684861595) (lf 846779546229620890) (lf 15101321433) (lf 3359031)) (node (lf 99517145063557) (lf 140200551866551) (lf 132506789404873) (lf 98966247473176)) (node (lf 130304812884133) (lf 132505178579145) (lf 1085498367919587504) (lf 125356405981236)))) (node (node (node (node (lf 11074183301) (lf 116560715481146) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715651750) (lf 1531287650886656020) (lf 1108019663920054450)) (node (lf 7822122132367603810436) (lf 9076653869361651925142) (lf 999920078253867162) (lf 1024113)) (node (lf 12819095703) (lf 68723570810909) (lf 13134604257418583777316) (lf 3490133)) (node (lf 127005338443943) (lf 125907840344261) (lf 62129722662957) (lf 1277980))) (node (node (node (lf 900803498022609028) (lf 138551351017536) (lf 900803498022609028) (lf 900803498022609028)) (lf 106114751766673) (lf 122609976631495) (lf 16443547829)) (node (lf 963870386419859607) (lf 31339638497305) (lf 139103322218653) (lf 3293449)) (node (lf 15101075609) (lf 139101174472861) (lf 9076870068535266394310) (lf 3359079)) (node (lf 92919941079177) (lf 1477237858288402505) (lf 139104127590573) (lf 109962437656616))) (node (node (node (lf 1187981) (lf 131954818023496) (lf 1187981) (lf 1187981)) (lf 12282388643) (lf 5973401673) (lf 16577650871)) (node (lf 120407194837147) (lf 864792845495992472) (lf 123710025162911) (lf 3326247)) (node (lf 55528357437477) (lf 96114251522628260181950494) (lf 7584161893) (lf 3449251)) (node (lf 102816082649251) (lf 1925339) (lf 1144046262788374758) (lf 125355869110316))) (node (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 9002857885867424759972) (lf 123709622509769) (lf 139104060407996)) (node (lf 12684861589) (lf 35738222026797) (lf 15101305041) (lf 3522871)) (node (lf 125906229502117) (lf 140200551833759) (lf 132506789388457) (lf 1245208)) (node (lf 8707709976289488437388) (lf 123709085524113) (lf 974965) (lf 139650057355316)))) (node (node (node (node (lf 1122313) (lf 126456320278586) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 9003002018649834406084) (lf 958549)) (node (lf 47832447000599) (lf 1515577) (lf 68725987057693) (lf 925793)) (node (lf 15100797085) (lf 106115557187741) (lf 130307497435301) (lf 3473751)) (node (lf 127005875364007) (lf 125907571875973) (lf 139104396091627) (lf 123155772080156))) (node (node (node (lf 95118293049477) (lf 1753174) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607913) (lf 9076798002144061571222) (lf 974951)) (node (lf 10330573028832560988180) (lf 4362543129) (lf 9298167940976811344076) (lf 3260687)) (node (lf 11208532131) (lf 7084401006900703232156) (lf 9076870068535266164902) (lf 3539303)) (node (lf 128105521160359) (lf 119310502125765) (lf 9298226494919463764140) (lf 125355600674856))) (node (node (node (lf 1450129) (lf 123159530176596) (lf 1450129) (lf 1450129)) (lf 6863008549520194945170) (lf 6510288981) (lf 974905)) (node (lf 120409073868947) (lf 94905178124558541550665770) (lf 140202699579551) (lf 3522857)) (node (lf 99517145063587) (lf 140200686117051) (lf 57731139051561) (lf 3187075)) (node (lf 1053937981860438178) (lf 15906513101) (lf 62129856946257) (lf 100067638165556))) (node (node (node (lf 99516071190675) (lf 139653010145376) (lf 99516071190675) (lf 99516071190675)) (lf 9002857885867424645268) (lf 123709622493337) (lf 8523604031)) (node (lf 2080595991) (lf 33539064504349) (lf 15772459235) (lf 3440961)) (node (lf 8412526040113757855906) (lf 1581121) (lf 1080992019110461608) (lf 123155503644696)) (node (lf 4228243495) (lf 1080987069898653840) (lf 1007667) (lf 109963377180726)))) (node (node (node (node (lf 92918464454789) (lf 1572928) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783085) (lf 9003002017000365523092) (lf 8389566517)) (node (lf 118207768879251) (lf 3825655861) (lf 123709890977949) (lf 3350935)) (node (lf 10537345169) (lf 103916399599773) (lf 9003074083391570215076) (lf 3318163)) (node (lf 1035927981531652258) (lf 954875284611965060) (lf 139104127639725) (lf 138548935098396))) (node (node (node (lf 148437157003280) (lf 1966192) (lf 148437157003280) (lf 148437157003280)) (lf 3691421747) (lf 1777753) (lf 7986798679)) (node (lf 10268893321) (lf 101717107974297) (lf 9298167940976408625308) (lf 3375385)) (node (lf 11476983971) (lf 35738356244535) (lf 7047274597) (lf 3482023)) (node (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 140203907735787) (lf 139649252048936))) (node (node (node (lf 10403094675) (lf 138552693194836) (lf 10403094675) (lf 10403094675)) (lf 93091568025198314593337364) (lf 5973385241) (lf 8523833403)) (node (lf 10478020865789331144716) (lf 103916399583387) (lf 123710025212121) (lf 3424565)) (node (lf 125906229436579) (lf 140200686117039) (lf 7047028777) (lf 3473789)) (node (lf 59927477723173) (lf 14832738445) (lf 132507192074417) (lf 109963242962996))) (node (node (node (lf 117108525703317) (lf 139653278580836) (lf 117108525703317) (lf 117108525703317)) (lf 93696104730989123407855638) (lf 977398781112287384) (lf 140204243140798)) (node (lf 10551960982613777399830) (lf 35738221977645) (lf 15772442787) (lf 3457353)) (node (lf 1368103) (lf 106115691421873) (lf 16040960235) (lf 138548666662936)) (node (lf 12819243183) (lf 14698602707) (lf 2007251) (lf 125356540198966))))))
set_option maxRecDepth 524288 in
private def p2446945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229c31c87950c6e1e6c31a87a10c66284c266879d0b8619ea453c65b114e1e84346868b0d121a1c3c687970f3a1e7c49d812f0ec6117c22987930f2a132450b493b887e24ec3c984a709e604bc1f6876308ce1e4249dc45f025e1d8a453c65b087e229c3ca844b08a6113c22287970ec61e443c9893b143e129c50e4a1f89e604bc1f6878d0d321e72507c38d082d24ee32d88a70f2a112c3cb84450f26114c3b18a1f0f3a1a643478a0f0f1a1e7c49d84a70f0a19a4336894b0b1a0bac18c83290f321e2c3c3824102a6232250fc4cb142e28763cf8693025e1e3250dc23b044e011a50bc629094e19a4503c5971429229e21f8647114e1e5c22b86970d361a4423084650f261e743c6879f0f221d8c31483f9140e135c2698a170b2e16fc335867d06fe0d7c2f48a1987e2011a50bc629117e0f444d98416940f0fe43148647086e19ec33f809f0b7e0d5c50388bf091e19a450ac5a707a1229e32384cd114e1e7434c878d0cf619fc1068a14914f10fc50b878d0d261e7c33d867f0b8e16fc45a84f3020a229a50bc67b0cfe171c50ac36111d5284e34487a10c6618e431d87950f12133434c878d14230d7433f4a0f8c72196c34784450f3e18a43c94a0d80ae08040234a0b8c2a141a504c3ab0ad60e9a503c10b01b101361d8804d075d2816039845d081d280e2858a01918a09724ffc5c7044a17aa385c75d0e9e1c2a49dc32d127527f631e834d04fd27ee11f87a693f327bc0238365819a0d9417149ef839227ba4fbc237038927d61c9851893e7193c14749f189f2146a4f7c36305c127b6268867e93d705a413949e98fe20bd43e149e786d20dac02349e59052168441649e3899a191c33f49e1869a20c248bc24f122d277e0e582e680ff01fc259862907f2106a1aac35306a927763e189c50f8d276e08089b693b31a343d049b785c60b9c08289b693af0c8c33649d58bf619b24e9c367051d274631489cf89660cbc33649cd8d361a6443949cb85fe0bb43e249c986be0d8402349c7838604dc0e249c586a20a3a4e1c18d008d2706480840e937f08940e149bd85fe0c0c3e949bb845a05940e249b984aa094c00349ab93561f8431087e6936f081402349b5899a10ea0adc15b04e91b1e3ad86c693670f6c1ec8668936306440e049af8b8e011a4d6c5c30cf926ae311862510b126a63528750934f0e94325843891ab2354293475f8e7e1d7a4d2c62d072614724d1c90904c1268629f850a933f0d74324867c933b09844cdc8c50a150d561aa804693331ca439f870c932f06344c7c98f06b226563038292932707fc4c8c105008d263e1ac828a931b088c0c681c293171a9437046c98d521b22451c8a30e4d26261118046930f1d6c393498582b2001a4c1c15704dd260617d881a92ff0924137497d8b5219aa4bdc3fb083524ee314893a92bf18b430484f912be10724bcc445081d25de2d2823107da17b24bac647086d25ce1d2853492e3092c4b7c07704e125b61148161058e06ea4b5c96b045208b4416496b8f8e08dc3e849698e96196a4b3c6270b5e19aa4b2c47900f2031a4b1c40f12c322dc3a5495f80f2001a4aec3fd00d5256e414812f10dd25663f3856d0fd5255e3d5812f0f6925560428479018d254e16482cb0f552546315863110bd253e11b85ea929b08dc2d085e69297132c33489498b36244a4a3c10d01b52516042860704e1250e05b89418dce1d8435f493f851a0a4408780ac927b12a420d493b8cd619b42cf88be927312cc3364937894e106a49ac3f9087124ce125807d04e124c603e8006925f092c00346ef8d521bba496c72f0a4924ae1fe8006882322fc27b851f07361044491860e925313d42b28530924f14944698748924b0e6c491c24b0492001a490c10900ca02aa48fc437086a192c1d446ab8d561c4c213491d82be05cc003491b80fa24660458006922f0944003491587f210da489c5ad07a124462f78894921f12b424f83d0921b114c423490b84be242635486e4920f0fe421949058dba240e3ad86c08d471d74351870b0811240647286e291ff147428d83db073d23f6096804691f7152c42645df8422177c2ee81a50296146a47cc6410a491aee01a81ee8d3f00fc34f86ba91ef0464095804691eb053412e48f3861a23c60a9825c91df04fc0cf47418d561d042fc48ed823a23ae098804691d31b9432d86a90ea9239e0a8825c91cb1a9c38748e38482097a0edc1ef03da04e40ed48e1893612941e847598eb61d6246fc16d02b6001a46ec8d10e91236e163838a91b3100c30748d78c82053c0c185070a4a235639288d38ec21cba468c7610dcd233e2b78239038a01542f64179800200140bc46a18e961a84466c70908191bde3a6874f0ded232e120823f101a0d9c3fb48c984ba231e28388c58dc2230e39f8728918308fc12f46f98d521be245fc4a1117b12c41e848bb8dc61a9c387840c91730d741b38336916f1d6c38448b5893a12ac1e848b38082010c1b848b18e9622be35087270a0922b6253866891570ca433548a987e608e42f548a787e6011a452c75911471d6c3a548a1893a0f4244fc74b113b1d6c36e416f82c205bc2bc489b824e045c023489982ae059c00348978ad206440e1489583061492449c4a3096a0f42448c393082d223e44788790a8a21ea447c54f0a7e2202446c157000d) (q (ReplayFast.packedGroup 6 0x8dc11d82270f521efc3d3804706aa27b632489ec956b1244186845f00e60acc348861f104e2ad412f826511c617dc11f8153029a202438587f310521eac2c68591105a15bc34388310c920d9c33f867d09c213442e385ed0472011a55ac45f092201cc30f88ba9567193c3074ab18b0e075a557c1cb02912ab62fd85fd031e17142984aab84722aa601481c2954f17ec2fe85c30ace14c2552c29f0fe51d1e01581c28d5b1d1c356496192c21022551c6450b8614ba550c64509fa183a54fc5fb153b169c33449978582265a547c6190cba1994347858d151d2a6e114838a818b014400480c5005d2a6645d825e952f01d420644818c5212cc20f841907f2120254ac2c704d92a4e1818830952301bc5464a8f8bda222218dc247063609d2287c5430a1e28ca546c0bb120a097a545c24105da097a528c62514a12a2611f8280950f1284247499185220a3c1048990950b0d6c02344218c6209cc306841c883310642ff84209507186c2fb86650d8a141a379c23f0de52a060a8823f04c1238e17c88e293170aac13246d593161b52385c61d0cca1c2c2064a7f82a221fa0c4c189127d1d7e04b864304fd1ca6117821f008d1b163af872888c7118c52a46a98d521b1253ec24102a20abc12d8a7b920a02ea53cc329010a09c253bc6190a1529d6158865a93b318644ec865a935326a436a46a58d4a1b52539c8dd0cb529c60c8828c94df228c5054a6d8c7229ae350865a94d3158428d4a6780e22952532c6210a1626642074a63814e0a42530c63b100d240e48187088a1f143c52fc9870da52976052843894b7125452cc4550815295e052828e94ab006405d4a538c6e2212528c073081d293e31b845b149b152432d4a4b817e06ea524c5730bd90d260c4828c830306041a4827c948f12542064a458ea61b0e39186c294870e5c28e4a418d2221da51fc2f5048223d251ec6a702d6070428d851d07b600341cf498582d6261247ec11b11f928ee0528290947313d432583a50ac614d251bc641030609f213bc565037909b6136860104ed28d639385069467150c513c1830349289630c83b713b3227c12e494d894228924a5c62500e60992491c7610e2505f6126835105c505de0bb800302f91bce30f830d04b90d3e01f834f0d6e1ce4379479382d6070220ac1070823015c02343b7876e184430c86130c2a185c3c3879f0f321e4c20884a7117e1e5c2cd869b144e19aa208c3b70c2e1e4c30c87870c2a1e64208891d00fa0ff4308841f0a2e2762208c3b70c2a1e64309879f0c321e1c308841113b216844a5879c88230edc30a87990c2e1e4c20886190f0e0e6c49186130f3e184425384150f2e09d4194894c93b30edc309879f0c2219a2208c3b70c2e1e4c30a87990c261e7c30c87870c22276428f86030c1213e4208891b083d27661db86170f2618543cc86130f3e18643c386110b422762513c3290f1928961fd841e93b3166c3ce88bf12971a643c688b5865219b2453c4f50726158c28e439987320f42353c62d02d60e6c28e43b7914e14ec3538797076e1e442ac879d0a921e6c2a9879909ea23ac3d0855f0f061a343c68687046e1e7c31385a10bce16f445a866891d7170c322852f074e1a0e266867a876f1a9c3cb88a70a760edc3cf868f0d0e1a4c3ce87a10f1a0fb41dd879b0a961e0c4ff88ec8777170c32285eb14360d842688682876f229c353879711d611bc29d894b13b20eec1db83ab09f6289c514879d0a9e1e64313859b0a31252e45386a70f2e22d44a587a10d121a343ce878d144a1e64515c6270b4219a2512c3ed0a76155429f87830f3608dc2f585c511d9252e45386a70f2e14ec4a587990a9e155429f879d0f061e6c1f689ff0b861914454867d0cf6044c023494b914e1a9c3cb86270cd219b44a585a10f3a151434c879b0f1a28941c0867e91d7229c35387970a7623ac3ce854f0ab615143cc87830f36289434c868f0d121e343cf87a10c4e28ac517c62709ea17242cd85310cfa162c28d818b031e0d5c0b281d491d7229c35387970a760fb44758a2f0f1a1a4c346879f0f4228c445a84f309a2132c50683d10b4e1792518c5bf145128be08e8a1a91d714ec2f585ed0afe23ac3cd853f0f3216843cf86870d261e843c68a2d823a04c44d748eb8b8a170c3d086870d1a1e7c3c688b509e6041c4754a2b916a252c33f83810cd9276645386a70f2e14ec4ec83ed0f3a153c2a287990f3613d4513852f144b191451249d9914e14ec515879b0a8a152c29f879d0f061e642ca85ed0bca08dc2df89d90f1928ae453853b09f6289c29786450f421a24343879d0f3e28a62cb85e4944f16f42e4879d144b1a243d04a238b7a13ec2974a2189920ffc2194a1f8142011a50ec3fb082d285e11280469427165427b85188d4f1a5c3ce86a7129b1a6c3c6493b81061072353c6a70d221e7a353c8a70d4e1a2c3d046a78a7624ec2e185c70b7e1e6c2a5853f0a921e0c3cc8791046e23dc2d086270ec619a433585ed117e0bac18c832907aa0fc43c9878b0f0e0f4402380730482120c1b0825f0cfe1b8c32386a70f2a1c3c4bc493b8a7624ec33e86450f36152c29f8783129a1e6249dc53b06be0d840238a1b0bce17ac2d083f10f32154c3c848a7914e18cc31a86370c761e843cd878912761e5c34d86970f1a1e741ae89ac9277) (ReplayFast.packedGroup 6 0x179c270853b0d0219ec32d833d0c061d242c58761038e1bc416b4037921e166418f81cd006e162c11982210c16011c06682e6946b1d2c45dc75b146900de48781cd03da0c7c01b40e981d204d43e440e98e4e2bb4203861f0cc2207c34886870ffa21dc14f8af10eee01cc07488131176238a074c4bb06ae04940744af18cc226d2577c5c30bcd2bb622d8457109110ee2e4867c886b10d4302843a8e73192c1d2843a8d6f1ce435b40e989760cac0748115008e07241724a618c6a2982575c45708be1dda574c14b037d2b9e0a887ce95cb08fc51b4ad9890e0b8a55cc6390c761fea4bbc29f05661da2442c5670b8617aa393c81f0d221a3c34387271006201c56087fc8e4f1a1c3478691103e04d439387d50f9a2b043e847278d0e1a4440f84070cc225dc44284bb10ee1c9c1ea83f1096e27242418681022a26ba393c661080e1a4455c886f0e4e117c4da87768e4f1a44118868710ee2b6414f863b0c3e196c3a4874b0ec21d6c397872715ca15cc3da815115ae198c5054ae584622b642f585b90b86148c4384ad98a7614fc2f585c310e1221655c829f0c761a1c2038ac110fe2b641f68231145a14ec4424ad98d0e124424f87a1025e2b6422f8780910b0fb4118823f0c3e198451685730ace1efc4428151030604a43d084bd061e16ac12e85e90db616e4496c76112592b8e06e84bc95c30c3c56fc07515312b6e2df85990bd12b661878075047e0a7c30f8a9895af08fc14f863b15a315540a889d8959b1d6c36080b69573198420386910d0e233c4bb4a5392ae1c1a4bbc68f0d2221cc11f829f0922187c09781290efa1e740398ab9061e097a467c2310b4a15b42f6897707e212ec43b8115119d03b61d28432806f00dc07689b905cd0eee039840c826b04d41dd8a53103d2aee006851c94a71a443438877025e1e02389c6db0ec21c4c2124a3f831a0a32516c5eb0bda289e1ee89ff8afe0f424dac121025e12ea4abc7610e2610a2479c68f0d0e22223bdc63514a51d8e1ec83d5077d1d361ad8359008d0eee09a8abb13fe1d8c566859107761a3c097877c8de7152c3a64591853e0ac43d343bb95762b343b189ff026a164456f83ba8b2313740a689570ec90eee55d8acd026a27fc3b185910776187c1868ad709ba097436e875b0da61bcc2b688f312b61de23a6c63b11291bce1f686f3145a17aa379c211025e1d943b48a270ef50eee2b383ba8b23187c1868ad7092216443a688eb0de61ffc2c988c995062322379c30d0c3e18ec11f86f313b2116c42588f38b26231a475c153029a1eda1ddc5c315a20eea3a6c56109ea23aa2c8c61f061a2b5c4da8a3f0e921d343aa87610e9e1bec378875d0dca2b6c22d859100ea23cc2bc8ad915bf08fc56ec12f0ed12b66186861f11ea2b642ca84f70b16071c56e8681067a0d5c3d4865d05ad2b7627084d1143617a2479c30d0922187c47985f7047e090433287f10b1a0d5c2f284e10d0123ce186861f11ea23cc56c87b70b2a2b442f24adb8f5e1fdc11f88f4947f2b6c3fb863b0cb6111442389fb8c8e1a0a4dac61f0b7e27ec36d86dd0ec21d6c373874b147e2b6c3fb884d0c7608fc0c183a90cb60a0421f8445012a211c32389b495b7116c527865b15a718ec4004a3f95a61eba4fdc30d0c3e28fc03a826504be05344fd4a3f861a187c56c814d147e23d437987f1047a1e241ab831705c6034c25683d095b3243c3c14ad7825e2b5a47dc8fb0abe15243dc4ad78a761d942af854b0ee21dec1f683ba95ab0f741e84ad3949e1ee247dc8fb0f5d2b461f984e113921a02566c76313fe2aec09a830d0eda1eac3f9814d056218ec11f868f105a2b344ec85550abe152c414882110560fb432285c315a219ec1ee859509060f42566c445104a191c266867f0cf6083447e476395761d8c566836d11f92b4629d854b0bca170c4154acd957627fc3b1812f0f56192430f867f0cfa13342418825158e111415884910b7e170c1e8882b095a152c3c6807514d91d8e32489ff157604d43b6876506ba19fc15884910c3e13342418775088a1a3c3be867d0b8616fc3bd83d10a9612b453680750ec527fe55d813513fe1924566876d06ba138c33f4989846a2622567c6490cfd2b36271812d0c9219fc565c36d06de011a4ffc9ff026a2b2c347877c959727fc55d812f158d2b264918748958f1a3c41649ff957627fc560cac1158b0d7c4764ac38b7e0f42560c4e3145a1a024ffcabb026a0c34248861f0eda1fcc14f823f15821e3403a825f0dc61c8c38789ff07da208422d840c93ff103422d88210ae627fc47e4ac1826a1db40918aba957f17ec33d4abb8d2220e2384c75b0e12102255ac16b000d233e02385c70bce17a42b683d507e912fe2b68518897712fc1e584ba8f27008c3c941358166117c03982b3156a2aec30f8491061a1a4434788730d0e21dc45d825f04ca238c11e85f7047e052c0a9814d10261c2c3fe886f0f6a0d442c68649046e0b041c5867f119e0a3c18b8111026922ee24888ba957b17d454c4abb856601cc22f84910c3e22ec2c84ab988be01cc45d4ab789ea2a8a2c8c30d0922187c12f826511c608f42fa85f7047e0534385840d0b1a164438387090ec21d6c389874b0cb61a1c29d8ab71032200c3dd888906a21924160867f051e13042668095084e21a255bc4ef0bda))) (q (ReplayFast.packedGroup 6 0x2e163168393170214725c1c4cd120d2e062fe860908392dfe2e5867c96fb164c5834b05960a0a02376c7190dd92dee0538401134d2de6223840e96ef111c2064b758b4616541e84b738806092c3074b7190920e9443145c18b8217a25b7c2d304d92db64278869147222020c0c24303012dae31d87f496d316fc33d4b678ace2d9632684fd032a14c25b1c0a9008d0be617982f90fb51b661218a36843b00fc36c821c96c300641d84b5f88ce21125aec4f50ac6146a5adc3ff0c1d2d6631588b496af132c1e84b558ada0e7a5a9c62f10f92d3e0a7855b0a0d244e4898b4e96a30f442d3882c969f285443d4b4d8fd616843f345af8b5216ba5a5c639084d1f3e3e885a10f9d2d263ce85a10f312d1e315866d168b0ccc3c74b4384822c325a0c63b0fad2cfe12282bb04dd2cf603d8087000d2cee2d487c89673091415d82708b5f16bc43d4b378422069259ac5af0c4e19c2545c07315152cce2d787c8897f13e4003438f871e12fa598c38f0ac61462597c3330cd91c3e285870f0e552cb60bf809505292b9e0a68ae69657240422c4b298dfe1b82593c5430a0d2966038849514b2299a37ec9870df9296636088b714b12c962cd83d08173025405c4b23851a0a440878b2180ba02b258fc9230d7d2c7645b840a948f0174003445988b201c45234b1b8412066a58cc865029e1f2a58bc6410306150c2934b15865a2c4e2d4866e8abb00642ae81aa962328543e84b0f8b66167c1e84b0d8c4a01cc12f4b0b8c1210ca584c5b307a12c1e0a78506960b1bb438c842896072c0c3c282ef0f152c0e17883050f892c0631e827c95ff19142e4852e95fb21bc2aa87b495f70fcc2f646bb863e1aea57cc5c909f6162a576c25515da0f4257bc23f0e7e097c57ac89d0dd12bce3fb84670ed11e063c0846710a52436579890d0ee12bce22784670ee92a3e536877708ce2122536c46508c21dc2517c4f70c1d27e6126836705d1224631688908eb70f741ed841e845f09341b382e0819b0c5410f822f01991d5e30382e28e8b18b428f40cd86aa011c06682e48e87094c173473f847e09fa29bc23f04f914ce29986030a6d035e06b80068e6716641e847238aca28ba38fc31f13f11bee30b8a6c8deb190c54746cf8dea1b3a358c6f50d6100fe38f803e8d5f1c7c35746b38eae1aca36bc6fb0dad1ae63ad86b881ff1c8c07f47198e461c62380c7230e011bfe39f87328d971cfc37f45f98e8a17e235cc7430bf103fe36580fe807f1ae401f46b38d6600fa35ac6b5007d2b86310850a945f19145174a058c4a28124fcc24d13f12b6e30e89608d4318943504abd8bde2af2533c45514cd29b62228a6c918f186c46348d78a86235a547c447151d2aae2b98aaa950f0fec5434a0b8a7e282a527c617149d27be12689ee92f3185c4bc49fd848627f24ddc56f13752636160898c934318544d04aad8ad22ab2542c3671509229e31688a6929b18a44a649338c6224ca477c20311dd2ac61038ab095a300943a64acd8c960e942974a8f812e109a35bc6b7007d2a16324868493db025c408401f803e06ea4eec183034d1d862aa855b10f51bc63b086f09327015c4c949b589f20522471c6e30e1f1c8c3878a50919f132c33f48cd8abe196a373c4cd07da11bc27942218466088402344bd800e26e409ac1cb05c100de09a80370f9112ee12687c7058609e432780a513b9045611a8223022a011a01bc037080e198437384bb097a207a3a7c44508be1dd236ec64f01520a3a25ec9ed0cc2101c25d84910c3e26d436e8687097a138c4668acf0d0e1e04159874e919b2b3c3c088ed08be01cc1598997119a0254566475d890619fa3a7cadb0d0e198420384bb09ba124430f878111e620743df8a8508be01cc12088cf157a2b4443f44bd89760c541268ad911da12f40e486df87ba0f7c0f646dd8cc2101c25d849106a22b6c1a8835d0c3e1a1c4798781103a1d3422f807305660fcc55e88e30dba1b7c3ad874f0e961d7432d853b151d26d6330840713692a1656d861f0f7e20743d08853056201d422d855f11c62af4474472f8b8e17a2393c7610e5e148a373c72702521b9a4f6c231043e08bc54289ec95bf0acc158876493db1a3c023868713da2222487c45b109d1b9e01b8727121e1b9c3478ae110591b9e3738adf04662b1a56fc03715962b7a504ca090a611b9e3738ac695e30934576c1cd05c11b9e3738727121e00dc570c687106219242df867c8dcf1c9c01b8ac7121e1b9c56fc68710611b9e3738aca8e4f1a3c01b881f0d221a1c393835d10ed1c9e09281151482011c32487271583171c33e480787aa0f742f447278d2221ca372c15110f500de09a80370f9103a62a9865a806f03a4393868f0d0e00dc09486e510062b04403496b8282183a372c96b10662b6c22d823f053e124430f86e515be0eda372c23f053e187c3aa86fb0dca097c03a878e95b70c3c17c878a92d72b6c4b58ac110a52b6e18a888906ae138c476867f0392181c170496b89222b0422d823f053e187c57087a0914b229433246e787e62b6a01bc6870d1e03a439381350922187c3f9882110620a7c11f845b006e2b843c64037847e0a7c31d882d0c3e243c2df80371012197417c8aed12d608cc11087ab008e157c268865b0d0219ec3a4833d0c8a1d8441586e7146d2bb62df859915b6) (q (ReplayFast.packedGroup 6 0x165c3374c7f8b7e1a0239dc03f0e7531f600c87f698f70ae43d34c61916e31825aac51f0a360f645aa4c798b2a146a63bc3dd18dd06e60dc85e698eb034c1714c738b060b82638c66b0ce231be2518bae8d7b165c335409b8d6e1af404d4c6d8c8a14cc29784fd133e2fcc0cc4aaf8c2a228e4518b069283250413f415584a613f40aa8aae8e5b1bbc39647338b561cca635c49500ea110454c4c6981a6123a5c0c62d17021462633c9f5072611e45c04c658c5212843344c638b1a16a428381530fa92eb614e8bac947b17f451e4b278c462c9a473c29b11cd2a063118a8097170acc5c54a8b85562a2a49bc3f9126d316631f8c5898c318942064c5f8c42103a39fc29d0e7d2eb63128bac973319045cc4c038c7e255a11ac2c10469291e2f98c02947b182452349318c6224c208ac2c10229262e180898a897b0c7c25e49258c5a249209ac25302691e4e3c98a3c98270b046094c05853e3012628c6270cd92f2e2218bca91cf188c4734b7d8c362df2540c29b15012e2e1208b8a95171894545401f8456007a61cc541187130b62b88c2c926f18a449b4c338c9230ca534c4f514d12cc627a8b30871f168c1c74b4b888a2d2a588cb0f1621276e02089da94c7193c5314c438c9e310a5f2c2b918a12f7e2b38bde8f9f16845f245af8b5e1f3a57fc4fb15fd31763018205041a162a62dc1c905c11b5636a825c978f18842218527178e103a62cc4430c42150428587250e56248c38088e508520ec42078095002e01b40634c5781022fc60b3827281632fc40584c55839a0b9a390c3930839167e2cf866a889b025c22680b68d8b1b14332469f8d3e1c842634c5386aa0b82218c3350b3e19ba132c431085a0f0212dc25b0be60992626c6030bf6146a617c2b30fb92e960c8864d174925ce1a8824d0519007e0b1801e8903193c08442358ad619340c883a5090214d411a822318990ef621e83bd086d12060c8856b090225ca3c9c5710f2512063058603032215ac61740898112120208ac115024a1d325d2c5651749314615987a4989f166c3354c4d8c161b72609c98d031a088c609800b0379304e021802f13191b763a686dd008d0706609802f03810d8e126818d06c60a32523c417083600445234c4b865e12d43374c498c1a10ca497c62302a6163c4974a9b865a2a6a623c2b305521f5a08ac1150715296e0388a5a831300140c44c458eb21992621c401014e10f2620c31f01a203ca61fc5410a4d043e148810f051930f6202860e987709440564c398c42141261bc3fd113218341394c35883a106c1ec83a0986706341b6828c986306f400581c28313093c0c44349849e0d22084c065021130be14681c300521d32616c02302d607124c1c249130530ae55886849853091c18e82e2984f12443364c2587860f6c1d14c23874a0f12498c931083530861a8838a95830d7c560492f8a7a141a0a0c141125d307e2bf85d2983b00ac0e24c1b80520712084c109015924de2348936983313ec2de8538982f00341d14b7196e21ddc42b87b5182b21bc387c45d0aae1c3a609c1bd00a60702608c07500de1dca607c30f060220ba531c25114c526565d38a2b05d6124454c428b932a0a2a606c6970d1221da597c62b165d302e080841098130814104814892ff18bc0af897e92df092c164896e80bf100c02f848e980f05343d34c05847e18ec4ec4a998c4a2a62601c5f5146b28d432d4be78c760a7c11f830b17cd0a4e166823504461d3402380a10525259604e896498030294327846d12692ffe095874c97e719145f94bfd8b1a2fee248866e935306944d4865a943f193450f4bf98cb62fde3a58bf5930e26825f9c5cd06be19f24d8c2c513612e0e1d28b8297e3040c063499b883601b44cd826497df1d2c5f6c9870a1522b631488ac97d70a443068974935b19144d64be9899628525f3c15313b12f962b08be389ea2f8631385188ce312d42d3867097bf16f427d8acc97bb08dc16381bc97b716f427d853097b3189c5d34a19910a2f5c50c4bc386ba19241c58bc314192ade2b08ab693eb18b44fa4bd78b86191433d81130cf92f5632d8183124d2f4e50588a39146196a5e8c7270e912f3e32d874b130e2df25e6c0c504e52f2e320809708511bf628286fd075d2f26302841c978f1bfc386498b855601bc53d898a978b02b414a4bc3820e19fa5e0c3f911212976304860314b9108604284209287093c326819505291cfe4a1873e977f10e4219811100ba02aa5dec081000d2ece5d9851897770fe420b4bb98106107400680c6976f128420d4bb5872a24ea593c151164d2ece009839e91cf08fc4734093894219b2048c0910002024a38ac8b70e292ec625183d08abb085c2ae4baf8b2e0f425d6c07315ed2666282899908112eae36a855c97531d543548462963f109c58f80b6974f16843354b058be617bc0c18b04924b09cc4928420974b13d429a4ba38c1a106a5d0c8d30a4d0c5e17482e1062e036a0ebc20303ad12f625e8b9f84aa034417146ed8ebe1bb437a41d7827e075a50bc239142d271612689c4973b025c05b470f8c4205443874b9b820602aa5ccc183146e2e5e2948b958dfe1baa5c9c4171723106c5c7c01107412e360a08198971701bc17b861904bd287e161874d051a0a3c0cb8a1e9713091415f8290970f053c10b858f0a1d) (ReplayFast.packedGroup 6 0x21ec3728a64915b22b44418cc1110d22b623784cd0bea189c4f18995075a22044018b6d05121ce2442c6390c6e18cc435886710d2159c2e183ed145219ec5f48a8e80a71a4c34c863b0c7218dc0448b5b016609643198053110a22b4441886b110e24de2e189fa915b18dc05982590c6624dc31c8847196e21a42af8019094e18a4456866d0b520bac0d587ca910b18e431b8633110a217c441886b08ea2e0a442c6370c66221449bc4cd0cf624dc077c62901dd221631c863710aa2ae4433886908ea129c4d683ed06da221420a84f280a7014c5b884cd1782217c4028883110e0fe423484f50ac2170c4ba8681051214c25e0c4cd0c4e19ec077893790b6170c42e40ef899a0fe423484a7126e25d4008866d00ba03bc0464b71874e219c55b886880a72dc42378c1500a62f044434c1599b2216a5e0c46f094e2f025b8c85510d211d4029c62d07260fb42b683c9077e014c1d583f9099a308c20e897500122cde02e808c80a7229c442800b00a52a3e2e185670bc902265ad808919b6209c547885700e618ec3fe863710e21ed431c80b30bea17bc655886f182a2bf45b88151109209844e686e10b86159c4d686a50a660db450c817f166d32ae22f863b0ffa17d447182eb06020bfc17687970f9a32ac4094cdb81122d6c34d88230f56336c66ec691105d336e0398639104a18dc41584650bea17bc66d882902a21554387826110421a5c37186e1105a239446185c30ace0eec2838acd092216342fe866899b711942fa8cdb05d6238a66dc6270a061a5c4f2866a99b3215442e8cc1874a2ada655cb3506ce12d42518cbc81130224655882f0d22209a655c08915471a6c547c69310e910662b38aa2872b0e5420c498b8ea61c041d84939849a183a044c0890f590a1e63483d08113022431b8caa81130a1c31480b30bde2a3c0448cd710de209c4248afd02a200644c587971272330417581ab0f99335e34d881e96a320b42cb8b50811302cc547863b0c7218a431984f519ae209c42487fd10c600641fc860f049a093c1288813000e0bb41cd8a9101121e5a66bc4f50c7618e431486330d3620943f983f90c1e093c128800707361f3c66ac6971059334e2af855b109d0a1e1438ccd8f561a6c3da42878c6e0a1c655c82b09671a6c43842878c762d6c666846b07f218a42fa86330bde0e944d3890709a6333c66982870d3621bc0a8899d09661e5c03782610dc2230c65542878c5218cc41487f302a2267425883d10b9213ec29c82870c1d334e29d85550ec21ffc668c9ad0b860a242994ccf874a0fe465d856309622bfc1e84ccd8c722f7e412869b10c50e361c683d096b718d4421438f97be189c3e784f5071e0e5c1e8891716b5332e565867f0cfa135c4d74cb58bea217c22e8850982b305442b4bc39786267a3dfc6350f7e21843ea814d196933262f781510bea280a65cc5f510ae32e45028856998f04dc0cc41ab829a084c0d54a918bea17bc5484cc590ea1f34196866a9987025449a4cc1866a24e23d1c8eb15ce1e8a611c4a907230fe465d402380460e446114135826a20124dec9bd105e0c343e34c0f981e1e7c181878c95272a4c4454cbf95b20f4265ecaf107a1117622e88e391c62c3213bc98504ed07062b281c08023105c008841a971f105c20d89b3171d070627a89850f26070265ac5f50bde01cc65a85ef08ba0eea656c05500b6070a231ccad08c526762fa85ef083601b44ce4cbb88d6224265cc901161932de42388550e1e219265ac90104c132ce43c870f10991b5643d86d5109d2d3e2f7858f169d1b56387885c835717d42f786d5035532c620d8011122d1f4e2d787d30b4a221a657c0bb195b24141304cab8bde142a654c74b116e2942653c2a90ebd329618588c0975b025c5d64481851a12041454c9182a23242651c24304f9328612282bf04e5295e0a6825a8d6b193c52b46ad895e0c8c337401d803a1ab435a4c9f830607b2647c16115292c061218b009913096c24882eb0cdd28d622d8a34990f261c61c4ae582a20a6c0d34a0185362b92492c0851249277e2b7816917b9260e64386e09287124427948f382a22804593431f858e18ac4c142838fce15543d2427b90f205443f441ed850617d413d41cb881e20d201cc1ed0d2600e440f40cd806e208a060c64d032a00144a1828d018202b201cc253039600e418f800313be07b40668c89191e23ca64ec7b10aaa21621bac905016d014e029802c83db00e40e5800313be0c7c1298375193e327434b8699161e19bc0f684af019a209a64fc31f110e2c3c33781ed095e03344e6882c993b1a64344882f191e222a64dc2b505621f6a64cc693105104d618187f280730c7c01c813482ab062c0aa4c978d261eaa372c7bb0dca1faa3a1c697110d154631489388a8f1a64443437584a6072c18f82e105ce042c01c800313be088464441e9847e1d7a01cc1cb0006277c18f8253007200d41e8835513ce13fc3a1810b0e3e0dd4604820d03d2162a29ec53d0aa221e42a3887a8aa3150c2a888808a7b1edc3dd853d0f712fb65f686d2992b19ac1ee866c96030d345804c93920a096a4efc31f01a626e44ef4c918c32291c1304c8f86ae0b82646c4af0cd9322e2f583d70bcd322639981ec990f230c5054c8583a61d0a641c5950b7e17a262fc45b18bd268e4d187549903)))) (q (q (ReplayFast.packedGroup 6 0x15ac219853515fe134c27e800700460f42259c4b3103d1efe2b284f50d4e1efa259c637139a2134259450d918a1432426c63b109a21de34d87fc909b014c5ad87d30ad2170c319819117b6332c33d823909a6322c1e847d38ad2170c55c8191135a14cc5eb836d074e285c50c46558c7218dc3198ab910ce21ac0c886548f7f245c30746d58daa21ec2a9884e8e1f0d9c12682948dab15642a7884a8cab0c04176879510220d9c12686550da91b961cc851c8dab0c8c171465582120a522d7c62d0381014e02987ac88c70c64044cb8b1015014e029808916b62b140448b5b13c60eee31c8836871f1a3c42e427b958a278a130c06701b106ae25383f908d2183c6588bba811317d40d5807308be1b5404486910f2e12641878a98811306ac22f80730c7618dc02985f50bde0e3c2d7808910e21ff443a886f15fa0d740a889ad04c221cc37186e111ca230c1dd8b4f0a0e12443e6858d065a19ba044c63703561b542d7827b071e117c31d80890d2e118a13dc07304b217d42f7827b0e1e1e6a044c5af071e1b540d580730c76014c12c85f50bde195404486970dca269c387cb2b04c116be1c781ab08be01cc31d86390c6e014c31985af10e2218c3fe887506ba189c4cf867f0b92134c1e88c950b5a0bac3348491157916be1c786d50356014c3878a9108be18ec34b85af100a221444345af80e617bc2d789a7109e11644818a668e1f06ac5488503071e1b540d5845f00e6014c2fa85ef19520edc24a845915321c44185890904c2052c34b8a650fa602245ae8627110d0e3e36a81ab08be01cc31a85f50bde21dc44587a1092a116454c871105d624241c78a7f04c11b5602986d50f7e18ec31b870e8f7f18d452046d5950a014c0d587bf14fa21e4203863b109a1a5c36a88850fe92a1653e81ab08be01cc02985f50bde21d44378afd065e0544542487988be01cc31b82590bea17bc441887904f60cbc3298a84909b1efc31d8053109a29f43df81ab08be01cc02982590bea17bc19786970ca62994044887b0dca2a1613086e30dc2239446183bb17fa141a53ec053150a29f443a4a8583562a14548c45f00e618dc44185af0d2e2202542c7bf0c76014c53e884d909a201253ec32f0c4e19ac3368c950b362ec23dfc1ab08be01cc02986350bea17bc445832f071e21fc0a8855504c2303437186e1111223944618c6317f60eea1c7c1ab0c6a101c313838f10a619b44b384910f7d0e3e3bd86350c7221b45308633071e303444448578abe155442541ab96b618ec31b80530356215c42d87f9110a1a5c42e4a658c722ae444288688e1f1a4453241ab83562d6c31d863700a61c3c532c8710ffa2214510c68f10e51c3e34881ab96b618ec31b805303561c3c43a88051106213644287428e1f18ec31b80530bea17bc31489cf0e1e21c43fe879710de2bf41ae806f02a226b413088730dc2230c5a785070b1a3312387c0530c52273c31d863704b217d42f784650e1e1a5c231884d04f61e6c00c806f195d118e02989a700de118c2e189ad133e0d5c3ff87f70fe2006417b8a7c88c701bc12c85f50bde213c3728462934f1e743c4888586ba26b2387c0530c5218ec31c863704b218cc387880110f209ec433835d133e15541fc846b0cfe267426984b10d2e2b0c440470f88ca014c31489cf04b217d42f7865507f211ac04489a7012a1a5c372879d00de0dd413046558c722ae41ae89ad0d2e21a20d5cb5b0c7218dc02986330c5a1c3c32a863b0c7218dc02986331442119444281aa9443265443888630ffa0d744cf867f0b92274e26983d0835718b431d86390c6e1a5c5b883f903562134440879b0032168454882eb0cd506ae029863309ea06ac307884f10061e74126801910320bdc54849958c5a12c42d68668915b17244cf48858c7618e431b88850d2e22b44008881133e168451585bf18ca22f2456c39309ea158c3e789f510d225241fc84a119752216438886307f232ec2508cce8e1f18b431c86370c66273c32ac875110621ac1fc81ab0e850f9627c860e83572b0427a85c30ac2183c298899f171902261d285c30ace31b2029c05301122d6c31c87b3099a18dc3dc87ab0c6619ec2e186990f75014e32a863b0c7218dc0448b5b04b217d42f78053105620943f984cd0356208c03983e5105e1c3c41080190d1e20b42e18a8510120be45464761849a274a387c1ab10460f9441780370c722094266863b0fe618cc23784f30cfe0fbc56543e58356208c0398639104a133431d87f30c6e20ac2fa86330bde19ec33f85c906ce20241f2882100321c3c4148627151a0bac17b8c8d0f190f961d2846f14420f4425583e509e506ae31c88250c6e20ac059825901de20bc34789371059014e2fa805303560c0c471473987da2a3a076c46f01d906ae04480530d32101c31c863716b618cc39c8761099a06ac36a867b0b8632ca0d5c6370c72101c3b08073035616bc49b88828b5f17d431389948357140c31b8639080e1d84039863b1006334c443884f0c4e00644f1836710320bb455e81ab092216bc334476196e232da39ccb5b0112014c34c80730c7618e431b8885099a11bc4568761100a220c4438567074a334439c4761811211bc5ad84cd00a601cc31b85f50c6619ec3b083ed0b8613cc24884af15320c043cd476184b2014c34c80730ec2) (q (ReplayFast.packedGroup 6 0x273203fc2ed16b618ec34d89cd0ffa1dec409405b8abe0ac4664405396b618ec31c86330d76014c02d88250fe6133403f88fc80b7016c0298b5b077624dc2a3407f8b9a0db4342405b80a61aec5ad863300fe1aec029805b056218e408f869510c9047e5ad8639046a0e3a02dcb5b0c660c0417f82ed00b601fe266867b0b9a23f202dc6390c662ae43ca87cb102212bc21883670d5a233c58440538d760ac431d805b0e8620a42aa815100a606ac08f87f280a7016c3a1882902a2155415881ab00b61d0c41481510aaa209c31c88250d760ac45ad863305d601fc41184191042014c39588e5026a1a5c248882d0cde170c22e8b5088331d0c41386bb0c72209431d87f316b60e9452e841919a901fe1758639104a18ec3f980a50c660fe4314807f086e26743c6816309a612c41858367197a12ea3bdc3671359016e3a1882719ba0eec3a1882716b6140c3138697105a27942e1805a8e871a6c41c471f8b861d0a08fc2f9181e26f408f871e8e87168402d45f58c5a17d235dc0230edd1a562aa8cc88cab0b140c8828a8beb0e6c49d429383220a4a2f7c4d7008d155e11d85ec801b10740068c34896702944e2445d89a619ea02dc4f50ac21f3c56685e50bce26cc02d83f488ab11b403f4449864219aa13dc5cd096509862f2825f80b6179a11acab70b421f3c1d383b5151d06ae2fa85ef140505560aa844108aa211a0aac85508922112013c027008d04d62f7845508110456162819105160a444c98722822315943c940ef8042031c4c9800f0375014e2f785570a15008e15986330222008c31b863b022a014c2168801099a2842029c0530046045408880b304f618cc0778ab8822b18e4011811100a618d40598a610ef621b411a811511161a3c4448569182623b208ac635022a218453081ab0ef5045631a80530046298416086330ef606444b9881d0c7221b411a811510a617d422e411585d60bdc08a87a081df06441ae82c114220a2c14684d11875008e2fa8135004618dc0aa80230c6e18ec40081110ef610b426680530c6611a41fc8907086e0ea405480ef0ae60fb450b84f3093628b2077c02302221dec216863704b202cc077888310561a54440415582aa216a011c1350bea008c12f863b02aa1fe212fc02314c2096405981110c762ae43f980ef0d262012011c1350222014c2fa8633032209845ad86390046097c4118825161a1334371865511ca2814410425f80a6064412f45478d26151a12fc63300a6044412f84cd0caa1a4c65a468388be2d7a12fc639016617d442a874f11c5008e31c8b5b04c2044402980230bfe1a0c412882f099a11a412f468396b6098434186930b86151a341c63300a62d6c0c88261004617f435d868302211aee31c80530c6621ac25985c30d2a21a2259ca090a71008e31c8b5b04c204d408880530046209441784cd08d20fe412fc97504be170c563425f8c7220940c886330d7615a4563402380a618cc25980230d260444266846907f225d404a85f50bde2144233874306ea097a3a1c3f908d201b4037893d0f3d1aee234853116ca13ec4708a3c896718e4249c69310d5098609a81110bea18cc13084b30926133433d85c302aa208c34c885c8cab11bc2b583a5161614d2249c6390926014a259c6390222014c059825901de124e41287d3071f1a6443442878b9213ec29c42618c6a04d42fa8261035718d431c886d0222014c31984a70c5211a41fc81ab00221efc27e800716f62e3a130c86102ab117c4714135826a055431b8ad2826b0554130863b026909860aa8a6105d6044402980b30c6618ec13087f3099a0c0417f82ed0cf61e243e187f10b9212bc64686ad0bfe16cc14341558222014c31a80b302aa2a4c13082f906ce278a17cc259071e0be41818808871f213441742618c722094181865482ab04440298635016619840aa865513c60d9c0b1822b86da226a0b1c6bb06020bb43c5415590620c0417f82ed0f421f5440e81270e3d04460298b5b04c218dc31d84b30222216c400887100e6117c1608163157a124c24a88830f360cbc5e14111896618ec31c826116b6014c08888630ffa058c11a8154822318ec3fa822b08ca12cc1308b5b110a04441c78073157a124c3a1438f871e217a088c63300a606445ad84b306ba0b041458095045611942fa85ef17e619fc5e18111065e262402380510376052c12e8a250dc601bc36180b6845718ec0298b5b09661fd40b1c2eb05822f0a0aaccb91091034e3fe882705d60c0418182ff05da1e5c43a87cd10260d9c1268b9f02aa0b8c578800701a61c7c0b1822b07a12136176881a8d77202417b878c8cab18e432a8824845708ac2d986ba84c309842d7c637107910b631b863910cd09862598b5b00a602cc319884d0c7609843fe819100460b0453185af085a2214510887484c31a4431d884d09662d6c029863304c2201434b8803046e15a42e18aef1916165c4e9867a84c318cc0298b5b0966213431d8261108210b6160819106ba0a2c146860100460fe4456867f09a610b445e8b8e8e470644618891684c30fe42b284f50c5a1a9c43c8805139e1c8c4ca860f07a2134c54389b904c121e60c8835d0582245c14642618cfe042c130484d89662d6c02980b30c662ae40c8835d05820a341458251015a044433f402383220fe42358b7b074a) (ReplayFast.packedGroup 6 0x2c7658e874a90eb191c43a862b063a2ec633f867d192a134c5614b5b93c621ac3f18869112a204254bca970cd508ce1f5823316b503de12680f705aa1d8207ec0fd01f22c7a5d6c07315a6111c5c8c09706e9088611085e89207240c5bb49af8cfe19f426889ae928f122c4a348e3839e226a3e5c08711c518ce12382eb05c61f2c2118109048e0b843e186490c662ac433e48ff8c5e23fa5c7cc75173e19f417084051562051c30747d58b0e075a3e5c7d50f9a278c3e542f385e6202a5c6c2bd14f926de12389b696f72dec3f54b859766146a51cca3910792e0e24e8a2a96f71e1c19a87c0952f2a5c3364b71975e19aa5b6c5730bd503863f580e10f0d2c4e6408a14903b1f0440e8b1281c30c8c3568c750b4e0f442578c808137026c070438d871a105a016c393078a0efc02a802d001600245c24a7b86622c4a381c06f14f6096a359c6b30e060f8a5b5c5a30a31255e04b895696bf01bc57b4b5b8b5617b2498c01112612d4627b8c78872b020c1ca43358b520cd257ac8e715ea28025a7c08102e609ca39ec5490a7e212a367c6cf0e7903de32681910529026e07b809a93e70af450c4941857a27ca151c2a312822bc23e9c46f075101a603487d29697189c31587e682c7058c3c34abd80ea0c04460478586460c843c24a358aa628d2557c637155d22563158abc8f7f18b43df41158c9a0452220c64111290eee22083ba8bdf0ddc2f744b38c9e12ca1ebc3d507ae19ba4cdc6231335034e31880d2939f18c44e74a358c2a28d2595c629171d2abe2a18aae8f4318b43d04633849e18ca58dc63f08551efe32687be9617192466541158aca0452479c62311e51cfe00f873e95ef007c57b49d9803e276244ac54311290eee31283ba852719341494b098c862eb2060c24f018128f631f8a3c881b185c20644438c7e110a1b2c24d06c92bfe31f8c3e8bdf03742f744b3858612ca49cc649127114de00f85368803193c20049d389ba274a4f8c62f13e11176323845c8e1f192438747618c921d8221dc64508750a1e3228286863f0ca418f4afd864a323a40ec31d10392bc603880b682c305843e44a3b8c9e28ea577c49f18d111262d4844895d716042804add8b1a30e2569c23f16192b1e2c68b26958b12ac2d9866e957b0c7455bc66b0cda325454bc59711412a4e109814f17da28ca19ac4af066a19ba548c4af13ad26de09389b6806b00e401a48fd803206a201acb3d063605b400380d111fa310401a89b691fb127c25688fc950b26cc1d14a7f8bd617b42cb85d294fb15cc50b8a71031a06f2538c573142e306c0234a67895619a2532c2a510092986152876894bb0ab43ee4a518c06162a520c2b50f59110e2218424947b15045e34a258a862c1a206c445081928861a48006943319345384a11856a1d924f8c15f13e1282615b877e8f27091c3c947098c421c2236fc5a50bd9100620080a7086d0f7e36f83df100e081c0ed45898b12075a382c24705c117c62f8840c8d8f1a3440f46b18d621c1209aca2b026a1f3a06fc66d192a2822019c6c70066037a504cad90971280e41a8a510edd274e2328aeb0ee5273e042897104da09c43068249110a2ed400349cb800e02040b9826c8f430e4c3d088a6938b052c18d49c38c1609ca4dec24b00ee09ca4d8c62907f62eda4d3c631186d20ae165882a81a709cc0b480d2933f2e445dd499d8a7e148a4b9c013000d24f6250839892770cd458948d984aa2362480cc710cd923f612a80d118aa0f42476c1831601238e0b6827491c3181c62448bd80ea2302456c9a1105122365fb8a4e910b30d4009841c9107316443f487982a6096a42dc6cb0ea1213630b861510b120ae042863104e6315c44648278aca26144d8481d86421f023e9c48d08091eee30b86190fc11e860b9815f125610722f7c2f10bdd1e7e2a18b7c8f370e4c2b683be8f2718ac18e826e8efb193c052877b818e01444c847778ada319a390c62d0e41130e190824d09851476313851c8e3f184c30a887c8d77184c30c87ec8d2b270c145465796362e22329c66b0cda325463788728987130c319c295027e0b822f7c1630fb116be180878489870a541708203033512ee2618b4a886301dc5de43bb892a2a5a181c30310810ec634387ec826b0f6409a434f8d221fb20fbc1f7069d0bbe0bf89a8846b272c3ec82ef0f8106ae3488840826b1f3c2d0839f002629a208fc90104b5034e318827302ce30d2029c00b00260f0a00fc5af16d6007c5ad8633046a06441dd84cd0d760294162847117d5007e31d801f0fe9006e1d8804d0035008e2f7867e803f2d6c029863b0046034c00f813506ba221405286550f761a5c3da401f8ca6195c02986390c662f7c0528ccd058a064432a829114c6093c088801f0d361a5c41685690229034e3bb811f0d361db200fc19116b618ec069800710de2b2c0d5801f02a61f32088c6010c1606440888916846b1eb4029c053046a18ec0118add00a608d45ad863900460d744f1812f0ee910663488804846b014c5ad863b0046047c5ad805317e623da09ac63914ca1a5c431411f8ed21ddc44286970ef901fe196896680b70bac31389670cd619b42cd87c311260c2c3c440538046014c1dd805b08e21dba02dc81f154601fc1dd8053023e1a6c011877710de11cc02d8848823f0eec5ad86270e3e))) (q (ReplayFast.packedGroup 6 0x12bc33485970c9208ac43a40cf8d320ccc0398bb700520ddc449888108be27340678491094621dc19187d51531033e0148377019e1a6c5ef8b090ff9033e32389d70cd203842cb83d108ba0ffc269848f0b8e19fc067837091271e24569889f076d220664684af152219a4440889501c2165c449860507a2132c073848e912b200c5848868912712bc3348a9101c2165c1e881170996233c1b885c70cf5220632389e3099a041433d820d06e11f5611f82410fe10cce3ee87d506661a6c3cb43338faa2edc1998b2f09461a6443bcc950cd61a6c438c3d10b2e21ca437c9491226165c43d46438c86255a424c10506e11f565db88a10f1d1f2e06889b68f6b19ec2e3889a8e3b28dc5ca8b168e1f2b7443244e5848e00e43e58007173e12f61b4889a87af168c2b685e486f3090454c42d58a7e196c25e874a80531a340148842855716fc07083d083ef26cc2d68be2809308fc3fa402986f221dc2238bb7005201cc155801f04b20cf41bb80b3175a1a6c34c80490c9219fc33e84c1163e02540d989cd01ee06d640c8713151503de2688649119e108c203824d01ee1d8438781b70756220416a81b502fe06342e883cd0b0a161c2bf89f90d5a01a406d89390002189c1d1887b09ca28f442741b3855601cc00f84470c9219fc2608b1f012a108c312825906ee02cc4d681f70366132c241881310e228ac545886f113a14fc4b441b381660ddc12c8423055601cc00f84470c9219fc2608b1f012a07dc4d6867d0b7e0f5c0d9881310e20f4454585a70db61c7449183e7088621221ebc447003e08f43898b0c8367192412c828f052a06dc4d782d50366285457d41f78c9219f433f824d0e1e07dc24587d505c507de3b082d50e1e06cc324824d036e19f42df867f03ee1c743da84d907a204341eb87d593f20c843ea47b595f626ba0fbc5bf142901262238bb7005201cc155833d0ffa200c4d68801009217ec5e08be9093a2e0c33487ff0b1a16a429f87c302a603f652389d880932edc19e8803135a200401480730556111c00f80fd0d1a189433e88cf135e16e43da80490c4e1ffc29f865b0e921d5446989090a4a2a2c0fb41b7851e0a540db82d489cb0f0c27283c490ef20dc34d86f48f8b1b8c4728a028e3b0a3c14a82d5036e06cc2f646f5867a1ade4f188388b131b8c4728978898f278c5514029856e00a21c7c071092a1bea1a1c07112f10bc6178878e80530de40144203900a0b841718109052a080c44d409b848a192417082e30136042403482950b1224e204dc247071d00a604d8bb700521f72070c5a7096a19a206fc44715221e1c0388af10d821b0c45b8753081a196c34c84910a7e2d3433440c9812e111c33f84c10dea1c6c3548af10f0e2a44300869901c100a601480c90d32192431c862b088e108c19e840701be19fc33e84c1139a26b42e38343012a2c7c34d80710f2d0d0e122828f052a0af44a043418cfa19b43ae886281bf0cf43248639088e101c33f84c101be109c4918b1f0e9201c41db40df8c561924122833d119e19f42118095051e0a5415e820b0d3a066c4d6883e819300a419e86490c560ccc6468341139900a619e80290192181c43b833f01be1a641a140df880e00cc315831d01bd0d0e3158333165e19ac1a18c7710310d0e597862b066619ac639889281930cf433f867d14ce21dc19f80338d36204a014c699176a181434688a109ba18ac223833d00520cfc1a18345012e225424e84cb091e19b4064831d06622ec43c587c5098e01c4578871d0d8200cc35b4895867e181c315833d112a206418e82e1192a19ac2c189f2912b228419e8bc1112a2ec41e884c118fd00a6211864507561814303862b088e101c05987891002200c0388b5b17822fa424e8b830996123c53d86690ffe1a043e1858d0bb617642e38aaf09e61e9c080847f01b2011c014800118492fa640187b50d020f442cb8669092213845e3c6fb0a7628c25e0c4ab153d2ef664a8b7096b718ac18e8b5a976b2284315833d0cfe19f446784c114ce2ec434c87b49763111c19f80970dea1e2c38d86a915e11ed640185bf0f69299e315824718520c74170848b192a161c1e849ff8662259a431cc9510c525060cd80050286183c2448404914318ac1998c8c8d3b050c0028c3c897b22dc5bc438f8f9612f204dc45f0d3a0cfc19e8bb701361f8c3fd838f0c9218ac1bb867d0b7e2f7c43ac8cf0f6b0f44338c5a714cd0d0631583330ce1026e5db869d0fba1a6419e833f068221d430b862b13c6191c45089cd0d3619fc33e89ad161616fc3da894109a621c402483d1066618dc2a585a70f2e196c33480710eaa124435486c901362bc24f9c949161e16d2338c6710cda19f43ae8ac29283278c3238bb110e52286122862b13c6191c4a089f3057a0d2404a80a9014e001c0b3827300da02dc3618753139a1a6c53e8871149e212243ac9e310ed218e4ff866a8d3b21d419e88630fc6278c34e87e490c7202c43a88a1176a1a744314bb5848e0cf43238bb70c560c745da4bb78d262102450c693067a2edc123886b0c560c7464a866b0cda0b842c188a0976f0cf44f14bb585c219f464a866d0b0e32fa43ac83f067a1a4c43a886b0fc62044315831d048e2d6e3368c950cd62b645d74875867a1a4c5ad880b0d260cf443a8bb38d361f9243ac69b10e9) (q (ReplayFast.packedGroup 6 0x24dc03d4035806a013c420406b8cb62374653404f85e600ca01ac033060600d43ee403989962bba01acaa300660bac0358035007227bc44d403980660bac3e5803906ee02cc59e88df16dd00d626e80350bf6180401982eb0d1a02cc027827906ce18cc0438307099a080a043c5fb0cfd01ae25e806a80f71334067406b806a01ac01982eb0c020b840e4889a80d700d42fd803305d602cc02782bd0ec20d9c1b28b9f069202b426685fb0c0230ac170404f806a1a4c2a380c9097a131a01ac7dd1546091c01982eb009e00d4123803305d60ddc059806b0c920b4c072827080d700cc20380b300d6091c175837704e20b4c1b3822f11c62ac434284cd013501ae019824705d6101c1bb80b3010e01ec003806b01a20d9c169826f027204f40da82e681a30b8463a8147187901ae25e89e2809f091c01982eb016606cc30286470c92013c256849f01a209d4035889881a30bac043807b01d6001c64283d0809f00cc12382eb045609d444c80d1173e03cc02789e6845700cc17580e5897a03943ab41b38366151a0dac0690c1d06ce01981b3048e0bac20384e505d612f45c741b3899a1ed207bcb0f1622165c3e8406b81a22e7c035836b015d03b63a588b718bd00ce3468843056e1a6c41c837101da117c20380b300660d9c115880a806700cc0768371003e01cc15581b30a8e096422f85fb0cfe19f42608699036a13041bb80b301ee025458f41b386e2117c20380b3045603b40d98367101506ce0d989ad107906ce019837103660aac00f80ed08be184429f865b0e921d54151890906ce2a2c40541b385560dc403980ed00662edc31381b306ce20542c48a8a836703b415583710d3606ca0f1c9630cb503b6014837101da2c243fa40ed806603b41b886931572117c30880290ff621ac56986270db622740f188d10e961a6429b865b10d205fc29f855310ce2a9c423437180661a4c191c8410c561f72064c3210a060b5455c845f0bf6184401483770166210431582cf0fae025c06483230fd2170c33d84c1084e1bb449182430e921f6432d89e70a7622a41414323812e117c29f865b0e922344491875f03da327c5e5824302fe1e943ef87d91556279a064c0290cfe032426087d904861bb2190cb4b16a61fb216ac7e30c5621aa155c0ed106d0a8e2fd867f0cfa13042dc85fb0c02248c4698427165a14920f1c86516121ffa076c69b10720a8c01981e30d26117c16a88410c4e20ec039801f0bfe17ec30884cd13c619ec2dc820d064211bc0768975111e0aac5b1865b07de250c3504321803e117c36a865b0eaa1d2c48488b7161a281446542ab80e6184401480cf012a2bdc155880085ab1a643f542a38d3620e422f869303c600cc2fd86110052133449b89fb0cfe033c2dc85c7012a0b540398af705460c841b382ab0646205a155c01f08be0aaa190c0330c2200a40398af7003e171c22f8801113614fc449865b148a2bc2151c4cd126e033c04a85fb0cfe117c190836706e2189c151881515e22414545437180e6117c40d832386ea2a2a190c8050c4e1ffa16ac45f0c221fb43f486270c6e1f9c29f865b0eaa1aa4578889b0f0d033e2ff85fb019d0aae29f8bd10cb50a8e4fd85c711361e62076c5ff0bf603b20f1c0330c562eda0d1c9030899037e121871c80670adc019405387e22922019c7430d3220fc5db80df0c9200cc06e84070ce20a8c02989ad0b860db41b3867b09960f442cb84fb076e19ac334873909c20e9c2f4853903c60a1434e81d480a700cc06e80df176e0a8c338861708be19240388029080e02cc21683ab055601041f9832107a212745c184cb119e19b433484f30cf616a42ec847f00a222e41e18a8500a62e342078711116e1be4354874b06f602ec32d81a30f7214fc3db42a38ce219242668b6907a2278c1b3836f05450aae3248acb135d0a8e24e82a2819f033c21e42a387fe24dc26686e7091e0ea462180d881c310f41de83a881bf1a6401980710052117c0708ab90646037c401889510d21fac04b82a315e2090c3608819116e0c74613840c81bf00cc55c832306ee19c406f82ab0ff60b541b8880085ab19c430b845f006601c4014845d07a22e0c16a87fe88bb185c2cb83210cd20fb424887f70a921bea155cab905550dc64d686450b862f5c33d8371040a2d5c1dbc59715f10aae22f8033076e090c1558810864316fc2cb8a310bd214ec108865b0dee0dea06fc03315720c8c30b845f00e2037c3fd845d093a2e0c33687ff06420c743e187d702a627044a5445d8ce20f445f4859713ce19a41f98491178d037e33880df0c8a170c33d8b57135a165c33582db15f1037e33883b7047e037c18e8a9681bf185c3f187e9012e037a1dbc45f006600a41518333812e20da191c69308be21ac40282ab812e2bc432186be81c32edc1bb883f13c61334323867b041a21243388647099a2da44f183d1093a0ffc24782dd0cd9033e3e9843680670adc3c7869901c2033c32483330c4a01cc00f8bb708be00cc24884b509461a84191869b10e60f441558b690cfa0dbc26c4323894612d434d865b10e60f44438853b16160aac12f8a308067038422f8333176e101c05989d7006608ae3e28a8a81c31a64070833300e62edc22f83b70eaa1a84484849112962a2c33686690f161e140a98b4881c31a645db80cf107e) (ReplayFast.packedGroup 6 0x21ce0c882c1046e2aac3a683b690e32b040234867861a164c1734747859a1d1a41ec4f50c1d1e1e068807d0f0d200640088278232286a40ec5a10e7d206615f8245169d078e30b81e2898f170c33d417d85820c64263817d0446302a1c6c629117e0e3240bc569046e165c2de85e6849f13f4326824f0c1d1c8e3aa89090e96322463040b983221934391869d0522005c05c481395921f02400cbff07151ff656883b68fd30c2c43c47e58b1a09723e9c6270b3619a2208c627189d0bde050828a84c70bdc13141fd812e27f20f9c1fd0206104200ec183053608fc00f8281140203e45198ae503e6012c00e47d1810225bc00347cf8c520b2453c47cd87f2192c30747cb83fa06623e3c44f14991f16153814f14691f0e14d88c08f83185c22f865a8f7f0c2c52b47b9863a19b23dac06f061e2302385c5c706be1a022f8c5f10cc914862fb870a80a7148402943c38a420f0a07fc0ff1079031e063883c876f0edc41e40d181a220f2070c52101c107de0fb883c8f43288c41e479d8a4229fa3cbc52115d51e2e50c883c8f132e9441e47878f4220f209ac1351079130e29084c28f0b209c41e4293852620f2216c52108591d86494883c8223044441e47238e4620f232ac655107910ee21d883c8ebf2a3c41e4287850e20f23adc7bf1079045608a883c8183030441e427784ee20f20e0c1c1107914f6290853c8e8b306441e4743959a20f23a0cbdb10791cfe534883c8e771f3c41e4739943e20f238ecb3110791bde5ae883c8ddb2d9c41e46e796ca20f236fcaf910791b66556883c8dab148447d46c5954220f235fc8a71079064e0c9883c832f065c41e418f831e20f2296c52d1079062e0c5883c832b065441e43a5874a20f22e2c5c5107914ae295883c8b9b173441e45c98b9220f22dec5bd107913f627e883c8323064441e46458c8a20f2325c64b107915a62b4883c8acb159441e456b8ad620f22bcc5210af11936326883c8ac7158c41e45678ace20f2356c52111dd066e290819a8ba314842e8419f8a42067a29cc539107914ce299883c8a6314c441e452f8a5e20f22e7c5210b9d170e2e1883c8a03148428044fb89f620f227ac4f510790eae29083aa8ba714842e9419d8a4206722bbc5210aed15d62908574875314841d4469d912e20f22b0c561107915ee290857a82df14840b746518a421942173c23f053e0b9c0a989828d0b18ac45546718b2a179232bc2370ade17b2329c14d0a963012321c01913b918ce2fd897c8bdf116c46645af8b26187c4638a8311e9167e052842a8b1305c428f457d86a209341704547865a167a061c8f70186265a29ac32d1669142618c8c5081ef128407b40238c8e2724011405387e2010c2b985eb183e014a272c649158223da263c319184113162b689f4897b18542aa8202895b248421a445d8c8e19f2226c61501d110ae4cb88f68313062448d4427883e1d6c1d0440d8b1a14221e1c2bf048a001404e8657051d0ef604b801f14a50ede2b4872314310dd6318839b02e6270c3a243538c360d4c3cf43718bf625121b2c38b02560d521a9c5930d890cd6001815f16a902f6125807d01a5017605e805d17350c6e623809716bd0c2630c86150fcd0c1e00f86390fc50c0e4978619118a08d2180c2a91162196a179c67d040a162a178c65d0e810bb6037844c85cf188c47842d38aaa196a155c54d11f9056e124815a8547052c18d813c84f70fc42f542718c020d4c62d425d863219aa11ac24102a60bd412e4233848a0af44f5422f83a60b82115c2db040a0752101c4650cb503a623380e8839b265463283d0836f1a1c41741b58cda19ac64a84a1164906ce1e583cf0b69058e1e583cf0b6d051e2b786de821b10ac564865a818f191408640b18162031a09ec8290f8e053c3d5410d8a6a14e42e1857c81ff063c13d40f3867e1b62075ca5f0a1103964c38b7c81a3247445340cf820602b2065c0cb0f560ae43b640cb856e2842064c9a11029026e0b4856f0389021e12282bb051901ee39d85ba80cb168c2f6404f80de230201cc39916d500d626280cb01fd00ce5c888c080531a3442182b700660ddc0148039006a17bc0b14035806600a401c8b03006a0bac315897d00660bc434c881880731a6403d8029006a00cc01c869b10260bb43f24039846a077406e8b7b066a0bb440c4029810e00a401982eb06ee02cc01c80cf00ca1a64027406593de09341b382e30c9219fc245810d128e011c5768065036e08ca014c029006600e4043878f06022eca027c7eb06021e72014c699006a00cc01c8087019e026c22f82eb005203440648301009e1e22064c03305d600d401c80cf01a22b1404d86610fd6032440e89fb093a2b0a068c66d0cd61274587404f8f3a2dec02780730e7d033e04d85af0f81026e18282ff0f0d021e04380350c5600e401982eb013625f44e6409b80661a6c3cb83050f99021e01a862b007200cc175866d0cd6127434c82eb01ee0c1455b879c807300d4019807b0d361a6404d80870bfa17fc01c88730b5224ec25a84a307a207342df858a80731ab401c8b0e810f0bac646808710e5026e04d80870bfe033c3e682ff0fc9033e17584af0d5a00e4589409b8fd60bfc3e8408785d6240203dc03500660bac3158c8d0d361a643294035806a210401983090f1d013e04a80970f2a))))) (q (q (q (ReplayFast.packedGroup 6 0xd64619820f0b9e0f341d183f707810e5617b82c502d626240e180ff02b202842ba84e502ae004c09780c3085602540a5812106bb0d74345886c86bb0d74345888286bb1f7c429879109761c541dd42f7831a23da131c35d1085004e009898d11ed05ae1ad82f68027028407f82c502d6167c2b98013072a25940978889058a0d743248a2081930c243aa874b1212261c4d080c90fce098c3cc439582d615cc37840138756004c1ca86f190ba1a5c097439588f20e54097812b07820f541fb416b949605ac3788739000d13661ae8acf09b204ba39cc0a101fe056434e85748de31a2c097416b825e028407f816b0aea1a2c34ec4e51085098e1208262835f1504570402581fe0b140d780250e9a0a2a0e5c74b116e072a32ac68910850a4e34488528447120c26c40ff84461bc2050c12b0c9a1ce43a6860b0caa0284052804701fe0a4c34e812f11131a5c3458888886711a41fc8647086529a6096811b008d297e32384710d6e19ec4718a5e866f077419b48c78c52231a533c5fb14c719ec33f8a5f9596279c1068848881b18a42064a578c32007c08f853b14d529560a6855f13b1294e23b89b08f470fb42f24223844623da224c3190cda097456c886e84e30c645ec87a3089209c447b495392a61db4163876494a3091c3e74a4d863a0ca44044893938e224a51fc2c1046e25141c549a5803e2a222b8c571134928b63188001000a01f4498841f08ea0e8236ec64f0e9a28fc36e45d787da28b2221c7490e961d4c49188d3130e1c04221842915fe148c61c804d075e03ec0fc85d700f526fe0c789be928318ac4a047418ad206443a04a4b813a10aa524c98714ed1e1631484a70cd110362068668822b045404e8784948b054c6024a3d8a922f443e34a3593da1dca093c127008d272e164897f0c5e25c44e543d38a320f4c2f24a318b4218bc18e866a945f132c2634905899a08e6098870b1209014e11c8052945307fc0fd8a5116fd288e255866893b70b1c123838b13b6262250fc22d149110ce266843294330cc43354a1188de13ca502c44b10a9280e08e8131008d27f626484f293f72174335866d192a165c4ee49698c9a25a24fcc62f06522e9a467c573119d27d650b85ea8c3f187c187803293e70c541c589ef82620d524f6c45310a927ae24e84ab07a1278e313813493bb12741e8447388f6029451c83a5086a065c23949d78cba0d4a4e6c3ed114d270e1f689c18ace229a4dbc6871085229e098811d114d1b963168b510dc922461fd849b112126ce2b689af87260e445098982927301bc49c49ad848a193430746718b7a19c2263c645098d268e3238a2e8a8f19b42a388be933f2afc3354983894a25f624d83d0915f1d2c2c688ae92f3132c1e847d3932a129c205c7d307a1047e313851b0296047c2054969813a2e224b1c07313461f0209bc1370335257e22d865a82eb0004002817492af1e240c88a63074d251e2ac87ae928b04c43a649438d1221724a0c329167d24ee31a82a714e623b615388ec8ed72c0414089ed0ed524e61578217029a2eac3df49378faa24be2c889d8925301c415c8ba90f811226244860e891b1234307491380521dba482c11d008d240e46987490f8111ce23984cf008e009c1f783c69203120c244841691fb0ae452a48fb87f2267a478c3e9094a13ca3c3c4750f0d23be2b184f513e9238e02c84f291bf191c2668b68871b0e342cb866891bb12ac337408182ce020454a48db894e13cc1f685a10bb62cac302867a919f0fb42f648cb899a19ea463c4a70cd9231627981070262229e0238a1b0b8a17aa05cc56901710c6e12c831a8b5f05342d74033853a00ca150c2a11525190e31f88a68a9b153432148bb8c3622ea01cc3cb00711bc616686f08d3b0b3434e4801858620021c6c47507190a6614c8abc907318fc21247c78c7e1f1a176c29d05d91d1e2b98746846b188c11a41e9853a07a21ebc3e707ad0e5623c839489bb198435d447d89ba11f225cc4dd097112de26e84b687eb13741fa43f789ba0fda26cc4dd09b113ce2798838825b04b441c4131826220e208bc1171071046e08d8838823b047441c44c9899220e224fc49f1071127624e88388937126c41c44ed89da20e2097c12f1071139e273883888d311a441c447188e220e2237c46f107111ee23d883889df13bc41c44eb89d620e2278c4f110710fce1f9883889d313a441c43ef87de20e21f6c3ed1071138e271883889c3138441c44cf899e20e2268c4d11071132e2658838899b133441c43e987d220e2252c4a5107112ae2558838895312a441c4123824620e2093c127107112be257883889bf137c41c447788ee20e2253c4a7107104a6094883888eb11d441c48b98b7a28a2458c59b13e922ae31385ad0e39216e42d865a9153239c5948440914f0f1456487c68e8f08dc3a348a188ce293244dc56d112e27d21e2c44f08490ab615982ad0ed900262b68393098a0f140168b810012225e1c9847912bd2256002800301191ff62fd8bc88de323dc0c68a4b132d1a763fe869c80472b0401142d784520c9446d427d92122e2a0e3c6f111a2090c13e82d702fe071c10748938416067a447c573183917c63ac88b7062212642f84881848a0aec139487983360a320c5c157031615a45ee487784e60df413a42f184860bc243ac70b11ed) (q (ReplayFast.packedGroup 6 0x214443589b3110d12064348391109d10be2d0856d07da189c51585ed0bca27ac2c285de86631dbc2a582a70c7610bc3a487c1106a0a9c2a5863b085e1d243c8876f0f321f0c3e08481087e119c22987d10c2a1c9436d833110d221ac3c2858d0b520612198c8410c2a152c253862909f201b44d085051502053c2c687dd0f920cc433747d190f621f442c884b10ca0e36253862907f20e32240c1830a960a9c31d87c10cb617cc308871f0c2a0c2448888590e6e1e5c25386ef10ca1ee451b846910160d3424083b510fd1f0e3cc854b054e18ec3c382030f8212f438f830910b21a6c250c82916b21a14250886e8f331a5c34c81830a960a9c3cc861508822e1c1ef87970f921a24420845f08ce10fc3e18825106220841da88228f87117c19688c710aa15ac43047998306152c153863b10fa20a4379873711a624243a487c110b2129c314879710ca13e403687990fce0c243e182eb0cd91e6631488b48f2f234c3a487370dde18ec04b8453050217cc32d47918ede184c34786930d220f7c21f846708a6117c41a89b70f1620fc48288368f1720944168821099a237c2c488f112f900b62b6802c8f0f1d24217c8d30de50f7e153842e846316cc196823107be2c523c1c3310f911df6128860e8ef713dc262416b89221bea088c16b0221100626483ff0802123c08e80d88ab315644af4779882227aa0a2c6290289014e029816a8ebf15bc5c246df8b721b7a1e9c5610b460f4a3abc62b14311d0e2b387428e7718c43e6473982e6158c52143c187f20ff449583a7130a0f02395c411117d1c5e10882130e2b17b4378c5a50f911bb643287e30ff62b5c3d941cd8c2a0c2435d87bb169a073236fc6371339112622483d08d9f133452f44498c5212c4334432190fa1f9c19082470891161e2bf85870cd6180417046cd8c4e0ca4164896f12fe24743e8826c84af018412b41358e76189c515893d026905760ae87c88d970c2c63546c580521de2359c77500522152176c2ed00de324a320c64117411ac648487be82cb05943e4405587ea32b402180550d5f271c0cf460998fa1e9a2ddc9610cb50446088878a8b130fb4279438d87da27f41c643b58c52129c5dd8647099a241c1da84f28a8f0c64463450b8b121f220e0c957032207021f1cca30fb10ebe11887c8868b12c454e4315862a1f22100c3450cfd07e60ff867c830b235c3e440fb8ada0fb42f685e5040229a2026c32d0f9100fe3148546804b0b045e188428037113c31b86150aa6006c28584cf0e4a1cac15282b5056e234c38086088037113c31b86150aa6053c00d80250e2e248c36587490f8e0a9415b86088037113c34d86150aa61cd446987010e920ebc02687c70d320adc1f186b1003500960a7844f0c6e18542a98aff0a4607e4012804d0e021d4c3e386990d1a0a942dd86cf0309009657f85530c6e148c0fc814f089e1a6c30a803f054a196c3a586af130e009201fc6370a4607e422781850d9a10a401f80fb10711abe22786370aa61d243a989230e020ebc359883901f610a2333c469120d11563de87b30eca1e0c22a87b08c13061400d86af0d9917be32486470ff5049e2a5893a822f045c09345cf8d1e20b428d882107da0ac400f856d0bda179410085cf0a961d7c4db45cf8f82167e534876c8a370ac400f86170bdd097e12f83f489770914304860507f20ff41fd891d0a36147c1cc83930736001c1d3857b032a12ec4da413989fa065432686ed0271163e4bb87dc8aa320d42a8832f103d006600c898a84a71a5c41f422f84a608ba2bac5f3173115c644f88bc8ad71adc293c13113911446499800689f30fe4234841a89cb11d44484345825a279a13fc34504fd13662df858b05b619f2267c53f17f112ee2c38538891b29243a5448187f211a4595443b89f2094c30744378c022e8a217c63b0a962f52215c427071507ce0f9838a884f047450d416b832215ac0b543f78c4e12bc334426988d22eea0c2c5230a4e07e40c2418987f20ff43028631048a0af444c8273010a06220a1c2450c62192430784a7118e1e140a1891b0f2e144420f41438c620914002800309f2050c49f8269084d03de33680f70cd50f0627c857087770fb423a878707561e6a1d1c62710790e560c189a486bb044c111428789420fec59541458942287209fc667079e191421d85c90dbe19ec089822b028a0014362813f050e10bc11184a70809014e029874c86b711a449a42f780222cdc20d42c589021d5a0bdc2c10516033c0988103000200140bd81bb14fa00ba142c38b02520cea0b5c2c106b61d344c48aa882b312342474139874e14e207fc2bf048a11c43be40ef857e09143bd40c3891e0f4205fc0bf106e193c05282c50186245c0968990818720dc23880c30c9e029416280ef025a0a144c840c3906e193c05282c50d6a183405f8471086e133c0968694817f1a6c009881e80f301e44ae40a18f0a169c2cb897911b500962c785048027004c05f80248027167c09c842b013a03fc55a80c3058a048409c8013025e10ac04e809505ee028407f814b02b21d1c272800702ce0d720acc0c302560b1407f842b013a04e44b9812f01420eac17b816b1312070c2ba83c107ee0f2c26c8888827304bc06180a107560bdc162816b1312070c009840701fe000c09c813b02b20e542b988f70256) (ReplayFast.packedGroup 6 0xcf41a3833f1116206c04f849b094a0f442df867d0d02180c3fe84d109c201e438f887d0542028e3e48733044101e6123802d010a18c443580090306152c153863b07760e6c5ba88510b16179422781ed03a61454582800704ea025416f8078813f11dc20d86050cfa171c5344023907e00240168183054e068431d8023030a186434681fb01462c04115809f104a211c408825d04e2189c3148865111a2152115c6190a9607b40e6c12f1041028e30c823f0012060c2a582a70c761ba437588d1113a1bfc3a484410cb607340f68445109620840518844839b1864412884710ca073422d8627014627ea103c12f104907ee0048619047e152c153863b036a07ec3758a010cea17e20fdc1830d4a1bfc2178441105106d6004812f0059061601186730012060c153818503f611041ef87370dde2c0434681b50fc61f6c3ec84450a8e20d20dac207001200b431581b5106a11141404207805a060c2a582a70c7608ac31582070503027c412825d1021081e0f6844510422034528883483f7002401681830a960a9c31d81fb0d1a081c11589f9104a07b4410422b8fc607b43ef42078012168407d802c83f71a344ad41b587da11ec253808509e626c408d84da830b00240c1854b054e17cc30b8615122220d439b84a70dde28ac51b8b01067a0d1c19040238012008c43681b50012060c2a582a70c7607b442981850f0a2184050844510fe177c21741858b1a16842d4818510fd06d630b8615106a21fc2d08784804700240168023036a16840fd86170c2a0c2441a886f010a294a0fdc5a90f9216842c68009005a060c2a582a70c7607b446b884b10de11ec24e84cb0b1107b649387c6836b00243c2883501ef185c22283de814318541ef84451069008e004802d0046215430b809f014219ac337862705aa12bc4328795088201d439b89091501028601680090046215430b809f0306152c15382eb0142219451583f7092212ac24e879507a213dc05a87e3117a01d43708a570d4a116c2178846816b13dc2df858b0c4e28c44ff833503aa08ac0fd868109c2320a050c2eb088222a439b87e30dde1a1418e882501e6204204fc58d0b4216a40c28864804711dc0504009805a068405a843f08ae1184225869b0d22196434b868b00460eac4128855108e21ac434886d013e1f8c07b82eb115221942d0800881ef18a4434866b17b203dc2c688d710c9027e194832c80471a5c348869b016a118422b843f005a008c281809f106a0fe42fa81b50fda1f7c3f58b4d113506d604282ab0e42214204fc0230d161a5c05a86590d221a6c2308457087e00b40c182a70c76027c39b86f2813f08fc28189090dde0a0404a809f07f217d40da80a3104220b44f2889a836b0fe42fa862d10a2222c4438393112e25d41c884c4814718b40e681b4813f208c42f885d039a2f62011c0b508ae20d434580b50d221a6c230843f005a152c153863b00460254051809f030614a439b86ef0dae0a040f689a5081608f4121833d0c8e081c3ed882f0c6229341a042078c8e19fc269867d07720c5c10388f68773206c3e787d8864320a4190881480470fe43458697016a1964348869b08c210fc01681830a9618ec29487370e621bbc36b89870816191c21c83b9105221ec0958022877302cc2a583b9078a1f721dcc3a90a9618c4042841d077226842828955029e163416487c90eae20ba205c0b310fe20c444583c50fde0b2419489ce878b054400e40b58f0e02d2196c8f702321c2c560822313a90736175832d11ea1f2205ac02d0306152c153863b0d22196c2f986170c2a244434d86970d161cdc39a86ef0e3228dc140833d012a02d443e83090942216205ac6150c2e186431d80b505561f843f787eb039a2d3427b85bf18fe131422e84c10fbe0f143f142ab85561b3441640b58c2e1844443882f10be1aec4458085016a21ac43a84c1078a214423c83930eee0e464808b74816b11b41fc8647126a1c841d4402d8a960a9c31d876f066202d401684650f0e080c34882930be6244434d86970d161cdc39a86ef0e0228dc19e8b61081621ac44386bb111621441fc83910c8e11ac2b687210eba01f45ba89f11231102e30c850308161fac3ef81cd169a1dea205c2ab10d220b4427839106521caa155c9f9103d086e40f87dd107e27e442040b58306152c153879711f100b6198876f0a960a9c0d0863b016a184c3478787136e1f04349865b114200b442e8855120a208a016c43f0f1600b42b583aa805b10fc219890d005a21a205ac76f0436117c2408331016a20d425382ab121a13944ca840a8557129c1c883a908661a243c040b58ede086c22f846709020cc40c1854b054e18ec435885110be0e4c27283910c5a0fe425283d1055602d439b8528816b13dc37786d7050202d40d481a7042e052c3e4859d0a3d0aae11e89a30ca9086e2408841054e152c3b785df066218ec10d878705271f0441a421b894e086c14984e50fa50a4e1d4884708660a4a10dc183054e0aac10b821b0f9214d440f44818662140c3b782a7034209e42c285df0ea218b424083ad0a9a0ea40a58841094e28ac434857b07f211a427c8bbf189a21bc26484ad150d1d463b783310b0a0f7c30b88348bbf152c153863b0da21a9446987511222196a2c2c46708be20d4240c585094e28ac24045858c5a))) (q (ReplayFast.packedGroup 6 0xc1429d801b0ffe205430b82a50486196c32187490eaa234437c827f06f6086434f4187827228ac1a389dc827f0ee441041398b7e04e434085270b2e16fc09c867b0d02267c301858b05b631743248848827316fc2cb81390bd228a420a413989a2165c27083f30cd2011c2fe85fb05e502d60c38139108e116c05a86810532149c4124139880e0fb409c85970bd228a420a89930d0104e60c389eb027208e42c4882508f61aca09cc3ed099614841e840c78d66209205ac4cb09a2061c30b8661075a116c1d380b513d60f4451585a707d2219433485e50bd208842a985fd0c560b541088a171436054c18387b30af2209415a82ef018d02d60c3845b075a13442cb80b5145619a464085fd0bf618ac175858b0cfa1364102804707e609842f48221142e07542bc81390dd902d62cb818708b61344330849109c212bc2f285e904421e3c50b8a1b0f66209415a8305016a0b5403a86a10a3502d6257878f0922165c22d83ad080e19ac09f857909ee02d43f1807514ad0a660c38617098e19ec2fd85ef054a293c3aa874b1212261c29a84af13d61e3c29482990fc514d6515870f0cd114a633d85fb030e101c2cb899f0cd202d4248870910c914862d384ab0bd22a7c0fc841489ff01cc22385211531002e300860b00162aea066c7db019a20ba262c01f16810bfe3d387af0f6e1eac3d282ff0901130e0ca8430895b28bc42142d38c46007c15882d289531b1c42144a182461e3a0dac1b50f1d117617f845c8903154c522445d861611262a8878e87831e242b284f50eb61a9c1e0444189521e3a21cc06f0f1d10ce094878e885f27bc21543e584920f9220ec329118d0ed62198469076a0ea2031c4f512822ce44d680631239105e161804d11ee0d6410f838a8817180417143f796761e0c315866a817308dc16080b880cb0fa403243df8ade304c50143db88ea0fb4316856d07261e6c27283db14260f441d585a30e390f6e31689ae86cb0c4c1b2427f813209fa0f2c1e507a10d964138364878b319422443bb8efe00a442f401d8a8600721dcc771005221120e1c6af03850e6e037861e872300141288878868f189c2d68a2280d718ec154806a81d3007c30a876d055a03a21a0c7f30ff200a43b4416d868221620adc15b04ea05b449543418d8a20a219fc3db07ba105a118c179137901fe03f87c883bb08c43e441b383ba06ca142c1dd050905ee0ee817a827f077409f403f807e1f22110c2210f910cee4f987c88673287c3e442d785ae1f220bac1dd02e90cd631987c882c707740b1417983ba05e20a3c1470f91056e0ad87c8827b077409e432d89861f22195cafd0f910c9639987c886432a6c3e441d783ba075a17cc1dd16310b7e0ee8ae685571ca43e442a3962a1f22150c1dd15610a064dd87c884e307744f4422d92da1f2210fc21f0f9108ae2ce87c8845307742db421783ba16d210ac2290f9100f60ee803c83ab07740ea41db83b61f220f5c1eb0f91081e2d887c8840316cc3e4417783ba05da0ecc1dd03b107be0f787c883f7077419c41ed83ba0cea0f3c5990f9107962d587c883a7079c3e4416f82de1f220b6c16d0f9105c60b887c883a307943e441c9845a1f220dac32b0f9106a619287c8830f191c4654185841a17420a4c01f05662e2c07dc89f0f8103ce4b387c8814313fc0c381d1029101ee0e487c880f31d2446887550dae0f12016c7f3017e1eaa011c217042a01ea004c009004601e42668647005a1adc33d820d14d101e603c8009036a028442186890d1a1a1c4168809105e18ac52687b90d7a27aa050c1b5054e090c0508a370dd61bfc37940a1867e278203cc7dd0012008c0c1854b054e18ec11f80a100f21a344218b970dea28da050c44102a22fd4398407980f218640168009004611c415381b5105a20a4050882f01e61a1c3e488310b4a03ec09182f90f1a061441185710b9d061626686470846241c3c583ad075103ee2668647040102862d08a2b094e12bc07d849110461e3441080750a36116c350409f8d32207a011c02300f31a640168009025e207a011c023013e06a40da80790c76184c01681a10d2620a43ed80a1088218c40428731130e061440482a311590616121865d0d7101e641f81a9004606140e981a9004600241dd80791069074e04f87dc8353008c01680090d26081a04fc0230756027c41b40f787da15b42f640f3847e184c0c1854b054e18ec18680f2813f027c41f863b054e152c0c1861303da03dc41941858c760a9c2a581830c2607b441940f7801200b42a5863b08f60fb43cd8727001200b4392869312b622a43318b26813f20fc31d82a70a96060c30981ed005a02cc00e809f125a1b42079c8f5125a1b6a04fc09f10b201e62228078813f18ec153854b0306184c0f6800900f210fc222884507da15b41e38017034e06a40a682110e2901e630983de80470eac004802d0166060c2a582a70c76008c435888700f21aec3f681ed10a211ec1f6801d10fa1e6c2b6885f078e111409780170bbe20bc38b81a8803b11040a887370dde1b5c00e4079801200b403c812f105d01e6435807901ee217a03cc86b0012060c2a582a70c7601e404f887d077621442ba81ec813f00b40428631054e110439b87310dde261c079881b0c2a152c15089a1138a1f2203cc02d010a18c400484770a96) (q (ReplayFast.packedGroup 6 0x4fe3f38c5f0fbd03ee2f685e90af21712029c133093a0fb402984c91421014e099849d02722d64008801b108602e43b781290f1e18d4515805301f604fc337831903e2061c1498755121202243ee41f187da270409c405381721dbc099849d02722d645f28053188d03ee2c6801101721dbc0fe80fb03e2014e1f680b90266127409c8b59054628ac00d82370ae621cc029879d02f706340bd41fd88be27b20f8c133093a04e45ac80110036210c05c876f02521e3c0ea8635054628ac0f886c10d8622743a9829303fa1f5c3f487fe83fb04cc24e813916b2004405c876f02521e3c0ea87bb054628ac65281fd0fcd09863f087f908ba23020f8c133093a04e45ac80110036210c05c876f02521e3c0ea86350f760a8c51581f10fc2216442a87f908ba07a43f4831b0db619dc35541f1827204cc24e8b59002202e43b781290f1e07543dd82a3145607c45ce87d70ffe02d40fec53f138507c609c8133093a2d6400881290f1e1eec1518a2b0fc61fec432830b117a054c28641e990aa025c3fc41d580e201bc3f040fb8b1a04a43c7801b108618d405c876f002204cc24e813916b20a8c51580af13861f740c3830b11d603ec4a540af8f761f8442c80af10a904a609481388193117c06487e30506204c21240c988be054c0648555148e258a064c7a90f660bd43898b42817304bc09c408d82720c642174011827204bc00886290266127451583cb08d20e3447d40118266127409c8b590ede30bc099849d02722d643b78011087e11d43ee8133093a28ac09c8b590612006c4218635118e0c644e8878f011201bc36d86e3113a2344361874b0cb61cf40ea80b900c2202c2a987f7108e0d340f44061902a21940fe87fe802304cc24e8a2b02722d64184801b108618d43b788c7063227443c783fb0c520a8c1e7828712f6004417b83ed00da225404684f3023a04c41c383811386018428084890ca21a540ea87dd011223ac37080c91186196c206845310c902a6327843d188602a406c4143819e0424201848e82070fb42f540af993a02d202ec10300ba13e40574133826604e600d84a8826704cc2ea8139028614fc36a818710de109c07b4143826604e40ea853b03e2189c0fb89e302860f420f8c139026607c43db89c310ad07c609c81330aaa154c4e187ae83ab14ec2538a2b030e273442b87af0aa61eda0c3c53f0a961eda09cc1330baa04e42538a2b030e152429f886f027e212a0c3c237026614ec40b8a15030d04e65038139102e08dc099853b030f17b41f483d0827308dc099853b0baa152429f886f027e17b442583e9030e0f42099c01b108604cc2cb87850d0a1eec0ea878f0c6a07c418c812f0ede04e409f868304c20acc474808884c31a143ee41398ede07c4026831903aa1e3c2cb87850d0a2f943ee801b10861dbc31a8057029a04e441a405780ae1ec2121c14f111908e63eb87f90fee1e9c3ea845b14a907e60fc87a684330ac452a420580ea0a7c460889f149d07e60d087d70ff21fec15887d5180e11144ec41f18b2e19bc2138a0309de17020eac4af065e32020c3c597079a13dc313875e82870fb42b388b8827f08dc467413988be1f0403987228267281c00d88430c6a0f441f488dd18960c643c7812f0ede048c04486db11a6280c1c485e90b72148c2e2412386521f72080c1a105be24da07ec6010cd103a631a876f011222743a5865b114210fc341890d109618a41fc81531335039e097876e80830bac19784391181006e09c80410b4e25e400d40b582a618e422982b301fa291c4b1845c803708e400d405782921ea2020c01b0272015c1f989c913d619a402085fb09a221c202bc01b1406089c397401b80ae1e1407384ab068e0fa454f86690036148408084150c2218ac26685b90b8629a42f6842d0ede05b407488350052209422980b4822f1eac01487b081d314ec0b6813f085a19cc08b88230fb62094074890d0885045e35982b7147904062e381f90bd1039e09c810107a1006e02b801b01cd040602b801b09961274073c8e314ce19a202bc5a70b42006c09c80e702020f44265849d050e20cc27988e300ae20d2080c1390201039e2d3801b0272039c080c97913d61622073c5a7027225e400d813911b61a0c3b78833089e116c4f586cf10a9030e29f80c280af0f8402b8a62818718dc30a8bd2816b1f6c411853f00e60ab4149872302a2054c19c87aa8037139c00d40579456131c2fd86690b1a20ec2a086210df9010633f86810bf6176c334401b89e204e400d867f0d0218142e38041008e13b40808a9f01850106020843f00361adc33f8681016a171c2dc86490c0a17ec263813909da045c534805700a228ac54f86690cda1e3c3b783d1167617641758029056e123c41a847501ce0b3c0e182ff06621f5c0a686090e05039e18e8a2d01b102d62e386490bf6131c2168139030e27ac41487f30c2a19a429f8a690b1a0c043b7401b903e006c05a8029025a1dba05ac01b025a04e405a83c5106902d600d8043098e04e42d38b3b07a2045c05a8835118e0b7454340b5916620d446383b508ea0fec0a18336803704e400d8835118e1e1423b85a7020a04cc0738a8707a1006e09c89eb098e207c014876f08e210b423d88331596279c19e843f0ce628ac53189931092048c33c85e903e21e3c05a85eb1676) (ReplayFast.packedGroup 6 0x1f9c3d283010fad09c629b82708913119c1bd837507a60d8450d835f008e0fac1e8846706ea0dec1e9836114360d7c023859700b217a223fc62901262dc223ac46706f60dd41c083d287d7169c1f585e888e716443ee4471877e305c1e3446b88ae28120fbc4fd12d5024e3148092826b004409a85a10ac207dc2de810881530cbc054866e88cf1a2c0084401865e1004337427b8ace09ea1dbc2c1046e0eda171c24d06320b8a087c28d021e30241b9434787f211a41b28177068e247a231c5670f45112624d897a888f100421e40698c1e01a4171444389f60f141f2853902ee0e9a0c2c3e5030a0f7a21ec0a907a1023e001808e8873285c5b6443783ce0882217c593068910ae0f383d083f70e341e940dd81ba07ea212c0dd097107b606e81ec811f0374047403b81ba00ea06dc0dd01b5036606e80d8882b12bc3c7440d893e1e3a078c0f10f1d0496092878e824304843c7432f865e1e3a193c3270f1d100625a878e86e719cc1b943ff8ce6174a1f4c67309b50f9633d884287bf19fc42143d38cfa210a1e6c68110850f2e2688842878b172442143bd89aa210a1dcc5cb10850da61b4884286d70dac421436186c2210a1afc35f10850db61b6884286df0dbc42143b589a6210a1cec4d710850e562e6884286af0d5c421438d8b8e210a1c4c5bf10850dee2e1884286cf0d9c42143758c8a210a1b2c64710850d563248842868f11ac48a40b58c2a02d21a2c62113310ce62ff84ba866f0ac464842ed8c7a1daa035c45300d50a7600983de83eb0a74176402383ea008a0e0c1f103810cd630a84ce866318fc51e431b8c3a17c2184c55f12510c1618685ae860318ec3e242ff888e0ef2069c9a701a50bde14e87b481c7125407140638652018a179c4f507a500fe026803e85df158c23942df88ce23f216ec63711410b6e15c84bc83ef189c0fb40bd87fa02f2157c625117900b652e802c82670abc09942d58c5e0f92167c62906890ad614d839482230b0408841dd879a0772156c4f50e710a9618989da853f1584338429989ee22c20e4c08b06e9051e0e48146852b12745ac40bb8a0602ea143c04d06690a0e326874084ff18bc40c426d8c4e2072119c62f046508c615b823084bf0804417423185521fca016c7db19360a7c0164201802220fa0f9c8250d0a1f8a0f8c0bf0f12108c1d341e98996210a09cc3770d321a6c41f8139176d0766314866a839f244c41a41c784020f420bec2bb048a021c0f9828e82f718c449880bd0936175a075c0eb0349038e03880e2807318b41e6803882ef1334421415b88c208620a1c32904d904fe0378073089104ce03787be825321bc335410984be179207ec631083610dc0ad40fb85920d92074c2bb128a10aa070c3f10aad035e31882c9046103561898c728183171450140bb90de2dd444340b986321de428440a989461e3a048c63107f626b2046c01110a10226189842e80f70b0436e4061832e14c2029c467106500f603d8a0280630e5c285401b877620ba00ac34d038d004600d884301721dbc099849d02722d6400887bb054628ac1e7863502521e3c0ea80530d06005423f83a700c200c418c842f06aa19bc33682970bfa18042fd840b18a6122c08480d503ae13cc50d82950bc2176c168852f0e7a0a4c3aa874b12121aa445b8261017604fc00b830b15d2252a018c053002a0e9c094878f0036210c31a80b90ede0044099849d02722d641518a2b007a19b42fe85fb140600c436c85c50a5e14ec13f40318266127401e866f0b1a014c094878f0036210c31a80b90ede04e45ac80110f760a8c515873d04fe28fc62387dd061600c2030c131027100f60308139070200f2030c389027100f601e80150022006c42180b90ede014c3418133093a04e45ac81290f1e075431a87bb14560e1c0468c470fba022436d86e3113a234436188e50e96018405b82930aa607a45bc8846811b04e45018133093a19a42fd80fd002a014c05c8a2b051e0a340a1818d09d203ea01ec2eb002a014c094878f0036210c31a80b90ede0044099849d02722d641518a2b079e163408e8a03070e00f4046873d02f609fa046c0c10b8a065c0ec820e807b0054008801b108602e43b780530d0604cc24e813916b204a43c781d50c6a1eec1518a2b188e1f7401880890faa1b6c44e8a8d11a21d2c00b806105260b4c2a9853b137e1eba00ac053017204cc24e84c907fe123c0468015124213c448f40318ede18d439e829301d21d2c3f38835190e1f7a00ac12902660f2c24e8139054602341f9803d07fe13242478a2b0022014c1ce80b916b20244054831901aa15f40be8047039e05dc018801501ad02a604681390266127409484f10801023614181f10272014c099849d002202e450183ff0992123c094878f0036210c31a876f16b21eec1518a2b04fe15a41d480e1052e311c04680a881c31a0c5ac81d505261d543a589090d5222dc05b8095132e038413085fb027e118c336428383e204e40298133093a004405c8a0307fe1324247801b10861dbc5ac81290f1e075431a87bb054628ac45383a904fe304c6238921052610f43aa874b0bf6242445b866d04c20bac18c80e9027d09fe5f2818683e3014c099849d027228ac29d873d114d061e0ea82930eaa1d2c48488b7030e1f843df87b0830f04fc18588eb1295)))) (q (q (ReplayFast.packedGroup 6 0x16040f385950f421d1429d85e30ace15a40cc8a0302fe0114104812f01560d6c31880210002004419e863d002a183c11e824705da23443a480838e3e243432d40158936011422080010022183418b80150d0e260200ac63d0e3e1a1c486865b10361d2432f8014805306f42c086310576091432689ad0e760ff4097893f032e280a010c57f130615fc1ee83d1106a103403d802100520b2416382bb06ee16e4000849102ae18dc041845f00e202843d3854b163a1f02050c0090f59020e4a980090ed101ee0088840805300842dc801100520afc1658083105e01ec346837a810700a401082cb057e1a4c05e87f2805315fc1ee801107a2126c0d6801a8043004401081c5044a006c0008021038a20d411283dd0afe0f442068487016200a422f8082805300440db802901071a4c3b6402986f618dc1c6857f002208a431785dd0bb21634014807106361d2c3e08a4f0a9620843d580a1010629c461681d70282041417480dd04dd06de3b78029036d08961128011045b1a1c4204225871a280a0e2c57f037b0f744be40218afe0f74010816f92fa20d2010c12f07ba15fc112840707ba15fc00880b10452008457180bd07860b5440286930fe502f600883c304f200442dc837b00f6002464b40218bba15fc2ec801101420082058c0b1017a05b60d480e8817b207c37880b1017a1a340b0c38d14d102f6008871f0afe00041ee858d09220f44241849b081a20d40b689130eda20bc343835506f60f7c31b853f06ce1f04404874b05fa197462240b18de217742bf85d900020f7400880bd0162020c0bf820b14060f4424d8835068205b431d89130b721db4417868706f614fc4818524816302f42bf85b907ba00440588a0307a2126c1a0812b0f5620bc00481578d0e0dea095c693077502c62dc80110b8a02c41c640bd8bba15fc2ec85b907ba0044534820b0b8a0e3404180b18d0e01ea041c0a1037901ee3de80091009000600082970bb21774195801107ba15fc04180a1037a082c03d8a03035a0ada010c62f038a223c4de8021017a02c2041c0010afe01ec1ee80110505000603d80830b1e00441ee800104ed02fe0958166817b11dc49240b1897e23fa050c16904520582041c083000202fc195829707ba0044271812f052229a42f185730ade08a40b783c3079a08241f281bb0c0e17ec5e64083800201ec19583dd002208c411b8a0309de17ac2b7822d0452082416b400180f60f7400883cf016208c42198ae309da0cac03d80b10462163c0418001052e02f4003824902ae028450140b18b2a0f74000832b00f6020c1d083cf052e004405884a109da2b8c0428631134e221421042b794ca20ba058c07b025e02c20b3c36106be011a058ca5d154a1f72041c573056e00b62b983ed129d000619583590ae60f3c05f807b06560f7400883a902ce08c40108001052e138c25084ed15c6020c058842311c220ac0164167879e01ec195829707ba00442718433025e2b8c2c786310116059c139860707ca1a1c3bf82a910090d661958359046e074a1acc07b056e0caa118c23114c21db215bc2310ede0a4608d84ef13e9044e2b4837507ca0f4c270811313e90a0e2c78277825e25f41f44225881a0f4205fc32b017e15a40e9c4ef0bd505ee25683d0817f0cac03d8237044a285c05f83cb06ea0f9205fc2310d1a167a03dc011017e01ec0bd81ad8d26207a0bdca09105d01ee0bd80bf06560a5c51f8381046e0edc2768a0302620474271818d131e29f40dd83a9005e000405688e100f505ee0d6817b0363098c0c4ca0309c60e341e6417b865606b451f81d3046e0a5c1ee801102f608a40b48517031204440c8895704ed06262b78a3f046e00441ac84ed053a0a1409884ef077e093403d83aa82f70cac0d68a3f017e0f7400883cf03620acc0bd8ae3064e0ec20bdc011017e16540d882b30afe1a1c203832b035a28fc11b829700221fb44a8818902ae09ac44c82830bc213ac0bd4283846e17ac2b984ed110906c6343877e835b02fc1ee8011035a126c1e881b1036e0adc3b741b186aa15fc27183e4835b052c05f832b052e0f742c68011106a0fa4122816102d208a40b682830afe282c392892307860d541f284c109c205dc0d6874f0522025458d80c6835b06c40d685ea817f02fc195801300220f0c1b68a6888cf0d541f243e994ba033205fc32b017e004c00883c306aa0f7a1e1c68d036d02fe195811b017e108c24183e906aa04b40fd804686570cac09783c287ff18bc27a89ac8787290440f42d586aa00442428163095a09fc16a83c3000d0cae195876e86b31d341ac837f07e60ffc2f5441386aa098c1ef432b85721eb2116c57313be08a419580c504590fae1f58c7b0ed10fae15382a90ec90f8e189813118a50cf6343880484e306642f5868b09dd06661bd83750332201c50d836107a507e636981a483330dec1ba815507a60f941af8483198e06640fc8ae3096e10ca0fcc2490c6207dc209887682ab119c1ba837b07a60f941b0835f1436011c1f5815516b21a142418bae82ab11d4233837b06ea0f4c1b08a1b06be011c1f5827b026a098c1ab833d07ca004423f87bb0912120c1da82a30cde19b41d381550b1a17f429785390a7615a40bf8271098a11cc0fc865b0e92234429b83e284e31314239865b0e92234413888350fbe) (q (ReplayFast.packedGroup 6 0x24c094417986ae0f4a0b6c0730c4a05b20b7c35707bd05b617f8b7681cb03941e941639126179a0b0c3af01e207ba0abc1e90825050627485e8827b16e4004837a82570dec2f583f301ad049e131835502f9044e0928046821b0e2c10f8a02820706cc21240ed8fae1d9c2c780eb812e0432074c023135103960b3837f01bf0fc42f440dd84c60d541e940d786ea059c03540d58d1e20fa069c17707bd03362978029074d01ae1bd83d2806f007c53a4021849a063416283628037153c41f4015894a283a006c76308e10006343801100020e34006849b14d204ac000800d09360044010808901990036513800180520034000849100d6120c24d84ad079a005404488350c2e111403d83cd07da004429d854b0bd607fc534801b0d261eac0828438802b0044435885501a6209401b80150fc5034e0088492817b0f2c50d406b80d600341f68ad501aa17ac05e823b1436059c1e583cc817b00341f681e700221c7c000858d01ae03741d581ad10fa02f441780d308f6119c05583c70796009a06ec00d07da17ac108858100220dd4298817f01ba155464c887c81bb079c000858d0022037443e814f01d503760f380010b1a06843498829027a22ec0fc40d7801a0fb42f5801107da035c21c83cb13260f3206bcc970f790356044800d0ace15cc29d8ad503ce004403580010b1a1eb406a84e308cd035638f883b160e1c9446980d3162e1fca069c14f0d26084c287880481570d541b683d28113280c1af8188801b00342ca83dd07a2034c30b84070156003437880010b1a12440088483081a12b41e688410622035404486a30cca1974349880d06ae208206aca4f08b62b6a069c3dd001a16540b740ab801a16541ee816f06f616e44198637000215245e88a4e801b20ec006873d0aa6215c1bd81130f5d003600688328113211422280a1108e0584014400d801a022422d8834811316342488345106901ee31c85ba801b004438f800107ba163424d807b10ae003442883d1064a21f42bf802910d618e422788a2805305dc1b283e4801b01ec42b844100221c7c00083dd0b1a124405582290622003401483a901620be4432869311920d4c41287e30cba0224405402980220f74114857f0e3e00042c6849106ea0f940bb82f910ca23243f180290d262092006c01107ba02ac1148441062201ec42b871f0002124431c80d301aa0c14072874b0d26196c2278821001a1f7a06ac01107ba02ac114857f0922000403d84410622034c1ba83d310ae212c227869310520034131835702021f9a069c8570e3e1634069884b089e1f1c3a586930eb220a433285f70cba086440580890fcd034e2c6830506a62abc349865d089e035440540ab89360f74215407b89360c9422080110e3e00041ee858d092208a42bf807b10fa1edc425831102260ea405888650f8e1d2c34987591052199432e8643101613041ab83cc80f700441ee82290afe110438f80010b1a1244069807b0622035c05583a90c6e1cf4058882501ba1f8c044812f1022020c32e88a481bb054c46440d7888200441ee82290afe01ec18880d301ae044c1ba87af0f560f4c227800d04c61e9424087a681af18e421180110e3e000439e88af0f8e073404140d5904202243ef40d380222eda058c17706ca199a055c11306ea1ecc0bb83e48113091c1ab80d480d7165456a401587da008400a856d132617aa00ac01500d60f74008816d01d2058c571832680d7008401683830f5a022400a884d106a00a4008812f14060d7c343877f100a206c22f8126802b0084014800107ba126c05585e300d60aec27183db005a0044501838707060f441e680150b06083c0ce822f016102f63bf887d10d6114c55740b18d0e02c2055c3ed084e17aa035c3db09360084016802900020f74271812f140604c421585e30112163400882290b02160c05581670e9a1a1c38f887d0f7a206c402806b144902ae04486310022083c1e6817f0f5a1a1c3bf887d10361c7c5578a2508a61c9443588d107f202ac5808804816321f440d8805069a037a055c245156501ae39688ec80530f742c68011001a20d44e180290ac215a405580b1079e079c571832701d201aa058c3dd07a2003441a89c30052158400883dd045204bc055816d00020cf431e853b081a1a1c3bf887d10a20a4c03880ec81570f740bd800d07ba00441e78ae308650286341845b0ee1022e1ba83d280d71fd434387bd10fa0c04428402989de229a006c021001a092c03e802900d60b1c11b802d01a613ac2f5406b805206f4006824b0b0218c439d807d03ce16540108179014209cc13a8533070a040c1d34029837a003412585810c620ff430783750e7600a42c181e70b2a14ec2b3856901ae01aa006c029037a160c0f38595001a181c3258375011602ac29d8567025e01ae00883e3067a005400880010b1a1a1c3bf887d103621ac029871f029e291c1a6806a811718c4163818b000e022c5f840ab801a192c01080a10a66270c1d340a18052008405087cb03a502860c98a02802b1a1c3de400d805206f42c08595004200540508531138618c41d3846907f207dc003808b001a221405582c713ed02ae3e582708143005401481bd03ce1654000858d002214ec2b385690a5a110c097833d0c7a1a1c3bf87bd10fa21440a78a6f0899005601481bd0b06) (ReplayFast.packedGroup 6 0x14fc30a80ab0b1a02bc1e983cd0bf60d9433487e30446112c07a80e8815f0d840b38a1b01bd02ae29f86150a0e02a63208724803b0c2c3fa801d1075028e0148081011620fc34e8029107e1e94185883b0a7e00043d3886717ce0b9c3de84570896163441a87b30c52319416783650cd60f441c480e4803b054c473829b003a2bd436d86e111a21a9415a8a3301f2008a045c121005101e6014832f0fea1984000883b009201e422b844b08ba115447988350b1a076203cc153065e18dc29f86150186196c602858d00f20bd420080a90cd61ea41e885fb071205e2040c0010116094a022c029059a00043158329063e02042888044811720ec014802b059a004c11b85730e8e223c0e1817f02960e342f3858d0a7e18dc46a8a0a8113296c388870d0d92230c0d7850503c2077c0714083873a0f7a039c3bd084901ae039819880970dec035835d07c9011664a866b020619b2014c81f0d360002006c37b0e85001622b8075092a1a8401b40019076064c0008011000a003441f8029065207fc02683191016280c05683810112311c18187dc801b00140c9804b002a00341aa841301ba0f2c0fc80450416280a022c28d18760a2a006c1930002012c00a883b008a0c64194880b009a004400d847303fe00343c2858d010602d44348a03060602261ca808a810700040c98123008900360ff81930002011419484730022012c00a831910160034026404b83260e04022c0050002064c014c1f701060f341e984e313a900160c983870002064c00282cd0ede0b041638011052e231c4d58029002a10cc0ea801b098a07f40e5865a800b0a5c0c9804505860aec1c38004801b20ec4d5801b060e07f432d8755121208d43ee40058002064c3b788c704c6055c06e801508260f2c025843300220014006866f0b1a20ec4d584c1060e0324057400d83260004131800d034e27aa006c1930002104c27084df0096098c00a80110a7a15dc21683ab001a061a01ec03d0cd5012e0c9800101ba055c209804d09c6280c33783b9038d01160008011032600a40fc804500960f341ef85fb05a20ca4342803d992a00f2025c001032607e416884e316b101160008193005207e40268045093a138c1e683df0bf6218a022cb5905a100f62bf8216800b161c01e860108160b8406d8005054100f612e8c95042d00a61c181928037006c41d40018002210200ac36501a500060008193015a07dc000819310761a3c41f8237002a00a401e8a03025e01141c6802d086602241e6817709ce13a448685e900960a140de88350c62028c30283d281470cfc5c9404b846e17a41e681e9030100f641d819300021a3c41f8237002a04a40fb8297058e0b3401e8a03071a00b41e68177014500f60c9823714060e340d24029846e005409482a5007a012c501812f00860e34016858f00520f34051c90d014500f621982a502520b3401e80ab0fba219c501802d15e502ae11b8433054a0b3401e8297025218dc00a861b0cb61d2446980a30dbe0f32051c5930186054c30d8637098205dc07687e28097085419d403d862a00f4170811d0c0e06dc025405f89360fec224805f01b2123a041c38b023a2832016c38d0059012e18a803d05c20b9412a80da8003210400087ac802b14ec29f812a8003012c0ff81930002104c0ff804b1076064c000868f02ee02ac00a406d871a037200ac2b90aaa185443484530c722f3a000c19303de1a3c036883b032607bc34782b90b2613040bb8ab90106005405181ef0572164c09e8001155e022a000c615087e114c029881100021e7c1788724802b20ec0c9868f098205dc04181ef0572164c00a80a38ff6114c557806a802b064c1e58a1b03d205dc41d81ef0572164c09e83d30bf618141ba88670fba2abc0eb843f00a607f40a08583002a0f42041cab90572155430a880310d2114c075404b8f5a07fc34780830326104c0254083832607fc347804b03a61f7441d819303fe1a3c02584e914060f2c21981d302ee0c1c15c855501660544187806f04b61b8444e88c30e960b4c041845310d20e344e18ac70441012e41d819303ee012c036c3cd140616e41c683950012200a025c3cb03d2280c274804b0146200a025c3cb055613a427384e3086605dc55c82b90aaa185402587dd0352079432d87550e961aa445b820901fa01b419980b68413185441a8499081107961e582ab03d205dc2298869027a05040c0c43703c9012e2198ab905721554059861506ee09640a8830f05ee08fc16889d90db61b8419d845300a6202c46886a510d2270c0c08183009502ae501838d015507fe0fc876e80d70dd403541f9825e064a0d3c375078a0f4a0d2c3cd028207a4192404b8a6e06940d3834b009507de0c981ef8262059a0f3c1e907a1075e189870483a706a409341cf8796104a025c04b0439017602e8346839b00440e2c09f107d06360e7881e805305dc1b28029031a0f7a0dec499085d06de0f483de83670804420412d86aa0f941ef812d072a0dbc023419d871200a20ccc45f02a2155416987550e4624242c68336832704e440f40a3871a028a0c6c20d06d6011a0c5c36903f50086160801306a20c540108a02815b098c160801306aa0474501818d132e0a34128841302ee02b20c4c39514d100061f6856708c600044624129846e15a409540938c52))) (q (ReplayFast.packedGroup 6 0x24a01cc0390001075e3e9800083a70f6c000400b8016000205cc0b9000100c60188000817702ec00041cb83e200020e4c6570001071e1e0800080c7018c000406580ca00020e1c29d000105c60b8800082cb059400041c1843600020decb33000103ce079800080ff01fc00040f781ee00020ddc2f3000105760ae80008373070400041b7855a00020dac43b000106ce1d18000835f23bc00041a9882200020d2c339000106664fc800083171394000418785de00020c2c29f0001060e52b8000823f047c0004115822a00020c0c299000105fe13f800082f32f640004173915600020b4c26d000105863b0800082bf13d400041598dee00020a9c5630001054635f8000829f28e400041478ac200020a1cbe10001050639f80008257072400041258466000204dc09b0001048e0a3800082430f5c000411d970a000208cc9f10001044e48e80008223147400041078bea0002081c3990001016e02d800082032dd400040ff989a000207eca2b000103ee4a4800081f3015c5a640f585020002078c05712b103b6115800081d7166c00040e98a260002072c1730001038e0af800081bf15b400040db872e000206bc5a30001034e103800081a316b400040c98a2e0002061c515000102fe28c8000816f147c00040b589ee0002059c6f1000102be2b780008157168400040a982d20002053c62f00010296313800081470e4c00040998c5a0002046c00102220b040e0408b93960002044c00106ea13d4316856106f614bc3e6860f074e0ff40684085800218b40f4849b07f6056203cc00106ea13d42b080390f4205ea035c00109ea15841ba837b01ae14c429783e5008608ec13d8cc7074e0ed437240578a060002028c689107d013e10087ec809b0ae41538768807f0234427403d8d0e06ca011c2eb009e06d2000c0010d12008a014c2bf048a03fc2618a3a804b0ca44204023804606cc345800080471a1c000401d86ca0ed41ef4009871a179a000c0010d22002200dc2630691002600d8841001200041fb82528037006c4208009007e00a200dc841004626ac000883b00f2274c012855500361f8401b815117dd006e41d802300f200942aa81a100020024014801b06aa098c3b78413057201ac52c838f0fbe1f8c34b83b5073a1fac01e82a3003a1094023805103ba0f9c1ec82650659009641a8001001200a4026883b00361dbc0128be50f4a004c209804d004a098c1aa853f071e015c3d982e3065a029c1da839d01b5006e000849513a600a44d5883b098a163c04281550036196c3a588b7011211643b3408998221a82042c58f098a12544e9853f0b750206241818480f3008c3ee883b00f215544d58001000a20d203cc02900121eb416680bf0641008e0118840807b0c9401e40238116008c41a883b0fba0114035876e80470004014800900461eb201ac43d0cd9008e34b8215036a20fc59d82a3050e0074011803501e2076a01ac1b5042a00d40b08389037101261938126807b159c07080d680270554129400980260024014815500790116159876e8013000400481aa807b094c0004035807a0e2a004c029006a20ec000800904a618dc30a8329024e1a142c68b590b2e011451289870e960b6c3b488bf054e274c5574045808a1dbc3d684650d0a165c29f86150652049c2c68b59058e0c7c11b838b02ce0d7c028819f03762aac0a580c3055222fc3fb8089106901163428597065218ac64a843d16b100f60928166806b20ec00480010fba18dc29f861502a61dbc159848d0405008e1ab818b07be041c089401d86be07ea004c009002706ac00040098052004c1648009107618ac1948127003a00f40118035109a20fc3fa82a7170d00d6014832916b218ac1648001010a1f3c1b881430c1a0f4c1f28105110a11b4111402380261eb40148329059200740228120803b02fc413838a802700240148001107600741a78013029e18dc158869110a2118419a401380261a443de4013869e004c29f883308c204845f38418803b000434b80290012000441d8023034215e400e87df0fd6118434e84730fae090c557813d0fc216341678108803b20ec014853f0c2a00241d480b300020ac401a8005003a037434e85b9109e21741988c0110d10076000883b0c2a0ac429f8005061600a400e883508c218a455787e5020100d641f8029065e0ac40d080b3000220ec400804900f2056c121845c80471f74000883b0052002441f853f024220cc2308be700461a743d340238052004c41d8001001214fc090883308c22f9c3fa400980021a5c0518029000220ec0458081029e02ac05b80fb00121a7440280a50fe100260a786370a7e18540048183027a02a42c68593015e206c011886b06ca0f4a011c2a70896196c4d4875300460d2c04c80348153060c29f861501522892055c2c90c562d6419481270156200c5de8483017e0e2c1e68119141902ae342858d0652185416482a70a1e084405f838a810302043d640a585f6125c4eb40a380021a5c41d80010052020404580b3014602ac052869d0fd502960a7853f0c2a001405280b5016f1a4444340b586aa23dc400818b03d9029616182630a7e037405a885d091a11e431482d3089621a435a80a507f22ee448b40b5871a23da055c83b075a00a40008473003a1fac3eb834f0306002409e814f0c6e) (q (ReplayFast.packedGroup 6 0x9e0bc800c8043028c00680df01560b3c0a18c65000d00360068840801f206c1ab801510d61dfc0108b9d1009003600681ab025d0036013800d0d0e1a3c0d5883f00a2003c1f5826306aa055c04381010002037c07b8119044e066a007c001107e00e40288029001e20d424c861d005a1dd43b2854b00f500b60008039001e20d424c8071005a152c37d8836805b20fc02887ac801b1a3c41f868709ba009c0d5800d005a0232006c001001e06ac0068311008e126401c80290c6e012c60886a10cb6152c02887b30eca05b427f83790f4e1634405835501ee02f40b74051835600b2025c0010356003c3b387e303aa1bec2a5802d0f49011e00086370356003c3b987e110ba0acc006802d0f62152c099889f052500b60168a02807306ac018c13102ce0052014c74f1469009e0d58128803f03840b380830011004e44e874b006d003e0d58432801b037c02b4009943600240234007816a0f42000c0390c9a003c0af804b014a00040318245000e004c02882bf02fe02dc18e800d01160e7c018801f014a091415f80b70c9a044c13580e912d201a4334852b09be0f9200fc0a500520afc049800f137a0224202400d848a0afc326800d022625a404e8197051e04141b9400d857e0914326815f19420214218400780720004013804b0126091405280630c9a003c0af81b7003e00341008061057e11ec0c3806900ee1014089800701121e4c042c195021d01a665080ef013a044a030c00f106a1dbc065809708be01c42ad81e30c6a18e4063814f074a00540bb846f051210d2018c14302220214089400d80961a2c34b800c803f012c0008b45003e2d1a013c099013d000601380690002012a013c03100d200e402880990096029400781530176207c34d868d08f6061c0308089025a10141e5824f004e011c00383ef01b60f22018c0690072012c018800180020712018c1bd014a19340af817302b200c40ae8917000e06cc20183d1103e1a341e280f303a2162a034c03900a20264007804b02aa02fc03480c1082e094c04587dd01220c2c0dc8943019a09043d682b1029a1a2448789d8819b01d440687a90a360ac43588754812303741e28090818304bc0a9868b00c223da034c0a50c9a003c0af824d09660d4418c806880a3003c0c68039009605540288263034e094c0ab808b07a101460aa8050817f00d402540bb814a193412881750366056420180fa816f25c4089826e813f0914053864d032204d409282bd029e2c8a04cc1cb0056045204bc1170ec90186326815f072a0182046cbe515be1d9a01cc013009600e41008067013d02261ba81e903120f92042c0a516e603ea033c329052a022c02dc1a907a100e6009804b039a004c0258067001e1eec03f803908e6022405c805b002200e40dc847300be01fc26287dd011a20fc042889d0e9615643e0812f0ee1023603f805f0072004400787b110ba211449c80e6811702940688a228113004c025806702e607bc04440398072280a044c37507be069c0f3408586160aba02dc7d700b608e2033c013015e012a02fc0a5082a0cbc336404b802608b442080d506f6051c02583ed024206140bd405787da0ebc05985ec80970dd40af837b019900361ba815f107e003402580fc8027335c00981aa806b02941978c95014a0cbc0d4803480730dd41ca8056803f06a4223400f8072003c04c815f00ce0dd4042847703ae07a400f811b00be1282042c039010a0004129406780ce00e2042c039001e028c23c815302e606040a283d080bb0ca40454057831e058201cc22d0356210406a81470071007e04c83fb11b206d40838006801f003c02e801f0272207c02b8139103e1e140ab80fa80af004c00fc05d001e1dbc42080890fba04e440f801f0d22015a00fc76f001e017404487dd003e210430982b3013204e440f808d0f5a00640d7808501a603b4048c15707a1022642082450112035201cc1d30071015e007805d02ae098c0d3830d00ae0f4406b80d480af003c02e815704c6069c0818099011a0acc12c864d02be06bc02b80bf016e014c0dc814b02ea0f444ec84a5047a09a420980dd079614ac5e240858132003c02e80850c9a02640af815102ba05c4495877d000d0216348869702110176007876f0c6a08b40e387ad057201743ee861900321a2c0d6405d845a003c0af809101f6017200cc83300a60062035c13317161ea202ec1c701260ff40d2811302d1015e04c815f028e03040a080bf0dce05d44b9400f813201ac420876f0fea18ec1548085001e129c0d6805d118e014c41b82eb012e015c2148619027208fc09f890b0e350216035884100cf1a2c057405786ea057c02b8067083a027a033c785118e03ec0f4808507be2a1c09c82d90216019c3ed80d9065d015e02b813904bd003e34b806b06ea003c000883e80af05543f5832900ad003e05181af02a202ec1fd894d0366003c09d82671372095a086c2d110360d5c086410986ea057c443837b028e06ec08483e50a5e02ec1da83a6835b06bc0c58173033b03ac1e840af80220142035c6910d0e01aa00cc8cd0abe006203cc0af107d01ae03581ac8073057c01c807902f606741d3412983a60352035c12900d60352094c12901a906e60dc883e83b305342ae41b999a6251a09ac2bd0371000609a800081270ffc000405780ae) (ReplayFast.packedGroup 6 0xc98011025e000400b80110006002c12282bb0ede00141318355000e003c1478019001a025400a886b08a2300c3838009068620d2004c00500160d5400182bb0026002200cc01100ce000a00bc011025e1a1c00380d4801300040088009075202c400583550006091415d8263051e005c03e80ce802f0004001800b057609141aa8263051a0044053888101c6039409b892b04160f3427184e70835004e092801b1235001e00080030022002c1aa826302fa0c9c15d8245051a029c2ea80070026005c09b819b0722023c440401780da002a009c0010baa0044003800b06aa000c12282bb04c60a3c0ab8009075202c400b8013039e2c8200bc00300160aec080812a80270004001800b057609141aa8263051a0044053888101c604dc49582270362002c00180a71102004420d841f09e2030c06485ec80231a2c348800b00060094093400f80160124001400d8006029c004885106522d640d48c95003e0f42005c00d025e002a006c003001601740d5400b801a000c053800b065206a464a829507a1002e0058840801b002c34b8377000609640e0400b8d1e184c004800b009a0062005c83f0d221eb4003c003014e002405482c700f208dc04d8a0300860314017800b04e50016344883f0d0e000c0cc8840800700140978001001a18dc0028009002e009c3b78003000e1864159800f0a8a196c3aa89090d521b5c05680110026017c05c806a802700843de4011801201fc2198851003a1ef2007c003004e0014009883f002200a43de4007800200140ab80090fda0c8c008808b01f602b400387850af60472001c001000a009c3b78009001a005c31b858f0056000c2a2800f0fba1864037865b0eaa24245c58ca50fe202e4402400f800200ac2c78005004e1dbc004800d002e01fc35d87ed10a2201416e806f0eaa24243548b8b0046003c0864003800200ac2c78005004e1dbc004800d002e18dc01f804f0026152430c806f107e000c32d80110eaa20144848ca480570014013805f1081009e34784dd0012009c0d0808d0031009e3d6883f000a00a42c78026805300240e14027800a00343ee84dd0012005c01384330fea000431b85490cb61d5448482f70edd005e00083a9121a02c400b4027800a003400487710fee014c219839b0062211a010c7ed03b22142009c001001200143b780530a960084013804f0c32004c0994027800a10ca010c009007e10cc000854b00fe1fb4004876f00a61aec01b87550d52007603782de8033000431b80190edd0036344800c802f014c0508772801b001401e4003800220fc00886190c6e0024428877f0f7a1524159885b00020ebc0598079024605942f3806507c20fcc1d9801701ea06fc16086ad0416067c0f580030075001634b868b001a008441f81ab001a00ac016868b006a01fc05280090156097433582eb0fba1f5400287f702b61e9a002c0a5015609743ea866b05d6002403f800502b61eb2002c0010c321b541d487af0ca623d4002843f08961b6c422884711a20d9466182b4801b000431b81ab0d1600d403f80a5001220fc05580fd04ba00343b780dd08260e24241801d0c32011401386d504061d544848028804f03f40558035004e07241ea8424803b000407e80ab0c6e00243ef83d109620f543f081c906121e92006c00103561a2c052807f107e02ac33582eb04ba002453686370b1e1f7430c87d5001a1b54497865b029a301c3aa876512120102006c001014a02ac335825d01fa00d40048079046e00340e485e706fa0f541c4801d0fee1da43f888bf0a9205243fc401d800218641758009003a1dc445f82050ee50076000861905d600240378041006622743a582dd07a20074423402d852e0034239402b859a0032014cb8b0095009e004883f00f202ac11b82cf0bda01641fa400d8002002441f8079015603f411b85ed07aa0152004c009025e009a004c0270012017400640098d2e009c004868b00431a7441f4009804e00843dd86970011007e00083cf01010026000800d0d1601fc31b8035005211cc004802b08ae125403a86a10cb6152c41f87a7003e08fc36587b280570004006803500fe0c2c42e87f90f62007c23586528013003401a87eb0fae1e9407c80f101fa038409e81670012048403983cc805320fc00080df001a02ac166802b046e058c3a34027801a009c045802906520a5402d402980020034013876f00be00b40ea808b005208042a2803902ae00c402380ad011a000405681570c6e017c03f80a50f821d5448480b90096052407d87e302d619a2025c7d902661ea2023c0010c6e02943f083d1008a03ac149825d0eaa09f44074039801a009c0574029800218dc00680270ede017c01681d50f7601fc008858f015e20fc2a2803900520a4a01cc02d006207f2016c00d0116062c0ce8784804f0034013819904a5009e3b78001004200343458035004e104c34b883f01fa037c00f8483084a0eac23e8762804f0004006868b006a00840ea89d30f760ddc2c78697107e02ac07e80df01c2009c00f849102ce0bac1d5847d0ec6109424183df0c0603fc0a5802d0072060c0fa87f8807307543f081a30fad00b642a811f03e500a63aa874b121222dc2078260803f0d9400680ab01be007a010c02104a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446945 : (runProg 6 (evenMask 217) (s2446945,get4 s2446945 0) p2446945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h33 h64 h80 h124 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2446945 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1165 71),(R u121 Z2106 121),(R u121 Z2934 121)⟩,⟨⟨Z480,Z4158,Z480,Z480⟩,Z1365,(R Z2274 u124 124),(R (R Z3261 u125 125) u128 128)⟩,⟨(R u80 (R u71 Z733 71) 80),Z1512,(R Z2537 u97 97),Z3658⟩,⟨Z922,(R u80 Z1635 80),(R u101 Z2732 101),Z3959⟩⟩,⟨⟨⟨Z181,Z4067,Z181,Z181⟩,Z1212,Z2169,(R u57 Z2954 57)⟩,⟨Z525,Z1399,Z2361,Z3331⟩,⟨(R u80 Z796 80),Z1535,Z2594,Z3757⟩,⟨Z970,(R Z1761 u97 97),Z2790,Z3979⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u33 Z4099 33),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1242 57),Z2224,(R u57 Z3014 57)⟩,⟨(R u80 Z578 80),Z1425,Z2382,Z3433⟩,⟨(R u65 Z851 65),Z1555,Z2650,Z3833⟩,⟨Z1020,Z1866,Z2836,Z3999⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4139,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1312,(R u60 Z2240 60),Z3158⟩,⟨(R Z675 u16 16),(R Z1495 u125 125),Z2463,Z3568⟩,⟨Z901,Z1589,Z2674,Z3881⟩,⟨Z1095,Z2011,Z2897,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1172 71),(R (R Z2138 u34 34) u41 41),(R u121 Z2942 121)⟩,⟨⟨Z484,Z4164,Z484,Z484⟩,Z1384,(R u101 Z2313 101),(R u64 (R u60 Z3269 60) 64)⟩,⟨(R u71 Z742 71),Z1516,(R (R Z2564 u34 34) u49 49),Z3708⟩,⟨Z945,(R u80 Z1646 80),(R u101 Z2745 101),Z3963⟩⟩,⟨⟨⟨Z186,Z4073,Z186,Z186⟩,Z1219,(R (R Z2194 u35 35) u41 41),(R u121 Z2978 121)⟩,⟨Z538,(R u60 Z1404 60),Z2368,Z3339⟩,⟨(R u80 Z800 80),Z1539,(R Z2619 u35 35),Z3780⟩,⟨Z995,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2794,Z3983⟩⟩,⟨⟨⟨Z334,Z4107,Z334,Z334⟩,(R u121 Z1270 121),Z2228,(R u121 Z3038 121)⟩,⟨Z599,Z1432,Z2409,Z3458⟩,⟨Z859,Z1564,(R u60 Z2655 60),Z3858⟩,⟨Z1051,Z1870,Z2843,(R u33 Z4003 33)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4143,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1326,Z2250,(R (R Z3205 u125 125) u128 128)⟩,⟨(R u80 Z682 80),(R Z1499 u125 125),(R u80 Z2470 80),Z3574⟩,⟨Z905,Z1594,Z2680,Z3943⟩,⟨Z1121,Z2051,(R Z2909 u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2148,Z2946⟩,⟨Z489,Z1391,Z2329,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u71 Z749 71),Z1520,Z2573,Z3715⟩,⟨Z952,Z1751,Z2768,Z3968⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4078,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1223,Z2214,(R u121 Z2982 121)⟩,⟨(R Z545 u67 67),(R u60 Z1409 60),Z2372,Z3359⟩,⟨(R u80 Z804 80),Z1544,Z2642,Z3786⟩,⟨Z1000,(R (R Z1842 u34 34) u35 35),Z2798,Z3990⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),Z4112,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u121 Z1277 121),Z2232,(R Z3050 u124 124)⟩,⟨Z631,(R Z1444 u124 124),Z2418,Z3508⟩,⟨Z879,Z1580,Z2660,Z3862⟩,⟨Z1062,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2855 u103 103),Z4013⟩⟩,⟨⟨⟨Z453,Z4148,Z453,Z453⟩,Z1337,Z2256,(R Z3209 u125 125)⟩,⟨(R u80 Z693 80),Z1503,(R u80 Z2479 80),Z3589⟩,⟨Z909,Z1600,Z2689,Z3948⟩,⟨Z1129,Z2056,(R u57 Z2915 57),Z4034⟩⟩⟩,⟨⟨⟨⟨Z161,Z4061,Z161,Z161⟩,Z1196,Z2165,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z512,Z1395,Z2348,(R u64 (R u60 Z3282 60) 64)⟩,⟨(R u80 Z790 80),Z1530,Z2588,Z3722⟩,⟨(R Z964 u67 67),Z1755,Z2783,Z3974⟩⟩,⟨⟨⟨Z293,(R u33 Z4089 33),Z293,Z293⟩,Z1227,Z2220,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z570,(R u60 Z1414 60),Z2377,Z3388⟩,⟨(R u65 Z843 65),Z1550,Z2646,Z3823⟩,⟨Z1011,Z1848,Z2806,Z3994⟩⟩,⟨⟨⟨(R u80 (R u71 Z369 71) 80),Z4134,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1288,Z2236,(R u64 (R u60 Z3064 60) 64)⟩,⟨(R Z646 u69 69),Z1474,(R Z2430 u103 103),Z3550⟩,⟨Z894,Z1584,(R u60 Z2664 60),Z3874⟩,⟨(R Z1074 u69 69),(R u101 Z1936 101),Z2886,Z4018⟩⟩,⟨⟨⟨Z470,Z4153,Z470,Z470⟩,Z1341,Z2264,Z3255⟩,⟨(R u7 Z722 7),Z1507,(R u121 Z2523 121),Z3619⟩,⟨Z913,(R u64 Z1610 64),(R Z2697 u124 124),Z3954⟩,⟨(R u7 Z1148 7),(R u121 Z2093 121),(R u57 (R (R Z2929 u41 41) u49 49) 57),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1167 71),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨Z481,Z4160,Z481,Z481⟩,Z1366,(R u101 Z2304 101),(R Z3262 u128 128)⟩,⟨(R u80 (R u71 Z736 71) 80),Z1513,Z2541,Z3689⟩,⟨Z926,(R u80 Z1638 80),(R u101 Z2736 101),Z3960⟩⟩,⟨⟨⟨Z183,Z4070,Z183,Z183⟩,Z1213,Z2170,(R u57 Z2955 57)⟩,⟨Z526,Z1400,Z2365,Z3333⟩,⟨(R u80 Z797 80),Z1536,(R (R Z2615 u35 35) u49 49),Z3763⟩,⟨Z989,(R Z1763 u97 97),Z2791,Z3980⟩⟩,⟨⟨⟨(R u71 Z321 71),(R u33 Z4101 33),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),Z2225,(R u57 Z3015 57)⟩,⟨(R u80 Z579 80),Z1426,Z2388,Z3437⟩,⟨(R u65 Z853 65),Z1558,Z2651,Z3835⟩,⟨Z1021,Z1867,Z2837,Z4000⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4140,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1313,Z2241,(R u64 Z3173 64)⟩,⟨(R Z678 u16 16),(R Z1496 u125 125),(R u80 Z2465 80),Z3569⟩,⟨Z902,Z1590,Z2676,Z3939⟩,⟨Z1104,(R (R Z2035 u38 38) u39 39),Z2898,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u33 Z4051 33),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1174 71),(R (R Z2139 u34 34) u41 41),(R u121 Z2943 121)⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,Z1388,(R u101 Z2317 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u71 Z745 71),Z1517,(R (R Z2565 u34 34) u49 49),Z3710⟩,⟨Z947,(R Z1654 u128 128),(R Z2748 u125 125),Z3964⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,Z1220,(R Z2195 u35 35),(R u121 Z2979 121)⟩,⟨(R Z540 u67 67),Z1406,Z2369,Z3341⟩,⟨(R u80 Z801 80),Z1540,Z2627,Z3782⟩,⟨Z996,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2795,Z3984⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4108,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1271 121),(R u60 Z2229 60),(R u121 Z3039 121)⟩,⟨Z602,Z1434,Z2411,Z3465⟩,⟨Z864,Z1565,(R u60 Z2656 60),Z3859⟩,⟨Z1054,(R u101 Z1891 101),Z2847,Z4009⟩⟩,⟨⟨⟨Z436,Z4145,Z436,Z436⟩,Z1331,Z2251,(R (R Z3206 u125 125) u128 128)⟩,⟨Z685,Z1500,Z2472,Z3577⟩,⟨Z906,Z1595,Z2683,Z3944⟩,⟨Z1125,Z2053,(R Z2910 u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1193,Z2150,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z492,Z1392,Z2341,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u71 Z751 71),Z1527,Z2580,Z3716⟩,⟨Z956,Z1752,Z2771,Z3971⟩⟩,⟨⟨⟨Z261,(R u33 Z4079 33),Z261,Z261⟩,Z1224,Z2217,Z2999⟩,⟨Z546,(R u60 Z1410 60),Z2374,Z3382⟩,⟨(R u80 Z805 80),Z1545,Z2643,Z3789⟩,⟨Z1001,(R Z1844 u34 34),Z2799,Z3991⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4113,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1279 121),(R u60 Z2233 60),(R u64 (R u60 Z3057 60) 64)⟩,⟨Z635,(R Z1445 u124 124),Z2420,Z3509⟩,⟨Z882,Z1581,(R u60 Z2661 60),Z3863⟩,⟨Z1067,(R u101 Z1932 101),(R Z2858 u103 103),Z4015⟩⟩,⟨⟨⟨Z456,Z4149,Z456,Z456⟩,Z1338,Z2258,Z3211⟩,⟨Z703,Z1504,(R Z2482 u128 128),Z3610⟩,⟨Z910,Z1603,Z2692,Z3951⟩,⟨(R u7 Z1137 7),Z2057,(R u57 Z2918 57),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4063,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1200,Z2166,(R u57 Z2951 57)⟩,⟨(R (R Z519 u3 3) u9 9),Z1396,Z2356,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R u80 Z791 80),Z1531,Z2589,Z3724⟩,⟨(R Z966 u67 67),Z1758,Z2784,Z3975⟩⟩,⟨⟨⟨(R Z295 u69 69),(R u33 Z4091 33),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1228,Z2221,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z572 u16 16),Z1421,Z2378,Z3390⟩,⟨(R u65 Z845 65),Z1551,Z2647,Z3824⟩,⟨Z1017,Z1849,(R (R Z2830 u39 39) u53 53),Z3995⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4135,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1309,(R u60 Z2237 60),(R u60 Z3076 60)⟩,⟨(R Z647 u69 69),Z1475,(R Z2434 u103 103),Z3563⟩,⟨Z895,Z1585,(R u60 Z2665 60),Z3875⟩,⟨(R Z1075 u69 69),(R u101 Z1937 101),Z2888,Z4019⟩⟩,⟨⟨⟨Z472,Z4154,Z472,Z472⟩,Z1362,Z2267,(R (R Z3258 u125 125) u128 128)⟩,⟨(R u7 Z723 7),Z1508,(R u121 Z2525 121),Z3620⟩,⟨Z915,(R Z1627 u16 16),(R Z2698 u124 124),Z3955⟩,⟨(R u71 Z1158 71),(R u121 Z2096 121),(R u121 Z2930 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1169 71),(R Z2112 u97 97),(R u121 Z2937 121)⟩,⟨⟨Z482,Z4161,Z482,Z482⟩,Z1378,(R u101 Z2307 101),(R Z3263 u125 125)⟩,⟨(R u80 (R u71 Z739 71) 80),Z1514,(R (R Z2562 u34 34) u49 49),Z3696⟩,⟨(R (R Z938 u3 3) u17 17),Z1643,(R u101 Z2738 101),Z3961⟩⟩,⟨⟨⟨Z184,Z4071,Z184,Z184⟩,Z1215,(R (R Z2191 u35 35) u41 41),(R u57 Z2956 57)⟩,⟨Z529,(R u60 Z1401 60),Z2366,Z3335⟩,⟨(R u80 Z798 80),Z1537,(R Z2616 u49 49),Z3775⟩,⟨Z992,Z1799,Z2792,Z3981⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4105,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1265 121),(R u60 Z2226 60),(R u121 Z3036 121)⟩,⟨(R u80 Z583 80),Z1428,Z2389,Z3439⟩,⟨(R u65 Z854 65),Z1559,(R u60 Z2652 60),Z3839⟩,⟨Z1022,Z1868,Z2839,Z4001⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4141,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1314,(R u60 Z2242 60),Z3183⟩,⟨(R u80 Z679 80),(R Z1497 u125 125),Z2466,Z3570⟩,⟨Z903,Z1591,Z2677,Z3940⟩,⟨Z1107,Z2048,(R Z2906 u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4053,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1175 71),(R Z2140 u41 41),(R u121 Z2944 121)⟩,⟨Z487,Z1389,(R u101 Z2320 101),(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u71 Z746 71),Z1518,(R (R Z2566 u34 34) u49 49),Z3712⟩,⟨Z948,Z1749,Z2753,Z3965⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4075,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1221,Z2203,(R u121 Z2980 121)⟩,⟨(R Z541 u67 67),(R u60 Z1407 60),Z2370,Z3353⟩,⟨(R u80 Z802 80),Z1541,Z2630,Z3783⟩,⟨Z997,Z1818,Z2796,(R u33 Z3985 33)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4109,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1274 121),Z2230,(R u121 Z3040 121)⟩,⟨Z628,Z1437,Z2414,Z3505⟩,⟨Z875,Z1566,Z2657,Z3860⟩,⟨Z1058,(R u101 Z1892 101),Z2850,Z4010⟩⟩,⟨⟨⟨Z440,Z4146,Z440,Z440⟩,Z1335,Z2253,(R (R Z3207 u125 125) u128 128)⟩,⟨Z687,Z1501,(R u80 Z2474 80),Z3578⟩,⟨Z907,Z1597,Z2685,Z3945⟩,⟨Z1126,Z2054,(R Z2911 u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨Z87,Z4059,Z87,Z87⟩,Z1194,Z2161,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z493,Z1393,Z2342,(R u64 Z3279 64)⟩,⟨(R u80 Z787 80),Z1528,Z2583,Z3718⟩,⟨Z958,Z1753,Z2780,Z3972⟩⟩,⟨⟨⟨Z287,(R u33 Z4085 33),Z287,Z287⟩,Z1225,Z2218,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z555,(R u60 Z1412 60),Z2375,Z3385⟩,⟨(R u80 Z806 80),Z1546,Z2644,Z3791⟩,⟨Z1004,Z1845,Z2802,Z3992⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4132,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1280 121),Z2234,(R u64 (R u60 Z3058 60) 64)⟩,⟨Z641,(R Z1446 u124 124),Z2424,Z3512⟩,⟨Z891,Z1582,(R u60 Z2662 60),Z3864⟩,⟨(R Z1070 u69 69),(R u101 Z1933 101),Z2859,Z4016⟩⟩,⟨⟨⟨Z459,Z4151,Z459,Z459⟩,Z1339,Z2260,(R u64 Z3215 64)⟩,⟨Z705,Z1505,(R u121 Z2516 121),Z3613⟩,⟨Z911,Z1604,(R Z2694 u124 124),Z3952⟩,⟨(R u7 Z1139 7),(R Z2059 u103 103),(R u57 Z2922 57),(R u33 Z4036 33)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4064,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1206,Z2167,(R u57 Z2952 57)⟩,⟨Z522,Z1397,Z2358,(R u64 Z3284 64)⟩,⟨(R u80 Z794 80),Z1533,Z2591,Z3754⟩,⟨(R Z967 u67 67),(R Z1759 u97 97),Z2786,Z3976⟩⟩,⟨⟨⟨(R Z297 u69 69),(R u33 Z4093 33),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1235,Z2222,(R u57 Z3012 57)⟩,⟨(R u80 Z573 80),Z1422,Z2380,Z3427⟩,⟨(R u65 Z847 65),Z1553,Z2648,Z3825⟩,⟨Z1018,Z1852,Z2833,Z3997⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4136,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1310,Z2238,(R u57 Z3112 57)⟩,⟨Z652,Z1476,Z2435,Z3564⟩,⟨Z897,Z1586,Z2666,Z3876⟩,⟨Z1076,(R u101 Z1939 101),Z2889,(R u33 Z4020 33)⟩⟩,⟨⟨⟨Z476,Z4156,Z476,Z476⟩,Z1363,(R Z2272 u124 124),(R (R Z3259 u125 125) u128 128)⟩,⟨(R u7 Z725 7),Z1510,(R u121 Z2529 121),Z3653⟩,⟨Z916,Z1633,(R Z2699 u124 124),Z3956⟩,⟨(R u71 Z1161 71),(R u121 Z2100 121),(R u121 Z2932 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4049,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u71 Z1171 71),Z2117,(R u121 Z2938 121)⟩,⟨⟨Z483,Z4163,Z483,Z483⟩,Z1381,(R u101 Z2311 101),(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u80 (R u71 Z740 71) 80),Z1515,(R Z2563 u49 49),Z3707⟩,⟨Z944,(R u80 Z1644 80),(R u101 Z2742 101),Z3962⟩⟩,⟨⟨⟨Z185,Z4072,Z185,Z185⟩,Z1217,(R Z2193 u41 41),(R u121 Z2977 121)⟩,⟨Z535,(R u60 Z1403 60),Z2367,Z3337⟩,⟨(R u80 Z799 80),Z1538,(R (R Z2618 u35 35) u49 49),Z3776⟩,⟨Z994,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2793,Z3982⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4106,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u121 Z1268 121),Z2227,(R u121 Z3037 121)⟩,⟨Z596,Z1431,(R (R Z2406 u39 39) u45 45),Z3452⟩,⟨(R u65 Z856 65),Z1560,Z2654,Z3854⟩,⟨Z1023,Z1869,Z2841,Z4002⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4142,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1322,(R u60 Z2243 60),Z3204⟩,⟨(R u80 Z681 80),(R Z1498 u125 125),(R u80 Z2468 80),Z3572⟩,⟨Z904,Z1592,Z2679,Z3942⟩,⟨Z1120,Z2049,(R Z2907 u128 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1177,(R (R Z2141 u34 34) u41 41),(R (R u121 Z2945 121) u125 125)⟩,⟨Z488,Z1390,(R Z2325 u125 125),(R u64 (R u60 Z3275 60) 64)⟩,⟨(R u71 Z748 71),Z1519,(R Z2567 u34 34),Z3713⟩,⟨Z950,Z1750,Z2766,(R u33 Z3966 33)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4077,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1222,Z2207,(R u121 Z2981 121)⟩,⟨(R Z544 u67 67),Z1408,Z2371,Z3357⟩,⟨(R u80 Z803 80),Z1542,Z2641,Z3784⟩,⟨Z999,(R (R Z1839 u34 34) u35 35),Z2797,Z3987⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),Z4110,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u121 Z1276 121),(R u60 Z2231 60),(R u121 Z3041 121)⟩,⟨Z629,(R Z1443 u124 124),Z2415,Z3506⟩,⟨Z877,Z1579,(R u60 Z2658 60),Z3861⟩,⟨Z1060,(R u101 Z1901 101),(R Z2853 u103 103),Z4011⟩⟩,⟨⟨⟨Z452,Z4147,Z452,Z452⟩,Z1336,Z2254,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u80 Z690 80),Z1502,(R u80 Z2476 80),Z3579⟩,⟨Z908,Z1598,Z2686,(R u33 Z3946 33)⟩,⟨Z1128,Z2055,(R u57 Z2914 57),Z4033⟩⟩⟩,⟨⟨⟨⟨Z141,Z4060,Z141,Z141⟩,Z1195,Z2164,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z503,Z1394,Z2345,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R u80 Z788 80),Z1529,Z2586,Z3721⟩,⟨Z961,Z1754,Z2781,Z3973⟩⟩,⟨⟨⟨Z290,(R u33 Z4087 33),Z290,Z290⟩,Z1226,Z2219,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z569 u16 16),(R u60 Z1413 60),Z2376,Z3386⟩,⟨(R u65 Z840 65),Z1547,Z2645,Z3792⟩,⟨Z1005,Z1846,Z2804,Z3993⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),Z4133,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1282,(R u60 Z2235 60),(R u64 (R u60 Z3059 60) 64)⟩,⟨Z644,Z1469,Z2427,Z3515⟩,⟨Z892,Z1583,Z2663,Z3866⟩,⟨(R Z1072 u69 69),(R u101 Z1934 101),Z2862,Z4017⟩⟩,⟨⟨⟨Z469,Z4152,Z469,Z469⟩,Z1340,Z2262,(R u64 Z3221 64)⟩,⟨(R u7 Z716 7),Z1506,(R u121 Z2519 121),Z3616⟩,⟨Z912,Z1606,(R Z2695 u124 124),Z3953⟩,⟨(R u7 Z1146 7),(R Z2061 u103 103),(R u57 Z2925 57),Z4038⟩⟩⟩,⟨⟨⟨⟨Z179,(R u33 Z4065 33),Z179,Z179⟩,Z1210,Z2168,(R u57 Z2953 57)⟩,⟨Z523,(R u60 Z1398 60),Z2359,Z3328⟩,⟨(R u80 Z795 80),Z1534,Z2592,Z3756⟩,⟨(R Z969 u67 67),(R Z1760 u97 97),Z2788,Z3978⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u33 Z4095 33),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u57 Z1239 57),Z2223,(R u57 Z3013 57)⟩,⟨(R u80 Z577 80),Z1423,Z2381,Z3432⟩,⟨(R u65 Z849 65),Z1554,(R u60 Z2649 60),Z3830⟩,⟨Z1019,Z1865,Z2834,Z3998⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4138,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1311,(R u60 Z2239 60),(R u57 Z3118 57)⟩,⟨(R Z673 u16 16),Z1481,Z2462,Z3566⟩,⟨Z899,Z1588,(R u60 Z2667 60),Z3877⟩,⟨Z1094,(R u101 Z1940 101),Z2892,Z4022⟩⟩,⟨⟨⟨Z479,Z4157,Z479,Z479⟩,Z1364,(R Z2273 u124 124),(R (R Z3260 u125 125) u128 128)⟩,⟨(R Z728 u16 16),Z1511,(R u121 Z2532 121),Z3656⟩,⟨Z917,Z1634,(R u101 Z2729 101),Z3958⟩,⟨(R u71 Z1163 71),(R u121 Z2102 121),(R u121 Z2933 121),Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446945 ok2446945)
