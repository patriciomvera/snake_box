import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2477524 : Store4 := (node (node (node (node (node (lf 155653) (lf 55531042054213) (lf 7449960491) (lf 3539325)) (node (lf 7896026205551422750854) (lf 62127843418185) (lf 132507192107241) (lf 126454307012636)) (node (lf 11544101026) (lf 1008925627905638552) (lf 8658083937) (lf 1597632)) (node (lf 7084346957107568115856) (lf 123710025212113) (lf 3260747) (lf 125359358771296))) (node (node (lf 1188959098322862084) (lf 8486466157489704943750) (lf 68726792429613) (lf 1572999)) (node (lf 14832345243) (lf 8265082710607389065360) (lf 811091) (lf 15302197348)) (node (lf 11879653513) (lf 68725987057749) (lf 1157564759124345056) (lf 14362894422)) (node (lf 104466155389082) (lf 7181492323) (lf 3539287) (lf 104466155389082))) (node (node (lf 1302663) (lf 745549) (lf 139104127393965) (lf 17046757502)) (node (lf 10671579287) (lf 120960776315076) (lf 8523833451) (lf 131952938975276)) (node (lf 7449485359) (lf 123709890863261) (lf 3260687) (lf 126457259802696)) (node (lf 69823216705567) (lf 13208364209916567371846) (lf 3408231) (lf 69823216705567))) (node (node (lf 1237139) (lf 14832771277) (lf 132507192090799) (lf 15436284006)) (node (lf 106113677893785) (lf 6510288983) (lf 70927023726687) (lf 16912924796)) (node (lf 1369121227842879504) (lf 105785658223678075989245982) (lf 3473717) (lf 16913129596)) (node (lf 140200551866527) (lf 62129454227529) (lf 3252619) (lf 140200551866527)))) (node (node (node (lf 1335443) (lf 117111747322053) (lf 1941613) (lf 3441023)) (node (lf 88520954929289) (lf 53331750363153) (lf 132507057856721) (lf 11544100908)) (node (lf 100616656707747) (lf 104576584825608357357961242) (lf 70926889525345) (lf 14228652116)) (node (lf 417811) (lf 123709890961569) (lf 3342673) (lf 139653010145376))) (node (node (lf 110512261243017) (lf 99135754527523827993837576) (lf 132507057873125) (lf 1105999)) (node (lf 1810589) (lf 6107603027) (lf 2089191) (lf 17047027838)) (node (lf 837765199746654370) (lf 68725987057693) (lf 3252619) (lf 15435874371)) (node (lf 12550774941) (lf 1603340847951945826) (lf 3318163) (lf 12550774941))) (node (node (lf 1187857) (lf 1794253) (lf 9298240007367613317292) (lf 1491096)) (node (lf 14966841503) (lf 52232775721031) (lf 8255135803) (lf 1573046)) (node (lf 7449600047) (lf 9298167940976811344028) (lf 3326231) (lf 14228774996)) (node (lf 106115691405487) (lf 13208364209366475784230) (lf 3211631) (lf 106115691405487))) (node (node (lf 14295474323) (lf 13758931085) (lf 140203773485287) (lf 11275567132)) (node (lf 106113677861009) (lf 5973385289) (lf 14093889002893577404478) (lf 109963645616186)) (node (lf 106114751783081) (lf 140202833862871) (lf 3244351) (lf 123159530176596)) (node (lf 17248559295) (lf 128108608659625) (lf 3449251) (lf 17248559295)))) (node (node (node (lf 73735) (lf 1026932878649893058) (lf 68726792478821) (lf 1245319)) (node (lf 972865490711134344) (lf 132506252353741) (lf 9445818464107210014896) (lf 1376323)) (node (lf 100617059360931) (lf 122060556427418) (lf 141304359002305) (lf 15436611686)) (node (lf 12819292311) (lf 9445746397716005191888) (lf 3391829) (lf 139653278580836))) (node (node (lf 95118293082253) (lf 114912455598217) (lf 139104127639725) (lf 14362402902)) (node (lf 6375612447) (lf 1744981) (lf 1892535) (lf 109962706092076)) (node (lf 1450157) (lf 123709890978005) (lf 3449251) (lf 17046683715)) (node (lf 16980123821) (lf 15906709733) (lf 3490145) (lf 16980123821))) (node (node (lf 11879456905) (lf 1794243) (lf 69826572574823) (lf 1597592)) (node (lf 53328528777233) (lf 12617996333166656798742) (lf 1711438235534573660) (lf 1491023)) (node (lf 16040452267) (lf 53332690034775) (lf 3227943) (lf 15034081376)) (node (lf 106115691372703) (lf 1908841) (lf 3342703) (lf 106115691372703))) (node (node (lf 14228357272) (lf 647239) (lf 9372022478413690945710) (lf 13087506460)) (node (lf 1335331) (lf 119311441764505) (lf 17114718399) (lf 117660227125306)) (node (lf 97318390276241) (lf 9371954918370892693662) (lf 3227973) (lf 138552693194836)) (node (lf 565315) (lf 132506789388489) (lf 3187075) (lf 565315)))) (node (node (node (lf 1122439) (lf 98530627489893313900199942) (lf 62129722662957) (lf 1490951)) (node (lf 102815008776339) (lf 123709085524113) (lf 9445818463007429755056) (lf 1695912)) (node (lf 11879653543) (lf 53332555816989) (lf 141304224686305) (lf 13422362691)) (node (lf 11585104751532957909034) (lf 9445746397715736690848) (lf 3539285) (lf 138554572243056))) (node (node (lf 9961593105864873607174) (lf 8560226109437932765320) (lf 139104396091597) (lf 15435874311)) (node (lf 6375596055) (lf 1531274456747122756) (lf 8523849851) (lf 117659287601196)) (node (lf 15906218125) (lf 123709890928845) (lf 3326217) (lf 116561655005256)) (node (lf 138550948757660) (lf 61029942616163) (lf 3424613) (lf 138550948757660))) (node (node (lf 14027202705) (lf 5436448837) (lf 110621361578709332567638062) (lf 14228324436)) (node (lf 106113677910169) (lf 53332287348821) (lf 17249050845) (lf 15033876576)) (node (lf 8781505959783715651750) (lf 69825364451415) (lf 3309873) (lf 15436734566)) (node (lf 105015911309487) (lf 7584161895) (lf 3457393) (lf 105015911309487))) (node (node (lf 118207768879251) (lf 1695943) (lf 111225898279995991999184944) (lf 116558702215196)) (node (lf 11611218083) (lf 123709622493337) (lf 8658083965) (lf 131953878499386)) (node (lf 106114751733905) (lf 106390194929471084095537184) (lf 3342663) (lf 126458199326806)) (node (lf 1614019) (lf 1080992019110461640) (lf 3416479) (lf 1614019))))) (node (node (node (node (lf 9518817198302440767492) (lf 55530236715013) (lf 16040960235) (lf 3359103)) (node (lf 10805780631) (lf 62128917192781) (lf 132507192107217) (lf 131951865233436)) (node (lf 15302230178) (lf 977398781112287384) (lf 70927023743073) (lf 13423345736)) (node (lf 8855234388183685070992) (lf 123710025212065) (lf 3293515) (lf 126458870415456))) (node (node (lf 92919001391241) (lf 1646665) (lf 59930162339885) (lf 1597575)) (node (lf 1319069) (lf 8855378520966094717072) (lf 811059) (lf 15436415078)) (node (lf 15637815465) (lf 53332555767837) (lf 1157564759124213952) (lf 15033172035)) (node (lf 12953542829) (lf 6913024035) (lf 3359067) (lf 12953542829))) (node (node (lf 1433735) (lf 12175328519692063703106) (lf 9298240007368016167084) (lf 10470227996)) (node (lf 12819095707) (lf 1761367) (lf 8523833435) (lf 138550008840236)) (node (lf 7449468971) (lf 139103322218653) (lf 3293455) (lf 131954818023496)) (node (lf 1432179320012783646) (lf 13208364209916567371814) (lf 3424615) (lf 1432179320012783646))) (node (node (lf 1269907) (lf 15906513101) (lf 140203907735783) (lf 16107372656)) (node (lf 123705863938201) (lf 5973401673) (lf 69827243663423) (lf 17047142526)) (node (lf 1369155862660497424) (lf 123710025195735) (lf 3506485) (lf 17046683727)) (node (lf 9371810785588751483038) (lf 7047258185) (lf 3375481) (lf 9371810785588751483038)))) (node (node (node (lf 1597587) (lf 125908377215173) (lf 62129722712165) (lf 3473791)) (node (lf 119307817394327) (lf 62128917192721) (lf 132507057856689) (lf 1491112)) (node (lf 100617059377319) (lf 14967087323) (lf 8657969249) (lf 14362869846)) (node (lf 2523186) (lf 141302345474257) (lf 3195219) (lf 126459138850916))) (node (node (lf 756688309946753158) (lf 99135754527527676485877768) (lf 139104396091627) (lf 1695879)) (node (lf 14832345229) (lf 6107619411) (lf 2089175) (lf 12215222316)) (node (lf 1417261) (lf 68725718556749) (lf 3285391) (lf 15436636262)) (node (lf 16980074669) (lf 1603338648727339076) (lf 3342687) (lf 16980074669))) (node (node (lf 5435957257) (lf 1925325) (lf 1957999) (lf 12483493946)) (node (lf 8191210140627843104918) (lf 12617996333166656897094) (lf 2072701) (lf 1491011)) (node (lf 11879702699) (lf 9298154428528259072156) (lf 3178785) (lf 14362001487)) (node (lf 106115691405471) (lf 16040911047) (lf 3244399) (lf 106115691405471))) (node (node (lf 14295474329) (lf 15906611405) (lf 9372026984762366017742) (lf 12215091228)) (node (lf 123705863905425) (lf 6510288969) (lf 14093889002893577273406) (lf 12482895930)) (node (lf 132503030849705) (lf 123710025162911) (lf 3277119) (lf 125358553464916)) (node (lf 141300197744817) (lf 132506789404873) (lf 3473785) (lf 141300197744817)))) (node (node (node (lf 188423) (lf 1026937276964839618) (lf 59930565189677) (lf 10470088732)) (node (lf 32437673631771) (lf 123709085556881) (lf 8892402629997261095088) (lf 1597608)) (node (lf 127005875364007) (lf 1810525) (lf 141304358904033) (lf 16107700336)) (node (lf 12282290327) (lf 8302034753247350751392) (lf 3424597) (lf 131956831289446))) (node (node (lf 112161730035853) (lf 128107668971721) (lf 139104396091621) (lf 15033171975)) (node (lf 4228112411) (lf 12544200349672429731908) (lf 1761463) (lf 11543371820)) (node (lf 1417357) (lf 139103322218715) (lf 3482023) (lf 17047249022)) (node (lf 16980123805) (lf 15906676933) (lf 3514795) (lf 16980123805))) (node (node (lf 14026940553) (lf 1925315) (lf 62129856897071) (lf 13423018056)) (node (lf 1297054836638056464) (lf 14967038151) (lf 1711436586065690716) (lf 1695926)) (node (lf 12819226791) (lf 69825498701915) (lf 3309863) (lf 15301640271)) (node (lf 140200686117047) (lf 62129454243941) (lf 3375473) (lf 140200686117047))) (node (node (lf 1237015) (lf 778319) (lf 1974385) (lf 109961632350236)) (node (lf 2886000675) (lf 123709622509721) (lf 140203773386943) (lf 123157785346106)) (node (lf 132503030833321) (lf 9371950412022486253726) (lf 3211591) (lf 139652204838996)) (node (lf 581699) (lf 132506789388457) (lf 3219847) (lf 581699)))) (node (node (node (lf 1237127) (lf 98531217785703672605851654) (lf 68727060930637) (lf 1491079)) (node (lf 837756402579759250) (lf 132505178546321) (lf 1007715) (lf 14228455508)) (node (lf 11342766217) (lf 68725718605909) (lf 141304224686273) (lf 13423370312)) (node (lf 11585104751532957909018) (lf 9445746396616225063072) (lf 3359063) (lf 139654083887216))) (node (node (lf 1187975) (lf 8560262138234951729288) (lf 139104396091565) (lf 15436144742)) (node (lf 6375858207) (lf 14832836821) (lf 8389615723) (lf 123156845821996)) (node (lf 1433647) (lf 139103322218709) (lf 3162383) (lf 117661166649416)) (node (lf 138551351410844) (lf 57731273482311) (lf 3457381) (lf 138551351410844))) (node (node (lf 7674638256168252833928) (lf 6241787981) (lf 110621361574202983892762670) (lf 14362542166)) (node (lf 123705863954585) (lf 48934106603593) (lf 16980484317) (lf 15302312036)) (node (lf 1450033) (lf 69825364418591) (lf 3375413) (lf 16107044943)) (node (lf 105015911309471) (lf 62129454243913) (lf 3482023) (lf 105015911309471))) (node (node (lf 100615985504407) (lf 1827023) (lf 111225898279995991998988336) (lf 117658213859356)) (node (lf 15369314467) (lf 119311307448473) (lf 70927023841393) (lf 138550948364346)) (node (lf 132504104607913) (lf 106390194929471083827036192) (lf 3490121) (lf 131955757547606)) (node (lf 1630403) (lf 1049465172316979368) (lf 3441021) (lf 1630403))))) (node (node (node (node (lf 1204359) (lf 55531042086981) (lf 15906726059) (lf 3383707)) (node (lf 10268893321) (lf 53331750395921) (lf 132507192107185) (lf 138548935098396)) (node (lf 1368103) (lf 1794139) (lf 8658067569) (lf 1572943)) (node (lf 483379) (lf 123709890961617) (lf 3342667) (lf 131956428636256))) (node (node (lf 110511187435657) (lf 44535120453701) (lf 68726792233005) (lf 13422362631)) (node (lf 1286285) (lf 8855446076609906966672) (lf 679987) (lf 16107503728)) (node (lf 1044931881915957384) (lf 68725987057741) (lf 3195139) (lf 15033983072)) (node (lf 12953542813) (lf 1876069) (lf 3211615) (lf 12953542813))) (node (node (lf 1433759) (lf 1695949) (lf 8855504637150434525356) (lf 1376408)) (node (lf 14966579355) (lf 52232775721043) (lf 8523833403) (lf 139649520484396)) (node (lf 4228243495) (lf 139103053717709) (lf 3326223) (lf 138551887888456)) (node (lf 1432213954964602910) (lf 13208337187768711561254) (lf 3457383) (lf 1432213954964602910))) (node (node (lf 10537345171) (lf 14832738501) (lf 132507192058031) (lf 16912679036)) (node (lf 123705863938193) (lf 53332287332425) (lf 69826438225983) (lf 12886425658)) (node (lf 97318524526761) (lf 140202833862875) (lf 3522869) (lf 17047347326)) (node (lf 12953575601) (lf 7584161865) (lf 3408249) (lf 12953575601)))) (node (node (node (lf 1597603) (lf 125908377247941) (lf 68727060930667) (lf 3539327)) (node (lf 14563942553) (lf 101553310987325458780586000) (lf 132507057660081) (lf 12483625018)) (node (lf 127005338443943) (lf 14832853147) (lf 141304359002353) (lf 15033958496)) (node (lf 105015642742935) (lf 123709890896033) (lf 3227987) (lf 131956697071716))) (node (node (lf 900803498022609030) (lf 114912455614601) (lf 132507057873069) (lf 14227767303)) (node (lf 2214846487) (lf 5839151123) (lf 2089143) (lf 102266124582956)) (node (lf 1351139265060642858) (lf 68725718556701) (lf 3350935) (lf 16107724912)) (node (lf 16980074653) (lf 1603340847750594628) (lf 3408225) (lf 16980074653))) (node (node (lf 5436088337) (lf 1794255) (lf 62129856929895) (lf 1573016)) (node (lf 1318945) (lf 12617996333166656897046) (lf 14020102025499227553884) (lf 1597622)) (node (lf 12819243183) (lf 9298167940976408625308) (lf 3162407) (lf 14362992726)) (node (lf 140200686117051) (lf 131407143297191) (lf 3285391) (lf 140200686117051))) (node (node (lf 10470228114) (lf 14832738445) (lf 8855513644349823500462) (lf 102265050841116)) (node (lf 123708011454617) (lf 123709622509781) (lf 14093889002892771967038) (lf 13893058618)) (node (lf 132504104607919) (lf 140202833862815) (lf 3350935) (lf 126458065109076)) (node (lf 17248559281) (lf 132506789404841) (lf 3506553) (lf 17248559281)))) (node (node (node (lf 319495) (lf 1630279) (lf 68726792478765) (lf 1376263)) (node (lf 32437539397651) (lf 132505178579089) (lf 9445818464107209818288) (lf 13423149128)) (node (lf 8486285992611741450374) (lf 53332555817045) (lf 141304358904001) (lf 16913006716)) (node (lf 104465886920854) (lf 9445746397716005191840) (lf 3473749) (lf 138553901154406))) (node (node (lf 647185) (lf 8560262142083443769540) (lf 132507057823949) (lf 15033491552)) (node (lf 6375596059) (lf 1531274456747122770) (lf 860249) (lf 13892943916)) (node (lf 1941677) (lf 123709890977949) (lf 3514795) (lf 13422420040)) (node (lf 16979959965) (lf 129757943210180) (lf 3375461) (lf 16979959965))) (node (node (lf 11879587985) (lf 1925339) (lf 69826572574767) (lf 1245263)) (node (lf 88521357631641) (lf 999917878962077846) (lf 1711438235534458972) (lf 14228570196)) (node (lf 16040452263) (lf 69825498701911) (lf 3522861) (lf 15302516836)) (node (lf 140200686117039) (lf 7047274597) (lf 3408241) (lf 140200686117039))) (node (node (lf 1252017190627065862) (lf 909391) (lf 70926084202577) (lf 10469629980)) (node (lf 1368227) (lf 119311441666201) (lf 1153061708313116862) (lf 125356808634426)) (node (lf 132504104607917) (lf 1843297) (lf 3227975) (lf 123159664394326)) (node (lf 680003) (lf 128108474212521) (lf 3375485) (lf 680003)))) (node (node (node (lf 1368199) (lf 127008023060679) (lf 68727060930605) (lf 12483354682)) (node (lf 981871590655615122) (lf 132506252353681) (lf 1007699) (lf 14362673238)) (node (lf 15637749927) (lf 68725718605853) (lf 141304224555201) (lf 1597519)) (node (lf 11585104749883086422042) (lf 6913040483) (lf 3408215) (lf 139654889193596))) (node (node (lf 1302673) (lf 8560262142083443769480) (lf 132507057627309) (lf 16107233392)) (node (lf 12819112095) (lf 14564368581) (lf 8389615707) (lf 125355869110316)) (node (lf 3288719399) (lf 123709890928797) (lf 3211535) (lf 123158724870216)) (node (lf 1564735) (lf 61029942616135) (lf 3506533) (lf 1564735))) (node (node (lf 1204243) (lf 7315628109) (lf 132507192090855) (lf 15033630816)) (node (lf 123708011454623) (lf 5973401685) (lf 140754468831452) (lf 15436529766)) (node (lf 62125695688749) (lf 105784551419033653416149022) (lf 3391797) (lf 16107823216)) (node (lf 140200551866551) (lf 7047274569) (lf 3359091) (lf 140200551866551))) (node (node (lf 118208171548823) (lf 1958095) (lf 111225898279995991730552880) (lf 123155772080156)) (node (lf 15369347235) (lf 123709622395033) (lf 70927023841377) (lf 139650460008506)) (node (lf 132503030800529) (lf 106390194929469984315408416) (lf 3195211) (lf 138552827412566)) (node (lf 1613893) (lf 7449976939) (lf 3473789) (lf 1613893))))) (node (node (node (node (lf 1335431) (lf 97926681115943859833552900) (lf 130857723322538) (lf 3408255)) (node (lf 14563877015) (lf 62128917192777) (lf 141303419347177) (lf 139648446742556)) (node (lf 1324083581831888902) (lf 6376104027) (lf 8658067553) (lf 1695936)) (node (lf 417827) (lf 141302345474265) (lf 3178833) (lf 138553498501216))) (node (node (lf 110512261177481) (lf 99135754527527676485877828) (lf 110016382146554406048989228) (lf 13422878792)) (node (lf 14832345229) (lf 5839167571) (lf 1666398938913718322) (lf 16912810108)) (node (lf 58827831877675) (lf 53332555702301) (lf 3227907) (lf 15302418532)) (node (lf 16980123835) (lf 13134568226422340206660) (lf 3277151) (lf 16980123835))) (node (node (lf 927837191354318982) (lf 1679555) (lf 9298226494919463764140) (lf 11543969836)) (node (lf 14966579351) (lf 48934106587207) (lf 8255266875) (lf 12483739706)) (node (lf 7449468967) (lf 9298167940976811344076) (lf 3227927) (lf 139651399532616)) (node (lf 106115691405495) (lf 13208364209916567142438) (lf 3309933) (lf 106115691405495))) (node (node (lf 14295441555) (lf 15906480325) (lf 140203907735727) (lf 17046896766)) (node (lf 123708011454621) (lf 6510288981) (lf 14093889002893577404510) (lf 13087752250)) (node (lf 132503030849709) (lf 123710025195679) (lf 3359035) (lf 117661971955796)) (node (lf 12953575585) (lf 132506789404901) (lf 3424633) (lf 12953575585)))) (node (node (node (lf 106663500726406) (lf 954875284611965122) (lf 62129722712109) (lf 1245191)) (node (lf 14563877001) (lf 101553901283135817486237712) (lf 9445818464107210014928) (lf 1573032)) (node (lf 127005875314855) (lf 14967070875) (lf 141304359002337) (lf 15302393956)) (node (lf 12819292327) (lf 123709622460577) (lf 3375445) (lf 138553766936676))) (node (node (lf 900812294115631238) (lf 128107132035269) (lf 139104127639781) (lf 14228185172)) (node (lf 4228128799) (lf 102157552558725185994768402) (lf 1892567) (lf 12886310956)) (node (lf 11879686315) (lf 68725718491165) (lf 3416479) (lf 16913031292)) (node (lf 12953428125) (lf 1603340847951945796) (lf 3440993) (lf 12953428125))) (node (node (lf 5436219409) (lf 1925327) (lf 69826572574827) (lf 1245251)) (node (lf 53328528793629) (lf 12617969311018801217558) (lf 1711438235534573676) (lf 13423263816)) (node (lf 16040468655) (lf 1826911) (lf 3211559) (lf 15033172047)) (node (lf 106115691372719) (lf 1071984270166769830) (lf 3309935) (lf 106115691372719))) (node (node (lf 14228357266) (lf 663631) (lf 9372026984762097385646) (lf 12886179868)) (node (lf 123708011454609) (lf 119311441764553) (lf 14093884496544365527102) (lf 116560715481146)) (node (lf 106114751766697) (lf 9371954918371161194702) (lf 3547567) (lf 131955623329876)) (node (lf 1153027620231053472) (lf 128108608430249) (lf 3539321) (lf 1153027620231053472)))) (node (node (node (lf 581639) (lf 56630687899719) (lf 68727060930661) (lf 1376391)) (node (lf 50031738724379) (lf 132506252353737) (lf 9445818464106941382832) (lf 1376335)) (node (lf 8486322024707295297670) (lf 68725987057755) (lf 141304358772929) (lf 17047224446)) (node (lf 1531963) (lf 9445746397716005126304) (lf 3490133) (lf 139653412798566))) (node (node (lf 647215) (lf 7969930299079227113608) (lf 132507057823917) (lf 15301927012)) (node (lf 4228112407) (lf 1531272257522516036) (lf 206716776808536) (lf 116559775957036)) (node (lf 15906218125) (lf 139103053766869) (lf 3547567) (lf 13893173320)) (node (lf 105565599924380) (lf 1892455) (lf 3391845) (lf 105565599924380))) (node (node (lf 14027071633) (lf 1053962173398220994) (lf 110620845065368920025317422) (lf 1695896)) (node (lf 123705863954589) (lf 1777753) (lf 17249050861) (lf 14362787926)) (node (lf 16040583343) (lf 69825498701855) (lf 3178801) (lf 15435874383)) (node (lf 140200686117023) (lf 57731273498697) (lf 3441009) (lf 140200686117023))) (node (node (lf 100615582834835) (lf 1712335) (lf 111225898279995991999184976) (lf 13892812828)) (node (lf 1400995) (lf 123709622493385) (lf 2105473) (lf 126456320278586)) (node (lf 132503030833297) (lf 106390194929471084095537232) (lf 3293511) (lf 125358687682646)) (node (lf 811075) (lf 132506789159081) (lf 3391869) (lf 811075)))) (node (node (node (lf 1630343) (lf 8486430125394151096454) (lf 62129722466349) (lf 1572871)) (node (lf 1286173) (lf 8855446076609906966728) (lf 1007667) (lf 15033761888)) (node (lf 97318121824393) (lf 53332555767885) (lf 141303419248833) (lf 14228676692)) (node (lf 12819325099) (lf 7181475939) (lf 3424599) (lf 12819325099))) (node (node (lf 1433745) (lf 8560262142083443753096) (lf 139104127590605) (lf 16912539772)) (node (lf 14966595743) (lf 14832804037) (lf 8389615675) (lf 126455380754476)) (node (lf 4228259887) (lf 139103322218701) (lf 3244303) (lf 125357748158536)) (node (lf 69823216705583) (lf 61029808365639) (lf 3359079) (lf 69823216705583))) (node (node (lf 3422740499) (lf 14027432133) (lf 140203907735787) (lf 15302066276)) (node (lf 88521223381137) (lf 53332287348809) (lf 2089087) (lf 16107618416)) (node (lf 62125695672337) (lf 105785658228184424664121374) (lf 3424565) (lf 16912449615)) (node (lf 140200551866543) (lf 7584161893) (lf 3391859) (lf 140200551866543))) (node (node (lf 118209782161559) (lf 1712209) (lf 111225898279994892218925104) (lf 125354795368476)) (node (lf 15369347241) (lf 1008925627905638600) (lf 8658083953) (lf 1572931)) (node (lf 132504104607889) (lf 123710025212121) (lf 3244363) (lf 139652339056726)) (node (lf 55530505183301) (lf 7449960547) (lf 3506557) (lf 55530505183301))))))
set_option maxRecDepth 524288 in
private def p2477524 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179416e84b707b215ae32484b10cc111ee1898505083a13542fd85e90b260ac423d856b0b9b0a9c16e82b48ad703b417e869d005222da2a0c0290fea01fc366447b8626141420e84d50bee17e42ea85f50c0a180c05088db00521fd403f82fd083a141426586e30c321b4425c88dd09ce13a405d854108f211ec1e887a304fe20122a0c12b02be057401c80a90a8206e42e681970ad6070a46ec451095e1b7246dc4b30d1523660e881cf008d028605084ad0d15235e28b838106da21d424a48d38d8e069433548c78d2a0f7435148c583f207ec11a48b7812202a4408c06100dd028625680a08a2705e4408446980fe0242050c8c70142145c36440a18a26231c15880a10c921b241c08385071a04ac26584690256132c36488db118a00f401188b6918b09dc469884302d202a446f446988d22314440446984c20e3413b88d3054605a401487f5003601f402340a18c92144c463812b0d9203b446b817902d2236446e82fd06fe0bcc30d86d30562132c421804711be0d0419a80a108d2239403980ca91cb1b7c36786dd0dae1e8c2828217054e12dc16788e39106178a234c4f508d22386366825691bf13d43de84a908d923761cc827b06da011c46dc01b0032024246cc2d705ba0e6413d836906da18c402348d78996235a289c8c70256132c28986c902f6192446bc0ed11a52356011805a91a707bc462c1cd11891ef612587bc91a309f413b8496919f05ec0e681ee919b12bc33048cb8bce17942f485f90bf61644268849d0565232615382ce9153108420e878c8a6314c44544347848e09441a348c789960ac41a6c0a906930d341248348918b02a40dc48a99152062a461c17b03dd230630e8046917f12e427e84ea917b141c25b45718bc215c245dc3df096d21a625f88689173165c0c548b78122018404048b580520492459c5e70bd2175a458c43909b922be25f88ad865213422c2c585048522ae19b831090bf228c42f84d0907f00a42e9883e9153127c25184d3114f16ec1d448a5805208ea451c3210569228625282b4913f134c44ec85f0569226e26787e308fd20a610b83c48f5b05843d680388b7720a42dd4899882e133a44bc88f096d225640a83a8912705ec3d54891873a0f02447c1850a6522360de81ee911712dc2db87c0911312841d447fb8756207c15b457f8afe090a2eec39d054e0adc3fd858f0c0a17721f0c20107c20eba443c3230b030b9410082b88abf0fdc24c455d80ee003a299c55d0bc914ae121852b0b0114c62af85610a6214cc2fd85bb09a6126c1d447d581b61f52442c3a90936133a441c6050b352206074817903dd21fe2a085cd0ad521f61ef8417096e1ecc267487b8856123a43cc51f01da0e6a0b5c16b008d21de21483b490eb05fc0b6804690e70a741cc4871893a0ad2437c45106aa13b2436c28b08fd21ae25c84ce90d306140c58597099d219e1fe83ff074d219615382cc809708a4025822690c713140cc4861893e13aa42fc5fb10bb17a42c94803803601dc401485b8316127c268485986d6011a0a9c1530249215e10583b490ab114423b48538afa090a0f0c1850315077e0ef81e1008d21460c287d6909f14dc0c5484d835a1c520e5c065100507260e481ca90970d542754849821607640ca4847852e0bf41cd48458fbe17d2421c1d503ae011a420c0e10121174e07a81248b7f174c2df483f80ca003a41ec16b02491f5e3eb818a8ffb1ff4344483b8812124a41cc1730876126241bc26704ca137241ac467008d20ce004810290630b7425b452f8a5e20be2f284b6905b12e421084ce905712fc26848298bb617f2413c39d07aa0eaa412c3ab102b20542dd4823801e20860fc81fb0475072e0e58046903f16ec2ed8594903b042c40c481b821206520a6c14d017a011a40cc1cf03291576297855d0315205e0b4810b024920560c585330ac1204e13b8279047916de3d885b6902305a4023480f8baa20362fc85b69017049407a8102901308f411d825f0425201e16e82a7056d201610e823c900703e4007480186460b9c15c47e58fca16423ffc7ff02de05cc38947ff8d5e05ec36047fd83621a9a38fc71f001d1fee15384a68ff30bec11d45b98bd216e2373c6e70c3a003a3fbc50f0e191fd617e80ed01211fce28e839a8fe305ec24847ef8d1e03b434f47ed82f604923f5c17b092d1fa6062809c8ba718142e9453d8072090c29e85f30af916c62d985b08fcf0de42fb87e58bf216b23f1c7c90ba91f863ef85d28b8717a42e147df8c0a180a3eec5e90bcd1f6e1e187d98a52178a2cfc6090bd2167a29bc5370ac91f5e29a85628fab03ac02347bb83a61eea3e9c5dd094d1f4606c80468f9f05ec06c81ee8a5b00e429685448f9b037407780468f77075c0bd804700461eea3e5c1fd056d165e3dc85fa8a6b14d42cb47c98bf217da3e3c29d072d14a630285be8a4f000c29485268f8b176c2dd47c38bf216423e0c39d07511efe19d84dc8f7b09541a547bb824a03d408b47b98a62157a3dbc4bf099d1ed62f2852f0b6e0ea23d9c5f70f6317e42f247af8bf215723d6c53b0be2155a3d5c3ed021e0492129c253001d0d4618c835106f11ea63d482e105d61cea3d4c77505c61cf23d3c2e10cb51e963b382e10ed11e8e36e83d90dbd1e8610582c08f3f1e7c3c583d90f191e7e1ef83d50f25) (ReplayFast.packedGroup 6 0x191c402883103dd200e25686c480630904054803111f91ef616e865a806304c40188803095a1ef2401c0311006137c0d188590c0223dc3254803806212b433347bd89f2199a1a5c2dd051b12cc32d403189960ac41a48805006207bc0d184f70a2e147c1c5838710b217dc2fc85e5051a0d2c16e856589661a721a5c4b70d4a0f6425886a2851b17dc2fc85e503de147c27b82b1051a0ba416e854500520d2c3fa428d896e0f441468029118a1592146c4b7051a12c42d5428d851a1d0a2b2c8030fe90d2e03b806e80630ac426588df06960d2418981d311b200c42b286a9097213e426885f70bf21a542f282e9096e12c44634565838e074c26582b1100a0d2c3de8349006204e448088590bee18042fc856f0bca15940f086f90dd2240e17488ec9203141427c879a8273008c0e781d30a3e0a743d588d508e204e424a48ff88ce125247ec313048223ee25684b30e2e1c2c25c84f911f30a9c16e847a91ef15bc2b281e091eb01fc16a48c18dda2302478c7b309990d1e1ec84b68483028412086aa82ff05fc14e84948483090415884cb11e213dc28284f90d9206bc1a5861b0dbe1b8c1a381750d1619240f78843053a23ce09988d491e30c4c36481a311df1b1c45cc185117220aa476c3e5096d23ae28a8463092123a61bb82250595152e17482e70e79034e01c80d30a7617c42a545e98bd212e42fd84d091cf09ec13b839891cb1ecc26848df800a01ba42cc313105621621a5c245049a0d2a018c8050532009402d803110221fd2120c0a10d56132c15882410d9121fe43f803891bb0b9c32e48cd85ce0b743ba48a1842a08e244ec6f30dfa0d54378485b887a125242cc4d109721bf2420c4b909d50d36462834c842707e4109483f813e0d2a2c9c45f085a12521a3c38301de1f34421846709e909060d78348815712e426840a18142090405586c90142090405583130e2e13e425c84d10bee17e42f28593068e12da2c9c2dd0a8312cc38543478142090405583130e2e13e425c84d10bf617a42c984b509661e8c385415189621c42055c31302a20d1c2a084b909a218042fd856f0bd215942c980ab10820ba434a40ab82560ac4265817b107e0ba417387370ca6189c39e88050a3e07bc05586ce908322840c5483f8626189625c84d10bf617a42c988a1117115061a381510cce1d1c37186a905d20ac4189817b0a821eac3cb83dd0c0712dc2c8c5e70bca17a42fc85fb0b22166e43884d08a8305ec26588050c821d94189802311b207bc28f8349034a12c437e879710560f74297c52f0bed0d1e09584f70a0e13e43c486670d52132c3b2864101da05ec0f780a90372072414e830d91aa09b401940ab82f603b40e381cf03a206e402380ab053a23520a8c15109ee141c27c87890eca1ccc33380ed05fa0a5c1cc830b068e0c341a6434787ee1aa2186c17b0d5105460a883130bce17bc2f4856f0bf6159442d415182560d1c33385410c8a0a5c28f8313097213442fa86050c06195c308865109960fdc0bd8497069a112c19a830d09d206f40f787cd037205440d0454186260d1c33384b909a217d430286030b36197417384b70c9212c4330865d05ce199c259865b054e0d5427383bd05950d3624b849904d6100c12b434789960ac4402834d0c4a12dc17383470a820fdc2ae4831838e06e21a3c349068e18d434f83f702f620fa312c4cb100a0f442a08349068e1574014817b024a007441f455d91b61a722a0c2fd0a3e0a5c1cc827b061615740f7849709320324135840306e6095c2a086928abb09ec0bd816d02fe185c42c869c869b0c4c15382dd096e0d340148624869b132c158855d0fea0d32402c0e101da0d222aec2dd0626157415386258c4a1aa22aec3d102f6174c16e880500361ccc2ae86e2900b0a9c312c4b908f72274268424181420c4c15884cb04821c4c331879b097213e426885f70bf617e42f485e50b260a343a1862508f61dec3d1c2a7056911ee35280290dbe0bd423d807f10820d22312c2e705ba1e143bd847b8dbe1a9403f80290fe90a3617484b707ba1b7c2588792848302841898505083a13542fa85f70c0a17e430185d50bca0a3423d85ab096e0b7412045ab87b20f943a04241883a141417482e70e8e189439a82410e8111ee23d85ab05d212bc39d45ab88f6141420e84d50bee17e42f284b707ca1b3c2a2c4b30e7511ee282841d09aa17dc2fc85e505ba12dc1f284b10d9d0a361898505083a13542fd85e90b26173418984cb05620a34050834908f612bc25886d688f7088c282841d09aa17dc2fc85e50baa17d4302860308f616ac17384b70a8a0f6433045ab883a1414319874f0f121e0c120c4b904811516282841d09aa17dc2fc85e50a8a12dc07083d90e211516282841d09aa17dc2fc85e5096e0f643d187790d4601fc17a8029012111ee282841d09aa17ec2f485930b990a3611183130a0a107426a85f70bf217942ea85f50c0a180c0508375051a11ec30f87050e2e12e42a2871107b220c4120454581420a3423d83130a0a107426a85fb0bd2164c25785cd0e150a361ba82230626141420e84d50bee17e42ea85f50c0a180c333860f0caa12e4402865b119a090622883d909ce13a423b84790176013c0ae80390a8a15b42d5858906ba090414648b784ca098411a48058a0a107426a85f70bf2)) (q (ReplayFast.packedGroup 6 0xf1a489c3db042e114c4894937855a151e2a38074926b0f4c228889092670c4c2684931893623c647884b6925f01cc0668090925b139c30387c910d524ae143837a9253099410949278d9a126c1e047e58fca0de2492c20f0769248e0308080923b130448e4921854e0b2a48fc4510d9a13b42608670923b130c29e491b89420f0248cc4c309cd18de1458636922f056c23e43ad89420eb248ac499091e053c2384905920a0ed2489c5bf08f924461aa83768b7f16fc1e0490f893e062a486c1b10d592156281885492170c8c484c2a7056a0b2c3e1859c920f06cc336481f903e0aca482c837041d240603386e691fb1b1c25f86e091f706840d2809c82d705f40b5485b84220b0214ac33106ca0e520bbc177052a216a477c4e70fc211da474c86b0fc71f8c23c48e186aa139a46fc4cf0fc611da46bc3a709420aca154c097055102b605680b906f1171e25083c4884f05d409c4243884e090c2e348cd84de09cc1bb41f583ea07c415945c9837a2364275834f0f8d116e2e4845a918b1d84006800b0be522f61a784ea917306c435b46278e92189a43fc43309b9194643f865090fb10ec220887c90ff10cc21f887d8eba0034005800e8ca31e343aa8439001a1942437c0d106f92166288851d0f111fde3fb871690a709bc13a847c85070a0c18f8376862b147428d87848613144428d879a85530aa418a8353061102c605780b109d5208613a827309cd1c9e26283570e4d204626281bf08aa13a23ddc699001a002c2d14733909e1832397c1b30cd11cb61a7840b88a2139a1cfc40b073e0ea2395c2a9062a0ad2393c1c109d5173e38385ce8e4b16543e283aa88db100c23647218da6238238fc80f08f11c76262884a8e371314366459f89ce167c1654701829e11b2366c45109d11a4e29f85750435030e06180c9062119c61a983570a79194600585b28b9f003400585de87c310641f04401880200e42e784568c6f0a0c29e462f801a002c37345c5801a002c2e24627801a189a2d3c5a706b9060e01e81828c5318a43a8462b8e6e0bac3a8462985c21d32293c65305c6196a16ac2d5095e087a0eec1dd03410626012829b00b5061e0c381890a4d189e00586048c4707543dd46138a0a21f2007c63d001d17e631a85f88be718fc2f945f18c2217c22f0c61b0bc1177e31085de8c0b18bc38f45db8c62176a2ecc63b0bb1171630985c48b6718dc2d945a98c8216a22d1c6170b451636313858c84af18ac12b456d8c5215b20fdc01f03f5088613c8220843f09e410f421b84e2086a10cc2710431086e0f9821a843307cc10c42578c46095a006c00d04ad002e0058256801f1cb400745f98e4a003a2f9c72f001d17c6328800e8bc31b3400745df8e02003a2edc721001d1766395800e8b8b19c400745b38e4e003a2d4c733001d168e349800e8b1b1c6c007456d8e3a003a128c251001d07ee0fd800e848f091c00741f983f2003a2a4c56d0a9114e62b68538848716a412140398b5200e22bbc5a90aed0abe2f082ae8aa317842a845478bc2151a2bac5e10ae9150e2f985428adf17cc42940038be6000a29dc5f10a7515362f8854c8aab15bc2aa44a78bf2129a2bdc5b30af5162e2ed85d88b07176c2e243098c0a0c22253c5df094d0c262d18308855f163415745438b160aba121c583048500e62a180388a7714ec01c453f8a7e00e2404c2df11d1200e13d88d6869b23441a6424184ea09023d8c82110111e9617088bc8bef140c437456781da17da2a2c3d50f81041e00a810680eb004c03a42af83ea0aba22cc27508b10a3e137828e88af09d422b445b84ea116a1b0c27306c10d76139835c86bf09cc1af420783e2081a010c0110041086e00b821a8433005c10c420f83f2083a017c019005d00ae00c802a805b006401642a384ee0a8a150c27705410a9613b82a4853f09dc14f40818036020208ac01d022911b613e846c822f007408b4525919a1e92108c1f9042111ae13e846a88df09f4237437384f60dca1b8c27b06e10dbe13d836e844307ec110447184fa11c210fc1fb043d0d2613d82770acd06a613f847c827306a401885250f6204e41a486431006192a1a4c2dd05ce0ba41a4856505ba0ba416b82b10a8a00a433fc811012116460e9851503dd0d26158868b0d9e1b6436b80290fea01e4037413982720cb4477834903a607bc28a8590869318941a445918b2222e434645918b2212dc45c86f907be03fc37a434991721bf209cc66d0c8619ac45c84bf0cd219dc190867d02721a0c43e80ff0cfd04e6418851f03de074446c8139053a09541a4483183a6201628b81ee8fa7145c1b483948f63068c0d4421d843a22922fbc51f108d14960d781a8838721fc0e140038a4a000a2b3c3930ea10536302856680ab01540a641cb8bee1ec41a341a98c9a1b243e981a90dca072c3378803865a22e20e5c68f0c421c040e547d389f212b438b45e9919612da0d4c6c9035219bc19688fa8bcf0f7425b457d8c0a1f4a1a4c39b072e0bcc1b9416782ee059c02342418486115c2be85f30b9102863ef85e2806302841208031069213e440143498626028412080310d5e0d2434487ff095a20c436285e90bcd0d2605484cb05620d24189880509ee145c28f86c50d8212e426885f70bf21794418c4b109661afc35c82dd068d201605482b10996) (ReplayFast.packedGroup 6 0x1c1c28a851f07661d9443585fb0fba179c11c80290cad18ae31587068ca3082c11a44bb8eba0934127865112ee1c1c37688d10eb20e74204827704fa12ec1e88185112925de0d3870691a30fb412c462b87e605ec46845e78e6e18ac2f347c18a2213d238fc71f0f8125d62b087b90f8a17ec442497380621c224b8c4b9109525be20b83ae8e3f114438f496d892e098c248496b8f6620b24b4c32105ce23c22cbc3210b2d259e3ee84b6929f13ac0a484e691af108410088d68b2f108425f81e10b2e134a48fc42b0e4123a619682a705b611ea404c36905e60e522c3c43d085a231229dc4050341112619b84dc84b309e413e83ce80270c8427e84b909a217d43ef88e105b2220c1538355059617ec42e82b30bfe16c4404884b0292219405b827500260de41bb804d0a7e15d410d82590a76161c228828e8887110c12584489127140c48f445584ea115231bc26f0c6d218627d88e88ce309cc338485f89f6224a2cfc2d910bd130e261859e899313ec43042a989920aa243ec2dd10c92166219894e8fef10c443e462f90b21fda110c6ed0c5d007e00f8220843f007c10f496586160dca4b1c06101211fee16d82a7073a0f5c10087fa92c3142426a495f850e0f6c113495d807a008c04080908407080c1d548fb873a0f5c1d440c18342030447d491b87b6085c441852912360b3a4acc1ef034e148242bc3f510ad1cbe39786a6917322e43b8402d807e00b440b480f901e1f324a9c4190f81251e0d9866a85130a241bd494380d217c2414c3d7073a20a249fc4990f46125a499c073128d24360da86ae91d7061420c88ea91af134c2fd885d0b72235a480c67b035e1ae22dfc5bf08ed23ae40a87c08b8f171c16748ad834e1b82450c41d10d51fd60c283210fe922762ad818a9127105c4744861882e24fc3e6484181fe1e0241ac90f11c11fd62cd818a8fa312940c547cd882e1f023d1c40308e100be01780908d5b21144204677842608d22cdc5630f7214d42fd859a8c47107443445c986461e8a2e2c4b91159160633b85c48977146c3f544118a1613fc3c4431185da0cec42d406380c60c4216ac4bb0822133a15bc2b709420e9a149c2d505261bcc280862285e30a1c1bb42d58d1a1b9432582d50df60a4c37982f106461bbc18986c70b92160425b85ef0bca14dc406818b09460ea4486840905aa1bec37284190df2187628d84dc8b030f8c1ea86e90dee043c376861d07de00a417d8817024a05e43e8894285e31a3437286c70c960bc41f183d507be1ba437b86f90052224a178c6c709661b9434682930de61b1c32585c9096e17b42d882f1019a0de4256889c85e31b9434682930de61b1c32585c9096e178c3ef85ef0a6e17943e182f1101a16040bd816f0df21ab420c87a5875217a6251818a8b031bc4372868d05261bcc363864b0b9212dc2f685b10bca20342f1888305aa1bec0f781b10a22146c356889d0df20ddc20c8287075215141d7827f0dd2128437b81fd00520b2c1f788a085e31b9434682930de61b1c32586ed0c3a06f446c81d301d2008c37e82f1113a21840c542f180fe024417a82f10dd2160437745c98dda187416b82eb05ce0b8437486ef0de200a403f85e885ab0a4c379868d0dca141c19485c90c960b540bd87a485ab0a4c379864b0b920ca4283868d0dca0b543d2c6f9082e1e9426a42d58d1a1b9414986f30c961724194850705aa0fdc37482eb096e17943e484d10972188e37e84ad0d8d0b5616a83290a0e188c3d2c5fb0fba1e9436346238dda187426a84d1081212e437e85150c46124444087cf10691e9628386ed0c3a1e9425b86f105ae0bac173807f0dd21bbc01485e992b2024407488d885ab0ca428383ed05aa17ec3ee87a50de212cc36345c98d1a1b941f183d507be1ba437b86f90c9605ec01487ab0d8d0b5626a84d1081212e447586fc85271a3437286c70c9603b414986fb0f9a17a44a182d507c60f541ef86e90dee1be401487aa85ab03b42f4894310621bf42e482d500521fd4030807f0de20b743778901024a1b9c1f783f701f21bdc37c86ad073a105c453c8a710590b5607685e91286172430e86e905c61bc403f82d5103a02441b580231181172641886fd09721bb430e8613096e1be42f185e50a3e1f7c3e481ef126617222f4c2d705fa0be437486ef07c6080419685e885271b9432586c70d1a027c1d2829305fa254c1f186e88527147407686ed0c3a250c0f7829311b1254e32582f305fa0be437886e90dde08044a685990b2a14dc3e2895303150a4e011809100c201bc19d839b05320a4c42d49438dda18740bc816911b2011c03d8957023f047c0ca431d863a250a18cc31906a60dda4adc4190d592406084890092b301fc033881b0dcd255e03d8090827b050409e83c292ab00a411e495389460eaa4a8c43b036d253e1f383b4929b080440347cd89f21bf437285050df2141c37984f70dda18744a6894f08ce1f340f7817b0d19253e4a684f5129a1bb430e836d10ea07bc076864a929b074c36347d98fb20f1a4a5c1730921252625d8415099d251e44188c8928b0c5c4a1c4bd09a1250609a8498927f16e42fd886a927b13ec43547c187a61f022cfc2ab06b2114410b859e881b103425d84ce88ab1154227853c90bf0a9c190885e8fcf1f9c268493b850e0f6c42a4939820a))) (q (q (ReplayFast.packedGroup 6 0x1ad40de884c848b0f7410b82448a83150425b48e38052238a4a3c029121b082c1fa823a920b05ac09248ed81f617621e2c3dd0789238e1fb816b0ba6208a1e2c21706aa091625b85e3110609141e248d9853608f2468c20b07e208d245fc52f09a1144e2898716906b1e6c4a986c4903f01942ec45138a261c32001c0030a9e041a1e2c7df07891c1e03285f88a8316c42f645138a260d542a045138a0212c4388868f05ae144c039807f00ee1c2c383870905f6234438147078e160b5c43e88830bc612dc1ea870f01f6177a289c50109621c4416b87070cde12cc38588350e120bec38183dd042e207c25b85e3078b220c29482cb093a12842758513078920d6385850105ae0ef619182a712120ad42c785990f861f7c29b85e5096e0ef441a47078a0212c4388868f05ae12cc385884f0bc61f7c42681bd10361c1a427c4b707aa1c3c07d8706909b1c7445f884d0dc9168642785a091a30f7410b84b711c60b4240fc3dd11291ad631486b503290eae1ce8201103e0eaa44ac9670c11009600c802490eb0d5443e45778bc612da144c0d10511154e2bb855290df0d54490469384e21a4a107c265041d1f0603587c0841f083c42c42f18a060bc2421c69d00261a6a3fbc94f0482139a080c12b02011f8e03285f28fab01942ed47c180ca18123b2c4b906521f9a114c0f90bc1012e07d85e0804308a402580208be300342f84761821e06523acc1b300dd1d5607480d9008d1d461f6894a8be3002c2f8474d82d61eaa3a4c0590921009601280468e6f1f8c267470780ca177a376c27d09e91b4e4a386e08d6b042c0234699801600342fc428f851e0dda106c20d0caf095c005800d03f11946005800d0bb118ae21f84dc8c53006c00e81948a270414264c1bd032912ee37081b10d5510de0d886ba83cf079c289416b83ce05aa005c1e7001500360f3800c8693079c46c405583ce01520efc1e703bd09f60f3884282cf079c0b3427b83ce21d213cc1e70fa907260f381c8808f079c0234277858220dc108425b80a60164092425985de1e82127c715121a19ba0f6c37904b60dea0f3c1ed049e079c3a482770ea2142c17384b7068e096213bc1ed04ee0f6412cc3e50eb21cdc12c86d284ef195c0f38749049e07b413b873705d212dc27b84ff0eca1c1c31586d284ef0bf413b84bb0e0d09de1a482790ec1079e1a4876104ee079c13cc51d0e0d09de314827b03da1d44285824f05c222ec3aa827904ed09ee0f687510a16093c16b865705f609de476873683cf0d243b081ed04ee09ec19d839707220b5c17b8737086e13fc3b2870703ce09f221bc1ed07ca093c25b42598d320fbc12c424f8e0e093c21b876503a61b4a145c28b10dd10de0f684ff049e06f42f187df0da6071c376871b09621d62127c65704fa1d942f2880d0bc60d243b081ed0da612cc258874d0eb2093c0d8851d086e1ad44a98754849f07b422883d909fe1f7c29488830ea2093c1aa88e1093612741e182cd020a01cc0ca44378d320d243b084bb01da234417e82f903de136c091890484fb0d243b0827b04fa1f021a4c3490eca12b4369434983da1c1c26584730d3209dc13d84df086e1484264865701da0d243a4803107260bcc17e874d0e6e1fdc44a875886931c1c0f6847309be132c21b85210cae03b426483750a0a0be413c83490e6e0c4c1f280ab0bf61f7425b82e30c5318a43a642798d3209e413b83f50ca125a60b78138899307b43aa84b90d32184c26486d30eb212cc12c83ef0e9a0b8c39b48e78a0a105c1ef8968886f10dc314874d00621c1c32b88d100261d42468c27704f603b41cb462989661b4a21bc7490da610dc259874c886f12e40f68629086e1d6446886130ea9234634c889587d2096436944378c5207b42828437068d18a616186290e0d10de3fb873703da114425c850504ee09ec2f185e50fbe1f24470875105ee10dc1c847f783da11441ec84b90a0a0b8c10b83470bc614a43ef891b078e1b340398105037a065436944c9899207b212cc699021e09623aec2170595179e20d84d48b0f10742674581851603441bd4493893a102a21bc3130155091603982d083db1d74122843704ee09f4249848f03da1c1a127c5870cad093619082011195091621b875d04ee09f4383869907e60fb41fb817b0eaa1d6424a84f70a2a147c28d87650ea2179c3b085e50f9209341278245105a02ac35a8329035e16022c3c27904f60b5c2c347b58f6a12da315c27b04fa25da314c2d70c5212ec32b458791ea18a225dc0ed11cd10de3ae84bb049a1fdc2c386990c561b4c21b8755081225e4468875909ee15142dc85fb112925e6468875912f225ec26788138bf616e42a2462b8eba12ec34c817304ee09f4409862a92f712e4256876492f309ec13e84f90e0e1d944bbc1d309e9204e3ae848709ee1a6425d84370eaa25dc369810f0eb20f5425b88130a3e1c1a4bbc5e50f9213dc3ae84bb049a1fdc2c38409112b22544358764912b145438344bb8d321d7425d889512f21c1a409c2d712ee195c014881292f3093c122851b088e14543b2851b0ec2147c24384f7081209e413b886b0bf61f7432b897700520ecc11c49778bce1d6408786d2912b12ec3ae827704fa1c1c0bd862b823a125a25dc75d049e091425d8761088e0fcc4688759081209e413b862b09ee) (ReplayFast.packedGroup 6 0x1a8c33088ed0a77146c0bd843307e6124403b881d0eaa16440f784710692092c2af8067124906760c2819c8a1f069437b44cd834e1e5225ec50d09b90c5e25e83170999142625f84b90dee07343cb4445865a1732220c1b30e2110c625c80ab123e17d21d4c80d0f9222121aec6a301fe1e7a195c0130ed90c3e3d984d484d324c41d4423192920cac18d857e83bf09a410941dd830a13142be40a3865214241ae409d84f607ba04dc8630c0e1f242e240818a2e09f44c3817e80db028c19d82f700da02043cd809d0a3a1efc04d8409034e095c37e842f030a1e440c585610f8a0f7c1d781fd1239027603680810e2d026e19d843081030cec17b850f0f7e026c14a806b00ce02040db809d04ae20dc48e409d8a1e077406d80eb013a12b40ef41dd880a0e6c1ca8299061e07740efc53b0c36077a040c2f701da0cec3e9850f072a0db403384ad01020e6c0488231123910c617b883705810a5625686488137143c19d84410862095a036c3750c5e0cec17b87a104aa092405187bf088a06ac0da81b10e2e0d9414a88ab00c601b406d809a81470cec17b85190f7e1d8421580a304af095c006800b03f20b02051c2f7067614643df843b052e0e441b289210c820e6c05186a905ee146419d829707360e4405f83f702d6202c01482428927220c3ef849290671f0c2e6405180a200fc14d893e8e4b1c944a6482584022092226c0610e110d7620e84d485a30a6c24b427986aa0b42121c83300d908ae26784d104ba0d7412140b58382066c05a84ea837722cc25b4151889a08aa030c68f131203ec07c806102a219341e8870f0d5e01ac17c81bb0676262c38b827903161b2424f84b30e1612c4388898f131a254a4c7c33b0e2614641fb8276931b20342f285b50fbe14a427f893508160b2425b427987a215843e282790e2610641d781fd058109e613c83ed0e21262e25686c880c301841ba81518c9a1b2425680bc80c3262407d80f90e1a054440685e50d92193403582f903760cec259870b131612c413b80fb0052174c2568060931703ec38784f70a1e195c38180290ba612c403041518e1a1c3c357864d00d606ec19d86c91316137428c871312a605424c5c4090a8a05424c4c5df00ce19320a1c1bf0332050c274471f89f21c52310c24904aa1112270c2ed058109e62a2840908421c5428c87be80c3048438787170e22188405e84e10e3e002403081030122059413c44e187aa0e7416b82f305f20bf438587090e06241410b880d0bca138442f471f8e2e1c44090870f02b618842ef80f90d5e1c7c389816b0e1e1c4432680bd0d9225c417982f905fa1c2c38487fb0e051c7e27f84190e3d247619d82c0827f139c276813f1239257e1948507117d2216210888491cb209c37a48d98a0a23941a3471987e2236221ac0eb0eaa02f21d0c435093107ce10683a083e307cc0f8871912be1ca24c3c4f30f8d23ee21088fa8abf0a6c2af476188721d82102c31f040926160c286c686bf1a642158784817302e41af4441867e110426e47e9906e10fc1da430f861e1fa2195c32b084a13522f3c32b0bcd0c6e25e831a9307208425c875e8c1b0194007458989721804306886b0b1213a232bc3e305c612da2c2c2090cad150e25c8898882b109420a8584874310d41da435d87fa08ae1d083c0802f0d742a185a48023005c008822a80d30b0403481f89303027c03642ab860e0aac16548a78842229a4bfc3f702d6174a4b8c0db12ad044608881949243146443f43db88a20f6c1e046c38d8603e403385f2923f1f7c4a748cd8872247a403c0670bb11d960fe880689c317042ce83c109c224822a9c77d00fe199227ec09f00e108662a9821887af13f43b243ab87ae0eaa2e4c2d90b9121be16c886e843b0fbc10e428f919a0a3a120c27504811c7e1e9871e924f13fc493490b85b2242a126c2e50499171627e85c4843b0bd410e4693802e1a4a431c4fd12e105fe28f817e81e703cc431497d80e623224bdc40910d507de0f881f7074d214e41087e110a525e624b8499085611c23b0c33f09b901563b08055012125de3fd877c92cf09fc11b49278d9a02841a348f585e623d242fc2e9096d1d760f981f707810b6e15382db0eb90c6e18d84d08fb309141ee821709ca1f6425b483b88a20f4c42f4813905a10844094589889620ea159c2b309990a3e29686710b120a3a448c14507850abe157857c841f21fc1078858840b081415c4637873e14f21d6c32d0cf90bc622885290fbe249a05ec0bd0d910ace2fd85b910ba0eb415942df87aa2242142c35505be0bc2120c63708ae09042e882850a59252e19b820c925f24bc372486588a22192497c1ad0cdd24161008826817b02f438b48e380ca16a2432c5290fbe0f0c24d840a817b02f4386484d81f617e2249c4930599144e25b80a1081502f625885010c421a3c28987110966007c385835505c209143818029109a19bc4828709121a1c3c1ea84b70bc6220c3ef88650052188404880670bbe206c0de80bd0bee238c389490585c20c8c2e4858f10ba220c2d7887d125e0de2432c07300ee01ec16688e3093a102c389484f80ce177a426c50106aa0b841228703005218840358709109a01cc03d819310ca220c2f184b7068e0f444828712909b14041aa82e1048a1c0c014884f0122178c06f80d50fbe)) (q (ReplayFast.packedGroup 6 0x1e54388835d0dee0dec3c9828900721e0c388866101da090401883fd086a11a43cb841d053621aa234c51706da0e5221ac7110c76079c35143fd80721e0c330871101da18ec09c86bf083a10d414dc5fb10ba0a6c22283fc886b00e43c186610e2203b4267886b0a1220143cb437b86ba1bdc018824100721e0c330871101da18ec43c851f053a072421a81ee86bb00c412080390f061984388835d06f621e428f829d00721e0c330871101da18ec22dc1ef08830d2436e437b8cc21c4401c878301da18ec09c86bf0c461e4a1aec031048200e43c186610e2203b431d835d0d7e10d43c9837b04fe0e6c1c981eb0d46079c06386dd023e024221ac71102f61a8a1bdc15b097e090401c87830cc21c4431d841d113616ac35181e7005225c436e435d80721e0c330871101da18ec4b486a28483198401c878305f21db4179877905fa1d04388835d0f2a0dec24f818511d209021bdc18b06ba1e5401c87830cc21a8c36e82fd05ae1c44076863b0f5e14dc2f284b707a216ac3c9851f02f612b40f78797037a0d2414e858886bb00e43c1866105f21db4179877905fa1d0416b8711034e1bdc0c2818b0ac61ebc29a85e5129a12dc3c585ab0ec21e4a1a8c81f0cc10cae07d86a2862f03ac43942cd80721e0c19d866105f21e82134c4bf0b0d0906287868082c7133428284f90f26233c3cb40ad883a24f201cc6610dba058c18980390f261d5c394850b0e221a8c056879500621db4259801f0ef20b8413482250e8216ac14384b70bca17ac3e4858b1056090414486f684d30b8401c87930a16058c189878b0f3e064e20b88bb0bca203413440ad8d461c4401c87930a1618ec18b874100520c9c00f877905c212b43cb8355015a01cc0c9807700f60cac0f3876d024a08941e8878b0bb212dc07c85e30bca1afc441880d0832222416640ad8c761c4435183170e820c9c3bc84ad0f2e0d54170802900721e4c2858163062620743aa809105761db419585cd121221743e1821b0b5e17942bc80ad096e15243cf807501f601742ec432b90fa16743e185c908821a02193c02900fe11a440e8754862f00e43c9850b02c60c4c14382eb07ca12dc2f685b106ee12b43cb835506550a260d186be825b0614096413f850e0c641428355064e0dec14480cf08aa04fc23e42418a16107423f847702ba0c5c206886b09aa0c942b7845a81171d54045881c844b0bec4a34163807209041ae822500721e4c285876d05ce12dc2f287c904820d44340871102c600e43c9850b115e0c121a8c22500721e4c285876d05ce12dc2f287c304820d443bc82a7114606d43ca435189661b72182c1b10f290906112876d0d7e090437b83510e210906112876d05ce00e43c9850b112e0c14112876d05ce00e43c9850b0e5218ec31c83d10e2216ac35184350dee06142aa87950cc21b74288802908821e5c40b8681098a1d5419184690ef20a9c2e683550b1e21743ef82a90afa16bc4088727048110d6112876d0e221afc1a8c4cd00721e4c2858350860b1afc112876d00721e4c28583050dee1c440d3879506a30c8420e84d50bf61b7442e84b30b9a1de2182c2250eda0b9c01c87930a160614388852d086a15543ca84dd085e06cc3288681060a0c8c22b80390f26061417386dd0d461c44330850b0e5218ec31c83d10b5600a440b875506a213142348779054e17341aa858f10ba05343ef857d0b5e050c05a824191c20ffc120837688d30bd4234455580721e4c173850b0fe910d601c87930a1610d431187948a5b06143cf8456886b00e43c98185044a1db4173850b086a115e29984b6886b18ac3cf44018fae17221fec6dd065712cc3bc4225844a1bdc0c280390f26142c33080670bb21a8c36e84b30ef20b8407d832a86a312b43cb432b8f261e2c29988ba844b0894330429b834a1a02112c0670bb200e41ba863b0dba1a8c25680bd038e206c03d808303ce25620f6c7d7110d00e635180390db9058e0d186f6825b069c37b40398072198205bc29b007e0fdc24b87a30abd00e6388817b0fa60e9431d803903a60d240e781d1086a008c0968741031225fc05b412d8e2200e40e98797038e1bdc26281850c760d2402481bd08e61d5c31c812d07a2140417584b70bc605343ef8199028602d420084e8825b20dc34087110072071c37b81850c760d24011817b0fa6174c0c585d90ac6019c29a88870ed900e62568797007218ec38884ad0f2e05ec3e983a500520fdc2e988170eaa07bc28d8795016e0624023895709660bec1958778816f04cc08140398fa61d041f182eb106e1a0438884730eae1ca431c8501096e178c2f785e50bda053444187df0aaa20343e485b109661de41aa828900721bdc05b84b9099902de1aa8289109623844a781c3019e02dc1bd835103da09e43fb822510cd00e638884730eae18e40c288af098a1c9c0a1879511c214b401c81b10ba2156435f845702c60ff4093812c906f1c440bd87d301c216443cb883707a20fdc280874105d612dc2f287c9036606bc3ca882d0d7d20de388817b106e1f4c1d281af101520de388817b01c216443cb87d30c7600a40118741069207bc0d981af05d613dc3ca86bf07c614bc416481f81f6207a3e9c7110f161a8c36e80fb0ec21e5433084b30ef2176425687970026019c3b647bf81fe06e23b0c63b0dba) (q (ReplayFast.packedGroup 6 0x102c303860b094e160c163893483d70e7416282c9094e170449a408981121c3205bc185084d02260f587870cba1a7c05b87850112079c36c816303a201ec0ca84ad0f12104422e844081131b640d386f3030a1da405b878508ca02240f781bd03a61e2421a846f898a249a044c3eb103a042c044812507a2062c3d785e5096e12b420840b78ed205ec21b86d908de02dc44087cf03de058c35a804700fe02243ba881707e60fdc3c087fb0e7902de0bd81b1034e1bcc0c28349004600ec05b873d08e20fcc3c0839d104911c60bd8349004600ec2e9880b079617e2237c3d108d61cf4236c3dd02c511ae0bd802902c6205c05b83eb08d30d240f744658a4a0c9c2a54437895a1b620f5c69f0cba1b6427b870d0f0e18bc18a84350882179440685e309661dd429284430e7a00a422e81eb024a0fd43c08953086d07ae0f581e708c701ec0ca445d8bc614a422883d9020a0f0c22dc4a30a65110e294845107b2085c49c83e688831da41a3843d8a4a152c19386d8886b058c36c4427834e1bca1fec8830a52171a1fdc17911a90fe60958442800b00142134327800a0c9a045c00501150f2e00283ca87df00144b44069800a01a201cc00500710fb6002897e87d700143aa4351800a0d420f3c00503cd05ae002816a83f300140fc4251800a09421f4c0051045094e0028252848f00141234139800a04e21a4c005069109f6002827c82cf00140b3427b800a09ea0e4c0050391011e0028046822b03d408a435786ae02c41bc43e7842e0f74228891b00e613fc26482f0879f119c0ea84f4879b0cb41e6818b0ac61ee429a85fb10e2134a1e6c49f094a227a1dbc505120502de1db80b687970edc29d437b876e1c02028c3b700a107c61db846c80ab0edc0f8403980aa00e2107c20f00710d763a8803886a31d3401c421d843a00e2195c3b712290c5e42c803886230edc4634113822600e2086c10d00710c161e68038859b119401c429b88ba00e2087c10f00710a26254803884c712bc01c424187da00e210fc3e90071078e1f7803882ff0edc1fd4163896200e2096c3eb007104561db8114822f0edc08b411f879e00e204ec3b708d50206231803880db0f2c01c4059876e11ba00fc3b7003d010e1db847080830edc1fc403b8f5600e200ec3e70071006e3e4893c803315f42f1400782f60fcc24c40058c36010c0028197095a010400381e30c51001e00281850c2214cc30d84b10072006c00e8195037a00142568641098a12cc318803b124e18f402c8019000e12dc27c86170c7e05ec0d8812507e6040a02cc01d00320f443f686168077006400d82d705c202440768634800b186c020803b00862304003800500b2071c2ef40598c52186a01cc71100b21afc18280590d7e047c27b871100721e0c31d84f90a0a1e5c3c9806d00621db419883390ca2117c216880302fe1bb2036c71100b21afc08f85050f2605d427c879709ee00e43c1866101da18ec036827d03dd01b638880590d7e047c282879302ea13e43cb84f700721e0c33080ed0c760a743e3859306ca194421e808103dd016608f824102c602743bc80590eda1e2c388866100721e0c144812d0ace1d04036894c825b058c04e877900b21db438883130b9a01b62cc8537025a062a02cc11f09ee00e43c186610e2203b417c821f06761fcc14d879309fe1e5c03684dd04c60a8c02c88310db90a6e01c87830676198417c811f09ee1c442b38276843f090408f409d82c6047c04e876d059a198401c878305e6047c27b871101da0cec40487f309c21e5c12f84ff0622211c3c9409d8cc200e43c182f3023e13dc38880ed05120a6c04e8399052e087c47a86dc813b047c27b80390f06198438880ed0c760dac04e429b86561e540b182890536137c33080390f060bcc095811f09ee1c44076863b062e0dac13d8351007e0a743f98979067e0d0c1ae830d07f50d76019818886a31c4431d8440862f047c27b80390f061984388863b062e1102144c11f05121e4a195c11f09ee00e43c186610e2203b427c803110121e5a166c79509f20a6e255879684831e5427c824082c704ac08f87110d461b740b187610f2612b427f879682c7058c1a881b882c71984388811f09ee00e43c180ed02c50a2627f82418f2e12b436e411f853600e43c1871105121474120866101da18ec36e86a303660b340f381e500f6047c4b842cd83de0d24011867e853700e43c182410e220a2428e866101da0cec1ca834f0fe609fc14d856700da1e4c16684dd0812069c37b8185098a062c2ad85610fbe162c27581bd03de056c3cf847e85370a2412080390f060cec16080390f061c44330824105120cec03385d901da1fcc12f832b04210a26351829b0f26198401c87830e2203b428f8289048221e414e863b02f6116a144c6a300721e0c144876d06620a6c3c982410dba1c4401c87830cc203b428f817b03de18ec25681d109660d241b9831685370a243b68795048200e43c186610e2203b4239829b086a1b7435184b3003e019c2ec837b03de206c1ae808507160afc2e980fb046e0fe21bdc711038e1bdc07c86230d7d0d7633082890eda019c2ec879500721e0c38880ed10621e5c25c82411036021416085d301f607f41e8878b12de16ec44c429b8e22198401e82890eda18ec35186dd069201ec40d88068513) (ReplayFast.packedGroup 6 0x8aa0e1c0350385034e01a80d287a700d43d643cf806a224a1e5c0350a790f2601a852a875b00d42b7439b806a15fa1ccc0350a7d060e1488368808b01140c14397853208da1cac45302ba11f21c9c2e70a0e0c84301439186160b021c7c29d04f9015e1b6805706d50e3614b849887170bf4076836882870f4c4c640b5898a050a00ac4c50169000e00a800283e709240f9408f85f6023a0b8c3f702e10e2607483fa870f13ec2a143858a2a0f3a01bc51b006d0dd61ba852087070dd429142ff86ea0bfa180c37506010a861ba82a0854b0dd4152437186ea0dc21b7c37506dd00061cc800087030e4c000437f872e00021b6c39500010dae1c8800086d30e6c00040eb81d60002077c0ef0001035e06b800081b7036c00040dd81ba00021b1c36300010cd619a800086670ccc0004331866200021b3c389000103b6076800085db0bb400042f385e6000217ec2fd00010d961c5800086bf0e340004359870a00021a1c38f00010a7614e800085330a640004297852e00021a0c38300010cfe1c08000867b0dac000433b86da000219cc36700010cbe1b28000863b0da400042918522000218ac33900010be61a0800085ef0cfc00042d5867a0002071c0e3000103960728000859f0d0c000427586fe0002139c51f000109c61c3800084df0be40004267867600020c3c5190001059628b800081cf039c00041618a3a000205ec2f70001023614d887a806f143428c808c806b00d40b186d0806b00d43b184ad0da100d605e839d0ea60e8c24d803709ee208430586090b061f7434b86550da21c140b0875b006a0d1c3af851d00020b84259874a82c303ec28f80010a361d7c27b88210c0e1f2405b85c506421f0433a4037817a0e743a983a309361a5c32a86d10e0a05943af81870c16160c01a875b02f603ec2b68077103a0fac0f781c700ca1efa01ac4f9006e00d4139827504e209bc1ec88ef10a60f1c20e810702c215342ab41658e0a1b4432a8697017a0e743a9849b094605943ad84ff0e6620820b2c3f3079610cc07d81f9076902f6139827504ce1d4c1ea80bd0b86182416786d10e0a12b43b1818702ca139a167c70509ee0b3c3ad82670ea60f5405e85c30c1209cc13a86970caa1b440bd84ad0ec6061c28081a700021bac07684c503de06f427742cf84ce1d4c1ea80bd0b8220344a986b305aa141416742d584ce1d4c1ea80bd0b8220344a986b304ea09c413785bf082e0b3e38281b10ebd099e38282670eb61b441ec80bd0b86182413984ad0ec613fc0c3840b02cb13140b2426784ea09c434b83f30caa1b44382817b095a03ec3b1856d0796061c3058583017a0f241ee8105116a1cd20c3c75f09f2260a0b8c17b116905960d386ea817b09c413a83c0811b02f432640018d3e197400082670cf902260b88165008d0006000870d1082023439e86d9058e0224167874f0e4618cc2568789097213e425b85ef0bca14dc40687c909a20c7416a832f0afe058c1ce8203030e062a046c00102de1b6432e808900520c543c283f7095a11ac2e9881709ee0fac2fc800501190c5636c82c7000202241678505082e12dc2f287c90f6e068c37942cf859e1da432e8067000203e42fc42cf8562237421e870c858f0f540b1415582aa045a133c00101f21c1a103c49b0f6901d625f85050b0e1ecc1db405f87c6217a010c3a90bc9000635d80890db210dc3c480010f02089c0b1400184ce1aec32e843700021b643c480bd011213e425c80090d3e0c9c03387750a4a1da41538707075a11ea000c3a50db2058c36c878909661cf41ee86d9011213e43a787230eea1ea410b84b7048a178c2f785e506b20d6c44185370f9221ac20a85490002232403a805f031500061ac84f907ba12dc2f287c9129221ac212857f0ae210542a485390bda15ec2f7853706b6178c10b82c700ea00041038020858f220c10b87d1059d099e426869e844f13e4409420d89f225ac32b40b789f202aa047c02901f6019c1f4408d80ce1da2044c78701121c3416386bb011e092419b86d90cba1a7c1068781016e11cc1ef8419011a07f41d781a70de6061440a40b7866e0c5426e80b70812058c112c8150a890836386820d0f0a0c5443f420d82c612cc00f82250e7a0f7410684ff06bd08362568788811f197416387870112023c34f41eb8536101a047c70d011e07ac34c820d0b0a099c12f87810db21cf41f181fd02c60e7441384b30b6a16f440687750f5214a42bd85e5042e12dc1e0822709ee112c23a878502f612520f5c435011e1aec36c81fd057e07aa1afc7750e7a1ea4162c4430aed07ae259824b0e1a0d7c0f58409085e1e0425681a70f121bcc26282c483d70f643ba870d09ba069c27b862f0de613140c281eb096e178c2f28443101a1cf44a9845c811f1c3404784110db1117642b8780888310bc42b44278482146c0bd842b05361242208c2bb00ce17e420881cf069206441f580230121104640d807b0106079c14fc4d903dd023e386808f06be11cc36c808d85820bec046806700d6021c14f80330bf2206c1fd834886bf0c541af84dc811f1c34164808e874f0fac048408f85820bec0438067011e091c07d83a71016079c36c81d110350e9e02084348593146c45842c78e1a06c43c342c587be12cc1ce8775131a0e9a0f5c7750f52215c3c0839d03d6))))) (q (q (q (ReplayFast.packedGroup 6 0x18943be83550779012603d881707d603c404e860500ba01dc04884ad00ca19e402480f5032901263b982d70c5a058c0de8349038e0124377818503c213142ad87af124e05343ef85e50ede066c04b80930276140438e84e9016a12dc1dc82af073104ee179813281eb046408282d7095a058c25981ef0ece03d4286850881eb13dc3b9862d05b60d543b7851b0ee2026c2e2832907ae180421880d1019e14dc0f081c2813b0274078c0f50ba6079c059c1d108c5027604e80b304de058c256831a8183140409340b3813a019c0b184b3102e0fac1d3895700e6079c02385d3024a16342ed8105031a0ff427b8880813b019c40b83eb05f6255c1f481e70ba501ee0b183d101660c9c1fb83f5003e01ec17d8067013a08dc13f83a700e6030425684cd01e204ec2ed800f0b520b841aa846d096d04ee266816301f204ec0de81c70286051c0ac82090832071436242098992225c37c41c58832114435c82e1070d05663c887770f1a1bd4170846e828f15143c8878d08a61bd20a1c4cd0b6a20343ef85e50a2e110a09dc88106ea136416040f1854a098416040c182c60c9c00f82fb046e03b414c834909260d94160409d80ce0bec1fa83f7064e047409183d103fa07e4117820901e203dc07c8143095a019c193822302c613340a380e907d60d2409d881d02b2112c04e8255018207143c887770dea1314170889511c107161ce88270b6a203429485e507820f0c25b810705c208620a3c4cd05f60c9c0b1806b00660e241a4849306ea069c0a384b709920b840cec77703331ae447586f0828f17bc2f28537101a0784472414382c603b44ab82bf00d60da41c0803302ca0dcc1c482550692011c04e815880f702cc19383f707ea1d9c3b7876b028e03b428682fd028601ec11782130492099425683730701051e0b181470bca20342a287cd083222e20a1c16301660c9c1fb83f507a203b428680770c0a03e425681430ee5051e170850b1175050e00f87670ede1dac35b84ff08a210644a985b90286175c103847705ae259a059c11d0a3202cc0a3812302c6181407c80fb09661adc3b580410ece12b43b983c5044e03b425882730ee20d240d9829d077e0e220a3c16300ee12cc40e8195095a1d9c1f581bd038e1dcc17180910dde0f142628133124e1dba059c51900ce0c340598127895a16a2059c16309660f9c1e880f101f203ec0208473095a1b143c8851d024e02cc37e41278246071c269881a8167058c0c2889d030a0e7410b814d0a5220a41e08147020e15442b485cb08b2131c0938199033a02cc0e243e7895a1dfa186c06702c612cc28c83d107ce176c07c80fb0d721ddc113877d034e06cc3788185061a0bac2808456861b09bc18643e789be019c0b184b3023a048c171851f01da09bc4ab806b061a09441b98521001e0f9c27f85e3068d148607684b104e610941a4430d81da048c0b180f901f60104258827306920a7418683688a3f0f140b1451d89ee0c2432b879d0bca203447d45198e72019c2c680fb02c612cc39d83d10e7e0104256874700ce163407c86b1044e1d140d3851b0dd207842b087af0f8a17942a2840908ca140428bc2e1096d0e9e40e83a682f30da4054830c82670d240bc881d07d609cc1a188d5026602941df411b8236008c1a48194877f00cc13683be8a1f12dc24d87da8a1b00a417e8090814312dc050871c89df06cc3f142db87b211cc26684b70bc617943e184ef11c60b6c3b944ef86aa2192249c1ef12ae079a1fec2e3042e0f741fe857688db124c2f144438ef61dfc38d86f0863712cc033850c85b7172434340b98966058c236885f0bc6179444184ef0f9202e443580ab065a0b6c3bd841d12010b6e4418163042e110c464868300e6206c30640b986361dfc3cd873105b6085c2f3840d075a23242d280b88a1312c40b085088a1b176c2c683c50b51142625982d709ee12b40ca8375020a09bc3b987710e721dbc3b384b90fb2249a277c7990f3a1d14221877c89c712c417e804089c30a4c33644d58f1e1bd435e88a910d10e1e25b85e30fbe13a410384c512b5006600c84170f6900663ce85530ee21bec45d84c5054e061400c42478b66094412381030b520e1c0d888c489a7020c0f744cd8a1614043cd44c985d60b843a183270ef5036e07580db008d130614c836887ff0a740e443bf84920a441bf80c906e50e6e3ef839b043623842b984c107590e6e271857d077e0ffc10d83798aea0e6a026c04d06f10efe3ef888306aa1284165849b077e238218fc9070dc905560bd81710a36124401485d302a90a0e18f8283106616b2142c2e10a020f942a08284809b01341bb44b184e603b40f743c98792169a257c2eb096d12a613987f0894f0a5c07182fd06d1128e28382eb07c622fa1a1c27306850ade40687c307be105c15b447b87ee0a5c11f4475821a20f2238c79d06420b9c37184b30efe11ae2cd890f0b3d119613384dc836f04ac0db40dd81ba0cf4000414b8296101a1a6c3f702f60d3222ec2f709b90f1617185010789114e28188550fc21c6a063c0c706d910f627c84e882cf059c24a443781ba03bc02344358142139a11ec2970479109614e800086870a741a18468871b0fdc1c6441586660bdc2e7441186621e8209fc31506621c8201ac035027d0fee01a8636846300d4118422b806a) (ReplayFast.packedGroup 6 0x1b5c13182d705ce0bac17082c5055e066436b86d50d9e1a2c035866b0052024403e807903ce028c2f0422983c21b1a07cc0f901e1036611480f0812300a4035809100ce19ac1f580d90bc205a4051c3ed0ba603e436f83f501e21b6c4a988eb0b721b1c2fd80a311590b1612187a6855f1b2414fc0590d1d0a3e22883d9045d09de14b83f1093109c6018866f094e1c0a132c3310b9d094e1ec850b06aa131428941b19286190a0cac1b10329091e1ef83e10b6e217a0d8c1610c9906560ca86630c9a091c32481a709ba06c432f843f085e17c425686670c96094c25984ff0cb609940b1834704e2049c32c42718bc60a9c22d81dc84cb196c329816304b70f9427f82c484a70b5c25987bd0a4e1e8432c41b18c9a06c40788649034e192c0ca866311d6058a0c7c18f096d091e32682670cb20c4c0d3864b030a090c32d87d70b99090e2598648832b061c3268195036221fc0d98242832b1914123842b0c9a061c0bd838d048e10ac13382f7062606543268247084e19120cac6530cb20654322865f04930fcc49242478666091a010c507004212ba123c2f70be105de0bb80f0847b10ac21c85ce846f02f43d04233830e21fa0a0c47f028211da117c435096d083e43f83171296083a10cc297071506d60da80f081fb03f407841fb801a002c0fd421392c62572104c7e50b9103fe07f80f080a7125c4b6803f8542096c01f8053022f174c08b41f98a0a107423c41c787ca12ba0d5c3550fbe220c470814909da127c24e839b0595068e1d485d4817f02fc0f7417582ea03c20c0c3450591053e0d180f0826306ac078407b809a253c147405187e2061c17e829709ba1264247833305ee053c2e780db08be0234000813100a20604023807b067a007a028c3f1007a01441b982d30e3106be0d780f0838b19ac0078642833b06c4078419980b215920a4c353123105160a48890820f0514083419584020ba415c85950f8a24120c8c7490541063e2f785e50a6e20343d2418d8ca605e6367800f0d2905660af886c828f0f7c1d74143837a0a7a09dc10d116903c607886aa826711cc3ff83f70921049e05e8410823b00dc43f411988f2046423b408b854e0bf401f87cb011503c607886ae823709cc1c64119809e0f4a084c515070a10dc1bf40f181e21a22081c33704ed03d60ad888c81e3003c32340eb84e610dc0f740c184e20d9c0f740b982e609cc4a0409d87ee01ea049c32f06660dfa045c047004a03ac1cb8091042a25f2042c0eb02f101ee01482fd04790166259805880e704ac0814059801e1c2a024c95706a101061ee80198e06003e00780850235003e259807b0166079c09283d1009201641d3807300ee003c17380190182176c25b85e3110621d4093401980f602cc0f3812500320fdc07d80f90092003c1738059074e01dc03983d10562058c041806f012606940de81d3028605642668545106a12dc0e285e30ef6220c43a401980f602cc0f3812502c601240078059074e01dc1e880fb056201bc1c981b30f1e25dc3a2400f80b201ec05981e7024a058c076800f01f6006402084ad0a4212c4139837306160d24043c29d06d1006603d80b303ce01641d3807700920ac4007806f034a03ec07c812502c60fdc04384f702c2006426a81990ef5021e0768493069202a4260401980920b74153807b0166079c09283f7074e01dc158806f034a03ec07c83d102c613dc0b08165096e13542f185e5073a203441a801903ba1be2007c05901da0e9c03b8163003e01ec05981e7024a0f4402481f904a6176c16e80870b661fec2c683f7046e003c14c834903de13dc0b2852f048d021e02482dd00ee01cc03d80b303ce0494158816307ea01bc2c681a5042e1b9c46481850b41016603d80b303ce04940b180b9010e01dc40e8195095a01940e380f100b2022c17e804101fe0ec409484070372058404e408b80f602e4043807701662074023808b03ce049402482b105fe0fd411988f3020503c605c808700ee12b403d819500920ac40b882ff026502e603d80b303ce049402482b102c603ec05c8171095a0bfc2718191026502e607d80f901160b5c03d80b303ce04941e8804902c6010417e8093037a074c0e381590286133425b85e30fbe110c41a871d0bee1be2049c19503de01cc25684f706ea12dc0d385e30bca220c40687c90172067443a84f70a22069c04940b989ee1b043bd878d110a21d41848798810f01ec05981e7024a021c05c84ad0be616a40d884ff02060fcc007408785ae01ec05981e7024a0f4425b85e30fbe021c2ed8163032a06f40e981c70b521b9c38e871b0266003a05cc4f9024d01ee05c811902160fac03d818d03de13dc0b1807f003e042403b81f900e60474082823b0bb60ff42c640b9810e01ee0c7807a813b137417b83330015024e3cd86fd111e0d1a03dc4ad02160fac04882d7009201ec259810b07d604640f784f7021204141588163012602e433d809d05b6146c34140b991c613bc3ea84b90b3d027633d868700261a12049c11902160fac0f784f702121434258816101721634032867280f712cc08583eb023207bc27b809105ae0474024816300f61434258816101721d143a3832d0c4901ee27b832300f60dd40d881a709ae202c1da81fd057216643e185370bca07841a386f880f713dc28d84710646)) (q (ReplayFast.packedGroup 6 0x91207bc1e901ed00b6007802c811f0b6404741c78a16071a0a3c419028d077e25c843c83b3067438441b989fe2042020c0410621046e0bd811a836b090423a417d82fa157a0d9c42b03d5067e19783b88323027c0dc4187824e02f4105829707e2234443b81f303f505fe18e83b882d7003c36d414b805205ec1e041118cbe1b6c387800f0d4104260c8848e8207077c11c40f78692079414e849881430c84312409386460eba046c465087e10bc07b40718a020282035c36305450146166849080930124035805100e101260d9804880a301240d981c500d601441998049033a061c43f808d001e020a046c1c50d4201cc34d408382fe1b52035c049030e0144199887f032a0864137810280931b2404983b9030e0144199887f00d61c3c02482d709661c243858083059206d40a581310e06138410084c5030a17740b140838126061c028833310fe0924035c04904de0652024c093030e0144199887f08e6065402481b500d60232024c05102120ce40ca84b30126061c199887f08e6012414b83c301b6052c164808d00ce08340ec8083022209420a5c18700a20ccc43f8294809321fc239804882130654049818700a20ccc43f847306d60a5c024c1030e1e1c2402482c909b9023638780490e1101460c38109047a119408487090212023404981870296173c148870f00a211cc3478241033d052e0498109030e02340288709053611cc0a5830d0d1d02360288109030e21fc219801d05ee099c20a808d1249014608482330866061c43f841504ce1934028816b0d1d08ce1198109030e09f4215829588ca061c14a83670d1d0a56049824988e6092213ec233052e024c08481870b9e10e419583f70d1d0926384814b82961c3a119c109030e08cc2e78415116108ce0c3842b08ca1c3c384870301260ee4239814b05d2080409886e5098a06140ca85dd055d067e184814b80921932084c109032902360c3808c821303b408481b3033a10ac1cb824b030e052c179819f052e037413d849508c2011c0198188833f071425986d5033e1a2a0a5c109033a052c0d3800f0366071421583970d361a3434e80730d4208cc18988510b99052e0ce81b3038a10ac1cb81870d161b540a5819f82d605fe03986da82d710ac1258248811b0a5c096808c829705ec1c64109830e0acc3dd817f032903de133826f04ad024e4c5809301ee0cec197827b032a03b42c888cc81ef03dc4c5818702120e3c0a540f789b6024e07b8093052212f419984ad0e41024e4c5829501da03dc0c3809302d60bdc3dd817f801e1c820b5c187131605ac14a887f0212086419d827b008e125424c808109e622040bf416b82da23fa0a5c4f5025f120c26e40f7830e117c215812f09ba052c1ac80f68297117c0c3812f09ea262c1cd827c825f0cec0c3845f085604bc24a827b02d61a3a097c42b067e12f207bc187085612540a584f5080e067c09780f702510ace17b88b0853f25cc38a428985ae0e02134c50504d20f94297427184f612c210ec4ad0771028617080a0841b061c4a88464835b0a241dc40f1843a1b5a039c2b1013e0e94037800900e501261dc871300920a7c078868f0c3e1b2415782c3035a14042e483550802023c2c7849f030a033c06887df06a6212a0d6c31f013901261dc80490e2608340e281ad05ce0ba438182cf094d06b60d682710d9106b61dc804905661c4c10686c9035a0aba18fc01f02c506b616382a70a02071425b85e303ba06b418f42b3838a1c4c10682cf094e03c638183e30d920abc0788271873a058a106c71509f220b42fd87dd041a0acc25b82af07c6004c13842b385ce0ba4138420d88420ea425a83cc80930ee418d803700920714106871508420f3414fc6c905ba0a7a106c03709ee09cc17383230c4a069635380e3801e1b82024c31b006e0ee40d283830e2a1a3c07182270d920abc106870305fa00a402441a587720c6c01b84f704e60b9c0d283d7001e1b8447e8421044e0c84251801305661b3c1ba86d687af1a9c2cb868c87a7038c0e242138046084a1e1c36912ca0002034c06903890c9620d832512c106be0d781c485ff00a417f43c187ee0bfa1dfc1a503890ef603581c480cb01940e2408b85fa00a44ab808a8773199c35486e3001e1c5a16ac2d5038902264ab8088875f06cc0e243a9865a14c21d3c2e70e550a06140847c874306d40e240e781ce07121cdc0ef08490e1e2838386872f0584232439387c612ba1c3c42107aa14bc3db43858972112c166843d037a03aa1bac1fd04390d9e0b9838c811717943e185e31106022a0e2c1c50cdd022e045804686bb09cc10c41c5838a19a21a9c94f03850d4614883a0805b05ec1f9802d01d50cf602c86d6822f045c09243278c1e186430f800f0c290c6e10486a4857f0afc49440f184021c9205cc0b901e104ae0958620810b04ac042416782ce03c2022c12b0089022604480f0800b0014078430d86ba03c209cc13901e10c2641c80f085ff04ac405412f825e03c2019c12b006504de09b80f085b704ac223416f82de03c2094c12b025106e609581b885a710b407842c9887603c209ac13501e105ce0b980f0858b0ba41f182011196217a151c2f306d908263318713001e1b7a051c3ef01e10246000836d04c20a8a047c32306aa082203ec3f5011d01e617082c50332) (ReplayFast.packedGroup 6 0xb941d5400d826e04440068081030500ce00780ed04260d6413a80328103069c1d78293033a012410488eb0359015e08883df0635003610e800c806703bc1c4837f04da00ca006c6e1043a00340c1813700ae08240bd84b10c91015e0068183026e05940888057010206440b78082810305940a78081010707bc0768648810305941ef815b03ce0924128844b035a203c0fc405787be14140b2805702b605bc0f3824904a2112c0d181f880af039c0f7400d801a015c09b81cd0321015e0408137010a03bc0c181d703ce059402b829d0466048202bc137010a074c0c181eb01de02940b38648801b020409b808501de060c0eb81e703aa074c0e681650222055c02b820903120a74090800106fe039411e82d706260acc06482d50c4e0884006800b023612fc46b858c80af062c32482f30152015a040c137039a02040c8808282cf03bc0bb40838102060c10c819f02fe04dc04280ef03a60734088808302ce08220bbc26f0425059e14984bf0c26192416b82128107075c0f3808502ca0a7424a817702ce020c2f840a58412141405186d4810304dc04281650306075c0f3821902fe03bc0e981cd0316082414e8103010202941378648814b079c18180a511a9062e0d780ef0c9204bc109826f0c9201d60bc86d500ea1b1a0c4c3d50359060e10e868a82e30c540c1416b85320e2a0abc1af026d04be491850c81b70a5c097838c8117036c045805882770f7c0c94137843a1b22044c6c90c9a0f4c10085050e0604e417e8029011104d60ca866481d703ac1ae412f807a0daa096c02905fa01be4b1806e80d70ccc076806a810302041b4412984320dfa090c37f007a125208fc2af0c9904364bd84a8821303b41398000804705940768023010a04840f7407b8bc61f7c2f685b106ae01ea071c50105c22442064c03d07f1031600786a681871b8438a800f0cc902ce09d83ea814f01240714081807a000424a830b04fa0862036c0b304e1018e25881910066072414e8388807b00f424284030902112c036806304d60c4c0248649018612c40de804301021b840ef8845016d010e0ab8043022e008c042403d80da012401e86e1027e0312041c049039a02140c8829d026e0e2201ec06d0c920b4c12a803d07a2121c245848900da018c13584090626012436484b101da020c16b826f107e029c46a808501821b82042c1d703aa011a041c1bd01da0004042834f0192011c0ea86e109f2020a01ec06305a60124084827302f612c424b829d039200f2084c06d0d91040e1fb829704e61faa075c2fd00520afc23d40c580621b52061c265053d030625c84f911e102fe18784b681071ab405b406d80c6020c139817b00da074c0f780eb06820914128406d80c6020c09a826b009201b416d83b302c60fcc0bd8273005603040f7802d06be08d4259801e80db012403681350852058c33282270cbd020e135804901060cc42e7842902c60b4c10e8715044e1c3a041c049053d01b60318049001e0a7c031800f00c1018e13580490c8a1a3c13980ed0d4e1a2c018869b06620b5413787bb00b60b4c20284b104e2064424681a1018a000202dc27301da01241a4829d00020c2c054883f04de03b413981d30692074414e8001096609f2028c4f9097222fa01ec191015100ae1a481cf03ca0a740218496804b06b400ec51b003a04b4012802b02c623343f8868a8057009400e812d0a3600ac13d82cf092e011c0b1812d0d16043408f822d036900ae02880c30212146c0b187cf0c910096028851b025e0a6c02883af003a04b4024851b010610e4242802500b6040c05f806d05de0af44c082390016018c015803d052102fe12b898100c6098c14880c3017d040e0128083090a10e4166829b00a20ebc0ce801d0a360bec1f5803304ae062402380c303dd016e012801d025a01b42b582fb12a9009600e802502c6016c18281710c91016e00e80250106121421c8051056e067409680490cee0bfc09440258106121421c82cd00a20adc00e812d0092146c0b5806d0c8a00f41f580250206016a0b5c06d0cee04a41f584690d1504a6131830081071874028c01d025a146c26d808302da0142041c083066e0d140ce81a702d604a40d9800b02c617820b5c083066e0d1400684270213058c345408385a201240d383af01060c5c0fe88010b3214dc0c581631309020e1d7819d02c6020a00ec01d05ee063200ec51b003a05ac350401d8092083c219801d0fd20a6c084416b8a36109c107816b0cbd0bde1d780490a020e4c2f7853705b3069c0f0829285a3058c36a42cf825a0b4215bc51b10fd0a9638980490e290806387850507c60ba4417820105d20ada11dc2f5003d071611d8235004e0a920dbc3bd0e11035e03285de80af0db402b80d7008d039607282a306fd059e1698166806b140c01a409f813e06da037c09f00dd00ce04f803281af035c0e240e581ca0712159c2f903890a8e19a81c481ab03540e240a7814e0712052c0a5038902a605481c481bf037c0e240e181c2071214ac4df06dd0a4626f83708087137c021427d89be0dca128c4f50771092619d83b882cb05941dc41d783ae0ee20eac1d5077107360e683b883a7074c1dc424588ce0ee211ec45f0771020604083b8846713c41dc421989e60ee2106c515077107ce28883b883d712ac1dc41e985c6))) (q (q (ReplayFast.packedGroup 6 0x183c32581850f6e17d42fe814d0fbe162c0dc8015023211440b1405b80c2016c00e800f012f019c06c4095803a053a02dc05b0269021e00e813080b7003400181110972192430984b30a4d000e04a826f00060c6c00e868f0fde05d413981710d1612c41a4805b010d02560018644802f03e4427400380c20c6c05c800301d609cc13780ed02e2003c00b8211003a02540b8813f0e420e441b6401782220f541ce8273003a053c0078985001a13e40b980ed03de06f40d7829304de12e43678017067a0b8c32b88bf0bc60c4c3ef88bd06d9005e00684f9037a09cc0b884b905620b0c00b409585a6031a00bc0170bea02dc189885a802f05343ef857d002a066c2758095012e005a063c29b0619000e18d8273003a05cc00680b9097213e400180bd0236040c06d840908960d3c49640038172003427c8111003a193c32983e30c92053c325818502c60e74259865b0cae085c0f485e30bca053429487df03ba203405a882905be0ab410184e501e6000a05cc31b0092007435386c300921992059c29707ee02e2041c08101be1c22040c0830c8a020c18d801d010205d4039832105ce0034280811102720fac42180510d160f5403f81131031020e039808306420b9c00681110c920b1c0284083810201cc18d801d02ea0c84173800d0972140408880a3094601440bc83d107aa02ca040c0730636007434787ff0c9a0034280801d022204e40408703049a0e4a040c0cd001a14041fb80290d92047c092810b011e020a039c01d00e607643b84073803a01cc353819d0d1d01ce00685010222007403983930bca1f0c4438081035e1932040c111001a14041c985e50f86221c00e824f001e1b4a039c01d0ffe0b9c18d803b00e6193201dc01d0076003c25d403b801a1404088801d0e2a1c0c36482af059200dc01483f706aa04cc01d812508960f54082850f045d01ce00e806f833a1992022c01d035d00e606f8658803b003401c801d09fe11cc02b81110832229c4ba85e8807300e40228135008a044400e800d09fe091c111844d01be03b41378073001e01bc3534073808a044400e800d09fe091c22680df04de03b411186e100df058413383690582097c42d40458222007400684ff08e6015c20c82eb07260a1c10385e30bca17b42f587df101a16c42c581f7028e0e7c0ac814103fe0a1c1938671125602c40698319079500e60408039008a1c0c34a86cf001e04d2022c111003a01bc2268135003a11cc00680df04de003c07684b30d4e0584133846502d60db4095834904fa01140f7406f8d921a2c37086d5034e058413380bd0d8e23ac03786488073020409a803902f21c0a01cc111026a031c0648039001e1a9c03983ae8073193434781e3021e0ac400e800d09fe11cc02b82af05fa00a416e87b1024a12dc10a80391266178a064c111003a003427f841901920b740cc8134818f1b2434586e10c920ac417e80ed0052258c3ac4081803a003427f847300ae044420c80e880f703c4345406f81da098c28680c7025d017e014806e803b0444006805f003a089c2b5401d80be007409a405f80be044400e800d00f6132c27c8227105a17d418d87df022e09cc0b1868b02f609040c8838509620ffc24b407b803a0a9418d804903490076006850100be044400e84210972089c19484a3063601e419380d507a202042b5811f02f201ec077c1990d15020625c85c50bfe16c419485f50fbe0d5c04d83550862013443481c280f705ec17f401d80be0444006850100f20c6c193801d0c9a1924332864f02c6069c28d83d501920a4c25984b70812108c20984c509ba196c1898355078a01ea00ec00d022201e428080ef003a12dc2f785370102003c16c86a68103044400680790a0203bc00e84b70bde14dc16c86e0803b003408883d5003a0202077c079001a044428082af0d9203bc347813705860f1425b801f0e0617941fb80290f8620342e488270e1207f43fc40ef82220f5409b40a1858e044202fc00d022203bc113831b014215ac088800d09f220b42fd87dd022e052c018835d00be05e2050c00d01de0444113856b022e02840a5c3bd01bd028603c800d09f2028208bc00d0222089c09b40ef81de19341d7866481df03bc18d800d026e045c00e86e0826f058c3644121854e217c0ee85e281df0c6c07786d3022f003c39740ef8e2a06dc00680490a0204441ea839d05ce12dc2f182af054e07744974019877a1922006c117003204dc0068111024203ba09dc50700f204ea090c5070652053c14984bf035a0f5403c88be822f04dc08b81a50cc9045e00c819d026d03be00c815681d301e40c740df8d36003c36a408182c61b8200cc1ad0032008610e8648803303bc09b800d022202041ea80190d2a00843534019801e0f5400c82eb01be035437040df85d6003c1df86c7070e1b82040c111001a037c0c18111001a04dc077831b075e05e404081f3001e05ec36a8181022e102422484dd0e4208f424a82a1057607ac0744117826e003c0d38985044a0442040c32303da129404040ef81de060a074c00f01d2084a077c111001a03bc06f831a81df052c09b40e582f608341fb80a503dd037e285841900f2032206ac4210a0e0ca405f40a984fe07f405440c987aa222a054c23f047608e2052c153022d006600c86ce8107037c06a80468103) (ReplayFast.packedGroup 6 0x28418984d10bea1f7c36681bd0c8a00942fe858b01820c6c05e8017002a08d413f835f06ca0f6448b81ee805300a40d2808a813701f435340298116026c007802901a60094025808b0136003c014869d003e005c17d821d05c20ca42e280510bfe0f442d8823504fe038a04dc08b0126141c025832900521b5c36a807908d500a604581a50116236c02581eb004a00a400a800f0a0e0ca417a84b9015617ec2ff885d0b6202e417388d9041205ec2e983e912c603341be80a91001024e03e868a81171994322804b04861e9c324800d0c1e196c10e8507065212e405b809b06aa17d43f384310fbe02c406880c88097012c353809301160bf40738015017d012e049808b05fa028c18d81af083a012c00784b30d3a0874012850507b2039c25c845110d6237c2fa85fb04fe1f7c3ee840b096e0d3c16e838105aa037a025c2fd01ce1a2c01489630095028e17e80c106ba0a5c13982a3069a00c434d408b8cca024c32481af011600c4322802501ce087427c84b901460c6c1ec841d08a2237c49e827f0bea17ec3ef87dd09ce12dc1a782888147009400a811b04e605ec02d802b03dd024e051814b035e024c06280a3029606bc37080938562024c25980e08027004c10e40e1801e034e421821c81270094283832105ce034c18d83d90125034e34580e1004a00a4072801300960cf417a896281731a2c03e86d4814719940458649043a004c146408b8cb2191402281b081131a6c19680b70bf62174222869c8037107400d85e480cb0c84028402582c600940d6403980721172012c6c90d16009403283af02c2034c024808b0412022427f864901da069c051808300ae1b5436787210d8e0f9442f806b08b6048436b40a381a604b2032c1ad0d161b8436484f900ca022c069802501d2192407681790daa0ba419680a300a2018c1f2820880c709cc0bd80b900c503a625c806501a603a4104800d04c61b5420e86d7065a0a9c16e889e81d30094139817b016600f41ae864880cb1a2c32480650095036e27f84b9083a133c2fd87dd0daa0edc0bc40bf8052258c02283e8804b00940d64093883a02fa012c6c901b60094069868b0c92082436a82630dae03a40bc8093050903a606d80d30d16098c36b80790d961b5401281a7075e1b1c2e4858f0552088c1aa82090a02220c43782830356086c227837881b7034c13186d50dc2004c36b40d382c6034a06cc05704ad00d601a820881ab01142ef40d38c921a2c033804a81930644063c1970385000e15b8002811b023400140c1830e000a003c007000502e61a88002805b00b400140b58882000a059c2770005028611b8002812f04740014095824e000a03ec07d0005022e10f800281131fa40014087876a000a002c0050455020e49280028097012c0014081921a000a03dc259000501c642b800280df03f4001405b8852000a02bc42f000501361d88002808b03ec001403b87e2000a01cc43f000500d61f98002803b10cc00140178416000a00ac3f50005003607f8002800b0e94001c0030dfe0014327800f0d2100163658003800a007400687091172003401c801700060444194813b0105003601c8003001a044400e8045002a00d41ea804d0996021c372868f055e0b841e282530e261ffc01d404d8006003400b8715065201e4028403582c6011200ac0450072007400a819d02220f540078003001a140400b819905c212dc2f287c90b8a1a9a00ac039008a003c001800d0a02044400b801d029e0a4c19380150d4e0094259805706361a74170835500e222ec0df81c10bc617b42f588830fbe16c42c5803500dd00560888017003a053c1498185001a13140018501001e0ca42e284a30bea17fc0a688830fbe16c400a80b50e4e0664170804d00b501ce170825280df160402dc00d00060d54349839904f224dc165404580721a2c00e809680731924326801d00de000c03c800d002e0ca40508050802f01140028709077a01143264015800600341aa82630d39001600182b1000a01cc006811100060b9c28083df096e17b42d8801506460a2c2f287c303ea20342f187df0a520e9c10282b510e212841ab8017064e11541fd84e9028a058a00bc11107be0054001800d0a020b9c25b85e30fbe0c8c2f685b10bca1f0c4388357057207f415a84a1040a172444383a7051607d44068529064e11541fd84e9028a192403d86ce802b00741d08005003a06bc38a4005801a12e415880030222239c0404003800600740028015035e1c2200ac005001a007400a868f002e13e4044864d0ffe0f4c09c4017802a001400e824e802b0114002c005002a000c01c4005802e0cb400684f9000a0054088801d00b60c6c16286530166191202dc32d001a04441ef841701820d2c3244017826a001600a800d003a001427c8016800b0054076805b003a00340888139000a028c0ad831b0d1620ec0b1405b803a005400bc4bb001e1ff200ac64d00061c24006868f002a0a9425c84f9065a23e41574015801a13fc32680030e12044400e86c9055e0b7445d85ef0bca14dc3e1894d0e06022c07c81e10bbe1b9403b884880070054347800302220054006801d033a1a9c27d8417029e21a4346401580b6005404a801d002d025607680bd0052258c007801d01b10056326801d0006003408884ff07be04d420b80950c92)) (q (ReplayFast.packedGroup 6 0x79c0b4824904a202441bd81f104de092c0918082802300cc02684dc801f000c0038001000a1a2c005800d00220734042800f00e90046012850507b211cc0768165001622040f7815b03ce0924128809108960b5c0dd81f8800b1a2c0768165006a082400288c2801f07ac0b340078c92000410e400582f60594042829d000e125c01e812880030094001800b0002004400a800500420054005800f002e0b8c3674017804a003c27f83d908a203b400583470bc617ac294858b0eba1b840b086cf042e130c1ed82f102a20f1c1d181bd020e07bc2a7815b05020eb2002c02500060004008801509fe001400580170d2a02b417181ca802f0054002800b001e006413780da802b0c6c02481a5004a0c6c13980ed001613e400a83110d2a0b8c02883130d1607a41a7836d06fe0a741a1834902da04540364015801600d400a801b004a13e4005803b096d00560bd84b1037a13e42f185e50fbe1f2400b81de800b0014012800b002a008634a82e304b61a2a00ac00b002a006e171818c802b009427f800f068e17bc29b814f045100160ce800d0d4e0094005800d0d2a085c1718691062212e427c84b7029e178c2f2868d110614a43e4882b05560012008c003026a009401484ff0022002c00082c30a4e006c1a34001800600540138021005603bc012802d05e60064076800b001e1b840bc816100d6037c01c81a70e420ba43638057098a000426e892702b6050a016c2f3003212cc370816100d6023200cc02501da13fc1ec8451099612e420e8067015a006439b804f0bea00c40ae87df01be0c9c0ef840b00de0b52015c00d11b5009e121865a8033009422884b9083a019c49e827f0bea0e043ef872c802b000c00c8029002a008619e869c802b0c6c00a88db009200d4031401585e603b418d82730092002c00a86a7077a1a6c018868b06d201fc14e802e802b00d40bd800f002a029c27c800b0042063417486d480430094139802707ba1b2c01040298636191400180350c9209cc005802d004a00ac02d80f6804312dc2f287c90bc61f7c25c88bf10d6252412e84090922112c11784e9060e02ec1e44019801a157200bc44b0219005617682d5008a01a2001c003043a005c00a8649034e009c363888f038d005e00a80030c921a2c005802705d60c9c00b800d0dc209a44694017804a0bac0e385ed0af601542d885e50f92178c294828707b2142c0618329064a10344a2895f05160df41bb83ad0936033c2d283cb06c204f448940158006087436f8003002a1a2c012820d001600d40bd801700a609141f54017804a0834005803502f607bc029823d008500560018020802300343224003804a006400a800b0a020b9c001845107b20d1c2f185ed0bd614a43ef857b0b62162c3ae8017033a05e4012845102920a1c49d801108fa0e5420f840f02be0f3c1e58671015e24aa001c025002a0b9c28080190016005c001800f008212dc2f78537034e0784346400380061a2a00bc00b0c92005c01240198052005400c80c50dc20066012800b003200ee1ee81788053009400a800b0ca60f74332801985ce019200ac0150032009c01283c50331009e005817880331914012800b002a003c00bc653078a0a3200ac0150d16005c36a4003804a002c10480350a360074001817b0932098401f4017804a1404005801708a20f640ce83af0d9e01e43658619095e0a1c2f185ed0bd61f7c2d8858b0292006200bc0250016082401a851b003a005a00cc93b08fa0e5420f840f02be19c41e580cf1255005e0bd8181007e001a00ac6d50032192437080250a02002c2e285fb02f21f741ee84ae8017005c014801501da0bf40058161004e003c25981a70076087406f80250d3a1a3416e84c5000203d44934001804a0f6426284ff08a20a3c1a3834f0bd600042c581a88077012418d4027802e00a400a80ed001601c41d740178076087400b80150076002c0d38025001e0664039868c802f005401d821d002e003c0058501004e1a6c17381a70d1a06142628533096612dc34e802506aa0a9c2e4890b0b1e0eec2be4017802e0c6a01dc01500960094005803b0a16069c36a82e7068e17bc47b86c680771b7c34580250076002c00e81548097024c00ac015032a002a014c00b02c200e404a80bd04ce03641cb40158042005427e8027875e002a00ac0150c89005e00b800b0076009a00ac025002e002c00a8027041200a43d381a70cb6094c3254029816a005400b807b05de0cdc1a281fb0389009e00e80868017009c005802900be1a9a014c00b0136009e332800b8016009c01480ed0096020410e807080bf00a407682fd00be012a040c2b1043a02e2013c027001501f600a88a4804f00a4076804b004e01c400784b3011101c617e805f0d15019e20e88de804f009403e802707b2114427c84b90096019c20e88a110c218542fa815f02ba1f7c20586cd00df064405d80c680cf019c03e806f0b45009e012802900e2009c00f831b00520bf4025835d052e00ec45b8109061620fa013c02905fa12cc36f835d052e09cc013407181820c6a013c0dd007a009a005c04b001613f2013c27b0165002e0128243003e00a404580a10c8a00a418a8165017a025400b804b002a020411a8027067e021412889810016100c038408b804a00a4060831b0486007c25c84f908a2) (q (ReplayFast.packedGroup 3 0x2c02c82c3000e01dc006800f0e2600740248037012e002428083c50e0605f4008809f011e212406680470132076c065830b0529004600080d700050036000800d0d1d003e000868f004a0004001800700ba1c4c007800b00b20b0c00f809d00821c0c006821d00020094002821705ba1c5437f871f03d212dc1ad85e30bca220c3e488c90a8e08c2007c0050002000c38a800b00260162005c0010d91001e00080d500021a3a002c00500021c22002c00100c1000e326800180020874345802500060004003800f02ca008c00281d7010a079c05286e109760ebc0f58010800b0094002847301da0594005888103de) (ReplayFast.packedGroup 2 0x21a3c00080070012047c364821d004a000400180050586007c16e84ff04b60d1c38185e505fa1f0c3b2807c801300940028001000e0b9c28583470bca1f0c08f85c9008a0042003c00700120034080800b043a00940018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477524 : (runProg 6 (evenMask 217) (s2477524,get4 s2477524 0) p2477524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h28 h60 h74 h82 h94 h123
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u28 (R u26 Z1398 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1407 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1409 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1410 26) 28) 60)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u58 := (R u60 (R u57 (R u26 Z2950 26) 57) 60)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477524 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1726,(R u37 Z2716 37),Z3879⟩,⟨Z545,Z2023,Z2886,Z3975⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R Z2272 u124 124),(R u60 Z3270 60),(R Z4066 u32 32)⟩,⟨Z1229,Z2463,Z3666,Z4147⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1817,Z2771,(R Z3910 u32 32)⟩,⟨(R u94 Z688 94),Z2059,(R u57 Z2926 57),(R Z3993 u20 20)⟩,⟨(R u82 Z1008 82),Z2341,(R Z3311 u124 124),Z4088⟩,⟨(R (R Z1499 u89 89) u125 125),(R u57 Z2499 57),Z3724,(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 Z1875 37),Z2799,Z3938⟩,⟨(R u71 Z742 71),(R (R Z2164 u105 105) u122 122),(R u57 Z3116 57),Z4013⟩,⟨(R u7 Z1139 7),Z2370,Z3386,Z4109⟩,⟨Z1569,(R Z2615 u59 59),Z3786,Z1569⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u101 Z1933 101),Z2836,(R Z3955 u12 12)⟩,⟨Z796,(R u60 Z2229 60),Z3219,(R Z4048 u27 27)⟩,⟨(R (R Z1203 u20 20) u32 32),Z2408,Z3568,Z4129⟩,⟨Z1595,Z2659,Z3854,Z1595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1749,Z2753,Z3883⟩,⟨Z577,Z2029,Z2897,(R Z3980 u20 20)⟩,⟨Z945,Z2299,Z3278,(R Z4070 u32 32)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2474,Z3696,Z4152⟩⟩,⟨⟨Z187,Z1842,Z2780,Z3919⟩,⟨(R u94 (R u74 Z697 74) 94),(R u57 Z2070 57),(R u123 (R u121 Z3036 121) 123),(R Z3998 u20 20)⟩,⟨(R Z1070 u69 69),Z2345,Z3322,Z4093⟩,⟨(R u94 Z1534 94),(R (R Z2563 u18 18) u58 58),Z3756,(R u94 Z1534 94)⟩⟩,⟨⟨Z334,(R u101 Z1891 101),Z2805,(R (R Z3943 u12 12) u27 27)⟩,⟨(R u71 Z751 71),Z2175,(R u57 Z3124 57),(R (R Z4035 u27 27) u32 32)⟩,⟨(R u7 Z1149 7),Z2378,Z3430,Z4115⟩,⟨Z1581,(R Z2620 u59 59),Z3820,Z1581⟩⟩,⟨⟨(R u74 Z473 74),(R u101 Z1938 101),Z2843,(R Z3960 u20 20)⟩,⟨Z801,(R u60 Z2237 60),(R Z3233 u59 59),Z4053⟩,⟨Z1213,Z2414,Z3609,Z4133⟩,⟨(R u94 Z1636 94),Z2677,Z3861,(R u94 Z1636 94)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1761 u66 66),Z2758,(R Z3896 u12 12)⟩,⟨(R Z597 u92 92),Z2051,Z2907,(R Z3985 u20 20)⟩,⟨Z954,(R (R Z2325 u105 105) u125 125),Z3294,(R Z4074 u32 32)⟩,⟨(R u123 Z1386 123),Z2482,Z3708,Z4157⟩⟩,⟨⟨Z287,Z1857,Z2788,Z3924⟩,⟨(R u7 Z714 7),Z2117,(R u123 (R u121 Z3040 121) 123),Z4005⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2356,Z3333,Z4101⟩,⟨(R u94 Z1541 94),(R u82 Z2580 82),Z3762,(R u94 Z1541 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1898 101),Z2811,(R Z3947 u12 12)⟩,⟨Z773,(R Z2195 u59 59),(R (R Z3181 u30 30) u58 58),(R Z4039 u27 27)⟩,⟨(R u71 Z1171 71),Z2383,Z3501,Z4119⟩,⟨Z1585,Z2647,Z3825,Z1585⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u37 (R u7 Z1971 7) 37),Z2858,Z3967⟩,⟨Z811,Z2253,(R u123 Z3255 123),Z4057⟩,⟨Z1220,Z2433,Z3635,Z4138⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2685,Z3866,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1787,Z2766,(R Z3905 u27 27)⟩,⟨Z637,Z2055,Z2911,(R Z3989 u20 20)⟩,⟨(R u82 Z997 82),Z2333,Z3304,Z4079⟩,⟨(R Z1469 u30 30),Z2486,Z3715,Z4163⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1867,Z2793,Z3929⟩,⟨(R u7 Z723 7),(R (R Z2143 u10 10) u58 58),(R u57 Z3106 57),Z4009⟩,⟨(R u94 Z1122 94),Z2366,Z3359,Z4105⟩,⟨(R u94 (R Z1551 u90 90) 94),Z2595,Z3778,(R u94 (R Z1551 u90 90) 94)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1906 37),Z2830,(R Z3951 u12 12)⟩,⟨Z790,Z2224,(R u94 Z3200 94),(R Z4043 u27 27)⟩,⟨Z1177,Z2394,Z3550,Z4123⟩,⟨Z1590,(R u60 Z2652 60),Z3829,Z1590⟩⟩,⟨⟨Z523,(R u101 (R u71 Z1997 71) 101),Z2881,Z3971⟩,⟨(R u82 Z891 82),Z2262,(R u60 Z3265 60),Z4061⟩,⟨Z1225,Z2458,Z3651,Z4142⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z2694 u124 124),Z3875,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1728,(R u101 Z2729 101),Z3880⟩,⟨(R u74 Z573 74),Z2025,Z2888,Z3976⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R Z2273 u124 124),Z3272,(R Z4067 u32 32)⟩,⟨Z1231,Z2465,Z3668,Z4148⟩⟩,⟨⟨Z184,Z1818,Z2772,Z3914⟩,⟨(R u94 (R u74 Z690 74) 94),Z2060,(R u57 Z2927 57),(R Z3994 u20 20)⟩,⟨(R u82 Z1009 82),Z2342,(R Z3313 u124 124),Z4089⟩,⟨(R u94 Z1528 94),(R u57 Z2503 57),Z3733,(R u94 Z1528 94)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 (R Z1888 u5 5) 37),Z2801,(R Z3939 u12 12)⟩,⟨(R u71 Z745 71),Z2170,(R u57 Z3117 57),Z4015⟩,⟨(R u7 Z1145 7),Z2371,Z3388,Z4110⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z2616 u59 59),Z3787,(R (R Z1574 u27 27) u32 32)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u101 Z1934 101),Z2837,(R Z3956 u12 12)⟩,⟨Z797,(R u60 Z2231 60),Z3226,(R Z4049 u27 27)⟩,⟨(R (R Z1207 u20 20) u32 32),Z2409,Z3569,Z4130⟩,⟨Z1603,(R u60 Z2661 60),Z3858,Z1603⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1752,Z2754,Z3884⟩,⟨Z579,Z2031,Z2898,(R (R Z3982 u20 20) u27 27)⟩,⟨Z948,(R u101 Z2304 101),(R u60 Z3281 60),(R Z4071 u32 32)⟩,⟨(R (R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30) u58 58),Z2475,Z3699,Z4153⟩⟩,⟨⟨(R Z188 u66 66),Z1843,Z2781,Z3920⟩,⟨(R u94 Z698 94),(R u57 Z2076 57),(R u123 (R u121 Z3037 121) 123),(R Z4000 u27 27)⟩,⟨Z1076,Z2346,Z3324,Z4094⟩,⟨(R u94 Z1535 94),(R (R Z2565 u18 18) u58 58),Z3757,(R u94 Z1535 94)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1892 101),Z2806,(R Z3944 u12 12)⟩,⟨Z754,(R Z2191 u59 59),Z3158,(R Z4036 u27 27)⟩,⟨(R u71 Z1158 71),Z2380,Z3469,Z4116⟩,⟨Z1582,(R u123 Z2637 123),Z3821,Z1582⟩⟩,⟨⟨(R u74 Z479 74),(R u101 Z1939 101),Z2853,(R Z3963 u27 27)⟩,⟨Z802,(R u60 Z2240 60),(R Z3234 u59 59),Z4054⟩,⟨Z1215,Z2415,Z3610,Z4134⟩,⟨Z1641,Z2679,Z3862,Z1641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1763 u66 66),Z2760,Z3898⟩,⟨Z602,Z2052,Z2908,(R Z3986 u20 20)⟩,⟨Z961,Z2329,Z3298,(R Z4075 u32 32)⟩,⟨(R u123 Z1387 123),Z2483,Z3710,Z4158⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1861,Z2790,Z3925⟩,⟨(R u7 Z719 7),(R Z2138 u58 58),(R u123 (R u121 Z3041 121) 123),Z4006⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2358,Z3335,Z4102⟩,⟨(R u94 Z1542 94),(R u82 Z2586 82),Z3763,(R u94 Z1542 94)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1899 101),Z2813,(R Z3948 u12 12)⟩,⟨(R (R Z779 u12 12) u32 32),(R u123 Z2213 123),(R (R Z3183 u30 30) u58 58),(R Z4040 u27 27)⟩,⟨(R u71 Z1172 71),Z2385,Z3505,Z4120⟩,⟨Z1586,Z2648,Z3826,Z1586⟩⟩,⟨⟨Z493,(R u37 (R u7 Z1973 7) 37),Z2859,Z3968⟩,⟨(R u1 Z823 1),Z2256,Z3257,Z4058⟩,⟨Z1221,Z2434,Z3644,Z4139⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2686,Z3868,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1788,Z2767,(R Z3906 u27 27)⟩,⟨(R Z646 u69 69),Z2056,(R u57 Z2923 57),(R Z3990 u20 20)⟩,⟨(R u82 Z999 82),Z2335,Z3305,Z4080⟩,⟨(R Z1470 u30 30),Z2487,Z3716,Z4164⟩⟩,⟨⟨(R u71 Z319 71),Z1868,Z2794,Z3930⟩,⟨(R u7 Z725 7),(R u74 Z2156 74),(R u57 Z3110 57),Z4010⟩,⟨Z1129,Z2367,Z3382,Z4106⟩,⟨(R u94 (R Z1552 u90 90) 94),Z2597,Z3780,(R u94 (R Z1552 u90 90) 94)⟩⟩,⟨⟨Z386,(R u37 Z1907 37),Z2832,(R Z3952 u12 12)⟩,⟨Z791,Z2225,(R u94 Z3204 94),(R Z4044 u27 27)⟩,⟨Z1182,Z2401,Z3563,Z4124⟩,⟨Z1591,Z2653,Z3830,Z1591⟩⟩,⟨⟨Z525,(R u101 (R u71 Z1999 71) 101),Z2883,Z3972⟩,⟨(R u82 Z894 82),Z2264,Z3266,Z4063⟩,⟨Z1226,Z2460,Z3658,Z4143⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z2697 u124 124),Z3876,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1729,(R u101 Z2736 101),Z3881⟩,⟨(R u74 Z574 74),Z2026,Z2889,Z3978⟩,⟨Z917,Z2276,(R u60 Z3275 60),(R Z4068 u32 32)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2472,Z3670,Z4149⟩⟩,⟨⟨Z185,Z1819,Z2773,Z3915⟩,⟨(R u94 (R u74 Z695 74) 94),Z2061,(R u57 Z2928 57),(R Z3995 u20 20)⟩,⟨(R Z1021 u92 92),Z2343,Z3319,Z4090⟩,⟨(R u94 Z1529 94),Z2541,Z3752,(R u94 Z1529 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1889 101),Z2802,(R (R Z3940 u12 12) u20 20)⟩,⟨(R u71 Z746 71),Z2171,(R u57 Z3118 57),Z4016⟩,⟨(R u7 Z1146 7),Z2372,Z3390,Z4112⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z2618 u59 59),Z3789,(R (R Z1578 u27 27) u32 32)⟩⟩,⟨⟨(R u74 Z467 74),(R u101 Z1936 101),Z2839,(R Z3958 u12 12)⟩,⟨Z799,Z2234,Z3231,(R Z4050 u32 32)⟩,⟨Z1209,Z2411,Z3570,Z4131⟩,⟨(R u94 Z1634 94),(R u60 Z2664 60),Z3859,(R u94 Z1634 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1755,Z2755,Z3886⟩,⟨(R u74 Z585 74),Z2033,Z2901,(R Z3983 u20 20)⟩,⟨Z950,(R u101 Z2311 101),Z3292,(R Z4072 u32 32)⟩,⟨Z1384,Z2476,Z3701,Z4154⟩⟩,⟨⟨(R Z189 u66 66),Z1851,Z2783,Z3921⟩,⟨(R u7 Z710 7),(R u57 Z2080 57),(R u123 (R u121 Z3038 121) 123),Z4001⟩,⟨(R (R Z1098 u18 18) u30 30),Z2348,Z3328,Z4096⟩,⟨(R u94 Z1536 94),(R (R Z2566 u18 18) u58 58),Z3759,(R u94 Z1536 94)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1895 101),Z2807,(R (R Z3945 u12 12) u32 32)⟩,⟨Z758,(R Z2193 u59 59),(R Z3179 u58 58),(R Z4037 u27 27)⟩,⟨(R u71 Z1163 71),Z2381,Z3498,Z4117⟩,⟨Z1583,Z2639,Z3823,Z1583⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u101 Z1940 101),Z2855,Z3964⟩,⟨Z803,Z2250,(R Z3236 u59 59),Z4055⟩,⟨Z1217,Z2418,Z3613,Z4135⟩,⟨(R u94 Z1647 94),Z2680,Z3863,(R u94 Z1647 94)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1765,Z2762,(R Z3899 u20 20)⟩,⟨Z605,Z2053,Z2909,(R Z3987 u20 20)⟩,⟨Z966,Z2330,Z3299,(R Z4077 u32 32)⟩,⟨(R (R Z1388 u89 89) u92 92),Z2484,Z3712,Z4160⟩⟩,⟨⟨(R u7 Z306 7),Z1865,Z2791,Z3926⟩,⟨(R u7 Z720 7),(R (R Z2140 u10 10) u58 58),(R u60 (R u28 Z3072 28) 60),Z4007⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2359,Z3337,Z4103⟩,⟨(R u94 Z1546 94),(R (R Z2588 u113 113) u122 122),Z3775,(R u94 Z1546 94)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1901 101),Z2815,(R Z3949 u12 12)⟩,⟨Z785,(R Z2218 u105 105),(R (R Z3184 u30 30) u58 58),(R Z4041 u27 27)⟩,⟨(R u71 Z1174 71),Z2388,Z3534,Z4121⟩,⟨Z1588,(R u60 Z2649 60),Z3827,Z1588⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R u37 (R u7 Z1974 7) 37),Z2867,Z3969⟩,⟨(R u82 (R u65 Z840 65) 82),Z2258,(R Z3261 u125 125),Z4059⟩,⟨Z1223,Z2435,Z3645,Z4140⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2689,Z3873,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1799,Z2768,Z3908⟩,⟨(R Z647 u69 69),Z2057,(R u57 Z2924 57),(R Z3991 u20 20)⟩,⟨(R u82 Z1000 82),Z2339,Z3306,Z4083⟩,⟨(R Z1472 u30 30),(R u57 Z2490 57),Z3718,Z4167⟩⟩,⟨⟨(R u71 Z320 71),Z1869,Z2795,Z3932⟩,⟨(R u71 Z739 71),(R u74 Z2158 74),(R u57 Z3111 57),Z4011⟩,⟨(R u7 Z1135 7),Z2368,Z3384,Z4107⟩,⟨Z1553,Z2600,Z3782,Z1553⟩⟩,⟨⟨Z387,(R u37 Z1913 37),Z2833,(R Z3953 u12 12)⟩,⟨Z794,(R u60 Z2226 60),(R (R Z3205 u122 122) u125 125),(R Z4045 u27 27)⟩,⟨Z1186,Z2404,Z3564,Z4125⟩,⟨Z1592,(R u60 Z2655 60),Z3833,Z1592⟩⟩,⟨⟨Z526,(R u101 (R u71 Z2000 71) 101),Z2884,Z3973⟩,⟨(R u82 Z897 82),Z2267,Z3267,Z4064⟩,⟨Z1227,Z2461,Z3663,Z4145⟩,⟨Z1712,(R u37 Z2703 37),Z3877,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1737,(R (R Z2748 u113 113) u125 125),Z3882⟩,⟨(R u74 Z576 74),Z2028,Z2896,Z3979⟩,⟨(R (R Z938 u20 20) u27 27),(R u37 Z2278 37),(R u60 Z3276 60),(R Z4069 u32 32)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2473,Z3689,Z4151⟩⟩,⟨⟨Z186,Z1839,Z2776,Z3916⟩,⟨(R u74 Z696 74),(R u57 Z2067 57),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3997 u20 20)⟩,⟨Z1032,Z2344,Z3321,Z4092⟩,⟨(R u94 Z1530 94),(R Z2562 u58 58),Z3754,(R u94 Z1530 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1890 101),Z2804,(R Z3941 u12 12)⟩,⟨(R u71 Z749 71),Z2172,(R u57 Z3123 57),(R Z4034 u27 27)⟩,⟨(R u7 Z1148 7),Z2376,Z3425,Z4113⟩,⟨Z1580,(R Z2619 u59 59),Z3816,Z1580⟩⟩,⟨⟨(R u74 Z470 74),(R u101 Z1937 101),Z2841,(R Z3959 u12 12)⟩,⟨Z800,(R u60 Z2235 60),(R Z3232 u59 59),Z4052⟩,⟨Z1212,Z2412,Z3589,Z4132⟩,⟨(R u94 Z1635 94),Z2674,Z3860,(R u94 Z1635 94)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z1760 u66 66),Z2757,(R Z3895 u12 12)⟩,⟨(R u74 Z587 74),Z2034,Z2906,(R (R Z3984 u20 20) u32 32)⟩,⟨Z952,(R u101 Z2317 101),Z3293,(R Z4073 u32 32)⟩,⟨(R u123 Z1385 123),Z2479,Z3707,Z4156⟩⟩,⟨⟨(R Z190 u66 66),Z1856,Z2784,Z3922⟩,⟨(R u7 Z713 7),Z2086,(R u123 (R u121 Z3039 121) 123),(R Z4002 u32 32)⟩,⟨(R u94 Z1104 94),Z2349,Z3331,Z4100⟩,⟨(R u94 Z1540 94),(R (R Z2567 u18 18) u58 58),Z3760,(R u94 Z1540 94)⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1896 101),Z2808,(R Z3946 u12 12)⟩,⟨Z762,(R Z2194 u59 59),(R (R Z3180 u30 30) u58 58),(R Z4038 u27 27)⟩,⟨(R u71 Z1165 71),Z2382,Z3500,Z4118⟩,⟨Z1584,(R Z2643 u113 113),Z3824,Z1584⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u37 (R u7 Z1962 7) 37),Z2857,(R Z3965 u32 32)⟩,⟨Z804,Z2251,(R Z3237 u59 59),Z4056⟩,⟨Z1219,Z2429,Z3620,Z4136⟩,⟨(R Z1657 u92 92),Z2683,Z3864,(R Z1657 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1773,Z2764,(R Z3900 u20 20)⟩,⟨Z609,Z2054,Z2910,(R Z3988 u20 20)⟩,⟨Z969,Z2332,Z3300,(R Z4078 u32 32)⟩,⟨Z1447,Z2485,Z3713,Z4161⟩⟩,⟨⟨(R u7 Z316 7),Z1866,Z2792,Z3928⟩,⟨(R u7 Z722 7),(R (R Z2141 u10 10) u58 58),(R u60 (R (R Z3073 u58 58) u59 59) 60),Z4008⟩,⟨(R u82 Z1121 82),Z2361,Z3339,Z4104⟩,⟨(R u94 (R Z1547 u90 90) 94),Z2594,Z3776,(R u94 (R Z1547 u90 90) 94)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 (R Z1904 u69 69) 101),Z2829,(R Z3950 u12 12)⟩,⟨Z788,Z2223,(R u94 Z3199 94),(R Z4042 u27 27)⟩,⟨(R u71 Z1175 71),Z2392,Z3545,Z4122⟩,⟨Z1589,Z2650,Z3828,Z1589⟩⟩,⟨⟨Z522,(R u101 (R u71 Z1988 71) 101),Z2880,Z3970⟩,⟨(R u82 (R u65 Z843 65) 82),Z2260,Z3264,Z4060⟩,⟨Z1224,Z2456,Z3649,Z4141⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2692,Z3874,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1814,Z2769,(R Z3909 u32 32)⟩,⟨Z652,Z2058,(R u57 Z2925 57),(R Z3992 u20 20)⟩,⟨Z1002,Z2340,Z3310,Z4086⟩,⟨(R u94 Z1475 94),(R u57 Z2493 57),Z3719,(R u94 Z1475 94)⟩⟩,⟨⟨(R u71 Z321 71),Z1870,Z2796,Z3936⟩,⟨(R u71 Z740 71),(R u74 Z2161 74),(R u57 Z3112 57),Z4012⟩,⟨(R u7 Z1137 7),Z2369,Z3385,Z4108⟩,⟨Z1568,Z2606,Z3784,Z1568⟩⟩,⟨⟨(R u1 Z401 1),(R u101 Z1932 101),Z2834,(R Z3954 u12 12)⟩,⟨Z795,Z2228,Z3211,(R Z4046 u27 27)⟩,⟨Z1198,Z2406,Z3566,Z4128⟩,⟨Z1594,(R u60 Z2658 60),Z3835,Z1594⟩⟩,⟨⟨Z529,Z2011,Z2885,Z3974⟩,⟨(R u82 Z903 82),(R Z2270 u124 124),(R u60 Z3269 60),(R Z4065 u32 32)⟩,⟨Z1228,Z2462,Z3665,Z4146⟩,⟨Z1724,(R u37 Z2712 37),Z3878,Z1724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477524 ok2477524)
