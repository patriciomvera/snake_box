import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2206298 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69823350956091) (lf 132507057823917) (lf 17046683655)) (node (lf 46730922074117) (lf 1794253) (lf 14093884496544902529118) (lf 131952938975276)) (node (lf 35736342732817) (lf 15101272279) (lf 3457325) (lf 116561655005256)) (node (lf 7449468971) (lf 129757943210148) (lf 3539303) (lf 7449468971))) (node (node (lf 73735) (lf 96716463925156082222497824) (lf 62129856913457) (lf 125354526933016)) (node (lf 47832447000599) (lf 778319) (lf 1843393) (lf 16912449590)) (node (lf 55528088969221) (lf 6376087579) (lf 3473729) (lf 16107044943)) (node (lf 62125695672337) (lf 57731273498697) (lf 3539315) (lf 62125695672337))) (node (node (lf 110511187370117) (lf 55531042086981) (lf 1007699) (lf 126454307012636)) (node (lf 84628054252200188107210772) (lf 5839151123) (lf 3244303) (lf 12885450816)) (node (lf 56628540153895) (lf 123709890928797) (lf 3490125) (lf 131955757547606)) (node (lf 93696104730989123407757334) (lf 16175145189) (lf 3473791) (lf 93696104730989123407757334))) (node (node (lf 3288604689) (lf 7896134315035445444742) (lf 8389615707) (lf 125355600674856)) (node (lf 8117414157133615890572) (lf 103367511405016791359471638) (lf 3391773) (lf 14228676692)) (node (lf 1044931881915957412) (lf 15101304993) (lf 3277151) (lf 139654083887216)) (node (lf 68723570860061) (lf 62129722712165) (lf 13422878792) (lf 68723570860061)))) (node (node (node (lf 1089541) (lf 69823350956063) (lf 69826572574827) (lf 94568200896536)) (node (lf 10268876933) (lf 6241787981) (lf 14093884494345342271550) (lf 12885426230)) (node (lf 8265006124671624773776) (lf 15101272277) (lf 3408183) (lf 126457259802696)) (node (lf 11745452199) (lf 108203214782563847118798918) (lf 3342703) (lf 11745452199))) (node (node (lf 1122439) (lf 11806208975238511067168) (lf 13577312605488510795824) (lf 139648178307096)) (node (lf 118208171548823) (lf 1827023) (lf 3227907) (lf 1597498)) (node (lf 95119098552453) (lf 1810525) (lf 3211591) (lf 17046683727)) (node (lf 62126769446929) (lf 57731273269289) (lf 3219847) (lf 62126769446929))) (node (node (lf 7379382255801213173892) (lf 125908377215173) (lf 8389566549) (lf 94569274638376)) (node (lf 972865490711117960) (lf 102762089264516544363790356) (lf 3490067) (lf 13893107776)) (node (lf 88859811084653856798556166) (lf 9298167940976811278492) (lf 3391829) (lf 15436873830)) (node (lf 31339772715033) (lf 16175145161) (lf 10201653272) (lf 31339772715033))) (node (node (lf 14026940553) (lf 44535120453641) (lf 2072701) (lf 139649252048936)) (node (lf 2080595991) (lf 118761685827734) (lf 3309861) (lf 1835203)) (node (lf 1044931881915941000) (lf 6778806307) (lf 3514795) (lf 1044931881915941000)) (node (lf 68723570745373) (lf 68726792478765) (lf 14362001415) (lf 68723570745373)))) (node (node (node (lf 10000343173) (lf 69823216705583) (lf 69826572574767) (lf 10201096216)) (node (lf 14295474325) (lf 7315628109) (lf 2089201) (lf 647222)) (node (lf 6644129827) (lf 14564368537) (lf 3522871) (lf 14227767375)) (node (lf 62125695688749) (lf 128108608413863) (lf 3457393) (lf 62125695688749))) (node (node (lf 1122313) (lf 581699) (lf 974965) (lf 10469457948)) (node (lf 18143619768341) (lf 62127843418129) (lf 3326211) (lf 14227767354)) (node (lf 125905424130181) (lf 51132995575837) (lf 3424585) (lf 125358553464916)) (node (lf 132503030833321) (lf 62129453998121) (lf 3441021) (lf 132503030833321))) (node (node (lf 9961593105864873607174) (lf 7822338331541218279556) (lf 8523800631) (lf 11274838056)) (node (lf 10404368998033204142098) (lf 102762974726248130400518164) (lf 3375385) (lf 125357211287616)) (node (lf 26940786663461) (lf 69825364418591) (lf 3408215) (lf 126459138850916)) (node (lf 11585104751533025091610) (lf 1925227) (lf 11543830572) (lf 11585104751533025091610))) (node (node (lf 1812127763) (lf 114912455614661) (lf 14020088513050138345532) (lf 13087637548)) (node (lf 6375858207) (lf 48934106603593) (lf 3408169) (lf 15436636262)) (node (lf 10994736874783114616866) (lf 59930162274341) (lf 3457381) (lf 10994736874783114616866)) (node (lf 12684992669) (lf 68727060930637) (lf 15301640199) (lf 12684992669)))) (node (node (node (lf 13221601413) (lf 105565935485086) (lf 132507192090855) (lf 13892780056)) (node (lf 30238247673875) (lf 15906480325) (lf 2072801) (lf 1835062)) (node (lf 55528088969251) (lf 6376104027) (lf 3350935) (lf 15301640271)) (node (lf 35737416605737) (lf 1071984270166769830) (lf 3391859) (lf 35737416605737))) (node (node (lf 40133852274697) (lf 1630403) (lf 1007735) (lf 116558702215196)) (node (lf 18143619751945) (lf 5839167571) (lf 3547567) (lf 15435874362)) (node (lf 1368103) (lf 139103053766869) (lf 3244363) (lf 139652204838996)) (node (lf 11437260579666835849238) (lf 128108608659625) (lf 3359103) (lf 11437260579666835849238))) (node (node (lf 927837191354318982) (lf 98530627489893313900199942) (lf 1908953) (lf 13892911144)) (node (lf 51129237069845) (lf 990910679573102740) (lf 3195163) (lf 139650862661696)) (node (lf 89464347826474012186542088) (lf 9371954918371161129118) (lf 3539287) (lf 131956831289446)) (node (lf 35738222026781) (lf 7449960491) (lf 1105978) (lf 35738222026781))) (node (node (lf 46730922074131) (lf 7969930299079227113608) (lf 16980353213) (lf 117659287601196)) (node (lf 1318945) (lf 123709622509781) (lf 3195179) (lf 16913031292)) (node (lf 90673421238059478307602444) (lf 107598678058756990325784612) (lf 3408231) (lf 90673421238059478307602444)) (node (lf 1135012671898615964) (lf 59930162339885) (lf 16107044871) (lf 1135012671898615964))))) (node (node (node (node (lf 1106053) (lf 35738356211759) (lf 139104127590573) (lf 17046757502)) (node (lf 46731190509573) (lf 1925325) (lf 14093884496544902529086) (lf 138550008840236)) (node (lf 35736342700049) (lf 14564384969) (lf 3522861) (lf 117661166649416)) (node (lf 4228243495) (lf 127558718357668) (lf 3309933) (lf 4228243495))) (node (node (lf 188423) (lf 11806208975238779568176) (lf 62129856716849) (lf 126454038577176)) (node (lf 47832446984211) (lf 909391) (lf 1144052859925168320) (lf 17046683702)) (node (lf 55528357404677) (lf 8255135771) (lf 3522881) (lf 16107823216)) (node (lf 35737416572945) (lf 57731273498665) (lf 3252619) (lf 35737416572945))) (node (node (lf 110512261111941) (lf 46734412128261) (lf 811091) (lf 131951865233436)) (node (lf 84628054252200188107210760) (lf 1744981) (lf 3260687) (lf 13087801408)) (node (lf 56628540137507) (lf 121510330736797) (lf 3178833) (lf 138552827412566)) (node (lf 11437512784544503480342) (lf 15638241481) (lf 3506559) (lf 11437512784544503480342))) (node (node (lf 5436088337) (lf 8486430125394151096454) (lf 8389615675) (lf 126455112319016)) (node (lf 2214846491) (lf 103367511432038939215052822) (lf 3178785) (lf 14362001475)) (node (lf 8560081976655523119240) (lf 8302034753247350751392) (lf 3293535) (lf 139654889193596)) (node (lf 35738221912093) (lf 68727060930667) (lf 1695879) (lf 35738221912093)))) (node (node (node (lf 4630618117) (lf 34638576148527) (lf 62129856929839) (lf 10200989720)) (node (lf 117108257235077) (lf 5436448781) (lf 115457101795695841518534718) (lf 548918)) (node (lf 2617548835) (lf 123709622493337) (lf 3424567) (lf 131954818023496)) (node (lf 16040452263) (lf 108203214782563847118798886) (lf 3375473) (lf 16040452263))) (node (node (lf 1237127) (lf 11806208974138999439392) (lf 13577312605488242360368) (lf 92369446043676)) (node (lf 86871620378758) (lf 1958095) (lf 3252619) (lf 13422362682)) (node (lf 125905692598437) (lf 68725718605909) (lf 3227975) (lf 17047347326)) (node (lf 91882494582086001678942224) (lf 62129454227529) (lf 3375485) (lf 91882494582086001678942224))) (node (node (lf 24740957888517) (lf 117111478853765) (lf 7852564565) (lf 11274731560)) (node (lf 32437673631771) (lf 102762974726248130400632852) (lf 3522835) (lf 116561118134336)) (node (lf 95668787273862) (lf 1826911) (lf 3424597) (lf 16107962480)) (node (lf 35737953443865) (lf 16175145129) (lf 11274616839) (lf 35737953443865))) (node (node (lf 11879587985) (lf 44535120437257) (lf 14020088513050675347548) (lf 11543167020)) (node (lf 4228112411) (lf 999917878962077846) (lf 3227943) (lf 15301640259)) (node (lf 32438747504683) (lf 6913024035) (lf 3375461) (lf 32438747504683)) (node (lf 12953559213) (lf 68727060930661) (lf 14362402902) (lf 12953559213)))) (node (node (node (lf 11074084997) (lf 69823216705567) (lf 69826438324327) (lf 13087473688)) (node (lf 14295408773) (lf 100344827939109294114897932) (lf 2089185) (lf 1695798)) (node (lf 10699552938607316860963) (lf 15101272265) (lf 3359035) (lf 14362001487)) (node (lf 35737416622121) (lf 130857454854342) (lf 3482023) (lf 35737416622121))) (node (node (lf 22541666164741) (lf 680003) (lf 1007733) (lf 105563585773596)) (node (lf 18143619768329) (lf 62127843385361) (lf 3350935) (lf 14362001466)) (node (lf 11611185285) (lf 68725718556701) (lf 3457353) (lf 126458065109076)) (node (lf 1351829) (lf 132506789404901) (lf 3473789) (lf 1351829))) (node (node (lf 1433745) (lf 8412634141899923931268) (lf 7986798679) (lf 13087604776)) (node (lf 10404369013426501156891) (lf 120960776315076) (lf 3408153) (lf 126456722931776)) (node (lf 22542605918217) (lf 12913148743045081579550) (lf 3424599) (lf 131956697071716)) (node (lf 11585104751532957843482) (lf 7449976939) (lf 442375) (lf 11585104751532957843482))) (node (node (lf 10109185061857406386195) (lf 119310502125765) (lf 114852565098911132447113276) (lf 109962706092076)) (node (lf 10805829787) (lf 48934106603545) (lf 3424553) (lf 16107044931)) (node (lf 1417261) (lf 107598678076773038304280644) (lf 3506533) (lf 1417261)) (node (lf 16980091053) (lf 68727060930605) (lf 15301927012) (lf 16980091053)))) (node (node (node (lf 11074183301) (lf 1581121) (lf 9372026984762365821102) (lf 116558433779736)) (node (lf 47830433718291) (lf 13758931085) (lf 2072769) (lf 15301640246)) (node (lf 55528357404707) (lf 6241869907) (lf 3375425) (lf 15302516836)) (node (lf 62125695672361) (lf 130857387475110) (lf 3424627) (lf 62125695672361))) (node (node (lf 40134926082057) (lf 1613893) (lf 974947) (lf 117658213859356)) (node (lf 48930482233353) (lf 6107603027) (lf 3178765) (lf 16107044922)) (node (lf 30239321546787) (lf 121510733455517) (lf 3260747) (lf 15034138710)) (node (lf 11437512784544570728486) (lf 16175145191) (lf 3383707) (lf 11437512784544570728486))) (node (node (lf 5435957261) (lf 98531217785703672605851654) (lf 1900760) (lf 116559507521576)) (node (lf 85837127663781805736230924) (lf 1761367) (lf 3244315) (lf 13422362691)) (node (lf 89464347826477860678582280) (lf 15101321437) (lf 3359067) (lf 138553901154406)) (node (lf 68723839311931) (lf 7181459499) (lf 12885426183) (lf 68723839311931))) (node (node (lf 46731190509587) (lf 8560262138234951729288) (lf 2089087) (lf 15033794604)) (node (lf 35736342749213) (lf 119311441764553) (lf 3309867) (lf 17046683715)) (node (lf 130304812916909) (lf 107598678076771388835266596) (lf 3424615) (lf 130304812916909)) (node (lf 1564735) (lf 68726792233005) (lf 16107233392) (lf 1564735))))) (node (node (node (node (lf 1597573) (lf 69823350956087) (lf 9298240007368015970476) (lf 85772107743256)) (node (lf 10537345173) (lf 1053962173398220994) (lf 14093884496544902398014) (lf 139649520484396)) (node (lf 10625473221738958618640) (lf 14564384921) (lf 3178801) (lf 15034024008)) (node (lf 11879702699) (lf 1892455) (lf 3211631) (lf 11879702699))) (node (node (lf 319495) (lf 11806208975238779568160) (lf 13577312605488510992464) (lf 131951596797976)) (node (lf 47832447049751) (lf 1712335) (lf 3187075) (lf 12885426234)) (node (lf 10773096719422698307588) (lf 104576584825608357357961242) (lf 3547567) (lf 16912449615)) (node (lf 62126769446953) (lf 62129454243913) (lf 3449251) (lf 62126769446953))) (node (node (lf 110512261243017) (lf 55531042021381) (lf 13651140118578578866258) (lf 138548935098396)) (node (lf 84628054252200188107194376) (lf 51132995510293) (lf 3293455) (lf 109964048269376)) (node (lf 56628540203047) (lf 139103053717661) (lf 3244369) (lf 139652339056726)) (node (lf 35737953558569) (lf 15638241449) (lf 3539327) (lf 35737953558569))) (node (node (lf 5436219409) (lf 8486466157489704943750) (lf 8523833403) (lf 131952670539816)) (node (lf 4228128799) (lf 122060287959238) (lf 3391779) (lf 14362894422)) (node (lf 1044928033423917192) (lf 6913040483) (lf 3318163) (lf 1044928033423917192)) (node (lf 68723839311917) (lf 68726792478821) (lf 14227767303) (lf 68723839311917)))) (node (node (node (lf 2483200005) (lf 34638576148511) (lf 69826572574823) (lf 10201022488)) (node (lf 14295441557) (lf 6241755205) (lf 140203706269886) (lf 1597494)) (node (lf 2885984291) (lf 14564368585) (lf 3473719) (lf 138551887888456)) (node (lf 1450033) (lf 108203214755541699262988326) (lf 3408241) (lf 1450033))) (node (node (lf 1368199) (lf 12953559201) (lf 13577312604388730732592) (lf 94568469331996)) (node (lf 117658348609670) (lf 1712209) (lf 3285391) (lf 647226)) (node (lf 11342749829) (lf 68725718605853) (lf 3342663) (lf 117661971955796)) (node (lf 106114751766697) (lf 62129454227497) (lf 3391869) (lf 106114751766697))) (node (node (lf 9887797112474236461060) (lf 125907840311429) (lf 8523800679) (lf 11274764328)) (node (lf 32437539397651) (lf 102762974708232082422267924) (lf 3211543) (lf 117660629778496)) (node (lf 126455515504774) (lf 69825364451415) (lf 3490133) (lf 16913268860)) (node (lf 11584834534455803985946) (lf 15638012073) (lf 11275395112) (lf 11584834534455803985946))) (node (node (lf 14027202705) (lf 99135754527523827993837576) (lf 14020088513050675347516) (lf 11543199788)) (node (lf 6375596059) (lf 122060220711062) (lf 3309863) (lf 15302418532)) (node (lf 32438613270563) (lf 1876069) (lf 3391845) (lf 32438613270563)) (node (lf 12953559197) (lf 62129722662989) (lf 1835015) (lf 12953559197)))) (node (node (node (lf 13221568645) (lf 69823216672815) (lf 69826438291503) (lf 109961363914776)) (node (lf 954848893111279748) (lf 14027432133) (lf 2089153) (lf 14227767350)) (node (lf 1351717) (lf 15101272217) (lf 3391803) (lf 1835087)) (node (lf 62125695688745) (lf 130857454854310) (lf 3539313) (lf 62125695688745))) (node (node (lf 40133852209157) (lf 811075) (lf 958563) (lf 10469531676)) (node (lf 48930482233367) (lf 12396576851988690042896) (lf 3482023) (lf 1835066)) (node (lf 15369347237) (lf 68725718491165) (lf 3490121) (lf 131955623329876)) (node (lf 12617810068) (lf 15638257893) (lf 3506557) (lf 12617810068))) (node (node (lf 1695903) (lf 1630279) (lf 7986798647) (lf 109962437656616)) (node (lf 1286173) (lf 120960776315028) (lf 3424537) (lf 131954281152576)) (node (lf 89462576903014139050622984) (lf 12913288357382577569822) (lf 3473751) (lf 138553766936676)) (node (lf 1548349) (lf 7315742763) (lf 1105974) (lf 1548349))) (node (node (lf 1220629) (lf 128106595131529) (lf 14020088509751603462204) (lf 11543371820)) (node (lf 10805829783) (lf 48934106505241) (lf 3457321) (lf 16107724912)) (node (lf 59926672416811) (lf 107598678076773038304280612) (lf 3539301) (lf 59926672416811)) (node (lf 16980091037) (lf 68726792429645) (lf 15435874311) (lf 16980091037)))) (node (node (node (lf 13221666949) (lf 35738356228145) (lf 1974385) (lf 117657945423896)) (node (lf 30238650343447) (lf 663631) (lf 1974497) (lf 15435874358)) (node (lf 24741763391493) (lf 6241869851) (lf 3408193) (lf 15435874383)) (node (lf 35737416605713) (lf 1908841) (lf 3473779) (lf 35737416605713))) (node (node (lf 92918464454789) (lf 55531042054213) (lf 974931) (lf 15033663516)) (node (lf 84626873552489231146975240) (lf 5704933395) (lf 3162383) (lf 16912449594)) (node (lf 56627600613411) (lf 139103053766813) (lf 3293515) (lf 125358687682646)) (node (lf 11437512784544570728470) (lf 15638257865) (lf 3408255) (lf 11437512784544570728470))) (node (node (lf 2214731785) (lf 98531217821735768159698950) (lf 8523849851) (lf 117659019165736)) (node (lf 121508719763613) (lf 103367511432038939215151174) (lf 3277083) (lf 13423370312)) (node (lf 89464347826477860678565896) (lf 123710025212065) (lf 3277149) (lf 139653412798566)) (node (lf 33539064438813) (lf 16040960235) (lf 12886007872) (lf 33539064438813))) (node (node (lf 15944596496389) (lf 8560262142083443769480) (lf 69827243663455) (lf 125355869110316)) (node (lf 35736342749209) (lf 14564384981) (lf 3326251) (lf 17047249022)) (node (lf 8707709974640019669132) (lf 107598678076773038304034852) (lf 3457383) (lf 8707709974640019669132)) (node (lf 35738356244535) (lf 110016382146554406048989228) (lf 16912449543) (lf 35738356244535))))) (node (node (node (node (lf 13020217476) (lf 69823350956079) (lf 1957999) (lf 92369177608216)) (node (lf 117108525703317) (lf 5436448837) (lf 14093884496544365527102) (lf 475190)) (node (lf 123705863938201) (lf 123709622493385) (lf 3359031) (lf 125357748158536)) (node (lf 11879702695) (lf 61029808365607) (lf 3285391) (lf 11879702695))) (node (node (lf 581639) (lf 11806208975238779502624) (lf 13577312605488510992432) (lf 138548666662936)) (node (lf 84023517438318590189256710) (lf 1695943) (lf 3195139) (lf 548922)) (node (lf 11611218085) (lf 14967087323) (lf 3227973) (lf 16913129596)) (node (lf 62125695639569) (lf 62129454243881) (lf 3187075) (lf 62125695639569))) (node (node (lf 6198790635083801870468) (lf 97926090784102505085681668) (lf 8389566565) (lf 139648446742556)) (node (lf 972861642219094152) (lf 102762974726248130400632900) (lf 3326223) (lf 12885549120)) (node (lf 88858040197222780681601030) (lf 139103053652125) (lf 3375445) (lf 15302656100)) (node (lf 35737953558553) (lf 128108474212521) (lf 10200743943) (lf 35737953558553))) (node (node (lf 11879456905) (lf 1646665) (lf 8255266875) (lf 138549740404776)) (node (lf 6375612447) (lf 122060287959190) (lf 3424547) (lf 1835075)) (node (lf 1044931881915957384) (lf 7181475939) (lf 3342687) (lf 1044931881915957384)) (node (lf 68723839311901) (lf 59930565189677) (lf 14228185172) (lf 68723839311901)))) (node (node (node (lf 4630814725) (lf 69823216705591) (lf 62129856897071) (lf 105563317338136)) (node (lf 10537312389) (lf 5167947789) (lf 2089213) (lf 13422362678)) (node (lf 2886000675) (lf 119311307448473) (lf 3506487) (lf 139651399532616)) (node (lf 35737416622125) (lf 108203214782563847118569510) (lf 3441009) (lf 35737416622125))) (node (node (lf 1630343) (lf 565315) (lf 132507192107185) (lf 10469425180)) (node (lf 1253401) (lf 62127843418185) (lf 3293443) (lf 1695802)) (node (lf 15369314469) (lf 68725718556749) (lf 3375433) (lf 15034122324)) (node (lf 97318390276241) (lf 57731139051561) (lf 3416479) (lf 97318390276241))) (node (node (lf 95118293049477) (lf 125908377182341) (lf 8523800663) (lf 105564391079976)) (node (lf 50031738724379) (lf 102762974726246480931749908) (lf 3227927) (lf 15033958464)) (node (lf 1384489) (lf 52232909938719) (lf 3359063) (lf 17047486590)) (node (lf 11585104751533025091626) (lf 8855486620552901755048) (lf 11543085063) (lf 11585104751533025091626))) (node (node (lf 1812111379) (lf 99135754527527676485861384) (lf 14020088513050675216444) (lf 105564659515436)) (node (lf 6375596055) (lf 1777753) (lf 3375401) (lf 15435874371)) (node (lf 58827831877675) (lf 55531981545509) (lf 3424613) (lf 58827831877675)) (node (lf 16980123837) (lf 62129722662957) (lf 1835143) (lf 16980123837)))) (node (node (node (lf 11074117765) (lf 69823216672799) (lf 110620845065368920025317422) (lf 10201194520)) (node (lf 1237015) (lf 14832738501) (lf 2072817) (lf 14362001462)) (node (lf 24741763391523) (lf 14564270233) (lf 3522875) (lf 1835215)) (node (lf 62126769446959) (lf 127558852591782) (lf 3359091) (lf 62126769446959))) (node (node (lf 22541666230281) (lf 1614019) (lf 958547) (lf 109961632350236)) (node (lf 48929945346057) (lf 8855446076609906966672) (lf 3514795) (lf 15301640250)) (node (lf 15369281669) (lf 12839352759550854397980) (lf 3195211) (lf 138552693194836)) (node (lf 31339772698647) (lf 128108608659657) (lf 3539325) (lf 31339772698647))) (node (node (lf 1695919) (lf 56630687899719) (lf 7986667575) (lf 11274936360)) (node (lf 51129505521691) (lf 118761551593620) (lf 3522841) (lf 138551351017536)) (node (lf 89464347826477860678582308) (lf 140202833862871) (lf 3490135) (lf 139653278580836)) (node (lf 35738222026797) (lf 7449960547) (lf 475143) (lf 35738222026797))) (node (node (lf 15944596496403) (lf 8560262142083443769540) (lf 16980484285) (lf 116559775957036)) (node (lf 14966579351) (lf 48933972287513) (lf 3522857) (lf 16912449603)) (node (lf 24741897609229) (lf 107598382910851810972958756) (lf 3359079) (lf 24741897609229)) (node (lf 139100905906333) (lf 68726792429613) (lf 15436144742) (lf 139100905906333)))) (node (node (node (lf 13221798021) (lf 35738222010417) (lf 62129856946281) (lf 15033630744)) (node (lf 47830836387863) (lf 647239) (lf 1974465) (lf 16107044918)) (node (lf 55528357437477) (lf 6376087635) (lf 3440961) (lf 15436734566)) (node (lf 62126769446957) (lf 62129454243941) (lf 3506547) (lf 62126769446957))) (node (node (lf 92919001325701) (lf 55530236715013) (lf 1007715) (lf 125354795368476)) (node (lf 84628054144109948558278664) (lf 6107619411) (lf 3211535) (lf 17046683706)) (node (lf 30239724216359) (lf 123709890928845) (lf 3342667) (lf 126458199326806)) (node (lf 11437512781245968597014) (lf 15638257833) (lf 3441023) (lf 11437512781245968597014))) (node (node (lf 3288473609) (lf 127008023060679) (lf 8389615723) (lf 15033761832)) (node (lf 8117414155484147122316) (lf 103367511432038939215151126) (lf 3326235) (lf 1695939)) (node (lf 792726454291169416) (lf 15101305041) (lf 3211615) (lf 138554572243056)) (node (lf 68723570860077) (lf 1941613) (lf 13422362631) (lf 68723570860077))) (node (node (lf 46731190542357) (lf 12175328519692063703106) (lf 69826438225983) (lf 126455380754476)) (node (lf 35736342732825) (lf 119311441764505) (lf 3440941) (lf 13422420040)) (node (lf 8707709976289488437388) (lf 129757943210180) (lf 3506535) (lf 8707709976289488437388)) (node (lf 35738356244511) (lf 132507057873069) (lf 16912539772) (lf 35738356244511))))))
set_option maxRecDepth 524288 in
private def p2206298 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc400345918dda001a2bec6fd000d15a632980068acb19c400345638dba001a28cc6df000d08e611c8006846f08dc00344b18a3212c226fc51909bd09fe2b2827e80a3159402840018aca00022adc5650ac513ae2d184ea899f168c267452b8b4614aa292c5a90f7d129e2d484a6897b169c25e40738a4a01ca27bc52509ed140e29285028997169426541138b4a044a298c5a50a6113262d784c8898b16bc26245158b5e1452149c569052513062b484c08aaf15a42ab45358ad214d22a0c5930b2114f62c9857c8a67164c29943258b760c92222c59d0889139e2cf844489cb168422244cb8b361112264c59908890c962ad832485271504149427f8a7a09fa089c4e702251316272811280e7132c03944c1899201ca028c4c500a112f625e8050895f13040284001895e0002258c4b10001211624787ec83070a740c1448988a6122240ac02310291f9e00287e68fe7112c3f947c783b61f1a27fc44709fd13f615184fc9003071440047e183ca1f823b9c1d70ee51fde17988448f83112c3fb440f88aa103a20bc3030f5d0d5622487c0828f00940a34149804a05221a9c2a3082d0ade1508352856b0a841aa4247845e091a12ec02704b9096e013825a84b3009c12c42a5853a0ad2053c023014d094611b8250808f00a40234049805201220a5c2a5056d02b601580ac815700ac055402d805a052a0a6c02d02990d66154835884a708dc129441b8556106a132c23904c9098611c826084c708e41314847881a0d941c548458572028416f44c3898601422cbc25f0d65129e253800082bf00f40af45858a2a16bc2de4537847a09b228bc5250a2d144e2dd851289b716ec2cb44a981a2000425484da89fb09fc20b85370b521612259c17104fe12cc27e484386960b92420c81308dd20fe1a8834d0f39138e2718050907b101c1cd44e3897a169c271483b88ba11ba2c3c1390375130e2c384c290731174242483785720b2a41ac407090520ce15c82e080d70fdc1f987528087010c0354831812e0d2c173482f82620e02293c5a30a4d20b63ae84550d4520ae3a284570d4520a62bb85aa904f0e342bb84ee8a7f14fc13f4825901e1dbc112482388b60f24251482181861fac11547fd86ca0e8c3eb87fd06e9207e0f681b4903b0c5c1e6804504f5206e0e381fd044220663b7880e902f11041654815813a02643b547df83b61f7a3fdc23d0ff5204e3e282ca901b0f2c1e2880d0ec1204623687950859203e0508457037920361f5875690170f141c147ab84ae0e3221bc43700a115c63d585709013111c26bc3eb08d913562d284d4897312e426b44bf897e0142403c257100b0d941c444f58a3e142c3f144b5896a13d22a1c0510a86169c25e48038eda0572279c5a509e520060fe81410fc61e7c0ad476d8eda13ca3ffc1d90ffd14e629c827e8fff03fc11247fd8ada13c23fdc36506e51fe618b845a8fef08f41d5837c8feb0eb4018815c8fe70de422182cc8fe30bdc01d80c487730ee41c047ef823a05722aec1d7044514ee2ae84ad84fe12b429d47ed89321d3a105c13f041606ea3f5c76d09a91fa6239843f06e91f9e3e8813102ca0e041c18299002a09423f2c25f076e0e5a3f1c455028206ea3f0c19f07e61f7a3dcc463041e11443dc846c8fbf118c0fe846d0fbb1ddc11147db804600940df47d986ea10fc23647ad888e1eb23ebc3a30282055a2a7c14107520562252c5bb0a9d060e031815702ba060c02884bd094a138c2a1810500760ad23eac3c500d704c40b2405980d601623e9c249076e0e0a3e8c131049e0e0a3e7c20504451e163c285128f9b141c2d547cb81160b5a244c1bd0376028c0a281430ed50b4622e846c80bf114410282d080bb017c02e8228890f122421c84868f9311940e747c788c607f42378777044d1f162d8854b8b4a152a3e1c451041e06f23e0c2bb06560b3a3dfc53704fd1ef60eb86bc8f77083c36c4345868a0b52259c4b30a7d1ee624287b78f2616aa3dac12b02d1100e09a8403070113862d784e08f67049c0d8c1b102d11ec60fe82208f5f097c17447ad88ba0fdc23647758eea0de2280c1790a0211b23d5c5930b651ea612483828a0316cc2c985008f4f16342b6c5af0ad913fe1fb817909fe0df23d2c2b9059913662d484d88ef31de42b644f98786116a266c4cd0b5213e2370c6e1000d1e8e124837e89ff13fc2b7c5a50add1aa635485d9000d1e8639784930e711dce0fe87728f3f141c277479d80a209fc25f85a90a6d1e6e1a082d48f331ddc11547978622116a3cac5ad0b191e1e3c9858a8b731e1c2dc4511897214423c9c5bb0b7115ee2bd85a50b7d1e4620684268f1f03fc115478d8b7e142e2d2850a8f17126438245538b4a154a3c4c14107151e1e2dd851a8f0b16ec2d54783866611ba2cbc59708891e0622a81be8eff14b4263c0510966131a3bec23b05991006200854d826a0e0225bc4b70a991dee3bb82248ef316bc28e47778a3a16b62d785ac8eeb15ac2bbc5bb0aed1dce22a81c503320504110877183761dbe28d85078b76141a3b6c5a50a3d1dae0008051094e16a425f44ab800212a625584a88ed3164c2b845238972148a2a4c5af0a911d9e000827f0952168c29c450588c611b221bc4bd0b4e1412168c141038a06ea164c2c9086e0b42207c145081e0e2a3b2c19f0445) (ReplayFast.packedGroup 6 0x1e9c2134613876a0e02301c46509b1106e1e1830308b5062e1c983970316106a2ffc25f0fca17ae1c9818b005917861ef8407084d16e62328201044616e426c44fb860613761de845a89b311342068482802f005c26c86f483a705041b2838c80a3014426184fb09ba05c406881d28b7700ec1d8815c89b3005c378449b857a0b2a089c451027e10440dd878d0905005e22080170e6e189c35e849b0d06075c26c86450f5e16ec08944d981aa1364313453787de1f0226cc1fd0aba146c283880f0f261d34249876308a211943e1884d090a026404e84d88937126c39b44a98e860c043a6449b83fa189c220849b0c8a03fc03f87ff0a36147c28384d5101e1f8c3f885e0893707c425485a083ef124c3a64017802e17ac0fb849b0953013c04780e0893712642d141cd875e14da060c00109f605c200bc1cd018207d404780e1002e06d2060c44106460304318866d0d6218343d786dd022503060e680090882126430f848f09320c8c24d862d0cee030442486dc893717fc24784a90c8e126c39c44a983fa126437c851b0a0e1f8c40787930a260c8c22887c30fb6025c04c809d0952126c301872d082e1cca2ffc7af0bfe18e2254c6350951180e191872f0c7a16ec30941cd839a1a34301844103fa126424786f90a36141c3c9874f0cf607f4407845108ca1f0c2428099013a119406a884d09b30c8406884d90abe0ada426c19903ae088c0e885150a39212e28387e28df319ec2aec1990ab91b863c984828be7083c22881c90f861bf40dd40c183fa03fc3ff851b0a3e141c26a80c08bd717ac2f98652899b133405345f38d861b840fe844100fe03fc3ff851b0a3e141c26a880f0fc61fc424d85e18e861d6c38685e10e99126e03f80ff03fa1ffc28f84d50fe2146c283880f0fc6126424787050e761d242f9874e818301fc06280c1006600dc37387150e9e1bf42f141cd839a1be4326864b0c56199c425849b0c9d212e303844103fa1ffc28d8507101e1974180865e8df307342f586f90d0618243358849093619ba424c1c90c5a0bbc1918613062619ea37cc1cd0bd61be4350860b0d0e18bc424849b0d1121260ee807f05de072c0cc80ff0456147c26a80c500761a3c422c3130d311be60e686f90ca51fde189861e8df317ac3d786f88dfb04fc37e47af86460bbc3d78313060618f40cc81c900fe03fc115851f09aa03043dfc0a10e751ebe0cc832303920bbc309863103fa088c28d8507101e18ec180863c8953114423287c903a212140b68321095107360e686f88eff05ac3b546fd8276205237cc6f10deb1b5c250874c8de3126c376c4990d9d1ba60cd842c8b1f13cc2c746e5853e1dfc12e41cd8bd6073435086df89321a620e6c3230882073436f86e18c8a126431e46df888219c436ec6dd0d06126433d46dd8ca616ec361c6bd0d1b126435a45bb833203fc115851f09aa146c289850705ee07f43b9868d05e616ec3a1874d0eb6178624985f30ec516ee17985e100fe1b0c0de81b9017a10e409d8033006e074406680cb0b751b0e04b84990e761ebc3a4468d8f161c32220c1c5038e181a191c4410c5a075c31841cd8646073431686310c0a18ac322819903fa088c28d8507101e1f8c31d8641091e17cc32341cd839a19c633384c58932197a0e6c65300fe03fc089866d03fa1ffc28d851f0a0e135440787e3018219e433f80970f5d044e08981fd040a1af424786be822703fc03f81990456147c26a80c5006e00cc01080c10a3a152428d85130a0e044c37b87250d7a13140e6411380fe03fc0cc822b0a3e135406080c5006e00cc28d850702261a3409d86708d1b1ab43538815027e19c60dd84511089044e07f807f033208ac28f84d5018a00dc01980c10a36144c28385e10ce204ec08b816d037610ec0894671813a02642ddc4990b750c8e191862d0c62181431586370c8a06640eb81fd0076088c28d851f0a0e13cc3f18641092e190c1d8815d022a047c31f83b508cf0e0c1c0829904a10c8e191844183b2078c33643238ce2192432686570b96194432a86070cce07f43ff807f01fe146c28e851f0a26152426a80c1018a00d401c81cd02da1f242478668839b026403f84b1102a05ac0e681cf064610cc220846705960cc429f46718c26194e30186268c2701fc07f861303fa19b43558199007608ac3f580c48c27089428d851d0a3e141c28984d501820314019803b006e1b6c37f86730d56178440a84c58276045c0b681bb08761312301c4990c3d17ae2f587368bff077407f819910361cb4180872e8be71f0c04b84168bd7126439745e7823e05722f1c4510375178609f816b037610e40e745d18cae19443b545bb8dce1c542f6876a8b5f065c1f1879c8b5319841f586648b4f11d4236832d066a117c29c418381ca060a2d2c4570fed001e2fd80068b4717bc2d145a18bfe16822cfc5c90b3d16762ea859c8b3717742cd45998bce1b822c9c5eb0b3116462fb85928afb17cc2c845698c0615f22b2c5cd0ad1158e2e885648a3317842b14239805e08e2132c2a704c90986153826084c70a9c13142858bc6146212ec29f04b9096e14f825a84b30a7c12c425d8462097212dc23104b509661188258800b001414240078dea001a2d1c6e9000d168637c80068b3f184c003459d8d1a001a2cdc6c3000d166637280068b27)) (q (ReplayFast.packedGroup 6 0x124c35286bb0d7e232436186b911fa240435b45d9829e099c2ec82db04c223ec35c88ff0d6e23e435a890188b6128424986a50d7e1a1c0e2868d0d7a117435483bb0d760fac46481a508da1ddc3e748ff876a17aa47ec3b508b50e3e206838e91f723a434686bd0fe61a9446486870d6a1b0c24e86ba8d87071436148f9862a1ad23e5c43f08d512063c985770d72113434686bd08ba103424087cb108520a61ce868d0d7a1aa41df83c50d7220a435b47a38d520b441ef83eb0f461ada104c20704121e7247bc3cd11ed0f8e1f188f88b5f065c2d7879d11f3117c23648f7861a116a47ac41108121e72479c2250fd6030a478c011003605921ccc3bf073123be1f583ab102123b618188d491d70c0422d48e9855a1afa473c2d10ae21fea1c7c4d90af60e3a414c3eb100e20a416848dd91ba1aea402c39f089a10344024847873e211a472c4d909061ebc35c48e3811a093a403c44f081a201a470c3eb0d6d237e46488ca855b124c35a427985a208143bd426984aa00c41ce82ad04d21aac1e183130d6e09e411d83728aff10343ca44bd83ca088a171c57f05c502ae17482e501ee02aa25dc4d9087e0e221bfc61311be0dfa026c4bd09760132297c5770a5d022e04582d7002a031a3e5c6b9073a176412a826307120f0c1b286b68497092c3e548df803e09420a9c3a106ca054a299c3ef084d054e2a885550ada14cc29e837904da054c1c647d783321f5a46cc57509ee16ea361c1a5040a13d43e746a98d521ac422486c28d53236404986a891bb127435a48d991b21ad23b7c7e30ede08a22bfc5570afd236646c86b10892126435e48d991b21adc22386c291b7072c0d285ba91b3176435a8309049f093c16b4803900608aa46bc12f0369093e12782369193076c46448d5879a116a409c44900fe0ccc409889e91a7067c1f982270eee11b2458c2fd05c9217640788b10b490c6e4698667079a1c341e28755047a0efc3ad82f710ba1d7c3a6807f073a128424986d70ec603fc22583650e4a1bdc2fe88d50d7a080431c84650b8a16f429185170a9215b411382cd05920dcc0cb81a906360cc41f081d101961e7246ac1d90d79234e42e875f0e9a0e7425084930dae1d8c469870d077a0f0c3ad8755039603fc0d28365081a1a842268141040a08a41c5853d0a41234e0d280ff039622e426a851f0452081435048d1902a06fa44ec53d0a190f9e16a801d04a501f6019807d01890b061f3889c857f0afc1608766869f0b8417182c1095614e41a784ae813f027c04d876a919f047c0cd83ef0ff91f5e08f87d7119b212c27747998f3211d2215c60d0d7610ac465c7f30d4921e60f686308fe7128435a442b8d6210ac35a479585a21e463ca8426885723240d281cb073a116424986bf08ba1e4435b83b50d721034226842b0a461f3c343442b8b2a17142158481055a1fca3c8c45d073a11241f5887905a21aac2d983bd0a821e4435c48c983aa07940f3866d0c6221cc09986a8918f23041fb88c58ed216cc23648c388da1e5421248a9889201fc19988a9113d23061fb86f48bd717ac1cb48bf847a0ebc45ec37308860b1a45dc1d100e203460e781d107aa034426f853e9173072c03f80ff0fe122de22482bb0656229c23748b587e6066c40848b387860c4c22d48b18aae143a457c1b5026a04dc2b145918c82023c2c847a585e61e923c7c1a50f1d22b60e481cb0d1120de1798836910b152c2b7837d06e6045422181b500ea0b3243cc2f7007611241f5823d08da16c42d985310a9615bc2a0826d04de21d41be889b06e622140138231055e048422182c7059a0cac43c48ab841e1f8c3c68602915316c42a582c8914f16c42a582c6914b1c1412f873a913b0d9c37a41ff83fe227411248a3811e1662450c2bd0991227e23181e10f05227607181d091370d9c1b9420d813a083244cc53906d212aa44bc193040e088a44ac5390a561e741a8825890e721cc0da47f386960d8a2c1c56d0a92091409087f287fb083c241427f87fa09fc2c1489385760b1a448c5f90de61e72447c1a3020608aa446c64303e21a0229dc63d03e219ea19bc53b066d03a607481d0911718f4444c08f0b45221e19783f108d5221614e82a3084921d61b488748be31c6437585f10f39220e44184ab0fdf00cc3f74883822e04ec0ab488183761bf40de487f820612ba43ec0330242057243dc15d0216056a437c86f0729083610681bc8ce3215c33883ed0a4921e603c87668a87150c152487783360694337487582320dd2439c08f0d5121c601b8103018921be09c811502ad102e25384ab097e102c29c486d84021572435c1ef03ea18ca316c29d054610aa165c1f303ea18b2146c52505960a3416645ff876e17fa434c0fd03fe0892433c1a3020608a2429c46501de214a072c0e501ce1212432c2a305421202431c46504221044241467190ae0df41208524802f005c3384861880e0e5241ec5070f2606ec24181391079217e09981b48c7308043014017802e18e4350485d893a1d3242dc31309b92166206844d0901215e1f0836706e9215620483e1084d214e109848490a3055c09c8394909f1e1c213484d84021ffa424c6c5077a1b4a3f2c6cf06021b323edc09b09551ebe20383928f4f081c10484ae8df3054411546f5823e0dd236ec0ff0c7918e600b86de8c6b) (ReplayFast.packedGroup 6 0xcb447d40f5819203d406341ad89d612ba04ec3b30801017e20c839480bb1a1c1e4805d038e232a02ec68d0d7a23a422e847b00be1934343805d077e0f2c1e286b90d761adc3f986a50946232410287b70c61017634686bd11be0ab4018805f0c9a1a3435e85a700ba1a9424f86bb07e60fac33686b7035a1ed202ec5a70d1a1af4474845d08f60ab41e486870d52175c35386ad040a027428d85ab0f9e0174112846f0d6a09c407e8291065612742d786ba813b23a434382050b4e114434686bd08ba0ab4018805f0c9a1aa435386ad0a0e1e4c41c848307a61acc0c687cf0a3a16b42378291063212b42b0809d0272059402f864d0d1a120435e409d8d0e23a422883c90382028404e82b68f470bf422d46b3855a00c402f864d0d1a1af40b48481825e049c24045a78d0e23a4228868d0d7a1174156803100be19341e486a908da16ac28385a7031a059c09c87f30d4a081413c80b30381169e34686bd0d5223a422e846d0b6e148c34387cf11950d8e17e82d4855b1a3435e87f30d4a232435a83630d660ab42d386b0855b0d8c35986b509260ab435f43638d0e1ad434686bd0fe61a9446483630792124c35f82051032088a3b5c507101d1aae1cf85d886c71a3435e88df06c518c634686bd0d52127424986bb0d7e0fac16844818cda0fdc35b436389021acc1b186b50b4f017c32688ed0d561a3435e86a90602116c4828493073a0efc47086b70d7e239c35c45978ae20b42240c8cb11ba0d8c1e482f30d0e028402f864d033e19b42d3812710e618c407f88f286c71ad424982718d6a1a3435e86bf06c6232413843638d621ad415686b30612116c02f864d07960f3435d88290d550ab6184805f0c9a1a3435e86a90942116c24e86a5077e238435d88c9090216ac168427189421a92134c13f02761daa02fc05f119501de22a80a105ea095c03b82e1088606fc44e838c80ef11542ac8511037d017e343826911ba23a403b86b1109e09543fe86ab07921a1c34686bd0d52175c35386ad04e2017c35c825f0d660bcc228845d0392028441981c10ab215442a9813f0a4616b42df8867110e120c41c8409107d09c634384510d1a1af422e80770d62213c3fe86ab0792072435485d70d4e1ab428485070a1616b428d85bf110e219c241883909b2102420886b9107e165a03bc8e90d0e0f2448186b303921a3435e80770ffa1aac427830d055a1ad424e86bb034a203c28485070b5a146c3d1822903ce03e4318834101220d8c13882d892071a1c228868d0d7a117415683c9109e1ff4355830d0392097c35c82e7012e240c46e42ad86960f2442787fd0d560c3434381c90d1a1af448686b904be1acc22b82ad0d7e117435a8485093a0d6c2e286bb05aa148c0d280910f9e079c318490d91d21a1c22a868d0d7a117424288e58b8a144402f484f8d0e0ab435f84510d1a1af422e88e50d660f243fe86ab0606072417282e90696025c242884f0b89239647486870792028422b807703921a3435e845d0d6a127435d89030d7223940e0890b82720e5a472c68d0d7a117403b86870d6a127435d84570a1616fc47249038282240c26c47fd8ffa069446e490985fa02aa3fec7fd07622372481c78d0381234622a80a104ae20ca3fec7fd11b9213e28881bc8ffb0f2401d80770d0e07242d386b509261afc22887fd02b613bc28381ba8ffb1a1c228868d0d7a117409c81410d721ff41ef83eb07e61adc3368827826a184a3fec8610dfb213c241460d82b61e7c0e045a784d21a1a215c0790102129a03bc68700ee09a610288e8817b0cac3ce407784d21ae41dd86bb034a1a3435e83b50d6e0fac1e483bd0d5600ec1ce868703921aa42eb86a70d5a1ff40ad887b10fa183428e851f0a4215242b685ad09aa150421682b30d6a1bf421586b10612205431880ff03ce169c05e8077095510ae34686bd0d760fac1e4803b0d0e072405786a905860bdc45f80c3065203e4215460d879209a435c83bb0d761a1c0d281c90d1a183435e481581221e6a3fec2690d720eec35d81a50d1a1af41e48687039213cc28f860c84d309a446e47698406072428884f702b2056c090811903462342134c3c90d0e07240d2839d028209a4355803b02b613bc283805f11d11836464822284d30694343814108aa0e741e481c90d1a1af435485d70d4e1ab413383c30d6e0fac1b287fd0242046413482030c1a14340df814108aa072404c80a1102a129c01b852902b60964413426987861adc1b2868d0d7a0fac0d28687028211541ce83c903921aa43f185090a1a15b425a82688c1b0f0c35b83650d1a1af41f581a50d0e050422a839d0792072435484b50ed209a629e854102b60e3421682690d69176626c840d109d0f26343868d0d7a176435589030c9a1fcc35282ad0d7e1174102860d073a0f241e183bd0d761adc35c81a509b210341f5884e8c1b18342ec87f90d55241e1de87f892071764355860d11f30f343fc47b78f6e13622ecc60d0bb2193415688f890e707c443948f98d0e1a3435e86a90d7e117422888f9120e242416885ab0fe61e4c35282050906240c22d490991f2116c470c68d11c21af2483c68d11be1af2470c3cb078a238435d4905878a116a481c3bf07961ae420686ba92030efc22d48fb88c211ba2ecc60d0d6a176435983050d0e1a3435e84a1093a))) (q (q (ReplayFast.packedGroup 6 0x25260d28222927706340bf493383ce057a393c08d0622093a0fdc1fb0e2f1c9c24c871683f71c8c4a186c9034a1a4c0e2893b12661c7c46486c30e5607ec4a3c4f5044524ee4a186c90d26071439181a50e362324223872307d624c449d872a928b02240da494389421c5a4a0c449047a0fac163893f8f8a11aa49ec085103d24ce1da89329277124c38b493983ca1aca0fdc2a9055607ea49bc141037124d6153805705560e4c0a64933854e0aac1c941fb83f61232496c0ff10351c8e496872292631f3c497c77705a106fe04c81be925b127438b492b86260c0403347ad83ca12f43bb87ac90cf112422387308c6b18d4433445f88a2117a490c2b901420b8248fc43b0375247632f81a50e9523d647a891d0ea20e9c3a9491d87460eb43ac48f58cc219941cf866291df23bc1d683b10e0d23be3a983af0e15234e1f5837c91a30c1418b8066918f10c421c846c91831a8c45fc4930d31178e10785e28b0702042c1449b80f2126a31ac40d0c69140622383f7023e140245bc757040a1a6a271c33305720bc4420410589c60412451c36508a205041d1838d1146160219dc2d5067624622f3c3af0bcd1da60a0845500761da4451c5110fc5218609c8860912308c4448489f83ca234a2d7c1a90b5d2256223891c91230a8444a48838392220a205c2a3081522060e4888088e71124239488588962212338c44b0ce10f1e0e283c684c310d413042e385ea0b8a148c44b0521223e15188f4910f111c4774269804a09a204fc023013d20fe150883e90e3112c45f476f838a1dba359c447118d11d62238474857f111c359423384660afa3f3c721112117462e585d08087010c3f34807873e201a417c2f111a11fee22388c08fab118445b478f8892221a217c1cb111d0dfe0e58870835f07241bf4129835e04a20bdc42f02f50ab622382ac8efb0e843fd46a788a21a9a0e1c0af03851b9601386e48b9302444514265805e0992131c02f04c513961d381a502ad11de407851109c9061e01f87d502d2061c0a6445f89b615aa07ac08b015b03d4056440580d2011a1eec24905ad0f1e23181fd08bd0dfe0a083a900ed0a0e28f822882bf072c3c741298252057a021c3c700850986221877d0705062e1c9818b05060f741bf4067805e0982024c067009205920e1c5c9095a0d0c326892f025a070c49283c5113e11dc25183830fce116c00a824d060205a41308187029a0e4c1c0817b82f60f74202447788ee20ba44fc3c5025a06d43f9c01d0705070e49784ad068619342e4805d1242070c49b891483870efc22d87f3113e24b402e846508d224ac49984a30b560c044988507123e0984344844f0142083c48581c292432484256892d125e0d0c3f98465126a1a2431c85bd0b5a24cc350893789321b8249ac3430fe6119449084ad125a24bc0e3820f09b216f42d689330de31bc436b493392562022497c92f0b3524c622e81c70d16174c34883ab07d6111c168821d0b621a742a5856f077e116c1778309117a1f0411e8291001a22dc44d837308e601e41b4832f0ecd24be0e3859c925b1a7c0e386d4895b127c24e86e1095924ae0ea89031256078402e492b8c5e071c31947ab87420d943d54929836e0e322e4c5dd0baa071c2e446198d9218640e38692924f0c2430f49258da2071c34d49238c7e023c2be484583aa2112490c6d3038e1a72273c2e10aae139a48fc6cd038e1a5a45ec695038e1b2a171c45504ae0284171838888e711cc2d8854b0ade22f23fdc44b0ff50d0e24987b50c3d0cee1a1833b00092116422846c923b0b5c16a823b06520dcc48dc57108e1246616b82d5052e094a48bc1e10c65245635081c70dad227e36281c70d1d1fde24984910e9511d61f588c5113100f60d7803d025205a2238c475086611c220ac3f305a1081e2268207082a120a326c64d0fed1aae22e83eb0d552116231805c8c9b193442287fd8f6e1b6424986ce8f6f1254250874e8d6f04b42b4464d913e1adc32687b711ee128439747b788d211ec20e83cd0f6d193644f846908f61adc20e83cd0f6e211447682c30c9a128439d82b90ffa18f4489c1ed1223168c481c08f1205227e42288d50626227a487c44707d61e522cbc4470b2d21160e3884511a9243618988d4920704b40da46b78d6e1aa646586a891f720dc3a648e983ca1eb235bc873038e1adc34f484188922102473c6cd033e19e2470c6cb033e19da46fc21b113d2376369819f0cfd165e1f585971131232e24e84a10da9227e378874c913b04b42d14899888e0fac4334873895a1892433c365073e0dd23fbc7f711a91ace1f5845d0d65213e22688468d531aa43674837892e1d2a414c449113d1ace235844d0d651ff6409805c8fe71b640e386a28f6f116c18984a28f6b124c24a86e18d9e1aee0e386988d7307c40da46b7893a1a62359c40d0d5b16ac2bb868c8d53127c3a546a7841e070a346c365073e0e2a326c5d709421b2c307863185e61b322ebc61f0e5e169e179873a895b127430f448188921f8222fc1db0fc61f34237421d88ba113420682d10f2a16ac10e86e088330ccc41b406782c2019c0b243c9889e1cea079c45d089e0fac1d586fd08121044223846d11de16ac15782b30f2620fc242405981e601621d9c1dd03a10ab622f83e508d90a46166844306e509c61b388988383) (ReplayFast.packedGroup 6 0x67c1d583ef0f5e1bf2094c25707420d9426484e70af224a2092c12f12e200f42d140a988ca1cbc15c870501521d1c2258109106e1194102819f088a088c3a4851b0a0e25b2084c3bf0796257c3a440a988d225c447d80a90e91037609285a28153067c2dc403d878a061a015c1d5119206d409685a08053023417f82d705aa00a414b802b01ba0d2419382e505ce07e411c80a9049604241318129072200f2015c2d7036a04b40158236805302340648029007e08da07bc06d11da22c4174890501ee0d64140833907ce0b4a13ec30508b60f2c251414d824a116c1e58006829704942d0406d805e116a029c045079a207413e82950296014c0a6806c899b067c23ec3ef0bb105c62cc89591289028e0f18224810f028c34c865f0bde05c423e80870e7625343a488e30e8e1b3c26688230e0913360e2820504ae228a243c447038a06941f5893088fb05c404686cf0cbe1a6405186b5090e19ec0cc81c508fa1d1c436811f0a36147c28384f30f86025c24b80c70fea1d2a243c1f312e505c6367865f0d32028c3978171090e25343a444878e9a11240e282050282121c0b984cd06660f1c35a44cd8c7a14ec0428978890f1d340e282050cf625bc28d85070bc61ad20b8c72f02e21b3c32f8699038a0814051847d0e8e121c33d81f312f620dc0d284350e92116c1de86b500ce11940ec8223107a146a21ac1c5040a10d2243c4690d9e071408f84870e92125c3a5845b07de0ef438287c10ef220b2243c44b119e23ea23ec1c5040a11f20b8c2db08d21cbc367865f0d32071410280a3015e121c3a3845b11f60e740d289690cf607cc35a8465022625ec0ec82230a36148428385130f2615040dd81bd039e074442a813b10a605c406684cc814f133c053497b911625ce4a981b492d3112c0e2811f119e1d2427d87050ef214dc416c63d0aea148c4b944878d9e197c34c81c5040a028c23ec83711fa1d2421ac47d090d021e046808710590dde1bb843506f920c64188484905b0d8c16b894d10460a5c1318349064e22c2043c08706c6208c3938967105a03740da4479805602341b182d708f206d400fc01f046d25562838793037a20c441c48e592de21b435e466d8d06076c336447d88fa1f8a3c6c4650bc61e34242447d8a1616fc286853d02820e9c23e84d8917701c40604487840a1034472848684a705042f140d9824225a2051c31104a61a6432f86cf0e5e18f446880a30892112c3a6874712fa25ea051c3170e0a0c1439d865f0d320714102872f0dce1c5406c874d03ce0ccc3bd883b1176040407d85ab0106141c05140d985de1a64102831711a21cbc182873b05721c1432f81c512fa1d2447f84970e8e247411e86b508ca0764111851b0a3a144c2a481d1059a03641634779823e14dc3bc895492fb071441b88ab0d6925d61db840292ab06640f182228ef711240f3877b1075008e01180250371094e188895480330064129495581aa1a6432f86cf040a071446889750e9a02144bc853b12aa066428d87ad0a0e1d1c3f1897b91fe1d224bcc1b50b4604cc09b867b0e8e25de0cc87ac92eb0c5c38286990cbe0714102872f010a07d44b981b50a3a04542d1856d026604dc33d8747092e14dc3a5497381aa02144aa81b50d6a168c2ae81330cf525c624b818a83f707ec12d496f833212f24b6c90b0bc525ae09b85a292ab07544aa853a814706ec0de80a304d125a612283788d0f0814100868692cf246400f82d683630f2c0d846798e86117433c408b812e022c48c46798e86197439f873d0cf20d9435949658e7e1d044b1c1a50b711e9e44b8951044a1e9c115452f8a5e09b23bac115025e1d1c2258365074208f43ba87aa92c30f141e58747100e1d2a4afc74b088b0d94403853d08892576112822300c2063c082495b825a166a4acc12d0b3111f621f847d0715255e1118225034604124aac1990445254e09985a28f4f068c3d3495181f6040425740278046009c41985e8929f15c41be48bb88ba138a0c5c3b5031503a607488ba929b116c1dd84a2868b02441a2494b8e72113c39649438ec6114435049358ec2113c3a0482d810e20ae06482d70fdb005448c43c987921d3a3c8c763089e1d0a101c203032e088a395c79108d91c8e416844d08a21a7238fc6d908a21a2238dc82b08a2113c34b47178c521bd6228860a805f0efc1e68262800b00142d1402b805600bc17446c9887210c426b46af8eae124c3a34659892a1d3a30cc6190fda1d8a30cc48f03ed0f5630c865884ff0f5413f46938e120bd439f461988aa186232cc69d08ae1cfa30cc4530d2d0cee17e83090e76115c34c412b87be0fcc309812b0cf5015602a833a80b3015402c400580aa0012296c68908ae1b32274c23b05b10cde1fa8336891b0054129439985a6007416a416785ee1c12036c06900da059a1bac3bf077a1952154c43b08620aa2155c3ad06e90aa61f783ad0de90a9e1e5875880ab015438b4285877e1e5a10cc4eb0f4d07ee258852c824b04b44a2405580aa250c3644057877e0e4a000c00109d2049202ac8c900aa1c6c0fd8659078a24d4021828480ab1abc231805500ae086c10c86930e4611a40fd8659083a0a9c15482ab088e0fac23685ab0a0e1e4c246872b0c721c7c1df839908b604e425183150c32178a1f8c3f108e1037e047804f01bd)) (q (ReplayFast.packedGroup 6 0x1a6423d821b002200a430f811702aa058c35a80d508ba11240ea86e70e2a05d428d851d0a0e144c2d687c3041a0744237846d01320c7419780d082eb11ec10d80110052187c08b81550d6a117422480df0cf607542f68715097a0894434818f033a131c2b381750a1216f43e1880f10720ce405a82b7063e0cac420417588ba14542d687c902ea11b206fc15501bd016611e87468023016432f847b04360b0c014801102aa06143a68005022a061a051c63d0dba028a0c3c21b0c3e1b840b98911036a1b74191869900ba125c04a874b033e16e411287490a360efc28388f10272178a0c2c15500b2197c23d821b0052187c08b891102c5045e35d861e802311ec10d82c300b2197c33d80290c3e24444bd81c30d0e058c008874c80b3086c23d80290c3e072c0aa805901be19ec0cc81d5022e1d340fa805d0c7a1b74110851b0a3e141c26a88b90e0a1a643e1892d0ee6025c121873a822f11ec10d80290c3e072c0aa805901be19ec0cc8449097a1eb428d851d0e8e017428385ad108a0f7c4b58116823b040c25f41178c261a64129874881bf07cc0f881630e99016613e8059023e1d1c08b811d08f6086c08a869902aa00a430f81cb01be1d3441b84350e920ed402e84650aba146c0bfc5070f26178c430848281bf06640aa821b08f600a430f81cb0dce17b438a844903ca12f4498851b0a3a0f7c1f483fb0a0e1e4c2d68613107220ec3a48319126e061c29f405984fa04540da80590e9a11ec10d869902aa00a430f805d1112072c0a7863d0dba0d1c0ec87ff125a1dbc28d851f0e761d2428384d50f8622e404b84170e09016633d847b043609f408a869902aa00a430f81cb0bda17bc38a844908ba058c06a888b0b46013c02e81db00a220ec236832907be037c070817d02fe061402c427d88f6086c16181550052187c0e586e70e2a00143a6844908ba058c06a805d03b609f4472851b0a3a141c28985ad107611b4197832b01d21a6213ec47b04360b0c002874d00ba076c014861f039605540b180d508ba112437385ed0e2a19ec34c8051107611b4197832b04fa076c0e5814f0dce17b438a822310d2225c217891d0f3a0f943a383c1080101460e585ab00a2141c09d85e284fb146c283851301d303a43e1405183b611740e585ab0b6e141c28987930a461f0c105820d0f92074441c8483085e01c41ec832100a102de0da80b70c89059618188228213020408440b7811e1682002c02904fa00140aa86e1016e00440b2819f106d059634c84970e96078c07f82250a361e4c2898507029e1ad423285e3041a1f24496863910c60744242816d019e052415b855b09d9004634c80d50cf607cc09382950d6a119424b80950e960044426851b0a0e1e4c0dd84d902721d241df8164816f197c07f8699067a19ec0f18199044203fc03f851f09aa1fc428d85070dce1c5405b837f00fa220219ec65f00fe03fc19e8347892e247219ec4690452147c26a87f1016e0d2447d40b7816e175a002c27d0c7a07d40aa89110cbe072c0024155840a1a62002c27d00520d6434c865f033200142eb82f70e0a02dc11480b5017600cc41b84ef086a05743a483ad0bfe1d1a05bc7050a36147c2798033012e02dc0aa81410487105c3a440338a0e06f2002c6990cbe066431e85ed0dce1c54234803301f2040c07e80b10d6a005c23281d70aba0ca419e83470a36147400285070a261e4c2a483d1041617cc0e884850592131c19082430a7d0e1e27784f10a0e160c44040338dce1c54114851b0a3e141c26a84f3070e00dc0198880870f030c0aa80970142050439d8749082e1c142dd883686b318f40fa897b0cf502c60408079017202c413481b90f3e05521a4c4350e921b9c38a82290a36147428f850709e616ec38289750e8e0eb42c1815d006e220219cc0b103790c9e0e1864a8507135414142ff811e001a14bc08f0ac90a560da812d825a049c2b142818a9210cc40b427d8052187a0d5c5bb0d89061e04c84b082c718f436e812586661dea062c51b0a3e141c26a81bb018a04e40188162821300cc06240f5886e06aa014c0290e9d037604286b881531adc4a2856880af02242b4405382821392014c08700a6015c0148311015102961fb827880af014c3a6845d0d9e1a6410280870e5e09f439d80dd0b561e4c02b894d0e9213643a583cb08b5015e34c820508ba1cbc06e85ab0f26120c203844905de0c5c46880a501ea015c3a440dd81ba2324224883b05a20ccc1ef853b07e623a43a58747079604bc1c040f58e0a095c1c2872f05721a642528577106625840db81290eea1d1c01e8466814b234406e845d040a03d43c980a509061d24203805681eb2324224845d040a17b438a80af0a3616ac3e7822510760b44199853b12ba05d435a80e50b0a1f22052c3170e0a095c17782b91192112422e82050bda1b9c38a8507094a1e4c4198483014a03d419984e30ef6020c080848881eb08142f68715015e14ec4ae86b50a3a178c1c384c880a7021c029831101ee02a604685a3007e03d2036c40d0aee1e4c25d40538d9e1a6410280870152125c036874b12021d240298705074a037409286b503e61d1c23284cd0cf502a63678699010e0bbc182831711a21cec35a80dd03aa07cc33d81250e8e1c1439782b908ca112c0848469040a02a4094874911f6) (q (ReplayFast.packedGroup 6 0x5441be401181a209fc07488c9000a1a1c23d82c305e20034092862b08ba11242d4846d0b6e148c111819f0021043e0e7810f029103a622e8449034a03a414e82a310ca05342de85c1073a0eb42d685410e320614214867507be153218fc22f046a0dca178c8fd116624ac0c5427f88ba09fc32b8617034a05341ce83b10ff21bfa13fc0d101d209fc30340e788ba16ac2db87930a46120c41c8223044a104407381a9020909fe002800d0d0e11742248339069216a4330864b04fe0a5e3ef805c84ff19442e58449033e065c008807b0c5503a606886871192069422e8449001a088c28d851d0a3e141c28987930b5a13cc24181770f1e0b44237840707be0fac20f832b04fe1a6c37580e884ff0ed4437861283ff00ec0ad40bd88ba1e3c10284490f9e080c112846f07c606a407e80bc82eb00dc01d8542829b21943c3862c81d303a402e40d181a2199c3af875b086a1a82068c44908ba034432586650cc6081426c85bd0b5a06140bb862b002319240f88011052e06d2068c449001a053439086f30eb21a7c102814101a20db402e85e3078e1424283832f065614542d6851b12de232422e81cf04fe0b42068c00d040a1d64178812502821bcc39085f908ba11243a9817506ca01742f183c700a21424283832f06561454450851b1192117416881ff01a10bc60a082050e4217e4224800d00ba1e342f183c70a0e0ccc28d88c90433225c11280e712ad06de10284f4829b1174224800d034a06dc34e82190c460534129875104fa19fc0f283f3126109f6320813503e216440da42539192121a10cc1a508ba112446484870f9e24c43a8851d07e616b433f8177026a037432041b79192258c02e419d820600e4410412581fe04920bac8f50ea60d9449c414d83ce057c094c77702ed020e10c8146801b086c041800c82470eac13e411788920fac11e846d0b62152c2b78290820f086c041c1cb038e0c9a03dc3ab07d608f40bb833303ce16c413e854b0ade0dcc2218369059e020c03d80010956254444f40e5820e0214064400d800a1a1c08b8129062a240400281170d0e04a418a8499093a0d241f383cf07a2117442d845b06ea0e740a681c5001a045413e81e5002100363438005022e04a40a681c50ca2172c11e845d07d6112c46482d104fa16c42a5856f06e6110c1b480e50c9203741f48333059e003403d800081cb11741f5844b05a216ac3c98483082216c42a586570ca2172c11e819f113e048c44380e505660abc2e88105111e01ec1aa40f3847a11741f582f101e60d341a8847303520cbc447414d847a11741f5844b0ba61a44345864b034a0c8c37e866b08220534099859c829b069411e845d07d6112c46480dd05a209f41f485b70b62046409083330a46152c2b7822706e6254422184ab00f60b3a094c47b0586171c3088617078212b41df864d0c4a116c30a849905de24ac180862703161874224845d11921884079823d07d60eac0cf812905a2182430285b103e22212094c2b905e20c7a08bc11702ea1a1c002849d062a04a419888d50e121c2c0948005062a067424c88d50e1904a6002849d062a05340db890502521d643a8833d047a1bbc38e85f505e20ae410d845d063e094c32088c901e6067c46e816383e20a52094c005062a241424e81630d3e001424e812909321d7a094c75308960bc415c845d0251067622e819c829b099c1318005062a053c24c845b029a1d6c153844908ba0e441ac414d800a0c544828499093a058c0a6875f0ea6117415d888d02ee0e462d587931086121215dc8e907ee16c42b7877c82c7058c232805c82c71034002831508b60e74482849909b217142de85c10b7e145c2b6853d0a82058c0ce87550e4a052c350844b06ca0ecc3be868d03aa103c1f083ed02861af426587c9057612ca0cec4d90b7a16b4224819d02ee06140c741b7893a0c5439f8499120a1d0c2248390822f05d434380050c16188c08b84ad0c4a126448286270c4211240ce41178c9a18542568625074a0bbc180861d04ae06dc22e8116836f13641c785c3036e155c41941758d0e0f04002831507b205d41ba849d079e126422d83d1078611240ce83e686eb1a3c0e2865482eb001418a83d904ce126422d8375093a0f441ce83cf089211740ba83f309b216f42d6817707d2021445781f10cd6071432443e98c5e071431543e78d36071433043d98d3a071433143d18cce071435043cf8d3e071433243c18882182a1d9c19f0a650e463a1873d033a1d021bfc32f107d0dd622d849d079d0d6622e8177030a190433f801101b90d2618a88fc868f216c24c870c867b12643ad433986ea0c5422d4331862a2412129c075010a094c320432391d20fdc08f894e863f112419988a702ed09f6224823d07d62314469425383ce138a121c7070c6e23a40c38672843f0fd441f419d873e0fac0ba418f8c7e19f40c3c12701b906160f2841482ef11240f3878282eb117410e821f0bb1058e1188235071104b6195846e822f126431340df881a0e7c48740db87e615fa051c11f07de18d2008c12d0c9204cc2b24005802211ec10d82c302c61d3435a84650052187c0fa86dd0c7a001408b815501be19ec0ea86e70e2a028c28d851d0a0e144c3c984e1090a1a6403f8465041a0ecc40787c9019e0adc0b781770abe036c198852482c7) (ReplayFast.packedGroup 6 0x10c420e847b04361a84391871b023a13ec34d868f07d60eac11e83730ade16c407441258dea001a08ec3490945043e232810f0bc5042e0e4810a80430a7401040a38336028a079c45101e500f6098803c8227113421a40b7889602da085c3af0ed1040e22b8476804300840ba4101889a0e3a051c3a3014503ee0aa874e81ef111c3ec40f5842a044a079c20f0f19039e17e80f681cb08d413840d982621fca029c1c500a502f622580d88177111c469407b915a0c9a036c30f0495018622987aa80330a6c00c402d831200b2024c1e5033e1f740c2402383b6258a00bc449065e0fd4235400d881a243c0d28082800f001424e80050932001c0118017001a0014161847b0092081410d82f10eb61d64224812504fa232433f88dd07e60392024c2f10d39001e161847b000a001c00b802306620bc43114023800a12740028499000e005c1e2800511d60014003801700920034030807b0176005c002802311661c2a011c017000a01b401188b30e19008e05082f305720034224845d119213642e285bd0b86148c28885ad0aae089410180230f1e20ec1f185a505c2040c195889081770814036c8b30d1d018619888b30c2901260038017000a01241808904809301b40578267002e001c006807b0d0e010c09c80b90ebe17e4379869f11920182021c3c5025e010c02440b9874a095c03b838f08ba1a8203dc7430bd21d0438986e30d2e117410288c909b217142de85230b5a02f2036c007002e0f1400288eb000e005c1e2800d000a01ec12b83310c4e1894305845d119204bc1d28205071e01b409c851b02c206343e7407b8662187200bc0050932005c03d40b785ee08f41d5829106e601e40408270816303f408e4083873e10341f5845d05a2165c06f88c30b5606a40cb829d0aee1e4c4238483004a042c102808280f7001c006800500f602c43af875300ba080409280b9016e1d64480869f060201c43a040b98c86223417f8294816f001c00282bb121a1c2a058c07b000e003402e820101621d54092863f0d36120433e892302c502c602e820108ca001c00680050896029c05b875b077e2404350892b095202c440740b7889601741008465000e003400283eb1192049407485ab0b6e16c43c985230a6215bc43284831072088c112842108460c7c05b80b9121a18dc0f889030a3102e617b823d022e02e413740b7833e108410d88dd0b9e216c4808673060203cc47340a780ba11942068639073e17142de85c10a4616b42a0884d076603a43418645024e07c405b407b800e053c006800500ba1194100807b0ebe17e439087530c4a232418a88d512021c2c3ac82bb0d02049c06e864310520ccc2d585b70ef61e4c291810101f6081c07a822280f7001c00280a700f618843a88315120101ee053820108ca001c0a7800d000a112c05d831511aa2404384875b0e3a17d437788c907d60394168819700f6039a05dc44b04021194003814f001a001431385c70c22185c09d8623119216ac073885b0f261854431807a814f001c00286390b7a16b405d890d014d02ee3aa862108920614414818e814f18e42e0853d0b7a16b42068465000e003422583650d1a2284012813b014e1c344148242814f119431c85bd0b5a112c09d85c10a7a201414f8541081a0e7c1d983650ada17142888523040208f405d877d06f20fac08a8683029603740ea86450b720894350819701f61f0c05389508277189c074c8c909ad03963ad89310d390346288880e817713642bd8806800f001424c8006816b189430584350c4502ce28d82188163142c2df8835072501c610288e90ed616aa030c20508ba1124006882f0ab215442a985230b5a16fc111822505a220ec41c8483040e01841e9837e80d714bc0e94051923e0e32003c007002f1274002401181fa21fa003c2c3000a0344003801108f60bc43aa4011800e003433380110d0e1a843af81a5002e08a428d85070f26017423287c3090a203c04b834b09520b9c3a14017800e1d7c33383ad0896003400886870d4202bc0d287250dee17f416180f901fa040c02885090a1a143c28585490ada12d42df887d00d6046402e801708ca218c19484bf0856129c15e88a106de0b3a035c3ad034a21f408180fd089602c40ae8157016602ec09f8269097e0af424d84c1063a19c2028c3ad0e4a1bdc02e87c30be602d41c3887c8023001c00886268027184c2f083948023001418a80070ebe1c9437b85fd0cce03441a4885b068e1d5447786870d42017400881d903ae191434180e501ba004c2d0401188ca069400682230a36147429085070a261e4c2b6854110aa178c10587c3039e074424184850276214c190807100220fb41f784b280231f04216812105660abc205400781a20044332800711920e14002847b05861a7c178800d040a049437987210bf21174224875301d201ac1fa83e500ba01440a4846f0a360cac44b842f10d21f9a074c20508ba1124006846d04f224c42d585b101fa040c0c985070f2615bc263888109061624122812106a60f5c1bd40078cca189400283150de611742248385001a0d2422d885b0ea60e74385823d06461a04464805d04021a7c07483f507ca05242d581770c86039406e8013000d052622e85070a261e4c10581d1090620e419084fc81d3117423687df0b5616c4283856f0bc6))))) (q (q (q (ReplayFast.packedGroup 6 0xc24223864b093a013e0e385a904f203fc01cc8150c5500d602280350e0a020c02281310cbe00c610d8045038600c401c86dd12221cec34c80710a7500e610d81c30d3218f4052853b122100c610d81c301fe1d2c1e5873b0d32081405280a111e619ec01887b2806b020c01a849d0e1500d6041803501fe0c2424e814c806b020c10d8055038612741b283a100fa11ec38d844700d61d0434f86f30bf200d401c82f50142095c102827900ee08941fa83e502860514027405586ca0e8403e847b0e36111c2e586510cba192c17a80a104ae071c102827900ee23cc11283f507ca050c0a280350072013e28d84a5069d00b6016868f090e0462016c04f008a072c0a78011015e027c17e890904c6018408581210d3208144bb874b077618f429d867b0122015416b896707fe017c00c802d02f904860e580ff027a1a62030c2fd093a0184090814d902a190a030c1cb01fe018434f813d840a1144112813b92aa146a04fc14f00ce027c08587490e960eec2f5410b890e1a6204fc09f061212740858121890e2054317410b8076072c34f864300d60814048834101f225dc16c888d0032038204fc03b039603fc030806b093a04c4373873b0bda1a640508715013d01ae34f8741040a028417a88f280c3111c1f5892f02bd013e02281cb088e117400880af070a11341318909009e1b6c2ef868f0e06081405089370a12141c28585ad0a3616fc23682ad085e225c10f8838809f011401d845d07460d942268385029e111c03e806b00c204ec33c86970c76048408581f1022a16dc236859300ba0f7c027893b100104ee0d7862f01221a64184879a824300ec0e58697040a23342a7406b80760e8c118822f0dc61a2c17a806a80fb0a8c150871305c61a42030c07d089a117409081af0ba60182090c0ff089a072c34b820502821dc4112407d81fe00ec0e581210d221a2c2e9807d0d2d0486102854f0eda089208cc70b093a1c1204fc0ff0396111c22e88f31042030c0d184d30b5a027c236406184ae0bd408c81210396111c07f806108da0ab40e0837107ea14e411981530956026c17040618b5616dc2bb85230df20182098c2f50e75027e15681c107ea082203ec25705ea00ec1d18365039603fc4018193034604c4196833502761344277807d0186056409e809e827711342bb87930712104c41f8209107104c607f82f50076072c223845d027620ec11f85ab0b6e15dc29184b900c21e9c061813d0fb5049609381f10169029622381e5014900460088125002203a6003872e816b17240da40a78e5e01243a54011893a02d4008844d01660c0422d89010e6601241534011829e011410d80070bca1c4439b87310e6a117422383eb0d2a22f410288c900ba029c074893104f216ac0cb8010816b011424e80b501af012400384510d3d02d639b87310cb61cd422383eb0396069434a87df0d6102ce23d894b009224d2045c1a50e7e1a5c043c45d040a0ed43e7851b0a0e1e4c24184070b0e0e52022c0b508f6086c09880870116011401484510e460a1432540458622023424c80450ccd022e188847b043611a404580b30051022e188808d093a022c3328045920a0112045c311011624142e688e28117022c188808d008b0b54022836101910116022803f1231022e045808d06220534331408b811a2324188808305aa0b5c06b857c810f02d4098831108f6086c0a7808b02c2021c38d847912850586188808d093a1264350875f02261d6c1a4814c823b0fbc08f851d0a3e14842b684f30a820ddc0ae826b0859022e0a780b502620c4423d821b08d2022c04380b3929a1c8a045c0b502620234234831108f6086c24e80b3011604742fb824e81171274188808d01161d640a6c85b05aa0b5c48c80d786c2035a045c08d0d0e232418881a5029a11440e284870f9e1d4428d885b0a0e022c0de40ef88ba11443e7851b0f26120c20488390a42150428e85ad0a0e0fcc238842d06320a2415981bd01de17c20a6c45d06221a6c34e844707d6216c23685b70a46089c07c882a81af005406440b3816a04c446483110d0e02cc06b85fb11c5035e36185d511c502ce22e814f02961c842fc83cf0d3e1d4c0db8141088e017411285e3078e02cc28480d70a2a07420a5c6c3034a1aac34d4131826202d423d821b0d2a08142288029062a052c32d8171093a0cc448081d50e6a1cc4399839f01061cdc0f9805d0cee2384232847c829711ec10d869508a200a40a584990e6d052e34a847b04361144014814b0e6612741a4873504a61cc20a5c69508f6086c22880290226052624e8734816b04c430d8653124e02d443988c90c0e24043118083120a188205ac6531192187c3058309016a188c24e88fd0c4a121c31040b588f61c5c1c2849d0169020e223844d010504ee22383a306ca0de42b8846e8263001c228804908f604c2059c1410fc603cc28380b282631c5c391871b0d3e0c141dd845a821f07543b282ca80230044283851309d6043a024c049000b0014092c4510d31012624c8048816f1fcc233407b87d60bdc4a0832f016d012620e800708a211ec10d87230e36012432583bf11d6128a024c21b024a001c228807b08f61c8c3508431034a1a1c02e804903b619ac111851d0b5a231c36483df104e1a6a092c125000e114436f4125824a001c228843b0872) (ReplayFast.packedGroup 6 0x13e02e81fd009e015600286a2809f01740fe88be8093191c023c4930c790116488865e80471124011402d865e0fc2011c461025900460b687c8801b19b40f287bc800f0cac4494005800a001c4768005000e23dc486809c800f003432f8005000e0114057800d0022242412f8022800f01140028011061a0034083802d000e125c39d891d0d32206411483450db900b600681548047001c2348022804b0c34023402391f61d240898698802300340278006801b1264003c00d0e9a00340028007008a02bc24e80230e6e0044035400d801a0014003847b014d004612f8054801b23240028007060613740228005093a001c008841b004a0c0c47a8083001a1d6434f814d040a00b2008c061000a127400383030cb61cd400884dd0e6500460d280df11661cc2003c47b000a001c1868049000a216c02280af000a041c24e8007061a0b0c13280870022011e1e1824904f609dc03483dd0126011a043c8c900d5004647a806b0022020e330866301061992008c47b0e360114006805d0d0e1d0437987210d3e1d4c008880e80d7022c3af400d801a052c34e84870ea1001e052809d08f61c6c00386950cb60114083849d00d606940898733016a232404340b5800e196c0d288670e620fac14b40b3861a13e2053c21b02c9029623d87370f22001a04ec72f08f60f24003408b8cce1d6c08986a080ef1174404400d88f61c8c10288b70d421a74223800c8093086c4114025800a011405781cb0c9a216c33086670b52199433188f5088e0872002c077004a001423d849901ce001424b800509321d2c00280250092011402e84990436070c39d86990ed6146c3ff863d021e2442027c497014d009600284c5009e00940028077008a072c057849900ba11944848263076a100c0454077800a125c0028499014d009601284c5000900960028497008a013c0248005013a017447780a70e0a1d2c17e83450396069401d86dd0452147c279815b004a1d1c373863d03b201dc34c409d8932001203bc1cb08ca03d40d2803b0f9e146c28f8521023a141c28984f30a821f0c3e481d110fa21ec42a88ba809f0014022804f093201da027c049000a01143c584970932197c24c807d013a072c01d88ef009e029408a891d02ba13bc39d876b0d3102960fa82c30169013e01d81cb0dba247402787bf0d31027624c8497016603a2035c0b3000e1cd2024c00508f6126407d403985ee1fc40848079096100460ed8201088e117428485070a1614542d6851b0b7e074415682d11076213441c8321066d0016002874d000a0044024802300721cda024c00500461cdc1848011008a11ec33381cb12861a841028049102a0174322803500d5012635086670e1a019c3a181af11fe1d6a011c049093a1d7a002c011000a008c04e83c50fa2168a04fc0930b450276011800508ba004402280af08f6086c02e810700ee242413183b509460274045c2010d32197c33d805f0a3621b203ec1310e0901de033865f11fe01c6382873b0d3206bc3a44055861202aa011c0050022008c01cc3091209008e0028011008a0174083820106121174011864b093a199402a8663076a017c28d803880d7146c3ff4055840213642e285230073213401c4023820e076c100830908ba008c1da849d00aa1a7c02f851b109a053202fc45102fd015608381a50446147c29084f30a82004c02f868e802706941da803b0762004c46d4023820e076c100830908f6098c391849d00461a743ac81a50f9e146c28387c3101e025c174808a8047041c0ed802304c6041c34f870b028206bc079805512c9004e0ad81150272004a02fc451010d00b642580ff005901561a588b0800b0154002872e80ab0044022805d0402076c02f810700c2196c34a80550291018624e80d680bf127410d81c3078a02bc23d80d70e021a5439a804308a204e417888eb0e6602e43964055834a114436180870e6500b628d8224803306a415988868023004402280af005a006417e890904c60154480866680ab01140088019005a1a8410d891508f6250c3a68045040a0bf424e88150ebe19140d280ff0452146c02e80358f26141c23288310f850066016870d0eaa0044022821b0e86006433386a1122a1a1c3a68309093a24043af875b04ae20140688580803300b402280110d421d3438687430142081401d81cb05ea11ec3c886f70e4a1d54184849d0ebe069401a81d5009e03e407f864501220d04070801905b1013e14180c2806b0ebc0e58223033a146c28f850709e621f4440402d80220114057802d006a013c330802f8f4600bc484404f802200d423d869b116e1d1c228804503960bf440a849d0c7e1d4c0f3813b02bd00d60228011006a19843a3873d08ba11ec10d8309093a24043a987510d3622dc49284d901a2171201ac8c90e8e1c1c022803b03961cf417a844f08f60c2401a863f01220d0416c80190d3622dc05088f301f21274070875311de07c40d2867d0c1a04fc0774035839603fc34d88b7014223ca016c8c9005900c61698399046d00b60088045015e11ec10d802d00620bf44848263129a02bc484826305fa111c24e8901009e192a018c02d0022011423d821b006a015432f803105de25343494031843611ec018841d0945015602a821b03860c24223849d12021d6434e83eb04f203fc40a864080ab)) (q (ReplayFast.packedGroup 6 0x111c1f5846b066618f43e081150297222c40f4023888e008c2b8807682930bf4055800380061c9a00fc003003d00c6001803081bb077406e410982260e0a025c465041e08e428387930bc61f0c3f1880f0272025c084859305da101c1a5848a8007000c02585a2828b07f43b740f3920e03ca0a1c3b901e500ce01980f280e30e14038405f80be03ca09fc90101e500f61c2803c827b062c079413b91fe03ca095c12b01e504d614280f2826313ec079412d91fa03ca094c5eb01e5049e30980f2824b214407941218fa603ca08ec41701e5046612f80f282270ed40794111877e03ca087c3bd01e5042e1db80f282130e6c0794103872a03ca07ec39701e503ee1c980f281ef0e1413240cb870a098a045c3bb01e5012e001804b0b36001424985688097128400185a2804f16d42b9802680230fcc374400f841e0fcc23182d10f7203b42d585b70b6a032c06680cf0a261e4c28182b70f920044045855f0ac2159c0b784b10a4a130c025833503420ac4149800f02f102de05b81b481eb024c0da40f38e921284249875d000a1b4a077c56f01d103b60e8878508d900ae1a1802a80b316b42b6811f00b103a622383eb07560dca073c2df05ba026c0fd40e18ada16b43f440dd88ca07443e480cb019a1dfa06bc3f902f20a3c1bb40d1884e10343fe40c7841e00d2060c46507f901fe199846b0b6a01fc25b82c8817b0ea40ff40ad8d8a0c4c3674087838622b4327402d8d9e021c36780ad0d960c4404680c10da202f44758363067e0d8416b802d04ea1232060c0ad0d960c442ee88e2817b1bb436b80bd015a1b2c188808d07d61e5c1ce80c10da60d9444a40c186da0c44046890700a303043f680508183023416b40298e3e00a2056c6cf015a030405e84490d9e124c18a8349093a1b6422d89050da61b5422e839d0c9e103406383330c660344337887707e61caa068c13501b9031e36784930db203041a486d3093a1b54206845d089a112405e883b0b561e4c24186a5041e1a22062c24d02f605a2061c1a7032a1e72060c6d1018223e432780c30dae1b3c05e89070da6124c24e86d90daa11342cb80df081a01dc0a886ac8187030448386d3091e1b6422684990051030636780ad0da21b1436784930db20c5411e844b0bb61b0405e845d08b6232c1ce812307d601dc08a85ab0b62144c3c9856f0e3e1a242cd877d06e6226c352820f00121b4c1b48863039e0744480864f0072047c06e80c1019a18ca05ec0bd0d4a078431980dd0266166a05ec469001902e61f981e908e102d629385448163084c0e880ed090902b624c86d6814f001439c80130c5102661828904811708440e781810905021e24e86d480d3066c034407d8a0e05043c040618da21b5c33786a507ee141202cc3f701ed014605680c680731b44337811f0c9d003600686d70cde077c35240338fa604dc11c402d811a0c2c064402b891e016401c802d0066014403a8013024a00ac24986dd0d32020c412873a806707dc01c802d0026017446480510926049c09288f70dba01f4019845900261a6402780830676206c112818d018900ce36e88c912020f5434c80830e760894050803280a302bc017404f8e5e0bf439d4039802611ec3d0402d891e016402e800d117e004c05784930e9a1cbc33d81fd092223dc3a587e1033e10c422382230e8e146c02185070b0d004e002802d00261afc0ed8618805b123c0fb88c90025009e235843f0555004e083801280470fac0454013802600143a780050c32004c00280230e8a009c351402385b6004c00280a70ec21bec3948601009e1a8c30c8449010e026433489490a36147428f85070aee16b426a84f3005a0f8c01185250a7e14a401c870f04b201442ff87570d920eb4404843f00c10146351875d0e460e9c0a080508073069400286fb0e5218041d8803b10f600e40ad409986022354475890512021c3c40687570efa1d72030c013000a1d8437d87290c02013c4a483eb010e1474019887506e602f42d6809904820f8c0304039827e02c401c40a7800a004c24e874e813b039429c809b0a56096c419408b85ee08f41d587d506e610fc22188090f8a01ea043c04f0aea15bc29185b1010d00ce019851a80271ed4027801301fe01fc249808b0922124c002801301fe1d2c053809d123a0c0c20d845b091e1abc18d844b06660fac3cc408b8b4e022c035409d8e0a197c04e874a814f23b42498167002601fc07f804f091e022c3a640a580fe112420c409d81fe013c0d2809c81170ccc112808b0502147204ec2210fd622e2045c1290449004e057834300250166249865e8027123c0fb801309261a64013c005009e017422b8449004d011e1f587de8027011c249873b09221a640a78449009e1b9c38a874b123a022c11183850a36147428f85210a0e16b427985310a820f8c01680230a7214ac12e805905ee004a02cc705114a0c0c1de82e9012e242c0dc401380760ec4009805904d9022e0a7891d128e1d22013c463004d011e04e8046804f0bcc15c82db014206f442e81030a12143c15082350a2a15242ab81cf03a2009c045409d813a017424884930a761d2c2408698813b124c022408b864203b41ed8111056a157c215828c810f089411180fd005a008c2d740838d6a07f434c406b800a1862034c3ad023e055a030c0230ecd) (ReplayFast.packedGroup 6 0x1df2000c017001e187c01185a300ba1a640ea806b08d21074004870500021d1c001872f0892009c32f83b1005200ac1f9819b0afe1ff40e287de805701ac224867b0a7607ac19983c70d9d00a609688d10275009e04c803d078a00fc40580670286031407d4009801e187c2d1805d01121a643fc831701e601041e680c90cbe03e411686cf123a0512000c00f0c3e168c0448009005200040f587b7045a19ec01380c9007e197a000c00f0b460174014802b0c7a01ac0ea8463101216c42b785b70a4616ac28983eb088e1a6400484690bda1b9c36781f9010605cc07681cf019a00c432f813f113204340004031838a2522015c06b03aa118c40485ab0a260fac22385ed0e2a03540f6853b0d9e020c00c889f01da073c071816b020900a61d5806b07d6111c007861f0b460174231800903aa17b437382ef06221cbc11e847306560ccc197863d0a7607b4367819f01060064091872b022e227c076811b01c601bc2054023801e187c035811512d61d1c223801707d6008c0798705005204d439787c10ade16c442240298d3225ac3a38017001e187c01180f30e0a01ac223865f0b460024099867b004e196436781c50fc20172013c19b0d320eac03583eb088e0754007861f0bda1b9c38a847b000a117416880290d6620442d581ed06d20acc289805d0c7a083c06e402392d6005c0ea869900d61d1c08a8597113a01ac3a388990aea13dc32f80530ff9008622e83a707e6066c20686fc802f1aa43fb8100801f01ac2f686e70e2a00ac397844900261b3c00b874700421aa409682ef0ffa008c0ea81ed03d6017431e867b102610f415c800f0d31008e00b87470042044c015812d00e2053c0118109016e09cc0944023802e25ac3a3402180e200ac39780130d521ff434c81c91156017200bc07100561cbc00986cf00d6112400b80210d52028c33d80230c7a0ccc15f81410d31008e06a895302950086015872f002600c200bc02b0e5e004c367806b002e11743db401780d600ac39780130d9e1aa41f58071075a112405785ed0dce1c5403f863d03da052c08a87fd092a008c38281310e760f242eb82b9002e091412080450ab215442aa85530aae12e42b685410b7e009c43a885706560b143b3809b00e600841a880eb1071008638a86e70a7e137c2f680c301a6109c2168863111e008403180be808b00ac39780130d9e1aa403583eb00fe18f40f6814b022a1ff422480230e0a04c439d80af0bae005c1208245057212541e48071075a17b43738715008a15bc43a82ab01ce0d34025404580561cbc00986cf0d5201ac1f5807f0c7a07b40a581150ffa1124011870502621cec05785d7002e090412282b9092a0f242f686e70e2a16c4235832b0096222c022404b86ce027200bc02b0e5e0ae403583eb00e20eb400986cf089217b438a8885017616c42b9846b002e12dc19587a50096020403c80e480ff00ac397807100d60ccc224809f08d61cec2d881310a9615bc382816710e101c6015872f00261b3c035865f122618f403887fd0d52125422e807f0e8e022c1f58131013e1cea03fc06b00561cbc009865f00e21ff422e86a90d9e04fc17789130c7a1124097812b021208ec03f40718cbe01c43a3802b0e5e004c36780a503d619ec03589130c7a01740f084950e9e113422e84490bda1b9c38a8699093e1d2c00783f3013d02961e288d701b2168a038c65f00e21d3c226806b08ba0d94015872f00261b3c489863d0892022c476873b0572029426d8546813f1124199893f0149022e3a7872f00261b3c03584490e0a127c011874a80e300ac3978013092a1b3a018c7b70d9d00ae018806b00e21d1c223802b0e9e022c20e80c1029e028c04f40c1881a01ac1f580050d9e113422e84470bda1c5432f815103aa07ac06f82d108ea017433d81a1032216ac08d85770f26213c26c80c110b2051c07881ac811700ac0ac404f800a1aa2015c7f700e21d1c05784950d9e00ac32f86990d9e072c03583eb0d9e111c0d282968063013c09f845b011600c404fc67b00e21d1c035874b07d6197c22385a30d32017404f8133039206d40f581570d9d00c6027813f0cbe116c0878705007601c43a3806b01161d2c1f5839d088e047c0cd85a300621a6402e809f065207240a480e109e2179a0acc6a9020300143a7404f85fa0c3403382c3009e1a6402e80a108b204020abc91d0fbd052603581d503be217c33d41018d3201c43a3806b01fa04a409c815702a21ff435481d500ee1f343534071829201c408985a30fa2044c17e830d00ce04a2038c2c30292013c186870504ae02bc035807100861a6409c81570ffa1aa422e83a500ba083c0804157815e0014015874e80e3052418682fd00e10526057812d029203dc0ab88d50049055e0a4812d08b60f14038c0710cbd0526096841b01960522035c8df00d61b3a015c14f0055055608f853682a723643e041518b46227407a414d85661b92025c3eb08920b1c166833300ea18f4022c81f03da0454022869908be0aaa011c23d07560fac2f686e70e2a1174133816700460dcc0a684430b6225042a5832b00f5008e133816708ba0fac11e807f0bda1c54373802303aa15cc29a863d04ce059c11e83ab008a00ec13782b30c7a01142b585070dce1c5434c84510392017402580090be5052e0a5863c829b))) (q (q (ReplayFast.packedGroup 6 0x2484366402180ae000401685b30a8216c42a585ab0f2615dc22486a90d82176c3fe845d081a016c22684d910b2193c07883c5025e018c362804305ee0e9403f8139084a0e2c032819104c20dac0104063804e241202fc6a9075a12d42dd88490249017606a80948063023c018405b874e017a028c44b00a101661d6807880ab11543c440078892001a01ac107010d003e00786ca800701ac001402f8daa0ec4362402b8332021436a4019812200c2009c2fb07b9003e00280098056000e00186690002003c3148045005a01540098757001203cc03981fd00b900260008013001e18a402280090059004e0078629008a0064016400f815e003c3ab87fd014e02cc3fe805b00620004001866900a61d840cd870f002619a4387803b00a61d841d886a310020172009c03b0762078c0e5819b0c32057c1f9851f0a4213cc2a0815b084e004609c8407005d003e3fe80530ec2000c33483ad0002047c0cd86010026072c01b8763006a079428e84f10b1a10bc4a4822b1266236c3f780110306003c14584fe809f16b42b687fb07ee1f2a025c12d00a600ac013803d00ce04f2024c4470145011e0138088806b079402c4031808a18cc0028048802f072400b80018056000200ac0130b35000602e80310002001400a8739012615a200ac053008a013c0008037000a1d8c0018669034a005401884490116191c19987c7118100060228689006e011436b802d0062000401a80990126166a01ac829011618ca000c0450136020436c8451006e1b5c22e805700a6013c2d585b10a0e1e4c29887c3101e08340dd848310c6180c04b86cd0272101c08e8041005e1b14000813f00de1b2c327823d009500c60188035008e01142cd4035808a00c436c8053009e0274344820f006e1b5c01681b503aa020c03186330d9620a419985ab00da010401a403180a601140278037000a00543b180030cd2230423181db034a00c4046851d0b5a2024037813b0226019c22d409d808a026c00288c1038a000c334409b810e015a031c03d05aa018c194804500b6026c231806d11620b9c04b809d101211c403783df0166032c093409d808a16ac2db85070a46027436c87c30d1102760028015044a07f446040018db20004344406d88c6011403686d900ae1b34344820f101e142428585ad0b7e2024238860300de0f7c093409b83b6245a036c005002a18a43a2806d1181026605386ca811b07143d8400d82e60032030c17300c100e60b98038810b05cc43b40478266011a041c1f1008d02060fe87ba80f3066c299407783d20162027c04f0ec101be3ab80050da1017e0cd80da80af00b43074051847a11741f5894108d6110c07785b0809700ec1d582f7039a053413740218856026200bc40d074e050422a83f3033600842138215042e162c2ca850709ee06fc00b40018002031a00fc465003d011e01580450d0a0014337400b83be111c03b85ab0b6e16c4281856f001500fe43c86a4804707bc3524015802a18a405380ff00bd005607c802300ae03242b486bf000619a401180530ec2069430c801500320b5c351875710ce0714023402f8226040a001c7fd000618a4083803f00961ce4351802f00a21d140ea86bf00db07f4412403f80961ce401f805f8c8e016e048805f007a0b5201fc0030c5203fc01f40518d6e03d42b4404b800618a4009803f808a1b62001c04b0e72016c3ab88f90e1e02a40ea86b700a21a140c381f30c8e1d8c19980030ec206c401f856880070fac001405180da014436c406d8d6e02a40ea804b00b623e438787390eae24f40f781eb0c8e1d8c342833307ee000e011800280a3016c47c8008809704d402d808d0ad201b401f80cb00960b5402880c900de0b9202dc0231209013602082e480171e4c28981df08ba0fbc08f819b075a22d4359850105520b0443a80d706ee1e54221805b10c6002c03c888f009a027c040832d08fe0c92040c0cd019e0272018c1db03fa07140184067804e010403340198d46008c0298761120a19a430c88c9025a071400c803189ea00c200cc1fd0d7d0026029870f0eae1d840b9821b006e186400c87390012023401181f900be0b5200cc8c90032045409184630d7d006604186470d7e021422580af036a07540fa86a303fa1d8c1fb8463010221142d58513039e05ac02987630c021d8444f801901c6026a041c1e300a61d841f7861900460ccc05c80030b6219a42b78154802f020c00b409f8106037204ec0830ecd01ee041807a8137020c082404d8106013204cc083097d022e047859b010a004c047859e8113043c22d4083808a00ac36380050e5100a608580290066092409083dd04f609dc0978137011a101201ac4510069020623180ec80ff0e94068407988ca02c2030c00d00c101ce0e287d680431134010400185f20002038c35f000101be1ae800080d70d5c000406386b6000202fc3410001014e24e800080970c2c000404589420002020c301000100f61848000806f1264000402b89260002014c3070001009e189800080470c54000401f841e017a00bc88302b600dc257400f850e091c05a82a48007000c09f4001801e187c0008017036a02242d140178b460454035813702661d1c33d805d08c6077c007861f00020024397806b002e11d409180f30e0900260468311036a007c16b40039236) (ReplayFast.packedGroup 4 0xbdc01a80230ffa1b5c1998050803b011c362401b8042012a00ac043003a006c00a8056803b015c0218021005a0b0c00e8111027e0bbc018805d0d4a036436880ad006b08f445486f0803b000400e86d100721aa402b80350c9e0004029802b07de054c362804100421aa40008057006a193c08780fd01f604e420380690b1e0162020c6a900ae00d4000805300560fbc0a986c500420464020401d8d12010c03a802100ae0b0c0898381021208ec14c801d04a204ec12a81190d9a14b417980a1106615442a487a508921bc2021c1b500ae00d401080010d52014c08a895b0c9e00ac2cd81370da20fbc0a986c5021e04c409480418a5a1aa402b80350002014c01583ef02a61b1434480210082010c02c8555080e017a020c0350d12162c2ca84a509ee010c0d540318062166a010c021004e010446a864e80831ff4010802700021aa401b86d7009213e4368400380060132010c7fd01961b1402b8001005a1aa434480210da20fbc3be80550ad6129441780ab0d99008602082c3078a04bc05b81d500021aa401b86d708920fcc01082d080ab1aa41f7877d0ad615dc40387e48083193c36280570002014c01586a9081a0e940658689006a05040d780bd0d9a13bc2bb879300fa015404b843f00820bac1a588588087046431882550232)) (q (ReplayFast.packedGroup 3 0xfcc00a8007001e004436280290da200e4223801902b9004604d86890002014c01580370dae1aa41f98015000e003c00d86d102261ff422e84510d4a007c10784ef0dfa00440ad401b888e179c08f801989e215b4027807706ee0ca400c84e8802b001c01e800e80270f0c003800f04920c3400a827701ee004c0d98382802b001c00783c304920c343d481b300e20b62003c01b0da2112c00a805700021aa436085db003a21ac01f86d708c601842d8854b0ade008417b823d01d2001c221807a8043005400e886b0da21b5c01f80210d8a000435486c10bb6009c3fe813f0016193a00ec6d10042007400a80570d52) (q (ReplayFast.packedGroup 2 0xdc36b86a90016000c36880490ff9000e00580130d12032c36280370dae1aa402b86c10bb606bc00b80030d99002e0a7802d000e003c3548053001600bc1d686d100660092005c001006e1b5c3548057000e003c36085db002200ec36280290ffa1b4400586a48023026c00080530056053c01b86d70d52) (ReplayFast.packedGroup 1 0x12001402280150006193c09f80370dae1aa400083f3000e003c482845b0da20e741b2800d0b36024c44a40038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2206298 : (runProg 6 (evenMask 217) (s2206298,get4 s2206298 0) p2206298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  intro h48 h89 h90 h92 h123 h124 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s2206298 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1557,Z2792,Z3937⟩,⟨Z455,(R u101 Z1891 101),(R Z3232 u64 64),Z4013⟩,⟨Z772,(R u124 Z2255 124),Z3531,Z4105⟩,⟨(R u7 Z1145 7),(R (R Z2589 u113 113) u122 122),Z3792,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1627,Z2866,Z3954⟩,⟨Z503,(R u37 (R u7 Z1973 7) 37),(R u128 (R u124 Z3309 124) 128),(R Z4048 u91 91)⟩,⟨Z880,(R u37 Z2291 37),Z3617,Z4124⟩,⟨Z1198,Z2650,Z3841,Z1198⟩⟩,⟨⟨Z182,Z1729,(R u57 Z2924 57),Z3975⟩,⟨Z569,(R u57 Z2080 57),Z3385,Z4065⟩,⟨Z926,Z2368,Z3677,Z4143⟩,⟨Z1366,(R u124 Z2684 124),Z3884,Z1366⟩⟩,⟨⟨(R u7 Z342 7),Z1813,(R u57 Z3111 57),Z3993⟩,⟨Z704,Z2194,Z3452,Z4086⟩,⟨(R Z1018 u92 92),(R u128 Z2477 128),Z3754,Z4164⟩,⟨Z1510,Z2754,Z3916,Z1510⟩⟩⟩,⟨⟨⟨Z35,Z1563,Z2808,Z3941⟩,⟨(R u90 Z480 90),(R u37 Z1907 37),(R Z3236 u64 64),(R Z4035 u91 91)⟩,⟨Z808,(R u124 Z2261 124),Z3574,Z4109⟩,⟨(R u71 Z1167 71),Z2615,Z3825,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1631 u64 64),(R Z2883 u64 64),Z3959⟩,⟨Z526,(R u101 (R u71 Z1999 71) 101),Z3321,(R Z4052 u93 93)⟩,⟨Z902,Z2329,Z3644,Z4130⟩,⟨Z1202,Z2657,Z3868,Z1202⟩⟩,⟨⟨Z189,Z1752,(R u57 Z2952 57),Z3980⟩,⟨(R Z598 u92 92),Z2139,Z3408,Z4069⟩,⟨Z940,Z2379,Z3708,(R Z4148 u48 48)⟩,⟨Z1402,(R u124 Z2690 124),Z3896,Z1402⟩⟩,⟨⟨(R u71 Z367 71),Z1825,Z3158,Z3998⟩,⟨(R u7 Z716 7),(R (R Z2220 u105 105) u123 123),Z3495,(R Z4090 u48 48)⟩,⟨(R Z1022 u92 92),(R u57 Z2497 57),Z3763,(R Z1022 u92 92)⟩,⟨Z1520,Z2762,Z3923,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1568,Z2815,Z3946⟩,⟨(R u90 Z485 90),(R u37 Z1913 37),(R u128 (R u124 Z3295 124) 128),(R Z4039 u91 91)⟩,⟨(R u1 Z830 1),(R u124 Z2265 124),Z3579,Z4114⟩,⟨Z1186,Z2630,Z3829,Z1186⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),(R u57 Z2914 57),(R Z3964 u93 93)⟩,⟨Z547,Z2027,Z3327,(R Z4056 u93 93)⟩,⟨Z906,Z2347,Z3654,Z4134⟩,⟨Z1221,Z2666,Z3876,Z1221⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1760,(R u57 Z3012 57),Z3985⟩,⟨(R Z621 u5 5),Z2143,Z3432,Z4073⟩,⟨Z971,Z2401,Z3718,Z4153⟩,⟨(R Z1470 u25 25),Z2700,Z3902,(R Z1470 u25 25)⟩⟩,⟨⟨(R u1 Z398 1),Z1845,(R Z3182 u64 64),Z4004⟩,⟨(R u7 Z725 7),Z2225,Z3509,Z4094⟩,⟨(R Z1046 u5 5),Z2560,Z3780,(R Z1046 u5 5)⟩,⟨(R u90 Z1543 90),Z2767,Z3927,(R u90 Z1543 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1600 u91 91) u93 93),Z2833,Z3950⟩,⟨Z496,(R u101 Z1937 101),(R u128 (R u124 Z3302 124) 128),(R (R Z4043 u48 48) u91 91)⟩,⟨Z868,(R u37 Z2278 37),Z3613,Z4120⟩,⟨Z1193,(R Z2645 u123 123),Z3835,Z1193⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1698 65) 101),(R u57 Z2919 57),Z3971⟩,⟨Z557,(R u57 Z2067 57),Z3339,(R Z4060 u93 93)⟩,⟨Z917,Z2361,Z3665,Z4139⟩,⟨(R Z1362 u25 25),Z2677,Z3880,(R Z1362 u25 25)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1787,(R u128 (R u124 Z3095 124) 128),Z3989⟩,⟨Z659,(R Z2169 u122 122),Z3443,Z4078⟩,⟨Z994,Z2432,Z3724,Z4158⟩,⟨Z1503,(R u37 Z2716 37),(R Z3908 u93 93),Z1503⟩⟩,⟨⟨Z444,Z1866,(R u128 Z3200 128),Z4009⟩,⟨Z758,Z2250,Z3519,Z4100⟩,⟨Z1102,Z2565,Z3786,Z1102⟩,⟨(R Z1550 u93 93),Z2772,Z3931,(R Z1550 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1558,Z2797,Z3938⟩,⟨Z458,(R u101 Z1892 101),(R Z3233 u64 64),Z4015⟩,⟨Z775,(R u124 Z2257 124),Z3534,Z4106⟩,⟨(R u7 Z1146 7),(R (R Z2591 u113 113) u122 122),Z3816,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1628 u64 64),Z2869,Z3955⟩,⟨Z509,(R u37 (R u7 Z1974 7) 37),(R u128 Z3314 128),(R Z4049 u91 91)⟩,⟨Z883,(R u37 Z2296 37),Z3619,Z4125⟩,⟨Z1199,Z2651,Z3854,Z1199⟩⟩,⟨⟨Z183,Z1730,(R u57 Z2926 57),Z3976⟩,⟨Z571,Z2117,Z3386,Z4066⟩,⟨Z932,Z2373,Z3689,Z4145⟩,⟨(R Z1367 u25 25),(R u124 Z2687 124),Z3885,(R Z1367 u25 25)⟩⟩,⟨⟨(R u7 Z343 7),Z1814,(R u57 Z3112 57),Z3994⟩,⟨(R u7 Z707 7),Z2195,Z3469,Z4087⟩,⟨Z1019,Z2483,Z3755,Z4167⟩,⟨Z1514,Z2755,Z3920,Z1514⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1564,Z2810,(R Z3943 u91 91)⟩,⟨Z481,(R u37 Z1909 37),Z3237,(R Z4036 u91 91)⟩,⟨(R u1 Z814 1),Z2262,Z3575,Z4110⟩,⟨(R u71 Z1174 71),Z2616,Z3826,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1632 u64 64),(R Z2884 u64 64),Z3960⟩,⟨(R (R Z540 u73 73) u91 91),(R u101 (R u71 Z2000 71) 101),Z3322,(R Z4053 u93 93)⟩,⟨Z903,Z2335,Z3645,Z4131⟩,⟨Z1205,Z2659,Z3873,Z1205⟩⟩,⟨⟨Z264,Z1753,(R u57 Z2954 57),(R Z3982 u91 91)⟩,⟨Z602,Z2140,Z3410,Z4070⟩,⟨(R (R Z964 u81 81) u91 91),Z2382,Z3710,(R Z4149 u48 48)⟩,⟨Z1411,(R u124 Z2691 124),Z3899,Z1411⟩⟩,⟨⟨(R u71 Z368 71),Z1831,(R Z3179 u64 64),(R Z4000 u91 91)⟩,⟨(R u7 Z719 7),(R Z2221 u123 123),Z3501,Z4091⟩,⟨Z1025,(R u57 Z2503 57),Z3775,Z1025⟩,⟨(R u90 Z1537 90),Z2764,Z3924,(R u90 Z1537 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1569,Z2817,Z3947⟩,⟨(R u90 Z486 90),Z1931,(R u128 (R u124 Z3296 124) 128),(R Z4040 u91 91)⟩,⟨(R Z833 u25 25),(R u124 Z2266 124),Z3589,Z4116⟩,⟨Z1187,(R (R Z2641 u113 113) u123 123),Z3830,Z1187⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1677 1) 37),(R u57 Z2915 57),Z3965⟩,⟨Z551,Z2030,Z3328,(R Z4057 u93 93)⟩,⟨(R u90 Z907 90),Z2348,Z3656,Z4135⟩,⟨(R u90 (R u89 Z1322 89) 90),Z2674,Z3877,(R u90 (R u89 Z1322 89) 90)⟩⟩,⟨⟨(R u71 Z321 71),Z1761,(R u57 Z3013 57),Z3986⟩,⟨(R Z623 u5 5),(R (R Z2164 u105 105) u122 122),Z3433,Z4074⟩,⟨Z973,(R Z2404 u48 48),Z3719,Z4154⟩,⟨(R Z1473 u25 25),(R u37 Z2703 37),(R Z3905 u91 91),(R Z1473 u25 25)⟩⟩,⟨⟨(R Z410 u25 25),Z1846,Z3183,Z4005⟩,⟨(R u71 Z733 71),Z2227,Z3510,Z4095⟩,⟨Z1076,Z2562,Z3782,Z1076⟩,⟨(R u90 Z1544 90),Z2768,Z3928,(R u90 Z1544 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1606,Z2856,Z3951⟩,⟨Z497,(R u101 Z1938 101),(R u128 (R u124 Z3303 124) 128),(R Z4044 u91 91)⟩,⟨Z871,(R u37 Z2281 37),Z3614,Z4121⟩,⟨Z1195,(R (R Z2646 u113 113) u123 123),Z3837,Z1195⟩⟩,⟨⟨Z161,Z1712,(R u57 Z2920 57),Z3972⟩,⟨Z564,(R u57 Z2070 57),Z3372,(R Z4061 u93 93)⟩,⟨Z919,Z2362,Z3666,(R Z4140 u48 48)⟩,⟨(R Z1363 u25 25),(R u124 Z2678 124),Z3881,(R Z1363 u25 25)⟩⟩,⟨⟨(R u7 Z338 7),Z1788,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3990⟩,⟨Z678,Z2170,Z3445,Z4079⟩,⟨Z995,(R u128 Z2464 128),Z3733,Z4160⟩,⟨Z1504,(R u37 Z2719 37),Z3909,Z1504⟩⟩,⟨⟨Z447,Z1868,Z3211,(R Z4010 u48 48)⟩,⟨Z761,Z2251,Z3524,Z4101⟩,⟨Z1117,Z2566,Z3787,Z1117⟩,⟨Z1553,Z2773,Z3932,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1560,Z2803,Z3939⟩,⟨(R u90 Z478 90),(R u101 (R Z1904 u69 69) 101),(R Z3234 u64 64),Z4016⟩,⟨(R Z780 u48 48),(R u124 Z2259 124),Z3545,(R Z4107 u48 48)⟩,⟨(R u71 Z1158 71),Z2594,Z3820,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1629 u64 64),(R Z2880 u64 64),Z3956⟩,⟨Z512,(R u101 (R u71 Z1988 71) 101),Z3318,(R Z4050 u93 93)⟩,⟨(R Z885 u26 26),Z2299,Z3620,Z4128⟩,⟨Z1200,Z2653,Z3861,Z1200⟩⟩,⟨⟨Z187,Z1732,(R u57 (R Z2929 u25 25) 57),Z3978⟩,⟨Z572,Z2135,Z3388,Z4067⟩,⟨Z935,Z2374,Z3691,Z4146⟩,⟨Z1399,(R u124 Z2688 124),Z3886,Z1399⟩⟩,⟨⟨(R u7 Z344 7),Z1817,(R u57 Z3118 57),Z3995⟩,⟨(R u7 Z713 7),(R (R Z2217 u105 105) u123 123),Z3479,Z4088⟩,⟨(R Z1020 u92 92),(R u57 Z2490 57),Z3756,(R Z1020 u92 92)⟩,⟨Z1515,Z2758,Z3921,Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1565,Z2811,(R Z3944 u93 93)⟩,⟨(R u90 Z482 90),(R u37 Z1910 37),(R (R Z3263 u123 123) u125 125),(R Z4037 u91 91)⟩,⟨(R u1 Z817 1),(R u124 Z2263 124),Z3577,Z4112⟩,⟨Z1182,Z2618,Z3827,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z1648 128),(R Z2885 u64 64),Z3961⟩,⟨(R (R Z545 u73 73) u91 91),Z2011,Z3324,(R Z4054 u93 93)⟩,⟨(R u90 Z904 90),Z2339,Z3651,Z4132⟩,⟨Z1219,Z2660,Z3874,Z1219⟩⟩,⟨⟨(R Z269 u5 5),Z1757,(R u57 Z3010 57),(R Z3983 u93 93)⟩,⟨Z605,Z2141,Z3424,Z4071⟩,⟨(R (R Z969 u81 81) u91 91),Z2394,Z3713,(R Z4151 u48 48)⟩,⟨(R Z1468 u25 25),(R u124 Z2693 124),Z3900,(R Z1468 u25 25)⟩⟩,⟨⟨(R u71 Z370 71),Z1842,(R Z3180 u64 64),(R Z4001 u93 93)⟩,⟨(R u7 Z720 7),(R (R Z2222 u105 105) u123 123),Z3505,Z4092⟩,⟨Z1028,Z2541,Z3776,Z1028⟩,⟨(R u90 Z1538 90),Z2765,(R Z3925 u48 48),(R u90 Z1538 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1571,Z2824,Z3948⟩,⟨(R Z488 u73 73),(R u101 Z1932 101),(R u128 (R u124 Z3297 124) 128),(R Z4041 u91 91)⟩,⟨Z864,(R u124 Z2268 124),Z3591,(R Z4118 u48 48)⟩,⟨Z1189,(R (R Z2642 u113 113) u123 123),Z3832,Z1189⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1678 1) 37),(R u57 Z2916 57),Z3966⟩,⟨Z553,(R Z2033 u48 48),Z3335,(R (R Z4058 u48 48) u93 93)⟩,⟨(R u90 Z908 90),Z2349,Z3658,Z4136⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R u124 Z2675 124),Z3878,(R (R (R u90 Z1340 90) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z1765,(R u57 Z3014 57),Z3987⟩,⟨Z652,(R (R Z2166 u105 105) u122 122),Z3434,Z4075⟩,⟨Z991,(R Z2406 u48 48),Z3721,Z4156⟩,⟨Z1500,(R u37 Z2710 37),(R Z3906 u91 91),Z1500⟩⟩,⟨⟨Z440,Z1860,(R Z3184 u64 64),Z4006⟩,⟨(R u71 Z736 71),Z2232,Z3512,Z4096⟩,⟨Z1080,Z2563,Z3783,Z1080⟩,⟨(R u90 Z1545 90),Z2770,Z3929,(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1611,Z2859,Z3952⟩,⟨Z499,(R u37 (R u7 Z1962 7) 37),(R u128 (R u124 Z3307 124) 128),(R Z4045 u91 91)⟩,⟨Z876,(R u37 Z2285 37),Z3615,Z4122⟩,⟨Z1196,Z2647,Z3839,Z1196⟩⟩,⟨⟨Z179,Z1726,(R u57 Z2921 57),(R Z3973 u48 48)⟩,⟨Z567,(R u57 Z2074 57),Z3382,(R Z4063 u93 93)⟩,⟨Z921,Z2365,Z3668,Z4141⟩,⟨(R Z1364 u25 25),(R u124 Z2681 124),Z3882,(R Z1364 u25 25)⟩⟩,⟨⟨(R u7 Z339 7),Z1791,(R u57 Z3106 57),Z3991⟩,⟨Z694,Z2191,Z3446,Z4080⟩,⟨Z996,Z2465,Z3746,Z4161⟩,⟨Z1508,(R u101 Z2729 101),Z3910,Z1508⟩⟩,⟨⟨Z451,Z1869,Z3225,Z4011⟩,⟨Z764,(R u124 Z2252 124),Z3525,Z4102⟩,⟨Z1127,Z2567,Z3789,Z1127⟩,⟨Z1554,Z2776,Z3935,Z1554⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1562,Z2806,Z3940⟩,⟨Z479,(R u37 Z1906 37),(R Z3235 u64 64),(R (R Z4034 u91 91) u93 93)⟩,⟨Z797,Z2260,Z3572,Z4108⟩,⟨(R u71 Z1161 71),Z2607,Z3823,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1630 u64 64),(R Z2881 u64 64),Z3958⟩,⟨Z515,(R u101 (R u71 Z1997 71) 101),Z3319,(R Z4051 u93 93)⟩,⟨(R u90 Z901 90),(R u101 Z2304 101),Z3635,Z4129⟩,⟨Z1201,Z2654,Z3866,Z1201⟩⟩,⟨⟨Z188,Z1734,(R u57 Z2951 57),Z3979⟩,⟨(R Z596 u92 92),Z2138,Z3390,Z4068⟩,⟨Z938,Z2375,Z3707,(R Z4147 u48 48)⟩,⟨Z1400,Z2689,Z3895,Z1400⟩⟩,⟨⟨(R u71 Z366 71),Z1818,(R u57 Z3123 57),Z3997⟩,⟨(R u7 Z714 7),(R (R Z2219 u105 105) u123 123),Z3481,(R Z4089 u48 48)⟩,⟨(R Z1021 u92 92),(R u57 Z2493 57),Z3757,(R Z1021 u92 92)⟩,⟨Z1516,Z2760,Z3922,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1566,Z2813,Z3945⟩,⟨(R u90 Z483 90),(R u37 Z1912 37),(R u128 (R u124 Z3291 124) 128),(R Z4038 u91 91)⟩,⟨(R u1 Z823 1),Z2264,Z3578,Z4113⟩,⟨Z1184,Z2619,Z3828,Z1184⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u1 Z1666 1) 37),Z2889,(R Z3963 u91 91)⟩,⟨Z546,Z2023,Z3325,(R Z4055 u93 93)⟩,⟨(R u90 Z905 90),Z2346,Z3652,(R Z4133 u48 48)⟩,⟨Z1220,Z2663,Z3875,Z1220⟩⟩,⟨⟨Z290,Z1758,(R u57 Z3011 57),Z3984⟩,⟨Z609,Z2142,Z3425,(R Z4072 u48 48)⟩,⟨Z970,Z2395,Z3716,(R Z4152 u48 48)⟩,⟨(R Z1469 u25 25),Z2696,Z3901,(R Z1469 u25 25)⟩⟩,⟨⟨(R u1 Z392 1),Z1844,(R Z3181 u64 64),Z4002⟩,⟨(R u7 Z723 7),Z2223,Z3508,Z4093⟩,⟨Z1032,Z2551,Z3778,Z1032⟩,⟨(R u90 Z1539 90),Z2766,(R Z3926 u48 48),(R u90 Z1539 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1572,Z2829,Z3949⟩,⟨Z493,(R u101 Z1936 101),(R u128 (R u124 Z3301 124) 128),(R Z4042 u91 91)⟩,⟨Z865,(R u124 Z2269 124),Z3596,(R Z4119 u48 48)⟩,⟨Z1191,(R (R Z2644 u113 113) u123 123),Z3833,Z1191⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1692 65) 101),(R u57 Z2917 57),Z3968⟩,⟨Z555,Z2061,Z3337,(R Z4059 u93 93)⟩,⟨(R u90 Z910 90),(R Z2351 u48 48),Z3663,Z4138⟩,⟨Z1349,Z2676,Z3879,Z1349⟩⟩,⟨⟨(R u71 Z332 71),Z1773,(R u57 Z3015 57),Z3988⟩,⟨Z656,(R (R Z2167 u105 105) u122 122),Z3439,Z4077⟩,⟨Z992,Z2414,Z3722,Z4157⟩,⟨Z1502,(R u37 Z2712 37),(R Z3907 u93 93),Z1502⟩⟩,⟨⟨Z441,Z1865,(R u128 Z3199 128),Z4008⟩,⟨(R u71 Z749 71),Z2238,Z3515,Z4099⟩,⟨Z1082,Z2564,Z3784,Z1082⟩,⟨Z1546,Z2771,Z3930,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1617,Z2860,(R Z3953 u48 48)⟩,⟨Z500,(R u37 (R u7 Z1971 7) 37),(R u128 (R u124 Z3308 124) 128),(R Z4046 u91 91)⟩,⟨Z877,(R u37 Z2287 37),Z3616,Z4123⟩,⟨Z1197,Z2648,Z3840,Z1197⟩⟩,⟨⟨Z181,Z1728,(R u57 Z2923 57),Z3974⟩,⟨Z568,(R u57 Z2076 57),Z3384,(R Z4064 u93 93)⟩,⟨Z922,Z2366,Z3670,Z4142⟩,⟨(R Z1365 u25 25),(R u124 Z2682 124),Z3883,(R Z1365 u25 25)⟩⟩,⟨⟨(R u7 Z340 7),Z1799,(R u57 Z3110 57),(R Z3992 u48 48)⟩,⟨Z703,Z2193,Z3449,Z4084⟩,⟨(R Z1017 u92 92),(R u128 Z2475 128),Z3752,Z4163⟩,⟨Z1509,Z2753,Z3915,Z1509⟩⟩,⟨⟨Z453,(R u37 (R Z1888 u5 5) 37),Z3231,Z4012⟩,⟨Z770,Z2253,Z3530,Z4103⟩,⟨Z1128,(R (R Z2588 u113 113) u122 122),Z3791,Z1128⟩,⟨Z1556,Z2783,Z3936,Z1556⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2206298 ok2206298)
