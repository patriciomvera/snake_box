import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 286739) (lf 8855301943827497320592) (lf 140202699612319) (lf 3359079)) (node (lf 46731190542357) (lf 69823350956079) (lf 7449960491) (lf 109961363914776)) (node (lf 14966595743) (lf 876621) (lf 139104060407996) (lf 12080578612)) (node (lf 26940786663433) (lf 53332287348761) (lf 3424553) (lf 17046683727))) (node (node (lf 1122313) (lf 12282405017) (lf 1876131) (lf 3375481)) (node (lf 118209782161559) (lf 9371810785588483047582) (lf 130307900350637) (lf 10469629980)) (node (lf 53330676293661) (lf 15906513101) (lf 16175079617) (lf 12482797626)) (node (lf 102816082665643) (lf 119311441666201) (lf 3473719) (lf 139652339056726))) (node (node (lf 9887797121270329483268) (lf 35738222026805) (lf 1612349146650951718) (lf 3539327)) (node (lf 32437539397651) (lf 55530236715013) (lf 62129856897071) (lf 123156577386536)) (node (lf 11476983971) (lf 53331750395921) (lf 3227913) (lf 123158187999296)) (node (lf 8707709976289488486540) (lf 53332555702301) (lf 3227973) (lf 138554572243056))) (node (node (lf 2214731789) (lf 139100906021021) (lf 66527500738633) (lf 14362001415)) (node (lf 85837127663781805736280076) (lf 1035945575865442438) (lf 16175177905) (lf 11543707692)) (node (lf 125906229502117) (lf 1761367) (lf 3424537) (lf 126457259802696)) (node (lf 35737416605737) (lf 139103053652125) (lf 3359063) (lf 35737416605737)))) (node (node (node (lf 2483101701) (lf 1387141674136010772) (lf 53332690051161) (lf 3539303)) (node (lf 117110136316053) (lf 69823216705591) (lf 16040943787) (lf 123155503644696)) (node (lf 14966579351) (lf 1794253) (lf 210015244632126) (lf 105565330604086)) (node (lf 10920940892388331929636) (lf 53332287332425) (lf 3195179) (lf 125358553464916))) (node (node (lf 40134926016521) (lf 12148088985) (lf 128658297356450) (lf 3506553)) (node (lf 7896026205551489900678) (lf 11806208975238779502624) (lf 139104396091597) (lf 10469965852)) (node (lf 53330676293649) (lf 15906611405) (lf 3227907) (lf 116560715481146)) (node (lf 129205167022243) (lf 1008925627905638600) (lf 3391803) (lf 15033368672))) (node (node (lf 647185) (lf 33539064504349) (lf 66527500755045) (lf 11275395112)) (node (lf 120407194837147) (lf 117111747322053) (lf 69826438291503) (lf 138549740404776)) (node (lf 24741763391523) (lf 101553310987325458780586000) (lf 3244301) (lf 12885884992)) (node (lf 7449485359) (lf 139103322218715) (lf 3424585) (lf 139654889193596))) (node (node (lf 5435957257) (lf 103915996946589) (lf 66528037642281) (lf 15301640199)) (node (lf 121506572181645) (lf 48933703852041) (lf 991317) (lf 102266661453876)) (node (lf 30239321546787) (lf 1540279456911376406) (lf 3244315) (lf 139651399532616)) (node (lf 62126769446957) (lf 69825498701915) (lf 3539287) (lf 62126769446957)))) (node (node (node (lf 73735) (lf 103366241058964) (lf 12986944728738600517664) (lf 3285391)) (node (lf 30238247673875) (lf 69823216672799) (lf 62129722662957) (lf 138548666662936)) (node (lf 35736342749209) (lf 1679437) (lf 140203706269886) (lf 116560447045686)) (node (lf 8560081976655523119240) (lf 66526963769417) (lf 3457327) (lf 138552693194836))) (node (node (lf 110512261243017) (lf 1531963) (lf 1892455) (lf 3391869)) (node (lf 10330573015638421438472) (lf 1441187619047604256) (lf 130307497500845) (lf 98967321215016)) (node (lf 8265006124671624773784) (lf 778319) (lf 3375365) (lf 131953878499386)) (node (lf 90671650296583557193433100) (lf 14832853147) (lf 3408193) (lf 131956697071716))) (node (node (lf 1187975) (lf 68723839311917) (lf 62129454243913) (lf 12214919222)) (node (lf 119857371906203) (lf 1630279) (lf 62129856716849) (lf 102266124582956)) (node (lf 55528088969221) (lf 12544200349672429617172) (lf 3260687) (lf 14362001475)) (node (lf 91277957943850287122169894) (lf 123709890928845) (lf 3244363) (lf 91277957943850287122169894))) (node (node (lf 10805715085) (lf 1564735) (lf 132506789404873) (lf 983047)) (node (lf 2214846491) (lf 99135754527527676485861384) (lf 1024053) (lf 12080242740)) (node (lf 56628540153895) (lf 122060287959190) (lf 3522847) (lf 15033172047)) (node (lf 62125695639569) (lf 69825498701855) (lf 3375457) (lf 62125695639569)))) (node (node (node (lf 1122439) (lf 170427993604118) (lf 15101272225) (lf 3457393)) (node (lf 47832446984211) (lf 140200551866551) (lf 110016824881924623630630956) (lf 102265050841116)) (node (lf 35736342732825) (lf 5436448781) (lf 17114734817) (lf 12214796342)) (node (lf 32438747488291) (lf 123709622509781) (lf 3506485) (lf 126458199326806))) (node (node (lf 24740957921293) (lf 104466222637226) (lf 1612349146718330950) (lf 3408255)) (node (lf 14563942553) (lf 581699) (lf 62129856929895) (lf 109962437656616)) (node (lf 1335331) (lf 1827023) (lf 3547567) (lf 12885549120)) (node (lf 90673421238059478307602444) (lf 53332555817045) (lf 3522881) (lf 131956831289446))) (node (node (lf 1433735) (lf 103916399665309) (lf 57731273269289) (lf 13422878792)) (node (lf 51131384569877) (lf 98531217821735768159698950) (lf 13577312605488242360368) (lf 117659287601196)) (node (lf 125905692565667) (lf 120960776315028) (lf 3277079) (lf 116561655005256)) (node (lf 1450033) (lf 139103322218653) (lf 3342673) (lf 1450033))) (node (node (lf 15944596496403) (lf 69823350956091) (lf 1049465172316979368) (lf 17046757502)) (node (lf 6375596055) (lf 8560262142083443769540) (lf 206716307046488) (lf 123157382692916)) (node (lf 127005875298467) (lf 53332287348821) (lf 3211559) (lf 16107823216)) (node (lf 132503030849709) (lf 123710025195735) (lf 3490145) (lf 132503030849709))))) (node (node (node (node (lf 9518817198302440767492) (lf 8855301943827497287824) (lf 9371954918371161129118) (lf 3424615)) (node (lf 46730922074117) (lf 69823350956063) (lf 1630363545496281130) (lf 10201194520)) (node (lf 10671579287) (lf 745551) (lf 2089087) (lf 138550545711156)) (node (lf 57727649128487) (lf 66526426882121) (lf 3457321) (lf 17047347326))) (node (node (lf 13745036271621) (lf 12282306713) (lf 1925351) (lf 3424633)) (node (lf 118209782210711) (lf 1581121) (lf 139104127639725) (lf 117658213859356)) (node (lf 35736342700049) (lf 14832738501) (lf 139654084690112) (lf 109963645616186)) (node (lf 102815948431523) (lf 123709622493385) (lf 3506487) (lf 125359358771296))) (node (node (lf 95118293082253) (lf 35738222026797) (lf 1071984270166769830) (lf 10201653272)) (node (lf 50031738724379) (lf 55531042086981) (lf 69826572574767) (lf 125355600674856)) (node (lf 1368227) (lf 62128917192777) (lf 3326217) (lf 125357211287616)) (node (lf 8707709974640019669132) (lf 68725987057693) (lf 3211591) (lf 139654083887216))) (node (node (lf 5435957261) (lf 106115557138605) (lf 66527500738601) (lf 14362402902)) (node (lf 85837127663781805736230924) (lf 1646665) (lf 8892402629997261095088) (lf 138550008840236)) (node (lf 1026915284316102818) (lf 52232641372183) (lf 3473689) (lf 131954818023496)) (node (lf 26941055115281) (lf 8265136760400524181660) (lf 3424599) (lf 26941055115281)))) (node (node (node (lf 4630585349) (lf 12685058197) (lf 53332690018337) (lf 3457387)) (node (lf 117110136348821) (lf 69823216705583) (lf 1925291) (lf 125354526933016)) (node (lf 14966841503) (lf 1925325) (lf 210015244501054) (lf 109963377180726)) (node (lf 10920940888539839889416) (lf 66526963769429) (lf 3309867) (lf 126458065109076))) (node (node (lf 40134926082057) (lf 105565331554472) (lf 13134568226422339960868) (lf 3539321)) (node (lf 1253401) (lf 1441187619047702576) (lf 139104396091565) (lf 138548935098396)) (node (lf 87046200935750735069642768) (lf 15906480269) (lf 3252619) (lf 117660227125306)) (node (lf 1053937981860438178) (lf 1008925627905540248) (lf 3522875) (lf 138553498501216))) (node (node (lf 647199) (lf 35738221977645) (lf 57731273498697) (lf 11543830572)) (node (lf 120409073885339) (lf 125908377215173) (lf 110620845065368920025317422) (lf 139649252048936)) (node (lf 29140078370853) (lf 101553901283135817486237712) (lf 3162383) (lf 138551351017536)) (node (lf 3154468903) (lf 139103053766869) (lf 3457353) (lf 3154468903))) (node (node (lf 5436088337) (lf 139100905971885) (lf 62129453998121) (lf 15301927012)) (node (lf 8117414157133615939732) (lf 99135754527527676485877828) (lf 991285) (lf 105565196386356)) (node (lf 56627600613411) (lf 12617996333166656798742) (lf 3277083) (lf 14227767375)) (node (lf 62125695672337) (lf 53332690034719) (lf 3195229) (lf 62125695672337)))) (node (node (node (lf 188423) (lf 1499191) (lf 12986944728738600452128) (lf 3342703)) (node (lf 30238650343447) (lf 106115691405495) (lf 62129722466349) (lf 92369446043676)) (node (lf 53328528793625) (lf 5436448837) (lf 17114833137) (lf 117659958689846)) (node (lf 1400875) (lf 53332287234073) (lf 3178801) (lf 139652204838996))) (node (node (lf 1155085) (lf 1414164371881812010) (lf 61029942616103) (lf 3416479)) (node (lf 88520954929301) (lf 1441187618913386528) (lf 139104127393965) (lf 100066832859176)) (node (lf 8265006124671624773776) (lf 909391) (lf 3449251) (lf 12483231802)) (node (lf 90673421238059478307651620) (lf 14967070875) (lf 3440961) (lf 15301804132))) (node (node (lf 1302673) (lf 68723839311901) (lf 62129454243881) (lf 12483354682)) (node (lf 1286173) (lf 56630687899719) (lf 13577312605488510992464) (lf 105564659515436)) (node (lf 88255274414894044026257412) (lf 121510599237781) (lf 3293455) (lf 15301640259)) (node (lf 11745452199) (lf 139103322218709) (lf 3342667) (lf 11745452199))) (node (node (lf 1543675923) (lf 35738356244535) (lf 132506789388489) (lf 1106040)) (node (lf 2214846487) (lf 114912455614661) (lf 827477) (lf 13893009460)) (node (lf 56628540137507) (lf 118761685827734) (lf 3178785) (lf 15301640271)) (node (lf 62126769446929) (lf 69825364451415) (lf 3408225) (lf 62126769446929)))) (node (node (node (lf 1237127) (lf 104465886920854) (lf 8302034753247350751392) (lf 3482023)) (node (lf 47832447049751) (lf 140200551866543) (lf 110016824881924623227781164) (lf 105563585773596)) (node (lf 53328528777241) (lf 6241755205) (lf 16980517089) (lf 138550679928886)) (node (lf 10994520702001000833058) (lf 119311441764553) (lf 3359031) (lf 131955757547606))) (node (node (lf 24740957888517) (lf 104466222637210) (lf 1612349146718330918) (lf 3441023)) (node (lf 7969714099905612644488) (lf 1613893) (lf 69826572574827) (lf 11274936360)) (node (lf 2886000675) (lf 1712209) (lf 3383707) (lf 13893107776)) (node (lf 130303739076749) (lf 53332555816989) (lf 3547567) (lf 15436021862))) (node (node (lf 1433759) (lf 139100906021045) (lf 66528037642341) (lf 1695879)) (node (lf 85835946946058649289785356) (lf 127008023060679) (lf 13577312604388730732592) (lf 123156845821996)) (node (lf 125906229436579) (lf 118761551593620) (lf 3326231) (lf 117661166649416)) (node (lf 35737416622125) (lf 139103053717709) (lf 3375445) (lf 35737416622125))) (node (node (lf 46730922074131) (lf 35738356211759) (lf 1080992018976014504) (lf 92369177608216)) (node (lf 86441664369572614550798358) (lf 8560226109437932765320) (lf 2072701) (lf 125356405981236)) (node (lf 8486285992611741450374) (lf 48934106603545) (lf 3309863) (lf 983119)) (node (lf 97318390276241) (lf 123710025195679) (lf 3514795) (lf 97318390276241))))) (node (node (node (node (lf 1335431) (lf 1482805) (lf 9371954918370892693662) (lf 3457383)) (node (lf 83418980840616371656237074) (lf 34638576148527) (lf 1941739) (lf 116558433779736)) (node (lf 12819095707) (lf 876623) (lf 69826438225983) (lf 139650057355316)) (node (lf 57727112241161) (lf 48934106505241) (lf 3522857) (lf 117661971955796))) (node (node (lf 22541666164741) (lf 12953493673) (lf 1892515) (lf 3449251)) (node (lf 819742003801809030) (lf 35738356260913) (lf 139104396091621) (lf 123155772080156)) (node (lf 53328528744465) (lf 15906480325) (lf 3162371) (lf 12482895930)) (node (lf 129205167038635) (lf 123709622493337) (lf 3522871) (lf 126458870415456))) (node (node (lf 112711552966797) (lf 35738222026781) (lf 1908841) (lf 10469212167)) (node (lf 10404369013426501148690) (lf 97926681115943860034904130) (lf 69826438324327) (lf 126455112319016)) (node (lf 1400995) (lf 53331750363153) (lf 3178765) (lf 126456722931776)) (node (lf 8707709976289488437388) (lf 105181121517887267174711324) (lf 3227975) (lf 16912449656))) (node (node (lf 2214731785) (lf 139101174472885) (lf 57731139051561) (lf 15033171975)) (node (lf 121506572230805) (lf 44535120453641) (lf 1024121) (lf 139649520484396)) (node (lf 1026919682362613922) (lf 1540282755513507910) (lf 3490073) (lf 13422755912)) (node (lf 62125695672361) (lf 1826911) (lf 3473751) (lf 62125695672361)))) (node (node (node (lf 4630618117) (lf 12148056213) (lf 53332689952801) (lf 3195245)) (node (lf 116558702772373) (lf 69823216705567) (lf 1941613) (lf 131951596797976)) (node (lf 1318945) (lf 1925339) (lf 1720444884026638398) (lf 12214460470)) (node (lf 10920940892388331929608) (lf 53332287332377) (lf 3391789) (lf 131955623329876))) (node (node (lf 79791760533807327459983364) (lf 105565331456152) (lf 130307497435301) (lf 3187075)) (node (lf 10330573015638421454868) (lf 1441187619047702560) (lf 139104127590605) (lf 139648446742556)) (node (lf 106113677893785) (lf 663631) (lf 3293443) (lf 123157785346106)) (node (lf 1417261) (lf 1794139) (lf 3350935) (lf 139653010145376))) (node (node (lf 647215) (lf 35738221977629) (lf 57731273498665) (lf 12080701492)) (node (lf 120409073901723) (lf 125908377247941) (lf 1974385) (lf 98967589650476)) (node (lf 55528357437477) (lf 8855446076609906966672) (lf 3211535) (lf 139650862661696)) (node (lf 7449468971) (lf 121510733455517) (lf 3490121) (lf 7449468971))) (node (node (lf 5436219409) (lf 139100905971869) (lf 66527500509225) (lf 15436144742)) (node (lf 8117414155484147122316) (lf 99135754527523827993837576) (lf 1024101) (lf 12080144436)) (node (lf 30239724216359) (lf 122060287959238) (lf 3391773) (lf 14228774996)) (node (lf 35737416572945) (lf 69825498701911) (lf 3318163) (lf 35737416572945)))) (node (node (node (lf 319495) (lf 170428463505446) (lf 12986944728738332016672) (lf 3375473)) (node (lf 47830836387863) (lf 105015911309487) (lf 59930162339885) (lf 98966515908636)) (node (lf 53330676293663) (lf 6241787981) (lf 17114833121) (lf 123157516910646)) (node (lf 32438613270563) (lf 66526963769369) (lf 3309873) (lf 123159664394326))) (node (node (lf 15944059559941) (lf 1414164371881811994) (lf 57731273252903) (lf 3359103)) (node (lf 10268893333) (lf 1581247) (lf 8855504637150434525356) (lf 102265856147496)) (node (lf 8265006124671624741008) (lf 1712335) (lf 3457285) (lf 139650460008506)) (node (lf 90673421184014633310388236) (lf 122060556427418) (lf 3473729) (lf 138553766936676))) (node (node (lf 1433745) (lf 139101174472891) (lf 66527500755017) (lf 12885426183)) (node (lf 51129237069845) (lf 98530627489893313900199942) (lf 13577312605488510992432) (lf 13892943916)) (node (lf 99517145063587) (lf 120960776315076) (lf 3326223) (lf 983107)) (node (lf 12819226795) (lf 123709890928797) (lf 3178833) (lf 12819226795))) (node (node (lf 1812127763) (lf 35738356244527) (lf 132506789388457) (lf 16912449543)) (node (lf 2080595991) (lf 110514274869385) (lf 827445) (lf 116560312827956)) (node (lf 56628540203047) (lf 122060220711062) (lf 3178789) (lf 15302516836)) (node (lf 91882494582086001678942224) (lf 69825364418591) (lf 3440993) (lf 91882494582086001678942224)))) (node (node (node (lf 1368199) (lf 12953510069) (lf 1892581) (lf 3539313)) (node (lf 84023517438318590189256710) (lf 140200551866527) (lf 139104396091627) (lf 10469531676)) (node (lf 35736342732817) (lf 5167947789) (lf 16980517057) (lf 139650191573046)) (node (lf 10994736874783114616866) (lf 119311441764505) (lf 3408183) (lf 14362280022))) (node (node (lf 42334217805837) (lf 103366643761306) (lf 1612345848116068390) (lf 3473791)) (node (lf 1269787) (lf 55530505183301) (lf 62129856929839) (lf 116559507521576)) (node (lf 11476967587) (lf 53331750395977) (lf 3178761) (lf 116561118134336)) (node (lf 6936768500368374268044) (lf 53332555767885) (lf 3178821) (lf 139653412798566))) (node (node (lf 927837191354318982) (lf 103916399599773) (lf 62129454227529) (lf 14227767303)) (node (lf 85837127537679366701088780) (lf 963883583378350214) (lf 16175194349) (lf 125355869110316)) (node (lf 99517413531813) (lf 120960574849172) (lf 3375385) (lf 123158724870216)) (node (lf 35737416622121) (lf 121510330736797) (lf 3391829) (lf 35737416622121))) (node (node (lf 15944596496389) (lf 35738356211743) (lf 1925227) (lf 98966247473176)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 1711436585126035516) (lf 126455917625396)) (node (lf 1384489) (lf 53332287348809) (lf 3326247) (lf 1695864)) (node (lf 132503030833321) (lf 140202833862871) (lf 3539297) (lf 132503030833321))))) (node (node (node (node (lf 1327238) (lf 33538661720085) (lf 1843297) (lf 3506535)) (node (lf 117108525703317) (lf 34638576148511) (lf 15906726059) (lf 117657945423896)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 210015244632158) (lf 102266795671606)) (node (lf 26940786647049) (lf 66526426882073) (lf 3162411) (lf 123159530176596))) (node (node (lf 22541666230281) (lf 12953493657) (lf 1925283) (lf 3473785)) (node (lf 963857191877664902) (lf 35738356260897) (lf 132507057823917) (lf 125354795368476)) (node (lf 53330676293657) (lf 13758931085) (lf 3195139) (lf 13893058618)) (node (lf 129205167055019) (lf 119311307448473) (lf 3359035) (lf 131956428636256))) (node (node (lf 112160656195725) (lf 68723839311931) (lf 62129454243941) (lf 10470088732)) (node (lf 102815008792731) (lf 97926090784102505085681668) (lf 69826438324271) (lf 11275272232)) (node (lf 1351717) (lf 62128917192721) (lf 3195149) (lf 131954281152576)) (node (lf 3288719399) (lf 123709890978005) (lf 3342663) (lf 17046683768))) (node (node (lf 3288473609) (lf 139101174472861) (lf 66528037642313) (lf 15033491552)) (node (lf 88521223348365) (lf 44535120437257) (lf 991333) (lf 100067638165556)) (node (lf 1368103) (lf 1540282755513507862) (lf 3522841) (lf 138551887888456)) (node (lf 35737416605713) (lf 53332690034775) (lf 3490135) (lf 35737416605713)))) (node (node (node (lf 78582687194285503361908741) (lf 103915996881045) (lf 12986944728738600517712) (lf 3211631)) (node (lf 1237015) (lf 69823216672815) (lf 62129722712109) (lf 10201530392)) (node (lf 18144022470681) (lf 128657491869900) (lf 17114587327) (lf 13893025846)) (node (lf 10920940892388331913224) (lf 66526426865689) (lf 3522861) (lf 14228062292))) (node (node (lf 79791760605864921497911300) (lf 105565197238424) (lf 1062977070777794724) (lf 3219847)) (node (lf 10330573015638421454856) (lf 11806208975238779502624) (lf 139104127590573) (lf 94569274638376)) (node (lf 123705863938201) (lf 647239) (lf 3350935) (lf 125356808634426)) (node (lf 33538393350181) (lf 14967087323) (lf 3375425) (lf 126459138850916))) (node (node (lf 9961593105864873607174) (lf 35738221912093) (lf 66528037642343) (lf 12214255623)) (node (lf 102265185861787) (lf 125358017413317) (lf 62129856946257) (lf 100067101294636)) (node (lf 55528894308389) (lf 1744981) (lf 3244303) (lf 14227767363)) (node (lf 7449468967) (lf 139103053766813) (lf 3195211) (lf 7449468967))) (node (node (lf 9731940489) (lf 139100905906333) (lf 132506789404901) (lf 16107233392)) (node (lf 8117414157133615890572) (lf 99135754527527676485877768) (lf 1024085) (lf 109963242962996)) (node (lf 56628003282983) (lf 999917878962077846) (lf 3522845) (lf 14362001487)) (node (lf 62126769446953) (lf 53332690001951) (lf 3342687) (lf 62126769446953)))) (node (node (node (lf 581639) (lf 170428463505430) (lf 12986944727638820388896) (lf 3441009)) (node (lf 47832447000599) (lf 105015911309471) (lf 68726792233005) (lf 100066027552796)) (node (lf 18143888220177) (lf 7315529805) (lf 17114833089) (lf 125356540198966)) (node (lf 58827831877675) (lf 66526426767385) (lf 3391797) (lf 125358687682646))) (node (node (lf 42332338626565) (lf 11584834534455803985946) (lf 61029808136231) (lf 3383707)) (node (lf 14563877013) (lf 565315) (lf 1957999) (lf 105564391079976)) (node (lf 8265006124671490523280) (lf 1695943) (lf 3482023) (lf 109964048269376)) (node (lf 90673421238059478307651596) (lf 1810525) (lf 3506497) (lf 139653278580836))) (node (node (lf 1302663) (lf 103916399665325) (lf 66527500754985) (lf 12886007872)) (node (lf 33537319477269) (lf 98531217785703672605851654) (lf 13577312605488510795824) (lf 116559775957036)) (node (lf 99517413499043) (lf 990910679573102740) (lf 3195157) (lf 13422420040)) (node (lf 16040452267) (lf 139103322218701) (lf 3211601) (lf 16040452267))) (node (node (lf 1220629) (lf 35738356244511) (lf 128108474212521) (lf 16912539772)) (node (lf 4228112411) (lf 128107668906183) (lf 696373) (lf 117659824472116)) (node (lf 88859811084653856798556166) (lf 1777753) (lf 3195173) (lf 16107044943)) (node (lf 97318524526761) (lf 105784551419033653416149022) (lf 3473761) (lf 97318524526761)))) (node (node (node (lf 1630343) (lf 12282405033) (lf 1925349) (lf 3252619)) (node (lf 84023517546408279781031942) (lf 9371810785588751483038) (lf 139104127639781) (lf 109961632350236)) (node (lf 53328528777233) (lf 14832771277) (lf 16980385985) (lf 105565599039546)) (node (lf 10994736881380318601250) (lf 123709622509769) (lf 3424567) (lf 138552827412566))) (node (node (lf 9887797112474236461060) (lf 1548349) (lf 13208364209916567142438) (lf 3506559)) (node (lf 32437673631771) (lf 55531042054213) (lf 69826572574823) (lf 117659019165736)) (node (lf 1351843) (lf 62128917192781) (lf 3211529) (lf 117660629778496)) (node (lf 8707709976289488486564) (lf 53332555767837) (lf 3195205) (lf 16107110512))) (node (node (lf 1187857) (lf 139100906021037) (lf 62129454227497) (lf 14228185172)) (node (lf 85837127663781805736280084) (lf 1035941177416278150) (lf 16175177961) (lf 131952938975276)) (node (lf 125906229469349) (lf 990910679573102740) (lf 3408153) (lf 125357748158536)) (node (lf 62125695688745) (lf 139103053717661) (lf 3539285) (lf 62125695688745))) (node (node (lf 29139004497941) (lf 69823350956087) (lf 7315742763) (lf 105563317338136)) (node (lf 12819112095) (lf 647245) (lf 16980353213) (lf 131953475846196)) (node (lf 57727112241189) (lf 66526963769431) (lf 3375401) (lf 16912449615)) (node (lf 132503030833297) (lf 140202699612375) (lf 3391845) (lf 132503030833297))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x119c299448984861fd2201c4a311cd05de00a817686970cb41a542c5856e0b121fbc33309950d2619883f6858f0adc163402f802200ba016c01100590b6600b82d885af005c16b42d5802e0b5219ac32d0691027e009809e813b004c04e431f866a0c7a1a6c3350699029e00d80a6814b006c05240a9803602a20bdc01d02f50ce619c8402880b0ce420241d783ae122231bc0e511b1041e19c81068c1f006c40b45518aa2013a2e7c6370ff5149e29380028b57118c23487b08b4f16ec2d544b18c6e169a0fcc1ff03f20172250c4b109420c3a183c3070996173c317860e8e4f208431046018c6e180421c46538e4e194a0d0c25d0341129e253842e8ae715cc0274611883a19b22b9c54b0c5a15ca2bbc62f0aed15463088550863f0c7c1a6492b82ce12dc221468987160e3c34448198c6e2062494c1a504710c8e336800685f30c8c18f82f88ec306a411e46c58ec211b422a86c48ec31ae422b8760923f247c3a149278036001a492c41d0f45248e0478370924310743cc46538ca6017248fc41d0e892476047891b87ca0dc2244c489035524661f383648a4b18b429280028b83187c2e045418c3e150248bc3df06b9174e2e98306922b095c1084913873622ba488c4e90f25243e2758704921b0e6c1ac490b87960ed2484c34505dd241e27287c88c4707844444533868613e42998622920b09cc15487f3120514ae04980910a55240e04b821692030b4c21e45618c4a15822b3c0970ac914e629c856691ff07a4444454d8a9a013a3eec2d3087114ee29d80970fb922362d9859f11c1160e44685828a6f14dc2c148fd8242222644484f88fcb1f940c745818c4a160247dc161042123ce04088f291f3063c15887e58fca160247bc24511ed17462e8830691ef046415648f587120afc1a848f3823623c601580b091df0cac07748ed84860aaa475c08f11150a160b682850429159627c80ad0c5217ec2b248e98fca1582473c25f034a070a472c39109f1238e1cb84f891c305c410a48df8026005410c48dd889a05c40c448db87960d722f0c6370bc123661d880d091af0b341aa48d589ce1a9c32387ec8767109400341f3893a04de254830e826307cc1a384da80cf04c4029813680cb019c03282b0820f041c1d98402829f1c040a787b291a71e3428d878691a30a2410b4295834608e20d0c1a100ba031e0638297047506860d08294919f12fc26948cd85b60dd2465c5cf060d23261398234918f022c4574295852a08e2462c4e50e05230e0d1823c9183021c45741d587da142a07fc23b047a03fc0ea447f836206e423f819e86bf0b2c1af48bf89d21e1a45ec4eb0c9a221a441c4eb110520d641a860091771ecc45cc4f50e0122c633988b10e0122de0d181be916b098411d48b38ce622c63f68878915f0f7c1ac48ad884e0c3a448c8910e01223e44786f509e61bea0eac1d500b922ae27486c69153139c36148a789d61b1a452c45b089e1b0c451c41d0d89228627286c8913f09ac44ec1570421226e27586b0913313a435e48978c92139c3f686c28adb18cc2b6489582be0b2c252842e91272174159489189ee1e3a447c4f509ee1e22446c5370c4d222e16d837291131f9c15948878fda221627386fa910713a437a488189d21e2243fc4f30f6521f6273868a90f706f40df832b008d21e627a87b290ef13ac3a448758cae1fb2439c4e710e313ac37d456f8a7215ba437c4e90dc117fe31985fe90db147437f4533882e14cc2fa486b827a058a434c7e70561219e20e86fc8b1b18cc2c648658cde001a431c673000d2186273868e8ff31fe42ff485f8c9a001a42ec2090b2e16c242dc64b000d1626317858887f70fec1da4859874e215e165808906b5215634588538c861fb2428c4e90d1d213e3fc856c909b12bc280484b874e1e3a424c65f0eda0172423c657000d211632980069087089c11486b6908308a4363483f87421e7241ec7b10f6a146c3d14809893e202241dc635055d1fd613987f4907320842f8483786460b3a41ac6370c2920ce26084b91063013c183854d0c5e173a417c2ad0fe6085a1eac3d506b120b61e9835890571044414c5b70bf317ec2fc482789aa141c403c8210c2918d640386348c07189430145a58a721692412c3bf1047048420848218c6e18d240fc6030c4a18ea40ec7ef0ebe139c3b2481b8c4a188a40cc6010875166e29d85330b3618d431182150a1210cc27c48178206029240ac0cb0769204e29d85e106cd204608c82b2901f0f7c280480d8c76167e312859e901718ec2f1c6250bc52026256830e900f18dc2d74805870e1d6a401c08b0421200612c82108fff010c0e245558b8e14be027852f0aa91ff61e184108ff718043ed47f98c6616c2318c6330c611fde31b86008feb07840b882a9042a1fce2d787f18c6e166a3f7c6590fdb108400347eb827e10a23f4c2ad0fcf188c3f2c6250b6514ae001804f0a4e18bc2a64529800614ac29445b98a7216e23f1c4e90eb1177631985dc8fc301dc10847df80060c1c294861f0ba11f762cd82168b2f18cc2cb4593809e07d42a5862d0b251f6e0b8843a8fb3026c1f783668faf0cfc1e084168fab0eec1f384108fa70dfc1ca86868fa30b2c1aa47cf8e260dfc38a47b98f721ebc22787b08f73116c22487b88f9b1ccc37087bf0f97090c13981e90555) (q (ReplayFast.packedGroup 6 0x292268c4d10a11168e2d1857106cd081e2c085610162081c0c749b981120d624dbc129056126d6491821693670f2c1ac419d868e0672409c3811196204c2d749ab93561362414c829056126c61a1846b09b126be24884d4935b049c15849ab906a10e2303c4390c0e15c41b2498d83c226324d4c2bb06a9269e251830e934b121425a497992f22112282c3930a0925e64bc87328a0b049c0f7802b068611ac05885630ac2153c2d985f509b20ac4282841492f3139c4bc49a3823602b24c5c82103a91fce169898a8bef23843f982b0855316cc15445358a6a17da4d0c1ef0d0d20de41b83588fcb1f94159499f86ba10b4280499d874e0d6a4cdc27d1333045415649978a9e16d24cac1d3028206aa2a3c27f042d03de06f80e301ee01042a3854c932703f40524991810e0d624c7c2cf06a901f6012807d016126360a688dd0c8e15fa4c5c45902e210f430485a511c12626165835a900f201c269498782e206324c2c1570c0920ce1f68506894f0584253481183de2042087c0bf021e037a19fc4db09aa0d1c19f8832930707544c0c80d120525fe144897d91c2203440b4323883a1084191497988421cba079c0f301f21042078c27701e20ab234ec7170842182a078c0f104690a1e04982868aeb14942ba46458c8a1a74418496983ba0a04155495190ea1d0a4a5c4c70a1124ee0f681230565234e21085e690cb10844324759872e1d623f4c16102b6216a3c3c21102c21b3a327c8df0c9d1ca63b987530cd220c236bc899128d05260a48169031115d62ba815282a300940a8818e8263251c09886d389d21e42143c287042d04c64a389770d0a04c423184570f1210743c541318e5204c411f87870f261b4c3c688d30a3a0e5439e84f904f2049c3f446d3851a133411f87870f260994135873d0da61b5c496894b0f16124449d47878a2e1454289873d0f0e1e341ca89789197049c156428d89d61bd2098c7290a0204c43c9876b0e9e197424684e70f12250425784a5095a1b5c3c6876d03ca0eb44a5873d0a3e1e1c1ca84f90c42189c410854f12a20a34465494b83ca0a8c13c89670a4616bc2d985b51042206c2a7850b09f2136c1f283770676106a3b6c76d061d04c63b5876d0cba145c28a85130e7a1e1c3c681ef072a25e4093896909f2090c12288690c52189c36b827104ea17e42a78501091a12cc251813109b613542a6833f096e16fc28883e50822252c1e2497b90ce1bea09bc779026d045e013811701611de625284ad0ef20c3a09bc7b10eea04da4adc4ab12b51b7e36f84a50db925e623481ef024e2222369c1e503de1b4a4bbc4e9128d25d6069808c92e7047c20b4971828e0622465c4db11960d1c2a6496f848a25b609082ac92d70624004818c897b149c294854d097a17424b4c277022a21a24b3c2790c85062e015818a92cb0ee4208496380260044057495f92be1b924b0c1470421257e44f85e687d70fac20847a78f4e1f0c28d87ac8f4f145428987a692bb0cb419984d886270c54189835092b712bc3d8486988d207bc43484f892b30cb4198841492af1dc428d877692ab1c1428b86ea92a70ccc1988506851b0fc414648cb89b6135419f88ca92a30a2c2618508929f09e4285494d84f2205a4a5c3ad061d0a36146850a904f114c25f8826929312ac28049478f1e080e49f887e80b7016c0298202928b12fc40b880709a9250e21288629283127c28041b7832606da49fc42110c524f613c88f6927710743c445498b82152239dc73b061d24e62d788210a1924de0a5889291eb0a041418530871302041df83890abe177447a493584f20752379c6f3061d24ce09381190d491c3e387830e9263056c423492f84ce03ba405c80b06c924b613c88f3855623b631a881691cf0d1419e87f4919712ec2e54817897e1422402c5310b8a0b5a085c10502160ed23ffc7bb0ff710743d947f587d20fc44184125804e04940584687805611ac0c74681883a1eea32fc4250f75196e44f88628b1702c405680270a55078e0f180390371067619f88308007000c2c5819c8c8f1fc4470464383c223b2319c16d02d214aa279c4f30f6918be26d85810c2d1556197855505b118b60f484da8c4b05340c7461f84ba1ffa2f7c52f0bdd17ee30683870bf5186e30c83950c190fee1fd88050d010fee1c183970d0d0ca6194832506b9033606683c707f5132e1c884ca8c33199c003460d8c86001a305c651000d181632f80068bf7198c00345ed8c8e001a2f5c66b000d179e33c80068b9b192400343378cb60c3a170c33705c10b7619b82dc85bf0cdc16f45ad8cb6001a16cc32f05b10b5e19782d685ab0cbc16a42d985720b6216bc2b905ad0b5615c82d48afb16b42be455b8b5a156a2a1c5ad0a85013e2f6804e800717b400145c58c3e17122e5c62f1195149e31785268b9318bc30645bf8c5e17aa2ddc62f0b7d155e31785568a8f18bc2a345338c5a14ca2c3c62d0b0d03ee2dd80fa8b0b16ec2c2458f8b76163a2d4c6250b91164631985a88ae317ec2f345538bf61732241c61b0905074630d81d0801f186c007454f8c3618622a5c61b0c0914d630d85ca8907182c24141d18b22074207dc57101f5013e2a9804e8a67152c02745318a9e013a007c535001d14b6298800e800714b4001452b802614aa183c333060d0e261c488f28997) (ReplayFast.packedGroup 6 0x14042468523095612a424e8a5704e222d411c80cb03261b54379824b0295295e31585b90c4220840ea8a5694b313ac37b4a578dee074c36c4a5589f213a422b878a8283086c0a08238849304844b782ad04921ba2529c4e90c0929461ce888283a7092c0f082aa82f7086c11c81d302f5293e20f8336949b0ddc27c86d309ca11b41d387669487078415946d389ca1b4a442c2211109217e212885e910b250c5218884949713ac37549e7823e279a524c4eb0df126661418998948f0fb41b24805865e2012522ca0d148123d629888f503ba0ac2506c3cb1419231627588c48fcf1f9c27c46d18db224d43684a4389d6250a520c501147f12ac2914a3d822a104241dc23f0e6609ac12d86e112f2078441d8934947713b43fd4a3992de28de31a8934946b28cc2db85f9082226f41db849894671b843e282ad056609c40f7892908e21262518c3df0a46031c2808405102a07ca49bc1e1126d28be0f98500945b05544314a0d87b6108c18748e588da2392505c6e1141a1aa23acc4710a01187e1ce88c08483014400341ff884e27fa0e1c26f0a02070620f8a2883430f444ff416584c209bc4bc89670dc1010e27d8673040a08fc126824b04821aa43708979038612ac0d081ff0086187c0e081a51452282c0b245498a920b1a1c7c38f0eb11a6625189fe8493092412682410d3128ae25981aa84931c7c124869a94530f3c1f089fe859b107c1664a2787b60c3a230c45b0f6211843b14a258532086a22dc46708b61d7a511c49b06b12886053821a943f11b4231875e943b10942f542cd859a0c3a50dc39f07a61f424d3c3fd134d284e0f78a12943313ec126849b1415285e5078a1587b60f2c20f89fe942711a444445ad83d2271a022c5ad008922b62d688ac838716b40e144a18b5a1282187c5ad061d07e62d681f881ff16b407f41a18b5a068202ec5ad00b90f561ea86a89423097c370447187960f6c4ff42f9884611c416d836d05f20ebc4ff4a0f87361f42506c5ad008a218a505c23f0496213437049498e361c441ef8696924f1eec3ce878f124e1d9224dc78f0d520f7c3e2431588220c5420a44998f8a1b844a487be86031264180849a941309e45044927884a0e6c493888a9413090415645a387da168a503c2730555281609388fe92e701a426c446b868e25ca06cc60f06e9035e06c80d70821081e09381ef08d600ac10389bc94072234155477d827e058a3bac98b0b5d16b63be84e70b5a1dd24f0c15d037d277e139896e92db09344b648dd83c223724d3c39906d9256e0b089149003022c400491d825214ba41cc83906c9230e0f682ae8e0709fc10a45ad884216b212ec5030541052e0f0814b036505661e78814808b070c250825d1186068c022815913c1151e047856489e71fc4410854705b3247428541c3827e128412e88c3034601140ac81c3115a13cc3c8402985b200a2250c25d1186068c0228159134e28044ef870282b3056425081c28e07256c3814909899a242422e86c2808b230c02249a7918609741ef8501115b12cc4d34045808a22b2500c15713a52426484845f08d61d7a484c7b108ca1d8a449c07f0232224a014c0291211238e14482148e1f0f2c1ed870e9187097406588c2899f0fa428384cf081d160e23488e30b061a1a4e1c72703a9267627587188d3b1a7438d495d8422182e0ad860a8477032c11d4487890e08e22acc08b06b9027e2a88559013d15ce3db827f0e2d0f0e1e1812107da0df4041412b8ae604aa154c58105511896232862492b713d43da48e78596267219fc95d067d12f619984bc90270fb440942bd856e0af23fac33111cd1f7619989c2833b0cb40ce43e786620f9a350c3310fe9149615b85248c8b1a843224779888e1f722aac0170aa9127e24f87788dbf256c36f46d58daa0c3a4ffc77d061d0b8600f82e085bf007c16f49fd834a08f24d1c0970702268a4fdc26b04b61b94244873491d323a4056436982e211641b447838f060c3a4fcc6ef13d61bda4fbc5b30561095612a823b11b214024fac93f0f6527ce4a187ba93e308e40d18862900f201c28642f786ea0bdc1b848878c9a221c38049ef918a1c02442c41d11090b7600f82dc93db098428049eb88a212fc30349e9859e0d721a2c3450252105a4f3c34508290b062258900857b0af416087de906f20dc1ad469d89da1a724f2c4ed0e2d20d641a84d489930cec01082fa869b0a04264850886430c841a6485b82aa216a476c8ed055d25d61a7897493c7096c11d49e189da13bc3c449df89e213b437d49dd901a0752399c25b04ca1ccc13c87488207049c4ea40a78206029a4edc087074e0d5a4ecc3991059181e169837d07da181a4ebc39907a6263a404c77d101107ce3be81f293ab00ac1c980b093a709a440149d187760fa420849cf8686103a292c5250b7a0b1a254c3e1095214024e6c39b06d9032606483b4938f049c15945e58c6a232a1b4c097070a0b4c1b489c70bc920e62dc85e88107142c41c841080f701ec04185269397022c1ea49c983da04a415949c78a9610f21f3c3ef07ce20c24e2c2bb06b9270e26184bb1061233e1a18451119d26860a389a08fbb12fc3ee425184a20aaa0bcc1790435270626f8500937f11343ed49bd86861052052c373014a0db24ddc4b30a01081e2fe85f50b72081c15940a58212))) (q (q (ReplayFast.packedGroup 6 0x19041db85b902f608fc156434586ee128413f85f70fe6182c1a28377024209fc1f6866510761dd427d8247141a1262332c1ef105226f2305c2510f76270c27c45f784fe04843ce88e5146618ac3cc85b9048e0ab436c823f1489128613f81210dfa0fb40ea80830c820edc2dc82ad049a1b32176c1210e321c4c38583ed08da239451f86290e0e17e427584110ffa1b9c1db871b04b60bb21fac6970d521a4c351869f04fe0d164e188e4816f02dc42f428583da0474158424783c2093c15540b7851a02dc36b4101822a247205bc1010256091c3548121016a056c52b82850dc209ac05b88fa850b09fc0f085f70d01091e0ad827f06ee13a42738789083a1b120adc0430e2104ae1bb80430156034c0ad839d074e182c3b886650e2a1b043a087a90f2a1d7413f846d09f2188431587f1104216e41a287ab0a1605941fa86db09421cb412382850255128625086188c17182c3a483450ba5182e0ad8043068a182c34ac8a10d8d182e1d386950c1609fc36886f30eca1f143f98a3b0f751bce13f89c314991b461ce86c98de61e72305c3a7073a1c64389870b0e3611b451f870704b2200c30589e48d2b27bc206c8c50d290d160ad8043017108ae275887881730f7c04383a7017208ac136850101de05ec19589e885db05ec51841818026168c46f40b5912202d2079c34501e6155417682eb03020ac4206850a8d8b1e3c52c878a84a31b143dd84590ec907060e0817a82b7056c42f416583c209420adc15b02ca0ea620e8a56874308440ab886282cb056c021822b083a0594136889a82cb02dc10884e9130a10940b1415b87420a3402181650dae056c52e83770d92295a0adc04306ee059436b822b016e056c1b083a90086297405b83770d92212c38c84ef0f8a09b44ae8a0282b708fc45f821102b6218c44c86c9938629520b2c16507431eec274878a82cb059436483a10da220fa3c3c27f14651b263f1876482cb010c11580b706ee288c146804302ca1b5c22c86c909f21c6413f8a5a8d93294413f8a4882cb010c11581650d8e1394364826d12e1181613588fa82cb116452e878709f21e3c302826d02c9297613f87108f0f18ac2dc82ab146607843c382690d9d288e511828d851a1d22498c9310421296e22c8a5109f2295a511ca230dae010c3888a5704fe29665198a5494af21fc3c747118e3213a43884a519466292651887189467191c3104a3189ce1c5a511c23f0c0b08440ad860509d2218a508c23f12e308444b3c15b0b9925760f088fb0dc1246e0b882b10b6616044b88210917f08fc13f895c808708840218705121e010e1118042917b13a4438c4e70f11217e45f87a89017139c3df403180620b2c23b82fc8dfb29643ce46d390e21eca1bcc3791049165e27587a88087165c02189f28c6f09e44bc45978442010c278c4eb05eb217c37e404380861ea41108a48851b13a439e424989ce1d0a0a7c8e70e85052e27687b282031b4c0b2878e8143081405080b5851a1e3a050c2051121010e1108831146a08840a588bd0f1e010c4bc8279014202d404386a9049216bc41089350a16246c3ce40a1844210c40a580a109e21f12050c97904f21e3c05080d3049216bc410893502021e72050c78f09f6288a021ca35117a1e3c11087010d8e010c04386a910c6048412686950e0201dc49b86e10346259c12f85b1052a08f42cb82970c6e08240bd814e808722f4110870105ea028402144f189e21c0217aca35117a1e3c110870102960bd4021c695117a1e7451a878f04421c0433887550ef6010c51886a909ea1ecc473876506fa202a4b3c4fb12ce28445194a3184c228c251fc37f126a1c9c27c41018142040217ac43102030dcc16f837106b20d6c1d782f50672040405d48bd844222f2366c23f049e140451f86cc948f0484521c24f148528d6110889094130edc0bd49f9883e0c3a4b2c3e912c9266625581c492cf092c5214601897e18020a5c2230295246627387b6921f13ac3e348b593f21bfa44dc4e509ce1ed2418ca4b0e9111060e3844090170fb4169880b07da0b4c1b2812107da17a42f085b90be20ab44cc89d113ce0c541408831098a20ca448c34f09d22242442c509069a1314350488388421e8a41cc4e50f551d4627487a88de713943cf46ed89d2059627787c4829708840a5874902961ea40a587010296059434ac4f10f8905960a587c702961b1c0a5888502ca13dc354824d0242212c1bb87bb0f1e1d941ce879d07da0b4c376869512f224d431a8a088ddb0fb4126812103c220e4159469589f61b8412f8a3482cb052c021869509ee1e74376897904f224d432085b90b4e282411a810d017a212c06984fb0752126c0b2808701d51bb6425826114620ea234ac14b073a2242021c0430a45174e272874a82570aac15681ed0255052e0a588c4854f142c153841085730ae452387508297052c525436b883e1cea0bdc501094a148a0a5ca490296243a0a0c14102f5052e0a58a51110a0ddc44183a70d8a13e431086290bc217e452c83ed06d6270c141828109d61bb437886fd0dde1a5430382d313ce048426289190a5e0c542e9436b8026005c1b546d189d21e120a5ca51110a0ddc44183a70d8a13e4374889b0c5616e4310882102961b42374c3df0dab09bc52046d18da213ac4b386e8829718ac2c783df04c2) (ReplayFast.packedGroup 6 0x58602788768143128c12f81a5080606fc0fd8046809f02dc114804f13de1034027c04f045202da027c887009e182c13f80a102c213ac3ce81d309f60d3c354849b1321058613f88c109d60584354404f8c1609fc27d80a1069e02dc0be8377073a0e9c0c0862d09d61dec3ce876507da137c04d86550d52126c27a81d50f66190431f81c302f616e42d285a70ae21b8413082ab07ea1c0c1b28979038e013c16982330af606540bb465584fe074a316c4fb069e08fc126824b09d60f0e24d83c28c17010c4ce460591aa1aa22e9c4e90f89167e22e8491068618b2286c41f0ed913ce1f88a3c83eb0ac420b81c903e901b609482b100da105a050c0b7014225dc11486f4838712bc0e1445986660cc4286422b89d61e3a0adc121049e0ab205bc0b702b61eac27287a882b702dc0ad87a50f52139c492415b816e1d043d4815b08b21be404486c100861c5413f84e711c21e8c3f8822b0b5e1a9412386050db5116605b859686fb09fc4be415b816e217a0a7c459120103ce1f6837d139d02de07987490ba6010c07986b70e921c240ad80b70b3e1cfc1bf84f30dd602240a78621131609c4144871f04b608e41ac83cb07b6122c39d414f89f2139c236814f0e6d167e0ad80f30d6e010c38480b709e61bac044835907960f6c39d860b04e20a2438f825b042208e42cf81a510d5182e044835b00861d2438484e70e860b2c39b839108da13e416c86208b3f022449844f381e621da0e9c77512d905864b681610b5d041611c81050479058613f84f281e7056c02181d301e6058434a859f0e321f143ce870104fe075432085b90c161aa4323c12104a60ab2305c27f02ca1b842fbca0110c5167e34e827f09ca19d42fb879e82c303cc0e9815b016e058413f859f0d8e1afc35883ed06fe2304349812114721ad412d84e701062824361459f82c203cc0e9815b016e167c3ce8701118209fc3ba86a9048e182a2cfc16104fe03cc0e9815b09ce167c3cb86690bef0fb41bf81d50c8218fc31d85b90b4a15c440d821511c21f641b288e509f205b44028183136d167e13f85f7045623542cf864712f225bc2d7882103aa2482323c22b11aa048412d817b076e24841f6837f0105167e13f88e113ba167a2fbc27f0dee075432085a511c2219a115c26d07be05ea0b0c4fb01e6074c0ad834f00861c6435987130dce1f3c1f6808909ce1c5c11589350e0e096c0b0817b0b6e0edc4a485f9104508ae38b80890e3218ec40d88e511ce1c2a0b0c25b09f6256c0bd86cf148e2522079c22b0d2a08ac0ad836103a602dc021869d04fe03cc3e2870109da02243d982d90b5e0594370816112b6274c4bc896f0d510b663f8882105b2085a079c27f118a226c272808906b20d6c1db82bb05961d9c1c8846d11ca28cc310862b0c521fc441085b90aa617e410b80f3042908ae0ad81d3016e010c460822b0d661b1c358869304fe0224090835b09ce1b0c16586b90722228c35c845509f218ac2dc8a11055908ae0ad80b711820d840e980430456139c2fb859f0c8e1bec3d78089141a0d62323c86701120d641ad83cb0599167e13f817108ae1e1c47088e511aa16843f8859f0242152c2d7863b087a0a144a9850b002e0b541f885c511e917de373871701120d6420f870e84572304380808906b211c42fb87b30456108c3dd422b8d520484044871904fe1134115860b8dc2022432d45f7811228541ac422b83c2122448d825b12f1074e20688a70bee056c115834f0086267413f84eb14321e740ea86410b72074c15686e102421ba435445f78bee1036102840c81e705b407945f78456010c0ad80b71182267413f834f09d61aa450c8121055a13cc2d745a3897e20622cac54b0fb5137e2d18216820b041406844dd83de12fc49c82b089a3238c406850a83030604330434582e2115c21d428d882e018c06e415b851a056c36b41f580da013c268859503e9056e0ad834514ad12860ab88b686f30fb41bc4345927e056e0ad84e909420d1443844a18ed6197413f84a10f090d161b0841d068912860ea837f07da09fc320863f0c7616e42d285711036295447284f908620d9410a82d702da060c2e381010561102e0f9852287eb04a40f382b087872904370436b85b223421a2c76b0cba09fc3c5817108ae1e1c36288e5042a16843f8859f0a9616bc31d843d0a160b541f8840b0b8a0ac40f688f485db25ac016428f91d6085a095c069082d02de0218377025602dc1d3828f0e2a1b043a086a50f521d7413f846d09f2188432388390e821ea41bb84f90c5616e427586f904fe091c36d87a504d62912160c3cb144d0a3e05b839d074e0b74095837700860bb438486b70d361d2439f873708da0fb427c86210c5217e44f3898b04e20a24148828f0e3e21dc37585d30e920ddc23684f90c5217e431088210fee1cfc384825b04720d143a182c10e8a0dac2808a410a46137c24e84dd132a110a1b5c6550e7214bc30983ed076e0f2c1ed89cf0e7611f41fb8832858305c4160434582f60f2c1ed836a85db02dc1d3839d02560ddc02183f502420bb435986c70d7e1a5413f83ed09ce075404184a10d850bb6021812b016e0e741d383f506ee0bb413f83450d921bcc3b283c30f890d160218377016e0e741d3812b07ea0bb413f8121068a1d943ad83ed09ce0754041875f0943)) (q (ReplayFast.packedGroup 6 0x230a033ca2d0d8d017e0af8966805f00bc020c15d10b500be09586ae801300243a8400b82461532004c34f016a13bc07281950ba6017c00489610015002627780e5032a174c2748009030e09b44bc807b00e9002603380770a060a8c00584ef01ca065401785d3024e182c1c681470eaa1dec36386a910c604e410f871900da1b8404f85af0b660104410856107720ef405680b10122002429385290af2174428484c7038d01061c681270081027e09388cb035e0ac2036c523095607f452080e90389019e1518503008625d2017c19501ca13bc2e9802f00bf09ac13684e90dc201b403a402f8a060a8c1a7800b09de03940ca80430ba6182c1c68147042201dc02f802f076e0ee41de809f0262019c07380b90b5e12c441084e90eaa065c0fa87be8173051c46589ad03b206bc0f784e90dc226643df409f801603940ca82a30a06051c27785d3042201dc01783bd077e0edc1c6805f0c16148c04f85af0962208427481970d51027e03b802f077e232c4d681af09d2282a017c38d00be049c305809f01ee00bc05888cb135a15742af856103de20842ee85f508b202e41a88417082213a415b83130c5a221415f87fe832b0a8c28184de830f096c12b82590dc601b435540e584f225e413f834f01ca22ac10f871081cb140c00584ef04e20a8c0c385d304b613a407283b7077e05ec505814d0f6503960a3825b042201dc4f180bd024e0a8c0ca86e103c2053403287b30d5203940bd419584b627c20c3c2a3008615ec348409f871a017c0c3802f1359002e28182a3069e13bc00540138026027a095c1570b99002e00585d2822f00ac236818e82070f8420640dd91d20ac2005c00b0ea103162f7834880f70efc0408279024e0e3402088f6801702d400584df04da096c03a826b10de18dc036c3bf0102049c1c6806c80eb13a4354406d82b60106020802f8b6e17e4093838d01ee00ba02fc127024a07b42b089f6808316cc2db85610bf204ac058402f871a105c4b285af0b6216cc41085dd0ac20e344b1845901620d4418982b7005d003610f86c68017002c13c8271016a00341db83bf09d225e435489e30a02032c205400d801a137c093860b00160a04141827904fe09c405a84e90e3225e44f180bd043e1b1c0f0804100be01b4354808100c901b611c8673018e032c291805d0952069c4ff40418472278c05e81270082019435480cb0a4612a44ff81a910c5019612782b3109e037a020c77b0a9a1d5403d813910c500360058279001a0edc1df84e912f21b840e186a8801b137c093860b00160a04141827904fe09c41c680b509d21dec38c89790dc224a44f18a41017a0ec451483e30d520c440408523099a087c363800d0082045c2af85610ada17d414640418a5e14cc2ec8545069601040e9400d81021dec093838d02060194152800c808314e42b7807d00820372032c2e3010205f401581030712158c3d98537083a09440c7400b838213a435483bf09be020433887550ef6049c1c6800b049e056c2d785b10b6616dc410856d0bba15842fc80e306a202c44b284f3082e0c7401c802f85ce07d4316400b8a46070427486a9077e137c04086710ef6049c1c684cd00ca190431c863f0b7214e42ee85f9056202c41a884f3082e01b4005831305ce0d2c01785d503ba14ca032c4cd038213a435483bf09be020433887550ef6049c1c680650b6216cc2db85dd0ac217e41a880b112ca13cc20b806906261982032c4cd09d21b840e086a9077e137c04086710ef6049c1c680b5056201d42fe85f30a721774058835100ca0aec041850907e207242c9802b018a1d9416187b308e6129a062c671046d01d6354893d024e0ac41df80810ce21dec1c68965104a0de4279841700da0f943ce8195067a0c6418987650bb6177c3fb85390ade02b406e808f00ea031446685690ad61eec2e2855105aa07242204195871a049c1df8417067601b4279882512ca0ac437084ab099a19c43aa877b0c5a06540ec838908de1eca330c2e70c59196e0ac8a2e8cab28b410842378eaa22141d487ba832f1d5428583e50a0229040f986e102b20ed44bc80bd048608dc2848197039a1a820e0c4e914ae13a40e0462d8696175c2ea85cb129614ca237c60b0a1212dc271846f09d21d5444287ba8c1713a433840f787e2020a006c0810abe15842b685dd0b66038c1a882b3055a25a449d800d063a078407b4597894a14022bdc25b0472051430644df80862142206c4ad0a0100be1c68351082e02c4034831305ce0d2c01784038a8617620fac50903ea142a010c5af0b661fc42b082150162059c010819087eb025c26f42a7894606940df41f587e21f720e9c5fd082d071e3f88821042a1424262817683870984520419583ea14220b0c3e90a1502e61f482a6809f0e5434486848087013c3e3804f120e013c0b087050452013c3a687ad0f8e058438280430e3a1b2c0ca81c301721ab409081c713f61ef420e8918838f04840e3862b0b72290c15982ad0dca07bc13882730f861cd4255823913c614040d283b107b61e0a0e3c08911ca1da41d38989123102e613680b8838702243a6823f01721ab4127895e817302241ef8523017226cc28084a9093a1e0a0cac04f12221f1a0b0c90f009f013c05b816104521be20b0c597009f02dc114804f02c21baa0c0c25f1481) (ReplayFast.packedGroup 6 0xac0bc809f0f52049c0db84fb0a060a8c3d9846502821b8407a849b148103d61518503008606dc04f817900121ea409386c70eca00ac1a7846502821b840cb8979127a16cc2b080f513a9065e52083cb08e20f7c0cb414189f60a8c07881410486093c13889790d52126c4f181070502148a004c09f00121e3a0bcc93f036e09b4354826b0dc2096c4bc8733047e010c3b2809f0f520e4c093877b0ce21d543d9815b02f216bc2d985b50b6e1b1c2d4854f0bf227442cf821f0e32034641085090a161fc41c980d111c62344225834d086e13140b9809104a5027e33980070842048c0db851b0f7e027c3c780a707320f4c1aa89d7064a14020bcc02b0499048e0db8673000e01ec0db826d0d52096c4bc8733008623dc2d78821102e197a062c27904a1029e49f87b31172029c3b280430f3a0e1406287a90086087c0d08718818b06dc05387b30eca1e7428d87bf043e1c6413f812313e5029e3d988b90086069c3d48127036e140c52b834f0eca1b1c01587b30f3a13ec151883b014e25e413c81f5049a0f0a053c6c7034e1ea40db8043024e1e7441d8765070a295c1f682070f7e1ecc232802b09f6029c0a086e1093212ac238842307da1ecc3b286c708ca00ac1c286730f7611e41b482d30c0e1c6406284b70676138c494829703f105060f0814d11f1029e0db80430f3a19cc055827104fe278c38c80a7028205e40034141836e1b1c021812710760502103c043024e1b1c3b281b70a0a081c4de866500ee1c042fe8733042216144d041a7836e146c152897904f2295c3d987650d8e1194021802b05ba1e743df847b03de048c27a87bb0e020afc32181a705610afe2d785b310421604284892b03190a963d988b9036e295c1e987b30eca1b1c232879d04b6146c28087bf091a07bc15289f285530d74153c329059d0a963bc84bf1069094e3fa82bd05d50936121824c84a3179449a424d83c20aa431241c58086232c15687a902321aa41cc89ca8383095c4f841b7927e06c60a587c481e3053407841a983820d720d3c6e10232069a0d0c27f07e9059608c807f10ba0ab2098c8210fe20daa078c1e10fc9031620a853505dd02de13f8097102501d61e381a080db0ecc3dd4043927e1ecc45c85030546080c3c7868f011208841148841016e010c09887bf0a361f1427687b307aa1e3c04482a3016e140c38c804302621efc28d87c5080e09fc3bd867104a606a41db83c707a227fc23e88e70eca01d4370841d12b61eec0e2897902e20944471859d0b421fc42c8854b0b5e08d421e806d12d203c406182d3018901d613f875502ca16bc2d887f1104218c4285850909fa125c10a88e102da0c1c16c8074835326e43c741a78bee1aa2098c71906fa1eec3fd85030546010c04484ed0261063e22f814d0922091c3fc842a82b322b42804131905a1f1208ec491029a16c42d985b50bfe16042a7842b031e0b9c26d40b78a060e9405b40f788aa11243af40d18fe212c441088e3046614240e7848101ee0fdc2be8612813f0194448408d8e021b1c12686e080cb13a4032408189160514214406592861bb404080650d521c6400483d90f7613341a7808d12f2253432085b90f9a295c136884c811b1bb404087190012019435483d904da1eec25f80d104fe14042468a0b03d2205c320863d0b72153c15884d509ae043404f844706761d943d9839f034e2022032c0810f761c6413f81a900ca25e44a6863511ed01960d4811901a602043dd871904fe019436380ab069e047432085b901190476040811d0e31023615881e90dc205740468914823b09fc40b40d1869e0ea406840dd8a761572068c79d01021c640d4827f0f76260440b4081801a01962748065023a1c62032c4e9128606c400481a903de1bb427d80ab069e1eec0328979129a24b432082450b721aa415883d9021a04c2032c7bb00121bb40d4825b0102019414b887f01a21aa41ec850110120fe40ac40d184b6114c25f867301a606dc28083d7079227fc0688761000d0196376825b00c90206376825b0f76114c0d8800903de1e7404086a907b214042468944810306a41bd845303de046404082b101ba13742d783630c0101964f180bd00ca21fa0d8c1b109d2250a0d8c27912f209c400486ed04b6278c05e81b109d201920d8c4e910fd019637681a903de1eec25f845303621aa408c81b7010214041db83d7079201944ff89290dc106de0f7848d095e1354370861d049e16e440841b187b208ec081894113fd03de07b88e2835313a427b81a90e320a9408ec37d13e503d603b83a081c31fc407a821681b7096c08e803901b601dc108814703c606c424681930a0208f41db80bd01c1036e07180db076e02f4280823d091a06da152c6c70d1e08a438042078726081a146c39b05f10a06130865a81430c2c050425185121342126c24b126d08de126889283eb09e451c41d384be0a9a0e4c0171009071e12b84a0809f101c02741c582fa09420e1c2e31211070619382ce835f11a445241a9946a21420d3c3f90835065e0d28104832b11a40c6418789aa136418b833482ef121421441118fba024c10b400b8222002a095ca1d0f5d048e40b881f0ef103de119813b02ed03a60f788f281cf09e412288ec81cb02f41da40b983d226ba04fc7bb08a201ee28d87be80eb0fcc3ce406d823a)))) (q (q (q (ReplayFast.packedGroup 6 0x19da06dc3dd079a04d406d830e826b0f741e689f9026904de22b805e826b0f7c44d40c7861e031c12081348247025c139882e822312cc34c40ed87fe242a068c5ad132e167a066c6c7043e22c2064c4ed0f89031e20080c8818b087c35a40b786ea198a038c0ed00e203aa058c82b0559029e1ba82f705bd028e27482028143127c09b849d0f61027e0f784690fce0aaa046c21f0c9101fe068821080f7117c0a6818880eb144c3cf406d86220c3a033c1550421010e213830e8073139c001402182aa17aa006c00310e213a400140099136000e4a3800d0f6606dc50a8947000600343d98a0f0f3a002403a87a88013002438c827f1306010a006c009036e251c1a784fb008602ac28182a3001a008423883d3093600e437084a30a4613d43808067048a25e40d2822d03fa2782033c04300121c6413f81b7128e00841e987a909ea1c044c1879d0006140c151800d08e200e43708523051a1eec46585af0fe212c4251806703fa05740df81d3032608cc4bc40678e3223843634039928e000c02180090e3209fc0db802107a61ea44c1879d07360d3c1ef893309f6126c1db800d049e056c2d785b10b661fc42b6858100da1eec03386c70072038c03b865500fe1c0201cc003128e0d3c0048719008609fc0db83d30f52260c3ce839b09f6126c0ad85af0fe201b43dd877b0eaa00e401d8215042e05d40b9852a80cf053446e4021917206dc4a3800d0006010c004871904fe01ec3d489830f3a0e6c28085030546148c27089c103e62904370835900ee049c46386a9049e056c2d787f100da1eec4c686c700ce16c42b685af1042142c01083e50812242c05e80de80f722e40db8947001a000c28083a30012010c0558503054601ec46386a9049e09143708979094612cc4ff8863045a03340ab81a3052a0a8402a81f710f501ee0db89470006146c3df83a300121c6413f804313961aa408c82ad0b5e1fc4410853b00da205c3dd406d851e1e72006c8b900121c640db825b12f208fc13f8043128e000c09187a9016e232c3ce85af073604c2004c947036e00240368009128e0d3c0db8003001a1b8403d87011432010c03a87a904be25e40628a170f3901ee257826b083e1d62006c1b7128e00240368003036e251c0048a17001a1c041258043000606dc4a3800900ea06b43d4812705961dec33882e30f3a0e041f680c512f20984354807f011a11dc04f87bf094a10bc0a38237041205940f381db0b320a0c29985f900f5027e03f824b024e0b2c2d685b30b6e15842fc841d0162105417084c8801b06dc4a38009001a01b650a82a3000606dc4a3800900ea140c0bd400d800606dc4a3800900ea0b2c11f826d0d5200342528473085e083c20f847106b900260db8947069e13ec28182a300121aa424d806d013e1b54370409f8f6622e43d980090d5201b404f87a9036e13ec4a3834f0936000c0218503054602844bc8243018a1e741cd88c68143022c06380f50a4607cc4d988150736101204fc1b704da22e2036c7b31172000c4a383a3014200263d9800900da22e203dc5d507020fb420a8315069501b60db89470ce6140c151806d0dc209ac520809f08e101b603687a90086046406981b7128e093c03d80a3043e1b1c0f0814d056616c42ff80e7043e1b1c2808673091a001c1aa842505761eec226842a81471ea40db89470006010c399825b055a25e42d780c510421e7428583e506e2028c067890b014e039e23880db884e218a053c67306aa001c16481fe80f7093c2668043023206dc4a3877b0eaa000c171837707361e741f681f512f2087c36381e1029a0acc2d785b10b6e20842b6858d0bf2036c20a89d1062a10441a583b70bae03d42e5848d03661204283406d8a060a8c291400d8f521efc0db800d008604644a3834f00060b8c12d806d12f2039c493406d836e1ccc12d82af146e25e2004c1b700f61ecc45c8009001b07bc00640098f66029c0db894707a6010c08c8673056216d42a780090dc209ac10f85010d8e123422f84d5097e01b2004c7b3014e000c0db894707460f4c3d9821f00121b1a07ac25b0a01029e0db804304e209e40538733043e25e437086c7049e07a4248814d102208e42d881930b1a06ca068c15d045901d61d1841f00ea1f42053c27104f207044bc40a193961aa204fc427000d008e4468646801326a40c74003927e22ec0db85030546027c0bc8009000605043d9400381ea05e4004821f0e3205f404f87a90eca1dec3388755008602844bc80a70dc2057400188030d51000e13f8393024e091449e85af0b6616dc3f884b1104216a42fc88d111c608cc285850913a2024409d81cb0902034415e87f500061f5c22e811100460bc2053c0a112f203d4004821f0e3209fc053817d013e1ea43b2877b0ce21d540218243038a16bc2d985b5104216a42a7850b0b3e0fa406840a1801203d40bc809f036e140c15181a101a6065c370815d1482028423841a18d52022c32a419781ea05e4004821f0e3209fc0218765013e1ea41c98127014e056c2d985b50b6e15842a785f90b3e1efc0cb83b708220f9432a807706a6248c0564197836e03d40bc821f0e3209fc0be80430eca027c3d48393024e14044e084e100ce084403b802081eb05e404f81b70a060a8c00480f5028328540bd40f580120d3c3b280430d8e) (ReplayFast.packedGroup 6 0x936274876a8483139c3b941b783f60d6208ec45d023904b609681b682df114c0b741a18a3a068211dc407075508de20385228463101c19c415f8836057a117c3f902bd086e1e3815e842f0e640af420f8832057a105c3fd02bd08261e8815e840f14640af412f825e057a100c52102bd07fe1d2815e83f70f4c0af41f98a36057a0fbc51502bd07d628f815e83e70e8c0af41a18a2606820f3c4eb0ef507261ca812712b1071613f845883571fdc197833308710686275887700061f1a0c0c427000d03fe1ce883681d707ec0fb805c80e301c407f80ea82f72384191415f82be1ea20bcc081047105de12788fe816f0e6c05b415f8c32139c44140a5816202920aec4bf064504de2e7857e826b02240e44045834601140824133901621943d840bb852a001a002c005017503fe00280fe820f00143f6405d800a0172076c1e509a9001e0028006810310c404040a78862029a063c43102ed02ee1d981c4816f222c0e240b185b60712046c4250389017e22181c480b310c43dc405788621faa028c4310851007e21181c4803b10c4170401b88620b7a002c0050ce5006604981130ac9001602c805700a2006400d84eb09ca13a432686771092031c00e801f09f20ddc0028089020e02ec1ef83d3044e04ca00fc05100b2015c274884909ca19dc273866b09d6193400f8019088a017c16582fb05fa0e8c046831f06421402046c445094a107421781370389017e273866b0cb211543084005800a1834028805900ae13a442484e50cee139c335861b0bf60e5c50d8658803b031c028805900ae13a442484e50cee139c33584eb0c9a007400c826504d602dc10080ed011a192402f8191041608a4222847713b20fec27c408d80a2016402b84e91092139433b80ed07a60014275864d04b621141328847011a02dc3378273047e007c00d809f06ee02c4083c37700a2016402b84e91092139c33584eb0c9a02240e4835f0cc60e0c32c40ed89ca19dc275864d04ca014402c826b016e0804337808d000a211c12d884504e609b42f6805709d2212400c801b0c3204cc09080ed0c9221a41bb861b011202ea076c0c709ce19ac275864d003a0064002815f032208a4222861b09f102de046800509ca19dc275864d04ca211c12d884504e609b42f6826b0c96015c067805100b213a442484e70cd61294083861902b604842d781350c92017c20e8475038a10bc05b820b04520b3416585e7136603b41d54135811a1224308410789ca146c33b40c789ca19dc275864d011a001431585b9018e041c423813504b609ac13688450c9617b413987cb12de19bc28d8666826b0014273866b09ca19dc028805900ae031c08388470bce18ac2dc808d026a144c42689410a0219bc32581ab095a14543e581e9066e18643298165047a032c2f6413580a2016402b84e91092139433b84e70cd60f6c1e58a4e820f001428b85e6818f1884273866b018e195c30887f70fe2014402c805709d22124272867709ce19ac275864d011a089432488e102e2115c13882890876194c25f81e70cde129412a40c78c42023413f84e70cd6184405bc821011a142c1f287f109d6193400f80050036238432482290c1a240c05b40b186e617ea046c08d02f604d2046c0b10462194402c8057003a006c046850302b90236339800514a619cc32881f50ce6007c00285e702f2199c4d38663020e068432c8383108e023423684f90c5616e40be80b10ca2007400d860d045e031c10d85ed04e223da046c08d0ca105e63398651011a014402c8057000a19cc08385e70a2619bc27488490ca205f42348178811b02340f9417983ea101c33980050bce211c08380b10ca2007400d822f0c36031c27c821b0bda18ac138817882f70874328415d853e086a083c1070ced04d632684eb0ce5041e27286728163194402c805700a20074002801b0ca6289433c821b0526211c00181350162006c00e8a250cf2001410d8293108e000c02c805700a2007c051884906e60e641ba810706720c341d78181035608f412d81f28163006c00e8a250cf2001410d8293108e000c138805900ae0144331817b0cee07e430685fb014621240ae85ed09d60464326808d04b621a433781ff076e0f4c46c83cb07b6186418783ed13fa02c20ffc0f5094a139c335415d80a2016402b80050036007410d8293108e05ec33b80a31092289433c800307be13ac273864d02ba19aa0fcc01b003a289433c800504360a4c423800303eb08840f9c4eb0c9905ee00d801d144a19e4002821b052605ec42340b18c96093c05841e780b20014130880f047208ec2438a2b066d076e1cd837080630e9c01841d383de271a0e4c39d06b102fe05f8234838b1eec336800709ce10843d741c18c4213e20ddc2cb07be276a0dbc087125d069e0aa8802816702cc4c941a589ce1b72021c3550592010a0d0c3d307461f4428a819792321f1a0c7c49503720c74215416f898205bc21f4131851204c20bdc4e5000505e62dc896e82eb214c43e417387be27b20b2c121049e0aca09fc28b04660734284409b86ce0d9404d81c880f7079403d40db874e0d62063c22101b609b4280813f090a031c187413f81b609b4280808b0651031e06d815d0a2a09b428088030a2608740458309096a04fc0dd80c701dd057613681419006022c4cf413589ca)) (q (ReplayFast.packedGroup 6 0x13e20a7c14f06fa139c3da81f70f6d053e27387b503ea1d0a0a0c8190c4104b64308854825309ac04c411583ca26ba05dc0bb0131044e05a867e81f7095c05d407f80fe0262079c181058102d60ba800280c705c4002404d88be0132030c27302f6277a027c2890465013641a89be8053045409481c8802b0054014826704da292a014c0150052018400a804d009e07d412481f507be03ec0b3404f816a018c37581a110ea013402780f280c702d40278015009a147403180f3934a203a031c3df141e06ec3e9851d00c60c8a05ac015009a0f7c045817f121a02d428b80f31232003c081c4e70f2d03ce10e8a30816b01340bf82490029013e00a804d0592245c045804e80c713ac37b86ff12aa113c25f84f90e4e20ca027c10310e50056459804d0e921c04133817f002a1df4401404d8e7a013428e878c809b02643c788710e7a018c39e85170f2605740fa878f0d7a013c313854f08d2079402684d4809f11a427c80b5044e013a026c267091a14041e781030a1900a604c804d0e7a1d3c32e826702261af43c7846d0a2e14740fa87930f1a0e441a181e509f2188431486271042154c2fc854f1362136c25d84c3097e12342498501076e133c07989cf03561a842e2802882271cf4031c22b044a1bd2026c04d04ce09b4418404d85c6044c0a7851700d61474026861f00c605fc38288b50009018e171808707be06a4096404d829e01ac28e851702260264031804d101e12340a0817f0e0a1bfc23384f90c4e153c126417f901e022c48b842d100505061ef81410e01018e1c983910d1d013628b806302fe065c0e1834307be060c10e808b009a021434787b303ca053424880938c5e1a1a026c87d038613e431586211462003c049818509220844361814700990616313854f0c52154c1a188cf09a6136c26181eb0aaa271417541838cfa1c0437d86b1029a01320bfc0630a2e0b8c28e80150e0a1c0437d846109f21244313854f119e0bd2031c51d00c61efa035c00709ea13ac0354169819a1c620a7c14f1061059e08189410e75053e1ef808b06ba0b8c401880f064a10b4167411387be07d43a4811312820922089c749149607e440783df0116044c25a899f0421044e192832b06ae083c077409382260a44049411f8236132a032c07d00c903ee0f9825e81c30bb40ca4093812603841f880fa81ab044c1f540c188da062a04dc21706a9026608381a50dc1021611286c6807b00ec01e4083842e0db201ec03d018101ae21087b280c7139c3d840618fde017e273875e806b13943b3403183f6140200ec6210fee0d12007c01d001e09fc01a84e511361d2c1138691012e00c41914035918a007600e84f1001e140c13f837f003a139c01a84cd046e0fb411383230d16025c1b385e10c4213e423482250d8500d648f851d0265007600e809700630fb41bf83670bd217842f185a50c4218ec10c84f9086620ca00ec00f04fe0dfc00e817108ae13e431087f70b46053c27484e709d600c4375867f0e7a1cdc42c8742806313ac0188034806f089c4394031844e21b200ec4e9001e09fc27384eb003a1ac433d82270d6d00761b0801d006e1bac018851d13d61bfa01bc225108619fa01ac51d0d1900c637a867d0d621bbc01886fa802b069c003400f9306262c310837f09ce13ac0ea86410b4a085427c800f07da18fc2b88365086a25ec19186c304521a2a007c16902da05c40b3801513060fb41bf8361088a11a4236818302fe118c0c281d50c8218fc31e88210b4e163c2b885f905720d9c27484e5013213ac04d836505a20b5c02f85c3096e16ec2ab8527006e0b14035803507760214007806100c6105201ac5bf0b12172401a824080d7020c035840e806b0f1401a852d01ae035411a847f03360c04241403786820c5401b840f023e0c6c042852c851707b44c34283842e0d62061c99b139202c40ee827b0555030606080c300910a061218a0482f716bc3f8817a8197020411e4071819601c212fc21b0fa1010e021800684ab030403c80de84a70b1c2e081aa84a3022444e424d919e0c8a024c0490fbd002e024800a80270124009410180920402120c0490b95079e024852e839301242a641c5809214ca0e0c0490c6506ae02485d08163012429840658092162a026c1e50b0501260838773009213b43bf404b81622732024c77b0356255c0d5804903ee1e02024c005089e072439c81ab0382079c378830506060bfc026804b00920cc4199832d00ca1dac0fd8217118e0d6432280890d0609040f786bb043e1c340e2827f0c82201c2dc848d11ee03d4392424186660cbc19689aa839307d40d5c1e70de206ac0e482250e7107263bd81ab03ce1bc412686290bf20724120424d84a2093400281c1060a0c0c17f804d0096012427c84e909ce11543b58729141e1d5a128c30506060bfc026804b009213a43b583db0796139c187841f0e5109360d581e70de20e54120c2290d0506ae0f386f10ef606ac1bb839107160e543ab876b0d0602241ad82cb048106ae35d877b000a06ac00284570ef507063bd800503ce1bc4182830305fe0134025804909d21dac0e0844508ae115422784490d761d5c3bb88950e5107060e0876f06fe06ac00241c18ede1dec12681fb000a255c22781c106ee06aa0e0c00503ce1bc40d5838713721a0a0d5c1ab0381) (ReplayFast.packedGroup 6 0x208440d84e70e5e09e40c081f90f6203a40024181929e0f9413c800d00060e540ea84f90f2e064c025417784420002069c0d300060884518410389ce1cba069c00d074e02240db827f02ee00341d380891366000c0078103026a034c0a7815b0b5e1fc427388e10d85040e081800282ef005c006404f8962013a0b9c07702a2046405f40018e2e00043a14083802a020a069c0b701a6012a0b1c21f0e2d0576051803311ee232c0a8823f048606020aac743025f139c3a44109842e00541b840d3821204ba023c0d3008d033e06980ce8187030c302415382a618120a7c3df0c09052e1368604827b140c11b412f8a0608c2087c511021d04b614d810e823b0a74087410d87fe043a082c50f021d03f614c810e81df144c08740ed8a2e043a009c3930025038e23480ec81bf0e5414040c9823205da00cc3950031022e122808a817f0e5c47840a1943e068a01ac3970069022e13b80be80e70f6c0c2407183ee043a01ec7550ce20edc23880df01c611f401e4063897213040ce405984b21812019c10710e21e3a009c02b13aa02bc0398012802b082c087400b80b20012000c029001600540fc87b103ee043c0008004801700a4127824b0c0a1bec274800a802b065c01481e100661cbc10984eb0df6018c31585b9055605942b980150c09018e397802904b605f427484f90f120ddc1bf83950f2e1a2c463813501120f2c108814f027a0412019ca0704e616bc3f88062805313943da4015802a144c3d840158a06133427586fb00520c3400a402984c222f41ef808b101e03244778162802b043c13681f701a613ec109817d002a145c3a188bd069e203c11680a1090e0574138837f013d0056087872f002a0f7c059401584da140428b80a10e8609cc04f80b306ee231a005c789011608fc1ef801504861cbc400817300e2051c24680a10f6603240778033065617ac187813902aa11f424386c304e222bc23481e90cd20ddc43484f90c56163c2c281b50312072c0cf8589001600a40ff868a81930f7c0b98559021a1ecc045807101422004003832502aa04f416786c30472244c138879710d20e1c1bf812f0d1502ce45e8a5680c3078408e81648047069c09487c50296069c09487c5044e1d2411080c30c0a0184101878f1082107c01189ff03fe03f2011c719025a03244bc87b304e6008c191406184061e3c04480b3044e1d2442082210e32069c061812d019218144bc80610f65069e101878f0306218a059c1ff01650696138827312f204b40bf40c9825203220cbc197034a11344fa41a5832e27ca0d1c76508ca1eca0cbc457000900d601a8395071e0ddc0cb81fb020e263a0cbc39506ee0e3c02f80fd8412235a059c21b06b102a607e80b3050602a20c9c44908ae1b0a0a8c08b0c09045644b86c6810f021c302410f91a6065a03cc1e502ca16d42a785b30b0216c42ff858d0ada093c051814d08be12442cf8151031e10ac03d81150366078c16381cf027612042de852504a6161c0e280790776043c0cf404f8326013a021c39b008506860348006833701e4056406380c608520cac0a30f1106363f480410d85062e0b88006830f06040034099808a001a00bc017013103ee07d8098802b06b400a4185937602620c1c25101310116022809881d703ac04c415982b202620c0c89d01310446088809882ff0a5404c417b835a26520bcc1ad03ad05d6494809882e3227c04c4167894602620b1c1ad0969055e0d1809882a709bc04c414f835a058a0a0c1bf013104de2558098825b095c04c410182ae0262070c1fd0131030e1348098813b098c04c407584e205e2038c3cf00e101a60e38098806f06f404c4001897e000200bc089113e001a000c4e5002e04b40b88457026e00040c681ef03ca026427584e900ea1bac39e874b04d609444234001826e005c000812d015605c422b809d00d2188431387f70a9e10fc01b84d905ca0384201818680d304dc000812d015605c422b84f90fb61fdc30a803709aa136418b82e900d10276273801703de254403ac12d000207d411388c480d30cd420180e0806f07c44b9401789ca00dc3e08001002e08043a540178002081c00b827f0f9100de000803709d601a43a387a704fe005a034c6ff044e04b201bc1f900030004096810709ce00dc3a1401780d22382000c06911c201a400e837f07220e2c1bb812d015605c422b821304fe09f413d8001087e18243fb85850c2a139427384eb0c9e086404780c3002e01d404e879e818707bc26c896b031a0d1c0168541016102763da88c50f2202240a0407589d6144c3db881d0a261c1442c8792802f1ec437f876310ae1e32000c069002e05c422b87db043218242c2800080d3115c2ca85a0802f115c2e785f0800300741c8837f05aa171c2ad827d025a02ac04e8001011e005c13d81e708ae0a2c034817103da25ac0c481010b8615dc2e282d104fe0e2c1bb83450c121fdc2dc86150186053c27284e7047e13ac0a9816511aa057403a836f07ca104c1db81670b2e187c3c640758f3601d43d041678f3e1d9c507879082bb1e243cb87b50c3e1a9a0a7c9b109b20b541a385c70a86038200ec01d02b905061ce83731312006a096c107025904de22b8136825b04b42728141029e139c41e415d88ae13e20a7c457072a007427c414182e2115c0a783950282))) (q (q (ReplayFast.packedGroup 6 0x1a2c38b86c30b5607940a4800f0fc20e5408d807d0ea619a405f8125015a268c00c875f011e02443cb84bd003a02da007c0010e860894361821d0e2e089c34580130f6a1ecc0a3820d022e1d7c4868797001e03b2006c04b0f2d002e2d586c280130d0c04940018f6602cc0058001049e00843458119005600343cb80090e5e048c0b140098016000412780210d16046401781e9056616cc2b085af0fe200343cb889b00120054015807102c6096c48189a304e201dc087823900ce05e200ac3e5002a00be44d8009006900560068797002a00ac00080210d160464005824f03d20acc2d785e106ce025c0b1400d802a00843458009001a0004005802f021a13943da8043006a116c064402f8012005400080210d160464006800b049e00bc48684e50f6a00c447f803581de1ec2018c0ef08c100be0048015000200843458119001601dc003802f0736023400d80f70a8e0dd2017c119049e0dc404780ad0ac216cc15981e90f62139407787b4802b00ac010868b001200341bb8035070e0e543cb81090106005404d82f3043e02a40af402b8002008434581190012002c12786c303c200140c9889b11120e540384021801a002c000824f011208a436181e106b20ddc1d381ff014223f2006c4e501e61ed2000c7b309ca0084361800b05461ecc00081e100560654345800d0f6a00240a5814f042214040a3807101de0e5409387b10b5621a42c180df04e21d7c3978239090e278c0ac802982f62882010c00d004208440a580290f6500ae114800b05461b0c0bb87b2802713943d9400b8f661394059800b00261ed400480ef0f6204a40448073000e1a2c08c802b0d86087c2138717061e0f2c038802f0e5e09144ef81230b5e1e5c25888c9021a0392017c7b30016022434587b5001204a400380ef0f62004c01586c300e20e5410f87170232040403b800502ae05fc11e844f023a04b4082860f0aca03ac02e8143012e00dc3cb806f014e0642015c68b02321ecc0388395142621a4122827102fe1cba009c00b001b05440ca400b83161ed2004c00310e6002400580130019005e0a882a8801b00340a8814b029e0d741538500802701a40058009001a000c1518017005e287c0188129007213e431586290b7214e42c285f9050a0114069804f024225bc15682b10e420774009811304421c1c00780ff0e55004e090800300fa00ac4ea8211015e035c0a380f907da03040e08012809f000c0fc81fb06b207fc05a8119127a21a439840458e4625bc12281f9013e1d8a01cc003001a0a8c1bb8035022602241ac81fb0722017a018c003143e0a8c12385b31036139c27c8001006a0884089402f801a000c151802f020616cc40d803103f207ec23084f9007200d43af8113070604d43cb4031805e040c2d9881b0b5e20842588003054600c41bb803507220dfc08987230d721d6c11181310e1500c60018161049e003427c84e712f2116c07b85090a1608d43a98233027e0f9405e8481060e242c00f806c805f000c094802f03f204dc27386c30e5e063410f80e112de091438b8141009e16ba017c2a3027a04a4006802f006201cc187403182ce00c2017c00d03f6000c2308309131e0ddc0ff821709f202d4310862b0fe216e449e80c50e56240c383401780d2002c004800d00060a8c12d804501d201cc16780750132118409e81fb0062005c04d8167016a0fec003802f061e046427c8157021618ac2dc82b103b200dc023805504ba087c45440998012096c006800b00d20114074813701ea0f2c04c40e9801a000c08185b3103603a404480b5006a13e407b80048207093c0ad82ab03f207a409940e98006096c27380e90d850116034800b001200340018a1f008a091c2d985611036139c27c875f07220e0c06981fb05061e5a022c0030016287c004825b00d2003400381710306011405a83cb006a046428084f910d204dc31587630a72034a03ac25b017501a60058009000609fc0348a3100ea09c4001810304b6088405a80350232001c0bf824f1152287c311410384f2040c00140d3800602240b980b480eb09e40068003020605440a782a901e901a613f8003043e28c2005c075043e002403a800309ce00140058003001a1c5c007879702b208a438b827f00060a8c05a8395024e04ac0ae88cb05621cbc0ec824f000e034c0344159829e0544486412b84fe000c2d7859b0b65002e00181f9001600e40fc8133025608fc12d81290e5e07a4496800482570034095803903f204cc0fd800301d201dc04480b50232087c38b818102b206143cb83870acd0616006822f076a183c0ed418184fe001c12781e9055616bc4108817011904ae0a5811582a203a6033800680eb002400184e700e9034e09b813c80eb03a406980b5022a18ac2dc812b000a01d40aec27902ba001a03ac6c3016a06043978075135a07640f086df034101d603a872e83030a8c266813c82570454313854f0d8603a400681810005045636180e9001a000c08a8617025606060fc80310b561ec424681ef09aa12fc002412b81a602d4001839509f2064c095411581a602d40018603022a0e5427c81930009045636180e901a602d4001800d03f200c42d587b1091a13e40f783870f2e001425f882708720f9416889cc81d3034c05a8003047e096c094814b022a046452185af0b66) (ReplayFast.packedGroup 5 0xb3a005c23b131d002600786c70002139c01a8027002e1d2400c8127006a000422f81ef001605342488009049e059407885b1002217fc03c82b7085500263a4849108be07bc0a68009014600cc03587010156052c0a78501045a1d940ac801d048600544bc401d8922117c0f7814d0012049c0518024802b052c07e8487006200a44f1400b899a005c0518033006a01ac38080ab045a04a400a807300161e74002808101ce14040b38111018e015c086801d076a033c029805b008e00da005c0170e9201ac38086710eaa028c0198035015608b400a812903de000422f8019024e0e04002800b0a0212340b38111075a01440b88077003a25e412288110b6616d42b0854f015a025419f400b870201ac38086710eaa04a40f78127076e11c423e800b12f2091440885b10b6616d42db856d0ac217e412a807d0faa1f5c2358411082e01241f783e702d6018c13a819903a1005e00084e7006a009c0aa8039002e0064000849108be093c090814d03c20acc03087e50b5e16c42d985b5002212c42c685810a9e078c0d981b900f613540e68481007604ec016853f0a7a16240e2808b033d005e00084e7006a00ac0a580b3029e0544280868f01b6005a01cc0010056139c011401582520052013c0ef0f7d00960e987e50b62009c012858d0bfe06e4215818f0a9200fa01ac00109ce06c2018c059047100be27388b88057003c45d402380461a3a010c21f0186054403f401d81fa05fa00cc00109ce01c40d8401582a2061a009c001004622e2007c4e7000100362768000801703f40ba40018da600043a180130f6a07d4005800d02a202ca006c01d00321b0c006862b0b0a1ecc3d880010e86004c3da82650bd605c410881e51102002c00987b5029e003a005c0130f6a00043a1851d0f66002c00987b50f6200640d786c3002a1a2c08d839500021d0c3a98669043a1c5c006862b0a7216142f5807d040a04e40b8807700ca15940ef816d012215d40c440158002089c3a1400d8f6600043a1800d0029002e005801d80261ed4000851d0e85006600082250e8500562d584f880171ecc0008743001600361ca8014801700343d980010e86089400584f8801b1ecc0068880802b089c345400d802a189c2a786290bf218ac2c285390c421fdc3d887b300021d0c113821d044a1a2c38b86c3072a046c08f85ab03ca01f40a4800d0122066a006c395023610441f2875f0fae11ac3a986690a52149c2e1800d01aa1f54058879705aa05bc025400d87ca1d4c3348049091e038c25e84b907de003200ac62b0b0a14e43d880010e86004c3da82650f660edc1df83c107761e24113821d044a)) (q (ReplayFast.packedGroup 4 0x1d22004c51d0f7d001e00781b101da0004097800f03620044005824f003200040098027000e1a3c0688764800f002c00c8009002200ac0098027000205f40518033002a25e412d86550056000400c800902fa002c0088013004e1a3c0518033002a25e412d8169049e16b42d98561019a01dc00389a30f3a0234065860f028a076c0828238802b1a3c0b4824f0b5a16c42ff80cd03d2124409089050f3a0e6c00a890d06b613fc23882bb0422007c0a38447085500560f4868f0242093c482879d073616b42da854f0b6215b42d787f10ce21d542488077000e029409c8447007a02e426d828700860eb40314013805608a400440118002139c01a80091176052c05181150065002e00480010016139c0be8168801700d4000800b025200ba005c00109ce055400880350012004c00a8073000e109c187821300e601ac3808023000e109c238808d0016069400c8121002e25e412289df024616bc3ce87f1073604344da401780d61c0401180410422001c046821300e6109c238800b034a01dc00c80fb0196041430781db0f3a03744d1400b8032006c005810d01b2242a00ac0a3006500460048011015601ac05180330042221a008c00110c2000401a8153002a053c039850109ce021c1a781111366004446d4015801208a444740119096) (ReplayFast.packedGroup 2 0x107000a0004003800f0022000a002c001001e22e4003800f0006002c042809d0e32001400687c5001225fc4bc82b50175004610e88b88007000c3a4400b8002139c00280070016000c3a488bb002207940008491097e013410e87188023001c0018749010a22ea005c00f0f7e06c400380030a3a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h66 h73 h92 h113 h124 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1232,Z2424,Z3784⟩,⟨Z453,Z1562,(R u37 Z2716 37),Z3948⟩,⟨(R u71 Z740 71),(R u37 Z1876 37),(R (R Z3209 u122 122) u125 125),(R Z4031 u124 124)⟩,⟨Z976,Z2230,Z3510,Z4130⟩⟩,⟨⟨Z141,(R u92 Z1423 92),(R u121 (R u113 Z2523 113) 121),Z3858⟩,⟨Z529,Z1604,Z2786,Z3969⟩,⟨Z774,(R u101 Z1934 101),(R u128 Z3310 128),Z4051⟩,⟨Z1051,Z2258,Z3577,Z4146⟩⟩,⟨⟨(R Z270 u5 5),Z1501,(R (R Z2620 u49 49) u59 59),Z3886⟩,⟨Z605,Z1728,Z2813,Z3992⟩,⟨(R u65 Z849 65),Z2026,Z3353,Z4072⟩,⟨Z1126,Z2344,Z3635,Z4163⟩⟩,⟨⟨(R u7 Z336 7),Z1536,Z2661,Z3923⟩,⟨Z676,(R Z1817 u97 97),(R u128 Z2900 128),(R Z4014 u124 124)⟩,⟨Z908,Z2170,Z3434,Z4109⟩,⟨Z1193,Z2375,Z3716,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1309 u25 25) u28 28),Z2436,Z3792⟩,⟨Z482,Z1566,(R u101 Z2742 101),Z3953⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4035⟩,⟨(R Z992 u28 28),Z2234,Z3519,Z4134⟩⟩,⟨⟨Z160,(R u92 Z1434 92),(R u113 (R Z2537 u97 97) 113),Z3863⟩,⟨Z544,(R Z1627 u28 28),Z2793,(R Z3977 u124 124)⟩,⟨Z778,(R u101 Z1939 101),Z3321,Z4056⟩,⟨Z1067,(R Z2270 u124 124),Z3591,(R Z4150 u124 124)⟩⟩,⟨⟨(R u7 Z306 7),Z1506,Z2649,Z3900⟩,⟨Z629,Z1749,Z2824,Z3997⟩,⟨Z865,Z2033,Z3375,(R Z4076 u124 124)⟩,⟨(R u7 Z1139 7),Z2358,Z3654,Z4167⟩⟩,⟨⟨(R u7 Z341 7),Z1543,Z2665,Z3927⟩,⟨Z696,Z1836,(R u58 (R u57 Z2949 57) 58),Z4018⟩,⟨Z919,(R (R Z2194 u41 41) u59 59),Z3445,Z4113⟩,⟨Z1197,Z2385,Z3724,Z1197⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1339 u89 89) u122 122),(R Z2458 u64 64),Z3823⟩,⟨Z496,Z1572,Z2766,Z3958⟩,⟨Z764,Z1905,(R (R Z3263 u123 123) u125 125),Z4041⟩,⟨Z1019,Z2240,Z3540,Z4138⟩⟩,⟨⟨Z187,Z1447,Z2594,Z3874⟩,⟨(R Z572 u28 28),(R (R Z1631 u28 28) u64 64),Z2798,Z3981⟩,⟨Z807,(R u37 (R u7 Z1973 7) 37),Z3329,Z4061⟩,⟨Z1097,(R u101 Z2311 101),Z3615,Z4154⟩⟩,⟨⟨(R u71 Z319 71),Z1515,Z2653,Z3906⟩,⟨(R (R Z647 u69 69) u73 73),Z1765,Z2869,Z4001⟩,⟨Z880,(R Z2139 u41 41),Z3386,Z4087⟩,⟨Z1151,Z2366,Z3665,Z1151⟩⟩,⟨⟨(R u71 Z362 71),Z1553,Z2679,(R Z3933 u124 124)⟩,⟨(R u7 Z707 7),Z1844,(R u58 (R u57 Z2953 57) 58),Z4023⟩,⟨Z926,(R (R Z2219 u105 105) u123 123),Z3467,Z4118⟩,⟨Z1201,Z2392,Z3758,Z1201⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u128 Z2480 128),Z3829⟩,⟨Z509,Z1592,Z2775,Z3964⟩,⟨Z770,(R u37 Z1909 37),(R u128 Z3298 128),(R Z4047 u124 124)⟩,⟨Z1034,Z2250,Z3569,Z4142⟩⟩,⟨⟨Z261,(R (R Z1495 u89 89) u125 125),(R (R Z2615 u49 49) u59 59),Z3882⟩,⟨(R u92 Z591 92),(R u37 (R u1 Z1672 1) 37),Z2807,Z3987⟩,⟨Z811,(R u101 (R u71 Z1999 71) 101),Z3339,Z4068⟩,⟨Z1102,Z2330,Z3619,Z4158⟩⟩,⟨⟨(R u71 Z328 71),Z1532,Z2657,Z3916⟩,⟨Z671,Z1791,(R Z2884 u64 64),Z4009⟩,⟨Z897,(R (R Z2166 u105 105) u122 122),Z3427,Z4105⟩,⟨Z1182,Z2371,Z3696,Z1182⟩⟩,⟨⟨Z441,Z1557,(R Z2697 u124 124),Z3938⟩,⟨(R u7 Z723 7),Z1865,(R (R (R Z3077 u28 28) u59 59) u64 64),Z4027⟩,⟨Z958,Z2224,Z3500,Z4125⟩,⟨Z1212,Z2409,Z3762,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1233,Z2432,Z3787⟩,⟨Z455,Z1563,(R (R Z2722 u49 49) u61 61),Z3949⟩,⟨(R u71 Z742 71),(R u37 Z1879 37),Z3211,Z4032⟩,⟨Z977,Z2231,Z3512,Z4131⟩⟩,⟨⟨Z152,(R u92 Z1428 92),(R u121 (R u113 Z2525 113) 121),Z3860⟩,⟨Z538,Z1606,Z2788,Z3972⟩,⟨Z775,(R u101 Z1936 101),(R u128 (R Z3315 u124 124) 128),Z4053⟩,⟨Z1054,Z2260,Z3578,Z4147⟩⟩,⟨⟨Z287,Z1502,(R Z2645 u123 123),Z3896⟩,⟨Z609,Z1729,Z2815,Z3993⟩,⟨(R u113 (R u65 Z853 65) 113),Z2028,Z3359,Z4073⟩,⟨Z1127,Z2345,Z3644,Z4164⟩⟩,⟨⟨(R u7 Z338 7),Z1537,Z2662,Z3924⟩,⟨Z678,Z1818,Z2908,Z4015⟩,⟨(R Z913 u66 66),Z2188,Z3436,Z4110⟩,⟨Z1194,Z2377,Z3719,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1326 92),Z2442,Z3806⟩,⟨Z485,Z1568,(R u113 (R u101 Z2745 101) 113),Z3954⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4038⟩,⟨(R Z994 u28 28),Z2235,Z3524,Z4135⟩⟩,⟨⟨Z161,(R (R u92 Z1442 92) u124 124),(R Z2564 u49 49),Z3864⟩,⟨Z546,(R (R Z1628 u28 28) u64 64),Z2794,Z3978⟩,⟨Z780,(R u101 Z1941 101),Z3322,Z4057⟩,⟨(R Z1072 u69 69),(R Z2274 u124 124),Z3596,Z4151⟩⟩,⟨⟨(R u7 Z315 7),Z1511,Z2650,Z3902⟩,⟨Z635,Z1752,Z2829,Z3998⟩,⟨Z875,Z2034,Z3382,Z4077⟩,⟨(R u7 Z1141 7),Z2361,Z3656,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1544,Z2666,Z3928⟩,⟨Z701,Z1839,(R u58 (R u57 Z2950 57) 58),Z4019⟩,⟨Z921,(R Z2195 u59 59),Z3446,Z4114⟩,⟨Z1198,Z2386,Z3743,Z1198⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1341,(R Z2459 u64 64),Z3825⟩,⟨Z499,Z1580,Z2769,Z3960⟩,⟨Z765,(R u37 Z1906 37),(R u128 Z3292 128),Z4042⟩,⟨Z1023,Z2241,Z3545,Z4139⟩⟩,⟨⟨Z247,(R (R Z1469 u25 25) u61 61),Z2601,Z3875⟩,⟨Z573,(R (R Z1632 u28 28) u64 64),Z2799,Z3982⟩,⟨Z808,(R u37 (R u7 Z1974 7) 37),Z3333,(R Z4062 u124 124)⟩,⟨Z1098,(R u101 Z2317 101),Z3616,(R Z4155 u124 124)⟩⟩,⟨⟨(R u71 Z320 71),Z1516,Z2654,Z3908⟩,⟨Z652,Z1773,(R Z2880 u64 64),Z4002⟩,⟨Z889,Z2156,Z3388,Z4091⟩,⟨(R u71 Z1167 71),Z2367,Z3670,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1554,Z2685,(R Z3934 u124 124)⟩,⟨(R u7 Z710 7),Z1845,(R u58 (R u57 Z2954 57) 58),Z4024⟩,⟨Z932,(R (R Z2220 u105 105) u123 123),Z3469,Z4120⟩,⟨Z1202,Z2394,Z3759,Z1202⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1393 u89 89) u123 123),Z2483,Z3830⟩,⟨Z512,Z1594,Z2779,Z3965⟩,⟨Z771,(R u37 Z1910 37),(R u128 Z3304 128),Z4048⟩,⟨(R Z1044 u5 5),Z2251,Z3572,Z4143⟩⟩,⟨⟨Z264,(R (R Z1496 u89 89) u125 125),(R (R Z2616 u49 49) u59 59),Z3883⟩,⟨Z594,Z1712,Z2808,Z3988⟩,⟨(R u1 Z823 1),Z2011,Z3341,Z4069⟩,⟨Z1121,Z2333,Z3620,(R Z4159 u124 124)⟩⟩,⟨⟨(R u71 Z330 71),Z1533,Z2658,Z3920⟩,⟨Z673,Z1799,(R Z2885 u64 64),Z4010⟩,⟨Z899,(R (R Z2167 u105 105) u122 122),Z3430,Z4106⟩,⟨Z1184,Z2372,Z3707,Z1184⟩⟩,⟨⟨Z444,Z1558,(R Z2699 u124 124),Z3940⟩,⟨Z728,Z1867,Z3158,Z4028⟩,⟨Z966,Z2227,Z3505,(R Z4126 u124 124)⟩,⟨Z1220,Z2412,Z3763,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1288,Z2433,Z3789⟩,⟨Z463,Z1564,(R u113 (R u101 Z2732 101) 113),Z3951⟩,⟨(R u71 Z745 71),(R u37 Z1880 37),Z3231,Z4033⟩,⟨Z980,Z2232,Z3515,Z4132⟩⟩,⟨⟨Z155,(R u92 Z1431 92),(R u121 (R u113 Z2529 113) 121),Z3861⟩,⟨(R Z540 u73 73),Z1608,Z2790,Z3973⟩,⟨Z776,(R u101 Z1937 101),Z3317,Z4054⟩,⟨Z1058,Z2262,Z3579,Z4148⟩⟩,⟨⟨Z293,Z1503,Z2647,Z3897⟩,⟨(R Z625 u5 5),Z1733,Z2817,Z3994⟩,⟨(R u113 (R u65 Z856 65) 113),Z2029,Z3372,Z4074⟩,⟨Z1128,Z2354,Z3645,(R Z4165 u124 124)⟩⟩,⟨⟨(R u7 Z339 7),Z1539,Z2663,Z3925⟩,⟨Z685,Z1825,(R u58 (R u57 Z2947 57) 58),Z4016⟩,⟨(R Z914 u66 66),(R (R Z2191 u41 41) u59 59),Z3437,(R Z4111 u124 124)⟩,⟨Z1195,Z2382,Z3721,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u92 Z1328 92),Z2444,Z3811⟩,⟨(R (R Z488 u66 66) u73 73),Z1569,Z2753,Z3956⟩,⟨Z758,(R u101 Z1901 101),(R (R Z3236 u59 59) u64 64),Z4039⟩,⟨(R Z995 u28 28),Z2236,Z3528,Z4136⟩⟩,⟨⟨Z163,(R (R u92 Z1445 92) u124 124),Z2586,Z3866⟩,⟨(R Z569 u28 28),(R (R Z1629 u28 28) u64 64),Z2796,Z3979⟩,⟨Z796,(R u37 (R u7 Z1962 7) 37),Z3325,Z4058⟩,⟨Z1076,Z2276,Z3613,Z4152⟩⟩,⟨⟨(R u7 Z316 7),Z1512,Z2651,Z3904⟩,⟨Z641,Z1755,Z2859,Z3999⟩,⟨Z877,Z2061,Z3384,Z4078⟩,⟨(R u7 Z1145 7),Z2362,Z3658,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1545,Z2667,Z3930⟩,⟨Z703,Z1842,(R u58 (R u57 Z2951 57) 58),Z4020⟩,⟨Z922,(R (R Z2217 u105 105) u123 123),Z3452,Z4115⟩,⟨Z1199,Z2388,Z3756,Z1199⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2460 u64 64),Z3826⟩,⟨Z500,Z1590,Z2772,Z3962⟩,⟨Z768,(R u37 Z1907 37),(R u128 Z3293 128),Z4043⟩,⟨Z1028,Z2242,Z3550,Z4140⟩⟩,⟨⟨Z258,(R (R Z1470 u25 25) u61 61),Z2604,Z3880⟩,⟨(R u92 Z575 92),(R u128 (R u92 Z1639 92) 128),Z2802,Z3983⟩,⟨Z809,(R u101 (R u71 Z1988 71) 101),Z3334,Z4064⟩,⟨Z1099,(R (R Z2325 u105 105) u125 125),Z3617,Z4156⟩⟩,⟨⟨(R u71 Z321 71),Z1530,Z2655,Z3909⟩,⟨Z659,Z1787,(R Z2881 u64 64),Z4007⟩,⟨Z892,(R (R Z2164 u105 105) u122 122),Z3390,(R Z4097 u124 124)⟩,⟨(R u71 Z1169 71),Z2368,Z3689,(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1555,Z2686,Z3935⟩,⟨(R u7 Z716 7),Z1848,(R u58 (R u57 Z2955 57) 58),Z4025⟩,⟨Z935,(R (R Z2222 u105 105) u123 123),Z3488,Z4121⟩,⟨Z1205,Z2401,Z3760,Z1205⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 Z1421 92),(R u121 (R u113 Z2516 113) 121),Z3832⟩,⟨Z515,Z1595,Z2781,Z3966⟩,⟨Z772,(R u37 Z1912 37),(R u128 Z3305 128),Z4049⟩,⟨(R Z1046 u5 5),Z2253,Z3574,(R Z4144 u124 124)⟩⟩,⟨⟨Z267,(R (R Z1498 u89 89) u125 125),(R (R Z2618 u49 49) u59 59),Z3884⟩,⟨Z599,Z1724,Z2810,Z3990⟩,⟨(R u65 Z843 65),Z2022,Z3351,Z4070⟩,⟨Z1123,Z2340,Z3632,Z4161⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1534,Z2659,Z3921⟩,⟨Z674,(R Z1813 u97 97),(R u128 Z2887 128),Z4011⟩,⟨Z901,(R (R Z2168 u105 105) u122 122),Z3432,Z4107⟩,⟨Z1187,Z2373,Z3708,Z1187⟩⟩,⟨⟨Z451,Z1559,Z2700,Z3942⟩,⟨(R u71 Z736 71),Z1868,(R (R Z3182 u61 61) u64 64),Z4029⟩,⟨Z970,Z2228,Z3506,(R Z4127 u124 124)⟩,⟨Z1221,Z2414,Z3764,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1305,Z2435,Z3791⟩,⟨Z479,Z1565,(R u101 Z2736 101),Z3952⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4034⟩,⟨Z982,Z2233,Z3517,Z4133⟩⟩,⟨⟨Z158,(R u92 Z1432 92),(R u121 (R u113 Z2532 113) 121),Z3862⟩,⟨(R Z541 u73 73),Z1609,Z2792,Z3974⟩,⟨Z777,(R u101 Z1938 101),Z3319,Z4055⟩,⟨Z1064,Z2264,Z3589,Z4149⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1504,Z2648,Z3898⟩,⟨Z628,Z1734,Z2821,(R Z3996 u124 124)⟩,⟨Z864,Z2031,Z3373,Z4075⟩,⟨(R u7 Z1135 7),Z2356,Z3651,(R Z4166 u124 124)⟩⟩,⟨⟨(R u7 Z340 7),Z1542,Z2664,Z3926⟩,⟨Z689,Z1831,(R u58 (R u57 Z2948 57) 58),Z4017⟩,⟨Z917,(R (R Z2193 u41 41) u59 59),Z3439,Z4112⟩,⟨Z1196,Z2383,Z3722,Z1196⟩⟩⟩,⟨⟨⟨Z61,Z1331,(R Z2456 u64 64),Z3820⟩,⟨Z493,Z1571,Z2757,(R Z3957 u124 124)⟩,⟨Z759,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z3247 128),Z4040⟩,⟨(R Z996 u28 28),Z2239,Z3534,(R Z4137 u124 124)⟩⟩,⟨⟨Z164,(R (R u92 Z1446 92) u124 124),(R Z2593 u122 122),Z3868⟩,⟨(R Z571 u28 28),(R Z1630 u64 64),Z2797,Z3980⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),Z3328,Z4059⟩,⟨Z1087,(R u101 Z2304 101),Z3614,Z4153⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1514,Z2652,Z3905⟩,⟨(R (R Z646 u69 69) u73 73),(R (R Z1761 u66 66) u97 97),Z2862,Z4000⟩,⟨Z879,Z2117,Z3385,Z4085⟩,⟨(R u7 Z1148 7),Z2365,Z3663,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1546,Z2674,Z3932⟩,⟨Z704,Z1843,(R u58 (R u57 Z2952 57) 58),Z4022⟩,⟨Z924,(R Z2218 u105 105),Z3458,Z4116⟩,⟨Z1200,Z2389,Z3757,Z1200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2461 u64 64),Z3828⟩,⟨Z503,Z1591,Z2773,Z3963⟩,⟨Z769,(R u37 Z1908 37),(R u128 Z3294 128),Z4044⟩,⟨Z1032,Z2243,Z3564,Z4141⟩⟩,⟨⟨Z260,(R Z1471 u61 61),Z2613,Z3881⟩,⟨(R u92 Z588 92),(R u37 (R u1 Z1666 1) 37),Z2806,Z3984⟩,⟨Z810,(R u101 (R u71 Z1997 71) 101),Z3335,Z4067⟩,⟨Z1100,Z2329,Z3618,Z4157⟩⟩,⟨⟨(R u71 Z327 71),Z1531,Z2656,Z3910⟩,⟨Z664,Z1788,(R Z2883 u64 64),Z4008⟩,⟨Z895,(R Z2165 u105 105),Z3413,Z4103⟩,⟨(R u71 Z1171 71),Z2369,Z3690,(R u71 Z1171 71)⟩⟩,⟨⟨Z440,Z1556,Z2689,Z3936⟩,⟨(R u7 Z719 7),Z1852,(R u58 (R u57 Z2956 57) 58),Z4026⟩,⟨Z940,Z2223,Z3489,Z4124⟩,⟨Z1209,Z2404,Z3761,Z1209⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1422 92),(R u121 (R u113 Z2519 113) 121),Z3854⟩,⟨Z519,Z1603,Z2784,Z3968⟩,⟨Z773,(R u101 Z1933 101),(R u128 Z3306 128),Z4050⟩,⟨(R Z1049 u5 5),Z2254,Z3575,Z4145⟩⟩,⟨⟨(R Z269 u5 5),Z1500,(R Z2619 u59 59),Z3885⟩,⟨Z602,Z1726,Z2811,Z3991⟩,⟨(R u113 (R u65 Z847 65) 113),Z2025,Z3352,Z4071⟩,⟨Z1124,Z2342,Z3633,(R Z4162 u124 124)⟩⟩,⟨⟨Z334,Z1535,Z2660,Z3922⟩,⟨Z675,(R Z1814 u97 97),(R u128 Z2896 128),Z4013⟩,⟨Z905,(R Z2169 u122 122),Z3433,Z4108⟩,⟨Z1189,Z2374,Z3715,Z1189⟩⟩,⟨⟨Z452,Z1560,(R u37 Z2710 37),Z3945⟩,⟨(R u71 Z739 71),(R u37 Z1873 37),(R u128 Z3200 128),Z4030⟩,⟨Z974,Z2229,Z3508,Z4128⟩,⟨Z1224,Z2420,Z3776,Z1224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
