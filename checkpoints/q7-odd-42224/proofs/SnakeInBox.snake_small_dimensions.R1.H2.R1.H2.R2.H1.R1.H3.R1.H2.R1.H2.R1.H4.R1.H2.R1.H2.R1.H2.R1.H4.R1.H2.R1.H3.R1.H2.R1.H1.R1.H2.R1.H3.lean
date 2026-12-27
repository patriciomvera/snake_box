import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2483200 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550840499) (lf 106390194929471084095537232) (lf 3260675)) (node (lf 82814444134824463330082835) (lf 565315) (lf 7584161895) (lf 3260743)) (node (lf 10478164982626875768844) (lf 53331750395921) (lf 62129856946281) (lf 3375485)) (node (lf 88858040197222780681601030) (lf 14564384981) (lf 8389615675) (lf 125355869110316))) (node (node (lf 4630585349) (lf 4362526773) (lf 9445746397716005191840) (lf 3260687)) (node (lf 117110136283283) (lf 13758931077) (lf 7449976939) (lf 3490133)) (node (lf 14966579351) (lf 5839151123) (lf 9445818464106941382832) (lf 11275395112)) (node (lf 10994736881380318601250) (lf 14832853203) (lf 14020102025499227553884) (lf 14227767350))) (node (node (lf 22541129293829) (lf 34638576050203) (lf 1876069) (lf 3359011)) (node (lf 118207768879251) (lf 1044953874094915720) (lf 68726792429613) (lf 3391845)) (node (lf 1008894837821505680) (lf 102762974726248130400518164) (lf 2023603) (lf 92369177608216)) (node (lf 3288719403) (lf 123709890978005) (lf 9445881521099197104318) (lf 15301640256))) (node (node (lf 1302673) (lf 35738356244511) (lf 61029942616135) (lf 3359035)) (node (lf 50029725442067) (lf 100344827939109294114897932) (lf 69826572574827) (lf 3408241)) (node (lf 95119098552483) (lf 135804116066455) (lf 1040503) (lf 117658213859356)) (node (lf 35737416605713) (lf 69825498701855) (lf 70926889525313) (lf 125358553464916)))) (node (node (node (lf 9518817198302440767492) (lf 12550824083) (lf 106390194929471083827036192) (lf 3416479)) (node (lf 7748434236364146507923) (lf 1614019) (lf 7584161833) (lf 3195211)) (node (lf 4228128799) (lf 15101206733) (lf 111225898279995991999184976) (lf 3473789)) (node (lf 127005338443943) (lf 14564384921) (lf 8255135803) (lf 123157382692916))) (node (node (lf 11074183301) (lf 4362526745) (lf 1859683) (lf 3277077)) (node (lf 117108257235077) (lf 125908377247941) (lf 16040960235) (lf 3424599)) (node (lf 53328528793629) (lf 14698602707) (lf 958547) (lf 1105974)) (node (lf 1053944579064430763) (lf 14967070875) (lf 139105067180253) (lf 15435874358))) (node (node (lf 92919001391241) (lf 9224227823600260169882) (lf 107598678076773038304280644) (lf 3162407)) (node (lf 1253401) (lf 12175328519692063703106) (lf 139104127639781) (lf 3539301)) (node (lf 11208532131) (lf 990910679573217428) (lf 1859795) (lf 102264782405656)) (node (lf 7449600047) (lf 139103322218709) (lf 8658083965) (lf 17046683712))) (node (node (lf 1187857) (lf 69823350956063) (lf 108203214755541699262988326) (lf 3375425)) (node (lf 120409073901723) (lf 15906480325) (lf 110620845065368920025317422) (lf 3391859)) (node (lf 125906229436579) (lf 9076770979996205891734) (lf 8523800679) (lf 94569274638376)) (node (lf 132503030849709) (lf 123710025195735) (lf 8657838145) (lf 126458870415456)))) (node (node (node (lf 1335443) (lf 99517749035156) (lf 123710025212065) (lf 3522821)) (node (lf 46731190542357) (lf 1613893) (lf 16175145191) (lf 3457357)) (node (lf 6375596055) (lf 15101206673) (lf 132507192107185) (lf 3383707)) (node (lf 1044931881915957412) (lf 15101272217) (lf 17114816747) (lf 138550545711156))) (node (node (lf 188423) (lf 4362510361) (lf 7181492323) (lf 3195163)) (node (lf 117110136283269) (lf 12027664488512300269574) (lf 1941613) (lf 3318163)) (node (lf 53330676293661) (lf 48933972369477) (lf 1007715) (lf 1695879)) (node (lf 11068532859376786292772) (lf 53332555816989) (lf 1153060609606910172) (lf 12482773050))) (node (node (lf 24740957921293) (lf 12148121757) (lf 107598678076771388835266596) (lf 3309867)) (node (lf 972865490711134356) (lf 1925325) (lf 139104127590605) (lf 3457383)) (node (lf 8338730055520019054755) (lf 48934106488855) (lf 1024117) (lf 138548666662936)) (node (lf 16040468655) (lf 8265136760400524181660) (lf 8658083937) (lf 14362894422))) (node (node (lf 5436088337) (lf 69823216672815) (lf 9076870068535266394278) (lf 3522881)) (node (lf 18143888236565) (lf 778319) (lf 140203907735783) (lf 3408249)) (node (lf 125906229469349) (lf 5973401685) (lf 7986667575) (lf 13087604776)) (node (lf 132503030833297) (lf 123710025162911) (lf 141304224686305) (lf 131956697071716)))) (node (node (node (lf 1089541) (lf 4228309031) (lf 123709890896033) (lf 3178765)) (node (lf 83417800140907063963435012) (lf 11953868503918561476612) (lf 132506789388457) (lf 3375445)) (node (lf 12819112095) (lf 5839167571) (lf 132507057660081) (lf 3506559)) (node (lf 32438747504683) (lf 6376087579) (lf 2072701) (lf 548918))) (node (node (lf 1368199) (lf 532521) (lf 15369789603) (lf 3473693)) (node (lf 47832446984211) (lf 14564335813) (lf 68727060930661) (lf 3440993)) (node (lf 88521223381137) (lf 102762089264516544363790356) (lf 111830139851395718072385586) (lf 15301927012)) (node (lf 11879686315) (lf 53332555702301) (lf 115457138711704186634616894) (lf 1695808))) (node (node (lf 253969) (lf 138550948757660) (lf 1044961022799544484) (lf 3359031)) (node (lf 1269787) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 3285391)) (node (lf 55528357437477) (lf 103367511405016791359471638) (lf 8389566549) (lf 10469425180)) (node (lf 16040583343) (lf 53332690034775) (lf 8658067569) (lf 16107724912))) (node (node (lf 1543675923) (lf 105015844126878) (lf 1908841) (lf 3227973)) (node (lf 10477894764999764770828) (lf 1827023) (lf 140203773452463) (lf 3506553)) (node (lf 125906229436549) (lf 6510288981) (lf 13872528069060857757784) (lf 138549740404776)) (node (lf 1466419) (lf 9371954918371161129118) (lf 3195139) (lf 1466419))))) (node (node (node (node (lf 155653) (lf 12148170915) (lf 106389051217826615441096736) (lf 3293443)) (node (lf 10134659219) (lf 581699) (lf 7584161893) (lf 3293511)) (node (lf 14832378013) (lf 62128917192721) (lf 62129856946257) (lf 3391869)) (node (lf 88859811084653856798556166) (lf 119311441764505) (lf 8523833435) (lf 12080037940))) (node (node (lf 4630683653) (lf 3691421721) (lf 9445746397716005126304) (lf 3326223)) (node (lf 99516339658901) (lf 15369674949) (lf 7315742763) (lf 3539285)) (node (lf 14966841503) (lf 14430150867) (lf 9445818463007429755056) (lf 11543830572)) (node (lf 102816082649251) (lf 16846135515) (lf 14020088513050675347548) (lf 14362001462))) (node (node (lf 9740061023700435124228) (lf 11585104751532957909034) (lf 57731139264581) (lf 3391779)) (node (lf 118208171548823) (lf 1044953874766020744) (lf 59930162339885) (lf 3424613)) (node (lf 1335331) (lf 119311307530437) (lf 2056419) (lf 94568200896536)) (node (lf 7449468971) (lf 139103322218715) (lf 9445881518900173848766) (lf 15435874368))) (node (node (lf 1433745) (lf 69823350956091) (lf 61029942616103) (lf 3391803)) (node (lf 50031738724379) (lf 14027432133) (lf 69826572574823) (lf 3457393)) (node (lf 99517145063587) (lf 9076798002144061571270) (lf 974951) (lf 123155772080156)) (node (lf 62126769446957) (lf 69825364451415) (lf 70926889394241) (lf 126458065109076)))) (node (node (node (lf 1204357) (lf 1482805) (lf 106390194929469984315408416) (lf 3449251)) (node (lf 1220629) (lf 1630403) (lf 132506789404901) (lf 3244363)) (node (lf 6375612447) (lf 16174948557) (lf 111225898279995991999184944) (lf 3506557)) (node (lf 1035923583015338118) (lf 15101272277) (lf 17114833147) (lf 125356405981236))) (node (node (lf 13221666949) (lf 532535) (lf 6913040483) (lf 3211543)) (node (lf 117110136316053) (lf 125908377182341) (lf 16040943843) (lf 3490135)) (node (lf 53328528777241) (lf 14430134419) (lf 1007735) (lf 524295)) (node (lf 1417261) (lf 9224371956933029675162) (lf 16980599021) (lf 16107044918))) (node (node (lf 10268844169) (lf 12550840493) (lf 107598678076773038304280612) (lf 3260711)) (node (lf 84628054144109948558278664) (lf 1695949) (lf 139104396091621) (lf 3359079)) (node (lf 11476967587) (lf 972894631594852500) (lf 1859763) (lf 10201071640)) (node (lf 11879702699) (lf 139103322218701) (lf 70927023841393) (lf 1695939))) (node (node (lf 2214731785) (lf 69823216705591) (lf 131407143526567) (lf 3408193)) (node (lf 837756402579759250) (lf 15906611405) (lf 110621361578709332567638062) (lf 3424627)) (node (lf 99517413531813) (lf 9076798002144061472918) (lf 8523800663) (lf 98967321215016)) (node (lf 132503030849705) (lf 140202833862875) (lf 141304359002353) (lf 131956428636256)))) (node (node (node (lf 1597587) (lf 4228309043) (lf 123710025113761) (lf 3547567)) (node (lf 46732801155093) (lf 55531042086981) (lf 132506789404841) (lf 3178833)) (node (lf 6375858207) (lf 16174948497) (lf 132507191877809) (lf 3408255)) (node (lf 1044928033423917192) (lf 1794139) (lf 17114816731) (lf 139650057355316))) (node (node (lf 319495) (lf 532533) (lf 6913024035) (lf 3244315)) (node (lf 6641530511650192507012) (lf 12027736546106338197510) (lf 62129722712165) (lf 3342687)) (node (lf 87045020344130017658339344) (lf 46734814781461) (lf 811091) (lf 14228185172)) (node (lf 90673421184014633310388236) (lf 53332555767885) (lf 2089087) (lf 548928))) (node (node (lf 24740957888517) (lf 16980025517) (lf 107598678076773038304034852) (lf 3440941)) (node (lf 972861642219094152) (lf 1794243) (lf 9298240007368016167084) (lf 3539303)) (node (lf 1351717) (lf 52232641372183) (lf 958565) (lf 92369446043676)) (node (lf 12819226795) (lf 9298167940976811278492) (lf 8658083905) (lf 15033983072))) (node (node (lf 11879456905) (lf 69823216672799) (lf 9076843046387410583718) (lf 3547567)) (node (lf 51129237069845) (lf 909391) (lf 132507192058031) (lf 3424633)) (node (lf 125905424130181) (lf 48934106603545) (lf 17114783975) (lf 13892911144)) (node (lf 132503030800529) (lf 140202833862815) (lf 141304157569248) (lf 138553766936676)))) (node (node (node (lf 872488965) (lf 4228309015) (lf 141302345474209) (lf 3162383)) (node (lf 99516071190675) (lf 11953940561512599404548) (lf 15638241449) (lf 3391829)) (node (lf 14966595743) (lf 6107603027) (lf 9445818464107210014928) (lf 3539327)) (node (lf 32438613270563) (lf 6107586587) (lf 114852675792889672658419804) (lf 1597494))) (node (node (lf 1630343) (lf 532505) (lf 15772475619) (lf 3522845)) (node (lf 84022336846697872777953286) (lf 1044953874766020804) (lf 62129722662989) (lf 3490145)) (node (lf 123705863938201) (lf 102762974726248130400632852) (lf 2056439) (lf 15436144742)) (node (lf 11879686309) (lf 68725987057693) (lf 9445881521099734106334) (lf 14227767360))) (node (node (lf 385041) (lf 1564735) (lf 1062975421309026468) (lf 3408183)) (node (lf 17044376608787) (lf 5436448837) (lf 9298240007367613317292) (lf 3309935)) (node (lf 55528088969221) (lf 103367511432038939215052822) (lf 7852564565) (lf 102265050841116)) (node (lf 1450033) (lf 69825498701915) (lf 8658067553) (lf 16913031292))) (node (node (lf 1812111379) (lf 4362592305) (lf 62129454243941) (lf 3342661)) (node (lf 10478164982626875818004) (lf 1958095) (lf 8855513644349823500462) (lf 3539321)) (node (lf 1368103) (lf 53332287332377) (lf 8523849851) (lf 11543167020)) (node (lf 3959873587) (lf 9371950412022486253726) (lf 3219847) (lf 3959873587))))) (node (node (node (node (lf 286725) (lf 12148170899) (lf 106390194929471084095537184) (lf 3326211)) (node (lf 12013723795) (lf 680003) (lf 62129454227497) (lf 3342663)) (node (lf 1302559) (lf 12396644407632502292496) (lf 62129856946225) (lf 3416479)) (node (lf 96218610196643) (lf 15101272279) (lf 8523833403) (lf 12080119860))) (node (node (lf 78582687194285503361908741) (lf 450613) (lf 9445746397715736690848) (lf 3424531)) (node (lf 117108525703317) (lf 14295801989) (lf 7449960547) (lf 3359063)) (node (lf 1318945) (lf 14698586323) (lf 1007733) (lf 12080701492)) (node (lf 129204361715875) (lf 14832853147) (lf 14020102025498824900700) (lf 15033172022))) (node (node (lf 92919001325701) (lf 11585104751532957909018) (lf 57731139018789) (lf 3506467)) (node (lf 711652314142883974) (lf 1044953874766004360) (lf 132507057873125) (lf 3457381)) (node (lf 3422904355) (lf 121510330671253) (lf 2056403) (lf 98966247473176)) (node (lf 4228243495) (lf 139103053766869) (lf 9408965512754617893054) (lf 16107044928))) (node (node (lf 1433759) (lf 69823350956087) (lf 108203214782563847118798918) (lf 3522875)) (node (lf 10404224882845128286226) (lf 14832771277) (lf 62129856897071) (lf 3482023)) (node (lf 125905424130211) (lf 8191327264458147414166) (lf 974935) (lf 125354795368476)) (node (lf 62125695672337) (lf 69825364418591) (lf 8657969249) (lf 123159664394326)))) (node (node (node (lf 1335429) (lf 12148170901) (lf 123710025212121) (lf 3482023)) (node (lf 15944596496403) (lf 1728707) (lf 15638257893) (lf 3293515)) (node (lf 6375596059) (lf 132506252353741) (lf 111225898279995991730552880) (lf 3539325)) (node (lf 1384489) (lf 123709622493337) (lf 16980599019) (lf 126455917625396))) (node (node (lf 13221798021) (lf 450601) (lf 7181475939) (lf 3277079)) (node (lf 117108525670533) (lf 8412670172895966150788) (lf 15772442795) (lf 3539287)) (node (lf 35736342732817) (lf 14698569875) (lf 974947) (lf 1105984)) (node (lf 59926403915789) (lf 1810525) (lf 17249050845) (lf 16912449590))) (node (node (lf 11342585993) (lf 12550840477) (lf 107598382910851810972958756) (lf 3309863)) (node (lf 88520954929301) (lf 1679555) (lf 132507057823917) (lf 3408231)) (node (lf 11476983971) (lf 990909030104334484) (lf 1728691) (lf 13087473688)) (node (lf 11879702695) (lf 139103322218653) (lf 70927023841377) (lf 14228676692))) (node (node (lf 3288473609) (lf 69823216705583) (lf 131407143297191) (lf 3440961)) (node (lf 981886983952629915) (lf 663631) (lf 132507192090855) (lf 3252619)) (node (lf 95119098552453) (lf 1777753) (lf 8523800631) (lf 11274731560)) (node (lf 97318390276241) (lf 123710025195679) (lf 141304359002337) (lf 138553498501216)))) (node (node (node (lf 1597603) (lf 3691405351) (lf 123709890961617) (lf 3383707)) (node (lf 46731190509573) (lf 46734412128261) (lf 15638257833) (lf 3244369)) (node (lf 10805829787) (lf 8855446076609906966672) (lf 132507057856689) (lf 3441023)) (node (lf 1044931881915957384) (lf 6376104027) (lf 17114816699) (lf 12482723894))) (node (node (lf 581639) (lf 434217) (lf 15504023779) (lf 3391773)) (node (lf 1237015) (lf 15503909063) (lf 62129722712109) (lf 3375457)) (node (lf 87046201075363972919787536) (lf 48933972254741) (lf 811059) (lf 14362001415)) (node (lf 11068532857727317475340) (lf 68725987057749) (lf 115457138711704186634747998) (lf 1597504))) (node (node (lf 42334217805837) (lf 16980025501) (lf 1062977070778040516) (lf 3457325)) (node (lf 972865490711134344) (lf 1925315) (lf 8855504637150434525356) (lf 3441003)) (node (lf 55528088969251) (lf 103367511432038939215151174) (lf 958549) (lf 94568469331996)) (node (lf 12819226791) (lf 9298154428528259072156) (lf 70927023743073) (lf 15302418532))) (node (node (lf 11879587985) (lf 140200551866543) (lf 9076870068535266164902) (lf 3178821)) (node (lf 18143888187405) (lf 1712335) (lf 140203773485287) (lf 3449251)) (node (lf 99517413499013) (lf 6510288983) (lf 17114783959) (lf 116559507521576)) (node (lf 797232803100295312) (lf 140202699612375) (lf 3162371) (lf 131956831289446)))) (node (node (node (lf 1409359877) (lf 3691307031) (lf 9445746397716005191888) (lf 3211535)) (node (lf 117108257235091) (lf 14295867589) (lf 16175145129) (lf 3424597)) (node (lf 12819095707) (lf 5704933395) (lf 8892402629997261095088) (lf 10201653272)) (node (lf 58826892337187) (lf 104576584825608357357961242) (lf 14020102025499227619436) (lf 647222))) (node (node (lf 1122313) (lf 335897) (lf 15504007331) (lf 3178785)) (node (lf 84023517438318590189256710) (lf 972891882010476680) (lf 62129722662957) (lf 3514795)) (node (lf 123705863905425) (lf 102762974708232082422267924) (lf 2023651) (lf 16912539772)) (node (lf 15906250925) (lf 51132995575837) (lf 9445881521099734106302) (lf 14362001472))) (node (node (lf 647185) (lf 35738356244535) (lf 1062977070777794724) (lf 3424567)) (node (lf 32437673631771) (lf 6241787981) (lf 1957999) (lf 3342703)) (node (lf 55528357404677) (lf 118211661586583) (lf 7852433461) (lf 10469507100)) (node (lf 35737416622125) (lf 69825498701911) (lf 8658067521) (lf 15302516836))) (node (node (lf 1812127763) (lf 4362592289) (lf 7047274597) (lf 3162439)) (node (lf 10478164982626875817996) (lf 1712209) (lf 9372022478413690945710) (lf 3187075)) (node (lf 56628540137507) (lf 5973385241) (lf 8389615723) (lf 11543248940)) (node (lf 3959840803) (lf 1843297) (lf 3227907) (lf 3959840803))))) (node (node (node (node (lf 548869) (lf 12550824099) (lf 106390194929471084095471648) (lf 3350935)) (node (lf 14161207443) (lf 811075) (lf 7047258153) (lf 3162443)) (node (lf 2214846487) (lf 12396716465226540220432) (lf 62129856913489) (lf 3441021)) (node (lf 127004935774371) (lf 123709622509721) (lf 8255266875) (lf 116560312827956))) (node (node (lf 13221568645) (lf 4362526761) (lf 9445746396616225063072) (lf 3522835)) (node (lf 99516071190661) (lf 15369543813) (lf 109412288176133265261609002) (lf 3408215)) (node (lf 35736342749213) (lf 14295916691) (lf 958563) (lf 442375)) (node (lf 837765199746654370) (lf 14967070931) (lf 17249050875) (lf 15301640246))) (node (node (lf 10268778629) (lf 12819325099) (lf 59930162274341) (lf 3309861)) (node (lf 963857191810515078) (lf 745549) (lf 139104396091627) (lf 3506533)) (node (lf 87650737709102135901454371) (lf 990910679573217476) (lf 2056371) (lf 10200989720)) (node (lf 7449468967) (lf 123709890928845) (lf 2105473) (lf 16912449600))) (node (node (lf 927837191354318982) (lf 69823350956079) (lf 108203214782563847118798886) (lf 3350935)) (node (lf 10404368998033204142098) (lf 14832738501) (lf 69826572574767) (lf 3359091)) (node (lf 99517413499043) (lf 9076798002144061571222) (lf 974903) (lf 138548935098396)) (node (lf 97318524526761) (lf 105784551419033653416149022) (lf 8657969217) (lf 125359358771296)))) (node (node (node (lf 1597573) (lf 12148056213) (lf 123710025212113) (lf 3514795)) (node (lf 46731190509587) (lf 1859779) (lf 128108608659625) (lf 3342667)) (node (lf 4228112407) (lf 16175079633) (lf 111225898279994892218925104) (lf 3359103)) (node (lf 792726454291169416) (lf 14564368537) (lf 16980599003) (lf 131953475846196))) (node (node (lf 73735) (lf 450585) (lf 6778806307) (lf 3522841)) (node (lf 117110136348821) (lf 1630279) (lf 9224444023324234498218) (lf 3359067)) (node (lf 53328528777233) (lf 1744981) (lf 974931) (lf 1597575)) (node (lf 11068262641749675245580) (lf 53332555817045) (lf 16980484317) (lf 17046683702))) (node (node (lf 11342651529) (lf 16980074677) (lf 107598678058756990325784612) (lf 3195179)) (node (lf 720660063086346376) (lf 1794253) (lf 139104396091597) (lf 3424615)) (node (lf 15235080355) (lf 1761367) (lf 1126035161941164210) (lf 116558433779736)) (node (lf 12819243183) (lf 139103053717709) (lf 8658083953) (lf 14362001475))) (node (node (lf 5435957257) (lf 69823216705567) (lf 9076870068535266394310) (lf 3506497)) (node (lf 1286173) (lf 647239) (lf 140203907735787) (lf 3375481)) (node (lf 99517145063557) (lf 53332287348821) (lf 7986798647) (lf 11274813480)) (node (lf 132503030833321) (lf 140202833862871) (lf 141304358904033) (lf 139653010145376)))) (node (node (node (lf 873787397950718084) (lf 3691405335) (lf 141302345474265) (lf 3211529)) (node (lf 46732801187861) (lf 55531042021381) (lf 16175145189) (lf 3342673)) (node (lf 10805829783) (lf 1728595) (lf 141303419347121) (lf 3473791)) (node (lf 1044931881915941000) (lf 6241869851) (lf 16846119099) (lf 524342))) (node (node (lf 1237127) (lf 434201) (lf 15772459235) (lf 3440925)) (node (lf 47830433718291) (lf 8486466157489704943750) (lf 59930565189677) (lf 3408225)) (node (lf 123705863954585) (lf 102762974726248130400632900) (lf 679987) (lf 15033491552)) (node (lf 11068532859376786243596) (lf 53332555767837) (lf 115457138711704186634747966) (lf 647232))) (node (node (lf 9887797112474236461060) (lf 102266662387868) (lf 1062977070778040484) (lf 3522861)) (node (lf 972865490711117960) (lf 1925339) (lf 9298240007368015970476) (lf 3211631)) (node (lf 55528357404707) (lf 103367511432038939215151126) (lf 8389566565) (lf 98966515908636)) (node (lf 16040452263) (lf 1826911) (lf 70927023611969) (lf 15436636262))) (node (node (lf 1204243) (lf 140200551866527) (lf 9076870067985174806694) (lf 3195205)) (node (lf 51129237020685) (lf 1695943) (lf 140203773485231) (lf 3473785)) (node (lf 125906229502117) (lf 53332287348761) (lf 16577781975) (lf 123156577386536)) (node (lf 1080961229026328720) (lf 8265145767599913156766) (lf 3187075) (lf 1080961229026328720)))) (node (node (node (lf 2483101701) (lf 93696104730988573316399126) (lf 8302034753247350751392) (lf 3244303)) (node (lf 117108525670547) (lf 15369609413) (lf 1925227) (lf 3473749)) (node (lf 12819095703) (lf 6107619411) (lf 9445818464107209818288) (lf 10470088732)) (node (lf 58827831877675) (lf 14967087323) (lf 14020102025499227619420) (lf 1695798))) (node (node (lf 13745036271621) (lf 1531963) (lf 15772442787) (lf 3277089)) (node (lf 87421443301523) (lf 1044949476048404616) (lf 68727060930605) (lf 3375461)) (node (lf 725166411895472272) (lf 102762974726246480931749908) (lf 2023635) (lf 85772107743256)) (node (lf 15906218149) (lf 68725718556701) (lf 9445881521099733975230) (lf 15033172032))) (node (node (lf 9961593105864873607174) (lf 35738356244527) (lf 1892455) (lf 3473719)) (node (lf 32437539397651) (lf 7315529805) (lf 62129856929895) (lf 3375473)) (node (lf 88253503491431971867082756) (lf 122609976533143) (lf 2023543) (lf 116558702215196)) (node (lf 62125695672361) (lf 53332690001951) (lf 70926889525345) (lf 123159530176596))) (node (node (lf 3422773267) (lf 11806492703664705503264) (lf 57731273498665) (lf 3227975)) (node (lf 10478164980977407000588) (lf 62128917192781) (lf 1974385) (lf 3219847)) (node (lf 56628540203047) (lf 6510288921) (lf 8389615707) (lf 13087637548)) (node (lf 3959840787) (lf 70925010329633) (lf 3252619) (lf 3959840787))))))
set_option maxRecDepth 524288 in
private def p2483200 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16400e80210006000442f80bd0c5617ec31880e707360e5c19f4149832a05240cb47df871e029406947dd83d606523e6c3910276035210ec041043a1f343b747d78ed61f46112876c8f9b010410e878d84561db2392c7050c69192e2658456843b087401f864b0d9708ac3a346c182d607bc0cb468185d20b9c2d8421d8c9608cc10e46158b1616c21a8c36d07220e243ef885d0fc90c563f888810fe90876325821d007e017402c801f0042001c00180010e4a11e418a849d092a126c3c7878d0f16179c2b1842b0aa6113c35f86c10c2a182436586f108d215e41a880bd056218b436c8680862b1fdc32580b500de01ac00e8021007a20ec448803d016a1c9424d88771076125424e84790c9601bc0358069003e0074010801901aa034c04d884102d61f743f0828905160a343e683150fb21f5c15e85e70ac6220420986c106ca18243e886f106e215e23f0c83b01aa034c04d816b002e0b2c42188668fbb1f743ea87e1002e210e09b888500cd210600d8021003e01b43258725093a125424d8843045621043bd42cb85960bd417b82ad0579210e32587e384561e9a3f0c88f0fc11c9632580b500de01ac00e8021007a00643f1872f007200ec392883910761ccc432886107221cda40ac6090fd71bc42bc47e9908608423f1c64b043a02d4037806b00d2007c00e8021007a00643f487e310951f9e15a857706d11f8e06c883b02d6065c0f787e306da0e441c48893111a21dc3f3822b102a1f7c3f587e50bce120c2b28319109215e240ac8610f411f8e0b58197107621f43f1888d0fcd1fe62bd84c10b391fa63258019007a008400e801f00d201ac03780b5043a1fe4425883b11221f8e220883b10f60354069809b10fa200400b8193030a1f8c09b80668fc7154c220801710ca061c15787e910c21f8c2b188148fd3154c3d287e90ace205623e842b1102205423448938f9a21843e947f98c96036405a806f00d601a400e8021007a00643fc884b84561e0a3fcc0ef1076212c3f387f911230e44433c867111308ac3d0486790c2218e11587a48ff305c443388230422026c06a8839039a07dc0b8882310c6005c22c8457029a0a7c28c84cb098a0b0c12c82f700ce0b6408c859704911f9e3ee87e110c21f9c1c880d501a604dc3fc8067039a064a425c195032e22240a481710722212c447c8610fcd223643181bd08ad222e34e86f50c6d22260ca8039032e034c04d887d1001192e01f864b0e95221e112874690db06dc436859c90b71b9438448439002083c421464b816a01bc0358069003a008401e801910b6192a441c2a308b1216e438872d0f721ed40d58785109e05ac42d849d0f8a220c3df839101aa034c09b809b00ce005c442c1e7030a063a42dc72d0f72064c0cb81cd10a2019c44187bf0722216a441c55510ae0de41db85e510512206215847d089d212e3ea884b0fc121fe00b887d85120a2c160487b85961f2c17a82f7055a0afa43cc6b7081521de2a985550f1620ec3f048758d8a1b9434f464b803200f400d8021003a007c034806b00da02d406c864b10e71e14438c2250f2d21be0e7811900cd0c56144828b059a1f2c18a82bc90831eac42087a890d31e1c11287a0909b0bd417b82c28c971df432587c110d21cb4105884f0ab61ee442687bf072203540698137041e019c0c981cd032d18ee309863a90d3127424a886890db1c2437286549007200c36046e18dc221ae38286c0909b213442b48698f8a21043e1484d8d3a0edc426464b893605c4325886785120a3c22c464b9072126c0b880390416218c22b84b1036e195430686390202213c41c849b02e2065c0e683bf03ee132c3e34341876e0de42aa8341109a1a7210ec041007e016c02c821d0c95219616182c105c60ab2431c5490a9610e400b809b011121862aa8857076e0de42f48828908b152421c88450695217e1b8885d86320cf242dc13701a9216615a82c290af0edc1bc834090ab18ac429c6ff0c6120a620588290d3521463be81ef0f89213e3c2883b0f75213630586370201212e1c78017013a034a424c33d10161bc2423c30f05851fe63c587d50ff1211604e801690870c9c0444841885612f423d81b7089a194c41fc6f50d8520f63e088390edd20ee055838f01a520e624d8171032520de0cf82c88c97001400180010176060431686d90c9520d638786b4906709ac2dc483180be0b2430e86ff0d1120be2a08210868715241a184588d771af435d482d880a20ae38188298e0a1ada413c8170dc11b7e38786de8d9f1bd43674825876e04c4202470f8e221c3a379c6f50de5208e1028203002d197637a865c90431c54354c6f50d511b9e29c859f0dce1c44380481f813a0c9c1a4481d877e167a40dc13d00cd206637385388c470eb42cd460780be181c31146a187761012307c60f0d41205e3828702902b1afc409c7110d95196638886589023040407d805301be0374407c00900be17e437f861c8bff00242fec5ff0bf9203637286c48ce3184c338480b8e0a1a6a404c06100c609e2403c009059217f4376868a900b1c0c401c7050de120060b1816f002d0b5616a801686730ce4294834089cb05fc27284668fff0bfc1dc840a87630ec41ec84048ffb1e8c1ba87a48ff71e9c24187aa8ff3026c0538163002d1fde394822b0e59088611082290e89) (q (ReplayFast.packedGroup 6 0xbe41fd43f785f20fda15bc28b056d13f617d84fc8fe3138c21584668fdf15dc15a846e8d8b0ad436246218c42017a2fcc5f900111fb61eb85c48ccb19cc33246618e2219823f4c07510dd18ce388881883e307c40f480668bfb039c00485fd0c651a2616484e90d121bfc36b47e58e1e1bba3f0c3d706c51f7e02780d68fb315242a284ae8fa320142cd47cd8ac612042bc463d88fa1f021f2c2b50f850dae1f283e3106104ce02f81330c361bf431e436586ca14fc1b547cb8af6167a310c6d90c411efe2b285670f451e262bd85b88ec71d8c3c447af844a08dc3a342ad85120ab2199c5330666113a3c7c0c106cd1e3618c833a8e07205438147898a42148c17584a905b11de61c487a28eef02d4067460d8ac218321d0c3a1073e0d8a3bac04f01a91d9e11282350ed91d8e144828b0575170e02788588b83170c29d85c085eb0bec17a85208ec3159c3cb475f86320d623adc5630af11d560f9804d03291d4e2b285db0af117d637e85f5001119e637686788ea3159424185788e7708d43c247338776167a347c68f05911c7e191834a8d870f141d5401d8d8600742cf46c5809e0b02361c559076a0cea352c01d06751a7641f84488d37209c287468b88921a1e42d86c48c5f155c25c859c8c27184c317461d8c3a017a335c42b08c9195602f86930dfa186a329c67104fd193e06080888c7315e4401805c8c63162c30546198d160b22306c5670f5d182e3e4822b0f5d182621584488bf7127429145f7854e1162251c13710350e6e22585310b390d462ab87f880af0bfc18182c900ae1a1c37e861886831c443524315890612e42bc88050b390b2e08d807500cd08fe0b982ab08b1087627781af898e146a08ec32906c503e60f5806680df02a41a54047808e0a94160406d80ea0744033406b8bee1a1c164405d8aa610ac225405b8606143a02cc495056d01062bd859c807f0474075403d86320d5a00fc58504850076383801b8dea1a72001c78d0edd000602080010ede01043c68001807e0004001874a800f10e422b40058d120b22001c03f0d96000610e80b500de01ac0208069003e0074010801b007a00643a7820b0002000c05180cf0276213c3df80070fe1000e396820b109e15540018004800f176c31840058f7e0d043ae400390760e443ae87b501aa034c16580f9026e026c31b80671002005c30581850d8620f40c98881092a1f0a000c74f016a01bc035801d004200f400087cd107622243f088630c6208ac12a87ac800300141c4839106da00f405a874f10760874037806d00d600fc02e8059003e0074010801b000e000c000805b0ebe1d8c3b085550bd218c442f87670d361a7411586090c1602ec35b8653049e094c315840908161d6c3aa85fb072a0ecc0d78689106d016e07c86370c161a74444855510c20d42002c03d016a1d3c41d821d00d6007c00e802100360064002872f007200ec38f8733107203e42aa873910ca18dc24a860b0e761b0c4404005807a02d43a7883b1112006401e80b50e9e20ec165821d00de01b40358069003e0074010801b062a0e6c11f85550e9e0874036806b007e016c02c801f003a008400d80050006000407c86370c72182c306869d0caa217c05e862b0bf608ac32784a30c6b092c3bd42cb8f960b2a18ac315073708ac3ac43158aaa034c04d80d501f2218431b860b0d3a1b0c42f83150c6a08ac3ca43158b8e17742f385d30736200400b831500ce04dc08d81190fca1fbc3f685750b1616fa18ac1851072063c0c981eb092a0c5231ac0f90c6a1824335827f0456096c13187a501a6026c06a813700ce1e6c3d187af1002005c1f78575030a0d9c0c7854503a217123a7c24110e51d0e13a827700cd1cfe13587c88c630de41da882906710e6e43e849d0fb10b2e426849b05950e5e1ee85b8848308cc425421d80820874120875307361dac3b783970bba09543bc4397807a010405a8241007e1d041cd876b043a1d4c037806b00b2000c000822b10761f3405d87750eee0e5c315439b848201043e843978bf60e6c318869b01ce182435b8396894706bc0db84a30341090601f878f003201ac05a80d90f12087439f871d0e9a208c036801f00361f7c3a7839b0d361a74304860b0cd6194c12a824d04a21d443a487430e9606bc12085dd04fd1f7e05787e88f1f02d43c4803d00d601bc3ef80a3019e04ec3f080d306da082c424885d0456213c1cd869b04aa18243c787c690bb212405a803d0f121f7c051883b00d601bc10e80cf02761f8401f80590006000405d862b0bf618c407383970d6e182434d839b0f41212605a8789007a1f7c05180cf108704ec420c8630f7d1fd612d827e8fc31f842f485db0fe309543e347e18f7e177412a87ec8fbf08743c8c75904561d723c7c3b510f11e2601f8789080f221c3a2439787320e5c20347898f121e14112821d016a00f43c887590f1e0e3c3d047918006016410e8001007e089405d862b0bf618c40738397073202d4037806b007a0e6c34d86090d6e1e441bc84028f231d743e687a48f1f034c05287ba8f13087405a806f00d600fc02c803d00060004115823301761d5c315878f0bf618c40738399072e1f343c484070d6e182434d839b0fbe1e1a1cdc55507351e3e2e385dd0bd2179c3c887890f1e0f3409d830f0722109a1cdc21d007e) (ReplayFast.packedGroup 6 0x61c2384407913a1c4a110c221080d22c62bd85cd0b6913f629184fd0a4115be0fd842b0ade05f40cd815708d2186c36644a789be067c25348af8b461c1c00d883f109122b6193884f0a9a0842427c16302de0a32415c3bb026220aa343c34b06920a441d684490d0e1682415c40b105616822d2c4b9109e2262255c4ab0a9d16862d285250b41010625f8040915705cc0cb48a984d61c72453c5570972209a452c27d1059228e17482ac914309ac388489f86920d1c05082889133155c25c87f1885611ec225421984321bf22b4c56b07ba0d04387803d04360e5a00ec559003908c62b487f0844715a444c42218442088c3cb42218462088227ec4a909f9227640b83509133138c38088131131226e0fd826b043d2266215847b08cd088e3c282230e9508861108782912f013c0cb4895809a065a374c57b0ad2138c02088270e0209ec3744893804e0ab2448c3bb10591cce2bd873288eb15dc24a82b508e9206619e8533089110b621688188beb17d433a80429007200c225411781ae045c06948358b7220d4202488f8e2621ac22446df8dfa138c36f488d886a10e401c469b8d361692443c5310b35221627384e11061007618c83b5003920b6416859e9103009c01681928d4304ac35040bb902e010203cc079017519ae23d856909c619aa3f8c47b0fe121f6296853110f71f442bc4879857a0a4422447f5824a1fd243bc2e7055921d618c835490df10ec2a74867878a0d22037c2a500dd039e18180e688a314cc22848658a46146c0e884fc90c712f42854861889221d419b485f8a9a0d22325c4990c9521761c7834a90b71e542c087ac8a7314e438340f983e603e2062c1170189216618782c4810b02140634111896e044230bc0430ce6185a42bc2a308b215241a5485589ee16f2413c041104e142a427c80d0e121672426c56b07ba16d2284c59d104e1422397c4c10e5d21262248533066d0dce1b9878c908b0cb4102854e907b205c2cf483981c6042a41bc70700360cda088c42d0e5d041e0838111080920a60fe842f0c49208e0ff831d0c49206e27785910b75206630c842f0bfd2056102868c901f0a14140833682ab10bc0aa47db89be119232ac50b0a1e071c32a82f88fab132c2d847d38dda133c3e247b58aca00f23cdc5670f0505560aa844a8eff04bc20542ff8a1e0bfc181861c8ee70ebc202477184aa1d72286c2ed05e6143235ec28d051e153a035c68f00d6181433a81fd0d7a0a6a252c4a50b691d8e3e485eb0f890e5618d83950675042e18d83af07b60e72084c109021616e239cc285050e18ca37fc58507c21ce217fc50f0a160bfc37f47538b0a09b427385b68e9b1dcc00780150026199a3a0c4e30ad216d239ec31b075e0cea39cc26f0b711b7e36f850a8ddb1ee4376473784ce09a43014731860a01ac349472f82b2112a391c4a903151c863cf8015001e004c34646e18dc2142a1bdc37b01220edc19d4087810e153a38ec585072d1c462c286fc8e0b0e5c3d146ff89c200121cbc56b072d1bf62b484e30b6d1bd630186770565187e1ed83e1106110ce0cd84330c3d1bb600a8013001e1a0a073c2ff106101f603e80e710aa02f2375c2b508de15241b146e98e1e16da372c199101d1b8e34c86b50db30ce4205829105fa0b12114c1df0a1d089e11382290e811b562b984f508dd0826104820705a5193e04e864e8da310b431946bd885e18ca358c28906990c562ec83148d5f15443a940178e6e005a355c73d0d5d1a4638e86aa8d1b1ca434846838e5a1a3233fc7390d05199e390867e89f71c8c33342f78b1e13ea02cc2f700b10b6639882d8851700ec14542b785ee0ada159c2ef05650ac617782b085670a0c15942b185060ac216cc72f05b1005600a82d8801f003c16c401380260b6200bc7d3002d1abe3ed80168d571d3400b46918f36005a346c7b5002d1a0e3ea80168cff1dc400b46678efe005a169c2d3002d0a2e1458016851b0a3400b42cd859a005a144c289002d0a3e14780168c0b199c30242c98d620b22004c6b1001119f635886828c031b6430046778dda19fa002c6ff000917e637f85f88ce71bfc33b405f8dfa017a324c6fd0c91198e37e867c810319cc04040258ce6009232bc6730cad14e637a85388c231bd430846258e0a189230dc7050c35191638286628c871af435542e18dca0b82320c6e50dc5189e37286d0873b1c441ce461f8e22187a29cc6eb0a7118963748538894f1b54253439d8d5e0e72170c69105c10b2634682c8828f19140a3461f8c82051a30dc643028d020631380808c231894040405f8c36017a301c61f00bd009630880248013180c00446018c020022302c60500110bd617a876280af0bb402b43158aae0c52344c2f30d11200614788448ff321f443243338a520cca3a9c3750ea51d462a987508eab155442b44e58ade1392361c49d0ea913ee19286c2808f0e3c023421d8bd6087202ec47d00b90166145805889d7155442f44e9809e20e21f3c553110106060198180817700c405d41838066060a183c2f309d50c16176830685370a0414d42fb85e613a214cc2f107cd010e1408298805f00bc02142b3806a0aca158c03505610be61768304817b00c405e406d85f601b2165c2f90595031e01b80c6818b00dc062418b85f613ea01cc03903150fe617c83f887f7))) (q (q (ReplayFast.packedGroup 6 0x21fc1488187029e1f0c22c863c88bb083c23886f488a3093405187b101a602d436a43e586f208cc17083e50456013c2e88559076a1f2c38586bb0e0e1bcc00d82f30e521e8c3c1857908f219a4293819703260734025875902621b6404583f581ae045c03a81408097028c025811700cd0f9617082f307120c0611587a285c308ac3d6416d907e006c2288336817b1174337866d0ba21174314863706f205b43c28771049e0edc3d8858504d602f41ee83f5106a02d40928774817b093c3d881fb04d6094c3be8771076e0de42aa87bd017a1bbc2bc8479009e0a540bd82e1043e02d406a80d3024a022c37142e188f216141db872b0f661edc32d865f0cba191438a8245003e1bfc2db80e30332067c26e83010f82120c23e86890dba015414984c305c10c060b88197039a0c043e184350fdd0c0622f86fd00721f1421c864a852b013c23c84e903261f04160847d07c902f63de81fb04d616141bc85550e561ecc3db80c90cb2198438787b5048a007c37f85b701be06640cd819f06021adc35c880b0de615e423186d5017a18ac2fc8005012a0a543aa446389ba05ec23184750f850c0606f86ff0f7a09ac2c283b706f21cac3d987b701921c9436a80bd0c5618b4002862106021dfa392c5b709ba1cb40bd804f08ea1f0c37e87c5093a06540c980f9041e045a336c45d0cda19be11587ba8cdb05b422e86290c6e1e143b8824f076e1ec41c4826b0b0a15541b685d10f7a013c1ee831907ea15a441a80b50d32049444d833a8c6f08ac22e416d844a11720b0c16d02c21a3222ec7970f4218a4410877905c61e0c22e85c384a61dea22ec24f04c60de42eb845302620edc3ca8585106a0f743d183e108ba1e9c31b827f0cda19bc37986bb0af2102c23c847d05fa170c3d446378cd2149c1db813106f21e743cc872703b607740f181e10f56017c34988b5102a1a3410881430116204431b872500361adc3aa840b05260c1245ac045093a065a334c09b0182013c069445d849e098c2eb845302621e542c2883507ba1e8c1eb817108ba09fc334866d0cde1c3c37986bb0b6e15e420584790a0e1eac265864b116e152c21c856b117e1a3222ec1db03c61eac26584990c9622dc22e8197087215ac013868c8ef30de43cb85d705c61e0c2298131076e093c13187950b0a20d41ee87788a4f058c0b7868c88a709543ac444d889a149c22943e787ce1f0a36ec0e705f61a2436e83010c0d22961ee8375080921be2a887ac86cb030c1b2483d8af6175c452857b0bae1e2441e871285831fe401682c082b7056c43748af845608e43b643c58a8222d200bc3c5002d03ce0798336914f18143b746298006181611c87668c03181415940998c0218a404c486f852e113a427c17902d2199a131c26504c61e52410c5550f4100de05580d3042222fc01b8163109e0a241a547cf809e0a8c24d82c08f1b127439ac3130585043e08783568e071c0c2cf46f582c605bc34146b188fa1c0a142c28d0d610a0e14182850f9e0f741aa4031806200d41ad464d8aa6121c2bc460d8136029c3414097876e025c3c6455f8cfa1932177c2ef0de910ee01880350ebe1cd21fac3dd0e3a208401e42378b1a21ba11ac0a101621af208ec5630ace1ea411a860d0ace08dc2af87bf0e8e04743b642e384661e5a08ec389056a013c24a86c508760b0c171872107ea047244dc08b019d11de091827888e303040694139853e1162068c0d101ae030c02480668097012c09c80d6855720dc3e5405988ee01642384017879e004c0078015002d0aa615582a9110b0b64009801505111f4e21c854e85eb0c4c17a479f8f8a131c3e9403b806e00ec1b440f98f3e03e2007c79f001d004e3cf8012802b1e7c00a47e98f3e1fa23a1c79f0e8507c63cf81f089471e7c25140678f3e019a342c34700560d22204c48508950b7620282dd08110c0e181877e8c0b1814342464781561f7a0afc5d90aa212e4241882a80130024323815e90fb0c5c1ab47b982e2192a3cfc7b904561e7a3f0c16502c213520d9c1b30fe11d9e11687968e831d9c43e466b90261c3c3358741055e1f8243ec22d0f052136001873b84721cea3d2c57b072d1c1638287a48dc312e4229409381260cea0d9c4e30dc1015e02b81b290570ed41bc887a902b080c40a478f8b7207242da4677892e115a32ac4c508ad15ae195878e8a1b00cc28644db8bc620aa179c3b50ab217342bd859f0e021c3c426836f06820c642b583dd06aa1c1c00d83370e161aec1cb81c9007a043c1798031080a100403886030cee0acc16d805f0d26138c18244d389a60b4426d406b850201aa17fc5d505fd143628686548d0f155c34346e98b961ba240cc559115d15a61b7856886d7156c40c42ed85e62212073c2ed01cd0bc6178836a904f172c413461f85e2187a42cc5cb114d16962ab85a4803b0dbc00e45f5850217d241cc52710f91cbe2ab872e8f6b162441c443383fa10ca36ac56d1135042e2c1810a8c9f0dc43da453b8656193a21dc43b0da9016601d8058856f00ec15b41d38a7614f40e981d9095d1f6e1c888588d1f0c6c18e86050d0a1a3c15887da9183020c06a48bf814e05bc10848bd822e031a45dc5df0b4122e60308049018e035245bc53d08ad1fce25f87f28d9f1b3c38a8710916b15341b148b3846e08bc3c1489d887a) (ReplayFast.packedGroup 6 0x1362300c3710632193c1aa80b90c0118b61dd85db0e0517f611d86ca855b130415645fb917a034a2ebc22d0edd174e0bc81690519089e113876f047a1d2a113c23b044d0f9e1f387c08b87164c1d5459f892e1cd22aec13d007514d60f184fb0fe6142a282c82905350e9e1d383fa89770c4c2fd44b5852211e415f44b3823209e2026c04d057d0e6e16c839a894f0c6c19d439b80260e6a251c1fd0336007a23fc18502a10046008888888e312742384475893a1482008c561002111c602786c0853b1a141a3829d110911762a4843d07c911462bd862e825b11ec096442d8bfa17fc1dc8618815b15142c6858f0159107e218846487cb1a1444f43d5886e1952054c2a30936220c05488568747127407c8148815b0aa41a3409f813e02b4348416f82de114201ac035006611a21cdc00f002a1af205dc56101750dae127878286c30c641b040e183be0382160c55905810a9e25a82a6812f0dbc04b4281892a0a021b0c52f0d1d0bbe29e847481c311fc07042c18bb620aa156c557073505b62ad816c850f0a1c21642a78b0e129a0adc55b02b5025e2ae8096852b1734399428187121b1213ec5570dc1024e2ae809284f7155422e4269806a0bba037c38f00dd07de026878c82eb17343d240178792005a09dc533067d04b637e842b111d03ce1408287089102ee11d801081371a04156407f893a03e444a80668023174c0084041855a0af2008c07f00221b2c120822b115e1fdc1f2804105d2026c0b8812c813722bc02082e909261fdc1f2832f0722013c187827d0fb60ad4148830106320dc405d875901e60b842f8812d02de149c451809b052a148a096c04f0722124c0cb819301f2045c053817481e715ec23840bb8276028c06b4041915e1fdc1f28391092a013c0208171086a13a422c8189054e128c0ba80d6808313fc19788210f321e7439388af07ca1e9c3fd804105c2093c22987950b0a03cc18083710ea202ec37786fb096612ec38786710b6e16e43a9850505e204b413f40f3809e12541c882b50d8a0b0c3fc82c1062222040cb818904a607da05dc58506320dc43a886ef0de21984387880b10d616dc2dc80f309c20f8c149829700d607fc06f8244808313fc3fd87a7115e12541f28391065e208402084b90e021c1c05d870f0de613743c4857907ae0dc418082678aee1baa079c44906d614d429980f3048901062bd804104ce1dec1288758817715ec2db80bb0e25004603f88af0d96012c0088240809708ac3d440118fee0f9400882e9009605c41c8804f04d20adc13e404b80220ba43fb83e50b660cbc025827b05c10ba611587aa84f7013c1c8849d061e09f42f887db056e09a40b788a3055a0b444324269893a013c1c882690325012e1f280110ab208ac0254269832e073407c84a301860352025c04f0f561e9c24e842b08fa1b043ed877b05220d44260868a80231fdc1f2832f09fe0e44027826909d205c424d8197039a128c01c804b01aa00441018439000e116417481bd03ee22e418882c306c20d741af854f083e16ac1d183d484d309a4170822b09c613fc3d387fb049e1e5438887170c8213ec2e142698af61bf438988170ab209ec133804104d1089e113874689f7078c43144a58ca61bea23ac543087a22fc35e44718ab20efc41b826688a3058c35543bd877a0a4c19b4299825a0a62217c53d095d0a660f0827e84fb1274423427b88f612e437442698eca09443c042678ab2207203fc07f04ca08cc3c141b389c611ec42c41758e5206240c384a311821a320a2c4e3104d01fe132807f04c6093c3d640e182b212f40d9407f82ea09ec13285590af6114413187270f3a1e64302876d00fe054c0b885270f4e01dc1a884c10e1a21b432b81b101c209343ac40e18af615641348267077e014c02a80510e6e17fc217819d028a20c418d86e680ff098c100827d042209943cc879d0e4e15ec2ac826904ce0f941fe808b0146029c04d87590d1a0efc0a1859f0e021c34383870f0c76006c08080fb08ba014c02a80510e6e181c2ff86b3063a038403f883105321294373446382e2213a22ec31906e20cea0bac2650c6a098a0b3c16702d6058c0b784fa82cf1da40ba81670ccd11461328746800f05a400343e58b6608ec01d86ca838b07142334295822e03e201dc03b0c1502a60548800817b081404d82108077210431480bd052a1cb422880ab115a00ec3e383e50f7a0e3c1a483ad07ba15ec2e680ab0aa20dd422e882c807718a405e8451052a02ac39688ad0f2e093c3d8826b071e00ec1a487bd075a0f742c285d106ea20d422ec1250fbd114614a887287eb08943c24325864a219a14ac0bd0c520a5412083e5045602ac39487ad10de1e8c3fe88ad07ba0e3c1a483ad10790f96055838306460d2c1a4864705ce040c1e9839f0cd200dc10183c500de0a2a14ac0bd0c520a54120822b07c900ee0558323069619a401b8541040600ec0378288806f013c01b43e58156175c127845304c61e54098858507ca1e8c3fe870507ba1c6441a804f1076190c1d680b510fa0d221f2c323009e20ec03780c1102a00da14ac38f017b02f40a7c66f0f4102f605e86290ba20f943cb872d0f8e15541bc83b505e608943e587bd0f0a1c04383865900361bcc2bc84790712013c14a817b08a21d7422e819707ea022c04d80a70eaa)) (q (ReplayFast.packedGroup 6 0x11b428e455d8dfa1572391c49b11051c1626085a08a070bf428188788c97028c3254703893a0c3c162455d81ae157403346fd83121f7219cc4c3096e1bf2199c55b101621ac19b833906360c7404a83330dfb055c22a46eb901621ac42446e984060842344c171001a0114344819303d600e236dc3c90b61192e42180d68aef0fac2bb4149829200e40ca442f839e072c217864a85cb108417284248d970f2c2d8467d81be038c22a43a18abe0ad41d041f183e2147a2dac7e50b6919be1f4841c8c6f00a43ea4621861e0b0a30ec49d0d95186607c85208c2f0f0c1e580ac8c0f19f436d45778ae615da301c3d705a7157c19182d2805f185c017445d88a61e0a025c45d009516ae340881f0bf500ee34a8636805300a401d86050ede05c443940298c6200a434a447f8cde11fa255c66f095516a63378730885b19bc21644558cde201a143c66f050d04ce337813286c319bc1b042ff8cde0bfa1e7c66f106101ae337806a859319bc16440058cde0012166c66f0c0d0aa63378620853f19bc30e405f8cde017a0b4c66f0c3102ce3378602813f0c34213403b8a8600ec268829f08b500ee2c7858d0a86004c00a800f051202ca014c58f0b1a150c15480b3013e16342c782a90a8a00a401d83cf069a05a422a87d682d305a405082cc88ab16342c782a90a8a00ec1e7834d041e027c3a0403b8b1a163c15480290c62004c00a803a8053163c2c685450052003c1e7834c807700ec341409f8936027a056c6ed00260054007803a813f16342c782a90a8a150c22a8459047e134426585a90fc205c4009828b015a1a3c459809e816716ac22d40ad8b1a163c154854509a216a4009800f015a0d341c780b28dcb0c4415e40c5818a0842165c2cb08391b8e0b880bc846b08d410842d3856a0b4a370c57507de206a00bc01707fa131c2d846dd8bce1f3236cc30f08391b2e18785228cdf1edc115879c8c0315c430041c38b0a070a086c585021917ce29286ca813b0e3c04e40178716005a195c3890655137e2b6866e88a3172c22843fd8716137a0a0c3fd02810f4e1fe83d287a30ff41e845f187fa17ca1fcc3fd07f10fde1fe83f6884b1094420442388462102210c4211081107620e8840884f109c420413d827a210209bc13710810fa61f4884087870f0c420441b883621021e0c3c110810e1e1c38840870b0e1442043918722210220cc4191081105620a88408827104c420431186222102187c30f108110462088840881f103c42043f187e221021f9c3f310810fb61f6884087d70fac42043ef87de2102186c30d10810f1e1e3884087970f2c4204309861221022f7c5ef10810f361e68840881b10344204417882e21021c6c38d10810f261e488408bdb17c442044ed8bda21021c5c38b108106be27681ae89bf15142c6858f002d11ce2af82b508e507b60f681e700cd0be624e889685b70b6c02184df05f11b2e2958531100615e2322c49b0bed174e0fd8644855b193415686f0860f072418342a385ce0b9416240a98b921f2a04ec2a3009e02a4347816502e60adc1f08323013a0d2a147c439051d0d0e151885706860d32195c2b5065515de27885ba894b179c0f184a50af10a761c08576802f005c14e435f86be035223fc4a30955081e05586808347081c0d1847e89a706ac269450b8fee174a025c7f7009511763fb845c81531fdc05443a38fee0e8a03fc7f700fd0bbe3fb82ee89fb1fdc45642858fee0a12068c7f701a108d63fb823481f31fdc07c42098fee0822144c7f705110a3e3fb828e87c31fdc43f428d8fee0a32166c7f705990b663fb87e885ab1fdc3a141f18fee07c2036c7f700d90b2e3fb82ca80cf1fdc033410987c2042420242d387020d8a01dc7f704761a4416682d305aa16cc2b0803b0d2a0ff41c6801705b1117e0ef850a809b1274189804c874f117c27e404b874e012a1b4c36900950f9e22f83e68d8b117c391445d88ba012a133c26700951b0644e804a85df0bbc0254237846e012a140c2810095016602c804a8d7b117c43246b38fde012a2bbc7e7009506260c4804a88db11b40254187830e012a15ac2b5009513ce279804a89f313e402544f589ea012a276c4ed009510f621e804a8ae715cc025455f8aee012a249c4930095123e247804a892b1254025448d891a012a248c4910095062e22f818a8073117c01c447388e6012a237c46f009513c6278804a88d711ac0254435886a012a15bc45f056d122e245804a83070acc2af81828d2b08ec008468f871e1f3a336c3b70cd91a2602288aa8d030c8c1c183488097012c3e146798bd61852337c585106519b609484048ccf0efc13d465f814e026c15e465d8bb218ba156c81710d605641564655900a1682329c5511072112a1b4c04f092a064a195c32b01820da22efc3bb0bbe16e2255c585048a007c06e80df0dc9101e2e6840702e903362c884ab0b79031606680830189192e2c888548c8f17f41a3c5b70e950b6616c8015001e004c144828d068d19162c0863289fb01cc031831309f918f6126875c8b7312fc2d045b7845e1e5a26fc6790d290f961898520874f15dc191854f04060f92137c11b074d04361378245021a16e204fc09f0699107e26f841e84fb120c13e41c384da090c0e185b68c6f1cec3b744d58b921f1a167c2cf05ae135231ac2cf05ae) (ReplayFast.packedGroup 6 0x170429f85730b861e5c362822d00ca1dbc239878504aa03ac371835a88e7179c438431d863a023c19d447184961ec2230c68d04561a0a1a6c815014e1d1a16ec29706990b3e009800f04761a420d5c1ab059d05ce0d5817283e306ac16e41c783e2071a0f6c1ed038d117e0d58634887f11c40e3416182c2071a0dcc1b9038d07a60f481c683cf079c0e341bd837a071a1edc1ab09b107d60d581f4834f06ac0d341a9835606a212cc1ab04b106fe0df81c68497092c0e341ef83de071a0b5c16b038d094612881c685df0a4414042e983b2062a171c54b05dd0b1e061823e853f0ba43e241a582e20804108410b833e06d2084c6cf046103c621f8185034a0542072c04f031d027624d809c808f157c19582b5009e12540ad804707c101ee11282e280e30a241a54023863615541ed8583058e15842ea82a90af2139c37786f10df21c3c085880b0d76042414f873d050a01c420280b30ce6214c01180f100f617fc28280e484bb097439f408381aa020c06b43fb87860a861f583fa81370a8404d40938476024c19d80910ee21d5a1d3c3c906460e9a22ec2cd0d2d116e2f2845e845312f411444518e8e08ac3a5413982e204e221ec4910d6505de0bb81c682f305e424685f68873131c26780ac84a7094c0e34431899a071a1dcc30f07710aa62da857881b303643c14135855218fc09a43778af6173409583dd06ee2242216c015001e004c14542a788620a9a203c5c90ac21ac41a8410f87be043a1fdc30f0bde10721dcc13d0849007e0fd826b003d0e9e187866f002d0a7e3c78071053d0d7e0ed82fd0d3506ee1b78336809b125c01485ed07220c3c2d885230a360f0c1e581d10dda04f41ea84ef035e10940dd835f03ea019c02683f1056d0d7e24b8061074e0fec1af859e869b10ac149836086871b6c2c6858f015a18c2193c4b709860012152c36b0f290a161d78336839311743d641c583920712102c585048a128c33e4173840a1f0443985ad064e1e5c116876f02e205ca102c5a70b5a171c0e3855310e21e141a18407097a120c3cb8567085a0d241a6836d052215e4378886b089210a4215820507720e2a102c34d0f9215cc2a78203040a0a94142442d845a13f43b744078f8a1d8c2f684018f2e0ee601887bd0d020d6e117874a868721c43c2832781560d1a16ac843017d016e0f2805a82cb059416a43218312063a18fc3d90c01071e0e3877c81630a94058834a862317bc37042fb89de12bc12385bc84e7013c13942df90be00da16ec43508b2116c24584d6838f08ac3bd418188ca11a40e3818082b712540ad42d588721c8a159c12302e90a0e029805103f611fa139c49b032d088e111845084e31274026400983fa0022132c3eb0786108a026c04f07221882016c04d005a01fa12bc6950f25090e1ba85e50ea108fe027839101a9084e2bc87e50e3905d61cf83f682e7126c1a1413d827a04dc033416f8356095a0b3c5bb0b7e0b540ec84b282c704f4188842482b710f40c3847281cf0e2c187842681bb0e341e4881e817f0e443ef40a98156028202fc32101720d5a018c225003302fc00c8265006215443e3403181ce00641358265026608bc00c821b042602fc138827304ca159c3e383dd06ea17442bd83bb00621ad435b86b906821c3c40b86f306b622c42cd85790942140423082b30c0e0bea018c3bb0af60f741ba85d100e2100405483410e1e1ce4018835706b622c402f831f04d21a4c06e8461060a15e416f87d081531c0405441338c7a1ec2073c01904ca1e1206fc1730c8901c6038840481bb138417680e705ba10041dc8132817f089400c826504d61ba43c2401987ba0dd42e8834f0ace08ac112822d045e006415b80bf01ba14942948553072e1c64321848f06ae02d43b787bb0e96013c41d40dd817e0d3c00c82b7045e08b4112822b06ea17442b3815b0af6161406f85790dde1c3c0ba80dc81bf11f4247876f08fa1f0406f824f0f8d037e06f874882b702fc1a78019045e08b411583750ba2159c1cb87150de615e415b876f0e9611f43e080df8d1e1eea05fc55504560dd42e88567017e037611280d88033089400c80d984561e1200cc5670ba20dd4115822d045e089411f8019017f0c641ee872b0f660bcc3e3877104a6093c1db877d0f6216140fd88a90ad220d438d8699025e199419d809508fd0066115822500321e12050c04f071e035a00cc22b045a1dbc00c822f04561eec3a58205014208440b58171064e159c1158225045a08bc11f83750ba216cc3e0877d080e1f1c12787b10b0a07ec454871b0e2a199437982450af21d4406c84790f8a0224027838f017e157200cc56704560894116822f047e0f741ba85d1069e05d438d87130e32199440b86430d760a0c01880190ede1eec2e8874b015613f403780dd0422080c3558285075a02a206ec46302ce05bc0b1867f0af60a1426086228033159c3b785d10f761bd4394877104a60844374877d03f2080c2c284a3048a090c34180e301ba037c0cf8019095610b40ad4175915205d437487c68e5302ac3a546e9849e1ec211fc3dd06ea174429285290aa615541cb87190c860d54157823f091f1e2c3c387450d1e1daa11fc7c10ede1d2c3dd8435091e1b8c0b880ab047e1ba4341415b906a01c603884008277025414b813b02b51c9614984548a3b)))) (q (q (q (ReplayFast.packedGroup 6 0x13c2e485610af6156400c831906e20e44155831505221c0c3e2407d845e1d2c10587910266028c03e801905a901f62e483510e021c3c26f86610b6609742bd81fb048a0e642b0810d0f2208bc3a5804f0cb215643de807d071219a436a864b0dea05ec1bc840706d1042e08587c6818f126c09c4087818e0214043408388560eb404188608217003414f410589ba1fb430540fb87d6182a07bc4ed0c15014e07d810100a619f2075c24d0f21039e19582e3087902b62f7860a813f14e42ce409b87de182a023c38f008d008e1d780228127117418240558ba2084a00bc7a30d1a0c8c058400d801a005c4258233002f21cc006c03b08a2005c2c785ed078609541278629001a0fa419483870cd20eac210811501d5003631485ed001a09c415b8493061e09c4027852108da0652028c371063213ac19b809501ee042c22a40118336067c22a400d801a182c2f680170786163c02885b10a32109c21183ed01f2000c02a801108a101562f680170786163c02885b10a32108c1f680f9047a000a028c075001a182c00b805104aa0154228813f022a046c17b86950b6d015609e81eb0c5100461c680110ecd014616c800d0c160884064813d108607a40e5816f00a20e34008878507b21eea028c5ed002e0f0c2c7800d0c16014412483a90db101462a682090d0a0fd2026c18702a1005e006860b087217b40fa8016807708ec2db4017801a182c00b85ed007602b41868695009a148c24988a6809b0034305803b015a185c2f686950b6e114445381eb07220c34165809e807704d400bc00d0bda005c31b83c9007601341198256809b132c3c2804d0f5d00ee00b85ed001a182c31b83c90d2a185c21b87b9114d005e00685ed061e00ec1e480e70716005c20e83a704dd00ee01d85ed061e003430584ff0d2a1e7c02886bd093a18a2028c00d0c1617b40a786950e561ecc0a5842b08fa154c1298561093e16342d883ad0dd21dc40d780c906fa06e43de8227070a02442f685b1079a0eb4187800d0c16187424e80f90a36041426e83f101361094157812508ca1b4c36686650c76202c0808093094e015402880530a6e081413683ce837302442c2872b0f6610ac2a9856106320dcc34c869f0c6620340ff81fd038e069c07181b8835f17b422881af04e2087415b41af801a06bc30541c7863216141498297038e01aa10ec3910c3a07ac07c83f10771069e39587b3085611f42a983e70892057419c403b801a17b401d82d1098e0d0c0d3403b861e003430585ed015a133c35e849d03ea00ea0d3c8690c161a540d3403b801a00ec30541f587fa1b6a0e3c67d03730f8c1ce41af8d2a229a068c13d070e03420d3c3d90f09052e34a87c0826b17b409a406b85260a5c0354135861e12440d7400d826a00341e58678801b00340a580cd819a1bb20a5c135078619e209ac073001a133c09a804105421bb209ac4cf00e608e400683fb002a003c00981350e9a0a2c13840cd84561c82039c0cd047601ca066c797045e01ce1c8845080830f0c1e586ec801b162c2f684ef098e00342dd85c10a7a074c2578615048e010420a821d0a3e06e4404849d03e901062f684c709de162c00685bb0b8214f4257824703a612cc1878424801b131c2c584ef001a12bc2f6840f0a3e0fcc21780f90a9614f43ec80cd008209e2006c2fb07e617b427784c7081e147c07c858b085e071c16882cf00ce01cc246840d095a15cc18882b7001a069c020c24f10990036006814b0cee010217dc4ad07e617b427784c7081e147c2c5842f05f616f2246c4c70cf10bee17d8278881f131c2078678823b04743cd43f580220fd41f0448b87c208943c380bb0f0911fe148815304f902be057879085770a44260847d0c11026e15d82c30136224a239c08b014609ec1db8790813307fc0fe809888c7006c3798337096a15e2109c3750425113e231821087cb15dc30543d987b2182a1f0c6950f2d0f66197869510e10f5617787a286c7210c3c840a5814a1e421b0c389057b157c15e41d783ae063a1a2c49d07c90cb610187d2855b121c156431f889611240ae81570be90b3e27686da853b0c8c14e42bd892a013c0ad832b07c10116053804501ad0ae640b886b0e5e13044434265863e1152118c5870da1062e29885890e4a113a0b3c3d90ee504d600a82ce81ff12641ea40f1868a00ac43b40838522013c1c886e5057a106411f8703081e059c04580ff0f7a030c03383c50f2e020c2b18309053e11ec1498297075a10ac2ad87b30e5603c437786f11026202c19d831706c20d8c0be857504621f22078c5790bb208943e387850786183437a80f10dd903fe2b1829f08f60eb42ad837104f6202c37885790bb21f1c1e6875d0f2e120c1d6822f0e960d3c15b8371063210ac2b385530f661cac2bc85d9044a18143e387850ede0f0c1e582530dda12f4374849f10c20a4414b829302ce022c306820d041e0e44027827b028603c437286990d4619f403388130c7603ec07f810509ca014409a416785220e4402780bf08320af201fc4731012173c2f387c90bca0fac2ec87c707860b5c2c585c709fe00fc2e185490a7e0cb42dd81670a16076413284210316123415c8458807f179c2ec87c704aa11cc01f822f0e961b8c2eb44738b8e179c2ec87c70b9e1f242c585e5078616c41f584ff0b7e) (ReplayFast.packedGroup 6 0x18a437a827480830e44146862901b61f1c006829f0906024425e80f70c62053c3b085530f661cac3cb82250f0a02fc12786e903b207ec3de831906e2010421582b7010616c40d5804901a610742108309026e04f437680ed093e12a412382270a8214fc12d81cf03aa03940a986f5041e1fc403b80890d7e1b2436380b50cb218cc32b860f043e16240ad817d08aa0a5c028404988560dc418c81fb090612f42a986ad0d4e1aa4405886b0c4a0a9c0ad844900ba162414b815708aa19f404780b9010101061c880db0f8e03dc31881f50092091c1048221027a01042104049829e18a406d87c701ee18c43cb82250f0a093c0ec87bd06e20a34006829f0906024425e87610aa6088c06980490d4e10a4171886b0896054c05e404983ea021c02c8209044204f403381a90092033c306820f041a013202cc1f5045201640ea827881b7053c3148091051a065c2e380ad053e1e5c0278391090613043b085530f661cac1128785017e0efc13185a1057a1ef438087070e12072c04d8669102620fc32086f500da10ac44c844902ae0574148829306620cd42e987b103a204f416380da83a3071c10c824d03a2075a06dc04f072204f4033823f00d21b9405a82af083e11a40bd8215031e027c0ed857f0a1a115406d8610832f16640a780910c520a343cb82250f0a02fc0cb87bd04c61f14032c30f04e20adc032829d04b1098e24182d2832f02fc04d810d01de01c604d81cb038e01c4168823c80db026c0278391092a0d8415a8267032e0114131806c81a70c64027839107ae21d41ab82af016a08fc06984130cbd07660e5809b00e208f40ec84b304f2047c11f409181220b563e382ab84a621ca048c629012221cc0b5864704eb0e3405580bd105e13f4108804f0692151c2fd80d7001e026c068841b04e9024632380910f8a18a4428887302d60be2048c28d0c52053c16a8873077e154c25c84830bb20aac3de80910e961e5c2b382bd05d60ba414640918bb2120c25c83bf0aa602441be82bd0a5614bc352859a85ef1ef41df85530f2e159c15e82e905d707b409b82c685d3013c0b583bf032e125421584710b4216040fd87070dce20fc198844885ab094443940bf86c6028c05f400f878e003a169c3bf05570dc42b285d909720af2032c06505550b460ec82bb8426019a013c02708390aae111814a855305f4219428d8fc61f02131c38704460d920f8c4550cfa162412241ef804e134a0c8c80904790486102822880ab090434a82e1115e08ac11d8451049e095405584fd071e02a4027806f0692034c08b82630f2a1e9c40a83c90b5a16bc2a980370282030403e87a30ff60152078c38b0156013c06e85fa80970e0402583a104ad01ce02780a900fe04f2038c09b0396091a007c3c1071a02ac007801500260a340384027804e1444314800d05d612a43a780f105f2191a013c74f00e618a4175800d0c8e03c4013851705f1009e00682eb0c5201cc078864705f20034175862900e603c4323802703de07ac28a83db027e1b8c1478459051200541cf814a81e305c41ed816a80e713140398628819b0b843e34073893a191c0398391009e02fc078870280e704dc20d84190c31009e314802700e6105c20d803b08a2013c05f80f1057501ce314830f092614840f580f90076114409e8073084a048411f40278c52009c0b8874e804f0bac3148493098a10d41548431001a03340cb8191030e00ec0f880270512004c1e0814f0e9e02ec05e874a855302b415583e503ea0aa2066c4c50c52124c17581eb01f2145c066822303ea0aac12340cd807603341cf83c1029e02ec0a5874a859f15442bd85c910f50b2e05d84d4857b15440d7c1af0fd50ae6243855105721bc432642bb861e124416242ab83ea150c0f981e9055310b4237429d89e611b4361806684af0a7412b82d28543120c27d428b8aa61d842bc428587120ada137c5d10ac21bfc24384bd03be1d4c01182fe81f703ec13742778e3e1ef212bc12104ad06ee18c81ba84eb08741234273863209a41ac426f848e0ba411e4243876a1954121425981f211d2077c0ef04b10506077814084db03bc1e8425d81de0f4a076c0ef01d9094612887908207040c3c8425584aa1e42051c0a30f21095e2d983f8849b171430542478b76182a11ec5bf0c1508a62de860a844f1704305422387e6182a110c4f50c15087627b860a843309d4305421384ee182a104c4f90c150816278860a83fb17ac30541f58ae6182a0f9c5930c1507a62c8860a839715d430541c78b2a182a035c55b00d506e62aa8462835f205c2d0419f8a0e140a0bcc55b10c105be2b082a88277156c09d41678aa218b2073c55f01cd01562b2805482c7122422d40618aa2101a016c0610059057e1b7816682b7156c1de4151890a08a20a5c391077100be18d828480430084017413f89321a2209cc1f3068904d621a8178822b05c4139405f8ae2017a086c39102c501fe24986fc80fb07cc25d40198f2e229c3dd807d00320d6a03ec7bb0f2201f412840198b9215842bd855904160efc3e587010e0e1c3c41f804f00321ef41c4810d06f2057c31687c508f211f437e855f02b60cac30686f5022e01fa086c3890b9204343e28115092a056c14082bd0c1a22040c480d0822b15ec10c8222821b0e240278271087e1c0c15d82b48033)) (q (ReplayFast.packedGroup 6 0x24146804f002617c401a81f5092a01940a780ab01520e3c02381170b560a8c2fd81750282097403a81f3108a0654235824680cb0cbc0414035890612f42f4842b006a053c055838f05c2010627e8686802718a40278241000a024400b8009051a18c402081f5092a01940a780ab071e20ec02384fd064a045c2d582a30bf6021411b801280cb07d424184bd02620edc1bc822b00ca14b4297856507aa05e2032c4830bd2154c252857904b61be437b86bb0c82101408282a08083013c14684bd0bd208ac01a814f01560e3c41d84fd0162205401b82110182054c1808375016d00d62b1842b090612f42f4855302620edc1bc86dd094a02dc37786f10df2055c0ae881310161aec01a81c5101e0c7418184050bfe044c05940058c8e0a340048629002e02441208041053e01240a7800509820332024c04f093a02ac054838f022e16ac15180f9028209740ca8063062607dc22f81490a39001602780c900820a7c24e85e90aa604c41db8379015a081407387bf0456033439387990f46022426d83190e021c34383870b05fa01240dc83410cae006c35d8293052e0abc333815f010e1d7c03281af063a01e4222862b036217e40ce800480cb07740f0809280830a7c2f481310c8e07f424e804f0082053c05580a9071e13f41928349022e03e417a81408083013c0fe8631093a0edc03284b1098612dc2d880c503ea08140738040818b0de41db8553085611f42b185790dde1bc437c881310161aec01a880f08160ccc17e8291013101961bc804f03fa18c424e806501f202b40fa8205004e048c12340ad86f2154c23e85630af21bc437c86eb0d760a4420582fd0131019602781fd0c620be40a980b703ea0814056802700fe019205bc55308fa158c31c40ad838e0814013807f02720aea050c11f0232033a03ec07d028102661628285057d0246048825510e60244120822b08a50246323809105c202b2048c629051a002400b80a1053e02b412080a3012213042f4855306f20ed438287010e0e0d04379822b013211f43ad40998de6006c1da83790aa6081404c80e70f461abc22281ba813308142a9801b101e20fc10580c902da194c14b844301ce1e8c3df843b063209ec075879510b6026404f40ad868e002431480a1053e0a3400b8873014602b4048c091029d02b63b087c70bb613042a98379076a0af423e820501ce1ef43cb83190b421c04383801b0376110c2e98132814302842fe83470143002400b828d0c52028411980d901060296051809189fa0242041c2e1029e0de424185e5097a0ed4121822b057a020c3d1856305dd028614687c70ec201b40a780a500f61e1427e81330b020c541b68349009e040c06b409181520e3c0818348802f024400b82530481026e0c080b7056102461558016810f041c1ef803c81030a4c3754017802e0b840404017810218a400b80868113178c1dd85a0810f0a7c120843f0c8d020e2ab85a110321c1c298869c802f02040048629051a191c24184b9046608ac425816b04a20eec45d87070de61abc3d18083029e02ac1c180bd0422080c00b40838456120c1dd84b911761c1c37986af0f46155c1bc84db0dba0bf415a804f092a0e24161408180120a34314803b0e9602040a7887302d602ac10880bd09fa080c037868281031f1c0368077853e01c621f887280db0de41da87610bb6154c02c406588ee091a026c63b00a5010610280270566091a013c1f50241003e1b6837504ed00361468483053d00263148041001200342fe8233079203741c6822b0f0602ac16f400d808208ec00680270e8d0036020824100120e3431480ab09fa013c1a480d7001e04f420d841103d20874113824705b207540e9818f03de06fa004c0410c5208ec004863101ee114411980650c520024006829f051a120c02680410466179c0f184bd029e08ec22880f70c6208ac3d183710aca1d4437786fb0dee0d0433886410a1e13ec17e84dd0f06034c1c884250fea089a005c00b014e17ea032c22b06d60762026c041001208cc01382530f05009e11580408013191c004814f019a18a402683870136019414f80ad004e07ac0a54065808218a4026824103960e1c04d856b009e02fc115852700da158c03281c701dd01961df828d085613042ad81e30bc211ec2dc869b0e021c343838709102619c441f8641089214d414984dd033e0934157825b08d209fc14c81270a19013606680410c520a34026829f015a0192026c23301b2013405f4051906e168a024c55b106e1c12004c647051a18a402080cd00a2026c0e583870ad6053c03880ad053e08ac0b080090ac601da004c09b03960e1c2b580490bba12e41df85a10e0e1bcc115883f0ab6120c079872702c206342bc8241046601b4215805d08920a5c198824b0f2a216c04f81ff0011009e18780270c3901c604d81cb070e15ac115816100e101de036811c80e3026c086807103960e1c12081d90a8e15140f981e906ce1c8406282e480a317f4028814e80b3120c25c81ae80a303340248241009a10fc14f404d89060b4c180404984a20902020c64700820e3431480910f2e013c024834f009a08943c280ab0152106c2d5404d809a013c1c688710f0a02ac07880a90b5603bc09e800f0822086410e8226809b0d8c05280a0809301041c687bd0396026c2b5874f0082) (ReplayFast.packedGroup 6 0x2614f803b08a218a43a78011000a003c2bd828d0982155c00480bf00e60e44138804f029e1a5415a8703077e1ef4148837106320142008c629000a0a3423e842b001e1724146800f0982155c00480050722013c381835105221a2a007c005001201540854009853e1d3c01e800900220a342a98005052a1c1c41f84c10ba215840a7804308a202ac016802b0eda05642438239089a0a4400782ac80870a342a98005052a1c2c35d85d104760dfc1bb80610d42180c3de402d8b320122008c00500aa1e5c1178010805708b400140118022001402a88a68023001402a874f0012053c01e87c708a205cc03c4009800a0cbc34a803d076e0de42e885610e9e0a3400487c7057200ec17980610ede11443de8281005a00ac1b0400980761144002832f0d2a0a342b085d1007a1ecc39583b706f2154c3a786e90012000c243864d0dde1bc433087b5101621ac00b831d02760042004c005065e1a54021804d005a0022026c0050b0a0cbc34a828d0ac217443d9872b06f2154c215847d0af21bbc37886610f6a21ac00b8823034e0a5c008c011003e1e5a016c04f06c20e2403e82b500fe045c01681408087001419786950e561ecc1db83790ba21584146855301161834107849d009e064c3cb8187006209ac23e87bd0af201f437786fb024a198431d8283020100f601e874f029e18a40528646807b00f4020c74f000a0cbc00cc69500320a3201ec00500aa1d3c12a87c6802f0ecc26180808027001402a887080131ef40188796800b001404880170c52002414680130bca120c010803d0f8e177c38386f30d5e1ef4020874b06fe0a2a020c06d008e053a01ec6470c6200840fa84830bca12f40278027029e0e3c02388710f0a02ac054824f064a045c0b9814107ee0642013c761009e154c3d9872b076e0de42bc86ef0df61bc437c83410cae202c43586eb0d760c741488293052e0a043de8097063209ec3c2808b049e1ec4013815302ae08443cb81f904620992013c08b076e021c225803d07620a1a010c4830bca12f42a987b30e560634215856300f61e14010874b004e1f1c1dd806d00b2053c1b680ab008100862b1842b0906179425e855306fe04ac3e680b70dde1bec37886f90dee055c0ae88130c26202c43586bb0c8211243ff805b009a0c7c0218021011a19d406586630c9208bc04d404d85ba0dea013c07b0f0a10ac24185e5097a154c3d9872b009e1ba4013814f01560e3c41d84fd069601bc148844910d61bc43e683750f7a030401b803584060a22013c5630856120c2f284bd0aa60edc1bc87cd016e1bbc37886f302a6055c0ae881310161bac15382dd063a0a4c19d84550116162410881f90c65004e3238629053e127414680050aa61ecc04880170012013c3b08013006a07d410280e700fe1b043de87970c1a0dd401380490f8e053c26085db0776168418c82bd0e021c34383870b0682195c00d86bb010e09ec0dd815b0522110c22285d30f62071c01e840b080a057c17e83d7057e093415780a10ebe019c10b8069013e15f42d4403d824a04bc07a80cf036e06d405a81c104e5009e31881fd049e009c0508278806b001431480130ec20a7c048801700120a3423e803500921f1c0a784c10bb60eec1bc82bc806b02440048629000a004c14f81fd00f2053c1db80350dd21d8414685530f661cac00b8797007a017c3de804d098612dc029815702ba06b4223867d0376222c07e40538c520a7c0fe80130c620a3400480170122001439587b30ec21ba401a8079029e1e5c01e805f0f7a013425885b1096e130c18c81fb076e10ac027849d0aa6017434c86a30d3e18cc31d880d0b120f9c0b48297055217fc047805280bb12dc26181fb076e11f42158553063a09ec0dd80950522026417e830b04da0e4c19384550dae066c0be856f0c36196c36686b708ce100c1838353043d013618c81fb076e11f4215804f093a154c0bc829300ba054c0ab82f9032607ac01c82030422022c23986990d4608c4026405d885611f40bc8297052607ec2a9805d0d7e1b1c11886330c1e162418e807480bf07f4318804f093a072c03e805f0232046c11e405f81f205040318148807b001431486e90f2e07ec0a7809100120edc01a81fd0c620a3423e8761009e12742a987b30e56005c092807d0f7a020c26184b700ca15e41ff803d02ae0574223833303761a9c34c805f0c9e198410d81f0807b0c640fd83b7051a11f421585530f661cac04280cf016a00f4353864310161894199831d0b120a5c22a819b02fa051a042c31903f60a3423e842b0aa61ecc395860d08e6050c34c869f068218cc406805f07ce0a5c0c54065876e1bc4032880b0639020e18c81fb076e07f4318847d0856013c24e855302f20a44149829701320c2c041815302ae0be40c981eb0a2614640bd80390b62080c1368211073e11cc113869904b619643308231043e02e40f84083824a017405b86bf0d8e0ffc1a0860f0c9e11cc3bb407d809e0e2406b80d50c1a030c1d14079809e0a7c05580a9071e0c9408b879f00f901d6154845480cb04bc09483b7065e1bc437784b1098612dc2d883330522111c14b8099061609b41c983cf08aa05fc2194035809e0db41bc8375029e1ef4055883b0646045c00780c100de0e8c144401390e600162fe800509fe090404880170c52))) (q (q (ReplayFast.packedGroup 6 0x1c403280cd0016015c2ec84bf002a08ac015801d008e010c02980370e021c1c17e836d00ce204c00d87a3000a0064018804f006600840bd81cd055e0a440488059011614cc02d401d80160334000874f003a18a200ac001019a002c25f85d90e9e18a4004802700e2019401580150046011c07780370402071c01e836d00ce01ec04387bd0096068c0e5804f006602242a7835d00c1008e000874f003b00ac02840158e9e000425f805700e2020c0ed8030801703343a786290012009c3028001053e002c01a8049005a022c049804b001e004c00c80310082145c144814d030a03e4101801501de165c074824904260b640918023010215ec03e808d003a1ef2022c08f00ba1ef418b80448087011c2dc40018c521d3c0218005003200c40f381bd0002003a019c0330c8d01f603e86468043191c04c802080470b2c01140938146191a048c0d10c8d023e01184730c8d00ee01d834c811b052c323402f805e008a044c13d0c8d00c60188646810f1834323402d8c8e00b40104027804e191a042c6dd0041020e0a28020807300e401040818176008a03fc825004501ee45f864680f30a9c010401d803a008a03bc6df004101d61ca802280e713ac01140198032191a038c555004501be19e802280db0edc011406b8632008a034c3790045019e1b8802280cb158c0104063814e191a027c04f0c8d018606a864680bf0254011405d8676008a02dc33f00450166234802080af12040104047877e008a015c021004617642aa856306f20ed401b4023829e18143a78023005622ba01ac0210c8e0a7c013802d0012002c0258047006a004a029c4bf03c61a6a011c6470042008c3b7404d802200a402b804d00a6003a02bc02105ae03ea019c02109021764002804f00620d7c161402b801200cc015853d0a86152c11a4037806e0082022c1cb008900ae004802a80ab22840104037890200da029c5430a9600341cd4011805200443654051817e191a010c6290e9e00843234037897e06ba010c495004200640138009030e004c01b8288809b00a400880170735002e005829e80032234000404b851e000201fc03f0001012607f8000808f113c0004045865a0002021c177000101060638000807b06940004037826a0002019c165000100c608a8000805300a4000402d827e0002015c7230001009e3718000804b037c0004023813a0002010c4350001001e0038000803f1ee4000401989d2000200bc4c90001004e22c80008007000c14d401189a20002007c4570001003621b800080171264000400982e20002002c49b0001000e2208001800209040028695007a000c02a83bb02620a342a982950e161aec005822b0f460c8c11d8451071e166405582070162217440a82e704ba0e9429d8037115d00060008009029d000603d8647000600143cb80310f7a0c8c3028785015600043b7816b017a0844101806f08c1002e00180050ba22292004c32f00820022001c00d0006000412840038c0a191c00180050d2a00043b780770c8e000c0a7828d000a1a5400085cf09060034105800b0972098c17b400d800a122c001c605000600340008005051a0e2c323804f0b9e003c2bd807b0cba1c0406c80ab02d602a405e821109fa045c09e85fb0a8207b43358320801f0014000805505a9003600688af0ede003614f80010c8e10fc120800100e10026002869500120004005c7c704a61e12004c22507c20012000c6050c8e1d3c001800b000a00042bd8009051a0034197838d015613f402780d7069604f4148865d003e1c1c0c4883f04fa054c1b4400d8e9e001400c800080170004146800900f6036425e80050ac213fc006857b0582053c00584510476010c1bf80af059e0eb4200400b851a002425e8001000a158427f800d0af60b040a7859900f6036405584fd014a19740b380ef0e0e0db4100883f069611fc1084001800a000402a87668003001402a87970c8e004c00280550f8e1dbc00b8391009e00040a783c9015616aa000c00500aa1f1c009876f0dd209ac0fd8585009e005c1c880bf0e561ecc00485cf09fe00342b0828d0aa60cbc007849500421ef4005831906e21fe42bc82af0dde1bec378866106821c3c0088231101620a412281c3050621d405c815b01c619f4178806b02ba02540008024804312540278391056a0d8416188bf008a104c1e240178042008c1468553001200142e780e1002601543e387b30e561ef400b814f04ae163c025402180560014018801300aa00242e784ff001a0a343e3876f0f7a191c25e87710042011c013814e8057001402a879680470a342a98009000a173c070815909fe00342b084bd07ba0dd43a885f30dde1bc437b816f06821c3c435864109ce0e5c0158408802f00240ef828d02b200142e784ff001a15842a984bd06f2008c32686ef0df61bc437c86f70e1e195c43580170d761904137815502221134164816300b6054414b865109ce0bb430f81a10cda015a015c05b0a660d5408782688027001402a80130f09003e146855b0012001413581090066003a00fc0050af6002414685cb0c5e1c1c41f8557097a138c215847b0b4a06cc284844902ba079416d40118ada196433083410daa007c25183590332060a007c28d001211ec21581fb000a16142b684bd0e22042409687130e2e05f4312862705b9) (ReplayFast.packedGroup 3 0xf3c33d8075005e017c00140058e9e18a40058015053e093c0048797003a001c07b8011003600fc376800d002e0014007401b800e00743a7800b0c52002400a829f00ae009c03880650036022c031820d009600643de80670af21bc4405807300270a440028012803303dc00a80090396001402640078e9e18a400586e90f2e005414f80570b9e09ac2c28005003200c40ed81cd00ee00e42588006803b1d3c005862904aa1ba43cb8015053e015c014807100ca01a42f2806d0af21bbc378870f1016015400d808b008a021a00dc74f0c52002401382110a96080c0128682802b009c016804b003d002e3a786290002)) (q (ReplayFast.packedGroup 2 0x14040822b0002000c04580630076012c00c87a300d6019c04286f11016004c03740038e9e18a4002822b001208442a5802510290006005874f0416001411582a50b3207243cc87270c52000400a829f0bce015c038806500d201b40988085094a1bc437c86f304c2097c40586bb00f20c0c03f87ff059a) (ReplayFast.packedGroup 0 0x1d3c0388629004e00240058015053e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483200 : (runProg 6 (evenMask 217) (s2483200,get4 s2483200 0) p2483200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h28 h60 h91 h94 h96 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483200 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1268 121),Z2456,Z3323⟩,⟨Z410,(R u37 (R u1 Z1666 1) 37),(R u60 Z2652 60),Z3647⟩,⟨(R Z678 u30 30),Z2026,Z2860,Z3873⟩,⟨Z938,(R u100 Z2251 100),(R u57 Z3112 57),Z4011⟩⟩,⟨⟨(R u1 Z39 1),(R u28 Z1395 28),Z2484,Z3386⟩,⟨Z476,(R u100 Z1751 100),(R u37 Z2703 37),Z3713⟩,⟨(R u71 Z749 71),(R u57 Z2080 57),Z2910,Z3900⟩,⟨(R Z1049 u5 5),(R u101 Z2307 101),(R Z3182 u30 30),(R Z4041 u91 91)⟩⟩,⟨⟨Z153,Z1461,Z2541,Z3477⟩,⟨Z523,(R u100 Z1868 100),Z2771,Z3776⟩,⟨(R Z808 u96 96),Z2143,(R u121 Z2938 121),Z3940⟩,⟨(R u7 Z1132 7),Z2356,Z3261,(R Z4073 u96 96)⟩⟩,⟨⟨(R u71 Z320 71),Z1556,Z2600,Z3589⟩,⟨Z606,Z1931,Z2808,Z3827⟩,⟨Z891,Z2216,(R u60 (R u57 Z3000 57) 60),Z3972⟩,⟨Z1196,Z2392,Z3279,Z4134⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1280 121),Z2460,Z3331⟩,⟨Z436,(R u101 (R u65 Z1692 65) 101),(R u60 Z2665 60),Z3663⟩,⟨(R u7 Z713 7),(R u100 Z2048 100),Z2880,Z3877⟩,⟨Z950,(R u100 Z2258 100),(R u57 Z3124 57),Z4027⟩⟩,⟨⟨(R u65 Z69 65),(R u28 Z1400 28),Z2488,Z3417⟩,⟨Z481,Z1755,(R u101 Z2729 101),Z3719⟩,⟨Z762,(R u121 Z2102 121),(R u57 Z2917 57),(R Z3906 u91 91)⟩,⟨(R Z1073 u69 69),(R u101 Z2317 101),Z3192,(R Z4045 u91 91)⟩⟩,⟨⟨Z184,Z1499,Z2562,Z3498⟩,⟨Z546,(R u37 (R Z1888 u5 5) 37),Z2784,Z3783⟩,⟨(R u65 Z840 65),(R Z2166 u122 122),(R u121 Z2942 121),Z3944⟩,⟨(R u7 Z1149 7),Z2367,(R u60 Z3265 60),(R Z4078 u96 96)⟩⟩,⟨⟨Z334,Z1563,Z2618,Z3614⟩,⟨Z641,(R u101 Z1937 101),Z2829,Z3835⟩,⟨Z899,Z2220,(R u57 Z3010 57),Z3980⟩,⟨Z1212,Z2409,(R u60 Z3283 60),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1338 u92 92) u122 122),Z2465,Z3338⟩,⟨Z453,Z1712,(R u100 Z2679 100),Z3675⟩,⟨(R u7 Z723 7),(R u100 Z2055 100),Z2889,Z3881⟩,⟨(R Z1018 u92 92),(R u100 Z2267 100),(R u121 Z3142 121),Z4032⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u28 Z1406 28),(R u57 Z2499 57),Z3443⟩,⟨Z486,(R Z1787 u36 36),Z2753,Z3756⟩,⟨Z774,Z2119,(R u57 Z2923 57),Z3920⟩,⟨(R Z1098 u30 30),Z2333,(R Z3205 u122 122),(R Z4050 u96 96)⟩⟩,⟨⟨Z261,(R u94 Z1543 94),Z2566,Z3524⟩,⟨(R Z595 u92 92),(R u101 Z1892 101),Z2796,Z3789⟩,⟨Z859,Z2179,(R u60 (R u57 Z2947 57) 60),Z3958⟩,⟨(R u71 Z1165 71),Z2377,(R u60 Z3270 60),Z4088⟩⟩,⟨⟨(R u7 Z343 7),Z1571,Z2642,Z3619⟩,⟨Z653,(R u37 (R u7 Z1973 7) 37),Z2837,Z3859⟩,⟨Z905,(R u60 Z2226 60),(R u57 Z3015 57),Z3986⟩,⟨Z1224,Z2415,Z3304,Z4154⟩⟩⟩,⟨⟨⟨Z35,(R u28 Z1346 28),Z2476,Z3372⟩,⟨Z461,(R Z1734 u36 36),Z2686,Z3707⟩,⟨(R u71 Z739 71),(R u57 Z2067 57),Z2901,Z3885⟩,⟨Z1025,(R u37 Z2291 37),Z3158,(R Z4036 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u60 (R u28 Z1412 28) 60),(R u121 Z2523 121),Z3455⟩,⟨Z509,(R u100 Z1855 100),Z2764,Z3760⟩,⟨Z795,Z2139,(R u57 Z2929 57),Z3928⟩,⟨(R u94 Z1104 94),Z2344,Z3234,(R Z4069 u96 96)⟩⟩,⟨⟨(R u7 Z304 7),(R (R u94 Z1550 94) u96 96),(R Z2591 u122 122),Z3572⟩,⟨Z599,(R u101 (R Z1904 u69 69) 101),Z2804,Z3823⟩,⟨Z877,Z2194,(R u57 Z2952 57),(R Z3963 u91 91)⟩,⟨(R u71 Z1175 71),Z2383,(R u60 Z3275 60),Z4096⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1600 u91 91) u96 96),Z2647,Z3635⟩,⟨(R Z673 u30 30),(R u101 (R u71 Z1999 71) 101),Z2850,Z3863⟩,⟨Z910,(R u60 Z2235 60),(R u60 Z3073 60),Z3997⟩,⟨Z1235,Z2432,Z3319,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1270 121),Z2457,Z3325⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1672 1) 37),(R u60 Z2658 60),Z3649⟩,⟨(R u94 Z694 94),Z2031,Z2862,Z3874⟩,⟨Z940,Z2253,(R u57 Z3117 57),(R Z4017 u91 91)⟩⟩,⟨⟨(R u1 Z44 1),(R u28 Z1397 28),Z2485,Z3390⟩,⟨Z478,(R u100 Z1752 100),(R u37 Z2710 37),Z3715⟩,⟨(R u71 Z751 71),(R u121 Z2093 121),Z2911,Z3902⟩,⟨Z1060,(R u101 Z2310 101),(R Z3183 u30 30),(R Z4042 u91 91)⟩⟩,⟨⟨(R Z164 u36 36),(R Z1469 u30 30),Z2544,Z3479⟩,⟨Z526,(R u100 Z1869 100),Z2772,Z3778⟩,⟨Z811,Z2145,(R u121 Z2939 121),Z3941⟩,⟨(R u7 Z1145 7),Z2358,Z3262,(R Z4074 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),Z1557,Z2601,Z3591⟩,⟨Z609,(R u101 Z1932 101),Z2811,Z3829⟩,⟨Z892,Z2217,(R u60 (R u57 Z3001 57) 60),Z3973⟩,⟨Z1197,Z2394,Z3280,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1288,Z2461,Z3333⟩,⟨Z440,(R u101 (R u65 Z1698 65) 101),Z2674,Z3665⟩,⟨(R u7 Z714 7),(R u100 Z2049 100),Z2881,Z3878⟩,⟨(R Z969 u91 91),(R u100 Z2260 100),(R u121 Z3132 121),Z4028⟩⟩,⟨⟨(R u65 Z70 65),(R u60 (R u28 Z1401 28) 60),(R u57 Z2490 57),Z3424⟩,⟨Z482,Z1758,(R u101 Z2738 101),Z3722⟩,⟨Z771,(R u121 Z2106 121),(R u57 Z2919 57),(R Z3909 u96 96)⟩,⟨Z1076,Z2325,(R u94 Z3193 94),(R Z4046 u91 91)⟩⟩,⟨⟨(R u100 Z185 100),(R u94 Z1531 94),Z2563,Z3503⟩,⟨Z568,(R u101 Z1889 101),Z2790,Z3784⟩,⟨(R u65 Z843 65),(R Z2167 u122 122),(R u121 Z2943 121),(R Z3945 u96 96)⟩,⟨(R u71 Z1158 71),Z2369,Z3266,Z4084⟩⟩,⟨⟨(R u7 Z339 7),Z1566,Z2633,Z3615⟩,⟨(R Z646 u69 69),(R u101 Z1939 101),Z2830,Z3837⟩,⟨Z901,Z2221,(R u57 Z3011 57),Z3981⟩,⟨Z1215,Z2411,Z3292,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1342 28),Z2470,Z3339⟩,⟨Z456,Z1729,Z2680,Z3689⟩,⟨(R u7 Z725 7),(R u100 Z2056 100),Z2895,Z3882⟩,⟨(R Z1020 u92 92),Z2276,(R u121 Z3143 121),Z4033⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u60 (R u28 Z1407 28) 60),(R u57 Z2503 57),Z3445⟩,⟨Z487,(R Z1788 u36 36),Z2754,Z3757⟩,⟨Z779,Z2126,(R u57 Z2926 57),Z3922⟩,⟨Z1099,Z2340,Z3211,(R Z4065 u96 96)⟩⟩,⟨⟨Z264,(R u94 Z1544 94),Z2567,Z3530⟩,⟨(R Z596 u92 92),(R u101 Z1898 101),Z2801,Z3792⟩,⟨Z864,Z2188,(R u60 (R u57 Z2948 57) 60),Z3960⟩,⟨(R u71 Z1169 71),Z2379,(R u60 Z3271 60),Z4090⟩⟩,⟨⟨(R u71 Z366 71),Z1572,Z2644,Z3620⟩,⟨Z659,(R u37 (R u7 Z1974 7) 37),Z2839,Z3860⟩,⟨Z906,Z2227,(R u121 Z3036 121),Z3989⟩,⟨Z1227,Z2418,(R (R Z3316 u96 96) u124 124),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u28 Z1347 28),Z2477,Z3382⟩,⟨Z469,(R Z1735 u36 36),(R u100 Z2689 100),Z3708⟩,⟨(R u71 Z740 71),(R u57 Z2070 57),Z2906,Z3886⟩,⟨Z1028,(R u37 Z2294 37),Z3179,(R Z4037 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u60 (R u28 Z1413 28) 60),(R u121 Z2525 121),Z3458⟩,⟨Z514,(R u100 Z1865 100),Z2765,Z3762⟩,⟨Z797,Z2140,(R u121 Z2935 121),Z3930⟩,⟨(R u94 Z1113 94),Z2345,Z3258,(R Z4070 u96 96)⟩⟩,⟨⟨(R u7 Z305 7),Z1553,(R Z2592 u122 122),Z3574⟩,⟨Z600,(R u37 Z1906 37),Z2805,Z3824⟩,⟨Z880,Z2195,(R u57 Z2954 57),Z3964⟩,⟨Z1182,Z2385,(R u60 Z3276 60),Z4100⟩⟩,⟨⟨(R u1 Z392 1),(R u28 Z1611 28),Z2648,Z3641⟩,⟨(R Z675 u30 30),(R u101 (R u71 Z2000 71) 101),Z2855,Z3864⟩,⟨Z917,Z2236,(R u57 Z3106 57),(R Z4000 u91 91)⟩,⟨(R u57 Z1248 57),Z2434,Z3320,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z1271 121),Z2458,Z3327⟩,⟨(R u65 Z427 65),(R u37 (R u1 Z1677 1) 37),Z2660,Z3651⟩,⟨Z705,(R Z2033 u36 36),Z2863,Z3875⟩,⟨Z944,(R u100 Z2254 100),(R u57 Z3118 57),(R Z4019 u96 96)⟩⟩,⟨⟨Z61,(R u60 (R u28 Z1398 28) 60),Z2486,Z3405⟩,⟨Z479,(R u100 Z1753 100),(R u37 Z2712 37),Z3716⟩,⟨Z758,(R u121 Z2096 121),(R u57 Z2915 57),Z3904⟩,⟨Z1062,(R u101 Z2311 101),(R Z3184 u30 30),(R Z4043 u91 91)⟩⟩,⟨⟨Z181,(R Z1470 u30 30),Z2557,Z3485⟩,⟨(R Z540 u91 91),(R u100 Z1870 100),Z2780,Z3780⟩,⟨(R u1 Z828 1),Z2161,(R u121 Z2940 121),Z3942⟩,⟨(R u7 Z1146 7),Z2361,Z3263,(R Z4075 u96 96)⟩⟩,⟨⟨(R u71 Z330 71),Z1560,Z2615,Z3596⟩,⟨(R Z620 u5 5),(R u101 Z1933 101),Z2813,Z3830⟩,⟨Z894,Z2218,(R u60 (R u57 Z3002 57) 60),Z3974⟩,⟨Z1198,Z2401,(R u60 Z3281 60),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u94 Z1320 94),Z2462,Z3335⟩,⟨Z441,(R u101 (R u65 Z1703 65) 101),(R u100 Z2676 100),Z3668⟩,⟨(R u7 Z720 7),Z2051,Z2884,Z3879⟩,⟨Z970,Z2262,(R u121 Z3136 121),Z4029⟩⟩,⟨⟨(R u65 Z71 65),(R u60 (R u28 Z1403 28) 60),(R u57 Z2493 57),Z3427⟩,⟨Z484,Z1763,(R u101 Z2745 101),Z3724⟩,⟨Z772,(R u121 Z2109 121),(R u57 Z2920 57),(R Z3910 u96 96)⟩,⟨Z1095,Z2329,(R u94 Z3200 94),(R Z4048 u91 91)⟩⟩,⟨⟨(R u100 Z186 100),(R u94 Z1532 94),Z2564,Z3505⟩,⟨Z573,(R u101 Z1890 101),Z2792,Z3786⟩,⟨(R u65 Z849 65),(R Z2168 u122 122),(R u121 Z2944 121),Z3947⟩,⟨(R u71 Z1161 71),Z2371,Z3267,Z4086⟩⟩,⟨⟨(R u7 Z340 7),Z1568,Z2639,Z3616⟩,⟨(R Z649 u69 69),(R u37 (R u7 Z1962 7) 37),Z2833,Z3854⟩,⟨Z902,Z2223,(R u57 Z3012 57),(R Z3982 u91 91)⟩,⟨Z1220,Z2412,Z3293,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 Z1343 28),Z2472,Z3341⟩,⟨Z458,Z1730,(R u100 Z2683 100),Z3691⟩,⟨(R u71 Z733 71),Z2061,Z2898,Z3883⟩,⟨(R Z1021 u92 92),(R u37 Z2278 37),(R u121 Z3144 121),(R Z4034 u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u60 (R u28 Z1409 28) 60),(R u121 Z2516 121),Z3452⟩,⟨Z493,(R u100 Z1799 100),Z2757,Z3758⟩,⟨Z783,Z2132,(R u57 Z2927 57),Z3923⟩,⟨(R Z1101 u30 30),Z2341,Z3232,(R Z4066 u96 96)⟩⟩,⟨⟨Z267,(R u94 Z1545 94),(R Z2588 u122 122),Z3531⟩,⟨(R Z597 u92 92),(R u101 Z1899 101),Z2802,Z3805⟩,⟨Z868,Z2191,(R u60 (R u57 Z2949 57) 60),Z3961⟩,⟨(R u71 Z1172 71),Z2380,Z3272,Z4092⟩⟩,⟨⟨(R u71 Z368 71),Z1594,Z2645,Z3632⟩,⟨Z663,(R u101 (R u71 Z1988 71) 101),Z2843,Z3861⟩,⟨Z907,(R u60 Z2229 60),(R u121 Z3037 121),Z3990⟩,⟨(R Z1229 u96 96),Z2420,Z3317,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u28 Z1349 28),Z2482,Z3384⟩,⟨Z470,(R u100 Z1749 100),(R u100 Z2692 100),Z3710⟩,⟨(R u71 Z745 71),(R u57 Z2074 57),Z2908,Z3896⟩,⟨Z1030,Z2299,(R Z3180 u30 30),(R Z4039 u91 91)⟩⟩,⟨⟨Z141,(R u60 (R u28 Z1414 28) 60),(R u121 Z2529 121),Z3469⟩,⟨Z515,(R u100 Z1866 100),Z2766,Z3763⟩,⟨Z802,Z2141,(R u121 Z2936 121),Z3936⟩,⟨(R u94 Z1117 94),Z2347,Z3259,(R Z4071 u96 96)⟩⟩,⟨⟨(R u7 Z306 7),Z1554,(R Z2593 u122 122),Z3575⟩,⟨Z602,(R u37 Z1907 37),Z2806,Z3825⟩,⟨Z883,Z2211,(R u57 Z2956 57),(R Z3965 u96 96)⟩,⟨Z1184,Z2388,(R u60 Z3277 60),Z4121⟩⟩,⟨⟨(R u1 Z398 1),(R u28 Z1612 28),(R u60 Z2649 60),Z3642⟩,⟨(R Z676 u30 30),Z2011,Z2858,Z3866⟩,⟨Z932,(R u60 Z2239 60),(R u57 Z3110 57),(R Z4002 u96 96)⟩,⟨(R u57 Z1253 57),Z2435,Z3321,(R u57 Z1253 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z1279 121),Z2459,Z3328⟩,⟨(R u65 Z428 65),(R u37 (R u1 Z1678 1) 37),(R u60 Z2662 60),Z3661⟩,⟨(R u7 Z710 7),(R Z2034 u36 36),Z2865,Z3876⟩,⟨Z947,Z2256,(R u57 Z3123 57),Z4025⟩⟩,⟨⟨(R u65 Z65 65),(R u28 Z1399 28),Z2487,Z3410⟩,⟨Z480,(R u100 Z1754 100),Z2722,Z3718⟩,⟨Z761,(R u121 Z2100 121),(R u57 Z2916 57),(R Z3905 u91 91)⟩,⟨(R Z1070 u69 69),(R u101 Z2313 101),(R u94 Z3188 94),(R Z4044 u91 91)⟩⟩,⟨⟨(R u100 Z182 100),(R u94 Z1475 94),Z2560,Z3495⟩,⟨(R Z545 u91 91),(R u37 Z1875 37),Z2781,Z3782⟩,⟨Z833,(R Z2164 u122 122),(R u121 Z2941 121),(R Z3943 u91 91)⟩,⟨(R u7 Z1148 7),Z2366,Z3264,(R Z4077 u96 96)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1562,Z2616,Z3613⟩,⟨(R Z621 u5 5),(R u101 Z1936 101),Z2815,Z3833⟩,⟨Z895,Z2219,(R u60 (R u57 Z3003 57) 60),Z3978⟩,⟨Z1209,Z2404,(R u60 Z3282 60),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u94 Z1331 94),Z2463,Z3337⟩,⟨Z447,(R u101 (R u65 Z1704 65) 101),Z2677,Z3670⟩,⟨(R u7 Z722 7),(R u100 Z2054 100),Z2885,Z3880⟩,⟨(R Z1017 u92 92),(R u100 Z2264 100),(R u121 Z3137 121),Z4030⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u60 (R u28 Z1404 28) 60),(R u57 Z2497 57),Z3439⟩,⟨Z485,Z1765,Z2748,Z3733⟩,⟨Z773,Z2117,(R u57 Z2921 57),Z3914⟩,⟨(R Z1097 u30 30),Z2330,(R u94 Z3204 94),(R Z4049 u91 91)⟩⟩,⟨⟨(R u100 Z187 100),(R u94 Z1533 94),Z2565,Z3519⟩,⟨(R Z593 u92 92),(R u101 Z1891 101),Z2793,Z3787⟩,⟨(R u65 Z853 65),Z2170,(R (R u121 Z2945 121) u122 122),Z3951⟩,⟨(R u71 Z1163 71),Z2372,(R u60 Z3269 60),Z4087⟩⟩,⟨⟨(R u7 Z341 7),Z1569,Z2641,Z3618⟩,⟨Z652,(R u37 (R u7 Z1971 7) 37),Z2834,Z3858⟩,⟨Z904,Z2224,(R u57 Z3014 57),(R Z3984 u96 96)⟩,⟨Z1221,Z2414,Z3298,Z4152⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1344 28),Z2473,Z3352⟩,⟨Z459,Z1732,(R u100 Z2685 100),Z3696⟩,⟨(R u71 Z736 71),Z2064,Z2900,Z3884⟩,⟨(R Z1022 u92 92),(R u37 Z2285 37),(R u121 Z3150 121),(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u60 (R u28 Z1410 28) 60),(R u121 Z2519 121),Z3454⟩,⟨Z497,Z1817,Z2760,Z3759⟩,⟨Z791,Z2138,(R u57 Z2928 57),Z3926⟩,⟨(R Z1102 u30 30),Z2342,Z3233,(R Z4068 u96 96)⟩⟩,⟨⟨(R Z269 u5 5),(R (R u94 Z1547 94) u96 96),(R Z2589 u122 122),Z3534⟩,⟨(R Z598 u92 92),(R u101 Z1901 101),Z2803,Z3820⟩,⟨Z871,Z2193,(R u57 Z2951 57),Z3962⟩,⟨(R u71 Z1174 71),Z2382,Z3274,Z4094⟩⟩,⟨⟨Z387,Z1595,Z2646,Z3633⟩,⟨Z670,(R u101 (R u71 Z1997 71) 101),Z2847,Z3862⟩,⟨Z908,Z2230,(R u121 Z3039 121),Z3992⟩,⟨(R Z1232 u96 96),Z2430,Z3318,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1367,Z2483,Z3385⟩,⟨Z473,(R u100 Z1750 100),Z2700,Z3712⟩,⟨(R u71 Z748 71),(R u57 Z2076 57),Z2909,Z3898⟩,⟨Z1032,(R u101 Z2304 101),(R Z3181 u30 30),(R Z4040 u91 91)⟩⟩,⟨⟨Z152,Z1447,(R u121 Z2532 121),Z3472⟩,⟨Z520,(R u100 Z1867 100),Z2768,Z3775⟩,⟨(R Z805 u96 96),Z2142,(R u121 Z2937 121),Z3939⟩,⟨(R u94 Z1120 94),Z2348,Z3260,(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1555,Z2594,Z3577⟩,⟨Z605,(R u37 Z1908 37),Z2807,Z3826⟩,⟨Z885,Z2214,Z2999,Z3971⟩,⟨Z1195,Z2389,Z3278,Z4133⟩⟩,⟨⟨(R u1 Z404 1),(R Z1630 u30 30),Z2651,Z3645⟩,⟨(R Z677 u30 30),Z2025,Z2859,Z3868⟩,⟨Z935,(R u60 Z2242 60),(R u57 Z3111 57),Z4004⟩,⟨(R u57 Z1254 57),Z2445,Z3322,(R u57 Z1254 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483200 ok2483200)
