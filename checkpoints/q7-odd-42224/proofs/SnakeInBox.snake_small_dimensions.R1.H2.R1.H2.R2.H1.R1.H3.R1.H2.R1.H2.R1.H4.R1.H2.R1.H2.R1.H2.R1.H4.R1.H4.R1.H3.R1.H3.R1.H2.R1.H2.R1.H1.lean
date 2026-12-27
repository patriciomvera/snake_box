import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 1736899) (lf 123705863938193) (lf 123705863938193)) (lf 70922862583857) (lf 141302345490649)) (node (node (lf 112711552835717) (lf 3277151) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727649128487) (lf 139653412798566) (lf 57727649128487) (lf 57727649128487)) (lf 8560262138234951729288) (lf 132506789388457)) (node (node (lf 10268876933) (lf 14362001415) (lf 10268876933) (lf 10268876933)) (lf 62126769446929) (lf 8855446076609906966728) (lf 111225898279995991999184976)) (node (node (lf 120409073901723) (lf 139649252048936) (lf 120409073901723) (lf 120409073901723)) (lf 4362543129) (lf 1558297154291458074) (lf 141304358887615))) (node (node (node (lf 78582687194285503361908741) (lf 3309873) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12013838499) (lf 14228717640) (lf 12013838499) (lf 12013838499)) (lf 1153027619828400288) (lf 130307497681093)) (node (node (lf 1695903) (lf 3162479) (lf 1695903) (lf 1695903)) (lf 8560118005452542083208) (lf 1925315) (lf 9224444023324234498218)) (node (node (lf 84023517438318590189256710) (lf 102264782405656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607889) (lf 119311307415701) (lf 9445818464106941382832)) (node (node (lf 990879889489084564) (lf 17047060606) (lf 990879889489084564) (lf 990879889489084564)) (lf 1414164371814563866) (lf 139103322218715) (lf 8657969217))) (node (node (node (lf 1122439) (lf 3440961) (lf 1122439) (lf 1122439)) (node (lf 95119098552453) (lf 15435874383) (lf 95119098552453) (lf 95119098552453)) (lf 117111747289221) (lf 1612349146718330918)) (node (node (lf 14026940557) (lf 3539321) (lf 14026940557) (lf 14026940557)) (lf 1053944579064422562) (lf 15906611405) (lf 139104127590605)) (node (node (lf 48929945346057) (lf 11544002588) (lf 48929945346057) (lf 48929945346057)) (lf 12349489300) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 1826911) (lf 3162371))) (node (node (node (lf 110512261111941) (lf 3539273) (lf 110512261111941) (lf 110512261111941)) (node (lf 56628540137507) (lf 15302574166) (lf 56628540137507) (lf 56628540137507)) (lf 44535120453641) (lf 62129454243881)) (node (node (lf 12013723795) (lf 1409031) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 62128917192781) (lf 132507192090855)) (node (node (lf 7969822190145161576596) (lf 139648446742556) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 123709622509781) (lf 141304224768237)) (node (node (lf 35736342732817) (lf 109964048269376) (lf 35736342732817) (lf 35736342732817)) (lf 106115691372703) (lf 140202699579551) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3326241) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 15033983072) (lf 123708011454617) (lf 123708011454617)) (lf 96718788228421268288176160) (lf 9445746397716005191888)) (node (node (lf 918828892453707908) (lf 3440993) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786647049) (lf 745549) (lf 1080992019110232232)) (node (node (lf 117108525670533) (lf 1867783) (lf 117108525670533) (lf 117108525670533)) (lf 132503030849709) (lf 14698586323) (lf 111225898279994892218925104)) (node (node (lf 981886983952621714) (lf 1409091) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416639129) (lf 14832853147) (lf 9445881521099733975230))) (node (node (node (lf 10000375941) (lf 3473719) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 126457259802696) (lf 15235080355) (lf 15235080355)) (lf 1630403) (lf 130307766132901)) (node (node (lf 2214731789) (lf 3342703) (lf 2214731789) (lf 2214731789)) (lf 1342104577880973346) (lf 5436448837) (lf 132507057873125)) (node (node (lf 118207768879251) (lf 109961363914776) (lf 118207768879251) (lf 118207768879251)) (lf 1532083) (lf 972894631594852500) (lf 2023635)) (node (node (lf 2214846487) (lf 13087719478) (lf 2214846487) (lf 2214846487)) (lf 1126004372998013082) (lf 123709890928845) (lf 141304359002337))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 125905424130181) (lf 2064463) (lf 125905424130181) (lf 125905424130181)) (lf 8412634141899923931268) (lf 128108608413863)) (node (node (lf 11879587985) (lf 3359103) (lf 11879587985) (lf 11879587985)) (lf 792728653582860428) (lf 1695823) (lf 8855504637150434525356)) (node (node (lf 84628054252200188107194376) (lf 10469531676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1499191) (lf 1777753) (lf 1056857)) (node (node (lf 14966579351) (lf 12482895930) (lf 14966579351) (lf 14966579351)) (lf 34638576148511) (lf 53332690001951) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 139652339056726) (lf 100616656707747) (lf 100616656707747)) (lf 99135754527523827993837576) (lf 7584161865)) (node (node (lf 15944596496403) (lf 12482723847) (lf 15944596496403) (lf 15944596496403)) (lf 12819226795) (lf 62127843385361) (lf 140203907735727)) (node (node (lf 1269787) (lf 105564391079976) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 123709622509721) (lf 1153060609606910172)) (node (node (lf 53328528744465) (lf 117660629778496) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309487) (lf 1843297) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 15436636262) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115288670369) (lf 9445746396616225063072)) (node (node (lf 9961593105864873607174) (lf 3424615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 89464347826477860678565896) (lf 12175328519692063703106) (lf 7449960491)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 14698569875) (lf 141303419363561)) (node (node (lf 51131384569877) (lf 1695916) (lf 51131384569877) (lf 51131384569877)) (lf 12953526441) (lf 14698569883) (lf 2105473))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 160531180961796) (lf 1736783) (lf 160531180961796) (lf 160531180961796)) (lf 1459208065542299714) (lf 1062977070778040484)) (node (node (lf 5435957257) (lf 3482023) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 7315628109) (lf 130307900350637)) (node (node (lf 118209782145171) (lf 117657945423896) (lf 118209782145171) (lf 118209782145171)) (lf 12282388643) (lf 52232775720983) (lf 2056371)) (node (node (lf 4228112407) (lf 14228570166) (lf 4228112407) (lf 4228112407)) (lf 173727132655644) (lf 139103322218653) (lf 141304358772929))) (node (node (node (lf 40134925950981) (lf 3162439) (lf 40134925950981) (lf 40134925950981)) (node (lf 15369281669) (lf 14363033686) (lf 15369281669) (lf 15369281669)) (lf 98531217785703672605851654) (lf 9076870068535266394278)) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (lf 1062946280693858444) (lf 909391) (lf 69826572574823)) (node (node (lf 119309428007063) (lf 13892812828) (lf 119309428007063) (lf 119309428007063)) (lf 1396149973103861782) (lf 5973401673) (lf 16980599019)) (node (node (lf 35736342749213) (lf 123157785346106) (lf 35736342749213) (lf 35736342749213)) (lf 69823216672815) (lf 105785658223678075989245982) (lf 3449251))) (node (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 16913268832) (lf 127005875298467) (lf 127005875298467)) (lf 119310502125765) (lf 13282160193960348811304)) (node (node (lf 10268876947) (lf 1105987) (lf 10268876947) (lf 10268876947)) (lf 16040583343) (lf 101553901350691461298487312) (lf 9372026984762365821102)) (node (node (lf 10404369013426501148690) (lf 13892911144) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737953558569) (lf 119311307448473) (lf 140754468831452)) (node (node (lf 88521357631641) (lf 131954281152576) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866527) (lf 106390194929471084095537232) (lf 3277079)))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 17046683715) (lf 2885984291) (lf 2885984291)) (lf 1153027620231119024) (lf 15772475619)) (node (node (lf 1695889) (lf 3178857) (lf 1695889) (lf 1695889)) (lf 128105521225897) (lf 1925325) (lf 15906726059)) (node (node (lf 47830836387863) (lf 85772107743256) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607917) (lf 121510330785941) (lf 9445818464107210014928)) (node (node (lf 121506572230797) (lf 1867948) (lf 121506572230797) (lf 121506572230797)) (lf 864792845495894168) (lf 53332555816989) (lf 70927023743073))) (node (node (node (lf 73735) (lf 3277117) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 15033172047) (lf 11611185315) (lf 11611185315)) (lf 125908377215173) (lf 1892455)) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167055019) (lf 14027432077) (lf 132507057823917)) (node (node (lf 7896026205551422750854) (lf 131951596797976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416606373) (lf 1540279456911376406) (lf 1126035161941164210)) (node (node (lf 10805829787) (lf 126456051843126) (lf 10805829787) (lf 10805829787)) (lf 35738356244511) (lf 139103053652125) (lf 141303419248833))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 16107864176) (lf 56627600613411) (lf 56627600613411)) (lf 8486430125394151096454) (lf 9076870067985174806694)) (node (node (lf 10403094675) (lf 10201653272) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 1958095) (lf 69826438291503)) (node (node (lf 119309428072601) (lf 15302098972) (lf 119309428072601) (lf 119309428072601)) (lf 135802505339063) (lf 53332287234073) (lf 17114816731)) (node (node (lf 53330676293663) (lf 16912957498) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405487) (lf 123710025162911) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 3277145) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 2064612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128107668906121) (lf 132506789404873)) (node (node (lf 14295408787) (lf 1105999) (lf 14295408787) (lf 14295408787)) (lf 62126769446959) (lf 132506252353737) (lf 62129856913489)) (node (node (lf 102814874558611) (lf 15302197288) (lf 102814874558611) (lf 102814874558611)) (lf 3825655849) (lf 1008925627771322520) (lf 1720445434923302974)) (node (node (lf 123708011454623) (lf 1695811) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751483038) (lf 106390194929469984315408416) (lf 3490073))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454621) (lf 14362001475) (lf 123708011454621) (lf 123708011454621)) (lf 96716463925156082222497824) (lf 141302345490593)) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 57728185999399) (lf 16913399920) (lf 57728185999399) (lf 57728185999399)) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 117108257235077) (lf 14362402902) (lf 117108257235077) (lf 117108257235077)) (lf 11216124835161333678096) (lf 8265082710607389065360) (lf 111225898279995991999184944)) (node (node (lf 120409073868947) (lf 12215222326) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 14967087323) (lf 141304358756543))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 117661166649416) (lf 15235063971) (lf 15235063971)) (lf 565315) (lf 130307497681061)) (node (node (lf 1695919) (lf 3211631) (lf 1695919) (lf 1695919)) (lf 8560118009301034123400) (lf 1925339) (lf 1941613)) (node (node (lf 84023517546408279781031942) (lf 105563317338136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7084346957107568115856) (lf 121510330671253) (lf 9445818463007429755056)) (node (node (lf 990879889489084556) (lf 102266795671606) (lf 990879889489084556) (lf 990879889489084556)) (lf 855786745484361882) (lf 139103053766869) (lf 8657838145))) (node (node (node (lf 1237127) (lf 3506497) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 15436734566) (lf 125905692598437) (lf 125905692598437)) (lf 125908377182341) (lf 1612345848116068390)) (node (node (lf 10805715081) (lf 3187075) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 14832738445) (lf 139104127590573)) (node (node (lf 84628054252200188107210772) (lf 100066027552796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167016476820) (lf 9076770979996205891734) (lf 16577781943)) (node (node (lf 12819095707) (lf 12482797626) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 53332690034775) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 3162443) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 48933166964745) (lf 7047274569)) (node (node (lf 12013756563) (lf 1409159) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 53331750395921) (lf 140203907735787)) (node (node (lf 7969822186296669536392) (lf 11544100904) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7010591510958326464662) (lf 119311441764553) (lf 141304224768221)) (node (node (lf 53328528777233) (lf 12885549120) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117047) (lf 8265145767599913156766) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 1867843) (lf 123708011454609) (lf 123708011454609)) (lf 96718788228421268019740704) (lf 8302034753247350751392)) (node (node (lf 647185) (lf 3490145) (lf 647185) (lf 647185)) (lf 89464347826477860678582308) (lf 876621) (lf 1080992018976014504)) (node (node (lf 14295474325) (lf 1867911) (lf 14295474325) (lf 14295474325)) (lf 106114751783081) (lf 14295916691) (lf 132507192107241)) (node (node (lf 1286173) (lf 1597612) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 14967070931) (lf 9445881521099197104318))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 131954818023496) (lf 15235113123) (lf 15235113123)) (lf 1728707) (lf 128108474179749)) (node (node (lf 5435957261) (lf 3375473) (lf 5435957261) (lf 5435957261)) (lf 1342130966160039970) (lf 6241787981) (lf 139104396091627)) (node (node (lf 118208171548823) (lf 10201194520) (lf 118208171548823) (lf 118208171548823)) (lf 1466531) (lf 990909030104334484) (lf 2023603)) (node (node (lf 4228128799) (lf 109963377180726) (lf 4228128799) (lf 4228128799)) (lf 1126002723126591642) (lf 139103322218709) (lf 141304359002305))) (node (node (node (lf 22541129293829) (lf 3195205) (lf 22541129293829) (lf 22541129293829)) (node (lf 11611185285) (lf 2064591) (lf 11611185285) (lf 11611185285)) (lf 1630279) (lf 131407143526567)) (node (node (lf 14027071633) (lf 3383707) (lf 14027071633) (lf 14027071633)) (lf 1062946280693907620) (lf 663631) (lf 1957999)) (node (node (lf 88520954929301) (lf 13087506460) (lf 88520954929301) (lf 88520954929301)) (lf 31339772698647) (lf 53332287348809) (lf 860217)) (node (node (lf 14966841503) (lf 13893058618) (lf 14966841503) (lf 14966841503)) (lf 69823216705591) (lf 69825498701855) (lf 3293443))) (node (node (node (lf 7379382255801213173892) (lf 3244369) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 15302656096) (lf 127004935774371) (lf 127004935774371)) (lf 99135754527527676485877768) (lf 7584161833)) (node (node (lf 15944596496389) (lf 12483354682) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 62128917192721) (lf 140203773485287)) (node (node (lf 32437673631771) (lf 13087604776) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651826838) (lf 119311441666201) (lf 140754468946156)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 53332690051153) (lf 3490065)))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 16107724912) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 141300197695665) (lf 15504023779)) (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (lf 92919941079177) (lf 1695949) (lf 1630363545496281130)) (node (node (lf 30238247673875) (lf 2064391) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 121510599237843) (lf 132507192074417)) (node (node (lf 85837127537679366701088780) (lf 1736876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12953526425) (lf 16846119067) (lf 8658083953))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 95119098552483) (lf 1736911) (lf 95119098552483) (lf 95119098552483)) (lf 1459208065340948484) (lf 1044961022799544484)) (node (node (lf 3288604689) (lf 3506545) (lf 3288604689) (lf 3288604689)) (lf 129204227498147) (lf 14027432133) (lf 139104127639725)) (node (node (lf 118209782210711) (lf 123155503644696) (lf 118209782210711) (lf 118209782210711)) (lf 12282388627) (lf 52232641372183) (lf 1859795)) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 139103053717709) (lf 141304224686305))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412490009117514285188) (lf 15034122336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 98531217821735768159698950) (lf 8781695141208057757862)) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 1712335) (lf 62129856897071)) (node (node (lf 88520954912905) (lf 14228357148) (lf 88520954912905) (lf 88520954912905)) (lf 1396146674501730326) (lf 48934106505241) (lf 16980599003)) (node (node (lf 53328528793629) (lf 15302344762) (lf 53328528793629) (lf 53328528793629)) (lf 69823216672799) (lf 123710025195735) (lf 3457285))) (node (node (node (lf 15944059559941) (lf 3473751) (lf 15944059559941) (lf 15944059559941)) (node (lf 6715398561535624495238) (lf 139653010145376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 128106595147973) (lf 132506789404901)) (node (node (lf 117108257235091) (lf 1597575) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 123709085556937) (lf 9372022478413690945710)) (node (node (lf 87421711769747) (lf 14228455464) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 123709622395033) (lf 2089087)) (node (node (lf 123705863954589) (lf 16913006656) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833775) (lf 106390194929471084095537184) (lf 3326231)))) (node (node (node (node (lf 2483101701) (lf 3309867) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 17047249022) (lf 2886000675) (lf 2886000675)) (lf 1153027620231119008) (lf 15504007331)) (node (node (lf 1302663) (lf 3359083) (lf 1302663) (lf 1302663)) (lf 6789194545579406164104) (lf 1794255) (lf 16040943843)) (node (node (lf 47832447000599) (lf 92369177608216) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833297) (lf 117112149942421) (lf 9445818464107210014896)) (node (node (lf 121506840682637) (lf 15436447846) (lf 121506840682637) (lf 121506840682637)) (lf 1531963) (lf 53332555702301) (lf 70927023743041))) (node (node (node (lf 188423) (lf 3277119) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 15034081376) (lf 125905692565667) (lf 125905692565667)) (lf 117111478853765) (lf 61029942616103)) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 14832738501) (lf 139104396091597)) (node (node (lf 1253401) (lf 16912678936) (lf 1253401) (lf 1253401)) (lf 12013838485) (lf 12617996333166656798742) (lf 17114783975)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 9298167940976811344076) (lf 1157564759124213952))) (node (node (node (lf 79791760533807327459983364) (lf 3424585) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 2064596) (lf 30239724216359) (lf 30239724216359)) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 12013707411) (lf 10469212167) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 1712209) (lf 110620845065368920025317422)) (node (node (lf 119309428007049) (lf 126454307012636) (lf 119309428007049) (lf 119309428007049)) (lf 135802102669479) (lf 6510288921) (lf 17114816699)) (node (node (lf 18143888220177) (lf 139650460008506) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405471) (lf 140202833862815) (lf 3227913))) (node (node (node (lf 112711552868493) (lf 3391835) (lf 112711552868493) (lf 112711552868493)) (node (lf 1384489) (lf 17047519358) (lf 1384489) (lf 1384489)) (lf 8560262142083443769540) (lf 132506789404841)) (node (node (lf 86321931657349) (lf 1695879) (lf 86321931657349) (lf 86321931657349)) (lf 35737416572945) (lf 123709085524113) (lf 62129856716849)) (node (node (lf 120407060603027) (lf 126455112319016) (lf 120407060603027) (lf 120407060603027)) (lf 3825655833) (lf 1794139) (lf 14093889002892771967038)) (node (node (lf 88521223381137) (lf 1597519) (lf 88521223381137) (lf 88521223381137)) (lf 9371810785588483047582) (lf 123710025212113) (lf 3522841))))) (node (node (node (node (node (lf 1106053) (lf 3522847) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 14362894422) (lf 106113677861009) (lf 106113677861009)) (lf 96718788228421268288241712) (lf 141302345474257)) (node (node (lf 918820095555379332) (lf 3342687) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 57727112241161) (lf 139654083887216) (lf 57727112241161) (lf 57727112241161)) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 14295441557) (lf 15033171975) (lf 14295441557) (lf 14295441557)) (lf 97318524526761) (lf 8855446076609906966672) (lf 111225898279995991998988336)) (node (node (lf 981871590655615122) (lf 12483657786) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526455) (lf 14832853203) (lf 9445881521099734106334))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 123158724870216) (lf 11476983971) (lf 11476983971)) (lf 581699) (lf 125909316706469)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034107016) (lf 1053962173398220994) (lf 200118633341034)) (node (node (lf 87421443301523) (lf 10201096216) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497287824) (lf 990910679573217476) (lf 2056439)) (node (node (lf 990878240020267148) (lf 105565330604086) (lf 990878240020267148) (lf 990878240020267148)) (lf 1126004372998078634) (lf 121510733455517) (lf 70926084087873))) (node (node (node (lf 1368199) (lf 3522881) (lf 1368199) (lf 1368199)) (node (lf 11342749829) (lf 16107044943) (lf 11342749829) (lf 11342749829)) (lf 8412670172896167502018) (lf 13208364209916567142438)) (node (node (lf 11879456905) (lf 3219847) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 15906480269) (lf 130307497500845)) (node (node (lf 84628054252196339615170568) (lf 102265050841116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11946721428) (lf 9076798002144061472918) (lf 16577650871)) (node (node (lf 14966579355) (lf 13087752250) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 69825498701915) (lf 3195139))) (node (node (node (lf 110512261177481) (lf 3195211) (lf 110512261177481) (lf 110512261177481)) (node (lf 88859811120685952352403462) (lf 131955757547606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 48933703852041) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 12214255623) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 62128917192777) (lf 140203907735783)) (node (node (lf 7969822190145161576584) (lf 100066832859176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651925158) (lf 119311441764505) (lf 139105067180253)) (node (node (lf 53330676293661) (lf 13893107776) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117039) (lf 9371954918371161129118) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773784) (lf 1867971) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 96718788228420168508112928) (lf 9445746397716005126304)) (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (lf 89464347826474012186542088) (lf 745551) (lf 1925227)) (node (node (lf 14295408773) (lf 15435874311) (lf 14295408773) (lf 14295408773)) (lf 132503030849705) (lf 14698602707) (lf 132507192107217)) (node (node (lf 51129237069845) (lf 13423181896) (lf 51129237069845) (lf 51129237069845)) (lf 106115288719513) (lf 16846151899) (lf 9445881518900173848766))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 16913072200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1859779) (lf 130307497435301)) (node (node (lf 2214731785) (lf 3441009) (lf 2214731785) (lf 2214731785)) (lf 96218878664867) (lf 7315529805) (lf 132507057873069)) (node (node (lf 118209782161559) (lf 13892780056) (lf 118209782161559) (lf 118209782161559)) (lf 1466515) (lf 990910679573102740) (lf 2056419)) (node (node (lf 2080595991) (lf 12214460470) (lf 2080595991) (lf 2080595991)) (lf 35738222026781) (lf 123709890928797) (lf 141304358904033))) (node (node (node (lf 22541666164741) (lf 3227973) (lf 22541666164741) (lf 22541666164741)) (node (lf 15369347237) (lf 17046683727) (lf 15369347237) (lf 15369347237)) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 14027202705) (lf 3408255) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907596) (lf 647239) (lf 62129856929895)) (node (node (lf 88520954929289) (lf 109961632350236) (lf 88520954929289) (lf 88520954929289)) (lf 34638307581975) (lf 6510288983) (lf 1693423835615526968)) (node (node (lf 1318945) (lf 14228602938) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 69825364451415) (lf 3350935))) (node (node (node (lf 7379454313395251101828) (lf 3342673) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 99135754527527676485861384) (lf 62129453998121)) (node (node (lf 1243008891927830546) (lf 12886007872) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12819226791) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 109962437656616) (lf 50031738724379) (lf 50031738724379)) (lf 9076653868811560468630) (lf 123709622493385) (lf 140754468946140)) (node (node (lf 53330676293649) (lf 15302393920) (lf 53330676293649) (lf 53330676293649)) (lf 140200551866551) (lf 53332690018337) (lf 3195157)))) (node (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 2064451) (lf 1335331) (lf 1335331)) (lf 141300197695649) (lf 15772459235)) (node (node (lf 1302673) (lf 3506535) (lf 1302673) (lf 1302673)) (lf 101716705222823) (lf 1679555) (lf 16040960235)) (node (node (lf 47830433718291) (lf 2064519) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833321) (lf 119311307530437) (lf 141303419363537)) (node (node (lf 85837127663781805736280084) (lf 14362706006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416524441) (lf 9224371956933029675162) (lf 8658083937))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342749859) (lf 14362001487) (lf 11342749859) (lf 11342749859)) (lf 117111747322053) (lf 1062975421309026468)) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (lf 129205167038635) (lf 14832771277) (lf 139104396091621)) (node (node (lf 6715326495144419672198) (lf 15302066200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824099) (lf 1540282755513507910) (lf 1859763)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (lf 35738356244535) (lf 121510330736797) (lf 141304224686273))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 1867988) (lf 1368103) (lf 1368103)) (lf 127008023060679) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 1695943) (lf 69826572574767)) (node (node (lf 119307280490633) (lf 117658213859356) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091751) (lf 5973401625) (lf 16980598971)) (node (node (lf 35736342749209) (lf 126456320278586) (lf 35736342749209) (lf 35736342749209)) (lf 96114251527134608856825886) (lf 140202833862875) (lf 3482023))) (node (node (node (lf 42332338626565) (lf 3490135) (lf 42332338626565) (lf 42332338626565)) (node (lf 8486285992611741450374) (lf 15436906598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 10537312403) (lf 13422878792) (lf 10537312403) (lf 10537312403)) (lf 35737416622121) (lf 132505178579145) (lf 1974385)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 4362543159) (lf 1008925627905638600) (lf 1720445434923434078)) (node (node (lf 106113677910169) (lf 139650862661696) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833759) (lf 106390194929471084095471648) (lf 3375385)))) (node (node (node (node (lf 4630585349) (lf 3457327) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 13422420040) (lf 11208532131) (lf 11208532131)) (lf 1153027620231053472) (lf 15772442787)) (node (node (lf 1433735) (lf 3457387) (lf 1433735) (lf 1433735)) (lf 8560118009301034123428) (lf 1925327) (lf 16040943787)) (node (node (lf 47832446984211) (lf 11543969816) (lf 47832446984211) (lf 47832446984211)) (lf 106114751733905) (lf 121510599237829) (lf 8892402629997261095088)) (node (node (lf 121506572181645) (lf 16107536496) (lf 121506572181645) (lf 121506572181645)) (lf 1414164371881812010) (lf 1567303803656044572) (lf 70927023611969))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 15369281699) (lf 1867855) (lf 15369281699) (lf 15369281699)) (lf 125907571875973) (lf 57731273252903)) (node (node (lf 10805715085) (lf 3473785) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 15906480325) (lf 139104396091565)) (node (node (lf 13745439023113) (lf 139648178307096) (lf 13745439023113) (lf 13745439023113)) (lf 12416491669) (lf 9076798002144061571270) (lf 17114783959)) (node (node (lf 12819112095) (lf 16912924726) (lf 12819112095) (lf 12819112095)) (lf 35738356211759) (lf 8265136760400524181660) (lf 1157564758318907584))) (node (node (node (lf 92919001325701) (lf 3457353) (lf 92919001325701) (lf 92919001325701)) (node (lf 56628003282983) (lf 17047388286) (lf 56628003282983) (lf 56628003282983)) (lf 1646665) (lf 7584161895)) (node (node (lf 14161191059) (lf 10470088732) (lf 14161191059) (lf 14161191059)) (lf 91277957943850287122169894) (lf 53331750395977) (lf 110621361578709332567638062)) (node (node (lf 6789122479188201341064) (lf 131951865233436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135802102669463) (lf 5973286937) (lf 16846250171)) (node (node (lf 35736342732825) (lf 12885450816) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117051) (lf 140202699612375) (lf 3326217))) (node (node (node (lf 95118293049477) (lf 3178845) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112241189) (lf 131956831289446) (lf 57727112241189) (lf 57727112241189)) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 10537345173) (lf 1736711) (lf 10537345173) (lf 10537345173)) (lf 62126769446953) (lf 132505178546321) (lf 62129722695761)) (node (node (lf 120409073885339) (lf 131952670539816) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 6376104027) (lf 1720444884026638398)) (node (node (lf 106113677893785) (lf 1695939) (lf 106113677893785) (lf 106113677893785)) (lf 9371806279240076607646) (lf 141302345490653) (lf 3195163))))) (node (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 15033172035) (lf 123705863905425) (lf 123705863905425)) (lf 96718788228421268288241696) (lf 141302345441441)) (node (node (lf 918828891648401540) (lf 3375457) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339370061861) (lf 17047715966) (lf 31339370061861) (lf 31339370061861)) (lf 647245) (lf 1049465172316979368)) (node (node (lf 10537312389) (lf 15033491552) (lf 10537312389) (lf 10537312389)) (lf 106114751783085) (lf 14430150867) (lf 111225898279995991730552880)) (node (node (lf 981886983952629915) (lf 12886310976) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416639145) (lf 16846135515) (lf 9445881521099734106302))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 15302459464) (lf 12013854883) (lf 12013854883)) (lf 1614019) (lf 130307766132933)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 1400875) (lf 1679437) (lf 200118633341004)) (node (node (lf 100615582834835) (lf 13087473688) (lf 100615582834835) (lf 100615582834835)) (lf 1499315) (lf 990910679573217428) (lf 2023651)) (node (node (lf 990879889489035404) (lf 12214362166) (lf 990879889489035404) (lf 990879889489035404)) (lf 1126004372998078618) (lf 139103053766813) (lf 141304359002353))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 15369314469) (lf 16107823216) (lf 15369314469) (lf 15369314469)) (lf 7822338331541218279556) (lf 131407277777063)) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (lf 130303739076749) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 84628054252200188107210760) (lf 105563585773596) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12349374612) (lf 9076798001593970114710) (lf 1144050110474928310)) (node (node (lf 12819095703) (lf 109963645616186) (lf 12819095703) (lf 12819095703)) (lf 34638576148527) (lf 69825498701911) (lf 3227907))) (node (node (node (lf 110512261243017) (lf 3244363) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 16913186902) (lf 96218610196643) (lf 96218610196643)) (lf 99135754527527676485877828) (lf 57731273269289)) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 53331750363153) (lf 132507192058031)) (node (node (lf 7969822190145161560200) (lf 102265856147496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651925142) (lf 123709622509769) (lf 141304224653533)) (node (node (lf 35736342700049) (lf 14228652096) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117023) (lf 9371950412022486253726) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773776) (lf 15435874371) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197744825) (lf 9445746397715736690848)) (node (node (lf 647215) (lf 3359079) (lf 647215) (lf 647215)) (lf 89464347826477860678582280) (lf 876623) (lf 7449976939)) (node (node (lf 7822122132367603810436) (lf 15436144742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607919) (lf 14430134419) (lf 132507192107185)) (node (node (lf 33537319477269) (lf 1409103) (lf 33537319477269) (lf 33537319477269)) (lf 101717107875993) (lf 14967070875) (lf 9408965512754617893054))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 139651399532616) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 1062977070778040516)) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (lf 102816082665643) (lf 6241755205) (lf 139104127639781)) (node (node (lf 100615985488019) (lf 14228324376) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 1761367) (lf 2056403)) (node (node (lf 6375596059) (lf 13893025846) (lf 6375596059) (lf 6375596059)) (lf 173726931304476) (lf 139103322218701) (lf 141304358904001))) (node (node (node (lf 40133852209157) (lf 3293509) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565637) (lf 17047347326) (lf 125905692565637) (lf 125905692565637)) (lf 98530627489893313900199942) (lf 9076870068535266394310)) (node (node (lf 7674638256168252833928) (lf 3441023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062944631225090188) (lf 778319) (lf 69826572574827)) (node (node (lf 119307817394327) (lf 10469629980) (lf 119307817394327) (lf 119307817394327)) (lf 1396149973103861798) (lf 53332287348761) (lf 17114833147)) (node (node (lf 18144022470681) (lf 117660227125306) (lf 18144022470681) (lf 18144022470681)) (lf 69823216705567) (lf 105784551419033653416149022) (lf 3375365))) (node (node (node (lf 7379454317793297612932) (lf 3359063) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (lf 114912455614661) (lf 7047028777)) (node (node (lf 86321931657363) (lf 1597447) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 101553901283135817486237712) (lf 8855513644349823500462)) (node (node (lf 10404368998033204142098) (lf 11274936360) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 123709622493337) (lf 139105000063196)) (node (node (lf 87045020344130017658339344) (lf 126456722931776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866543) (lf 53332689952801) (lf 3227927)))) (node (node (node (node (lf 873787397950718084) (lf 3522857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2617548835) (lf 2064579) (lf 2617548835) (lf 2617548835)) (lf 869299194036617376) (lf 15369789603)) (node (node (lf 1433745) (lf 3539303) (lf 1433745) (lf 1433745)) (lf 128105521160359) (lf 1794253) (lf 15906726115)) (node (node (lf 30238650343447) (lf 17046757502) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766673) (lf 121510330785989) (lf 141303419314353)) (node (node (lf 121506572230805) (lf 15033794656) (lf 121506572230805) (lf 121506572230805)) (lf 106115288604825) (lf 1810525) (lf 8658083905))) (node (node (node (lf 1105927) (lf 3195197) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 14362992726) (lf 125905424130211) (lf 125905424130211)) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 5436219409) (lf 3375481) (lf 5436219409) (lf 5436219409)) (lf 102816082649251) (lf 15906513101) (lf 132507057823949)) (node (node (lf 7895918115861830975622) (lf 126454038577176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824083) (lf 1540282755513507862) (lf 1728691)) (node (node (lf 86441664369572614550798358) (lf 15302311990) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244527) (lf 139103053717661) (lf 141304224555201))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239321546787) (lf 15436775526) (lf 30239321546787) (lf 30239321546787)) (lf 7896134315035445444742) (lf 9076870068535266164902)) (node (node (lf 10134659219) (lf 10200743943) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 1827023) (lf 69826438324327)) (node (node (lf 119309428007061) (lf 123155772080156) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091735) (lf 6510288969) (lf 17114816747)) (node (node (lf 53328528793625) (lf 131953878499386) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405495) (lf 140202833862871) (lf 3547567))) (node (node (node (lf 95117487743109) (lf 3539287) (lf 95117487743109) (lf 95117487743109)) (node (lf 8486322024707362447494) (lf 16107995248) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 128107668906181) (lf 128108608659625)) (node (node (lf 117108525670547) (lf 1695751) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 120407194837147) (lf 123156577386536) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 1008925627905540248) (lf 1720445434923434046)) (node (node (lf 123705863954585) (lf 13423370312) (lf 123705863954585) (lf 123705863954585)) (lf 7084410014100092207262) (lf 106390194929471083827036192) (lf 3424537)))) (node (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 13893173320) (lf 11476967587) (lf 11476967587)) (lf 9445602264933327044768) (lf 8634112179769926238370)) (node (node (lf 1433759) (lf 3195245) (lf 1433759) (lf 1433759)) (lf 8560081976655523119240) (lf 1794243) (lf 15772442795)) (node (node (lf 47832447049751) (lf 100065759117336) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 121510599237781) (lf 9445818464107209818288)) (node (node (lf 720662262378037388) (lf 2064556) (lf 720662262378037388) (lf 720662262378037388)) (lf 1414164371881811994) (lf 123709890978005) (lf 8657969249))) (node (node (node (lf 581639) (lf 3375425) (lf 581639) (lf 581639)) (node (lf 11611218085) (lf 1867983) (lf 11611218085) (lf 11611218085)) (lf 125908377247941) (lf 1612349146718330950)) (node (node (lf 11879456909) (lf 3506553) (lf 11879456909) (lf 11879456909)) (lf 1053944579064430763) (lf 13758931085) (lf 132507057627309)) (node (node (lf 18143619768329) (lf 92369446043676) (lf 18143619768329) (lf 18143619768329)) (lf 12349489316) (lf 8191327264458147414166) (lf 17114783927)) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (lf 35738356211743) (lf 9298167940976811278492) (lf 1157563658807279808))) (node (node (node (lf 110511187370117) (lf 3490121) (lf 110511187370117) (lf 110511187370117)) (node (lf 56628540153895) (lf 123159664394326) (lf 56628540153895) (lf 56628540153895)) (lf 57729796874311) (lf 62129454243913)) (node (node (lf 10403111059) (lf 11275395112) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 62127843418185) (lf 110621361574202983892762670)) (node (node (lf 7969714099905612644488) (lf 16912711708) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841255) (lf 12691792317210438467608) (lf 16846119099)) (node (node (lf 53328528777241) (lf 13087801408) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372719) (lf 140202699612319) (lf 3162383))) (node (node (node (lf 112710479093893) (lf 3195229) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663433) (lf 16913317990) (lf 26940786663433) (lf 26940786663433)) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 117108525703317) (lf 1736839) (lf 117108525703317) (lf 117108525703317)) (lf 62125695639569) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 102815008776339) (lf 16912810024) (lf 102815008776339) (lf 102815008776339)) (lf 4362543145) (lf 6376087579) (lf 141304358953151)) (node (node (lf 123705863938201) (lf 1736771) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 123710025212065) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a43198bdf887225325eec8dd12962b9c4a9895912be25442a48bdd12aa15542a88b479232253433a8b4697bb184c3a085070e7214943a88753087e12925edc249088618ca5ecc6ab0e312f5e37086190c9d2f562ea878497a714242924bd18d522f3e30a862e979b040c2944bcb80be10ec2404bc98e5a1e1a5b3c74f16cd0c3e190830f0149218e27e80a485cb032417280a48f871f0c4318490978f04b422a854286030c042758708978b0e9c2c7878e97871a5437882f105d60e925c4c7710eda1aac35d8b88978311545b087330ca9084e3688661152d0836106809504252efe0e2858f0bc92ef623480b108cd2eee52c87b314a52ee61e5835096af08245ab4bb78f662d025b1c37516c52ed65d280a502ea0fac1d34ba5855e2e925d9c4390c5d2ec63688700975f1cb43b74bad8f562be25d5c6170c612ea64328490974f0ed41cf4ba587d20e925d1c24706852e861f783f101492e7e4f686b513e12e761e589f497370ac41d54b9987660f045c983a6972f03fc5cac5b70a0e149a5c9c7550eb62a1a1edc3d907b52e462e3877896ff0e9c1d581bd16fd2e3e1f68366971b1ccc2934b8b8ea22e263a984a4970f1e8c3d08a6e970b0f941f380a497070a8c10e82a497030ac41654b7f85d202925bec5070e7a150a5bdc6130c5d2de611c834496ef09345bac6c30c612dce11c833e96e31ad43184b6f8e7e0fd41b34b6d897a12ec3b44b6b84de0a825b4c74f0ed12d9e372878696cb1f5445e4b63876a100a5b0c4550e82150a5afcaa708192d76285852896b719343c74b598e4a0e9a5abc7b708412d5621c863296a709a4198836896a3005c213842909010f6e1ed80a4969309b45a483df06d71cac1b54b4f84d20cc41b14b4d85c62d2e0de80a496930f7c1b148038fae200a5a3c439164618ca185c30b01492d1611a833e96870cac19f4b418d7a1daa59fc5090a4d1f462fc87d111112cf63b587710ea22a82591c7330c2e2c8c2944b3b843e094a59cc73d0a812cde553840a8ffb23143fe4b3581f22c82599c32d166303c41a04b2f862208fc1c8829a965b1b0c3b54b2b8ae203cc0b14819918a2062594c23f133128065008016964f153432e874c964b23fc51980a4964703cc00b4b218a1603924e2c9c511d6005a58fc7a913d52c76082857102c52c6e1c9839512d12c6639e8784962f23242044b158eea2c4e575888696232ab44084b0f838a0612586c1050e560d02585c3cb0ef12c260a188239046232c3fa4b07812212443f088c510c92c161b28369038e04da581c72b06852c0639985150c652bfe557835095fb16b42934afb8b6e1db257cc74f0ed52bde2d585268fb31f645164af58be6210e421888b911a222a579c5070a852bc63818775158f2bac45547d9944e1f6447a89f714422b1c56b8ad3865a03e41a04ac794421f6447a89f7067e0d1c196832b15a5232656388c8912322ec448482d8fae20b2575c8cb11912b8e1be840a95b71d5439c47d9944e287c4fb8aeb14422b6c57887270e561f6412386350ede2b2629183448fb327dc50f8a2115b62bac3ec876e911f22ec45c47d995e21cac5108ac90b5628943ec8399020a0d14126898c8fb325b45788ac913560dbc3c887b50f560e4c5158a2f12522b8c335855b14461d343a088b714521f6412f86d1111e1902578c9f7143e288456d8aeb11ea1dbc5508aed0c2a0ce456b850b0e712bbe3ec87d11046232445c834f0eee18ec3a64aed9542185431a84430a2e2b9c39c4aeb8d862632574cab1116d2b9e196832b002d2b960e080df02692b8e49485551356046c1b7879112da0e6433587ab0f6e1d345178a25116e171c56fc7d910de14da564c36f0f22287c4fb8389070a0e1c49489e112da288456d8ac90e7e1d0c3a28a2f1452288c33285550e9a22e43e888ad15be1a8c35a8a2b15c30bf4368870295bf1e441c48929070a278451089f7143e2b6c564873f145e1d14511855506de0e1c4b68743145219943a688b90fa222243b785970b5628940f58add8b8e17ca56dc72d0e5e1d443a987610ec6129421f8635067a14aa564ca21064e287c4fb8ac915b61854550876e95b7288447a89f70e72142c56b86350a2e1dba56cc1dd08192b5e11e8251002d2b26510832711ea27dc3578ac90c2e188c1a28ad581f22b4e086801695a3141c2a04acf8b6e1dba566c8cf104f22ec4134acb919e21c645d88709593287c4fb8a2d0d820c9c25285090e712b1e465883e958b15545114ac38a0e14f2560c0f30a16149a389c66514511c3e17987130e1e0a2c1178630957f07340248146957b042c1a247e990ae1f3604887cd0fd12aee112827895731ae41268630956f1ae43184ab585a20b3410f82c095672ab445b4ab19196223a557c83f155b232c4114aab800e00441294aa98446187a553c8b9154b22ec4204aa3800602443e288c50fc11f2600187c78f921f1a422c7d710892a862d185b309492a7e2a3811106a12a762d085af0949219e00184910f8e22d44334a9b8b561da2100c6b50ed507ce10081f301492a6610f82bd0943128400b4a9784be1902369c2630da619022e4c11f0b9214da54ac4e10b3617e22e1c5990b8617ca549ca930a9a155c5114a9394be15445124a918a9a156c4984a8f88721492546c9b30a9a26d2545c65d14ed2a26473837511d9) (ReplayFast.packedGroup 6 0x9ce022827284f3011413c45e589ae1792222c4270889112621384488de313643784aa9885a2aa230fc42d0c3d179e26b85e68bc7135c2f1445b8852116a22bc42908ad1bce26c86f288b310a422c406f808201ba62ac2eb18c1314e0208c5297bb010462a4197832e2f725dfc4d7177d2b960218ae499571d0422a864e8fcb1f940484ca98e7e1d6c3c74ca78e4e18d23e2c7c50005329612f828c994719ac53b4ca18e021c2436782ff160d327e15982ca906b211c41a482f919620ba5a6c0c916992d6e30b822c86372d6c1b6430986360c240524c9d84aa0d4a64dc2b1074921963ae83a48fff0acc11647c782de000c3e387fe8923124436d8865118a228a64ccaeb116d325e2c385830f1132560218045122e1cfc1b64c93825a14fa633c9cb18cd3246399872f0d41323e1978c8d8eba0ad41d24c8b81f601740ae4c898d7218da643c75d0d2a1a643c3872b07492f260c283a6914b184c3a08658900f02440f787df1186201a41dc6b9048618da2a2c4d709a6183a29fc53f0e521512406c8c510190f561ea883b01211f9645287e4896b12d428243a98dca2f2462c43a387521cc41d14c7b8b0e16241d34c7198e231ea642c6790dca1c82641c04909053206088835298ff04a42a04027804e18ca63ec6810c6d31ee390872309821a542524c798cba19a45144c778d961dda2c2c5850b0614f21efc3e107be029263ac4d909ae26bc4b88a430f1631ce1d98bea8e271c4c337866312f531c6213842908f51c4e389896c98df237c33788f486170c74185478d87e60fd4052478b8f1a1c943c54c6d89b2134c3904c6b89ca1c22573c06115cd31a6088854098cf23ac0524c65822217042a04c638e8a1ce2630c69d0579317e158822c98bb05e40d047c191861f04001484d916a213262dc11b028922e645c88bb11591f6e45a87da98b31cec372864e98af1cec30d873896930e2c5a44c558186008c0a9806898a7030c011815300d531462618084989f14ac29685070aed31361c8834698973054557840698930ca41a24c478e521492622c5631729310e2db85269883141c2b18526987f168c2ca4c3d8b5a15b42964b4b86d20d9c1768b4a98770d8c1498342987314a439b8344986f1ccc32c4c3586861cdc29447d18f3e13943a687d11171307e08b811315452c161348b04982b046c1a84307862e0c1c0524c0f8ab2307a5c5c55918291fde45d87f695af046c6004aa18e9e29ec3fdcb3d0ec21d3c5278751143629745508b8b122e1cbc396843f0c6a14ac07c8ad68faf1f5c3fd47e18fc2024259ec74f149e286c52e8b8b181e2cf2619c105068130c60858340985f1cbc29281570a5530b60e2818896cb020c167481596ca20523eac7d5102930ae3d181e516bf2d7c3a648139176204a614c731184f091c1c8833e984b09341a24c23897e18d2610c6730c612c461da825f17d62c441474aa5954a204a60fc4e50bf13076098836898370eb40ee8406983304b42a14c17825a0d9a60ac1df182701640a44c118cee18c2607c6c7134130361348364981710fc31a4c0981060b421e3c25b078e0d3a603c72f086a158c2924c0585ce08941604c0380b215745f78bff028930063a6814317ff22fc3fcc88d0ff12a763968615153a1da25fec43d0c652fee55287f697f30ad41674bf797b6092415086310c6612f4013844697eb155c3a64bf38cda13942354bf1825a0da25f7c55d0e992fb6309874108aa19d432a4beb84be0d3a5f4c03b007a0d4a5f3c51b088d2f8e0e0818497132e243b584bb17152f7e2d18be290df232c4374bdd81b22d1e2c4818495db0ca419f483b8fca229441d4ae784920a8256ac43f0a492b264a8894b11ba257c4ac8953168e256c564824715ae24fc28580f90cca2b542d58aa112ae1abc5ee874d0a92155c5ef852895ab254c46e895912962b2456b80f90a1614ac3168be895932d1c4ad895312b2257c4a8894b15aa10e421f894d0cc62e2c5648be90d5e12942848aed17cd2b264ac895315aa23744a5844315ce2b225f4c94b12a2257c4a98959087e2e2c5a3895b0872253433187690f221d342a88aed0a0e2552576c9530a921574293810512312b564a9895912be25444a588dd17d218d4393872d0e66185c5768ad50a552fa65a3895b12a625644af895112961ad435786c112ba1294550865d0a121d4c292854917cf1d343c8876c968f254c4ac895f12a2252c3098b470886094408686350d5e1b042528aa117c714242954b4792b2184c4a9895f12a2252c46e8ae7168e2b5c28580f917c614a429585490b562a844ab87510d5e1ce4317873b0cb625843ca874c97c7254c46e895912962b5c07c850b048e24fc4af84390c5a25343378be30e9a15242ab85270b56255a5f1c95312be2f764a8894b0f222cf25a3c9590c26254c4af895112962f8c5a38bdd0e9a2fa421f8beb0c621abc5f34beb92b2257c339862712ba1e843c98947175a25825f4c9590c26254c4af8951129618d435786c117cf12945508be58ea61db25f0c613087219d43194bdd92b2184c4a9895f12a2252c5ee85ab1542255c357855717be18d25a3c9590c262f8c4a9894b11ba1e445f089570e9a15242ab855b168d2f8e4a9895912be196c319863108721ad44a6866912b92f863c889590c26254c4af87b30b5625745ee874d0cb6)) (q (ReplayFast.packedGroup 6 0x34f6535824d132d33e63a0867519f134ee0ea83b9080d28e651c87b3148934e617a83b7080934de69b89f50f4e27c269bc7ab0f6a2a1269ac6c30edd34ce17d81e7081502e60f480b89a63134426787748173014c17f84eb0171347e2e58d1e99e71c2438184e119e52ebe5d786349a5325c46944d2f8d961942696c24b068d34ae1dd87789a53002c00a80131125349e1dd8cee9a4b0ecc3bb4d238da21dd2690c1110285347e1e787789a3b10dc33a862e95e319843688af09a3700ac1294d19813e02541924d178ea21abc3b7498b8016262a68ac3bb1835344e12a811106d9336e4f28cda9a2319645214cc5801633121e2c3c3078a1f3a687c4310f8621a2686c3bb1721342e34a86ee9a13035c09b4d0783d607744ab4d05935e005400580131169340e1288bfc9a030044004810e99ff093419f4cfd972226ca67dc64f0caa0bbc3784cf988aa184c5f6864f05de1bc41398695043a18c267bc77515972b2c29a4cf5877610144648cee99cb139c26e8ce499e71b3c43a4cf18896119a677c6d10eed33b63e7885508a133ae42d88ac99d3088c39c4cc78016331a673c1c30396165240dc6bd0ee1200604887e510362004155816f074133962e285cb160d338e02981e90291338602c866d052130de61b854699bf0ddc0a4814300a6307a661ccd1198533764c8899d0d76333e0058cce99b70054009800b116133264e58cc899b30cac4614cc999a2332266bcb7311ba335619680f50681334e2708b0680071a44001881b055533463b687710ea21d4c363800a999f004c00a888c999b115432787330a79332e00a8013117533263b687710ea21d4c3638cc7802a004c4e24cc5802a004c44f4bf380b215645f94cc38eda1dc43a887530d8e262e00a898a9983096c12b8c1e997f207429c4453899a1fa42294cbd9972250265dc6330c6212f42234cb9875a261265bc1c101be04e2503c72f0a4d24165038a39120a2a8a65ac4ff0f5a1842659c311072e105a658c745030a04cc0e28540995f0ac44328014991b0cdc6468012995b28ec2ad892c97532ea451d4ca9943e155c51d4c71917615544574c03918a156c45d4bf99522297c2aa893297cf1d7c2ca4ba98a9a28da5acc93d0aba28ba562cb59158a24a25acc5510aba24c2593cabb126615745124abb8ab6155c4944a1b8a7e15043a08458942f185439c4a13866e0cd424f4a11898212f42954a0d845a1c9c1b64a098ebe26a41d34a05865e0fb43ad83a494031cac5ac4125866e142c092817f01c9277e2c4875f13be27f619a83aa93f71cbc29449f78e6e14aa4efc75f093e26a419b83aa8ca7194c39386569353060c24f498b802623724b5c4270a55252e15782b110fe0292493c9e5056a002c4f282b1056a004c45847d18aae1f4247fc66f180523ce3cf8b26802f244400b48c5920e2312461c915118522ee46c88ba916b239c45a48b191da22c246ec8ff140122be48188ae9143243c450489f91ba227a44ec90b1139226e48b889a9127237c449488d91c62232441c8f5110523be3a98bf8919700c45f344a591f6129243dc8f910f520f601b883c8853011c21448c7808a2aea22dc4d508b5115e26a845688b3135422c487f91f621fa229c4cd08a511462668450889f13342274453884a114a228c42508a1113e212844e894b23cc2524015802a1292005c00b0949004e00984a4802f284c00b48c59412005a461ca17002d22ee4938016916b26a400b48b193be005a457ca05002d22865088016913f252c00b489d941a005a44dca1b002d224e4b58016911b262c00b488393ee005a43fc9fd002d21ee4fd8016907b23bc00b449f893e005a214c429002d10ae2158016892b125400b4427884e005a216c42d002d202641e88088fe720f43f947dd907a1f72048c8830121000e4418002909f220c427480f916a203a3f7c8b50fdd215645a885490eb23145d447c5918a1f1242fc8c5113d2176462887e909723144254837918a20da3f6c8c50fd91f4e46187d290a3230c4504847918621420dbc847036d205e423881690b722ec42d4581918e1602418c8c7106102e644680b8903b223443a4805911a217a3efc8b10fbd0b7645882dc804322c401047eb916222ba3f3c8b111251f8e458885c8d27232c44d86928fbf2274349458190f6160216ec81d05b906de40281b681731fac05c40918fce02423e9c7df01211f3e3f1809080431f4c01047cb8f9e0082001c7cb000530fe6368c70983f00ec60f4bf780162fda5dac32f17691246268849096230dc458847d18cd21f425c4c42717112f0e26c8bc298070e0c6014bc58ebe2f12591c42d16450c063d28300953b10b454e4bc18e822f025fcc509187d2f9e2138be6979715c45e54ba58d662fe25bcc32f17491b761958b7884cb00f413244ef89a21b72218c4cb09dd108e21184308db7134436d46df89a21b7a2e8c4cf0ba1173e26785ce8867108c219405b8072016a229c03f08a5114601f8450889f00fc22744ed899613b2278c4cb09e1048e01d8122824300ec09044b589a612d2630c3ed19510b9626c82e496e70cac5b94447884e111a036c04100d901a6020806880d70104035450389a6140a282c4d30a0914062698500826f010c09b4139808604e209ac04302692aee1738aba84ef011413b4275808a09d2377c4d90ddd) (ReplayFast.packedGroup 6 0xf0c17c840a9c33141c2924e1783da102a70ac0fd0681384e30c87389c23168c2934e0f88762f32669c4eb19a5383601984469be3139433687069bdb06fc2f14cc98ea62ec62d1876c95c707ac57148ff8c7e23ae44a881d0a6923a63cc8bb0863b0c7421048238ea21daa369c353104605121eac3d51bda273407c810d13890f566f689d913a6273430b823d11d20f544eb86b50c6a148c3b743d5939a274c11e861713b20f544e384390c6a1b0c4c243d58dea274c30b832b13b2273411e88e919921ce447589210da60f544b38ded01ce11743448c5713b61d0c3a087931346273c08d88fe9993274c11e8617139a27646f685090a3637f431a4b4f969e33243598df0969f1dac3b887511be123ae6f6810513991b4e4ec89d30c2e1b4a1eacded13b2274c4e680f9021a271430b83d50da72ddc4c243d593a6091c4ec8ded139a03e408689c50c2e37a44eb832b184e27043d0810512420e04085894503ba085407389c31392196c3418677138e27542ae83d518021d3408888b711822ac457587d70292015402786d313460e1c5a7873f076633bc4ed46d38da6307a1eac9d913a627341238ded01f204344e2861711d20cac1ea85070e7123a64e587530ea237f46058cc687ab27346f681051242274c34189c70aba19dc4ea865b048e276407c810d138a185c6f489d70216251407388eb11d227244e7844d1c16268c08d837b0a7221dc43987d7105a1f9c0a18c150c7e1b4c0ee81db039e1b441ea4e0b86560e1c5824df19396168c6f84e0983be050a6f6cded1399381e5758b909c0b1ad43b58b890e5a18ba701c4bb0c6d2abe5f58aaf0815380640e88949bff0df417e8ce09bfb272c35786c1198d378e1a18c35065a0cac6f14dfb8c2619526fcc1110b82286a6f6c9d31bda27626fbc7370a4d37d659e8d709be7155c6154ded9bda272c47583451bca0cb419586af0d822714663844317bd37c62d98cc69bdf091c6264ded849a26126f5c52b0c5a1dba6f4c68116e1379e2b885289bcb0d1439a832d065618d46f1c443084d13d6556834e898f13d42634ddf85ce377a64dc3351935378619b8179074d377e11282bc98131e746044ddd847e2bb23f4c6410c7e09743f44c658ff2222c0a18c650be51fa63f4844e9bb7097c5f586451bb31f9c4144dd78a4a37562938dd3806211226e8c0e10271373e4fd84bb140d013602680eb02913736193838906d1372e1988333084d045608c811515453726415881d0a6d371e0828c489b8b10e46e086329b87175c5614dc18e6614a26dfc7751b7b2b1c3804dbb8b8e1dd26dcc319084136de17782729b6b09346444db38c2e2ae258acb150be136c61a08347065a0cac1268daf84a222326cfc95b020e367a6d6c943020e22d26d5c1310a1e2d826d4c0f50689369e193834299d7132c2668d4919d611aa56cc2fd15b136961e58da397d62b346774da18a220cb439c4d9f92b603d445048858c262ae218bc41b08420c5c5c241a9835206cc2f945cf8242173c3f988849147206445186da9b3b041c07a88dc9aaf28ac5328bed14f9202e08b8d568f831f044054d9b8dc61d5c3c24d9991b62524583434d869a0a3a6cbc8190fc136561e5877687430f2c1d04d9386060a3a6c8c345065a0cac00b4d8f85f6079c2064d8d80b211a26c5c55d1441362636787769b0f132c26785f09b0b0cb445a4be997d223926c1c4cb09a21c026c0c6130cea18c26bfca3d141624245834d7d860225ca6bdc50d0e7135e6126896286030c0452d481f903e0c0a6bbc7c10522202e40582309aeb185c31a4d738cfe111a6b2c07d006935661488217051d355e1e483509987292c00a800b0026230a180c92f0602330a66bc5c10ef1330e5198cc313250c06180866f0cca19ac52a8a2114ae296435a86131a3a345c3b78753131530260f58406860327341808a5d0706355c3b787510ea6262c6ac8a5917761ed42ad89e70e9a0eec0f588c1108a3454205899312a60bcc0418c09034e092c19e8cd69ab329744c9876f0ea21d4c4c587310e5a35644f38a55049a18d419f84bf08260b426acc6f513160e0c4e683ff07760bf46ac8953075a077467a8b3714ae157452a8d1d144135664c58a330106069c0d180f5020e062446e809f012a0c946ac4d5794aa1b0c4c9498b9466262a180c383146228cc47e874f0f561ea43d389e714a6296417e855b1aca07ac6ab874d075a2cdc45f88bd13260ecc1da83b711161fac4d8876f0e7e1a8c36386b306021c2438187e109c21b2c42e878f0b8217cc2ce857b1315332e3a98751125a002c6654d718d6a1da26b7ccdb0d7627c26b6c05303b6052266eccdd1ad71af43638d669ad31ad43608d67948e00540058013002d351e6b386bd1a8d359e4ce86b513313596335838305fa358e0f58b5e9ac30bf44c34d5f864e0e1419f4d5d80a6079c0a44ccb925a1d443a98cca99e71c2467984eb0fc1356e1d681e5080d356611c8c090029006e145801b051d355e1bf83b903b22cda6aac059051900e601d8039028d354e19683449aa30c9c1c283409a9f0d141a38327073135363d587b714e52c7e58f89f49a97352c54287b314e5352e3d487a714dd352626584d10e0d351e3618a76966f19ac17e8b370e993516215842d0e71350e26584cf0bed350652687ab13c534fe3db87b514dd))) (q (q (ReplayFast.packedGroup 6 0x2ed63588f0e93fb046c77342ed8562003c0048b9b066a020c03c801507b62e8430e89fd0eba070c5da83fb05da0bc416386a09e271b1c35980149e2308e455e4f0f8d8a005267eccfd13693c363b584c10ed93c2e0d081a5017a021a784c3cb069d34162d185b31a093c1e36187530edd2e6e0be875f14262e6a782c7911e071e4c780cb3d0ed933863c884151af920563358bef102a338277fcc99172136b61a3833f065636b277ec44313ed12de39084b70e353bee1268abc9df305f40d14ef7847a0d126c2c32b1b090f661ec82b907493bd61c189649de71cb43c44d738c6a18c425d8d7293fb1d744fe4ef18d5218c2777c75f02fa0e9a432c69910c93bb6355876a98ff143c63f4eeb821614aa3f8c7e50fe2048a774ca7b078226da773c059028d3b961bf8bf49dc73a7c1b2822d05d20fe2770c6b70d52330a62fc3350c3608cc62f4e958a4e3a547494d2f84aa34ba356c6bf0d5a330a76fc2b50d5a1b843504be782fa2f9a76ecbb3087215c46e04edb967a168c3b44ed9872e018c0ae4d99801e366259bc7a1166d2f1e3a28bc6941300345044af78a0e2bda752c75b0eae1d646634e33808a011c3294d8389aa13643294ca19b063282349c4cb0d2533ce3cc8cf299cb133c6724e2d89a238ca669c4cb19a52a8e01e8aa2822b00ec08a4aaf86e22aba030c24900c1195e39d86569c17002471648638f4e218a6ccc0111c152cde1bf8b36995f253c6cc430184f60c025fbc335195d2d2e7488b4a95cf2b9c5fb4bc78ad62f1a734c6771cd12c160078b049d131a0c7444e1b8f36386a1d4c73b075134ce1be8d329b1f0df46c74d5d86fa3572506c3311419327e3588c9e94131d7c5044c198e8a3062610c613184136a61968da89a3b184c68e4d0d8f3a3432693c79b1a4d114e01f8452983b1d1460e4e4d8e8a3a92724c6791c91367635a8e4c9ad7042c6ce4d698d6635aa6a6c6af1ad12c7e6a68b1e9daf1ed440d4ccf9322333a663c9cb198d049607981249cc31d747304c598652316222dc04708b511660238458993f08ec64f4ed58e4a1c9c17482f10d411bfe527800b0dfd3b4e33082fd05153b460808ecf848a0d0a09cce4f02713b36061806c9d970ad41d54ec9818e01a2763c4390a513b16359876a9c13046c2a78e089d8713942334bfb97f6050a37fca4f002a004c44d46938dfe1a4a56cc37d15b139f61ec83ab043e0af2504c183066e004400384a3141239f41d54ec190de14e275fc7270c613af63aa83a7168e1dba030c683087a018428286369d7709bc3a18dfa9d731b0c1684eb787ae0cbc1b24eb58b2e17c26decdbd0ef511d62a384750a812b9e3418ae69d6710e45e7c683179d2ebe2218635175e18542d185b3001537ee33b8dfa9d631abc3b54457808e115a757c0c500d60a82756c32f04da0fa41b24eab8b8e388a47fc7370a79197e32f86d111fd38c600480231c6200c4152863305c2184c13c4b0580222c12754c4490a553a9e43785349d4b143c098854689cf139c0f685f89d47139c2fb4ea189ce11b274fc369038e0d9274ec031088d3a6e5df85469d3325640838e849d2f08d4122842a9d2b16d42d2800a9d2714a429384bb08913a46021804506d1380670085389d1f1a6c39c4b0586622c12606c33118190186030843d08fd070606f81c08f0309bc328836506d2071c3c04e8d87861b643bb4b6f825e2dba745c2490549141625b85049d13091c5aa4e87846a091444d4b4586562d12742c89d01ea2562741c75519892dc61238b709d030f2c6774e7f8a4e149407c84269cfb0ba415e4e7b8d320af273ccacd172139de196889a9ceb0cb44584e7389b2135c3c2469399a61bec3494e718f3a2e425c4c6b517121dac39686349cdf07ac1be8e628383070409b4af78ac22bda736c16100460592735c3310851031614e80c5054130761998c1c9cd3184c124823708521952662c329074d0dae4a88cc486c70dac1b148ff889a152c2e388fe9ccf1e7c3c98a7299eb1e6c67a4e6584e61d0c13a4e6380b215640a44e618eaa1d7c66142ed85d20bb41164d7b8eb21cf46bd4c23898a308a5a1c23d16852cc619683931661397e1c1825f1c75397621d8c389cb716642e285f29cb313942f84e578e5e14aa72ac12d0e8a15945794b57872e0c445ab4e538b3217142f84b678ade2bda431c74f1c861cec5b3830f07ca218a5a7cb4f13092dae1c78b6a9ca307242f14e4f82ce06ec0b1480f901e1f3a726c67316f5221633988849c9716e435d876e9c931b8430c8caa9c8f0c7c1c8829c9c8b1b8430c865085270a4c23f4c858ac62b0a431cc851c86218a00ec01d0865390e372873b0f0a072c3c340ad816202b42fb4e418ae615b46be417782ee1652551c25b04ae2a8a71fc1c9026938f65568ab106a6190c088844b0a8538ee08d8553089a14e471cc877105a0d4a62cc32b065a271232bc6e50752316432b861b05da09ca589c779162617ca57ec10b15f90dde0738148869b0ddc3eb8817069a051a71bc6130c2e09e271ac7290a5138ce36a86cf160d38c6011802f054138be272865f11d138b6120807d05a20b2434c82c08f031e0417883f89c57141c5474e29820a09346f14e2786621d0c138836c9c4b1dbc39686309c4713942fb4e218a8614f40e48e1f81ae04d270ec23f067d3836706862e9c37) (ReplayFast.packedGroup 6 0x28ca67ac1cd09a6135c4fe860a97bb18a413d84d509a6135c2a48dff146e154450f8a330b56182c51f84390a5a2f7423e48f3949607b44d7862906fe0c8c17e84d50936127426984d70926272c47985491e6e24b46ff8a370aa2287c51985ab0c1618240ff87a906d6293c51f83ad19ea10e4521867508f537fe26a84d7192523ce4e58a4b03da26bc314837f06461e8417e866b04f6126c24e84d309ae124c3a68b37118207344228817080a0eb41b583270b62182c7208a1f18ea24b41808dff045e2af2314c37f06461e8417e866b093612742498a3b1e7e1d34460884511e618a420581e51a230dac63ac0fd1ec118a61ff83230dea126c24e8493076618a45d4c4d709b22ea2479c3230f420dfc3358f3f0e9a23044228a3b05fa135c26c892d15c60ecc4798ba98e9e1cfc3c748f386461e8417e8f3f06fe19ac51d892d0e9a23044228ae307660ffc37a849b093a124c314ca4f0f7a0eec6638755065e0ebe1d383a50eaa02843b6876b1eba065c1618c4883db0dfc19187a105fa0ffc525866b0dea07b452783c1075e28ec3de8629155a209c41f88b7119e102c3a685ed0ef118a61e08a3314760dfc191849b093a124c314836b03ca2cdc2a48ca9175232b451f88398872141c08285288c532bec7a9834e875f0f041a4837f06461e8417e83ff04f6134c26b83af116e23045588845102e084c2058a43039a28cc2d5860b0ade15b42b0892d0732287c3148a371a220cfa314c37f06460bf4335827b0dea08bc14582551ea6360c3b786290d150ebe1e0837f06461e8417e866b09a6135c3a68549146616ac30581cd081620fc5568aeb06a23d243bc8531146d07b61bf83230f42292c33584d309ae07b455688b70e9a152451983af0f523d021d7cba90e7a3d920f6ca4b06920dfc19182fd0cd6126c050849d092631d451d81ed1e5a0ed4395873b0e7a331c5218a3704be23cc5cc83531182046c40b892d051608bc1a280fd01e206120f6ca4b069231d451d874f06fe0c8c3d082fd07fe19ac47b84c90146028426b84d917d60d441a78f491486096c51b8ba90e76047c59b874d0f1e07940f688c107ee1f94422839b10720ebc2024c758e9e0dfc13d87a91e4231d258bcb1719dd3d3e11e82511e73142c2154e73832e3d626f2c101068d3446395827b09aa028c26c8735064e0cac4d782731cbe34426d3c22504e5291e7a48c15146d13d6703883e864728cc51f84f513ca0c8c1b7838106fe0dd44968971135e04141238da6864728fc5258a331e720c8c3b78a47049a2642523c8fb1bca043407c85231aea21fa191ca3f1496291c396832318db091c6f443238e5a13d451f8a4b1e72291c051809909a613644b88c6d0e3a2ddc1914c6d947e292c3fd84f513ca1d544e583bb0f2e291c32d867f0ce6287c5218c6d0f6628ec77288b7118222fc5568aeb108a222c5f589af1ce62642636ca3f148e19fc50f865b09ea27945258a331e72126c24e84d30926136438f877105e616ac2db8a3b06d60eb46f944f5947e292c5198f39148e134c26c87b51e9e1c643b58c6d0ee2293c32d867f0e621d544b885ab1952272c51d87951ed20dbc1c2874d135e22dc1e58f5309e93da65698b43067e094443f4f67864e0e241a14f6589aa135c2a48ba9158628ca796c4d7092613647964f63824e0da27b0c32707120d027afc25d051d305e3a28c169eaf0ed46ad4e73948e292c7398a4f1476135426b83271eae3d7c4e58d0d077628dc7268f45067e0dbc1c48c09125939ce39f8e729ebf0c9c5258a3b0f460ffc79c84d50936028c0508099093a135c2498f57139634341d683bb146e0dac7268f45067e0d1455e8389070e24b4108897115c635f4179819d15693d5e51d87a31e72291c47d84d50142026426b87550ed61dbc38b85971eae3d7c65685f30b8e28dc7268f4518920b2c168802912953d7e193849b09260e241a08e15020a16f27abc3270936127424981eb03ca24b47ab836a9ebb0ca405180a1093a0e941d382bd032e087c1a24f3f9e7e32b27adc4d509ae158479a4f59849a31227abc3891c293d560f687cc8483090401482d09ea71c9439684d509b2095412f8d109ea3135426c872d0e4a19627a7cf3917593d3678489ca9e97135426b87410aca2b0a7a4c4d509ae13645f5834f06a2290c12a8111186d3d1e0858d509e8b08e4125887e9e6f135426b85490aaa3cda79fc4d509ae152479f4f438c1227f62d58a328c1b16ac26984d70c1218342b0856f0a92073451b89fd12593d062d586089e7f324c5d445458412151279ec02f10fd3cee13a836c9e73291c4c886b9147d3cde51b8a331e6b1d145614f338652028c05083ab07461d6c1fd83871bb93cc60828de29e5f0e042024f2d87660ed4752878e9c8f1a041238e469e571e2c5274f29887211ea739c74f0f4e39ca793c387067d3c963b983fa98db1a0418f8c6c9e470ca41a280f9021a21fa790c73b1ce530de3a08c369e3f16e42d3801484071edc10185b10c193c763d5878a9e373c5c4f24f198f5639ca78bc39116893ab62838a5a9d3f3a7c75680a49e2b0dd44b24bf7994625f25cdc3090d7e0b32176c2391e2a003c0048b9b05620bb41678f1314b50bb600780091736020c1768bf698bf09ac62f4f15866a3c42787c75515f5302e11d86c518153b9e4bb82fd14dd)) (q (ReplayFast.packedGroup 6 0x3caa0fec3230f42292c5b1840903fa26ba1b2c9910382028411f8c491e46065c1588f3285270c8c32e8a43052628fa14ec3230dea135426b853f0a0e15842a3873d0f7902c6058870683fb0ecc1dd8ba9149d018645b8aad149601841d981fd149e1d3c1f18f19135e1cf451b8265186e24b2132c37b1829089e019844882ab070404c829b053a008c23c815500d5080e0e08f1709aa135c7268d511e7a357a0fec3230f2601841d988b715d607f44d78cef14861d0c4a58a3e83fb0284030877301460d241fe832903f90186030872b03fb0d940e041d59c3a2642070cd210a7d018645e87eb09aa028c24e84d70926136413282270a8a272c0ea8e61149e018407081fd074e0e8c39a8737066a19642a382bd14860ebc51b41fd83820e5c2498e610936028410183a5066a0cdc0c2887f03fa322a101c3230f26292c45f888b0382028c24e8203146e18a46c1867d0992287c15e855119662d5c0e68eab147518a61ff81c1014612745218629075f0c8c3688793116e2bac52581c116ae36ec51d420387fe070426a849b0146028424e84d70a8e143c0c28f1b03fa32cc15e40e183820e5c52584931cc20ffc24d80a30142127426984d701c232dc06f8185040607f451d8cb3082e0bcc1d783a50c533c6c15e43af86461e4c26a84d709b21cd439b86590a7a290c2b5865d0da2287c272870681c3124c73081c109aa028c050849d09ae0e9c1d18737066a374429e82bd029e32ca030c5451396124c730826501420184572813501c20e9a030c8b704ca15144e581d5149e0184496886f0c5228dc2aa83af101e28ea1d7c5451496272c2498e610f6e0ca41d7462989aa135c2a385071465018649689af07fe0c8c37a81c109aa026426b811b146e27f429f854713f2143c2b38f1b10fe018451f4545844e09944d788b715d62ab4525832309aa135c26c8545186e24b41bd8c1506a228dc08885470c521cbc521878f149e1e4c6774c37986e0702113c265116e2ab40e08227186f0e5c78b8b3110fe291e1228de4844f09544d7892d06f6291c4e58227146e2f7608d8352844f070426a84d709b2089c4fe8ae513f2151c33e87331955291e5258545069d27f626a80a109ae124c73083a70e6e0cdc09a854693f3292c26a849b0142134c26b8ae50a7e151c2878507030a080c2bc422784aa26bc26a80a30142135c26c8279118e004411381350a8e1cbc3c783a51e9a293a1b2cc27147d09961918a4b1752293c0e0838b13f2290c368865d116e2ac413281c107160c9c1b249f98382135426c826f06ca1cd432c494b8382135426c894a92e315bc798494b8c2619dc32748f78382135426986831e511b5647d81c1048e1b5426a80a109ae14fc70f8de28dab15947984293838219dc6c184d509a610e41498be0838307044b8460d80d60a6a1b3c44d0a6907b6083807d0349075624e849b0926331c26b84d91d4a0f743c741c1864619ac24d849d0926292c0e089e503aa26bc1bc81ed06ce28ec3cf874d116e2ab43068cc70eaa1b5447b8a47125923de194849b014212741c98b311c2a2bb40c28f4511e739f41d3480f8b8e14da36ac49d0936124c3068cc70652292c3aa83b3074e028451f89910eaa39cc69a462989aa135c26c8c368c1b292c0e089e503da07544d78379064619ac1b38a3b0f3e1d3445b8aeb155a15145f5834f1e92290c51b8b91149e1eac7a98f208a8b135c26c83b307963c7452743679466292c0e089e50f6e07b40ea89af06f20c8c33584d309ae16ac3048f050ada1d3450f88c10fae18320f6c4d309ae15240f68a3b0f6e3d0a0f6c5e91eca32b4519872b03230e4c619418f8322063c2f941d5838227940ea873103da07044f2838503aa07044f2836714863d441388d5f1aa200bc43f8ad314650d9e1918a4b03aa1d3c5278793125a0e0c3358f370e9a22dc5758ab10e4a1cc43688cef07660d94132c2550c8107560e089e5064619ac13d80a30142075439f87450e86293c521879304ca24b41c18f370e9a22dc1c28d5f1aa22bac6848cef07660d8c10e8e6484cb1cac0e089e503db0e3451f8f691465075624d849d092607544968d1103aa24b452581c113ca0c8c37a849b093a124c0c581ed1abe2cc47b08f45005e041443f85bd047a1b243b741ed8382279452587b71bfe15120eaca4b0382279478c8a4f06461e4c0ea89cb0cd6126c24e849307063cdc3a688b7118222fc57587d711160c9c1c28d5101ce07b41b58d6d04ca28ec3db89fd0ed9099619189f911ee347c0ef8e5b02862a540888e2d1a4a0d9a0f6c1c113ca3d1c51941d58382279452583d70eaa0cbc1d283a711f6028c0508099093a357c6a8821f01b200bc4a582bc8383292c0f689af03aa0c8c33582fd0f4218a41d9849d0936124c5d48a4f0776331c132813b06fe3cdc3a688bd0fd628cc3aa832f074a0e9c5d48a4f0646028c24e85ab1eb61dbc0e086a30e061b445218e27057a0b0c79144c989aa136411582250cb109964968a3303cf04147b041d5949607b44d7862906fe0c8c3d082fd0936127426984d709261364479875518c2293c5ee892d1e6e2cdc0e681d503ce07741b585b10c1628cc191866b135e3cdc3a688bd0fd6230440b88f7099215b43b78a1f0d460164381828f1ab21b4436a880f04c92f76314832317ba2cdc67a8dff8ade) (ReplayFast.packedGroup 6 0x3d0c7a04f51916e2bac7384f4d807600fc29d4f4b8e9a199452b4f498d6a19fc3184f458d8635d27a1c36d044a0e927a0c36d074a0b9c13a4f3f847a09444584f3d822214da79bc0f1020222c2799c24b11893cc63d1854906fe1d3452d866f0ae228b2796c3431e0729e411e82511185365e6cb82aa9d47078c751414f829e3c0a57bc6f515ed33b62668cec9e57255468689449e533ca47914f219e4234d21e2c7cf078a0bd42054f219e423c6625d8f189e53168c2d985131dca1ce4252800b002a004c2164f239e461db2617caa70e9901fe2db80ff034e1d443a9807f185e2ed425f84489e471dbc35e87bc80ff1d4c3a8800b0b7201fc0d34f219b3a3c7e3de8b2c9e3b367435787bd0ed53c6e0ec85f29e33367435a844700663082036c095037a0574012806c9e271d543b54e598f323962464cd5b11923432782c50917cd11160d380350b721112781c15903f61362772c7511c25372630d8dc8972b042c5ca4eaf81f204346a24eab82f20392752c5b31c57002c00a8e2a9d3f1d5c3ac80149d2b1e845414e7d8d6218d2739c66f1dc92f362218bcc9cd71d642ee878e8b7712ec2dd4e658886093c31a4e61840a07d40524e418d8e332a6b2c0fb1ac92dd61218b749c7f15945cb4e2b802622ea702c00b0026005444e4dff932e1acc62b4df18e320336066871a9ba71b0c31a4dd18eb22ed26e4c2710ca9360e50b8bb49adf0bf46f846a780ba39b40b186a7005e0a6a375c6eb0c3219626acc6c70579349635786349a431d5c50b44718a4e11c42954d118f4e1db2684c5b318ad33466688a7699eb0fb4197836c99a319a45134cb382aa0702656c61308722ecc5ef86af0d823192655c5b31953168c37f4c8d8a1e1ce2645c3331cd531960058013002a22ba62bc013001600544624c378cde289a5dac443087e2ebe2528ba9802600542134ba18026005400588a0973716cc3608b68875f10e430986751b3a2ecc5328d4d0a0e168c1d74b8f8b2e31925c4c7ab15f52e1630b873896ff0cbc5c74b5789f22d5a5b1c5670b5638aa5abc6e50cf21c6254ec2fd15392d363ad8b4b865e1ce257bc9f10d5635ba573c66f0cd628aa55bc7a71ae12a763358b5e949f010c02385429497010c022836294872cf457d4a3f94a616c44a94a3b8b4e262a51bc1b1028d28ce30982430c6509ce10e8272943f07ac3d2840c93fb1b9432849f98b66336a4f2c51d0c6e18bc11187350c2a004c252800b1a890ea61d486e506aa194a28bc7330a2e18d24e5ce3f0a7926be1218613156d264628383ae80c3018478f497180c23a7a4a8c0611735252e0308e9486170184185492d80c2381247dc0611e2523de0308bb485db0184176487f80c22eba431c0611711203e0308862862f018418b400b80c2002a009c06100251e360308cd08dab0184646430780c20c1a00ac06100290f7e03083de8d4f01845a646a580c21e32314c061174115160308b848613018418444d980c22d2a187c061061d135e0308a9c89ab01845bf43db80c20f6a052c061014907ce03081f289a7184c35c8bb289931d6c19a8c568957067c0d38589031112760308c7b0026002c2528d44891719dc245449b8a4a00c429344938a4a149c5b68dd28917184c7348ae71d5d11e63098d1719f50a8e06380cd0545102630c875d1dbd0ebe2b18a8e872f00b4611844686d7030c03443658946168c0e043239a8e267c35c8a82853b10e42964293932634d452a420394c21b0c4ca41d58be612ac2fb41c194b6257c2da85a5198505562db85a30b660daa0a5cd470edd028e352848b0d4d018651980a300c2287c2b6829280c3292c05181d50f6e16ac19184d309ae19a403085490aba1544305892d146e0a740a58af680c3292c05181d50f6e27943c88061038223ec3a6836f070228fc496824712e1028e1918a3b0f3e080c49680a302aa287a051c0a30525080e0518203052723dc51f42038646080c51b8f4b1486197426a8e55014628ec3cf806119521d341b786d5147d080e051832314761e7c03081c111f6153451f88f7143e19a43a6836f048e3cc2051c32314761e7c03081c10a92028c4968571143e19a451f874d06de30dc123810513ca0d0c1ba83ae81470c8c51d879f00c2028c51b8563143e19a45f7838106f6279410189ae814704ec2a4832314761e7c03081c10a5e15dc51f82930e9a0e041bd80a283ab292c19184d309ae16ac304856f0ada24b450f8f0302ab0c8c334806103822fbc1c0837b147e028e4f289af01430c9c61340998b8e3722030c8c1108a22dc55681c10646134c26b806113ca1e8404c81d5135e0dd41b289cb076a0d3c12a8991047e028417980a312a20eb460d8d5b080e24b451d81cd072a182c0aa83468147070411f80a31b52382c43f832b1e2228ca050c1c106462304422806113ca02640ea89af06ca272c4c8823f076a0dd43d0849b014207f420583ad039a25446d481890342042c51943659496124c73089911a6a28fa0eac1c1070e0c9c0ea41fd86ea0ed4202409980c223044228a33149627942db85ab12a228ec0f2839706ca25440e080a30132127424989cb075a07f41798991047e2ad4165808500120b021cbca4b0b6e25444f285ab14760c8c3d081c10ece0d944e58991072e356c1b783751c3a0ebe19389ae872f135c26c83b30776)))) (q (q (q (ReplayFast.packedGroup 6 0x39cc3a088b7117e26e4575888b1d1a17cc67285f89efb141c5e6879d118221146ad810518b2149c2948c250b46266c5da87411dc9335e2d18bb498d32e5c564895b020a22dc3a08f7d155a2bac66b8c688353096c0d4443d887a18da7cfc6d11f253e0e71687769eff070c0c24f55820234b2566cf09159a1de27a8c33702f23b2c0094f4b8eaa34d42d385b900fa093c5d2800a83b307644f34b8184be199432045ed84be3c220ecc1d912e5111611c8b8083b3296c2228faf1eba3b7c3ca81d90bda29520ecca3111fa0f040ec45ed8782079429785ed11fe28842ab8fb0888b254c4b98f5d1dbe11147d783c10f2a23f451881d994a22e442a685c70782235446988cf108a20b440e888f1e9639cc3a686390a6a0d3c228825b0502215c0ec840a810f02540434445888a25ca7a4c72b18d13c7e29f827f02523e7a222cfaf14b61e542978f5d1dbe17b42228a548bdb28c447e83c114ae097c3328e9b1e3e39cc1a78829155a209c3f3883f119e190c3bc844f0b9617b442a840b05f60f12222c0fd11fe11144c94c698e6e31a41a84f318036016a6d7c23d1b5d3ca612583449e3b08f412888a09acb017c6b248ff88aa1d0433a861319f236dc7a4427f8e5623fa01acf5d0a923d542b88035136a25dc4f58a2507820dc43cb866f0e9a22dc7d1810514e2265c536827f14d534262d18d0884ff3ea4361824d0c26147431a40359eaa15942b885491eba1e5401a89a512d227a44f08edf0cde1d3445b8e07079627044f983290eaa27b47a1851d0a26168c2d98cdb1e3a1d1c50b40359eaa1e542b88565006a15247ae8fb503ca09fc4b2897512fe0f042e3810516263ca44bc427f9eba00d47aa85650ae21e547da85491efe09fc7988a6684ff3d742a48f550aca15c401a87951f6a3dfc1e08edf03ca041413f8a230b8e2c4c5138f298b2e3ea213fc3c10f2a3d441e081e50f2a152459b8e7314ca3e944608a63108a356c4e789950eaa0ca47918f290b4616cc393827e9eff3b7c0f28795136626ac2e3866f1ce63e0c45f89a3111617cc2cb8f7f13793ed64a1893f12aa25341e08f519ea239ca7aacf5514a5078617d81e108153ece33a861316ed3d564f38fb312e507660ec8f549f6700d47d783c11eba3b7c3ce854912a629540f28f1f1f632cdc52c888513253ebe7ae89b0806b00d47d78a70806b00d47d789f2806b00d47ae8faf12fe1e544de8fb11e630f0477f8f309f6315945334faf806a03fc03f8fab8b6e30c41a38fa90e620cac4fb80331e46094a7d4cf431a2e3e9e3978753176a14aa03fc5b701fe15c40ac807f0ede069c57d8f43098a1ef43558f9d17be14ac0098015094a002c2154f9d805a11227bfc7551e46260a76fc37f06f226922f7c329068100d601a80fd19aa0d041a3832b1f56237213fcedf18c906a627381a908a611a4233827f081617bc3bc4f1f9f4e295a01ac03514a536de32a864f043a36da2ddcb77132d15d64cb8f5913a1111661287311e3d056e1948ada82af1aac69441518d863c4a059c0b31efd00d601a852f0aea056c0ab8a551f3a0cb419589931aca237201ac1510b760ce4195832d02b605640ab8fa914a223742b58993006a01f42224fa986720cac196873502b605640ab8fa90ad619d45fe88ae9f530cac196873111ba264c78f80348b773ea452a403580fa069c0cf80350b1216ea7d5c24b13253ea60ab8f9d984a264a0a8c9e71eba05444b98f9d1dd23ea27cecf5d0a920dbc0a881571f393ea61b785491f513e767ce89731f531e747a88f4a82a3295c0a88a210ad6294274dc3c11f4905460a881570a9211742ba845913ce3d741b78fab1eba3a6c4b94f9f868a3aae128823d11253a6e3ce836f0cce3a6c7d487250e560ecc1e08fad1d560e941a2821f04a222d274dc6670f3a0dbc74d83291f3e3eb61e083bb13453e7e3a688b715d61e747d28f9e9e7f3cfc1a24fab9dd225cc333879d1f531d347d289b09f4f3d2c7d2c8b71f472ab45f54fa1916e1d3274dcc25068a094411e888d0a1e3a6c0724eab8a1e3aaa7cfcf9f184a260a7cfc73719ae151a7cec3c107763e6e4d18f5913053e6674980330a51359621e824f1ac93e5e193838f1e723e3c7ca4f3980ce01740208105068608d41238f391d251f8e3f188bc9f2b04140b183431da2010c11a8e97084e14a27c9cab10c813e46123833e9f1f03c4093816296572cac081842896d709bc3a186771cd22daa7c6c06708721a0c2404c438082058a27ec0ff1885120e27e848293f3168c4fc4f21854e08b2056c0ad051d3c7e7908f1e9f1704144b94cad8cea32b27bec5071dca3df42934b5d84a208f421c8b5d11613e264f889ed173e3e127c3c4390cfe11ea26cc745025a058c0b080c309b13e1633f8edc9f071e742a68d0d193332643a64f818e9a2b7c45b4f7f816e17da7bec15512a53dee2cb8f429e830cbc7a04f798e6e322c60c4217842e190a7bbc235048a23127bac235048a091c44e4f73846a091446e4f71846a09144574f6f8776274a7b6c101068503ee02e80fb03f605740f880a4959711345654f6b889a11a24b5c42b12d507ee03181fb02b93da65b989969ebb0e247ae8f609e572b2464c8f2a9ecb0d047aec0f10202041446e8b7313253d6e35c8f5386120b42212c4251406171c29a4f438ede1db435a87bc9e83) (ReplayFast.packedGroup 6 0x1b5435982b507f6025c1718c51059901fe08285b714863eac3de807f02ce281c3b78e4b0d561bfa527c0ff14b9269e0818b228c57097c769405780ae2a8a07fc0ff006a39641ca81050c56265a493caeb19dd19267bb834689fb22dc5758d2689eb0cb40788342878b2ccc462427f8c2a349207fc03501fe0e546fc41678a1238420abc6770c65053635982b5174a0b2c189808481ff396401a80ff020a0e541a38ad3168a091446140ff9cb200d47ae89a702ae0dd472c8105006a0e544d38f5d09fa055c1e0879d01fe019c58e81670222073457f840681ff39640828035072a17bc4d3814d1eba13f40ab80ff1e561e741e081e5080e2104447883f15d62ab422b8a930e9a13d432d8a230eee0d3c33186cb04aa194c531414d872a04142838b970a52149c2d183c5124e2a3457b872b065609fc2a08a4f084e05341228e0f1c9e0a6c22c864905492bde1ca8f391f292a360068b3a924f06fc2f243c5872a04140b381610082017479c81290789055e1ca879d15ee3eb40ab89b3151a33f42e38e9b11a6019c58e881d1e79055e1ca850702ae019c58e8e0f025236147ca4157820a141c293859715ee0e540ab81e51f5a239c3ce89ab0aae2c4c2e08b3b124e0d1a27ec105072a0d1c1a0823f0e6e0ca427e8cbc934f39643ce80351eba15242b285711d360f045b889a7196e0dd427ac1e509e932de4d380351cb20eb408283951eca0d1c1228c58934f3d7401a8e590a9215942b88e9b134e0dd408283950bde3caa4d3c0351cb215c407fc5b701fe0e544d38cb7068e0d046d187bc89eb0f043ce84f5080d32de57d8731196d368e122873113ee392c2244b718a92288c1ba83951b4625540f28ed1080e2104447874d0cb619a43318a6114ca2dc45314ed192aa3d941d68329139d3a6e3ce89b313560e5457b85c702ae268c0f28d0d11a62b2c44589b91c4626ec4db867b8cf62dc26eacdd51c3139e630b8b549c9f059c72780c9041d39c611f89949cb3385401a4b718c262dc23bdc6d10ef5385e2e58f1a9c2b0e545a28b3311ba3dcc6f24df9968a2ccc52388b09b5b09141a34da3872a03f466a8f71068d32de1ca8e14995b0e547c84c6989a2133c3bd4b3b872a03c4287812902c6019c50d4af7872a0ca45a283411da203c445a41579286055c66a8927846a091445a4157928633546d6403582ae00d4538462b8dba0d1c5698f32806b249c0ab8105006a18ac536899715ee34243a886b30ed61ef44428a6a95ef281c791462b82ae27ac3cb8927020a25dc7ae89b506e20f0401a86390cca25d45378beb14d62ab441386b5116e233c7c2874d0ef2116454985c104fe18aa4bac3710782368a493c15714a518ae61289968a973e641a342b98a960d9a0ecc5c70a9639620abc15713e625d47ae815712d23b7c3ca88ed134a076401a8af713d215340828b3b116e381c1d983cb13821d541948e83068a0e9465b821f18d2149c29485a30b6600cc66d89270d3a0ae434f82531b4e056c21c862b0e8e115c3294c698a12142c2158185004a06e40af4b3b8e9a19bc3358f8913c12bde0ec815712d23d744d280350a0e041429385290b4616cc66d875118d20ecc1e589c106520d141d2803315ee0ad459d4c698a0e04142948f5d1dbe1e5447689a513da10e44f085570cde1d3445b8aad15d60d445aecdf90ef12bde19481050a0e23b45ae8f3f024a04a42f28a1a92eb055c0ec803513e613f439785090b6e2bec3b78af70f7923961d28f7f0755232666788a99a2e26622e4c4bd0d910f1619584268353186c19a8ada82af3d740d4815712fe3b7c3ce89bd0782244c2e48a6682af06a43ce81d9006a23941e083c512ea0dd42e3854d02ae24fc0f286db12ce1d545898f7b12f1055e27e85b70e5e14243b6876f0f7a1aec0ab46db8f3a2322248ccd30db6124445484e30f990f167ae8edf11ca0f040d4879d03b20f1453089090b93171c2a68b9111aa234c4678845105a2074447834f17d6172429a8e730e9a096c67682811c2d0f167ae8edf07821e7408289a718d20f1473c83d51ab620fc4208aeb111e39c47398a63195a288a73cc79d134e31a40f287551eb23d0c2cb89950b8e153458943c587821e745f58e79078931a65648eff12a9269e2db8fa891cb06a40ec8f5d12ca26cc5468105136e23946868f9a91cb26dc082837f0f3a233c4478e730e9a26ac32d866b1a8e3b720d4c8e512fe23940ec85070a5e00d47ae8edf137a0f043ce8a79020a149c2948597085e10e451685570cde39cc7d288b7118222fc5568aeb108a2014445835103520d3a472c1d90a0e1e7401a8f5d172e23944b2893f07820dd408281e50a4e14a42cb85a30b6634a44bc84390d5e25b42ab87d1162625f42e089a712f61d046108c7f1d55269e31c84591e3d23960ec8035172e141c297879d1eba3b7c47283c1078a31a44d38a75020a1d0429385290b4616cc70286191dca056c196832b07aa22746ad843b108230dc5faca27111e2fd24d3c5070f3a2f347be8e73020a149c29485a3176a10e43a88a290e82293c50b832d065612821e2c3c10f3a097c3328e9b17d639cc5648829155a209c0f287e7107e233c32181e11a621de401f844f0b9621541e248e5972e141c3ce88e5134e250c4db810503ca2f3429385291b0a165c68284390d1a1d444d58a170aae)) (q (ReplayFast.packedGroup 6 0x9926b4cf130eda168c6b44fcf8236299a705c5091fd92cee3588b3a833f10dc7f6413595ca04d40dd819e9913025c1898e0a8d0b1a14121843919113b6e341873516a937e65da8fce93cb2e6c3a787730d6a2adc76d89e4956f1d3c55b4dc38ac2370a2efc681054105de2ef817692cf26146fc8966a01b23dc31a500b8a8e240a804c1a5017a068274bc23f1d2e0034002800f11192d063d38b408b1b16342f3406f80de033a57acaf5080d191e39f836d0f1e0c6c323847ea00f3df439c44758a8e11d422c500587ea178a7ebc50d0bba3f5a801cd4d19ba1aac53b50018dc63fb27ffc3271ffd30be17e866b185e10127ffce91070e237a14cc29907313ff62d786c716d12db65b686c116f53fee3d485e29ff30b1c0bd81a49fef1974335866912f625b44bc8fb312c53f961a28fe506813fd61da89bc9fe7039c7d14ff1949e3fb27f7c69d05d61bba7f6c4a500263e3a7f5c21109553fa63a7875b13b1240651a8900961f163c5874f29820e3ca27f3c73f18c22f145874fdb820e280e12883449203280c4808b0684cf099c1164f538eba3f6a765c75d1d951fc6002807d04963d4a25fc4bf0fe138367068630982f003400288ba95bb0c9c1c48c1684c70d3c1a8826304c2307a2a7c54f15b93f9611f83989fc710e434182470c663714393872d0c2e3aba04cc11b0a9e02625d7c49b0a4a10d45d74fe18872120423d80c700d200940118dc49fbf1ccc30d8fc495bf2b7c443477b87821dea04cc09918293f7601681a69fb71a641d54d978e5e1d443a98d969fb31d446844fd78a8e2b942ca4fd586522af277dc3271df53f4e6d3852a89e31f4c43484f09fa30cac4624fcf8d6e18ba7e6c10d01f223123afc75f17692fee08d81dd17f53f2e1768d6b1eb103de07b85269f9304240d34b5d95d62ab45ae8bb89f8f2b4c08688c29f8b126c73f40f78a4a126c07b84269f87043407c80169f830d1c19f832b1ad53bc630a8ef0934f10e43418b55134e37127dfc7550edd3ef63aa8d349f771ecc6b84fb98886040c2964fb78066109a7dac72f0eba1d7c6cbcbb50a49015e17d8d9680a3014402b4fb191f61dba7d6c10b0b6e149c39b83409f57043407c88ba9f4b040412883428d3f198c51341ad835a035401d422b8d3e08ac30f4ddf8eaa0ca41d28e83070e377c19f8341168a292c01780d90941377e6fc83871bbe0d8a7d1c23f18913e765568c149f1f002c00a8d449e8b2ab412d834e974b2ab40d68350829b2e94014814c96eb19dc5ba4acb8aa22b2a54ec37f153925c61978970925b1ed44964f3d865233fa795c23b1e892e263a78b88892313442484ee386623b8a3c0c7430f0138c61948f3c86371cfc18d4ce184f633820a6c49902992b361e58acc80db071c0364a9d8f422a72353c0050d4d25c67488970902b0e0c40a4249849238c270bc3951e551e763ce8e16849f0014127462b86e218aa36dc3bb0db503ee00280fa9adf1e946b7412f866604ba0abc61302ad33b601f8cec9c1f15c47074f0787123e3a739c7a31ce534463a78d10935f19cc4d74b578f5a2d5a5a6c73f169928ce33b8a3289a719cc2694ed98b4e3c1a102c2051db1302e30b8c0a9cb31d1472c4d098b563422735c73d1cd533d639f8cf496ff1cfc5bf46eb8e761baa6e4c7431b911ab635e86ac9dc31ad47704f1186563c426d3c4bf1f390b9e1738da69b0b0c9c6c24b758c262dd27cdc66b12353e5646485b913313e46335828e9f131c0c38384ad09d903fe1ca80fe9a27344c0a34bf18e8a2fc265dc63119761b14358800a9eff1af47894f7d8d2e187a7bdc6c1199d25d62d786c70ee11e6e3cd89749eeb092c624486d92be03d44364f6580b20a3a698cd31158e35227a8cf510eba004a58bc99d049608e400b41738f360eec1d68b16825f04bc0b980e489af091c26b4ccd8e8233327a7c1690b29135e3d984d69e870dd44de4f1586ea247a76fc3ff1dbe3c5279fc22308593cf63aa815b11ca16441d54f3995da2ccc7554f2b92b2266407fc23f01fd3c7e11e8251002d135e35a84d71bd12f26251875d17913c6e49f8245113d3aae1238eaa9e330dfc48d4eff9eea258c125823911253be61178aec9a5f2ab45758f091a5e1dda5d5c23d175506766fc891c80c306742d3806111f60acc167486d90da257a768c9bd070e25fa74dc38112751fc60168446807700ec3f84e8592b226641768e84849f093c7ad4e878d721c8a72cc50f02621502436c107118516e62dc886c97f72fec2054e4f848a08d400b4e4b865a2232708c327070e0d026fcc327070e38723b1c7630601368e35d87709a4b08d412288ba99fb1b1c66d486d8d821dba3eec7dd10d932de3618e2498a31d543b64c399ae23c646ce4b978d660ad41654b718b4e3be259dc6150c61293e2dc89bf8d8e1dba4c0c5c50ef11bfe2ad892e81ff03f41a3407f81fe01fc54342cd820209441a3407f81fe01fc1ca8b4516663a1c6f2889a80ff03fc4fa8a731eba26fc4c08a4f059a01fc37f8960951b10e45468be08dff07941ba87a316762304422840d080e268417e83b3076a2a144ed86bd0eaa0ca41d28e830ede0ad42c485b30dfd2cee08287a3122e39cc517857114f62bfe21c8c39151b3d3c29442cd820a27d403f8961075a276c4d0875518921b74791824b0b4616cc44d86ff024a) (ReplayFast.packedGroup 6 0x10ec0168459034a04d40d38c2d0c0e151c2bb4d2d849608e445048a399aa2dcc6cf8d2d11410aae45182aa9cf301f47e44e519a2e110c5ef800a9c4f23dc6ba4e138e66142c806842a9bdb156c2aa855d14da298c5b18a289ba30cac11a8abc97ab11345ea4d9b84be13a26b9c73b1c25135619b817909a930463098c109657019c2b2838f0e8a04b472a8b531656058a21ec683087930b62c78c2c9a430bdc17f87e49a37143c094854299db1ebc1004ce9801208f46b94c958eae3a3c3c34ba9887610d45d449a7934e1a0c7c68bdb046e10a254dcaa1192a33b42d5856d0f5214b454d816719d233f621c899899db15b42d58c950a5a10e453d4ce98f5216ac7fe86b3192132d66248986992b16ac5508c950f521db264ac0f9021a32542d58aa111363ec44d04c958b5615b42848a8f192a1ea453d4c958b563c02648c4a5002a002c009842708561492627c2ff051d2d761e58b5c98931acc67e4c438cfe39e261ec6671ec92f5608d8ec08ebf03641d3475d8eba1d7a56fc1df02362b7c2a74ba38e82141c39c832b1f8927f64228d5a92972d0c7d548fb8eaa3c8a431c10b034d0f3e41a882d069e0e7412a8f20835f0f3c1cf81af0ef11fc62a48d97125d1c562d18ea48e231ed4431470b8eb22f5234bc6c11c5518961938387174514563f8807d03da06e40d343cd8b6e1dc216cc3cd073a0b643bb44c58e7627f2242c7710eda1d4c47d43f581b2036c76543558eba239218dc5ab0a490bae29b8535023e33b2109cab104250afe07c8c4883e71a0474341398272058a0cdc043188505de221888c829f1d3c3b74137876a2faa065c2510909030e0858327068201a40f94087812e0b02034c389070e053c39f832702161d3c55e876f04ea030c06586b30d2e1a6439c8a050a0e142c043813700d200cc129800f043a0db41fa819b0d4901a6085814f064e2af4061874f0ede0e2406586b30e7e1a5c39c8699140a021c285850704ea1db43d48069189d021e0d081a71f0600ac04340cb8e9e1cfc19380cb1fd9030e193873f029e1d3c13a876d0f521dbc1c4810b142212f426285070a16313c0d38069818601a2065c3270e7e053c3a782750eda1ea43b78abd1a223d1c08584970a122f7c36480cb00660b1c0bb81a684eb2af408585b91a2e382c6f541f387120e1c1b7814f0e7e3d1c193810b14f23bec18d86250c2e08f40f983f30e5e141c28482bf05d609d4562871306aa10bc28a86310d2a1e1c3c8874d117e20143888a7e8a2b1cbc39f86270d121b8c648878f0f0e08943d68e5106d90d5631a83550c6509d621c8c3d04e90bae08583270e7e053c1f985090a0e1cbc1c483871e8e2ed47f686350c661adc1aa8c3d0f7e1e1c3c48d0b013e178a15fc6170e7e2f841388457045a1bac32c82eb057d0fce2958d211ba21ce21aacc4f0d121eb4385878683e729e4312823d0c2e003c77d831b07120e1c1b7814f0e7e0c9c1f983f506aa1a9411682bf09461d5c50b86990a0e2eac6ba865b085e10e428a8ac508ae1bac34487150e9a1e446cd85e303e632d238acac5117e20144cd8995123a258c323898c8e2325fc49d8a67145a191e02c8f6a8c4b29e477d8625001a00144464625829e1cfc193810b0c8e14ac2938d210872110c2138bb50c4a05ec59090150262175480946478e7e0c9c397850b1fb6351218dc3270ee60fb43ad8fd51bc20c6c7ed8c95090b08f4215431b829e042c29583270ee60fb43ad8fd5169a378464a80331e7d09d639f86350d521a543df8787200a1e120f8c6651d5506ee19383871d9d053e0dd85b50b4a1d5c0a78efb199d06ee2d28327157a16d439f8fed029e3bec7ed823d142e142c446414f8b6e29e2065ce9f19d1030e06180110a16401a061c10b187a0fd41f6873f1e8e0c9c061814f0422032c295819b9f064022065c73f064e144c55e8ce91295030e0858c3d1e8e14b42db819b1ec23fac3df80c30196121423e867908b501a60858c3d0e7e3d1c193806904ea14a429689fb0a12178c3c78e270f1101a680b810b187a1cfc7a38327037607c40dc81bf06da191c6f6872f0f1e1e24713852d063601a43df8abd0ede069410e82c71a3501a604a86e50e2a1c4479d847f001201a2713c5b70b6a40043df4ded864e252c10e8abc8c8f14242d2901484eb1cfc193814f026e042c61e8f47042209d42f185090b0614aa13ac097064e1cfc1b690170216191c13a821d0689191e06580c3064e389c323872f200d0c6e39f8327029e04dc0858c3d08b6406480d8e27200e1cbc2848ded0635406e22d9019008e042c0de83ed0d4a02f453c85b717be06240d2501997c208f41288428826f06ec09b4f199e3225a41c189229e330e0478c5007821630f4294856312953cee39f809f07ea06ec79d494b864e1cfc4a58a790e9e16dc803876e92970c9c6188389157a042c7a3873f1c26252c80c874f0b6e1dbc2958a11006605da4a5c57712954066193873f1c262af4618838902163d1c0c58cb31c2614ac019843502ee1d6466141779fda05dc1088093201205ec2134e138eae384a80bc10b1c2140563ac85948c4b125c3ac84490c4a1ce2809c32706860e242bb4f838a1614240c44a37848e1a0415244e9889a198c32141ab835628da26fc4df09d23e0a130c26106a540465ed88c289ab402426a500f876a))) (q (q (ReplayFast.packedGroup 6 0x3c3c44681d90a1205f45f383ab0c060b145b84647808601146e6438d91ce026c049809d18ce0e341ac890b1e7a238a1c6c8e70136024c04e8c6714960e341c2874512061f0c2aa8a4b06de1d0c01687250e52010c0228cf5122e027404d8093001e001400688b10f2e2c941c388df0cca1d3445f8805114216b457e8d6b0ada14ac47a842f0c8d22863cb86650e9a22f43f5809b001e0014006888d198a2d1c48a876f176e1a8c570891090cf02740078acf074a3bbc4328d5909491f0e525838911b10e364738a4b0086011404d8093013a319c67a87c311b20e3403f47c391ce026c049809d18ce292c2cd87c31229218e47d88e28f87003c002800d118a22c40f5874512061534021804519ea245c3ca8a4b06de1d0c0168725065e02746ef88df074a19943a688bf1116153c2cb876f11f6219415e459b870a239a1d1c75b0f0e1e242cd8c55074a0e8c19b8b0e8b37004419a8b0f074d07667f886b3159d074e2728e5303b2171c2cd85f71d46074c71687748def090c6e946cf8ae23e32349cd171db234d45da8e56815f02bc71645eb8eda17163b584d78b46400a258c05d1d15124628385650a4d00b60168a7f0eaa0ca452b84910b4616cc2db8ba113360ad447280f91eb229d2248ca7f005a266c7de8a7487b304041a243398cfe02e20ccc7a716d1053e33f8bb2819f091c31b40b9820a3b72016c9d5005a29b452b80b913de3a1c4dc8a7f06ea16ac53a80cf033224dc6f6814f0e9a0ce42b6871318f2135c53e43398b56243c6cb8fbb14fa19ac63c897b151e1cdc7f141998b5615bc0828ac11f72149c2968d9702ce228439b84391f762ed457b86890d5e2eaa0a7c8c1108a22dc55680b913de3a1c4dc8a7f06ea0ed41328c1b14c6256c2b08b94819f1e443cb87a11bea29f2016c02d0a92156c2a68557126e298c5148a57020a141c294843914e900b605c89ef0f463a1c4dc89d506ea0ed401683ad1ab620fc4208a57155a20bc4478351069e1d3408882550cb60e741cf8a75054e05a409a8f23019e053c1a2810d16b622820a7c735065618cc22188a0826b0cb459a40cf867a3c7419c8b20805b295c4ad8a7f0b6e033c540814f0e9e266c53f895b0b6e3a1c4dc80b9005a228c3598a4f067230b45d040cf817229fc2db81350bd21dcc74740b99e5602e453e87b514fd02e60678d2d1e56103c1c9897514da3a1c4dc839112f629fc05c86a303320ca47df8c7b1eca2e820ccc36f0f2224dc2ad866b0e9a22dc53f87ab150205d445f888b11821f5c575882f155a2904507890d13aa202c1e58bb91e122c2c3bb811304ae171434786f707b217e425888670f86013443e859c81733a1c4dc8d2d06de0e444bd8f2b0f220e4c49b897514da156c335874d116e29fc3d58a8102ea22fc4458aeb105e2ab45208a0f121a02e40cc89d510160f2c58587770b8a1b3c1ec84910bf106664cd80b91d0e26e4696836f072225ec7958791072624dc4ba8a6d0ab619ac3a688b714fe1eac5408175117a1fac45f888b081e2904507890d06521d541d28199054e256c0ef8e5b0bf217cc2e5869319e502e62cb8e87137234b41b7839112f63cac3c88393126e25d4536855b0cd61d3445b8a7f0f562a040ba88bd0fd622fc4458aeb155a103c507890d133602e40ef8a950b32295c2f589d506521d541d28c9b1f7e0b0c1a282bf1d9d17ae4058b0b0bd6328205cc99b1d0e26e4696836f072225ec7958791072624dc4ba8a6d0ab619ac3a688b714fe1eac540817515d620bc55688bf082a2904486895b03322754670880b07962ee47848b0b10c61ddc08982570b8a01c436780b91001066653f8d2d1e56103c19487551936378479488a0819f3cac0678a810f5629fa067c68d1a5a3cac3c88393126e25d4536855b1d0e26e41c8897b06de2904507890d14fe1ed43a88a7d0cd61d3445b88bf155a20bc44580cf0b8a172c0ba8cd3033227541ec85f90b2e3cfc3b743d99e12095c5dc81130796077c0f4880083333cac53f8d2d0ea2103c1948f6a82eb0f447a240cf9e561e446968393126e25d4536855b06de0e444bd8a7f0f6a29f4335874d117e222c45b8aeb0ea21054209840f1d0e26e44878b0b13aa0ca474183a510ca0f6415d876f0b2e17cc2f881df09b6256c6cf8de102ea06641a288a1014a00940674f6b9ed60e92795cf2b14fd3dae15a899a985b042c55e8ff918593cfe359899a9e573cac3b6876b1e1a29d43578ba10b46295a795cf2b1e7e1dc47b2c5b314ad3cfe363899a92eb29fc3db897513353cee572853e839f045c0e78142953f2ab454f4ef38e4e3bca791cb4315a63c74791497592ea3cac3b6876b0b421acc5d04f2b8ea61d445d04f239d9e0d1a696cd2d14ad3c861948c269147228c4ad4ea58e7a1e1a0b5c16b073d34b67528ad31142043469683469df704341a347638f221d8a767c10d11413a965b9899a9c27142428d8e129d0f29fc52b8e8701f20c9c4cd8c2514e93a3e7d48a749d0f295c53a83271d0e30944cd4e87821a22844cd86c31e56148c2908d970edd34b6696899a985b34b41a241358216295a016c18b005a0d1c19f832b1b3d00b653f8349005a24dc07e83450e6e0cb419588a114ae16dc293852b02b23f72016ca7f121e04ec1cc8a57157a3f540858dd10b6e1cac3988737065a3f143b689f71142) (ReplayFast.packedGroup 6 0x19ee33d802c901f2dac01647c38c723d023c0cdb700591d1e7d9802c8e8723fc01647419dca00b21d7c3af00591cee4d7802c8e472d5c01643a9875200b238cca3300591c4e6e4802c89931324016447988f200b2269c4d30059122e245802c88131024016470b98be00b2379cbc700591bbe3c0802c8ddb37ec01646eb9cd200b2373c8850059195e32b802c8dcb33ec01646e196f600b2354ce4900591a26722802c8d0f3084016467d9b3a00b233cce43005919de407802c8ceb36ac01646739a3a00b232ccd810059195667c802c8ca718e4389465197c200b2327cbc1005919365f6802c8c972d8401646478c9a00b2135c26b005909c6138802c88ab1154016461f8dce00b230dc6ed00591866370802c8c27186c016426f84de00b22efc73b0059166e3a0802c8a6719dc01645058cfa00b226fc6390d0d12d63a1802c894b19d4016447f8cf200b222dc639118d09de31c827688b318e437742798c7209e21fcc65900590f5e329802c871b194401643698caa00b21b1c64f00590b16372802c857b192c016420f8c722aa20f8c6390c3d076630c802c8337184c016415f8c72116a04ec6390de5026e31c8458812719cc01640358c721a22007c6390e8d00160028914801b1aac3b44005800a1d4401a87911d8a238a002c00f001a001404988dd0b461f0a049c0350126245c3c9879712220e344764093806a1e443a7876c80d31aa438c40518e761b943854047863e1a04391404580b23292021c24d0c2a39f2020c7ab0ed900de1bd811703ae300201ac09d0136024c0208043122a2c9401b8035008e1d342a48051020a01140cd815f0b6e16ac1c9820e808f024c04e809b164a245448580470082003432d8069087211fc240856d03b2244425a85050cd63aac71241d98cb61ad46ce863703e200b2034c915121623d463786690cc6244433d890e80a3003c60b8093013a026c5928915121600140068c0318e215745b188f4808b1524049809d01362c94485810509220a74481855111e900d6007800d000a242c48a8093013a026c5928037006a014445887fb1136230440b80451a6a238a022c0370126027404d8b25122a242c0348047008a003c002800d0b2e16dc2d985ab0b46227c46284a503ca1bac3578615005a1dac3d389110fa223d421c8bcf0c6a237c117862a80a31fec0078005001a226c3d58bad0eda3c3435785a3094900de049809d01362c94485806906920dec544837911b2237c0828dee806b22dc5758aad0126027404d8b25122a242c034803511da014448781d90eee1de41a8834f0d9600da0ecc069013a026c049800f000a00341d983cb18ce31643aa8e8310ce2f241d28b471a6a0af2028caeb15622ab4049809d01362c9448a890b00d20014006805111be2fac12f866507660f2c3208c6718b21b443aa886712221ad475e405180d201140028c271c8e31647408910806b22dc5758aad121601a40228041001a0f043bb877906a20d3c3658035006e00b45f58cef11be3aac2ef8910806f06cc45f8805116e2bac0348047008a23c447c8037114a38cc33b86751206196c33988df11ea173408e85310a66244402884df08d500d6575806907821ddc36583ff0ee6024c04e809b164a24544858349008e01140ec890f0c2638cc33b8659073200d4394810516cd076657580690ef2170455689151216011c0078043001a2fac67788df1d5624441ca8de9182e1c9c3998265201501a604e809b0126003c002800d11ce07641cd80690e4a1d0c39f802d122e0b1445883f90f2e0eec525836f121624545928389070e305c46f8369116e230457588451a4e306c1918acf113d0b160228041058a237c59788e2858b239c02180450b360d8c1d980690e7e245c3a1802d0e56027404d8093058a24443c98cef119e223c1b48c3316490da647380690e8600b43328745001e00140068c1718e20e0c3a642c580d21c9448589150f6a0802034c2c503b20e6c473809d0136011402180690ee60fe4193836c80d3239c022804300d20c9c1b44069801e001400688dd11ce01140218dcd07ae011c0078005001a226c32389071b86240c48a8a9b11ea15441b788b110c619bc3a688c1108a076447380450086305c6c2806906da227c1d98c1a90c73ffc473464791ce3ffc049809d0136003c0068005122a226c32387a712222c944738045008619ac6e688628c8f003c002800d11ba239c7ff8915001e0014006889b008e09ec485864710c6196c3358c6f1fc2279448846478c8e239a431c5e906de003c002800d113622c41eb891503b2239c022804318063614034874d06da227c46083b313f91f0e2d984a487af003c006800511ba003c002800d07ae23143d182c511d90f5e48a8791001e001400685ab058a22c43cb8f00871b3b5c47142c591ce00146c283851d210766473809d0136024c633838d122a0764021804519ea003c197836d07ae027404d8093008e1d545928af30a0e15842a38bbf0bca128c2c188fb057a0eaa0ecc043008a003c0068005065e0db41eb88b10766027404d8093122a1d543238c1718e22c940ec889f03ba3ffc59b8911058a2d1c2d185b31fda3b2c47142c59f7e1af447141d9922a024c04e809b065e010c022836d07ae2c942db8cf510c624543aa8093013a026c007800d000a0cbc59285b70ede)) (q (ReplayFast.packedGroup 6 0x115468d4a41875a07f21e2c3891ec22dcc1e24a33820a15c44a88a6a92f729c44cb83ff14a625ec539874f168229ac53882610872010c684497b94e203ac4bd899712ee0dfc3cb874d0a9229ac69e89510d8610e46ba8fcc92f725dc335897b14dd280e3378bee920b29c4128844317be09fc6848c570a561b0439986348ef7041453885650a0e2f347e886498e9e1cf42488a171a1116ee0808a028aeb1ad4343453987120c9c7d2451d858a1e12075c0eb072a2d1459983c50c9103ae5358a330dea29045298a7101d634244cb82618d861dc469a874f0f7903ae52089eb1266294c29c8507048e28cc3d0838114e21d4413f86af087223e45128b27013619743a68a63116e23042db85230a3a2ab4575884512ae341c31289b50aea0be407581110c52150c2e0873d0ef629ca075c74d11821f5c45b8aad1802051c07580e900aa098448242f985f20ef42054575901615d229cc247148227ac51987a11266294c1c08a7114be2fe42dd865b0a661a0c3a68a250aee22dc226886f14da1d4413f86af14c6148c31289b5023614e2536ca5314e234246cb8a630d82189c5e98c5694c71dbc53845bb94a6298c2dd8a7094c729c4393872d0e661cd430a8617121e34244ad852b087215da52bc5630c9528ce5198a6d1482294c52b8fcd070e298a536ca6f14e21cd46368a6a94c73f944cb4a5794e2295c5374a3394de29c45198a5794d6292e30b8c6c94830e4478b8a339466294a1e2c101078928ce56988c51eee3bea514cd09175d25ee4bb866514d610e433e46a18ea2076430c86a083b715c44bd4145829205140ed8c1e9437184c25a83310e71284e595809b1ca917463da86bd1dae3f643b541d18772074420343f78f0e1e1438d8df10396151417185d107ed283e3578b6893fb046c5dc49ef820a12424f2c1011662005a133c335056e099a4efcd471505275600882b105da23921b6c4b506d9272e283859b0e7126e65378d3f0b5631424d7c5b30b46359a002c0051c25135600284d48197001406548f5800a23d24d4c0051751269e0028b5c933700147db497b800a269a4bac0051fc525ae0028f8e81ef001407b48d9800a23624adc0051f89219e002886692a3001457f4917800a3d6a48ac00512d524460028e60921f0014757490d800a2542185c0050615242e0028e288cef001433b4907800a372a18bc005062d22060028de2907b00144d447e5800a284a183c005060d109e0028426885b0014216449f800a127a3bec00516a1128600284a08857001421546a5800a277a24ac005092918a60028a1a87bf00141ef45d1800a1a922a2c0050c51103600285448613001418442e5800a0b92187c005061d0f6e00283da8637001459140a5800a02920dac44f0c8506563c88797148505c62b1853c81c300141ff80b711761dcc03f8495093e128448688dc816f04ec4618381063602dc070891082ab158c7f040b7800a226c46e813b07fe10ac2168495093e128405b896b032a05541d68cc718b222345a68fe4816f04ec18d889b01ce35ac05b889f036a0e6c1d68171121506d618d890f0efa23120cac00507fe23743a7813b085610b424a849f094225ac2db8171198e31645a688e5068a3f9454c809f07de06147414171800a128446e8d0903d61e8c0aa85970e9e04ec18d842b085205c4457873d1a8a36141da8f5715ea20fc2e08a9e82e300141cd84a111ba34243d1815502760c6c48b89150e7e230445a88451ead02de002887b0942237446087d701c225d468487a303d6165c45f888b0be6211444d895b080e06d441e840d05aa17e405b87e511021f843fe8155100606540a180d50afe17440b88907122d25d600288dd113610ac216890b12d60e6c0ad8b4d01ce243c6b5873d116a231444f8e09115d256e00288dd02760ffc215842d092a127c2508d0902aa0eb46638c59111a056c5a6873d116a3f9445780e71c1103863cb88c312b6165c070495b800a23744608845092a127c250896b1ad6227c68a8cc7111a3ef444e40e1800a237445f888b11821f5c422813b07fe10ac2168495093e12842148d0902aa07ac2f9854f1a2a17044578cc718b222340ad87451fca039c28f80e0926f07ac2a74917800a23741c0842b085a12840ad89c5122a22dc4608aad15d621148078d851a8a1d3c44d87971a1a3454684889f021625aa48ac00511ba0e0425089111136242c684877d8f461df2488c7970ef9243e00288dd0bd2226c24a849f0942331c46187a91a123142486c5e90ade3424648490b800a27143a7842b092a127c25080411162237473f896b0a92039c6b5889f03ba0e044838f8f1b0a0ed43b6879118362104447877d8efa1d32483c3810e7e1cf445a88af201e046c58449039396150a3bec0050cb6109c24f842d11862274319862f1a9a19ac7554639800a0f2c215842d08522ab45758f0917722fac60a825502220fe445785470d9617043be431b800a109c215854918060c6c46e40518dd20f943c5402d80a200b2115c639045523fe31c8fee91f3304401648f5974600b2478cd73005923b680c802c898b131401648e78c72342a23ac63908e9238e5b6802c91bf34bc01648d99fbe00b2463cbd700592296666802c914718e47be48a19d7600b2442cb750059219e546802c82af055c01641a9835200b2431cc390059) (q (ReplayFast.packedGroup 6 0x24045184afd98ea253a480c9010cee278c5498ae1820a29fe4338a3c9203293449589010f522a6a480c67713c6156c52f888710de123c2468487011e023404584cf099a14d46bf8901033619cc4c88a8114fd2a4e26784cd0a9215c42b1856d125628d452f8ea7110d19de54987910cee2a7a559c75314e616bc6d14a9395262acc3b68f0d15c229cc57ac5a314612b865498ab30ed62b663578a3c95671d443a98a730ce628f2554c76d1e1a16845394a9f94622a6e41d8a998b561db2110c549091e1234243808f011a022c1104a93891e1234243808f011a022c3db8a930a9208862ad854d12562404518810503220e4c5988507068e14a4110899a95270ffc6a087b7099e13442658b150b2e1edc1ff8d41091e1234243808f011a022c26784d1099a28c46bf8991146a153467b4a8d814a0c3c30f872094e3154c5ea466787da3f9a02bc2f500ad0116333804484eb16dc13a4a63892e37e2514c56d145107461d681d08d2716dc3494a3f8ad6298a41dc56d14e116962d28f048f7f1a0441d47bb8b5628fa2f4c5e90f7515e62f48578842317a410845bf8bd216fa2dec5e90b7915de2f485768f7b17a43de460f8bd21efa281c5e90a0514062f48500841b17a410645e58bd217922f1c5e90bc501fe307807e8c17182c03f46098c1201fa308c61100fd081e103807e8417082c03f41f783ee01fa0fcc1f900fd174e2e9807e8b43168403f459f8b3e01fa104c20900fd15862b0807e8c0f181c03f45698ad201fa2b3c56700fd15ce2b9807e8c0b181403f44ff89fe01fa27dc4fb00fd13e627c807e8bff17fc03f45fb8bf601fa2ecc5d900fd180e301807e8bb7176c03f45d58baa01fa2ebc5d700fd17f62fe807e89ef13dc03f45a98b5201fa2d7c5af00fd13ce279807e8f5b1eb403f45ad8b5a01fa0ffc1ff00fd16c62d8807e8c03180403f47b98f7201fa2b7c56f00fd16ae2d5807e8f671ecc03f47a98f5201fa3d8c7b100fd1ede3db807e8adb15b403f47238982380a016c67700fe1e443cb87a1149a2914391802d0d561aec5394a898c322f62540c6af176529fe2d18a7294fb133c268874f0eea2932339c6c10ce529d6442898e94e70054009800b10f519de3d189e30f2a1e7c5268677148929c639787510ea628a2537c59b08aa0da2536c4cf099a046c71c853a94d719146ec835291d723ac4f54a5f8ab607ac3d18d4294a71e5c1e08c68946719fc18d8bb2944b15441b349eb899a134431f48df9e1a1db43598ca88caf0f2c46f43a98752195a1e7c3cb079d0c6e21c8571063527460868f7486270e4c7aa430586260c1405249b58b361154710499786663d8a4bdc663180125de19383870685255e25a8eb6926719fc5aa4905865608d41c883428e1f0e4461840519de601443c589110e1e107a47dc57110cd0816170827282bb0c9c1c48b49040a24441ef8c3b02b923166bd8bb49047185c216477b8126066c262476188723714580852a8c93066c39c45d18a16032c58043c591da03e443342618396106a0d0c093125901fe03f8a5281d70e4c670407f94e201fc4f580eb12ee068439887530ea2315c68483c50cd609841a28fcd0ba21d845358bb51ae917460d0873114e201fc4f587510ea6315c68483c501d625dc3358261068a3f342428996878b29bc69f8da284c303ac4bb807f13d629c40d08731032224cc1c1875513a21d44684875318ae1d3c53987250e5e1cb437a8e6704c20f146a88fa71b9e14ac4da8549086a0f2c3a6868b11be22da1e2cfcd067a3da2130ca7103421d3c73380eb12ee01fc4f58731032224cc1c1875513a229cc6d289b5070a35447b48fcc834329c403f89eb01d625dc0d08d51136a0de41e28791163e34fc1308da513a20ca469e834484c309840cd8a6a84c301fc4f583c5034229c42e88341081e0d14130893301d625dc69f866b163e1e446a889b506f2272c52f8bf902361d3445b8aad177227441d28997056a0b0c684876e8ba30684195832d118a2414535426180fe27ac53883c51a7e1ed458f879101d625dc0d08d51136a0de41c98b3103222c342f783470e6a1cdc19589d1133623146d2852904a209821e2ca710eda1dac78685a31bfd0986707856508ae1a2c3c041a1932e03ac4bb810512660e0c7e6832b14e201fc4f585d116e629bc1c2866b136a06843c88b1f081e326c4e88da50796184c4e58a5f17f23054559874c83433b14684848480ff03ac4bb8a7106fe265c47d8a2500fe24cc593805914a60684073810b1a0e05243fb87f9108222fc4118a0313a21e443d087551ad1068603f80eb07fe29d203fc0eb12ee23ec512866f14e2265c1bf83ff00fe1d3c5a08b8703422104447874d14a629ac69e8a93020a1b0c13085170ef60cb432441a1834229b44e841a181d629c44cb83ff078a26d403f874f16823b9c5c3897706fe0ed4520840b12ae073452780fd0dba294c4cb85b7159e39e40d08dff02f6231247dca53146623ec4e880eb14a625ec460884512ee0dfc1ff8933104629d669e8d4e904729c44cb810b1f9a255c53a84850b6634242d18dff104529d61d687911a2a2b646a548fb94a629c44cb83ff01d60ca43aa8a6d14ea29f47e68b73193627541cc83ed0b4623ea53ec99707fe03ac36e8f331a9d29d65298d3d057d29b65298d3d1b8d0f6612583d894c7) (ReplayFast.packedGroup 6 0xf8418341a38b22164c39c41898c2e0bb468c818905c200546118b65055a068a170c7ff05660b841678079064906262c98188855b346406482ac891f1a046d942ad855a0292246c247165100ae0158a48890f13ec105807e8903091c27a447b8706280a1e2c50711e2066c462422589f215b42e984550d5226a423d41bf8b06162c29240cf8706304a047c5071ba90236252856d078a10e43288867090211ec1238251020a3b22045c4a503362eca016c45502e100ae015858d005600b451c8a451036263a006ca2910760032016c02d0056033c37a808b149a1d3c39e87a90bae1e243c282f111ce1daa045c02d0cba06fc4f187a10056033c247848d090e023c046808b099e13442658a310a0e16ac2b08b950a4e256c1128caf020a24ac69882fd12de2d141c389ad14a60f0446a8dbd108a1a8c60d8fbf139109863b68771090a1d446cb85c8837f00b42488a45037e1e4c13084cf0926348a248c02b0f6e12443a88ab2899b16bc3b8449180561edc7768aa8837f00ac3db80cf149a2cf45d685d715521a5458c402b837e00ac4f183911e2e124443d8ad31461124601589e3037e0914626810d14610d9e122822182023132015c7a3037e033c016802b06ea0e044d6892b142628c2015c221037e0d9c24888bf1116350c52f81cd03ca24ac4a7839501fa33540d38b45068e00ac43d449186ce088401680cf091e1234243808f011a022c3a68663146235fc4c88a1c86cf0884016848f091a121c047808d0116165c6c388891462223c2d985a30e9a29cc32d86631afe18545408a1c844306fc067802d091e1234243808f011a022c26784cb0a92156c518892b1c7e04145098225072a32bc24889ad0bde07942cb89c90bea210c7ab41bf819e06fc2a485570ab62874518892b0a0e04142948439147906fe4b7822106fe1e8c01681bf0e9a22dc55889ea8443278c1108a450f6a0d9c3ca8a4d167a2d044c7436793c60884522896f037e133c26884930eea29f45268ced1479088601689e3044225bc0df84cf09961e7c2498d2306ce29f46a088b30eda222c75a4493805a14444684367805a133c26884cb1a461c0452686a3175906fe332802c819f00b4247848d090e023c046808b146206fc32d86650cc619744b78a1d148a35fc21c86b5019d06fe0df849313c61e8c51a854d0cee0d9c44383750702350c4d6892b03ca2bf2249ca35037e153401684cf099a23ac130c02d0cba2914247848d090e023c046808b0bcd06fe51a81bf0926278c1308a308bcf196c4968d7e84c31edc2d582610eda1dc43a88753167a29cc3c986bb148916362d58a30892728c42c685e704c216ac30487970f42293459e8a4516d213e435a870d09261ca43c245e78b1a16ac016848f091a121c047808d011615242b6856f143a24ac331838106ce1e5c3d08a4d148a2da435a8d7e8b1b16ac0168791147219742c685490ade0d9c1c0892a837f28d401681bf0f221edc2fe8a390c02278c32e8a310b1b08941b385510aaa287449581050b190d9e33b8fa0844b0dfc1ba8381044906fe1b38a4d146a06fc4f1879704c228c22c6c29d147909862d5802d099e2a6c3b68a1d159629f20dfc367005a28d40df836f07260e441c2892b12de26b42aa825f14d906fe2f3876d0b1a06fc13045e78b4217fc13085e686cf0d9c3368a1c8cef133c2668ea68cdb1ea454f4367805a198c1b388730a231f9c4f54367805a28d42a884cf06cd06863d082fd102900b60d08a4d0e9e28c40168f0d0ed61db42d18ad914e500b65188511147a00b450e81a1149a1e9c52286690f52155c6a087131a9233ac45688b30092223c445874d1ce6297c1b7837512de24ac569880f135914460d08a4d0e9e1e44786876b0eda28c42d585a30f3e29cc3558a44844b26b44b78f97125506860168a1d091e1234243808f011a022c6bf819b044a1d4c480896f0cda19bc128823d093e144419687390b3612d422b89ad06f219dc4f181a114ea1e4c522466d891e022c0478487091a02346bf8225005a28742ba8a450cda1a8c3a98af50edd24060168a1d048e19ec47c8a450d4619b626784d109961e4c3348dbe844b123c045808f090e12340468d7f033608944b78533048e18cc47c84bd0d5e29ca112c02d091e022c0478487091a02346bf8a1d099a132c11289e303422a4c522836f072619b4495879314fd0896016848f0116023c243848d011a35fc50e866f1202089452249018f2e2402549c02d143a133c26884cb03422d0c522866d0f2636fc351898f19fe0934518832d10fe21ea53ac02d143a1dcc050896f099a132c53a836f072624ac53fc0590aba2fbc3f1846a94eb29d44e48f3d131d29d63b980a114ea0c9c67f898e94eb25bc0168a1d099e26b458588cf06f2223c4c7874d17de1524518890b125502860d0819b0722309c6f785331e2e0284395832d0492128437249019a621c4e17e8a7512dd19de3cb859b096a28d44d685511932294a112c6e7131d00b6112802d094a28f2112c67713c6166c2ef84b5146a29344d6837514a60f0446a8a31105a2a4c60a8ae1125500b633b89e314622a4c53f8901146219dc4f1802d0216043407c810501c224ac1c0822511da28f2112c613099e1c4c1b489ad04aa08945668e3113912bfe0b38aff0a4d2c06082849102ce2bfe2f285aa9203)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4c6e880fb068d05b60c684890f2a026401e88b70a9a2e4446a882d069e09543a680210b8e234c40e8535089618f4055865b07ae0d4408f88cd110e1dcc58985f10b02117c175845105a6215c42a880910d610c437a86f10ea21a540ec869d06d21cac0b4876b07561ef41ea83ff02da07ba0c6c7950a9a00f445b8b9111aa20b41a782550e9a196c2e388d3103a14d431e844b07ae1b2c010852f084a2344443818d0be2117c175845105ae214c42388990ce21bf427087df0b1906363ca8099007a22dc2a68b9111aa20b41a782550e9a00842e388d3103a14d4225863d0156196c1eb87730b2e03b44bc893514aa0e540828ad3068e2d1407dc245122903b62a685350896345c06b80a90eda1bc43de82d301420bac334897c815725fc49d8a5b14f21bb41ca8105048e2c0a03ac07514ee2a0c52c893912fa11e41ca8b0c80eb0f5c30f861900ea066c1b4872b0e4a02a44bf8cad127502a635a876e80eb25e453c893514aa38141ca8b4515a604145ef80fb084d01ce44c8670807b1e54703402184ae096c12f8255007a1e541bc80990b8e1534297865b0cd619bc13e82851722235446988d115d620d440e888b084a14dc08e82eb0a6a112c22883d710a61b2c42587ed0f8a01d421180b500e616640768021015202ac2fb407390ba206442f80730b1902d658980a3816a17c2039c59d00e61f2c0c7818d073e0aa405187de80eb138c0ea80750be2078c25780ed0f9502b62e38795015a27ae3ca85c70165278e07c810d0929255e5b98ad3113e092c77d438b871609bc4ab49c9865a32324c7c9a114f62a1c4c78a5c836b046c08b84d110aa06d24d6c5c90519237e59e88df0ed5226e5998f5516e6226a4c7c24d01ae1b0c43f876f1956010c2918c250dba39da4b7c19b0719253e0298c4e8a731cdc196890289631a0c5aa4007800e004407c895b0a5615b4224430d876a312a150c2471de107ee3dc8db882bb0cac1a1405d848e0e54004805d096214e4150830d04f1049e078812702b903be09380ef03f604bc0524481872a1202148c5ab0ed1012e17f804b052124ae1c982cd96862ccc16688dc92032a9461e48f581ae1daa2ecc13b0dfe1e8c6b1407f83f2176403f4263814e098a478c5af0ed123a63cc88e9158e33ba0dec1bd1325213e42788a68cb30e4420c841b03f20c2a1cbc19b0cb20e5c31a48738bae14f20dec8f114b502f616882cb017a06f443948f191e21dac06b8a5491e3296c3618a548b0b166c22a858491d70c2438f48e783f2082c05248e59f963d6406c8b0e91c72cf459648c58ba61822459c0d71ae1080606b820091130ca41c98b330b762d0c46e487b812e140a43ac4ff0e3d21ce17480a490cf1cf42eb878880cb019414f43d98652331464d83d902fe2372421c55514a120563dd876c900f201c52a480f8b4216bc2484807900e296c06b87b310c5201e04984f914b6035c3d988e301ae1ecc6b88a890b42262a400c66514aa1fee3378a210fe3296c3a389928fd3185c67447e1820a0e4c0b047d3847a10a23e7c58f0bc91f363dc820b03f22a32112c5090b3e2a3a0b8c5070b3611540b8847f04491e9619384b50e7101a630c80688643082c190841c8a3b177c28e476581ae345c2dc80128ec715242ad85570dfe25444944185830a239404f8e7a8e270ca43aa8f5311e60e9c2078aec805b166c283802c80831d3c020470d820a1b72159c2b30d660b2a354c8d911e919de3d28c6a8cdb035c5cd85ab0c73283c7f6462f889a32fa301c6cb06c505161238d78805700ac0a245f5805634822f6c02b1a1d13c601584f084c700ac13141ad805606b202bc02b00ad00ee015803a8bcf00ac40345c980562a8a08ac02b0229164e01587e88b2300ac583458d805621d22c5c02b0f99144601587e0812300ac04844fd80561f4a27dc02b1981134601587ce899b00ac66f44938056200221bc02b183d0f8627b861085c322841378c1d08ad08363db84cc81d71e4c1bc8da481af035c12680ea83130de42f640d78e62035c61280eb85c2264a06bc3e10d821cb431a84bb09a21dc43c8836f01ae18c432d843705c21fec3aa8731139a25cc70a8a211bd2309c47c892f14b2279c27e8bee81af1cb41f086c10c6218d425d843705c21cc4249818901ea03c406b833f01ce196c3aa872f0ee21e440758763039a083430186070c522b143a688c10fae2884067892e83130f8439686c10c6a12ec3fd82e1086e18c432d80310926109c26887550ee203ac3c8827b18461d4c39889cd13ce0eec27d874d118221144c982d105e61c5c0c48405075a254a27dc75505c203ac4f38a21139a1e443fd872f0a92362c2ab87f10aa22eec1c480fd14a20bf44d889531482269c41f44d18e620cfa249c73106de0cfa1f0c2e10ea61d444c542e18ff61d4c3a887550e4a1cbc398872d176a0f84170865b092618d43608cdd1bfa1d940098015001634a46cb852b01c2152466d833f03223eac6af836f116a1e4c3a68639116d124e3a88753176a1cbc01784930b6614ac267c23d01f21252017c7530ea21cbc017800b099716cc29544938ea61d441268cce8923336c009801500160382170c7510ea62ed439682e10c5d0f863a88753176a1fec39682470c6a1b0400980150016038461488b085c31d4c3a886c10d86333a156c41b0842) (ReplayFast.packedGroup 6 0x15b4046815f1f0d076613585b30b46333c0ec87a484d7286c4ad420f88aa192c1078ac28443042c4a88998841f07242f241cb95a6043444641bb8d5e3dea0c3c5a317a5054e3dc88e7083d04c628580c3064e1cfc3a785ef0e72083c251869b030e04d41b08131192a3fec3c7412d8ac21aa2080c56f014616ac4cd852c81df0dfc3d08c2e81cb0f644c94063844204b43a280630ad6039404d826f1b990396110810101de0ccc1c78c1d04da03c40724101844204b43a280630aca0e3c5a981bb11b9018e1c782210e8a04b45a9810100c6306468d842a80c70404110838f0396018c3a2812d09b2054c5a98f07085104061c782210396040426c41cb81de0884096838f06be1a9c7bc406381de0884096838f02ca39b403380631ef22fc4136826f014a072c04d8c9281df2b7411040e5871e13642b4812d0a1e03bc0728e4d0386163c3e78b7f030d08861c78327044229540828e7106850886312810514a106ee08081ba824f357c11081271ee508861938190840f128424f84950b7e32420fbc5830bc507be3c98a86838f1584283873d10e5067e341876082db081c0fb80a482bb142c21541519a8e1daa08fc65b01ae35340b686310c6e3afc33187350c2a067c515411d8a1610ec21540b58c2609ac53740ab84aa196c365863b0b3625ba04cc3c106ea3e72036c56d09f21842001c95f0006246408d837b159222dc5568bb9128a00843aa806d128e1edc40a406d800624641bd8ac9116e0f047ce40038042257c0368947000624fc1ca8b450132091c78d80a314a9026627a8de501c1000e036894706ea2b2445b8aeb105e2ab43cb895f0042026400189410dba09341258a5501c2028e2b785ab1581000e1e088db1292028c1a28329065a0d441a7894501c2047c08e825b04ae2c2c6ca80190b9a1f1c00183a081471b744a04099820a254a036c95f00421dcc1a4839304121edc599841b08420b8c04c827b00da040444f8b73128101b62f7834707fa071c036857302c102661c98b33127e3c5c44f8f1b044102262d587b7140e1db2010c06f00420f2c1e085c70a9a1e541ea8a7913e6296c1948c2712fe0de4044893b023602ac29b819b10ee21bc438882d116e233c1a9874d08f636ec12a865b0cd628b436583d717662a0c47686b914123b82044ca5b07262ccc0828f2c80eb02d452d406f80420f2c1ea877307660f043ca854d00ea07bc37a827d0eaa171c19483a5011206440378acf1f7e165c0a8871505763eac04c8def126902663ca85c700420f2c1ea87550a9a0ecc1e0807503de1dcc37a827d065202240378acf1f7e165c0a8819107a20f4c04c8f9b06f21d340ae88bf1116028a0a8c54d06f6046c29b886f110e22dc2f981df1591022652a892b184e24bc4b9837b023619ac7c0406f80420f2c1ea877307660f043ca854d00ea07bc37a827d02a2314419485c7032201bc49a837b023614dc4378871110e22dc467874d1b7619ac37c89790bee1c3c0ef895880df0ca40c888650eaa0e947418c270d861b04142806f1bc23f5408580cb1bd501be19481851412060424f8089168608f415b8413082a1944052850100dd0a160868e50830b004c00a818482a30ca44328e830eaa31ec3b384c10026262c00a8e0515f605440c2427d8eaa279c3de832918a21dac43289f883df1d54297834903de27c44f68b9f13ce066c049814f1f7e0ca422b89f9074a18641eb867b05cd07be3aa85c70652078c3da8a5913be06443b78acf1272165c56f895c83c731447898c7b2005074e06d875e831b1d540a540a3814617ca0b6c19b0c6105762e388b710de0bac2e388b710de3d342978425117e222c57581d30bce388a07dc4fd103d01d603a837b023602ae2e3854d0f2a14dc43b886f10e220b445b88cf06a61d3431d8dba80eb00841e583c10b8e15343ca807506f2097c332874d116e21bc7cf82b907aa028449189e713e227844f68b9f0671028605080ab01db295405ac329032102ae1948191125501d63b983490a5e003c01083cb078201d2050c92f12721ed47898c510d561c5204cc91b12e606444b4407587aa01d448d896912f20e4c79c407580ea0e4458d892280eb0ca43aa8aed0bde2d14123890f14a900862e3854d0f2a14bc010836f06ea0de41bd807302be1d2c5c888d311a22b2c40e87e70a6e04441a586410da2026405580a100e902ae4b4897d12f21ed410040a18142248c49a892912721a0c49640a18142289c0338b1c8143041412386cf189a278204cca7914b625fc49d86cf145901ce010837506f20dec03940759c2a24ba039c36f0b8e15343ca8b9111a6207429a844b00e625fc49d8a5b14f202ac0cd8533090209ac80840738ee601cc4f689691246279c0cd85330902091c0828bdb02ba22c2039c073123625cc4bc8b33020a3aac1a3407381422d1449a8a551666041444e803d848a3132010c5c70a9a1e543b98099007a221c45588b70e9a196c5c888d511a620b440e834f06a214d412a80210222112c31e80ed016a27ac2cb807300ea2b22039c1e31d4617dc22884eb108e01ca03ac0ab07ae1b2c07d80d70b721dbc03a86a309d61c12076c795013200f445b854d17222354416834f04aa1d3401085c711a6207429a844b0c7a02ac32d83d70ee606340b685970b322b2407680fb92f224d452a839501fa)) (q (ReplayFast.packedGroup 6 0xd12199c999066604145ef852b03761ccc2858daf0c690cce4cc80d706662674334845d13de115c4ca82bb0012260c217843f04a623243b787910696008427289a10f56261c1ba874d117e22f440287eb08ce11342ef8338869715bc082816686731a8c31386210c061c02199c9ef132a267c4cc83318012260c4598ab70f6600844d042bb8aae0aec2d5899e857715444ca855d13de247215cc5a90b3e333a15bc009130615842b7899514e2247213ac48d11f109b62468c7c84a7035c3b642238cde0e0c6aa40098012264c1c282b71abd07c6459867f087216cc2d18bd1199d07662838563041d05461988b8482631edc54c41158f563c32062c5611c3100be1c784b50a6609bc4cb89710dd60312004c99f0012035c4cc4009932600244cc85090a16032c0dd85170edd0046283850b0e520c9c1c38e9706860414582890e8013261c4c98011131a00244d08797005e1c9c25a87450cc626542a8844d03ce24741c08bef117e2014445826d12c60164234842f133204542cb89370b55045629580a901f200d46d78632805f264c08a832713261ce44c38011001226843cb898d02760e042ae802f0cc61d3446088450fae054409882750c4a185c50b89411a2a261416e8daf1bd628240ccc5b3199d05462ae83810f2e0c9c073810b121e250411181dd1a2a033c4c28963070e2bb2098c3270262088c1a241318456261c1c08011131a15743cb86630e9a2304422813b13260c9c45181f109461dbc2db89411a2a26141aa8e111556353a017c327005d0026193873f005e002408ac1e7123900264c68663022a26542a883270e7e1ce4061894102760e0409887a30aee1d3446087d702a2002430b8d991d26258c0738b8a82a31cfc193890f12b614a40b385b31b06333c7cc815082631ea454c41158e7e263408a809b1caa2474098856110e504c6061894103ba15741c086630e7e0c9c3d1874d11821f5c09880e7121e398c600896302220e1c5a94131864e06640ec89631dfe0e1c3128b6f026230720ecc22f034202b20ccc32706890456193873f005f19244cc4011930e264c0f3899f04da258c48e8381064e0ae4008833d022a00bc39484b50e7e1d141ac8665134226543cb85550e9a22dc46088bf15d6211444582bb130a0e9410f82eb03d607642a7899d0b2e0ccc29541158e5e1d443a989a90996333a017c011005e08f44cc402f930e264c0f3899f0572004419e826d12c62474193811503320bac0ec899d005e094c2d18bdf066702a4555899a84a7267419390030ede16cc66789990cfe285c2e88950805f035c3a8875304a626a401741d9930e26843cb83810cd635843a688c1108a2b8c0ec83bb0eaa2612175c5ab0ada04764ad811d0a5907666b086f5130e26843cb8381143e1ef4571876d15f61dac78683b30b4632f44328cce833304544b1832701861d3c4a081dd015a2a7459b8cb9076628141d18e8318aa2f1463086670f5207142f180df0ac60b8c33a40ad8e9e0bac4ce4011930e264c0f3899f057209b44b1891d07020c9c199818b03ba004408a81d90ada158c4ca80ad05ba261465e86db153a26844ce83390a12144c801819886730c9c3a7890f0f4e258c0ec833903322adc35587390a5611c40f8847707510b763aa890f1a9d02b64c9898703ce24744cf826d12c60ae400881d90ac626542b687a3022a0c9c19981dd070211744c484b50e7e19944d0874d0b8e0b7445b88c1117e09645588817111602b43208f9f0b8607542fb86d70bd90ce6193851f0689076608a8327066607740c583810672256c2cb85ab0b66168c3d18ccf0ea20764332874d118222fc422888b0be617040a889a10a9e34544ca89850e8a3964658854106ae3a0a0a8c751064e1cfc0a843398e521cbc0a8c90f068904562a4855b0aaa16ac4ca850712b500464c981e7133e247419380110a92156c2aa85ab107626544c88e190a0e1d1421a87390c3a1db43b787b30d9100464c3899303ce2474193899f0666077415c826d12c6045428387450ac605444ce82d700222a8439c861713310bae3d385c51a210b5e138861308fe29ba008c7970e8a141c008818b07020c9c332874d1182211468a89850eaa2b6c30b822b07560e9458783570a81054654e8b3719720ecc3aa81a915b60e9430b822a822b08544c982b9132a0b5c08a8651133104561938993133e0ccc4c381e704da258c48e83810cca0b744d0874f022a0bac3fc88bf0e9a1e443d187a11a8e0a4208ac99f1326261c0f3826d064e0ccc16e89a10e9e258c332891d0702262408a87f9117e1d343c887a102a104563a7866503ba062c1c08d4f01ce050c6b68111022a0bd41718cbd16be30ac3c88a9a85c70fb43e142dd92c6199448e898703ba0e044c487970e9a22dc4608aeb0fae0b8c74682eb022a0b746004333957a2502175c1dd00990b9e2e085c70b5615b43d984f90c110b8e6ae82dd81ce353a16bc215130e264c0f3899f04da258c48e838113121c9425a873f06ba0d641ad8665134228343cb82a70e9a22dc46088bd15d621143eb82bb130a3f546a7894101ce35b416981dd009a045460042d38db2097417a83c305b90aee3cb83811a4e3454686899d0f761ecc3b642b9864e0cfc4c982b795a60aa66d78998816b141405a427d8c2e12c2136c387168a072c708426b89f2) (ReplayFast.packedGroup 6 0x267405684f9001e261c3dc81f700fe0c3c4cc84f90396264433f8c3e815b07dc0dd899d015a2654283822504da26644a880f9067a310c446426d84da2b4c154833e8557013426640ad83760024056898283ef06ec00489830ada158c4ca80ad80422684056899e837700244c181f7134206ec2b6856304eb00844ca41bb84ea07dc155899f134200244c18021132a141c112891d0ab60dec3c981bb0e9a22dc11082bb0426258a15dc00f130e3c5c1c88ad31119088628389b502ce0882155c00f130e267c13fc7b7153509d600789870ae20644136c737044a0d720fbc1f7133d089621d810d0a5107160e285e283ef003c4c38bad0082168c0cf41f1813e0f9475281f70f1506ee32d81f1133200244c184390dc206ec0e585a3004226444ca41f1801e261c32e899d13321ed40f842218b360762007c00f133d086e28385610a4d072e2b6822482ef3cc47c8400f801e26140048983132605dc10d899d0f661e9c4d080210652265428381cb020a15941a28529006633f47498daf024a04a458086288397072c4cc41b7822e2e942e581b68397003c4c28993043626743aa83ff001202a42d185b3199e185463683990bde2d0c0e5421b9326003c4c2875507fe00244cc821b04421dbc68b81bb0d82038c5048285131a36bc4468aed04fa0e62110c21b123a05dc004898306ea0ffc2cb85a30b5616cc3b381eb199e1f444c684391d6609fc1cc8ad31b5d086e007898506521d54004898306ea04141108345128208f46d781010a1607946f585970fa226342b8895082ef003c4c287550ed605dc0cfc1bb133105de00789850eaa2ec2007c39b02ee32f4007899e82ef05dc0048983033e26644cf83b506ea20fc5568351022220bc13680091306067c10d899902ee0dd41da883f155a0d44088882f073e264c0b48275026a258c6d780ef0ca20aec4c6426d83761abc1cf899302d204d42d180e31b5e19444c6421b82ee00244c1819f076a0dd441f8aad069e0954575882f133a09b410d83331341086e6ca82d9073a1a4410d82aa86671dec4cc426d933a267c3c887a30f2e2cf44d0851d0baa400c3b54177933e05dc3c887a30f421e5c59e8d470522264a0bbc00913060ed41ba819f107e2ab45f58963133e0d440888841111e20bc1cf8999132605a4246813502ee19743a685490576263476d897482ef26644ce8d4704da292c0bb419f933e00244c18375066601544a0800f932616dc00483ff021608844cc8d171b62003c1cc898d048e067a110c5b704410cce19985ab13250cce199872f0ea21d4c4c980e314522632199c99306621dbc4c6856d133208940dd43319152038a15bc72f1076035c7e94221866626342b882211325089e34e83f880ab1e8c7ab404f809e015421b40e3801e266206dc52b1422089c1a24099818a158404784bd0ee1003e004898306ae24740078099130a036c4d083cb01c6265428380c50a561e54004898306f6267c15b88c10fae2114073810b021a03e44a0888d1a2a2e2c1958987184e258a06dc009130602644c2800f06ae24741bd899f156e01044ce89870f420ed415b88b711822ab44228c15183626544a085071dd5026600780991342036c399850b0a12032c31a81bb133d06363d48b9a81b714ac06d89950012260c1ab891d065203e4086888d0992397c4b1835f14e222da06dc52b0eb61cf40578329121d02be30b83350e710266007899f013225041ab891d08ba035c1ad8acf031a0adc6288f950d4622f42848bdf141216943f58525021218043f2888d1c5e15dc30b89ca813302bc4cf89870f2e1dcc1ab891d0012260c06b80a904a60adc3de88b7013203144ca40af86ae247406d800913060dec15d898911c2267c06b835b01521dbc12982b7133a1a8c0dd87b7118222fc45e86690af613940ef80370fae222c3f587010e12052454a80ae81b7039c4fb852b0a160d2a007cbb5133e0cc4392872b01b626841ab891d08ba00241ad82b7116e22f455687eb06c22614054876f133a1a8c3138bc3071e142422e800f1c5e15842e988ef07432b94314438f8012260c1bd859b132a115c08d8c9d07ad0d861ab891d06b60adc45b8aeb0e4a00244c183cb01c626542cd8cef01522672198c0db13421424221842f06ae247415d8331133e035c39c86210edd0cc639887e5130a0cc44cf435d8656392a198c33106b71e443c988b313390cc600489830796038c4ca837b13120adc45b88bf155a20bc575880506a23c243bb8779022202ac16d85c10b2a151c0b4844b07422ef4234821b009e10da15bc00913060dec5f7847b0cd2198c4b1867b1339038e004898306f6305455688b7133e0cc44ce86690f262fba06dc50908860d5c48e82bb0eb2038c29082b706ba1ce406d835a86bb142430b895a856f00244c1872b0bbe1cf44ca811b089a397c4b1835f1d8222da071c4430012260c1ab891d167e0d742b0899501c61cac2ef8e5f12c60d7c15b88b686bf198c004898306f62fbc3c8899f1166309c4ce87a1130d038e004898306ae247459f8561132a046c3ac85090baa165415d8361111a20f4071898507e60d7c0cd862f10550d8630b832b07e50d7e004898304ca403c1d989870f621e221aec7590a12110c004835708ba15dc2ee873d0b2a3f5c04d83c501c60d6e195888c86af0ccc4cf434b8196))) (q (q (ReplayFast.packedGroup 6 0xc1e043893d0f4e002435e8af8833b0ffc0ce8f18855b002415681f904160c1c1ef841888a31acc004424f9d8a002203bc75b074e2f140c0883d08b2029403b824e886b1afc0044425864e0e1c1e6ce1d00110e8e73988b91add0a8612884a517f9092e1258008810f24bc3cb84791276021c242892107760e8c1e682a1084a22dc460891915d621142db810b1722101c49881cd0a0e31147e981a6879b0ffc1e68f18884b121449083bb08f21e5c6ad8aa705410f36497836f06ea2d1448f8fab1c210e8e21a893b08f224bc3b983ff08a210941d18c6d0c2a1c52150c93b08f210d43cb892f0ee60ffc3a6865b126a114421283a305421c52097c6ab0d761242043c93b08f224bc3b983ff0012121449083ad123216dc0858f11010e1ef41e68e410ed9021e35e876f0a2a1cc43978751199622ec7f28083025e069c486808704211216004893b08f224bc3b983ff0eaa0ca425789d50b4612147df86bd0f7912be497800913a23eac45d8009066e309449a447988f224ea250c56d151d1256363800888f311e4244c0d7126911e649a8271083a24ba237c7b31ae110d621a892f08de24e449d84790e2a1aac2d5855712523acc49a44798a9224bc23c8a910aae38644948439126911e649d846f08f224e221ac93b08de24e449783ff091211e42a48a910aae386449484351996122e00486bd0edd12262a485b30b561c546658a910aae141c49484891f563b1c49a44898a0e0cac30e87390e8a0e64241cb73001111e63d9847790360022238c043001111be49d86f5125e24d422880d70b56119e69a800888bf221400444518ee60ffc3de892f086f094c0db871487470ffc1d1842581ae094c05487bc8747246c06b893d0f2e24bc1ff88d7124a165c2db871512321a3430a86af03ca1dac3de814f125239cc45b88bf15d6222c00484e70bf21e7472d86e709ba3a342c84115975a1d541ee87ab022a0e8c6438c510e5628042d1818486b315b42d58ea8852f0ac464d8b5b06b20a5c1cc441d8b561dba15dccbf10550a0e35c800885031af400441e38bbe1d3c324406f8da21e645588aeb0eea198436884e509d6171c2e58592803b11ac00e846680db29e453b87b50652078a02fc25f0cb6017c0378ca3186e0aec53d802109f20a044f687b90f9a01b453c85af15121684702406d80421ee40368a548503017c03782bb14f6295414080210b5629e2140c05f00de0aec53d8021186e29542b683491dd2328c14082830cb6097c12a841d081a149c29687290d1226a220ecb3f081b039c3cb8105021624d4001855517f50aee0378ca30cd6196c12f8255098a1cb453c87a70576147480185830ed90f5e1268008875f134c004431986321072037c25f0336017c297866f0cb609540378ae7145a115c26283d7145e186401087b305c101be12f805f0cd6196c1d78a8300de29621e1c74700110cee1c98b3116863c7c4f2834680df035c0cd8bb316aa10e46a68bdf0a12072c0378a850bbe0cec32443af84be066c12a865b098a017c1d78a870042023440343af84be0da633e84391001017e335866f0cb6097c12a83c300be355c0958a2314ce0ebc528412b8336166c3268369145a035c2ba867d006627243e9405f8cb6328c61b893514c210342b5859b14de0f5c68d864f0c26187c44e812b00be120c05243c384aa097c1a4813b0cd60f0c2128ca3186e298453c8a5502e2158c11044258cde19ac32d8d57084a166c3268689145a035c33e8801176a168c05444259446108e5338415875e2002170c8b30cfa335c170440d986e115453043f78b4606f21f9ced9001108ee11d800887b33b1c14e87370a161424260896a87a70054005801308510f460ae895a8577131439682ba878b2ae400443c38cde196c1e18a2714c2328c22a82c507ad0f0e3bd8d568753184c21642a381ae2cb2121c2430011031e39084b70a060a8c04b80c7170609e2103c10d0a3e081a1c7c3cb0739003627c88c500190d862d58e190e7a175c3d48ac308de18221afcc8f00110b8606b886284df0b84137848a86bb2ac454b435b823618ba12ec2f504ba240469c4357863200221a5c3ef07490cf61c982090f6e106a15cc50705710c4618880088667158456143318bf215f42fb42bb8cf2177c162871b061e0fda15cc561134d0aa606b85b11a6909c6361800882c7380431f40cd819a140a0b0c1611d9a058a113c3270e661ca4283850b0a12032c3188635176a10e422184a108ae00d4138822716b509f606b84b5094a066c3728c8b1c16192211bc23704f909d649e80211261075e335874d07261bfa0ddc0d704a616e451d81b78ea23ac20cfc0d7159e16dc68b85b902160a140cf8f0b176a18b40bd8abd065624520cfc5b71ca2345c5ef852b0eca005421541998eaa035c4e940e384f60e446268341065a3bfa056c5c906a50026004899280ff159c2eb8867090e1032007c1d707a606da004c00f130e00244c1807f131a02b44cf80e30332165c2db85a31282067c1368bad123a26840dd827484db0dec0ef87d08377141c1c981050aca36c42a5419980fe2634198899e81c7066425185a301c506660078987133a1ed4801876b0ee21d440cc40ad80fe26340078987015a267c3db85ab0ea21db2056c2b901c501fe0dd899d015a01fc135899883ef2ab41a9407f8376) (ReplayFast.packedGroup 6 0x1d2407d4001850a000204cc9e716fa27d203ace27001101461c98105186a032c294400180360ecc01f800101f615342ab8549008a097c332837910222a5c1a9889502222074028805b013201d45288121144502661bc8a7713da03b408b83d51b4a29ea03ac27b00ea24ac4f340758a0e2f340828ec713c20e4c0b0405b94f2299c516883914b5014612f837906a6044437a807507aa062402d8d3700a229ec08b89ec80eb1bd409d8075014227b44f389e113d22e7c2838bcd146501d603a89f2803700fc1bc8bea80030de401f8beb0f4600fc07d854d0aae1524022813b04be19941bc834907820ed41df83bd0002191444b8ab1102e22ac1ea8be906a6044400d81f50172016e04c8a6680370bf4383801b051e13ac02d87db09a1026653c8a8714b6041404c40b984ea1e9c53d86b50fb21e9c33f80b914b907d653b8a2b14b204860828950800300fc12f866506f22a5c1a98897102e000201fc66510521f9c54b400181f6155c2a6844f10ae1fcc1df804502760484000803f077a162c1bc866504be0bec00d828b10a6203411841f194ce28b44c88a5a83df035c801876e837f29545308a791c7e256207dc4c901f505061948c511e1a1dac63d88651c09045e3a787ab00820e4c20d8419122207d417281f081f70d74022825f0cca0de43a68a970f221e8c3cf8795112e2254416881d17d60d4c1d9811100a229e42658a5480a3097c1bc805104020cec4f840518cca2a0c4f98a5b150e0e4c082809914ce01442e08a25145a15c421c8f85037e3b8204cc5650a0e1cf45798ec70135011612f866506f20d24183809903de05042ad835d099211bc3a68a970f221e8c3cf8795112e22543eb882d100a2fa45f583530766011407d8a6715062a1c516850713221cf42b1867f1d8e325c07c810b1dc22eac10340fb840229945158991036e26ba022c11704be30f402282d5045e016419180fb19c63a84073842f0c6a1cd41a241ef84be19941bc84890c81050618381ef0aba098404c8141042703ac0c68a5d0f36279c3db81bc831b1ea40de40eb81ae15242d580eb158a133421c81cb094229a462387370f52063431c40eb8b56264404d81c716b203ac4e387d918a1050618381ef0aba026412f866506f2299c5168a5b0872072c4c885a91986050444b8a9682831854416881706a60504146822f1cfa00220f7c26104be19941bc821314ce13243a6846f03de2a5c28385610bae225c59c882d1901084e1bc8665060e0d7404c8213099211be3a687910379084e2d5846f042610e40e5856d151e26446238737099a29a43d4866c899b1e6c13f89e8842719941bc809b1446071c517879304261d32237c6f506f209ec22e8045006a08bc65b800884c30264183837904f60d241ae84cd04c21174022809b045e135c2d580d708de299401a85070ac2086c7108ebf2006174c79d88ee89af0264266826108ba026c332825f06f2299c28381c70ac22a1c54b8897105a2fac1a98f09076604441ea85430c52002439288e519890d76332835d1021134e2ae8261099b296452d87b30379098626685ab01ae11bc13044cd945a299c541867f0872072c4c88bd10b52330a130ca65132228aa04cc30704c2133414288b7013215242ae8555001b29dc53c8a55144e29843d985ab0a0e003204cc25f0cca0de43a6879114f22a5c52a8897091216ac4168a6118a22fac2b083d5079602641b0c36114f51336130866506f2156c264874d14f229543d18795099727b453d804109ae2eb2264c25f0cca1322130c25f0cca0de4130855b0f3e1d34264cf93116d0986332837904c21e6c3d084c917de1d3453c8a5514f6289c2a4855506c22982264c35d116d098637a825f06f229e44f687b7170229542d5848914c2141c2b080c504c2256a244c897105a2f72183c66506f209ec1a4848912460e64043893d127611e4183874f0f4624e41d1892909921d3449a8a97125e152454888970e7a141c4c8882d044a1c5409b8c59142d132612f88b711822ab440b81371da63be449044c59e7a0022244c489127512f619680f9096f309400444af86563bda244c47902b60ad437f8935086f11e42ab89290a921ca43b18a8f086e10e47d58767047a329a15ac66506f224bc49a84370f221ed43d5874d127224f4109c213116d0a165588b8084eb3dfc00441d7856a00220adc1d702b616cc497415b82b624d4061891f091211e471586af0c2a2eb413a89c9125e141c39c832b1176094443f41d782b612243b789350d5e1a5a0adc0c3123e122423c8497095e01043b6876f127a1e443da893512721b0c13a850d096e2484194815b0e2602bc61386490c4620f448d86d115da0a141bc8b8115d2075a25bc4790186247c13a8939127a12dc4c8892e896f030c48f83cb0a1a1dbc351849708f224a433484e511d2066c3248da1065622ec142892e895f168c49744858652056c11583aa87bf1db478685bc838b0e9c1d288ff178a07143c742dd92360e4478b8ad31f563494626419d810e248a061c92f126a030c491838512963542061c19d010e24f43a78479084a246c18389391f360bf406182dd075a37cc6158929125e15245488507126a05447d58ec685bb10941938087127a1d3c1ff892107da28140048c8f193624bc00482dd0e2a0b0c7df40c3810e24f448c80c3125d)) (q (ReplayFast.packedGroup 6 0x29e452a855b08f609fc513406d8cca0de43a6806d125e24ec21b815a80db0ffc1bc86650e9a006c2ad847b0aaa134c368808914b628b453381f1150e072c2d4806d19861d5c03f40898f6e03ac0de40458a9202640228a7914aa041404440998a92155c2a6804514aa29845138b310322141c1958051844a2272022c393059a2cc45a180510886109a020c0b3008201141bc88b7155a2fac1d9813f022e010412f88b715620de4556835302223c2409b89e7020a02642b8895113d902664f3809b13c2366c4f48565013104fe1bc8aad026e27cc098ca5b01f700241c98f550e1a2cc446140b3808222dc1bc825f155a3c245f581610726226c004404184be0de445b8aad1e12263c059892f008202cc1bc88b7155a04dc4918919171224ea059c0410cca097c45b8ab1008a0de45568beb07920ecc1a48be906a63c241e38137117e222c46088170736006c365827b0ab604c43c585c1016607340f4813f01220a3c41083030df606142f8874f0b2e35f47528a43007d02ce12f83c9102e17dc0ea80b301f6024427e882110d210c402c8d928263097c1bc88b7155a0d4c08d8665156204445f583b3026e006c36581310b82062439e878f0e5e151c2258642831327a43d58a66826301142ad837904be22dc55680410cca2ac45f583c906922fa41a98f09078e04dc45f888b1182205c1cd813113e61ebc0c28665118222fc4458379116e2ab4022855b04be0d4c1a48be9078e205c55880fb150502ce02980b3069906162ad801b04be19941bc81cd03d204fc048828f051a208411783030df600242f885970602257c0bbce7902163c446d489148263097c13d83490f5634dc1cc894701f604fc146822f1f8103ee12f894f1c4606d2020c04506f222dc5568beb07920ecc1a48be904be0d4c78483c7026e22fc44588c1102e2ac400d86cb0cca0104491816113ba27cc08d855b0e9e27a475281311a6d01061bc8665008a22dc5568beb07920ecc1a48be904be0d4c1e388bf1116230440b8ab100361b2c13d80fb008224ec50a811b0ab6077c5338e6b02622a0c3d7878b1d4a17042f087570be617dc1878cc30b2e136c39081bd0e3e301c35b84de808303ec0228379116e2ab45f583b3117e222c00d86cb0e9e1eac752878b152217040bb81df0be6165c020417795220ad207dc3790cca011445b8aad17d60f241a48be904be0d4c78483c7026e22fc44588c1102e2ac400d893d14322a1c2ad81311a6e03ea098c1df04be1b344a78a95036a1644272833081f7062c59e876d07ee2cf41ef88df001101161bc88b7155a2fac1d9825f06a63c2409b801b0d96011409880fb150e1edc59e8165953206f207dc37906a63c24036878b0bae03ec2ea85d706f20d4c23c874f02362eb4786845118c904c61d9892302c227cc08d806d0e9e219c4f440fb9f9e24ea022c379116e2ab45f583b304be3c240228161067a2a1a022c379116e2ab45f583b300361b2c09b825f1e1201b43c5835302221754022406d963e1ec44f94045808a279c4f9874f0f5232d4148404584121ec40de856f0fc100fe48c811b12a9006e12f8379000204c401f8165003604dc7848b1f150d006e098800101f617f40368165003601140b689cd14ba29541e0888913cd05b6082821a81f704c43c8835d003600fc022800100da15a4297813b04be19941bc834917022ac445b874d06a62fa408881b10a7e026c22e805b0abe1ecc43c81f50bea03ea0b2c131008a0004036856904be19941bc85d70f523ab40b24131800201b409885d7008a15a412f866506f205943978867007e31ca0b2c73d167214f4088844b14d504c6000813102ca05b400d83c113da27cc4e08c51036e203a0b6ca7b02ca276c000801b07660ca45438b9311c63a0c62888f51e1a06dc2c485b103090596098837902c200fc5f54161876a2e72098c03f008a0e4c000820900da15a412f866506f2006c1ae83b3083e0bcc14780491902059207dc0fb051d02c6151800880db01b405887930f421e440008045001204c44f98a8704120e4c18b413180122cf4098816113e904c609881bc82c32be43b685a1189102c60368001008a097c332837906ba02c414782fd02da00240b0818913ce27844f6870d1e6e15bc4a840b186ba01b400080450276097c332837903f603ec45b88bd15621fac32280b10e0e11840bb87dd1f1103ee1ae8001008a04ec12f866506f21d3454b8ab1115602c43818707095a119407d41fb80da000417e8009031227cc4f686c301ae10744f34189808a000410482f300360ecc1c9841682db299c53089e90406035c3db876a82c319941bc8551152e2ba43a640fb89da1f740bb40b185fe02c2076c309001102e63998e0f063501b60368a830002011405c89f304120e4c0fd80088173296c53380010cca0de405c8a7904d628b42268dda81730114082800101720ecc1e083b5150e3fa4076859f0b52330c371878b0bb617ec00486ad11d503b62b78527167e1ca43c386e30dd2330c0b683e0817300043d6801b07822a1a036c001008a01b405c89f114b215bc2d58105140e059c0768d4b0782006a076d0030ed102e602280a1867629da036c0a100021ecc12f866506f22a5c0de88970b5620b44598beb1e120ecc1e0806c81430a0400087b3167a0a440de406d93da01b44e940018002) (ReplayFast.packedGroup 6 0x25e2198c9f7060e14aa18dc5090a3209aa18cc10d0496397218bc72f05860ac40ae4307837e0c1c1a243158026002c1894309937a0c2449d4313816e22ea187c1051f550c265338e5f14590c1e125815c860b092c44e424f8ea2093a0fdc1fb0c6101de07f899a801301dc0044297852e0022181c31900110c0675c800885530aa400442f19f960022176c9bf00110b464ab800885670acc00442cf9cca0022165c70d001102f605e800885933d5400442c786260022161c9d100110ad624780088563275400442af860a0022151c71900110016002800885231c2c004428f88120022142c6e7001109fe37b800884eb0fd4004426b9f62002209fc13f001107ce0f9800884d33f94004426196760022126c7bf00110916342800884833b2c004414d829a002211fcfbd001108e665d800880c301840044233949e0022118cb970011086e7a580088433245c00442139ea20022104c73b0011081e17680088407090400442018d5a00220fdc8f7001107d664f800883e3326c00441ef981600220f6c90b001107a66da800883c733fc00441d596ee00220e8c78d0011071e36a8008838b2de400441bf8dba00220dbcb2f001106d6163800883631ac4004419f8586002203ec07d00110656158800882db2ad40044157859e0022041c08300110206040800880f701ec00441518d8a0022096c2cb0011047e1688008822b08cc00440ff84720022075c315001103763aa83a4802f005c54140b5870e05da00bc0b501fe047c00b89f1071626ec3aa83290722387457680eb022a393c01080d901ba2994479859b0e8103ae1c885ee816b03fc00b89f11372296200bc0ff0eaa005c49c811f016a25741c081dd01d629641c38329137605440ab85ab083a352c09683c114ca0624073834502da142c7274189823615540c2c1431f3a1fd20b6c5ab068a149c5088247048a0d620abc15101fe0ca452c83ff023e1ef453b81e3048e055c28d834482a303fc0b68a58823f054408f41779bba00220a8c151150505a6222800882a303fc3aa8169150a29640bb81510efe06147e18a77015e142428c81ee830b040407f415181fe29641948755074a05447df81d7135d05460b480ff022a2a140a8855b0f4603ac1c389bb0652296405a895d03ba0dbc43281850e521cf4532811b032a2a2c0c48ff318010656075816901fe04541c389bb150a1cf4532811b0e4e05442ad87a30652296405a895d03ba0dbc12383450962039c4bd8a2a83132a2c3648c0101ce28420c2c755074a23fc0e28bc50a0e35341158ada822b2a1407f8755016a27c469b8a591ad204520b4c77301fe1d540b483ff14b205dc3de8d47083905de07f816d8eaa35a4004416981d60e444f840eb81d6296207fca5901fe0e440754161848e220209ac2f108b103fe53b8a5913e205844eb813501fe047e00b893881ff02d44ae80ff13761e8c1ba8f571082223c41f882f076a091c0f283ad0ab60c343a68a8314ca047c1cf85dd02d223ba07fc73f01fe1d3c541413593e2091c0b089d7016a2574542813513760e1c4bb8fc3020a09a430b8ee312721d141c086db14c904d61dd87a3016a25741d6837500423d5c532883f10822ab44178aeb111e0d441a7839f0ef21ddc08881690b8202ac09a874d0a92156c7a48af7127105864f880b512ba275c1d68161150a1e5c1dd801712720e040ee8c1b14b220fc0758aad15d60e1c3bc89bb0b820c345328a770ac20ae47a4897482c3054454140eb968a2b4c7e180ea82a31d3c3d48a9914b1005e1ca8a47002d04fe30e87fe81ff004431281511f8502d607f80b514b103fe1c880fe80f301e4004411789661b8207fc36f070e26ec5418a59021616dc07f87551faa393c26a8c5c81ff27c452c85b7022e002407f8a59021608fc6c8817703da32240dc8210822f03fc49c8a591ba2042c2d6821b14ca2a0c0ca82eb1456045c4eb900f155a22dc5f78cd10cc622140cf41179ba2042c1948fa31faa3efc0cf824502ba036a080cfa3001102d605a8fc0802f2d14599801681ff03fc00440eb9c9e0d1a05acad31c9d01fe2b2807e81670abc004407f8a0e3864560849b084d016e164800880af166c51f845500ce141405a8bcb0ef90116213852880871b4400d40419eb20022006c01b04be19941bc80410e9a1524022800d00fe27cc53c891314b604dc1da882510522ab400488310faa1f9c41f86430896016c0218a2d0aa2118c5338b11051a05b40e385ad150e2b2436b83ad03a20e7410c8056808709340828439017227ec0218e3507b218d202dc5490aae153402d407f801a01141bc866500821d3400d807f13ce06f452a8137155a002441f824d0132155c7ab8a211592359407e8da90dba237204cc7a917761b4452e407f801a19941bc80410e9a152403f85ab020a37dc044c009020a1b74080834480ff19941bc80410e9a155c00680450a92041403f89ed12a2278203fc00d020a19941bc80410e9a153409b8aad001220fc7ab8ac90d2606fa006c0450cca0de4020874d0a9209ec1a48399001a248c497893b026e3eb423c8aad123220fc02a400d8cca0de4020874d008a15242ad847b0aaa0034269821313e6296c0f883b505fa16b455781dd159101b60c68a5c801b27b453c8a55001a289c530879b06c101161bc866500821d34022806d126a)))) (q (q (q (ReplayFast.packedGroup 6 0x129c3a8875309210b661c087911e5e302417e8bba85af1eb44c742a1839615b421c84f90cfe3e1c5e883d314c61ccc222427d8ac6141c23f802d08aa192c2e081110bee051c26d8c8284e7175c4c740578ae2015a0fec0e3020a295202fc7a306f200340fe83b5107e2104556888f06a20d3c739811100be289c52a874d0a9a08861fb8a60840b1ee4190416f85b205bc1cf41a98e6e0c1a0d3c5271bee0c1a0b8c5090ade167c29340bf8eb606540f8816902ae02fc2a240c98e620d12040c345065a06fc2ef876f15f21ea4064807d010216f425185830582186c174878e8193047c68c82df064a0b040648499094612ac2de414b834e000a066cf47000501fe0d882ce80d301fc32d866f0cca19ac0a581a9040a08845738a2d02e21ed433e86b505c210fc30c80cd00d108860cd83231765083e8018ee1150508164f883af13c107665338021137906a633287fb029701fc4f6866b14ee29e4099c7b507b1014616b85070ac619d4028408b8b4e000a03fc65b0cde1994335807f0266022c513898f14f2020e1938a5514ee12d404187530b46052a041c4370a9a29541738083118e1d04225853510e2233c68681c513a5020e1ff812f086e29541bf8491135216cc2638fbf13a61b6c041800282ab14243a987a4811704cc33586650cde196c0cd8801011628ac54182a10ce62a0413e408b80fe04cc4008665033612d42978155011610e432882a11dc208f40ae84090f4a161c29541558cca19bc32d8457145a231c33e83a105c104ce09981550cd626ec33789ab0cca0da44de4155826601fc4c7802102e21994335808d02a905c6337818715cd05561428a58826701fc4c7866b14ee26dc010812b886e29e203fc98f0cd61994337879706fe04cc230805f02aa166c0958a55144e29dc2838563005a05c410785c10b0a2b344e98a79044206a403f412b8266055433586650cde09ec0958655145504ae332819b026605542cd866f0cb609ec400812b08aa1e04328412b8336166c13d8187145a04ac33e86b50aea10fc3c0820504e6191c1df4187886e28b20aac66b0cca19bc511842314c104ce0998a670cca04cc530866b0cde105451141338cca12d4335866f0cb6055409980d7030e2b9c095867d0aea0874019899b120e0fd20c3c6650cd61052099c4b514aa289c53b8507086e158c52b802d05ae076433a813315fe061c018849e82ab29e4332865b04f62004283846308aa1bcc0aa44638cde28b2230c6650cde09ec4d589b3136e1d0c4de444f80be0f041a743a188721f620dbc66b1506199413d866b17ee066c32d81b704e22eca0dbc66b14b1008e12580e3004600a40db8311180a016a047c08f1459094e2e983a10b29023e2ad8d8b02762b142a4844f0b56023c2d587d904a5113e09d8ac51b16141c2ad8549144e11162d48ad4887b274c53089fd136d10de3d983d8837719944bc402787fe16c42db87bd03762952012c735004a009a085c10b0005108628385631d8d105e21c81cb00e90e3e1ff8f191f160ffc78c8edf071e0c9c1b78338871f03c47b043399dfe0d0a0ffc1ff00050cde516865f14cd03de001815d01ed0cbe121865083b7035c23340f38872076c079850b1bcd0c6e2d68002862f0aa400142e384d20e64241840885a324ec60a8a668007000c4ac42b3854e0e3a14cc42f117a1fac45f880519e20ce2001c95f0006254c058829908260b4214cc95f04e2254c06b84671966185416781f5097a227a14bc32b17090a566cc84088007000c4ac41c58a120c5a09fc2b3052a04fa01fc72f0635000e001827112bd000e21e894712a607140018945020a1024262816905322eaa001c003128e07144a18375159222dc556843d0842105c00683b5127e0d441218953020a0434204803f000a0cac30b81ef1d3e1cf439c4003928e07144a18375159222dc21e842112a62584171800312aa0f5c08284090a0e18d4318832b052e10e429089a71289071621e80e7128e10844a98417038a258417182cf07ae10dc0828409064e18d431880051592246421784390a46148432d88b7118222fc4a68aeb0fae20142ae8297128a349c1dd895d056a1de42e0893f00b239bc067846d039a136c305429787ae13143ae82970e710b8e21e894705c6254a0e2c43d128e254c0e282e38c2e10220e2c953059e1cfc1eb8409064e00140f78e9f0e7100261af832f0eb61cfc0e281f1074e0b8c00480df17c5060e272855708d901ee19b83a5074e02cc0c1817f014a071c157807b023d10f64a9895f037e12dc13884bd113e1cd4167443792a60e041bf8375123224fc4a18105048e3d9a218c251099d10863c887a30f421e5c4af895d0f7637d2148c101052210220cfc19f1f7d105e4af895912a6066c06b84bd04e20d3416784670a4606fc44f4409820a03e408680b71f550fde2838a5687eb143c324420d892a08321f0c2f51ebd0f7e3b386830e4610f42de87e518f5040e0818bcd1c1e14a47cc8da7023d0f660de82810ed61d443a980b108ee16cc70243c987220f321dfc87b0e3901d611d8074877b04341678735096d0e2e059812c82df05bc3fe851086c30c244bf40bd884202f420c435d802e25f218ac01506290d4e3408ef0867b10ac213833d1bce23721a6c3d704e218d219ec10511b90b260df8b330592227219dc3d7091a) (ReplayFast.packedGroup 6 0x8fe1f8898e847b0f9c4c7423b87ca263a119c5dd131d086e1ee898e84331dfc4c7421387c6263a104c783131d081e374898e83f71b8c4c741f7858a263a0f9c3ed131d074e3d7898e838b1e9c4c741b18f56263a0d7c5df131d06b63ac898e832f1d5c4c741938e7a263a0c6c73f131d06262b18ad08077156401d418387821032034c28700d105ae1bd818882af1e4c493414d86fa097209fc7550909045608a813e80c7018c137414586e60c3201bc55b006d02061d68080826f19a40c141218ae2048208bc23b03f501561ba805480bb1a0402e40f38e5614e2003c50b000d033e2ae80ce81e31e5c68a40e5866a0ac206cc371026d035607581f280ff185403f401d8b420072069c329038900463978010817f1aac35040a9870202a2047c55d011d02e61bf838e815700044f340a986f62692053c11b03ed026605c80f280c7018c450852f08ad02061dc816a80f70bd41db840280e7000409d802f059d01c625484f080db1e843d18a79086e29da032ca61136e274c2838745169501862cf8cc2805f05440d88314805316cc17640278f52263a00ec7b717c9002624c8a628003296c0178a55001226c43d1801d0002273400689731c2a24bc0f586ff048e06f41ba8027131e1d3c3d38a590cba11bc46088bf0526211444585971eae303c0018a210d0601c2000ca5b065229540de8027131e1d6c00489b106ea00bc3d1801d0f4e296432e8029107e21045568813111e1d342a486ff0a9a0b341ca8a5112e61cf4000825f17d618ac3658e3d07662e64117850f0f1e0d1407e8b0e80530ffc013898f037a1e9c52c832914aa1d6c00489b106ea00bc00e806107ae0104262802904e208fc05f800304f2165c0f287d11442019466283df032e03941cc4065801226c41ba802f0f462954013898f0766151420582f305fa25cc341806480c3081c10d83f30b72084c46e4009803a2954013898f00da01841f682f10011018652d81bd139a2954013898f0e9e1e9c03983ad0526000c19383d7096e01846b5407380da25cc52c82fd003a19941bf802f0bb23d7449740718e9e0fcc1198261131501b61938a55070e078a00ec01d0fe22952017ca5b004e01b200ec027131e00bc00e818d14b500be52a819b07fe0dbc1bf8375070225cc0de89b1125e14cc193802f0ddd007651085570f46009c4c785df14aa00744b9807114b21394334874d04860a8c14c88f880e3295400e820912e500765108a55033601cc00e807101260a0c706407187fe28843378e7300e629640de860f05fa22f43f586770d46007413d807114aa066c013898f07ae0d341cb84470062055c020808080e7009c4c786cb058a0e8c52c401d894e39cc46088170cde01ec00e80730379007673988bd0fd622fc402866f0aae29540cd8027131e177c12a877b07f2296422584e5074619dc00e82db0d1e212442886de80f7295417982fd14b20a0c04981170e3901ce0388a5503360ffc145822f00e6183c360863509761dba039c6b70d0d01c652a80d714b500a6059834a804f0ffc52d8073005225cc0138071139901ce52a8027139a0bc403d8027139a00a4039897280f700a44b98a5b004e27343aa877307fe04ec0de87bd01d610942468101050234043b7811f025a080c26180850166038404a83fb00f501ce0438a55065232b2038c32914aa091c1a28247047e0bc40a6880e805300a452a4069845e0a241bb834480770164731814701a600ea014ca5b004e27343b983ff037a00a43de8069065208fc178880f0b42075c1aa4069837a0ffc3b980290f7a296c01389cd047e010413a880e8053009c4e6802905e2000a014ca5b0d6a009c4e6875501521fa40de8329086e00a407085970ee601a41bf827b0f2e0ffc0f28041098a0f5c14280e701e2074c06c8399010e1bfc1f583e907560d242378c010432029415388c1117e22f403880a705a6200c44581930a9e06b2014c27b07fe09442dd8d4f005200c431b8717023d009e52d87970ee60eec05583ad000602640438a551c2a3d7406b8467055225cc4d88073004d026605583ad00060ffc1cd81bd14b602644b9848d14aa1dcc06b82a907e616e43de8353092102ae1ff839b037a0eec52d87970ee603543de81af07020264604855b12e620fc4208aad15d6223c3bb8b910e9a294452a80ab028a31b41a787351e4e26c20d7c3ff037a1dcc52d80d50f7a021c52a81af12e605146368481072a292c39a8f6d11b906be52a808707fe06f43b98a5b01aa1ef41dd87971f5e01ce06b800d00e619f42ba819b14a200cc11e859b1392237206ac1bd0776296c3cb8bbb05b211e452a82df06fe03bc17e8405107e2ab44178aeb1a5606bc1cf857f059a0e244d88bb901aa14c42e742df92e6385423c42d994b60e6c04c897314aa0e043cb82d911aa211468a831685b306f45dd8d2708bd02661c08a5b139a0eec3b981bd0f2201a416f82d9107e2104575888f1a561ddc5f7846f0b821b2c52a87d90a92156c4218099094a229216fca5b139a1dcc1ff81bd075a000c16f86f50f7a0aa452a42df87fe27341d6877300d20e0452d83bb037a1e444ff88fd14b22eec14081eb0ab61d3445b88c1117e2bac422888b1a561ddc68f89811a662b8c36582f305ea13f443e82df0bf2136c38e8a55012619fc36b8ce514410b7e2cb859d0ede)) (q (ReplayFast.packedGroup 6 0x1e5c1ff813b009a01647318d4f028e063c11781b30b8e088c27d803a810f10dc2d585270ade021c0ee80f1166e275a05fc9c71ab60eb421b80ef1455022600083ff0a92023c0ce8105034e02242d5401380021e5c0098437050225e44e9833b00ce0e1c0758d5b075a26dc0968129107d004e000879707fe334400982a9169e356c5fa88408113155c513401386ba3344000879707fe004c032849100521cc40448087011e07743a688c1108a1f5c0788e1b138e270c4b389a3009e09a2032c75108a21072009c0010b5633443cb84970a12375c2a4856f0ac21d3404388b711822ab442280f112ce273c13289a2800f015c0088a7900021e5c1ff87550652004c16180d30052112403280bf19a2039415485ab083a0224062800708a2021c56280e11dfe12440ee874d032a339c460884508160bcc02d8085012e3c94212897881cb1d540148f131992114424840bf94f21d54000801306520a047df85a301ca102419d83448027004461b8a790eaa015c0008797002606fc16580e5010e168c04781dd0ede1d3459b8281118228ac3eb805080270ffc53c800105861d540148065002211240698c3704f60ca402b8797081203847498bdf066215241ac80130b2e1d340f2824108a222dc45f81c30ed62bac44582a90bf20a3c07684db09be31dc38e406586521d5474183a503e2075c41e849080af29e41e089b7076600047b78755069e0ecc7b7832700020d141938755074a087c741824b06be00a4070883d002501460828149010d0046028842514f20044028402d869e0402008c02d002200044db802114c2158c283822500ae0e540334057936e0f04000879707fe021c2ad81eb00ae04fc205819913a63164179848d005209a41188409092205a40328cc880af0f043cb883f15de2102016c011000210944db802114c2158c02b802c81070cac0414067968a2b4c2048dad01c10046000856d086e16ac41d81551516236403380110f49019e000856d107616ac3548a61024a26dc1e08067010e07740b580e7017d019e2b68395020a019c051813882ab00040928437002e20ec2d5856d0f2e02fc07381050812021c11a8b4503ba0e1c4db803f04d605540ab8a610aaa2b5a0abc9b70782021c00083ff0ba6055c2ca883f15ca03c40c489d30e4e07c413381811e4905561e080010d5205ac53040bf8b5615b405f41258b5615b408580bf85d637dc041c235068901460288a7880cb0a041544051817e021c000897900a2230445f88450fae222c0928083030629842b18507044a04fc0cc8064827f0eec07882df058a0f42032c00114c2141c4bc80870ab607ac0aa879707fe274c62c806515c60bcc1718d470e8a0c5c7df8169027e08ac21686a502fe0a4c72c406593a600041d983c1074a08ac032418392f2014445b8aeb017e021c45f888b024a156c0f5815514ee1e5c686854f0332165c24540838ab607ac0aa8a7700021e5c23f827d010629820aac3ff0dea2cdc15483b3077606640a089d2824b014445e87eb116e2ab44bc80bf00021e5c2b684370b5620ec20e8ca314ee1a8c17e87030da21aa446c8183064e12d43d28155024a00fc20441258b5615b446c852d024a26a20c1ca61010e00041ff8399136e10f40c185ee80a325e405f808700021e5c15988ad00a215b421b85ab107610746518a770d461d3417e87030aaa1b4410e405192f202fc04380010f2e156c3a6865b0cd606ec0db808314c2158c028802c8107008404189b6856725e405f808700021e5c41388910566156c3a6865b0cd606ec22781b7136e01440418a60856725e405f808700021e5c2b684370b5620ec20e8ca314ee1a8c3a682fd0aaa298435480430da22bc44db863f0b821d142258c84843b1aa4530412585d620ec20e83450d2a08741fc8473071902fe0008571020a059c1ff81bf1ec20c640d382eb01c216cc16280130ea211443b582a912f2004c2288797136e0f0401081251ab60eb4006883f017e04a641782b2824b004c00083ff14c2274c0948125038e3c941498ed503110d3e0f884088293039c08581dd019d050e6d3814a809f039c20481490286085402741ed886e29e4000856f03d90d2e2918e9c866b04ac38d86050e390c960ee831a851309cc0c98288864309cc0c9833285a706341694317864e318a18ac5610b36240a022c59f0ade04140058015002610ac022412b850604aa186c97f003626f2183c56f020a2202178cf4313e50bb611e823b014902a60548f1512450ba649a838113d90a9639082a509fe01aa173ce9b13e50a6618a8cda840b081477a891e840b0de41bd891a812b025c04a829904090b860d7872d035a065c1e983628183030428142df80021e5c60d810b037d0b6e4f8843713e50b66226855308d10b4e0f98274859b0654072817d07550726073855318b500b628383f7005a26d40e48167052506962e08286826b0a2409a82868317062c2df410f8316043a042c18b0109000e0d2800280f301e4001407d80fa000a084c1090005041e0838002858b16dc00140f581ea000a07ec0fd00050ac62da800282fb05f4001417b82f6000a0bcc17900050aa63b987bc854f1dcc2f442998ee60ff2149c7730bc902763b9809c85131e144c742878f12263a13ac787131d09be3c5898e84bb176c4c742518f62263a121c3ef131d) (ReplayFast.packedGroup 6 0xf41a0832d1139008e53c8003026627b2007ca79000627b4099800313da019407f824b113a003c4db8d5101f22952007c02d126a156c53c8a7700463fdc3cf897907061d344608817116e2ab403280ff04962274068822f03be021c505890900b601b403b800f007e00ec4d6407794f206644e9800313da06c410d814080db019407f824b113a00b449a8a770f3e29e40118ff714aa03e402d89d301a6156c4bc83830e9a23043eb88bf03be033c704806d144e298402185631882064c5c7406594f229dc0118ff712f21e7c016893503be156c00189ed141624246af89b700be23043eb881714aa019402d89d305860afc44e405b9212282c53b879f14f2008c7fb802d126a29544bc805f11821f5c2ad837903be013445f8805102e22dc556800d10160f1c03680e9007e051c01d81110236114c5308bf300b500fe09e803e80db29541bc81df0ab6033c6008e09144e0444110406586f2013410a81bf01ce0aac60082f704b6044c3e0828a805b000c4f6839316620b1c241889c8047000c4f68a79072207f4071848d02ee0c441e6802d065a043c10184510045017e53b879f000627b40368a550ab6019402f406d99460de43a64065865a0cac44e87370ab6155c52a89351c1e289a02fc1911269016e1fb8a26807f014c056403b929e0bfc12b8d76805b2b4c1a3833f021a0cac44e402984160c72013c3b30059001e5c982430075000e52a805f000629e400380f114ee2a8403683ff020a00a4204893505d20cac241803f03ba01944bc8425022a26dc7028cc90b46009c02d89d3075a3d5c0a2883f14c220bc5d382331e9d016e02f8105126a29e40038aa100521024195848301e229dc001803f00ca25e408a8e051992009c2ad8425136e077407f83ff05d2039c0368291032a07c41d5865d047e090c104821915ca068c60082af014a08a408d805b14c202ec23a829e80cb24d40ee8aa100520ffc13d8399031a1ce430e8e051992009c2ad8a9d166e0eb41d981f113a5017e0018a79000e03c453b8aa107fe06fc02f893514aa0774005802904d20d140c6822f0676068451382eb0ab62a7459b83ad0766274c1af80dd093a067a02fca79037e000c00380f114ee2a847b082c9136e0dbc1ca897905fa00040d4802900ee381422880650ede1dac08485970fa2289c2b88e0f113a017c4e981c70766082410c8b3718fe1534530405f875a017a03bca79000e2a84000802905920e544bc800301e229dc2d1817117be2cfc08481230ae22a7422483ad0586274a001ca79000e2a8403b800302061dba03bc10b14a9000e53c849508a238140038aa101161d9c092893514aa002c5ef834500ee06d40bd8002824b29e40038aa10116009c091810901e229dc70b8f6112f226dc59b83b513a60ca40be8b98824715240b38a54821329e40038aa1039a07940f5893501fa06fc084814b0ede01f40da8d531139042653c81e502070b14000408b8ed61db4786845101163812078c1c507b103be0cb828681db084c0c6827481cb1cd468180728133026453c40e1945a0ecc52d80e1137a02fc016c3c1005903860708727031a3a2400340e1870e30342048e1081b7123401680bf031a0e1c4bb8c0d081100b65c9802c8173048c3e4844d04b2085c14640898cfe10e40f44087809a2ffc3a64073865a336202ac273050d002e39b83ff015604ec195832d06260224043832707020ca439a824b0016110c1678073069a18cc14183650b3e196c74a874d13b226f4460884500a9002e09d832b065a0c4c12580870172165c19383ff0156102419487370e6229e42d585b30b460b14003800b1a9e114413d876b038a0d741c089d30fa226dc1d687a307fe02ac0a287d9044a158c53040bf9fea276205cc3ff015607ac19240898a9208940474087810e0cac1ff80ab081204ec19683131dfa29e2043c0870f220ffc055813b06560cb4189840913ee11044cd843b085e1cdc24d85491dfa0c9c1c087310e56001c01381c50aee33443a688bf100a1dbc6a78451002e0a64119859515ca151c2258ec3144d021e19583ff0156102409d832d06263bf453c87310ed9019e084843b13ed015e02c879f026e1f8c23d403b81660e92019c669145a1974335897f14f20cbc52d4013968a3f1a008c1791185001e53c800700020dbc03380b8800f29e400083ff0022015c00382c50216004c2a4808f140e14b40ce876f1b4e00cc0ff814a8027000408582c500260ca47df80d301b5004e000803b0026289a01dc10b058a021c0448a99035214ac2938da700750226398872f01b5021e162841d0ee2281c15b803b8c0e052a009c00102160b141ff89d30076004c0ce80330ede1cc43978a07068214ac0ac81428067000416283ff00661cbc284876d025e0aa2019c10b0a56149c5088da70892052c0198159068d00ee0008797107e2104575888f17221d34739865b0d3e25e4530859b1c22141c4db86570e5a1cd406d876e802707ac09d800102160b143cb83ff08160bcc19881a91b4e052c00181b90422025c0098a110502112415481d080271dbc3a8816c800f015c0088a7900021e5c1ff8007002630dc044874d118222fc42287d7102e222c0f080bf00a206a404381e51ab62cdc203840b1386275c17982f5050200ec0ce8f61134600844e7856502063a4a01dc1e504f6))) (q (q (ReplayFast.packedGroup 6 0x5e60c48179038f04147b34179831225fc51689f30f2e24ec094c47b11821f5c0288d4e80c712d41c38062821f05640d685090f4900be017810f020502ee08680ba821f065c0bc810e820704a414c8103018902ee07c80ba838b007c0e1c327070a05fa001ce3700050706411800281cb039400140898112000a0dec307000506ee222800283730a84001402f805e000a012c025000506de1078002808f011c00141b586a6000a0d9cf21000506be1de8002834f12f400141a38842000a0d0c4170005067e14b800283370d34001416182c2000a0ccc4b7000504860908002832b075400141918786000a0c7c271000506261eb8002816302c40014187859e000a08bc11700050616238800283071284001418183b6000a0bfc1e30005018e0318002815f02bc001417d846e000a0bdc301000505e6113800281af035c001405d80ba000a0bbc1cb000505d6258800282df0e5c001416d8902000a0b5c2b50005053e0a7800282d324cc00141678862000a0acc19b00050016002800282af0a7400140938126000a0aacb5b0005054613f800282971c4400140cb8196000a0a2ca370005035606a8002828735d4001414184c2000a09fc24d000504f61228002827725d400141399f72000a09bc239000504be4a8800282532ed400141279322000a092c3230005010602080028247391c001411d83ea000a08ac2490005044e6d88002822337f4001410f942e000a084c6330005040e0a8800281fb10fc00140fb8c62000a062c635000502de30b8002811b1854001407f878a000a033c2830005015e3408002806710e4001402b8d06000a00fc0030336007c49d802b006625fc51680fb00ae019c082806080cf27cc54182fd0cde39cc45e87eb0cee1a8c001810507ae0b3c039834480af0a1400140338006041447d402b80060f5c082819b0a662f6c1ca82a3090201dc1a1401f803e00aa004c003035e066c04981f700120b841b189cb0e72115c28588ec8057000c4f9800b137a0dec14283d700563a54541865103ba00cc0478a2d0e9a230442287d705f2013c1a2405380063bf4039401f800626f40cd828507ae004c5418651097a25fc516801f035e00ec02b8061021a001446180730e7207bc0294061800612f40df84b7118601fc1de8efd02a2018202bc66b06f61e7c02b8bff17dd00ee00184bd021606fc25b88c300fe070477e401f80060f5c3288a2d00b20a14541866b097a26f41bd813b0f262fbc45b88c1117e05d43eb8817100a00ec02b80c3073601040e4801e80af0dec02b826d171610bc2cb80e7066100ee001837b0cd628b43c98bef1182205c45b817515d620bc5568059097a244c09d810b014a01040df83cb17723c2440580b7118626046c4811304ae006401d84928057042c09d802b0006066c2998bdb048e019c03ac00b068900ae00183d70216353a00fc00302760344046808f01ce073c6b683d7021a001462c80750006023c0e78d6d0336273c51188af08a6065402c8215045a00ac2348255003e088a03ac003027614bc2b0831508a6111421480c50b3e0d2c03a40c5818a040c2178d8d138d0296001810b096e010425e84af138a01fc77e80a501f9041e00183d70ca1040e001819b0ac23ed44e540c189720302034cc3d04460ca403440fd86ca331a078c24b020e0d1206fc3d1021a047206ec3db060503461c18379123d033e6a883851abe03e415687b71e0503260c38a2a818702dc4de40bb881222c2009c0e30722004a05bc9d9155a24ec1bd83cb05720b4203cc393027601e470a403d87223c5c5698883021a00f2056c1bd0f6a296a054c00d13b101e613d8f1705ba0d9c569830f02ba01e42138c4d004214a42b28f70814b042c15884410661022e1c8897e80f301e46c281908107042c071407d8766098c176407992e6049c4d840778656109a032c38100ca02a2036c11f025a01e403e845b0c19019e0418e75068901960c680c280bf27cc1718a5a80b7094401482ed1542094420d805b04de17fc3b640558326015202dc41b083207e41724053835a065c6614027831a0a544bb400f8aa6046c013810101ce0612003c18d064e2e4c0f9800f0586034c662835f000e07c405b873901be116415e836c809701642a98d131879011634884ee807f0ca417140378b520112016c27303262e4c14482870d9607dc0f9830c8047065c0fd8288801f2e4c169400394f2000c4f6800f0f6e0074127820d1c09003e00189ed001e008c4db8d51070a120c74c40238046003c0168979194629dc3cf800312120de402f88c10fae00fc07380fd021603d40838e99126a1bfc195803719c603fc0258511106e014c74283b10086274c1d483ce8097008c007802d12f2017c45b8aad06f205d41e38076807f06fc011800f005a25e402f88c1102e22dc575882f155a0de46518a770f3e000c4f68a0b121200fc1c9893500b62274068832d068a08bc03283c71016012c28888370762014c1e5898102dd014e00189ed14f206c4550808a8097014c025803a80cb000c4f68a7913a606640bc808b081e331202dc05b0652092c1a2405b800627b41c98023001e00b44bc805f116e29dc3cf8a7913a6092c1a280c900b60b1452a405b8e561cd400683790eda06c4670865700ce1a2a01fc34706820cb4182402d800627b41c88f171d32) (ReplayFast.packedGroup 6 0x94404d8a1512fe12341c88025064209cc0c9846f116e2ab4015803d00aa04d403e808d09321a5400c8447018900f600480210326005404d87310e5e065c1a1854708b2027c70f402b801200840c9827304a2005404d828904de1cc4397823d0686387c2a34025801219741bd8a67089a046c71d825500520ecc01286cb02c500a608d82bb04c900961c8848d04a209bc2e0825d0a760c2c43b829b083e1f5c55f40138722094432c802905d9004600a8a2d12da0e4402d400d86ba009403740038012008400180d104be004c3cf800d00c6002400a8abb0cca1e7c3a688c1102e1f5c51689d900d20ca45c98011059a21b2009c013005600c65418a5901ae17aa015c0090026006c3658015031204941ab811f01821c7a009c1b103a62a0a001c0031276246c0ad872b0791000e01080630012000c3cf8015157619741bd874d117e00ac1ad897f0116299c00480150136004c041817e805700544b6803d1441000e0048021002a02cc1ae813303a624ec4bf808b06f6123400f8123063e09540638e3b040e299c0018279032603ec0848905040210d446580b68047019c1ab812d023e00240e9801501360c8401184bf02860314160872d04760152012c1d3002a12341c8801f063e05140238153083e025c629806b004a0d0a010c00900420e4c01586d10062006c1638b31090622d2018c0210726043c2468031037a3852018c39300f2043a010c00900561bd400a80211356247c4de80d7006209ec1c18035031e1dbc3b585970f6e1f440ef8092806326f44b2848d0792313439a8d8500620542010c009005619743c980150086008423c808f06f61d3445b8aeb019a021403680d70f6e01fc00e876b049e34a40d98110810b00544b681b3138d01b600480430cba1e4c4bf893b03660dec5f789d9116e2bac0664021801200ac0218021010a1bd400a80950302165c036891b006a09b4049c093032901b600481810b2e063c0c4801507220f24188806d0e5609b40ad4095801200ac00a809b12fe004c19b8083079102160048015013625b451183c9007a020e2bc80f2805700ac0988133014100ae01589bb026626f2015c009014a006c36580d104f600540c48125010602c4541836106ae1ee408f80a70e3e025427b80ad005606bc0424083814a1e540048015157619943a688c1102e1f5c006825f0312020c0598069029600bc52c4069801224ec4ec81df00d102ce00a8a2d026628aa052c009002a0d740998a2d12fe24ec331848d03660e4400f81b502460c7c047837b13b209540528f091c762ab453388b70e9a11bc3c887950ac2141c15283350935029e004806703120d5c09680bd01de02cc0eb80dd013a21d2052c0df0011020e00480930312005400680a514b2019c1ab8107018901ce533843714c901be1ae843712fd0126004809b158a0c84024404784a20bb427f812b008d0126047892e8057002404d85610a0e0c6c0dd849b01ee047464885d306663cd43928252802b005459882c70726120c19e4015802a02c400a80630092070c004801502662964015815b123e1cac02183c9123500ae37f806f06de0dec102802b0792038c08a8d8480df002400a813314b219743ca874d116e2bac0764049805e005201cc0090cba1b443ca81df0ab61d3445b88c1117a1f5c3f5803900de1c1a017c18f005e069c0d781c0802b04c452d80090106033c128893b006605dc2b680a701ca057c533897f002a15541c185a9198602340cb812f01ce043407c851900e6230c39c80ff031a03144de86990d2a097c08d815504ee1b4c11d80490195033e52d8009010606e40728a830da2033c18640ef91ce10441c540ed80121b444d8801b019a25cc0d989cc81bf0bbc04e40cb84de17ec23e401584a203942b681770066060c623815701be1ccc39b872f0a16032c086814301da03bc279801481df11f41b5861081db002434c8695045a03b413a823b04ed03961c880e4814f15b428381bb02ee094419082730326121c1e982ed01dd020e098808312762a4407881c312fe299c52d89bd014e1e7c0448a82814f002412f83830cca1d3405388b681e30e4452d80e5891a05f407887270e5a1cd448783428107020c072897f14b600240198507024e068c07a810d01f226f446181c101fe050c0b484c11506062c02185870326067a072c02b01ca296c2b1813a81eb00cc28381270346158c11280f903820c5c2c3818b13c613040b3814281e312340ba40838106296c2b6831b0216055a066ce81001102de0d6819e812703d439a80b701e210b2041ca5b001200cc08581a90a560d940d18083019a26f44bf81d91966065c046801113b200343cf8a83036e053a008c1bf0652086c1a283a70496004203fc0d7092a23c2004c07f0126002405580b18f6e02c207ac32d01ea066203fc009015601fc031809280ff044c049815900fe0aa405841138126063c0c880d70ede1dac00481590312066c0b784bb069605ec2098112821f120c59888931dfe3792049c00914b501fe049807e820f12fc08f4057858a0602004c00900ae2852031c1b1016100be0c78187005e066a004c00900af06240ac818f030e0314017c18f01ae069c3b784270a4606fa00fc057002d002600f81c502b212d44f981c9064e0024087810700c606240e38189064e00ba0e4c10700c6)) (q (ReplayFast.packedGroup 5 0x12454e8a2d00b2198c533891308060bec00981190102051c3fc88328027002402c844d09a2024442688a7002e1fd442c804d0025005e004882f1562005c1ce401980122a7402c844d0cc62fbc5af814d118222fc17d8845100a34ec16c807108d5003e00081f30031001e004802f000a0034516800101360c84533844d00920624008801503ba009c4de800f000d0066008800117260d3c0204017808a18fa005c009001621143eb881708060ecc025401385b211ac2548432800f26f405f8028800b0014017893a800b002400a80110ab6002c0f287a3000206240178a15000e28b43318bef118221143eb8013075a066419f89d901ce10240a4810d000a3b445c9897f015e013c704816b03260be45324013801200443d1802f002a001c516866317de230442281e50002101c1d980db0006002400887a30cc62fbc460884503ca101c6f982d5102e1f5c45b8ab1142a244c2ad800b12fe017c02c8e6f1b1e021c1a481ab028e03a426887ef0171001e001802f002a00442ad800b03ca000422e80890c1e2a0c00983ad03322764204800702fa00fa009c00900221e8c32e874d1182211454e840701c225fa006c003031200cc0bb856d0342061405d8dc1020500060018009003200340ce801100020e040ee8013005e005c368897f061a05e417e803302e600e40c289d902ee15b406981bb1985005e0178a828027000c0048019033a00440ee87970702002c000800d002e1974009874d0a9204ec04740138012000c0098001005e28541c088b711822bac42287d71a4e386c4ec80b5020226f405d81a1011e013c516401380060024000802f142a19743cb83810ab6004c3a680bb116e23040be8aeb108a1f5c5168d271c36013c4ec80b51379004600180110155006600180ab002b015c01d400d800602ac00180090dea067400684370372023c00883810f2e0054329874d11821f5c064806f00a2018200ac009000600443cb819d070200340dc808f0dea0324331874d116e10dc212816b018602ec080400d80060674008800d0f2a0624044802f145a04a44bf4013891a01d2006c003005e0032008c003005e27ca006c2a700121bd400f806701aa04fc24680eb027a03f40da871b0a06025c04e40038386008403181310042000c4de80d703621db41278d051361000e010800304a2003406b8164801b002400a800d04f60084001847900221bd401a801b0d96094404d830906420a2439681ad031204da008c00904f6094405980311cbe04cc039802d0312008a006c0210006094400680d7049e3c3400e80131a510036004802100060044006865d0dea11e41bd80150092) (q (ReplayFast.packedGroup 4 0x41400581210312004401a8141006d001e0008105001615bc007400580020024005810502e215bc002827b001a10dc05185ab20062c5c0038b8d006a03ea006c0030012001400582db150606e404d80c9001a0c845338001001204140f38041137a0f5412f80d91bb213a2006c003001200040058a8305b60014082879703da0e24006400580020414005800500dd00460008009001605c42b780070272149c5c68035022e0572005c02f0015003e1ca8160801700040018015020a27cc0f2800f12fe002c04c848d1c220e5451682f106861f442cb8052801f000c000800913e61e8c08281e7001b010405489bc801700144bf4007800215c40ab4005801200041ae816d00ba123400f839503820ce403b81088003000c0028011000201941734005800602ac00284790012004400a81dd000a0004017800d013601241908a2d14ce198c226800712fe0d8402c800f13b20eb454e800b002620fc42087f71026216c02683e105b211ac2548433109e005a005c0090022001400a81dd00020034024802f145a244c04d832114ce001c4bf8361001e27641d68019153a2a0c16b8125031a0164331818907661004005886110ee0b6421780c5144a1cb40d240138012004400a81dd005e001c4bf8005001a000404d832106c2003c4ec83ad00f6) (ReplayFast.packedGroup 0 0x2000c05540018012000400380050dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h22 h58 h60 h90 h94
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,(R Z4086 u42 42),Z799,Z799⟩,Z1615,Z2467⟩,⟨⟨Z292,Z3754,Z292,Z292⟩,⟨Z977,Z4161,Z977,Z977⟩,Z1868,Z2686⟩,⟨⟨(R u90 Z480 90),Z3923,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1202,Z2058,Z2880⟩,⟨⟨Z641,Z3998,Z641,Z641⟩,(R u60 Z1413 60),(R (R Z2299 u41 41) u61 61),Z3246⟩⟩,⟨⟨⟨Z61,Z3550,Z61,Z61⟩,⟨(R u65 Z845 65),(R Z4105 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1658 u94 94),Z2573⟩,⟨⟨(R u71 Z331 71),Z3818,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1020,(R u101 Z1899 101),Z2748⟩,⟨⟨Z515,Z3944,Z515,Z515⟩,Z1228,Z2158,Z2910⟩,⟨⟨(R Z701 u94 94),(R Z4016 u22 22),(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1473 u25 25) u61 61),Z2358,(R u60 Z3282 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3616,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z4122,Z902,Z902⟩,Z1756,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z364 71),Z3864,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1075 u69 69),(R u101 Z1939 101),Z2796⟩,⟨⟨Z555,(R Z3961 u22 22),Z555,Z555⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2219,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z742 71),Z4050,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1560,Z2382,Z3317⟩⟩,⟨⟨⟨Z183,Z3660,Z183,Z183⟩,⟨Z932,(R Z4141 u50 50),Z932,Z932⟩,Z1825,Z2654⟩,⟨⟨(R u65 Z427 65),(R Z3901 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1161 71),Z2025,Z2833⟩,⟨⟨Z595,Z3979,Z595,Z595⟩,Z1384,Z2250,Z3186⟩,⟨⟨Z772,Z4067,Z772,Z772⟩,Z1585,Z2427,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3475,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z803,Z4090,Z803,Z803⟩,Z1630,Z2482⟩,⟨⟨(R Z298 u69 69),Z3760,(R Z298 u69 69),(R Z298 u69 69)⟩,Z982,(R u37 Z1875 37),(R Z2698 u124 124)⟩,⟨⟨Z484,(R Z3927 u50 50),Z484,Z484⟩,Z1212,(R u121 Z2096 121),Z2885⟩,⟨⟨(R Z651 u69 69),(R Z4003 u22 22),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 Z1423 90),(R u101 Z2311 101),Z3260⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4109,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2580⟩,⟨⟨(R u7 Z336 7),Z3825,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1044 u5 5) u22 22),(R u37 Z1906 37),Z2780⟩,⟨⟨Z523,Z3948,Z523,Z523⟩,(R u121 (R u90 Z1268 90) 121),(R Z2167 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z710 7),Z4037,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1497 u94 94),Z2366,Z3293⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z906,(R Z4128 u62 62),Z906,Z906⟩,Z1761,Z2630⟩,⟨⟨(R u71 Z368 71),Z3880,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1123 u94 94),Z1958,Z2802⟩,⟨⟨Z572,Z3966,Z572,Z572⟩,Z1341,Z2223,(R u60 (R u58 Z3064 58) 60)⟩,⟨⟨(R u71 Z749 71),Z4054,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1565,Z2389,Z3322⟩⟩,⟨⟨⟨Z188,Z3689,Z188,Z188⟩,⟨Z945,Z4146,Z945,Z945⟩,Z1842,(R u60 Z2664 60)⟩,⟨⟨Z441,Z3907,Z441,Z441⟩,(R u71 Z1169 71),Z2030,Z2841⟩,⟨⟨Z599,Z3984,Z599,Z599⟩,Z1391,Z2256,(R Z3205 u122 122)⟩,⟨⟨Z776,Z4071,Z776,Z776⟩,Z1590,Z2435,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z4094,Z809,Z809⟩,Z1649,Z2487⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3787,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z996,(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37)⟩,⟨⟨Z493,Z3932,Z493,Z493⟩,Z1219,(R u121 Z2109 121),Z2890⟩,⟨⟨Z671,(R Z4007 u22 22),Z671,Z671⟩,(R u90 Z1431 90),(R u101 Z2320 101),Z3264⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z889 u22 22) u26 26) u50 50),(R Z4114 u42 42),(R (R (R Z889 u22 22) u26 26) u50 50),(R (R (R Z889 u22 22) u26 26) u50 50)⟩,(R (R Z1733 u42 42) u50 50),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3830,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R u37 Z1913 37),Z2786⟩,⟨⟨Z535,Z3952,Z535,Z535⟩,(R u121 Z1276 121),Z2177,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z722 7),(R Z4041 u42 42),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1526 u22 22) u26 26) u62 62),Z2371,Z3300⟩⟩,⟨⟨⟨Z157,Z3642,Z157,Z157⟩,⟨(R u90 Z910 90),(R Z4132 u42 42),(R u90 Z910 90),(R u90 Z910 90)⟩,Z1788,Z2642⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,(R Z1128 u94 94),(R u37 (R u7 Z1974 7) 37),Z2811⟩,⟨⟨Z582,Z3970,Z582,Z582⟩,(R (R Z1364 u25 25) u59 59),(R u60 Z2231 60),(R u121 Z3136 121)⟩,⟨⟨Z761,Z4058,Z761,Z761⟩,Z1571,Z2408,Z3333⟩⟩,⟨⟨⟨Z247,Z3719,Z247,Z247⟩,⟨Z958,(R Z4151 u62 62),Z958,Z958⟩,Z1846,(R Z2670 u50 50)⟩,⟨⟨(R u90 Z469 90),Z3913,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u71 Z1175 71),Z2035,Z2856⟩,⟨⟨(R Z625 u5 5),Z3989,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1399,Z2264,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z785,Z4075,Z785,Z785⟩,Z1595,Z2456,Z3427⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨(R u1 Z817 1),Z4101,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1654 u94 94),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z322 71),Z3793,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1014,(R u101 Z1892 101),(R u101 Z2736 101)⟩,⟨⟨Z500,Z3939,Z500,Z500⟩,Z1223,Z2150,Z2906⟩,⟨⟨Z687,(R (R Z4011 u22 22) u50 50),Z687,Z687⟩,(R Z1445 u124 124),Z2333,Z3272⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3602,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z895 90),Z4118,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1752,Z2594⟩,⟨⟨Z360,Z3860,Z360,Z360⟩,Z1064,(R u101 Z1935 101),Z2792⟩,⟨⟨Z545,Z3956,Z545,Z545⟩,(R u90 Z1316 90),(R (R Z2194 u41 41) u59 59),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z733 71),Z4045,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1556,Z2375,Z3310⟩⟩,⟨⟨⟨Z161,Z3652,Z161,Z161⟩,⟨Z921,(R Z4136 u42 42),Z921,Z921⟩,Z1814,Z2646⟩,⟨⟨(R u65 Z418 65),Z3896,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1145 7),(R u101 (R u71 Z2000 71) 101),Z2824⟩,⟨⟨Z591,(R Z3974 u50 50),Z591,Z591⟩,Z1374,Z2241,(R u121 Z3143 121)⟩,⟨⟨Z768,(R Z4063 u62 62),Z768,Z768⟩,Z1581,Z2415,Z3341⟩⟩,⟨⟨⟨Z287,Z3729,Z287,Z287⟩,⟨Z969,(R (R Z4156 u50 50) u62 62),Z969,Z969⟩,Z1864,Z2679⟩,⟨⟨(R u90 Z476 90),Z3919,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1191,Z2054,Z2865⟩,⟨⟨Z631,(R Z3993 u50 50),Z631,Z631⟩,(R u60 Z1403 60),(R Z2275 u124 124),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z794,Z4082,Z794,Z794⟩,Z1603,Z2461,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3458,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z800,Z4087,Z800,Z800⟩,Z1627,Z2471⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨Z979,(R Z4163 u62 62),Z979,Z979⟩,Z1869,Z2689⟩,⟨⟨Z481,Z3924,Z481,Z481⟩,(R Z1206 u22 22),Z2059,Z2881⟩,⟨⟨Z644,(R Z4000 u22 22),Z644,Z644⟩,(R u60 Z1414 60),(R u101 Z2304 101),Z3247⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4106,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2574⟩,⟨⟨(R u71 Z332 71),Z3820,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1021,(R u101 Z1901 101),Z2753⟩,⟨⟨Z519,Z3945,Z519,Z519⟩,Z1229,Z2161,Z2911⟩,⟨⟨(R Z702 u94 94),Z4034,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1494 u94 94),Z2361,(R u60 Z3283 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3618,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z4123,Z903,Z903⟩,Z1758,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z365 71),Z3866,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,(R u101 Z1940 101),Z2797⟩,⟨⟨Z569,Z3963,Z569,Z569⟩,(R (R u90 Z1338 90) u122 122),Z2220,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z745 71),Z4051,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1562,Z2383,Z3318⟩⟩,⟨⟨⟨Z184,Z3661,Z184,Z184⟩,⟨Z935,Z4142,Z935,Z935⟩,Z1827,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z430 65),(R Z3902 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1163 71),Z2026,Z2834⟩,⟨⟨Z596,(R Z3980 u22 22),Z596,Z596⟩,Z1388,Z2251,Z3187⟩,⟨⟨Z773,Z4068,Z773,Z773⟩,Z1586,Z2430,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,(R Z4091 u50 50),Z804,Z804⟩,Z1631,Z2483⟩,⟨⟨(R u7 Z306 7),Z3762,(R u7 Z306 7),(R u7 Z306 7)⟩,Z992,(R u37 Z1876 37),(R Z2699 u124 124)⟩,⟨⟨(R u90 Z485 90),(R Z3928 u50 50),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1213,(R u121 Z2100 121),Z2886⟩,⟨⟨Z652,(R Z4004 u22 22),Z652,Z652⟩,Z1425,(R u101 Z2313 101),Z3261⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z4110,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2583⟩,⟨⟨(R u7 Z338 7),Z3826,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1046 u5 5) u22 22),(R u37 Z1907 37),Z2781⟩,⟨⟨Z526,Z3949,Z526,Z526⟩,(R u121 (R u90 Z1270 90) 121),(R Z2168 u122 122),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z713 7),Z4038,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1498 u94 94),Z2367,Z3294⟩⟩,⟨⟨⟨Z153,Z3633,Z153,Z153⟩,⟨(R u90 Z907 90),(R Z4129 u62 62),(R u90 Z907 90),(R u90 Z907 90)⟩,Z1765,Z2633⟩,⟨⟨(R u71 Z369 71),Z3881,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1124 u94 94),(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨Z573,Z3967,Z573,Z573⟩,Z1349,Z2228,(R u60 (R u58 Z3067 58) 60)⟩,⟨⟨(R u71 Z751 71),Z4055,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1566,Z2392,Z3325⟩⟩,⟨⟨⟨Z189,Z3691,Z189,Z189⟩,⟨Z947,(R Z4147 u50 50),Z947,Z947⟩,Z1843,(R u60 Z2665 60)⟩,⟨⟨Z451,Z3908,Z451,Z451⟩,(R u71 Z1171 71),Z2031,Z2843⟩,⟨⟨Z602,Z3986,Z602,Z602⟩,Z1392,Z2258,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z777,Z4072,Z777,Z777⟩,Z1591,Z2437,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,Z4096,Z810,Z810⟩,Z1650,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z319 71),Z3789,(R u71 Z319 71),(R u71 Z319 71)⟩,Z999,(R u101 Z1889 101),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z496,(R Z3935 u62 62),Z496,Z496⟩,Z1220,Z2144,Z2892⟩,⟨⟨Z674,(R (R Z4008 u22 22) u42 42),Z674,Z674⟩,(R u90 Z1432 90),(R u101 Z2322 101),(R u60 Z3269 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z891,(R Z4115 u42 42),Z891,Z891⟩,(R (R Z1737 u42 42) u50 50),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z342 7),Z3831,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1056,(R u101 Z1932 101),Z2788⟩,⟨⟨Z538,Z3953,Z538,Z538⟩,(R u121 Z1277 121),Z2188,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z723 7),Z4042,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1553,Z2372,Z3304⟩⟩,⟨⟨⟨Z158,Z3644,Z158,Z158⟩,⟨Z913,(R Z4133 u42 42),Z913,Z913⟩,Z1791,Z2643⟩,⟨⟨(R u1 Z389 1),Z3885,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,(R u101 (R u71 Z1988 71) 101),Z2813⟩,⟨⟨Z583,(R Z3971 u42 42),Z583,Z583⟩,(R (R Z1365 u25 25) u59 59),Z2232,(R u121 Z3137 121)⟩,⟨⟨Z762,(R Z4059 u50 50),Z762,Z762⟩,Z1572,Z2409,Z3334⟩⟩,⟨⟨⟨Z258,Z3721,Z258,Z258⟩,⟨Z964,Z4152,Z964,Z964⟩,Z1847,Z2674⟩,⟨⟨Z470,Z3914,Z470,Z470⟩,Z1182,Z2048,Z2858⟩,⟨⟨Z626,(R Z3990 u42 42),Z626,Z626⟩,Z1400,Z2267,Z3211⟩,⟨⟨Z788,(R Z4077 u62 62),Z788,Z788⟩,Z1597,Z2458,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z4102,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1655 u94 94),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z327 71),Z3801,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1017,(R u101 Z1895 101),(R u101 Z2738 101)⟩,⟨⟨Z503,Z3940,Z503,Z503⟩,Z1224,Z2152,Z2907⟩,⟨⟨Z693,(R Z4012 u22 22),Z693,Z693⟩,Z1447,Z2344,Z3273⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4119,Z897,Z897⟩,Z1753,Z2601⟩,⟨⟨(R u71 Z361 71),Z3861,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,(R u101 Z1936 101),Z2793⟩,⟨⟨Z546,(R Z3958 u62 62),Z546,Z546⟩,(R u90 Z1322 90),(R Z2195 u59 59),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z736 71),Z4046,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1557,Z2376,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z163,Z3654,Z163,Z163⟩,⟨Z922,(R (R Z4138 u42 42) u62 62),Z922,Z922⟩,Z1817,Z2647⟩,⟨⟨(R u65 Z421 65),Z3897,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1148 7),Z2011,Z2829⟩,⟨⟨Z592,Z3975,Z592,Z592⟩,Z1376,(R u60 Z2242 60),(R u121 Z3144 121)⟩,⟨⟨Z769,Z4064,Z769,Z769⟩,Z1582,Z2418,Z3353⟩⟩,⟨⟨⟨Z289,Z3735,Z289,Z289⟩,⟨Z970,(R Z4157 u50 50),Z970,Z970⟩,Z1865,Z2680⟩,⟨⟨Z477,Z3920,Z477,Z477⟩,Z1199,Z2055,Z2869⟩,⟨⟨Z632,Z3994,Z632,Z632⟩,(R u60 Z1404 60),Z2276,(R Z3236 u59 59)⟩,⟨⟨Z795,Z4083,Z795,Z795⟩,Z1604,Z2463,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z801,Z4088,Z801,Z801⟩,Z1628,Z2475⟩,⟨⟨(R Z295 u69 69),Z3757,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z980,Z4164,Z980,Z980⟩,Z1870,Z2692⟩,⟨⟨(R u90 Z482 90),Z3925,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1209,Z2061,Z2883⟩,⟨⟨(R Z647 u69 69),(R Z4001 u22 22),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 Z1421 90),(R u101 Z2307 101),Z3258⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4107,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2577⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3823,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1022,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2775 u22 22) u50 50) u62 62)⟩,⟨⟨Z520,Z3946,Z520,Z520⟩,Z1233,(R Z2164 u122 122),(R u121 Z2935 121)⟩,⟨⟨(R Z703 u94 94),Z4035,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1495 u94 94),Z2362,Z3284⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3619,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z904 90),Z4124,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1759,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z366 71),Z3868,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R u101 Z1941 101),Z2798⟩,⟨⟨Z570,Z3964,Z570,Z570⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2221,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z746 71),Z4052,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1563,Z2385,Z3319⟩⟩,⟨⟨⟨Z186,Z3663,Z186,Z186⟩,⟨Z943,Z4143,Z943,Z943⟩,Z1836,(R u60 Z2656 60)⟩,⟨⟨Z436,Z3905,Z436,Z436⟩,(R u71 Z1165 71),Z2028,Z2837⟩,⟨⟨Z597,Z3982,Z597,Z597⟩,Z1389,Z2253,Z3192⟩,⟨⟨Z774,Z4069,Z774,Z774⟩,Z1588,Z2432,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z807,(R Z4092 u50 50),Z807,Z807⟩,Z1632,Z2485⟩,⟨⟨(R u7 Z315 7),Z3763,(R u7 Z315 7),(R u7 Z315 7)⟩,Z994,(R u37 Z1879 37),Z2700⟩,⟨⟨(R u90 Z486 90),Z3929,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1215,(R u121 Z2102 121),Z2888⟩,⟨⟨Z659,(R Z4005 u22 22),Z659,Z659⟩,Z1426,(R u101 Z2316 101),Z3262⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z859,(R Z4112 u62 62),Z859,Z859⟩,(R u101 (R u65 Z1704 65) 101),Z2586⟩,⟨⟨(R u7 Z339 7),Z3828,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1050,(R u37 Z1908 37),Z2783⟩,⟨⟨Z529,Z3950,Z529,Z529⟩,(R u121 (R u90 Z1271 90) 121),(R Z2169 u122 122),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z716 7),Z4039,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1503,Z2368,Z3298⟩⟩,⟨⟨⟨Z155,Z3635,Z155,Z155⟩,⟨(R u90 Z908 90),Z4130,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1773,Z2639⟩,⟨⟨(R u71 Z370 71),Z3882,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1126 u94 94),(R u37 (R u7 Z1971 7) 37),Z2807⟩,⟨⟨Z577,Z3968,Z577,Z577⟩,Z1358,(R u60 Z2229 60),(R u60 (R Z3077 u59 59) 60)⟩,⟨⟨Z758,(R Z4056 u42 42),Z758,Z758⟩,Z1568,Z2394,Z3328⟩⟩,⟨⟨⟨Z190,Z3696,Z190,Z190⟩,⟨Z948,Z4148,Z948,Z948⟩,Z1844,Z2666⟩,⟨⟨(R (R Z463 u26 26) u42 42),Z3910,(R (R Z463 u26 26) u42 42),(R (R Z463 u26 26) u42 42)⟩,(R u71 Z1172 71),Z2033,Z2850⟩,⟨⟨Z609,Z3987,Z609,Z609⟩,Z1393,Z2260,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z778,(R Z4073 u50 50),Z778,Z778⟩,Z1592,Z2442,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z4099 u62 62),Z811,Z811⟩,Z1651,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z320 71),Z3791,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1001,(R u101 Z1890 101),(R u101 Z2729 101)⟩,⟨⟨Z497,(R Z3936 u62 62),Z497,Z497⟩,Z1221,Z2145,Z2893⟩,⟨⟨Z675,(R Z4009 u22 22),Z675,Z675⟩,(R u90 Z1434 90),Z2325,(R u60 Z3270 60)⟩⟩,⟨⟨⟨Z87,Z3596,Z87,Z87⟩,⟨(R u90 Z892 90),Z4116,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1749,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z343 7),Z3854,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1058,(R u101 Z1933 101),Z2790⟩,⟨⟨Z540,(R Z3954 u50 50),Z540,Z540⟩,(R u121 Z1279 121),(R (R Z2191 u41 41) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z725 7),Z4043,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1554,Z2373,Z3305⟩⟩,⟨⟨⟨Z159,Z3645,Z159,Z159⟩,⟨Z917,(R (R Z4134 u42 42) u50 50),Z917,Z917⟩,Z1799,Z2644⟩,⟨⟨(R u1 Z398 1),Z3886,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1997 71) 101),Z2815⟩,⟨⟨Z587,Z3972,Z587,Z587⟩,Z1372,(R u60 Z2233 60),(R u121 Z3138 121)⟩,⟨⟨Z764,Z4060,Z764,Z764⟩,Z1577,Z2411,Z3335⟩⟩,⟨⟨⟨Z260,Z3722,Z260,Z260⟩,⟨Z966,(R Z4153 u50 50),Z966,Z966⟩,Z1852,Z2676⟩,⟨⟨(R u90 Z472 90),Z3916,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1187,Z2049,Z2859⟩,⟨⟨Z628,Z3991,Z628,Z628⟩,(R u60 Z1401 60),(R Z2270 u124 124),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z790,Z4078,Z790,Z790⟩,Z1598,Z2459,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4103,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1656 u94 94),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z328 71),Z3806,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1018,(R u101 Z1896 101),(R u101 Z2742 101)⟩,⟨⟨Z509,(R Z3941 u22 22),Z509,Z509⟩,Z1225,Z2154,Z2908⟩,⟨⟨Z696,(R Z4013 u22 22),Z696,Z696⟩,(R (R Z1469 u25 25) u61 61),(R (R Z2354 u42 42) u62 62),Z3274⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z899 90),(R Z4120 u50 50),(R u90 Z899 90),(R u90 Z899 90)⟩,Z1754,Z2604⟩,⟨⟨(R u71 Z362 71),Z3862,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),(R u101 Z1937 101),Z2794⟩,⟨⟨Z548,Z3959,Z548,Z548⟩,(R u90 Z1328 90),Z2217,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z739 71),(R Z4048 u62 62),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1558,Z2377,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z181,Z3656,Z181,Z181⟩,⟨Z924,(R Z4139 u42 42),Z924,Z924⟩,Z1818,(R u60 Z2652 60)⟩,⟨⟨(R u65 Z422 65),Z3898,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1151,Z2022,Z2830⟩,⟨⟨Z593,Z3976,Z593,Z593⟩,Z1377,(R u60 Z2243 60),(R u121 Z3149 121)⟩,⟨⟨Z770,Z4065,Z770,Z770⟩,Z1583,Z2420,Z3359⟩⟩,⟨⟨⟨Z290,Z3742,Z290,Z290⟩,⟨Z974,Z4158,Z974,Z974⟩,Z1866,Z2683⟩,⟨⟨(R u90 Z478 90),(R Z3921 u42 42),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1200,Z2056,Z2871⟩,⟨⟨Z635,Z3995,Z635,Z635⟩,Z1411,(R u37 Z2278 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z796,Z4084,Z796,Z796⟩,Z1605,Z2464,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z802,Z4089,Z802,Z802⟩,Z1629,Z2480⟩,⟨⟨(R Z296 u69 69),Z3758,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z981,(R Z4167 u62 62),Z981,Z981⟩,(R u37 Z1873 37),(R Z2697 u124 124)⟩,⟨⟨(R u90 Z483 90),Z3926,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1210,(R u121 Z2093 121),Z2884⟩,⟨⟨(R Z649 u69 69),(R Z4002 u22 22),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u90 Z1422 90),(R u101 Z2310 101),Z3259⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R Z4108 u50 50),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2579⟩,⟨⟨Z334,Z3824,Z334,Z334⟩,Z1023,Z1905,(R (R (R Z2779 u22 22) u50 50) u62 62)⟩,⟨⟨Z522,Z3947,Z522,Z522⟩,(R u121 (R u90 Z1265 90) 121),(R Z2166 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R Z704 u94 94),Z4036,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1496 u94 94),Z2365,Z3292⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3620,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 Z905 90),Z4125,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1760,Z2627⟩,⟨⟨(R u71 Z367 71),Z3875,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1121,Z1957,Z2799⟩,⟨⟨Z571,Z3965,Z571,Z571⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),Z2222,(R Z3050 u124 124)⟩,⟨⟨(R u71 Z748 71),Z4053,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1564,Z2388,Z3321⟩⟩,⟨⟨⟨Z187,Z3665,Z187,Z187⟩,⟨Z944,(R Z4145 u62 62),Z944,Z944⟩,Z1839,Z2657⟩,⟨⟨Z440,Z3906,Z440,Z440⟩,(R u71 Z1167 71),Z2029,Z2839⟩,⟨⟨Z598,Z3983,Z598,Z598⟩,Z1390,Z2254,Z3198⟩,⟨⟨Z775,(R Z4070 u42 42),Z775,Z775⟩,Z1589,Z2434,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,Z4093,Z808,Z808⟩,Z1639,Z2486⟩,⟨⟨(R u7 Z316 7),Z3784,(R u7 Z316 7),(R u7 Z316 7)⟩,Z995,(R u37 Z1880 37),(R u37 Z2703 37)⟩,⟨⟨Z488,Z3930,Z488,Z488⟩,Z1217,(R u121 Z2106 121),Z2889⟩,⟨⟨Z664,(R Z4006 u22 22),Z664,Z664⟩,Z1428,(R u101 Z2317 101),Z3263⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,Z4113,Z864,Z864⟩,Z1712,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3829,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1051,(R u37 Z1910 37),Z2784⟩,⟨⟨Z531,(R Z3951 u42 42),Z531,Z531⟩,(R u121 Z1274 121),Z2170,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z720 7),Z4040,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z1525 u22 22) u26 26) u62 62),Z2369,Z3299⟩⟩,⟨⟨⟨Z156,Z3639,Z156,Z156⟩,⟨Z909,Z4131,Z909,Z909⟩,Z1787,Z2641⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,(R Z1127 u94 94),(R u37 (R u7 Z1973 7) 37),Z2808⟩,⟨⟨Z579,Z3969,Z579,Z579⟩,(R (R Z1363 u25 25) u59 59),Z2230,(R u121 Z3132 121)⟩,⟨⟨Z759,Z4057,Z759,Z759⟩,Z1569,Z2404,Z3329⟩⟩,⟨⟨⟨Z191,Z3716,Z191,Z191⟩,⟨Z952,Z4149,Z952,Z952⟩,Z1845,(R u60 Z2667 60)⟩,⟨⟨Z467,Z3912,Z467,Z467⟩,(R u71 Z1174 71),Z2034,Z2855⟩,⟨⟨(R Z621 u5 5),Z3988,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1394,Z2262,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z779,Z4074,Z779,Z779⟩,Z1594,Z2444,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3515,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),(R Z4100 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1653 u94 94),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z321 71),Z3792,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1005,(R u101 Z1891 101),(R u101 Z2732 101)⟩,⟨⟨Z499,Z3938,Z499,Z499⟩,Z1222,Z2148,Z2903⟩,⟨⟨Z685,(R Z4010 u22 22),Z685,Z685⟩,Z1437,Z2329,(R u60 Z3271 60)⟩⟩,⟨⟨⟨Z88,Z3599,Z88,Z88⟩,⟨Z894,Z4117,Z894,Z894⟩,Z1750,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z344 7),Z3858,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1060,(R u101 Z1934 101),Z2791⟩,⟨⟨Z541,Z3955,Z541,Z541⟩,(R u121 Z1280 121),(R (R Z2193 u41 41) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z728,(R Z4044 u50 50),Z728,Z728⟩,Z1555,Z2374,Z3306⟩⟩,⟨⟨⟨Z160,Z3651,Z160,Z160⟩,⟨Z919,(R Z4135 u42 42),Z919,Z919⟩,Z1813,Z2645⟩,⟨⟨(R u65 Z415 65),Z3895,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1141 7),(R u101 (R u71 Z1999 71) 101),Z2817⟩,⟨⟨Z588,Z3973,Z588,Z588⟩,Z1373,(R u60 Z2240 60),(R u121 Z3142 121)⟩,⟨⟨Z765,Z4061,Z765,Z765⟩,Z1580,Z2414,Z3339⟩⟩,⟨⟨⟨Z285,Z3724,Z285,Z285⟩,⟨Z968,(R Z4154 u50 50),Z968,Z968⟩,Z1858,Z2677⟩,⟨⟨Z473,Z3918,Z473,Z473⟩,Z1189,Z2051,Z2862⟩,⟨⟨Z629,Z3992,Z629,Z629⟩,Z1402,(R Z2274 u124 124),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z791,Z4080,Z791,Z791⟩,Z1600,Z2460,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z4104,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1657,Z2537⟩,⟨⟨(R u71 Z330 71),Z3811,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1019,(R u101 Z1898 101),(R u101 Z2745 101)⟩,⟨⟨Z512,Z3943,Z512,Z512⟩,Z1226,Z2156,Z2909⟩,⟨⟨(R Z699 u94 94),(R (R Z4015 u22 22) u62 62),(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1470 u25 25) u61 61),Z2356,(R u60 Z3281 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3614,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z901 90),(R Z4121 u50 50),(R u90 Z901 90),(R u90 Z901 90)⟩,Z1755,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z363 71),Z3863,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1073 u69 69),(R u101 Z1938 101),Z2795⟩,⟨⟨Z551,Z3960,Z551,Z551⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2218,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z740 71),Z4049,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1559,Z2379,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z182,Z3658,Z182,Z182⟩,⟨Z926,Z4140,Z926,Z926⟩,Z1824,Z2653⟩,⟨⟨(R u65 Z424 65),Z3900,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),Z2023,Z2832⟩,⟨⟨Z594,(R Z3978 u62 62),Z594,Z594⟩,Z1378,(R Z2245 u42 42),(R u121 Z3150 121)⟩,⟨⟨Z771,Z4066,Z771,Z771⟩,Z1584,Z2424,Z3382⟩⟩,⟨⟨⟨Z291,Z3743,Z291,Z291⟩,⟨Z976,(R Z4160 u62 62),Z976,Z976⟩,Z1867,Z2685⟩,⟨⟨Z479,(R Z3922 u42 42),Z479,Z479⟩,Z1201,Z2057,Z2875⟩,⟨⟨Z637,(R Z3997 u62 62),Z637,Z637⟩,(R u60 Z1412 60),(R u37 Z2291 37),Z3244⟩,⟨⟨Z797,(R Z4085 u42 42),Z797,Z797⟩,Z1606,Z2465,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
