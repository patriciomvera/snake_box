import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2369359 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138553766936676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 123709085556937) (lf 1153061709118554334)) (node (lf 1433745) (lf 106114751766673) (lf 121510733455517) (lf 3178833)) (node (lf 101715631349911) (lf 68723839311931) (lf 131407143526599) (lf 125354526933016)) (node (lf 88521223381137) (lf 112713432342661) (lf 132507192058031) (lf 12885549120))) (node (node (lf 13221601413) (lf 1053937981860438178) (lf 14430134419) (lf 1157563658807279808)) (node (lf 1812111379) (lf 12550824083) (lf 9298167940976408625308) (lf 3219847)) (node (lf 102814874558611) (lf 68723570745373) (lf 132506789388457) (lf 94569274638376)) (node (lf 12013838499) (lf 4899512329) (lf 141303419347177) (lf 15033172035))) (node (node (lf 84122371432581) (lf 1062946280693858444) (lf 122060220809366) (lf 3244303)) (node (lf 117110136283283) (lf 12819259543) (lf 123710025212065) (lf 12885426183)) (node (lf 121506572181645) (lf 140200551866543) (lf 68727060930661) (lf 109962706092076)) (node (lf 99517413499043) (lf 1695949) (lf 137454121795762) (lf 17047289928))) (node (node (lf 86321394720901) (lf 62125695688745) (lf 16846151899) (lf 3391797)) (node (lf 87421443301523) (lf 106115288703129) (lf 195720318328900) (lf 2080775)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 132507057627309) (lf 131953475846196)) (node (lf 127004935774371) (lf 14832738501) (lf 141304224768237) (lf 15436775508)))) (node (node (node (node (lf 1597573) (lf 2080998) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 123709085556881) (lf 1148555359906676926)) (node (lf 1187857) (lf 132504104607913) (lf 123709890928797) (lf 3424613)) (node (lf 720660063086346376) (lf 33539064438813) (lf 1071984270166999238) (lf 17046896664)) (node (lf 123705863938193) (lf 125908377247941) (lf 140203773485231) (lf 123158187999296))) (node (node (lf 73735) (lf 90673421238059478307651620) (lf 6241820741) (lf 3227907)) (node (lf 14161240211) (lf 169328347742228) (lf 123710025162911) (lf 3441021)) (node (lf 981871590655615122) (lf 12953575611) (lf 16040960235) (lf 13087604776)) (node (lf 1351717) (lf 128107132035271) (lf 9445818464107210014928) (lf 16107724912))) (node (node (lf 110511187370117) (lf 11879702695) (lf 6510256201) (lf 3408153)) (node (lf 99516071190661) (lf 104465954128038) (lf 1153045214564941984) (lf 1105999)) (node (lf 990879889489084556) (lf 9371810785588751483038) (lf 68726792429645) (lf 15436447788)) (node (lf 95119098552453) (lf 1794255) (lf 16980598971) (lf 1753295))) (node (node (lf 112711552868493) (lf 62125695672361) (lf 9224371956933029675162) (lf 3522869)) (node (lf 118208171548823) (lf 1531963) (lf 130307497435301) (lf 94568200896536)) (node (lf 35736342732825) (lf 1630403) (lf 139104127393965) (lf 13087752250)) (node (lf 11745419427) (lf 14832738445) (lf 140754468946140) (lf 15034138720)))) (node (node (node (lf 1597587) (lf 96218878664867) (lf 132505178546321) (lf 141304358904033)) (node (lf 10805715085) (lf 1482931) (lf 139103053717709) (lf 3408241)) (node (lf 828750302635262088) (lf 35738221977629) (lf 1071983720075411622) (lf 109961632350236)) (node (lf 123708011454617) (lf 8412634141899923931268) (lf 9372026984762097385646) (lf 138551351017536))) (node (node (lf 1368199) (lf 95119232770189) (lf 120960574963860) (lf 3449251)) (node (lf 29139004497941) (lf 101167217918100) (lf 140202699579551) (lf 10200743943)) (node (lf 18143888236565) (lf 12953575599) (lf 16040943843) (lf 123156577386536)) (node (lf 55528357437477) (lf 8560226109437932765320) (lf 9445818464106941382832) (lf 13422420040))) (node (node (lf 110512261177481) (lf 12819226795) (lf 794697) (lf 3277089)) (node (lf 117108525670533) (lf 104465551376534) (lf 15504023779) (lf 1753095)) (node (lf 10805829783) (lf 1441187618913386528) (lf 132507057873069) (lf 13087703092)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 16846250171) (lf 16107823216))) (node (node (lf 918820095555379332) (lf 62126769446929) (lf 68725987057693) (lf 3440961)) (node (lf 14429708439) (lf 855786745484361882) (lf 1062975421309026468) (lf 10201096216)) (node (lf 53330676293657) (lf 55530505183301) (lf 9298240007368015970476) (lf 14362820666)) (node (lf 8486285992611741450374) (lf 909391) (lf 141304358985951) (lf 16913186940)))) (node (node (node (lf 10000343173) (lf 129205167038635) (lf 14430150867) (lf 141304224555201)) (node (lf 11879587985) (lf 1532083) (lf 9298167940976811344076) (lf 3539313)) (node (lf 50031738724379) (lf 68723839311901) (lf 132506789404873) (lf 123155772080156)) (node (lf 1335331) (lf 8486430125394151096454) (lf 1657386792661942320) (lf 14227767363))) (node (node (lf 22541666230281) (lf 792728653582860428) (lf 122609976631495) (lf 3227913)) (node (lf 86321931657363) (lf 12819308711) (lf 6510321745) (lf 11275395112)) (node (lf 121506840682651) (lf 140200686117023) (lf 9224444023324234498218) (lf 98967589650476)) (node (lf 55528894275589) (lf 647245) (lf 2056371) (lf 125357748158536))) (node (node (lf 7379454313395251101828) (lf 16040583343) (lf 14832853203) (lf 3457321)) (node (lf 7822122132367603810436) (lf 12953526441) (lf 15504007331) (lf 15301927012)) (node (lf 12819095707) (lf 869299194036617376) (lf 139104396091621) (lf 14362771508)) (node (lf 8412526037914533249156) (lf 14027432133) (lf 208915598770236) (lf 2080975))) (node (node (lf 647215) (lf 106114751783081) (lf 123709890978005) (lf 3227973)) (node (lf 10330320810210796666888) (lf 1126002723126591642) (lf 128108608643239) (lf 13892780056)) (node (lf 123705863954589) (lf 55531042021381) (lf 132507192090855) (lf 17047175226)) (node (lf 1333091880732508168) (lf 1958095) (lf 140204578824415) (lf 131956428636256))))) (node (node (node (node (node (lf 1106053) (lf 17047519332) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 132505178579145) (lf 1153061709118554302)) (node (lf 1302663) (lf 132504104607917) (lf 139103053766813) (lf 3244369)) (node (lf 101715631349909) (lf 33539064504365) (lf 131407143526567) (lf 15436283928)) (node (lf 106113677893785) (lf 125908377215173) (lf 140203907735727) (lf 13893107776))) (node (node (lf 11074183301) (lf 1053944579064430763) (lf 14698569875) (lf 3162371)) (node (lf 10134659219) (lf 1482805) (lf 123710025195735) (lf 3375485)) (node (lf 120407060603027) (lf 1564735) (lf 128108474212521) (lf 98967321215016)) (node (lf 15235063971) (lf 114912455614661) (lf 141303419347153) (lf 15033983072))) (node (node (lf 92918464454789) (lf 4228243495) (lf 118211594469526) (lf 3260687)) (node (lf 86321931657349) (lf 12013854871) (lf 141302345474209) (lf 12886007872)) (node (lf 720662262378037388) (lf 140200551866527) (lf 62129722662957) (lf 116559775957036)) (node (lf 125905692565667) (lf 1679555) (lf 17114833147) (lf 14227767375))) (node (node (lf 95117487743109) (lf 62126769446959) (lf 14967070875) (lf 3424565)) (node (lf 10268893331) (lf 101716973658265) (lf 195720318328868) (lf 2080903)) (node (lf 8191210140627843104918) (lf 1153027619828400288) (lf 139104127590605) (lf 138550545711156)) (node (lf 11745435815) (lf 15906480325) (lf 141304224768221) (lf 131955623329876)))) (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 132505178579089) (lf 141304359002353)) (node (lf 2214731785) (lf 132503030800529) (lf 139103322218701) (lf 3457381)) (node (lf 828750302635278484) (lf 68723570860077) (lf 1071984270166999206) (lf 102265050841116)) (node (lf 123708011454621) (lf 117111747289221) (lf 140203773452463) (lf 125357211287616))) (node (node (lf 319495) (lf 90673421238059478307602444) (lf 6241820693) (lf 3252619)) (node (lf 7748434236364146507923) (lf 1387141674136010772) (lf 140202833862815) (lf 3473789)) (node (lf 981886983818403986) (lf 106115691405487) (lf 15906726115) (lf 109962437656616)) (node (lf 29139809902627) (lf 128106595147913) (lf 9445818464107210014896) (lf 16913031292))) (node (node (lf 110512261111941) (lf 12819243183) (lf 794709) (lf 3490077)) (node (lf 117108257235077) (lf 104465954128022) (lf 9445746397716005126304) (lf 1695879)) (node (lf 990878240020267148) (lf 1581121) (lf 68726792429613) (lf 138550008840236)) (node (lf 99517145063557) (lf 1794243) (lf 17114816747) (lf 15033172047))) (node (node (lf 95118293049477) (lf 62126769446957) (lf 1810525) (lf 3359035)) (node (lf 14429659287) (lf 1414164371881812010) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 53328528777241) (lf 1728707) (lf 9298240007368016167116) (lf 109963645616186)) (node (lf 127005338427555) (lf 15906480269) (lf 139105000063196) (lf 15302574180)))) (node (node (node (lf 1597603) (lf 102816082665643) (lf 132506252353681) (lf 141304358904001)) (node (lf 10805715081) (lf 12550840499) (lf 121510330736797) (lf 3441009)) (node (lf 1269787) (lf 68723839311925) (lf 132506789404901) (lf 10469629980)) (node (lf 123708011454609) (lf 8412670172895966150788) (lf 1974385) (lf 17047224384))) (node (node (lf 1630343) (lf 130303739125901) (lf 117112082825364) (lf 3482023)) (node (lf 46732801155093) (lf 828761849185206420) (lf 8265145767599913156766) (lf 10201653272)) (node (lf 85837127663781805736280084) (lf 12953575583) (lf 16846282987) (lf 15436415016)) (node (lf 29139809902597) (lf 1044945627757707400) (lf 9445818463007429755056) (lf 116561655005256))) (node (node (lf 110512261243017) (lf 16040452267) (lf 794649) (lf 3227943)) (node (lf 117110136348821) (lf 12953526453) (lf 15772459235) (lf 1753223)) (node (lf 12819112095) (lf 141300197744825) (lf 139104127639781) (lf 109963242962996)) (node (lf 125906229502117) (lf 5436448837) (lf 16846119099) (lf 16912449615))) (node (node (lf 918828891648401540) (lf 97318524526761) (lf 68725718556749) (lf 3473729)) (node (lf 7895918115861830975622) (lf 1126004372998078634) (lf 1062977070777794724) (lf 13087473688)) (node (lf 87046200935750735069642768) (lf 55531042054213) (lf 9298226494919463764140) (lf 123157785346106)) (node (lf 1384489) (lf 1712335) (lf 141304358985919) (lf 2080982)))) (node (node (node (lf 11074084997) (lf 102816082649251) (lf 14698586323) (lf 141303419248833)) (node (lf 14027071633) (lf 1466531) (lf 9298167940976811344028) (lf 3252619)) (node (lf 87421711769747) (lf 33538661785629) (lf 132506789404841) (lf 15436316700)) (node (lf 2885984291) (lf 8486466157489704943750) (lf 1657386792527724592) (lf 14228676692))) (node (node (lf 40134926016521) (lf 1062946280693907620) (lf 118211661586583) (lf 3326221)) (node (lf 99516071190675) (lf 12819308695) (lf 6510223393) (lf 11543830572)) (node (lf 121506572230805) (lf 12819325103) (lf 1941613) (lf 102266124582956)) (node (lf 95119098552483) (lf 745551) (lf 1859795) (lf 15436677192))) (node (node (lf 24740957921293) (lf 1450033) (lf 16846135515) (lf 3522857)) (node (lf 7822230218758660702340) (lf 12953526425) (lf 15772442787) (lf 1884295)) (node (lf 14966579355) (lf 1153027620231119024) (lf 132507057823949) (lf 123157382692916)) (node (lf 1368103) (lf 14832771277) (lf 208915598639164) (lf 14363033684))) (node (node (lf 9961593105864873607174) (lf 132503030849705) (lf 139103322218715) (lf 3342661)) (node (lf 88520954929301) (lf 35738222026805) (lf 131407277777095) (lf 116558433779736)) (node (lf 106113677910169) (lf 97926090784102505085681668) (lf 140203907735787) (lf 12885450816)) (node (lf 1333091880732491784) (lf 1712209) (lf 140204578824383) (lf 138553498501216))))) (node (node (node (node (node (lf 1204357) (lf 16108011632) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 114912724066449) (lf 1153061709118423230)) (node (lf 1433759) (lf 132503030833297) (lf 123709890928845) (lf 3342673)) (node (lf 101715094446217) (lf 33539064504349) (lf 127008828350631) (lf 131951596797976)) (node (lf 123705863938201) (lf 117111478853765) (lf 140203773485287) (lf 116561118134336))) (node (node (lf 13221666949) (lf 1053944579064422562) (lf 8043744303020015894674) (lf 3187075)) (node (lf 10403094675) (lf 169328817643556) (lf 140202833862875) (lf 3391869)) (node (lf 120409073885339) (lf 35738356244527) (lf 132506789159081) (lf 102265856147496)) (node (lf 11476983971) (lf 128106595147973) (lf 141303419314353) (lf 15302418532))) (node (node (lf 110510650499205) (lf 7449600047) (lf 122060220711062) (lf 3326223)) (node (lf 99516339658901) (lf 12819161239) (lf 1153045214564942032) (lf 1597575)) (node (lf 8117288054694580748428) (lf 17114325167) (lf 68727060930637) (lf 14362705964)) (node (lf 125906229436579) (lf 1794253) (lf 16980599019) (lf 14228774996))) (node (node (lf 95118293082253) (lf 35737416605737) (lf 14698569883) (lf 3473717)) (node (lf 118207768879251) (lf 106115288604825) (lf 1603340847750348836) (lf 85772107743256)) (node (lf 1318945) (lf 565315) (lf 139104127590573) (lf 17047126068)) (node (lf 127005338443943) (lf 13758931085) (lf 1153060609606910172) (lf 138552693194836)))) (node (node (node (node (lf 1335431) (lf 17047617648) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 132506252353737) (lf 141304359002337)) (node (lf 5436088337) (lf 132504104607889) (lf 123709890863261) (lf 3539301)) (node (lf 828746454143238280) (lf 68723570860061) (lf 1044962122311188646) (lf 105563585773596)) (node (lf 106113677861009) (lf 125908377182341) (lf 8855513644349823500462) (lf 15436611648))) (node (node (lf 1122439) (lf 97318390292645) (lf 121510330785941) (lf 3350935)) (node (lf 1220629) (lf 99517816152213) (lf 140202699612375) (lf 3539325)) (node (lf 981886983952621714) (lf 106115691405471) (lf 16846266603) (lf 116559507521576)) (node (lf 55528894275619) (lf 1044949476249747652) (lf 8892402629997261095088) (lf 2080835))) (node (node (lf 92919001391241) (lf 16040468655) (lf 696393) (lf 3522845)) (node (lf 117110136316053) (lf 101167016493206) (lf 1153045214564843680) (lf 14227767303)) (node (lf 990879889489035404) (lf 1441187619047702576) (lf 132507057873125) (lf 17047060524)) (node (lf 125906229469349) (lf 1925315) (lf 17114816731) (lf 15301640271))) (node (node (lf 112710479093893) (lf 35737416572945) (lf 68725718605853) (lf 3350935)) (node (lf 10671546515) (lf 1414164371881811994) (lf 1062977070778040484) (lf 102264782405656)) (node (lf 35736342732817) (lf 1859779) (lf 9298240007368016167084) (lf 13893058618)) (node (lf 15503515811) (lf 8707854109071898083468) (lf 140754468831452) (lf 1884374)))) (node (node (node (lf 873787397950718084) (lf 102815948431523) (lf 8855446076609906966728) (lf 141304358772929)) (node (lf 11879456905) (lf 12148170915) (lf 139103053717661) (lf 3457393)) (node (lf 32437673631771) (lf 35738221912093) (lf 128108608659657) (lf 116558702215196)) (node (lf 7084274890716363292816) (lf 127008023060679) (lf 1657386792662171728) (lf 13423370312))) (node (node (lf 1122313) (lf 130304007577765) (lf 990909030104334484) (lf 3514795)) (node (lf 46732801187861) (lf 99517749035156) (lf 9371954918371161129118) (lf 10469212167)) (node (lf 85837127663781805736230924) (lf 17114341567) (lf 16040943787) (lf 138549740404776)) (node (lf 55528894308389) (lf 1044949476249747592) (lf 2056419) (lf 14362935368))) (node (node (lf 6198790635083801870468) (lf 12819226791) (lf 598041) (lf 3408169)) (node (lf 117110136283269) (lf 12416622761) (lf 15369789603) (lf 15033171975)) (node (lf 14966595743) (lf 106115288670369) (lf 130307900350637) (lf 12080242740)) (node (lf 125906229436549) (lf 7315497029) (lf 2072701) (lf 16913129596))) (node (node (lf 647185) (lf 106114751783085) (lf 68725718556701) (lf 3522881)) (node (lf 1253401) (lf 1126004372998078618) (lf 131407277777123) (lf 109961363914776)) (node (lf 88521357631641) (lf 55530236715013) (lf 9298240007367613317292) (lf 15436562490)) (node (lf 1333091880732508196) (lf 1695943) (lf 141304358887647) (lf 125359358771296)))) (node (node (node (lf 13221568645) (lf 129205167022243) (lf 14295916691) (lf 1157564759124345056)) (node (lf 14027202705) (lf 1466515) (lf 9298167940976811278492) (lf 3449251)) (node (lf 102815008792731) (lf 68723570810925) (lf 128108608430249) (lf 138548935098396)) (node (lf 11208532131) (lf 1646665) (lf 132507192107217) (lf 1753155))) (node (node (lf 40134926082057) (lf 1062946280693907596) (lf 122609976533143) (lf 3162383)) (node (lf 117108257235091) (lf 12416508055) (lf 123710025212113) (lf 12080701492)) (node (lf 121506572230797) (lf 12819325087) (lf 68727060930667) (lf 105564659515436)) (node (lf 99517145063587) (lf 876623) (lf 1859763) (lf 131954818023496))) (node (node (lf 24740957888517) (lf 26941189365801) (lf 14832853147) (lf 3440941)) (node (lf 7822230220957683957892) (lf 12416524441) (lf 1876069) (lf 16107233392)) (node (lf 12819095703) (lf 1153027620231119008) (lf 132507057823917) (lf 125356405981236)) (node (lf 1324083581831888902) (lf 15906513101) (lf 1711436585126035516) (lf 123159530176596))) (node (node (lf 1187975) (lf 132504104607919) (lf 123709890977949) (lf 3195211)) (node (lf 84122774184073) (lf 35738222026797) (lf 131407277777063) (lf 14362542104)) (node (lf 123705863954585) (lf 117111747322053) (lf 132507192090799) (lf 13087801408)) (node (lf 128104447385737) (lf 62128917192777) (lf 140204578693311) (lf 17047486560))))) (node (node (node (node (node (lf 1335429) (lf 16913318012) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 132506252353741) (lf 1153061708313116862)) (node (lf 927837191354318982) (lf 106114751733905) (lf 139103322218709) (lf 3391845)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 131407143297191) (lf 138548666662936)) (node (lf 106113677893777) (lf 125907571875973) (lf 131407411994799) (lf 14362869824))) (node (node (lf 13221798021) (lf 1417261) (lf 1744981) (lf 3195139)) (node (lf 10403111059) (lf 169328817643540) (lf 140202833862871) (lf 3416479)) (node (lf 120409073868947) (lf 35738356244511) (lf 1080992018976014504) (lf 105564391079976)) (node (lf 8338730055520019054755) (lf 110514274869385) (lf 141303419117745) (lf 1884355))) (node (node (lf 92919001325701) (lf 11879702699) (lf 999917328870719638) (lf 3178773)) (node (lf 117108525703317) (lf 855785096216887446) (lf 1013431976714698912) (lf 13422878792)) (node (lf 990879889489084564) (lf 17114325151) (lf 68727060930605) (lf 123156845821996)) (node (lf 99517413531813) (lf 1925325) (lf 16980599003) (lf 1753167))) (node (node (lf 112710479126669) (lf 26941055115281) (lf 16846119067) (lf 3506485)) (node (lf 10671562903) (lf 864792845361676440) (lf 195719848296484) (lf 92369177608216)) (node (lf 35736342749213) (lf 1614019) (lf 130307497500845) (lf 105565599039546)) (node (lf 15503532199) (lf 15906611405) (lf 140754468946156) (lf 17047388244)))) (node (node (node (node (lf 1335443) (lf 17047715964) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 123709085524113) (lf 141304359002305)) (node (lf 9731940489) (lf 8855301943827497287824) (lf 139103322218653) (lf 3285391)) (node (lf 828750302635278472) (lf 35738221977645) (lf 1071984270166769830) (lf 10469531676)) (node (lf 123705863905425) (lf 7822338331541218279556) (lf 9372026984762365821102) (lf 131954281152576))) (node (node (lf 1237127) (lf 97318390292621) (lf 120960574963908) (lf 3416479)) (node (lf 29139004465171) (lf 101167217918116) (lf 140202699612319) (lf 3383707)) (node (lf 1286173) (lf 140200686117051) (lf 15906726059) (lf 14362673192)) (node (lf 29140078370853) (lf 936859236700815496) (lf 9445818464107209818288) (lf 2080963))) (node (node (lf 110511187435657) (lf 11745452199) (lf 696345) (lf 3178785)) (node (lf 99516339626117) (lf 104465954029718) (lf 1153045214430625952) (lf 14228185172)) (node (lf 4228128799) (lf 1441187619047702560) (lf 139104396091627) (lf 105565196386356)) (node (lf 125905424130181) (lf 1925339) (lf 17114816699) (lf 16107044943))) (node (node (lf 112711552966797) (lf 62126769446953) (lf 68725987057749) (lf 3408193)) (node (lf 14429642899) (lf 138001528610971) (lf 1044961022799544484) (lf 105563317338136)) (node (lf 53330676293661) (lf 1613893) (lf 8855504637150434525356) (lf 116560715481146)) (node (lf 15503581351) (lf 663631) (lf 141304358985967) (lf 16107880560)))) (node (node (node (lf 4630814725) (lf 129204227498147) (lf 8855378520966094717072) (lf 141304224686305)) (node (lf 14026940553) (lf 12148170899) (lf 139103053652125) (lf 3482023)) (node (lf 32437539397651) (lf 68723839311917) (lf 128108608659625) (lf 14362574876)) (node (lf 8265006124671624741008) (lf 7896134315035445444742) (lf 1657386792662171696) (lf 1597519))) (node (node (lf 22541666164741) (lf 130303739076749) (lf 120960574849172) (lf 3547567)) (node (lf 83418980732527781374738436) (lf 101167217803412) (lf 1843297) (lf 11274616839)) (node (lf 88521223397525) (lf 140200686117039) (lf 15772442795) (lf 17047027752)) (node (lf 55528894341157) (lf 1044949476249731208) (lf 2056403) (lf 123158724870216))) (node (node (lf 7379382255801213173892) (lf 16040452263) (lf 14967087323) (lf 3424553)) (node (lf 6641530511650192507012) (lf 12416622745) (lf 15772475619) (lf 15033491552)) (node (lf 10671579287) (lf 141300197695665) (lf 139104127639725) (lf 116560312827956)) (node (lf 8412490009117514285188) (lf 7315496973) (lf 208915598770268) (lf 2080847))) (node (node (lf 647199) (lf 132503030849709) (lf 68725718491165) (lf 3547567)) (node (lf 2214797321) (lf 1126004372998013082) (lf 128108608643271) (lf 10201194520)) (node (lf 106113677910173) (lf 55531042086981) (lf 1957999) (lf 138550948364346)) (node (lf 1333088032240467976) (lf 1827023) (lf 141304358756543) (lf 15436873824)))) (node (node (node (lf 11074117765) (lf 837765199746654370) (lf 14698602707) (lf 1157564759124345024)) (node (lf 7674638256168252833928) (lf 12550824099) (lf 9298154428528259072156) (lf 3187075)) (node (lf 120407194837147) (lf 68723570810909) (lf 132506789388489) (lf 17046929436)) (node (lf 11476967587) (lf 5436416069) (lf 132507192074417) (lf 1753283))) (node (node (lf 79791760533807327459983364) (lf 1062944631225090188) (lf 122060220809414) (lf 3211535)) (node (lf 99516339626131) (lf 12819259559) (lf 141302345490653) (lf 12483354682)) (node (lf 88521223348365) (lf 17114325179) (lf 68726792478821) (lf 13087637548)) (node (lf 125905424130211) (lf 12175328519692063703106) (lf 1728691) (lf 138551887888456))) (node (node (lf 9887797121270329483268) (lf 35737416622121) (lf 14967070931) (lf 3522861)) (node (lf 1237015) (lf 106115288703145) (lf 59930162274341) (lf 16912539772)) (node (lf 14966579351) (lf 1153027620231053472) (lf 139104396091597) (lf 15436513332)) (node (lf 11342766243) (lf 14027432077) (lf 1711436585126035516) (lf 125358553464916))) (node (node (lf 1302673) (lf 97318390276241) (lf 139103053766869) (lf 3244363)) (node (lf 101715094462613) (lf 35738222026781) (lf 128108608413863) (lf 123155503644696)) (node (lf 123708011454623) (lf 125907840344261) (lf 140203907735783) (lf 109964048269376)) (node (lf 6789194545579406164104) (lf 101553310987325458780586000) (lf 140203773386943) (lf 15436906596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf2408c383085d 0x11443da481388a6 0xf3400a48158fd2 0x146c0f38206879b) (w 0x20660c5835e902f 0x206e0c48179010d 0x20762e585cd07a1 0x16c240fc6a70cc1)) (q (w 0x198a410c4130516 0xf3c24f48238c62 0x209e24385e4904b 0x20a623f849107a1) (w 0x111a33ac6370ce9 0x1a5c345482b883e 0x138c417c665105b 0x431586289063))) (q (q (w 0x189c350863e8c53 0x45c08a800100f6 0x17609a813300ba 0x4ce002800f03ad) (w 0xa2c10480970b65 0x1a92104c1cd0a42 0x18ae33786278d4e 0x18ac1a746a58bb6)) (q (w 0x8f40cf82249067 0x208c35448358482 0x15740e984ec906f 0x5fc0c980869073) (w 0xc740db82a49077 0x20fe032809e907b 0x1912420c1af0549 0xad2316c07b0c5a)))) (q (q (q (w 0x63c043464581a6 0x211623a85da9087 0x192633086a70c91 0x19a2330c419087d) (w 0x212615388478c6e 0x212e246847d07a1 0xd42426c29d0029 0x145c285484f82d2)) (q (w 0x10742e0485189a2 0xa5c06082b090a7 0x215e313869090ab 0xd4242cc4190885) (w 0x121c218485b8c56 0x217e2e185e690bb 0x10c2430c4950bd1 0x57407948638912))) (q (q (w 0x1272432c2c9059a 0x1a8433e4867879e 0x18fe03d83bf0c7e 0x170233ec15b0251) (w 0xa242d846a189b6 0x21ae0c8810e90d3 0x52436c60d0f11 0x1a22437c7690d7e)) (q (w 0x107405546898d3a 0x21ce05e801490e3 0x21a43ac40d099d 0x5243bc6cf0f8a) (w 0x2f4086479b8f36 0x21ee40f866e90f3 0xac243ec5650bcd 0x21c243fc2970176))))) (q (q (q (q (w 0xe5428648818182 0x135443984329107 0x171441448738b76 0x10c2442c5e70bda) (w 0xa5415748878836 0x222e0de82ae9113 0x1a44353c6a70d0d 0x223e13c8086911b)) (q (w 0x199231bc6370c99 0x54c043464d8c66 0xb3a449c24b1123 0xcb404348958662) (w 0xd6419a861c912f 0x20bc273489986c6 0x180a44ec2a91137 0xe0c277489f866a))) (q (q (w 0x228e34b86aa9143 0x110a452c5070c11 0x15fc30148a7872a 0x22ae2e185e49153) (w 0x1bf2456c1e70409 0x1792457c703072a 0xb2a458c3e307c2 0x21ec15548b3868e)) (q (w 0xe5439748b586a2 0x70415a48b78e66 0x22ee26884ea9173 0xd4245ec4a70889) (w 0x94404348bf90f6 0xa8414f80149183 0xc3c189874a9187 0x231e1898706918b)))) (q (q (q (w 0xb32464c1e3010d 0xca416548cb83be 0xcdc19c8086919b 0xc3c17d873a919f) (w 0x17142e383d091a3 0x235620084ce91a7 0xb2a46bc5bb0861 0x54c46048d9867e)) (q (w 0x1cf2460c2f505f2 0xcac44b48db919a 0x17242e7880e912f 0x237e09283d091bb) (w 0x10c2470c1850211 0x31c24a88e38832 0x239e10a82f891cb 0x21a474c1bb03fd))) (q (q (w 0xa6c42648eb823a 0x23b62538604909b 0x23be1a08343010d 0x1d1a478c1cd0565) (w 0x1dda479c7fb062e 0x8cc0a448f585fa 0x18d631a864a91ef 0xbca325c4ab0c09)) (q (w 0x135427648f98676 0x23f61ca844691f7 0x13aa42fc60f10bd 0x84c47548ff8706) (w 0x23e610988f891d7 0x240608e833d05e9 0x21a481c8f9010e 0x6143c449058952)))))) (q (q (q (q (q (w 0x9ec2d849078306 0x20bc15249098b06 0x16ec286482f89ce 0xbca485c395114e) (w 0x14a42c7825904a6 0x243e34e86a8921b 0x24461cd851d072d 0x229a489c2fb0549)) (q (w 0x245e20c891581d6 0x1c6c38b87150e22 0x1b9248cc44b08a2 0x21a48cc91908a6) (w 0x198248dc099049a 0x113c3888715072a 0x1134388491d88aa 0x111420c83950e2a))) (q (q (w 0x247437280eb0882 0x1c7c38d8717094e 0x247e2088086923b 0x2486146827d010d) (w 0x22a2491c37d085d 0x246438c48a98b86 0x15fc44f4919923a 0x24964148922923b)) (q (w 0x21a493c0cb0865 0x5941a7427b84f6 0x186c0c884ce9253 0x24b607380869257) (w 0xe0c21784bd0759 0x10fa497c4190cc2 0x16a2498c4a3083e 0x12ac30349338a9e)))) (q (q (q (w 0x16c44908339126b 0x3a422049378afe 0xe3427749398952 0x12fc220493b839e) (w 0x106405e80e50862 0x171c1c483d0927b 0x13ba49fc42f0b8a 0x250626883830a2a)) (q (w 0x10ba4a1c41b0869 0x16dc49f49458712 0x188c34f8646927f 0x21a000c001016e) (w 0x81205bc1550132 0xf41ff4623839e 0x1894327868102e6 0x7ec121807b0c7a))) (q (q (w 0xd8201ec08d03ea 0x2360c6828705ca 0x18961f3852f07a1 0x191e14c832905e9) (w 0x1762340c47f1285 0x138a4a1c17110b6 0x18ac1a646878d0e 0x251e28b82008c57)) (q (w 0x13441ca85150a19 0x252e07582cc9293 0x64426494d8522 0x3ac166810b021e) (w 0x210e0be8842929f 0x13bc1f1801d071d 0x24ec0e7820509da 0x254e10c823e92a3))))) (q (q (q (q (w 0x17724aac3031081 0x18c633186310d52 0x4b24abc38709dd 0x694112495982ae) (w 0x16dc491495b849e 0x257603782409247 0xb224afc2fd0699 0x2454404496183be)) (q (w 0x17142db892492c7 0x170c3d787d911a6 0x1c244b187c0924b 0x16dc3f9844f089a) (w 0x226c48949658b86 0x259e22687c09137 0x51a4b4c51709d9 0x112c3fe496b825a))) (q (q (w 0x25be41882a492db 0x3ac1654971836e 0x2566053895892e7 0xbaa4bac0eb0885) (w 0x19fc1df49778416 0x19fe07782cc877f 0x13c24bcc51309d9 0x74c15a497b87ca)) (q (w 0x25fe16a82ae92fb 0x16e40e682df055d 0x195e34e86569303 0x25fa34ec2d3055d) (w 0x79c164497f838e 0x39c12583489307 0x16e40ef82cd0592 0x25724c2c5c90b86)))) (q (q (q (w 0x18cc32c49878ad2 0x19bc31786869313 0x1a1e22787088c5f 0x16dc26783d9085d) (w 0x26362db842e9317 0x22124c7c4510f81 0x20a44c6488587c6 0x17143d789650fce)) (q (w 0xac24c6c5c30fb2 0x2214217499181a6 0x1f9c2e288290b6e 0x1ebc3ec88d312ca) (w 0x33415848858b86 0x10bc1b7889a9327 0x10ba4cac1b50b6e 0x18cc34584e706de))) (q (q (w 0x1f02319c2a50cca 0x24fa492c455124a 0x1ebc4b287e71052 0x24fe2e187d90b8a) (w 0x6dc4c282410e99 0x1cdc44d82dd0352 0x1ff430c8793132a 0x1b8c05e801508a2)) (q (w 0x22142f085c51052 0x24fc40185c90ef2 0x1f041f2838b06de 0x1f64469898d06fa) (w 0x170c4b287e70f5e 0x178422a87088bc3 0x1d944c6837d0f82 0x1f9c3d787d911a6))))))) (q (q (q (q (q (q (w 0x1f9a2f0c5c312ca 0x20a62e18965124a 0x1f9c2f080cd0e12 0x15042ec45e192ca) (w 0x1a2e451868a9137 0x228e1408275010d 0xcb6196811d05e1 0x1764469c8570b35)) (q (w 0x19363268658924b 0xa9a32cc46f0ff9 0x135c1e84985860e 0x26361ca89310a12) (w 0x176a4cac3010bb1 0x9544484997860e 0x10da448c2cd0596 0xbec15349998912))) (q (q (w 0x26760ed82d09337 0x16c24cfc1b503f5 0x192407c49a18a52 0xc4c3c940f9854e) (w 0x1c7c18887928c93 0x269623885da9347 0x110c222841f0969 0x26a626c85c0934f)) (q (w 0x180a4d5c57f0a11 0x1a6c31c49ad868e 0x19e634d86788c73 0x26be03281810299) (w 0x8e24d8c215034d 0x8824d9c1bb042a 0x243c2ed49b58a6a 0x243e15386638cc6)))) (q (q (q (w 0x26aa4dbc6bf010d 0x79c4a449b989a2 0x20f43fb87310fea 0x1edc3f4831d1082) (w 0x1ab433b8669089a 0xc743fc85470bbe 0x12c311483d88d6 0x26ee0f382ce8c47)) (q (w 0x126a41ec6131079 0x13aa24dc4a1078a 0x20f41ae44a18a3e 0x1754213849b0306) (w 0x1e2437f82db066a 0xf2c24c483d889e 0x112c41e49bd8786 0x26fe19a835a907b))) (q (q (w 0x27061fc83f30b61 0xcd44e1c2db06b9 0x20961e38824938b 0x43a4e3c04d013d) (w 0x12ac043802f005a 0x18124e4c4cd07ee 0x3a404349cb8b9e 0x1e340f3894e81d3)) (q (w 0xb74361877d0f0e 0x273e075810e939b 0x185426189cd0ddd 0x274620784cc939b) (w 0x274e1a28347010d 0x275622085bf0599 0x1e3425380eb03ce 0x16324ebc2dd0f0e))))) (q (q (q (q (w 0x16e429982c903ce 0x2766303860507f2 0x9e44ec84bd1391 0xcd404683610512) (w 0xa2616e89d70322 0xd84447c287111d 0xd724e4c4c10956 0x16e416481e31076)) (q (w 0xcd416c89c90c0a 0xa2437786b30df2 0xa2641e844f139a 0x25524e4c4a70df9) (w 0x173c37686638cc6 0x185419a89c90c0a 0xc7423586ef0dce 0x2556144883d089e))) (q (q (w 0x271630a81911389 0x173c331c6630ecd 0xa24393831d08d6 0x181425387869393) (w 0x20f44aa89c51392 0x272419f86629393 0x2714393831d08d6 0x198e144883d12aa)) (q (w 0x1ab433b86691081 0x1e3c2a388418bbe 0x271439386630c22 0x20f418e846b12aa) (w 0x233c49a42898512 0xd9c1b483ac8cc7 0xc4019850e907b 0x18c631882a4926b)))) (q (q (q (w 0xb2c0d783290e49 0x2b442689850556 0x3ac087810b0092 0x1ab433b866905b6) (w 0x11ac18e85470bbe 0xcc404342ab8322 0x3ac43547258666 0x1ebc15582e500a6)) (q (w 0xa243f982890dc6 0x25561ed83ac8557 0x3a422249c587c2 0xf4425e840f0b0e) (w 0x24c44e283b5131a 0xaac3c940e9872a 0xaae144844f0e12 0x126422c8457087d))) (q (q (w 0x25b24c6c395138a 0xa244b382890556 0x126a155c289101a 0xf424b6c1830322) (w 0x16c42d983e70a52 0x272607181068b67 0x111402781ef1209 0x3ac07482db129e)) (q (w 0x14644b6898d072a 0x1ebc37187090fe6 0x109c2ea88090fb2 0xb2407388c881d3) (w 0x3a44b348c98596 0x113c14482ab0f26 0x396072844081d3 0x1ac09e88c305f1)))))) (q (q (q (q (q (w 0xaae2e883d08513 0x2416154864d03e9 0xd7a4a7c395087d 0x2636467808704ea) (w 0x27362bd85510b5d 0x275e28c857f0b61 0x27663b4884b0e15 0xe4a4edc32f06bd)) (q (w 0x19424f439386ce 0x16ca4eec09f07d2 0x15842d745b3907a 0x20fe208883e907b) (w 0x277e1e083c90931 0x278622d845d05e9 0x1fa24f1c8eb0479 0x113c37f49e58896))) (q (q (w 0xbc24f4c44b13cf 0x21a17bc2f70b72 0x190a4f5c6090b16 0x28c06e46438d1e) (w 0x13341a9886b0222 0x2774032806308ae 0x25b4207804f013e 0xf041e4849e86a7)) (q (w 0xf261ca84448783 0x19a448c80b51309 0x1a3e4cb86ad0cee 0x21ae1fb83f30999) (w 0x277630a85cf0c95 0xc7c05ac0b5121d 0x27be2c2860293db 0x50c008800901b5)))) (q (q (q (w 0xbdc10c822f1096 0x62c0438897023a 0x193a117c28104ea 0x1eda31ec63d0d3e) (w 0x1ea327c44d0896 0x26d4301463d8c7a 0x47417b82f5053e 0xcbc13e86131242)) (q (w 0x14ec2d7427d8b9e 0x1744144823c8d3f 0x2632144c84b0432 0x2636197861513ba) (w 0x277618f83070e15 0x5213ec27d13b5 0x112c3c449f1842a 0x27d622586d693e7))) (q (q (w 0x1c2418380b3121d 0xf6c1f385ae93ef 0x43c027872493f3 0x3ac48382db06b2) (w 0x112c4f289e90c9e 0x27f619a87fc93f7 0x175421389df13f5 0x1c024ffc9f513e6)) (q (w 0x42a500c6e7036a 0x39c165884d0186 0x1c940bb89e905b6 0x109c4ef89bd010e) (w 0x27d414082750baa 0x8ea4dec9f313fe 0xbac152820b0352 0x1abc33b866b0cd2))))) (q (q (q (q (w 0xc1c4cb86a30d5a 0x1df423582890ece 0x18c2144c6c30f06 0x19418382390352) (w 0x1e4c19f89d30ece 0x11ac144853b0c4a 0x1e0c3be86c308fa 0xbca144c9bd0646)) (q (w 0xa64312c5d10432 0x18242c2878c93bf 0x1e4c40e8787094e 0x1e0c3be884b091a) (w 0xa264de828913e7 0x1e0c4fac9d30f25 0xcfc3c949ff8d86 0x1bbc07581089407))) (q (q (w 0x19a44c280ad089e 0x265c35687870cee 0x27fc04a8a030ece 0xa24125881b08d6) (w 0x27cc3c189bd0d86 0xcd43bc4289937a 0x1f2439249f38652 0x444085802d01d6)) (q (w 0x1acc39249ff85b6 0x50c03289ff0df2 0x261408980ad0166 0x19dc335866905da) (w 0x265c35186ad0d5e 0x62c23589f3060e 0x277c42541138646 0x113c37686f31097)))) (q (q (q (w 0x185416d87d913ee 0x11ac089881906b2 0x1db44db41138316 0x1b8c3ec87249033) (w 0x4ec08549b7866a 0xb1a4f9c0e702c6 0x21c14c802f0062 0x8bc3bc42c79032)) (q (w 0x12fc163808313e6 0x109c151835d0c2a 0x44c13a8281136e 0x207432548198316) (w 0x21c11787690ef2 0xd5c24684270546 0xa044db881905b6 0x1afa117c11304ea))) (q (q (w 0x26dc11786c51096 0x1112117c1130502 0x173c301435781d6 0xfe43b687d90c2a) (w 0x44c14089b7045e 0x1b8c4f98086845f 0xb6c1ae8615097e 0x2074476464b8316)) (q (w 0x2cc37987090dfa 0x1ab433b8669130a 0x18544fb4669932e 0x1234235864b0cd2) (w 0x1f6430a86068c97 0x8bc32583f907ee 0x44c13a8281136e 0x27b2089c9bd0512)))))))) (q (q (q (q (q (q (q (w 0x8be089870d08d6 0x126c151835312cd 0xa2619a85d5084e 0xc01680dd020d) (w 0x1c921a9c00b005e 0xb6c1a983c10512 0xa8c21385d512da 0x192e34787788513)) (q (w 0x25b416d828906b1 0x1a1a144c5d5084e 0x16e41644669866a 0xbc01882d08d7f) (w 0x2cc18f890e8ed3 0x185440cc7090e3e 0x84c3b4883b06be 0x127c1f383e9047a))) (q (q (w 0x126c235829913c2 0x19a42ea84270782 0x2d438542898512 0xa24334c9dd0d1e) (w 0xfa411e428988d6 0x115c30243e987ce 0xa64165481d88b6 0x261607382db1097)) (q (w 0x22cc4cbc5b90c09 0x11ac32549bd8956 0x21c4c280e7137a 0x26dc1e082db06a6) (w 0xa2413a896d0502 0xa8c21385d50936 0x1174052812a8c97 0x192c25f810b02c6)))) (q (q (q (w 0x26dc04380e7130a 0xa8c4b682db06a6 0x175421383c10936 0x4ae144828104ea) (w 0xa643b4898d1031 0xa04095846b136e 0x109c24d83c10512 0x3c4165412b8baa)) (q (w 0xd4e22786fc82c7 0x4ac0bf8355058d 0xa044db83c105d2 0x1754213849b04ea) (w 0x44c11786690512 0xcd43a6411388d6 0x17544b689c28257 0x1ba2095c12b084e))) (q (q (w 0x4ae095822f889e 0x1d1a144c6150e99 0x4ae09582890896 0x1cf416d80eb11b5) (w 0x4ac39e42898532 0x131a074c0e90226 0x85c0d34113881e 0xba6027883e8257)) (q (w 0x2e407084230155 0x21c00a83d1023a 0x84c10a82191186 0x90411d895d00d6) (w 0xd562e882f281c3 0x386120806501c1 0xf4409288f705ed 0x8e21e0c5610aa2))))) (q (q (q (q (w 0xaaa211c14911d6 0x230c17b82f3024a 0x8ce03582330557 0x8f405c80c313e1) (w 0x52224dc065135e 0x8c4155464b93c6 0x126c325806f00d6 0x85417940e181c2)) (q (w 0x30c00a88c30557 0x103c3bf464b8172 0x382334c44d099e 0x9dc04343c18782) (w 0x174c17a4277850a 0x541e888c30242 0x90410a821900d6 0x27a11dc23b12ba))) (q (q (w 0x36c1e8801907ba 0x8e409281210a5e 0x108e211814d0292 0x237a119c06f0465) (w 0x126c0a485610aa2 0xcec19e808700ca 0x11d405a43c18782 0x1c3424dc31f016b)) (q (w 0x1df407483c11033 0x133a1e0c6c30f06 0xf442e783dd0c3e 0x5240a681250c96) (w 0x280c4ef80e10466 0x3a42ea844b0f12 0xf0436187830efa 0x173c3c940e19032)))) (q (q (q (w 0x1e0c0c089030783 0x38440c82990d86 0x1dfc2fb811281c3 0x1fc1a4844d0cd2) (w 0x1e0c07489f50102 0x112c3c481138d86 0x2294168434981c2 0x11142df85b70bef)) (q (w 0x1e3407584a70882 0xd24325c7930f0e 0x1a3a1a4c44b0f12 0x112c483870d08ea) (w 0x3843b383490cd3 0x8c09080da81c3 0x108a1a4c14d0292 0xbc2119c23b0466))) (q (q (w 0x1bc11883d1024a 0xa644ef82330692 0x8ce07782ca8463 0x38411dc44f0ddd) (w 0xbc62da850a81c3 0x112c3c48a030225 0xd2626a81a68227 0x21d2211c2e70591)) (q (w 0x192c11d468f8c22 0x44e089844b0f12 0x924164810105a1 0x1d9c04382990676) (w 0x1b0c3c1866902ea 0x38607081130132 0x8ea089c0991125 0x19aa070c81901c2)))))) (q (q (q (q (q (w 0x11343b5423b8d5e 0x19a6082809e8c97 0x192c1838659121d 0xd8c2ea861d05d2) (w 0x3a44d780ad066a 0xb6c1ac87250652 0x13542e042e981c2 0x2134174861b0ad6)) (q (w 0x119c2328835002a 0x4b41e283cf0796 0x26bc0a480b90186 0xcc4199872500ca) (w 0xb6c1b183590652 0xba607080e90baa 0xb6c1ac83350fb1 0xd62174c0e105d2))) (q (q (w 0x10c0ff44658652 0x192e112823888cf 0x19448185cf0f5d 0x4400480db029a) (w 0xa8c19482310532 0xba407080e9084e 0x19664fd80e08463 0x1c01183cf0c95)) (q (w 0x53405280db025a 0xccc39280650292 0x185434340a58662 0x8c432c80a506be) (w 0x38407484270546 0x173c30440a585d2 0x29422786f88463 0x184c4ed40a585d2)))) (q (q (q (w 0x190e321807a85d3 0x119607082db08c9 0x1c22325c3950a11 0xd7c22789e90c2a) (w 0x38607084650652 0x2d64ee80b51231 0x1854232c4a70991 0xcd430983608cb3)) (q (w 0x19ae207808686c3 0x29605280e10169 0x26d205ac5c30bc1 0xda41cc40e184a6) (w 0xe5e1b483968733 0x12ca1cdc3690735 0xfe42c844b387ee 0x163e1fc858e8b23))) (q (q (w 0x10921c8c3670721 0xfdc25a442586d6 0x17864f287da896b 0x7c22c6c3f90b19) (w 0xbc07941f18062 0x10561f9841481e7 0x15a1f9c3f3082d 0xb402a4057805a)) (q (w 0x166016805880ab 0x2da1c7c367071d 0xfe448d40b787ee 0x8c619f8230882f) (w 0xfa1ffc3ef07fd 0xd941bd403f8052 0x77601581dc86cb 0x23e21bdc2951171))))) (q (q (q (q (w 0xda448846878532 0x20662ab89528d5f 0xba241fc76d13b1 0x12144c542e98506) (w 0x21ce1b68872909b 0x240a1fcc3f91219 0x185449b48938532 0x22e60048950914b)) (q (w 0x23222d9c9c10b65 0xba413e48c385ba 0x176184805c84fb 0x1ea01ec3ef0079) (w 0x1a5c34a407b8c82 0x190633b865e85d3 0x194a32dc6770cb5 0x19b431d46538d36))) (q (q (w 0xdb61b680148c77 0x521b3c3670029 0xdac00a43c38786 0xda61b4801486d7) (w 0x521e5c3cb0029 0x1e5400a465f8f2e 0x19de39f80148cdb 0x5234ac7290029)) (q (w 0x1e9400a46978f5e 0x1ca63d380148d37 0x5239fc79f0029 0x1df400a47518ea2) (w 0x1bce37980148efb 0x523cac7ab0029 0x1ea400a47978f46 0x4600883d0802b)))) (q (q (q (w 0xf42004c00907a1 0x1b141e840138026 0xe661fa839887a3 0xe6a1cbc3f5072d) (w 0xcc1b4439b87ea 0x197e364865e86d3 0x1aba1e8c6cb07a1 0x1b1c33646af87ea)) (q (w 0x19de35d86768cdb 0x1a5a34ac6b90d29 0x1b6434d46978dc6 0x1aee36d87288d37) (w 0x1e6a362c6d30e7d 0x1af43a846c98d9e 0x1b3e361877c8d97 0x1e5236cc6b30de5))) (q (q (w 0x1b5c3cb46f38dbe 0x5636e80148e53 0xf213ec61304f9 0x240ec403d829e) (w 0x8e42a8855d0026 0x8403841d9847a 0x1b761b3843480e3 0x2439fc0110d91)) (q (w 0x1d463e282150432 0xbe2093c1270795 0x174c1e581270542 0x1df62df8434824f) (w 0xbe23cac5b70865 0x174c0938797853e 0x47417b412788ba 0xa0422ec897010e))))))) (q (q (q (q (q (q (w 0x10c04f427584ea 0x1e6e2e782f28503 0xbda3cfc299067e 0x1a5a19ec11d067a) (w 0x10d23d1c80903da 0x10d23d2c3e707c6 0x1e941f4823d07ca 0x4942e986468f4f)) (q (w 0xa8414f83ca8f53 0x1ebe26985c08f57 0x114c464c4510de9 0x1bfc22a87b691b7) (w 0x115437e48db91b6 0x11543e048df8f6a 0x204c3f448eb8e12 0x1ca422986d89027))) (q (q (w 0x23e622987fc91ef 0x42481c40f013d 0x4a312c2a10c4a 0x212a1aac21506aa) (w 0xb6c1ac88a301ce 0x9cc16349078652 0x135c29c42c784fe 0x14f431f490d8b0a)) (q (w 0x16dc218426384c6 0x246e03282389223 0xe3a49bc5850a11 0x254627784ed07c6) (w 0x21ba39fc0130e7d 0x15a44a9c0130022 0x17a42f685c50b8e 0x26161ca83ae92db)))) (q (q (q (w 0x10fa4afc26512bd 0x15a4004498b8b76 0x17a42f685c50b8e 0x1084009836a931b) (w 0x11142208033083e 0xa5c05f82b0936b 0x1db44c6896c937b 0x4400486ce92db)) (q (w 0x16c115498d8026 0x244a9405b84ce 0x99e0d185c08457 0x163a4a9c37309cd) (w 0x2706284850d04ae 0x1d124e1c291055d 0x165a4ecc7eb0362 0x276e271888d911a))) (q (q (w 0x27760b881690e31 0xd3a4f0c1b109c5 0xbec45f49e390f6 0x21ec1a648bf9336) (w 0x1e0e3c1898c93db 0xd8c1ae83331145 0x27c642382a8931b 0xc8c4f9c5770c05)) (q (w 0x1cfe004873e93eb 0x17aa4fbc87b0549 0xa3a4fdc5c50aa6 0x20d24ffc08500fe) (w 0x1454275406980d2 0xdfc2504a0386fe 0x281617486648943 0x24820eec65303b9))))) (q (q (q (q (w 0x74415b46538666 0x28262b285ea940f 0xc9612f83250699 0x9140fa84df0b2d) (w 0x1702130c2610486 0x1e4a26fc36b06da 0x18643fe486d90da 0xb4c1584a0b8c1e)) (q (w 0x74c3fa4a0d8522 0x18344f44a0f8e8e 0x25740094a118e12 0x113c508495d8382) (w 0x284e22786ec9423 0x26760fa83231339 0x17a234ec2910d39 0x4400a4a1592ca))) (q (q (w 0x1f463e880130012 0x1e3a50bc5590ac6 0x17a250cc7830abe 0x28465088a1b910a) (w 0x183450ec4530fb9 0x1cfe3e2873e943f 0xd4250fca1f0fcd 0x2624337899f01ee)) (q (w 0x244c17d8665103e 0x286a4cfc1b504de 0x284650886fb143e 0x4c00480110de5) (w 0xcd416547d58faa 0xb4c19a82c8943f 0x113c3f24a218522 0xd72508ca110e0e)))) (q (q (q (w 0xd72511c33505a6 0x194e16983630ca6 0x23b2512c41f0b81 0x14542764a27866a) (w 0x74c3f08a2989a2 0x151c2a087430fbe 0x131c1fd89250a76 0x11543d987db094e)) (q (w 0xc04310861f089e 0x164c2ea834b04de 0x2fc06787289457 0x18543f34a2d8e32) (w 0x1e14517c4530fba 0x28ce22a87b29463 0x2844515844f1461 0x186c30987fc9457))) (q (q (w 0x1f7430887e69463 0x113c51ac7e308a6 0xc1c3a74a2b9456 0x100439f4a378602) (w 0x14542638931126e 0x1f8425384d1072a 0x164c4cf861f0fbe 0x1ecc22987dd0baa)) (q (w 0x28d43c287db08aa 0x28ac2278757145e 0x274c4f5499f9422 0x11142db840f01e2) (w 0x22bc253843f098e 0xd4c37a87090e06 0x1be4359844d13d2 0x27ae0e982ae915f)))))) (q (q (q (q (q (w 0x267c457c8af0df5 0x13640f6850a933f 0x1dba515c5191423 0x18fa4cfc99f1426) (w 0x180235ac6b50e1e 0x2112387c57b0b96 0x2fc3644a13861a 0x129c3f34a2f819e)) (q (w 0x114c3ee84c90fb6 0x17624cfc99f089e 0x267c457453d8a7a 0x20e62688838915f) (w 0x267e38d80bf0d75 0x1fa24a1c2651285 0x1f0251ac7b7072a 0x181a51cc7fd10ea))) (q (q (w 0xdfc0084a3b8646 0xeb42bc801d06ce 0x7b428483b51262 0x13442068949072a) (w 0x1b8c3ec87c10fe6 0x9bc4274a3d9012 0x28fe05f82b4909f 0x29060778421114d)) (q (w 0x267e38d80cf133d 0x290e2a382691249 0xa92522c54b13c1 0x291e2ec8837906e) (w 0x1652524c541036a 0x17622cac5d910ae 0x152c525c82d0d56 0xba42cd4a4d948a)))) (q (q (q (w 0x294642b8596949f 0x177a2c4c5890c05 0x129c3304a5390b6 0xa14205883c94ab) (w 0xa6c14e8366907b 0xa4416b82cc94af 0xb2c0f7892c94b3 0x24b616d87250592)) (q (w 0x296e23c84a50991 0x132426784ab0cd5 0x121420384ce8cd7 0x297e012839094bb) (w 0x227249cc5bf1271 0xa644664a61836a 0x223644684e0919b 0xbd213dc28b04f5))) (q (q (w 0xaaa145c2a10242 0xa2c37982ab853e 0x10d427485ea94c7 0x29962df843089d3) (w 0x2982533c4d10a19 0x11fc2f44a618166 0x150c2cb4a698b8e 0x21ee43d82a694d7)) (q (w 0x432536c027071d 0x29be0658433003a 0xac2538c4d70b81 0x10642174a73818a) (w 0x29b653684ea94eb 0x269c2df816102c5 0xe4a4d3c4450886 0x228c1ad4a7787c2))))) (q (q (q (q (w 0xa6c0f682d094f3 0x29f618b834c94f7 0x25d24cbc9970595 0x8c1024a7f8b76) (w 0x98c2ec4a818032 0x9bc0da81f484c7 0x29861b98a609507 0x29e2469c8d30bbd)) (q (w 0x29e60c381770e4a 0x265e0a88155132d 0x2a16056846b0861 0x2232543c0c7086d) (w 0x34c431488d8a82 0xa5414b886e90c7 0x2a261ec838e90df 0x2a161538a850bb5))) (q (q (w 0x198a545c17106a1 0x167e14689210b3e 0x26b208fc11f08d1 0x184430044698afe) (w 0x245c3b54663894e 0x26b622984510dda 0x3ac3b584550dd9 0x129c21f8441072a)) (q (w 0x1dc420c89ad0ee6 0x3ac45e49ad8ef2 0x1dac3768773072a 0x1dbc226844f0896) (w 0x1dd43b88779135a 0x26b628989b8917b 0xd741ad8997082d 0x11a448f49b9866a)))) (q (q (q (w 0x5dc043491f93ae 0x15e426b850a951b 0x15e426b864a951f 0x2a360c38a8c9523) (w 0x20e2549c57f0cc5 0x144c45d48398a26 0x2be05782a6952b 0x2752454c60b1151)) (q (w 0x79c16e80eb094e 0x10fa54bc7710ef2 0xf541b24a99894e 0x29521eac4e709c6) (w 0xb744564a9b872a 0x2a7623685da915b 0x11c418f80b1121d 0x2a860758858953f))) (q (q (w 0x1c9404380e7059d 0x2a8e172828704f2 0x26fa552c4530dd9 0x2406b49bf8c26) (w 0xbc4154aa78022 0x2aa61e586c506d2 0x25ea444c1c51111 0x173451243eb87d6)) (q (w 0x94412a81a692f7 0x14741ca850e9557 0x2abe137834c955b 0xda42864ab18626) (w 0x6fe26881cf037e 0x1e420e7c29d0cfd 0x81233fc31f0622 0x1fd2559c201012a))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc3ee873114c2 0xa6c1b44ab5946a 0x42c00c810e956f 0xa6c0f682cc9573) (w 0x12942e686049577 0xefc107807a957b 0x55e0ab80f2841f 0x1b6061806d0289)) (q (w 0x51619b85830c05 0x81a19bc32906b5 0xd9a55fc02d0062 0x2b06218842f0182) (w 0x1d0a561c3950765 0x1d12562c78504d6 0x222a563c78704d6 0x72c34b488b852a))) (q (q (w 0x1443924ac9837a 0x2afe55f82c9040e 0x25820abc0a702ad 0x6c10349618536) (w 0xd141644acb8402 0xc416641e383c6 0xf841c84acd805e 0x177a567c4330862)) (q (w 0x11ac345c4e10d16 0x2b46219843106de 0x2b4e30482c5088d 0x2b560de81cb06d5) (w 0x107456a85bf0565 0x18040b084b295ab 0xa740794ad78c06 0x2b6e21285c095b3)))) (q (q (q (w 0x2b762e7833f0c05 0x2b7e166815d0591 0x111a570c1210295 0xdb2571c42101de) (w 0x10bc21880250146 0x2acc02b820495cb 0x1c940b1808680af 0xe5e019839695cf)) (q (w 0x2b9a432cacd10c9 0x154c2f34ae98b7a 0x299e28b8a6695d7 0x16f40f3851d157d) (w 0x188e2918622957f 0x79c28e8abf1105 0xa1c13c8ae89107 0x79c1ca88830a1a))) (q (q (w 0x72423342798a3a 0xca414c82c89107 0x119e1438466957f 0x17b2574c1e714cd) (w 0x6244124aed8aae 0xe6420784cd098a 0xf641f948258b1a 0x4c008869695df)) (q (w 0x6e42734af18fb2 0x121400941b986ea 0x25c02a437588f2 0x86610c82f895e7) (w 0x2bd606481cb0565 0x7d4326c64d0549 0x6440c289a295ef 0x2be613781f49347))))) (q (q (q (q (w 0x2bc2481c0651205 0xe623ecc7d90012 0xcc1cd43998066 0x1abe01986ae8737) (w 0x21ba038c3e500e1 0x1db4115486f8526 0x1db626b89368457 0x21b2486c5cb1219)) (q (w 0x154c50b486d9416 0x282e0698a2e926f 0x2a4250bc5591529 0x156c2504a2f8a32) (w 0x280e2688a028943 0x25e251fc297147d 0x184c0a2497989a2 0x220e13f8882828b))) (q (q (w 0x26924cbc347132d 0x145c0df4a91861a 0x188e31188b8837f 0xd52448cacd1121) (w 0x1c4c35a4355853e 0x167e2d2859e8d6b 0x9e22d2c5bb15c9 0x21ac335427985b2)) (q (w 0x1c4e01988248cd7 0x15d2131c27104c5 0x21722b6c56d078e 0x20438945758832) (w 0xb9402681068e27 0x15842a887d4904b 0x13640dd89b090bb 0x18f40b9486b853e)))) (q (q (q (w 0x22e616d82ca8c7b 0x26c628485b5113d 0x6ae0d981ab0c51 0x129c072c42101c9) (w 0x61c030814c8367 0x2a5609282f480c3 0x17443cb4ae58ba6 0x15e42bd88088f2f)) (q (w 0x2bee31385d695e3 0x1a2e2a583730d15 0x191257ec21d0f2d 0x173c0a24aff83a6) (w 0x1df61c6877c828b 0x1e6a50ac48f1429 0x1a24271432f865e 0x174c3d588e68f37))) (q (q (w 0xf1c43347ab824a 0x179c1f385e890cf 0x2c40b488b491cf 0xe140688432916b) (w 0x7ac48d845c9603 0x4a0f5c19d034a 0x4ec219445d8f2e 0x159c0094b03885e)) (q (w 0x2c1e0e08644960b 0x76611e856103b1 0x2c262b485570025 0x1eac2e484950bd6) (w 0x21a585c00d000e 0x136c3cb8aab02b2 0x26cc48d806f0026 0x1c3d5829f0376)))))) (q (q (q (q (q (w 0x224a26dc215001a 0x1bc03280130ba2 0x246e00680070f56 0x4a4d9c5551609) (w 0x1eac0a487970926 0x1e5e10a800d000e 0x2aae398826f0ff1 0x1eac13b84db03b1)) (q (w 0x56448d800d000e 0xa7c10a82f305f2 0xc4c4fb834c89b7 0x70c4d9823e960b) (w 0x26ce24484c68387 0x1ffa586c33f1011 0x2c0a587c75f036a 0x16dc451823d07c6))) (q (q (w 0x1eac1aa806f0556 0xbdc08e800d000e 0x173c4044b03842a 0x1cda586cb0d0556) (w 0x2c4e10a8b118f3e 0x2442435c1e110d5 0x31c2114137826e 0xbdc13a8137029a)) (q (w 0x31c5818422826f 0x16dc43581370f4e 0x2c341aa84930556 0x1c3d582151236) (w 0x4de14f8b07001a 0x4dc003800f0f45 0x2c3209bc2ab0b9e 0x1e7c40747a783da)))) (q (q (q (w 0x2c5610a8b0b1607 0x219458bc4190b81 0x136400780c705ce 0x1e4c582876490cb) (w 0x2c144868012960b 0xc8c432814d0926 0x219626c81a70352 0x18be189862f155d)) (q (w 0x1e5c17788651629 0x96c13a82350226 0x2c1c00680070f56 0x69c09b886b1236) (w 0x85458684d90f4e 0x18bc3c94797853e 0xca43cf862f9006 0x1e5c11e853b0646))) (q (q (w 0x13643d381a70352 0x1c3d581c3026e 0x2c4c006829f042a 0x4de586886b1236) (w 0x4dc3d3c79f0ec9 0x4de10a829f160e 0x4dc432c79f1019 0xa7c583879703b2)) (q (w 0x85448d8b0d10d6 0x2c0c00680070f56 0x203a09bc2151616 0x2c0e11e87979612) (w 0x1eac10a891b04ea 0x8fa582c00d000e 0x1eac10a891b0f2e 0x17aa3cbc00d000e))))) (q (q (q (q (w 0x26143e04b0b892e 0x16444c2c7f3089a 0x2c2c1c980130a72 0x92c1478095013a) (w 0xa7c40788dd05e6 0x6ec0d18b050b26 0x246c0e18797046a 0x3400387ab042a)) (q (w 0x2c0c09b87e7026e 0x1c3d582151236 0x164610a879f001a 0x7042e484db10c9) (w 0x1e5e10a891b047e 0x1e5c40588dd09b5 0x85448d823f0382 0x217440544db8b22))) (q (q (w 0x1eac2c884db1612 0x163a26dc00d000e 0x173c2c74591849a 0x25402a47978ba2) (w 0x277c191862e90bb 0x2922317c79f0a82 0x27c435648658626 0x1f9c059846f0bae)) (q (w 0x8f429d87090eca 0x10fa4f8c2390352 0x27c64f8875b156a 0x27c455ac15705a1) (w 0xcac15582f70b6e 0x62c0c18a8d096a 0xa7c196832f09b6 0x7040e1813703d6)))) (q (q (q (w 0x9d4435891b0472 0x3400387ab042a 0xcae1f4849883d7 0x1754082861d06c5) (w 0x3fc1e48ada93e3 0x27c20a861d06c6 0xd542e8889713e2 0xcb425a84d90026)) (q (w 0xa7c197886b03b2 0x1754195814d01b6 0x8e40e087ab09b6 0x3c10a891b04ea) (w 0x7ac0068137000e 0xd8c3348896865b 0xcb41ee861d06be 0xcbc43581d9047a))) (q (q (w 0xcac0a680db053e 0x7043d584db0baa 0x85448d82750472 0x3409b8007001e) (w 0xfa40a6432d83d6 0xca4483835501b6 0x9d411c81c103d6 0x3400387ab001e)) (q (w 0x7ae09b891b042a 0x7b453d80ff0591 0x8e61d4809e81ff 0xe5a082c1050a4e) (w 0xb3407580fd0472 0xfe45088511020a 0x3fc19d82ef010e 0x3c0a4814d01b6))))))) (q (q (q (q (q (q (w 0xcf43cf81370386 0x21ac48d81d9047a 0x13640f681a70382 0x1c3d58215053e) (w 0x149c50840fd801a 0xfa4009823d0a52 0x69c0e081d901fa 0x70c43581ed09b2)) (q (w 0x1c3d582151236 0x240a07fc29f001a 0x284428880ff0756 0x4c2e885291126) (w 0x1eac07e83e90656 0x175409b800d000e 0x8f40f684d909b6 0x117207ec2151236))) (q (q (w 0x1c3d583e90272 0x3ca07fc215001a 0x3c53d82c90202 0x60406d410183da) (w 0xcec17780870296 0x3c21285c10202 0x246c00680070f56 0x69c0e0833d026e)) (q (w 0xa7c10a84d903da 0x108a06dc0fd01fe 0x1e5c2db8259122a 0x36c1ca851107f2) (w 0x76411e879f03d6 0x69c0e0886b1236 0x85414f84d903da 0x36e00680070f56)))) (q (q (q (w 0x7640e185270a19 0x7b40d381c110d6 0x1c3d5829f09b2 0x36c10a891b001a) (w 0xb2407582e681fb 0xfe43cb825914f6 0x3f41cb85271422 0x70c11e81d901b6)) (q (w 0x3400387ab1236 0x7043cf81eb10d6 0x85426c81ed034e 0x112c3fa40db853e) (w 0x18bc39b40fd8fbe 0x13343b280fd101a 0x1e5c04e85c10872 0x164420b8397051e))) (q (q (w 0x149c508850d049a 0x21ac26d85d50c3e 0x7040d4879f03d6 0x1c3d5891b0386) (w 0x13640f681a7026e 0x3406d8277053e 0x1e9a07ec215067a 0x13640f681a70382)) (q (w 0x1aa207fc215053e 0x11ac2eb81018f36 0x14441d283a907da 0x150400985911422) (w 0x6a43cf81eb0c5e 0x3fc07e833d04ee 0x7b40d380db046a 0x246c0e1829f09b2))))) (q (q (q (q (w 0x3400387ab042a 0x9dc3cf880d09b6 0x85419e800d01b6 0x246c0e1879f1006) (w 0x85400680070f56 0x36e43582151622 0xd4207ec6a90bb1 0x36c58640ff93ee)) (q (w 0x125c2418012820b 0x70e149822a826f 0x1f120ecc6270bb1 0x1f220f5c7c90cc2) (w 0x8ae1fa83f706ae 0xfd41fb844f03d5 0x8d60698a0c83d7 0xfe01f863900f5))) (q (q (w 0xac211cc48f0bd9 0xb32126c29105ae 0xb5c159427581c6 0xc5c52642ef8522) (w 0xcf606482b68657 0x7140ea841d06d5 0xd7e062824c86ab 0x7ae0f5822b0df1)) (q (w 0x213a115c2e11325 0x151c2ec43a98632 0x151423b85de8757 0xfb60e5833c87d3) (w 0x1f521fac2990599 0x1f9438e84930902 0x1fac2b2874487ef 0x10c40128a5687f3)))) (q (q (q (w 0xc4443d884e882b 0x19340fd44238162 0x146420683ac884b 0x11760c4814c8873) (w 0x22ea23bc54313c1 0xfac1c74591870e 0x20c415443eb8042 0x109230fc1b50a82)) (q (w 0x18be0d7830304d2 0x10c4056836f1139 0x11842e04639885e 0x25c04e820688c3) (w 0x6fc31180568c9b 0x15042ca405789a2 0x10c44588a5e8cd3 0x9421846f9885e))) (q (q (w 0x145c02b4797885e 0x7400c843680af 0x251a00ec1c90406 0x104c26747a7837e) (w 0x189400484de8f57 0x203a312c1eb13be 0xc4c38646498c92 0xeda33fc67f0e3a)) (q (w 0x1c760228381080a 0x23143c8831d0e79 0x6d42a084e28f8b 0x1d3418e880e8f93) (w 0x173c14f89a890f7 0x12c1c08ac2912f 0x201c189878c8097 0x214e52b8852913b)))))) (q (q (q (q (q (w 0x21a40dc1eb1035 0x7ac449408783d6 0x23060f588c09127 0x20ea452c1eb1149) (w 0x7ac421483b83d6 0x23160f589209087 0x9da448c1eb1121 0x7ac461427783d6)) (q (w 0x9f60f5827c9187 0x23ba467c1eb119d 0x7ac4e948ef83d6 0x44e0f581129207) (w 0x241a392c1eb0e49 0x7ac009490783d6 0x246e0f589b48027 0x228a163c1eb058d))) (q (q (w 0x7ac00848a383d6 0x260f580088023 0x194a490c1eb1319 0x7ac4ae465383d6) (w 0x9ee0f5827a928f 0x2a32496c1eb1259 0x7ac2cf495d83d6 0x26360f589a68b3f)) (q (w 0x29e248fc1eb123d 0x7ac57349a783d6 0x274e0f58aa6936b 0x136a4f0c1eb1545) (w 0x7ac1ba44db83d6 0x27c60f58b0886eb 0x9e2447c1eb111d 0x7ac196427983d6)))) (q (q (q (w 0x36e0f580da865b 0x4da082c1eb0209 0x1064408413783d6 0x108c40641eb8912) (w 0x24443f349f78f26 0x178e4b280b50bc6 0x297e13781b501fd 0x441e8800909bd)) (q (w 0x16644fa834c94f3 0x199441182e90ce2 0x207c3138a8493eb 0x1ab40568848950b) (w 0x217c3fd484995a2 0x2a8e2488782951b 0x23b430087131205 0x142a389c033094e))) (q (q (w 0x12b44154aa78afe 0x2b0e13f88929057 0x297e3958a5f0f71 0x2b463fe848f0e3d) (w 0x2b6e3ee848f0e29 0x2b9e0178031059d 0x29864008a610fc9 0x227a581c81b0cd5)) (q (w 0x29843df49b99372 0x24a42664a618e6a 0x12c42c180869253 0x160e48186050c06) (w 0x110e01780330885 0x200c582c1b50c71 0x295c5124b099022 0x134425083870fb2))))) (q (q (q (q (w 0x289651786e3142e 0x1fcc20c84871611 0x10e41be87d89613 0x200a585c395145e) (w 0x27dc524871f03d6 0x203c3248b0b101a 0x20241ca89311612 0x113c3f349f78fe6)) (q (w 0x23e447589f71613 0x204a4fbc0f50e6e 0x1db44e94b0d81ea 0x14542198491092a) (w 0xe5420c83831022 0x144416185c09623 0x12443c1858509ae 0x170c3c581b50c72))) (q (q (w 0x22d4132805e8587 0x138c33d83d70c76 0x18d441683d5026a 0x199c3328039006e) (w 0x2c418882a901f2 0x11ac24a89dd0e32 0x114c3fa81b50c72 0x37c2568b110586)) (q (w 0xa8c1ca88a70cc2 0x10641ce842701ea 0x1fda01bc9f7161a 0xde01b803988a6) (w 0xdc02fc4530e61 0x1e3c2a78a18806f 0xdc07a88da81bf 0x6a429d8a46806f)))) (q (q (q (w 0x1454268894111fe 0x11ac056890e81f3 0x1702161c433026b 0x1ddc46e83d58532) (w 0x10d21ebc31305f6 0xa74336838d01a2 0x19b231ac7110536 0x2c04579463b8026)) (q (w 0x14541ca83b3075a 0xf52333c4190706 0x3e446d43d58b9e 0x1e243fb83130cf7) (w 0xdc07a84530ff6 0x28661c28436921f 0x192a523c5191355 0x28ac42c84430b4a))) (q (q (w 0x11ac3db8a350a32 0x15fc35485db08aa 0x106415287f91046 0x1fa418981b51492) (w 0x114c3fd87f50fee 0xde487803713ee 0x17c01b84530f11 0x120c3a8879e806f)) (q (w 0x1c543a1876f092e 0x1f8c1ca89ac90b3 0x76c541490f8fb6 0x2c0622787dc9507) (w 0xde01b8b1188a6 0x2c4e2bf85190b51 0x25044eb801b10b9 0x6405180d690bb)))))))) (q (q (q (q (q (q (q (w 0x129c0f584330882 0xeb442e839b0832 0xe0c206851f076e 0x1f6c43087168033) (w 0xe6e0f5871a8147 0xd1438a8adb1605 0xe541e48661005e 0x170c47684a7096e)) (q (w 0x184440543b78c1a 0x643f7485d8c1a 0x243c3f040198fb6 0x1fb44d687ee921f) (w 0x121c2f44b03872e 0x15fc3f14b158b86 0x2c663008b150fc2 0x275c2628935016d))) (q (q (w 0x10342bf8875068a 0x1fbc24385191152 0x2c6243ac7db0fda 0x21d62e18875094e) (w 0x1f944038a9b0fe1 0x21d642e88751633 0x1fbc3f18a9b1009 0x25be0da896e9637)) (q (w 0x6458987eb0a76 0x103430882a30fda 0x2436240199636 0x2c4c252855f0022) (w 0x103450889330c02 0x1fbc2e185190afe 0x217642e87f10fda 0x1fb43f7840d1625)))) (q (q (q (w 0x2c563068b149267 0x28a46cc29911b1 0x2c543f040a38b86 0x2c6430680a3076e) (w 0x28e22788750846 0x28c3d98b150f7d 0x1faa051c455089e 0x1fb400c80f910ca)) (q (w 0x137a00cc3130fb6 0x7b439f88770e3a 0x14544a4876d03de 0x16fc2db842101e2) (w 0x10fc498802f0fbe 0x129c1ca83c90cc2 0x1f841cd87fe876f 0xe6e4328423076e))) (q (q (w 0x275c48c84890fc1 0xd44153825b0162 0x176c3568675108e 0x1314266846b02ca) (w 0xe6c58d8611081a 0x113c07a8019094e 0x27dc01b80a30626 0x25ec2e580128033)) (q (w 0x18d41c483690b82 0x13442448a750f2e 0x219421187b90e22 0x106422080ef087e) (w 0x19bc494439b894e 0xc8c4818a850826 0x1ef4308857f0c0e 0x106425384430736))))) (q (q (q (q (w 0x643d987b50f76 0xdc4fb80a30626 0x1dfa00cc455089e 0x1e343c387851536) (w 0x27dc22784550032 0x11543954019806e 0x129c33088b70147 0x6401b89f70e5e)) (q (w 0x1cbc45b843e806f 0x108e227872c8737 0x26c200cc019006e 0x184c1ca857f0a32) (w 0xe242b384f2806f 0x1eee309891c8c6b 0x10da43ac4951411 0x183c430487788d6))) (q (q (w 0x247622987fa90c3 0x24dc20c847f1021 0x145450b88ff0fde 0x227a494c38309a2) (w 0x158c45549378b0a 0x1ca24fbc49113af 0xa7414d84ad0012 0x227c2e086050b0a)) (q (w 0x1fa42688419066a 0x114c30789f70fee 0x282647c891d0032 0x4400980090d75) (w 0x138c29d8a8c9537 0x6d41548665105a 0x114c38c87f50162 0x282448e801910c2)))) (q (q (q (w 0x21dc2ed486191f2 0x44009836690ef 0xe341c483d11413 0x2c6600986ba951b) (w 0x1fdc3f4866711b5 0x19ea58dc0f508a6 0x114c3fb8719063e 0x2c7643080f51636)) (q (w 0x23da58fc7bb0fdd 0xcb43db846b1432 0x1d1c22a85d70516 0xc7405686a90ee6) (w 0x292430f8689060e 0x1eec3fc87c90a82 0x114c3fb87f5066a 0x218447c801901ea))) (q (q (w 0xc7c5244a19963a 0x2c8622987190fea 0x6422987bb0ff1 0x2c7450c8b2111f2) (w 0x2a7c38d4b1d90c2 0x286458e8b238fee 0x6c1d8486190c2 0xe1c50183dd09de)) (q (w 0x107c210836b0e7e 0xc41ca851509a2 0x218450e4a199292 0xfdc582880090c3) (w 0x21842e585c30b6e 0x200658d812f11f2 0x2c163fc803711b5 0xa94332882d0f92)))))) (q (q (q (q (q (w 0x1fd43b981b5060e 0x3d440084530fd2 0x23e443085cf0032 0x1272400c0391636) (w 0x14544088395138a 0x3d422987e911b6 0x173440085c30b6e 0x201a4e2c8f910c2)) (q (w 0x170c48e4b1b9646 0x1fa248ec8f910c2 0x2c8448c8a9f160a 0x200458d89c5123a) (w 0x21842e1801901ea 0x1ca2400ca1d11f2 0x218600880090026 0x29d2400c44f1001))) (q (q (w 0x121c20c85c1082a 0x16462a98590882b 0xe5452089c10f46 0x1fcc51285151292) (w 0x247649f880909a2 0x134449f84151611 0x1b8c40487f3101e 0x4400986c4938b)) (q (w 0x154c55e8a1d8012 0x1f6c4fb8827066a 0x27de30a8a270c2a 0x18544fb8a270fe1) (w 0x2a34242842e93ef 0x172c2e687e50faa 0x27de4fb85b70b86 0x28724ebc48b13ad)))) (q (q (q (w 0xcd444f8abd0b0a 0xb4254fc6150fda 0x21c45d80f109fa 0x2c1620483dd07b2) (w 0x27164e2844f13ed 0x27de24384190c71 0x200c0da87f31612 0x6440089c5101e)) (q (w 0x170c30a85e89637 0x289c2e18a9f0916 0x298258ec6150b86 0x1f5441d884d129e) (w 0x181c2db85cb0b16 0xcd425388ed157a 0x2c7440387f10dbe 0x644e28b1b0c2a))) (q (q (w 0x7bc043494f9002 0x1de24e2c949081e 0x1754183887b13be 0x14541ca892e90f7) (w 0x202407a88eb125f 0x29864008b090fe6 0x21a46ac48511a9 0x10bc20485bf0ed2)) (q (w 0x53258dc485099e 0x10041cc406780ce 0x20ea200c43f098a 0x10bc58d85bf0ed2) (w 0x1f6c255858b0712 0x181430187ed153e 0x113c19a861511da 0x2c6e00c880114c2))))) (q (q (q (q (w 0x2a7c58ec4850fb5 0xd2c58d80e9144e 0x20045308615129e 0x2a342174a278032) (w 0x2c6e22787da953f 0x17342e585b7153e 0x2c7254fca61144e 0xd2c50e8a9f01d2)) (q (w 0x172c4a788010032 0x2a7e5308a270b9a 0x132a58eca8d14e9 0x162c3b48b051076) (w 0x129c30387e10e7e 0x16e42278b1d0c2a 0x2a7c51385cd0b96 0x2c8600c880114c2))) (q (q (w 0x122454689d30865 0x2c142664b23890a 0x129c303858b1076 0x1cfc3f087690c2a) (w 0x2a7c59080e91646 0x641a580f50546 0x16dc2dc894f1002 0x298451385cd0b96)) (q (w 0x289e00c8a61066a 0x10dc1b7887b105d 0x28bc475487b815a 0x3d443d861f101a) (w 0x21ee3f981b51012 0x10dc22a837d0f81 0x186c406861f015a 0x203458588ea94c3)))) (q (q (q (w 0x202407a8a9f8c3e 0x62c2674b058fe6 0x2c421b871f07b2 0x1f645308b05015a) (w 0x24c41ca88ea94c3 0x202407a887b14c2 0x186c3d5487b8fe6 0x199441687c9101a)) (q (w 0x1de40c98307054a 0x1b8c43d83290e4a 0x2c454f461b836a 0x186c24484790e3e) (w 0x202440187f31612 0x253c400801901ea 0x172c49b461b944e 0x10042c5883a8f57))) (q (q (w 0x16dc2538615109a 0x138c2cf869e8803 0x101c4168769114a 0x1fbc33285b90afe) (w 0x6d430f82a9163e 0x2af43f687ab143a 0x11543da459f8c2a 0x2c438b818b11aa)) (q (w 0x1fac3d58a1d0b3e 0x187e30a8abd0fda 0x24440c5840113a5 0x181c2e586590886) (w 0x187c25388ed0832 0x185455e80f50546 0x1f6c059859e8803 0x20ec23240b38fd6))))))) (q (q (q (q (q (q (w 0x129c303858b0ed2 0x100405988ed0b72 0x186c30a894f144e 0x1f82059c8010032) (w 0x1004059859f889e 0x20044a78a270c36 0x6430d83350032 0x100630f87da8167)) (q (w 0x2400883690cc1 0x1f8a30fc48506ea 0x1dbc2bf83071492 0x172c30f87df0fc2) (w 0x129c47686070b9e 0x3a430a8abd0802 0x186c05983350696 0x64400894f144e))) (q (q (w 0x34424980608167 0x17e059805e80c3 0x23b42db839b0145 0xcd402f8615094e) (w 0x6405987370e5e 0x17e14e8ab68033 0x1f62051c4210b81 0x3fa059c49108fe)) (q (w 0xbd2068c1b704d6 0x1dc419f8299156a 0x299a1cdc5c305f6 0x1704200c1e700be) (w 0xcfc14c82d08c37 0x1a7e24888608cb3 0xe6a3e4c05f0b81 0xe6e3f687f103ce)))) (q (q (q (w 0x247a400c60b0bd1 0x11a41a2839704f6 0x170c30588a90a1e 0x15fc49a87f103ce) (w 0x24ec30d487b8a36 0x299a30dc51709a2 0x22452c0f9072e 0x16f426c84df0096)) (q (w 0x14343b684ad0bf2 0x14745568443087e 0x79c20c8a41072a 0x2c342fcc8db0097) (w 0x235607a801911f2 0xe247cc5cb0f5d 0x15dc56e403991aa 0x1434565805e91ab))) (q (q (w 0x1e1a48fc5bd03ce 0xc14386439b8736 0xbec3b743058ece 0xc4c3f249378f0a) (w 0xbec3bb494f8f0a 0x1e4451b8766944f 0x16dc2e185cf07ae 0x22530c2a30b6a)) (q (w 0x4940e4827f130e 0x277c3b487291126 0xa64145886b05ea 0x1fec3a38773067e) (w 0xc4c18782fb0e32 0x261e3c48a610622 0x1dba01cc0391621 0x1dc254fc7e5060e))))) (q (q (q (q (w 0x1aea556c7f1060e 0x26e255ac00b0006 0x1f6255bc60f0b86 0x72414088190812) (w 0x52409281210d2e 0x224c0c4827f00ca 0x1d343bc88dd10d6 0xc3c17d871f15a2)) (q (w 0x12dc37187930622 0xbec38542818baa 0x2854182c3050622 0x2c54476833f126e) (w 0xa04530860d0736 0xe400c80f50baa 0x1e1c189839a8503 0xda40dd82028737))) (q (q (w 0x9fc4d9801d012e 0x162c27d80871036 0x25c474401d8912 0x9fc44189b306d2) (w 0xd1448182bb1036 0x3bc078801d0c12 0x198420c81e70882 0x7620c8443094e)) (q (w 0x49404f84090fa9 0xbd4035804304fe 0x1ddc14c8a631126 0x1f1433f879105f6) (w 0x29456187668087 0x206c0218a370626 0xa8c30485850b16 0x1f1400e894f094e)))) (q (q (q (w 0x289c3c8401d8cfe 0x28dc18987668087 0x72021c2a30086 0x10c19f82990ed2) (w 0xa043248a610736 0x7601c801901ea 0x18343ba833f11d9 0x29843c6889d05f6)) (q (w 0x7440487ed0072 0xd9c52088ea803b 0x105453a879709b2 0xe407a84870832) (w 0x80e58487f30dc6 0x259405a85750fcd 0x2d601c87f30406 0x80e2c284d70a21))) (q (q (w 0x6dc2cb8a050549 0x14ec2b48745158e 0xe6e58a80388503 0x14741ca898b0a19) (w 0x1c2e30685e88813 0x102440cc44f1465 0xe6c435cb1b094e 0x640f38039016a)) (q (w 0x1f6424285a4816b 0x143449884d709b2 0x1b8c28e83951216 0x79c01c80f511d6) (w 0xe6e58487f30032 0x11a44108909010d 0xdd458e4469881a 0x198a474c5cd11bb)))))) (q (q (q (q (q (w 0x150442442f185e2 0x184423446639136 0x16d42dd86630fde 0x22943f589350a16) (w 0x2b421b44698a3a 0x2874153848506fa 0x198c356841b108e 0x16142bf87ef1136)) (q (w 0x237c45287eb08d2 0x11e430f44698fe2 0x284426b85a51093 0x229620c84430a16) (w 0x1ef2484c4550f7d 0x198e22a87b90cc6 0x79c42888a50a36 0x24c601c84190032))) (q (q (w 0x24ec30d88e906d1 0x129c22080ef0cc2 0x1404331861b8832 0x24c42c2857f09f6) (w 0x106422086611212 0x3d423484a70096 0x7400c81e70072 0x142a025c39b016a)) (q (w 0x1f6a05ac5110d5e 0x146c178435386a6 0x79c435803885e3 0x12e1cd804b0032) (w 0x1802178c57f05e1 0x24ea1cdc5c30c1a 0x11e406b89d309a6 0x148c4088433090a)))) (q (q (q (w 0xe64077838303d6 0x167c20c86610882 0x129c00c80f50546 0x12c01c88090fda) (w 0xdbc4cc871a81af 0xa9c27080ad0162 0x1ab435488470d12 0x74402889b0a82)) (q (w 0x2c5440380d70ffe 0x7602580391012 0x9ec26284790b65 0x743088525081a) (w 0x110c220839901e2 0x129c00c84190cc2 0x12c01c88090fda 0x181200ec04b0b3e))) (q (q (w 0x79c19a82d90d7e 0xb242558ad88097 0xcd416c804b059e 0xa1c1b040b183ce) (w 0x78c4da858d1076 0x73c13c805681af 0x23aa02bc2d903ce 0x1b8c40487f304f2)) (q (w 0x7ae00e801901ea 0x12a058c6150161 0x6407a80b1094e 0x7401c81eb0c2a) (w 0x172c55a80d68163 0x181430389610b72 0x1fb4253833505b2 0x740f586150162))))) (q (q (q (q (w 0x181200cc0190072 0x26bc449401d895a 0x2c646386ee8073 0x179c241855714f1) (w 0x172414c85e911ce 0x1b9437486ed020a 0x35e188830f05f6 0x29d42e285c71519)) (q (w 0x13c20f5c487082a 0x24941f9853b07b2 0x7fa143c3fb012e 0x2ae408681130046) (w 0x145c31143f3808e 0x2a040898106882b 0x79c16782cd123e 0x3fa234c04705ba))) (q (q (w 0x1c02269c31102de 0x1c1c05887051492 0x176227dc0190dce 0x604088459f94a2) (w 0x188e02780868b67 0x21a2d9c04f0b65 0xb2416581ef01ce 0xb0a331cacd1206)) (q (w 0xb0e20c88110706 0x1abe56689031185 0x1afe043890302c5 0xe2408c1ed0a19) (w 0x2a740b940398b9e 0x1514321863f0ca2 0x176429e8243029e 0x19c435481f51562)))) (w 0x1994411803b1312 0x64152842501fe 0x1dc31304de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1703885825068828578298268649308164),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(12,434201),(14,9445881521097921978558),(27,9408924972110090674369),(28,631415917855484237428001243270),(29,170159960753214156330412420960258640609286),(30,402910274813403923555219794054312712437766),(31,1582206226354241226135316910358532),(33,1135012671696379957),(37,9445881510652762661033),(42,756688309946753156),(43,69823915659910627913302150),(44,900812294115631236),(45,742796666782169733297973993489),(46,25942680003081725013854013281011702741382419578886),(47,13356130436),(48,7859236319437289300101),(51,8117490718327281189009),(52,584378428267149782079415623825),(54,66498483964537087903080581),(56,108312365498509),(61,14610172612439680614406),(67,95668115996806),(70,9445602264932320223377),(81,1126024166086426771),(82,435807185773713844138603446325),(87,1387141674135953427),(88,9298023787845046935576),(89,1144053409278304469),(90,8781690634858845773990),(91,1004400035360940166),(104,34155880939183128199929888),(107,77380587192420445796605976),(109,1040434329870950557),(111,9335119974268373172288),(112,131403183644834),(114,122060220342419),(116,995364242830393397),(121,963857191877664914),(124,69823915650907823751528501),(126,230905831325756),(127,2398346974700163596320),(128,209464213676068),(130,102815948365981),(137,105015240040582),(143,75566055071195379098968221),(147,8154447271713762754692),(149,71032730632416633300484259),(153,1026915284316102803),(154,995377439654248501),(155,1139539363417579677),(162,1148550409084166319),(171,117658147291287),(177,968378385838784671),(213,119988322805682997972582406),(217,1148541614467260563),(220,1603336997580480517),(223,8523427179288354660498),(225,8634058123377171128378),(231,118209849376915),(236,229256563884092),(238,218256145440802),(241,1148519071996043433),(245,76473007717348279548813446),(248,1035923583082487970),(257,1148547113099509926),(260,633898146602641110428921700497),(263,65798611401359282513404559324264660998),(268,9224430485583491866778),(277,959372835650158745),(279,94568201232428),(280,140203706269883),(281,968378385838784659),(282,117110941851805),(284,1153060608667295901),(285,3383611),(294,12147957908),(304,911213333594110427042786172969),(305,4237311747681449916591401668566320081977720838),(307,1126015367510270115),(314,828760199112368275),(315,1085464828586475654),(316,8523364146487569490054),(317,1085464828318040198),(318,77077913200373681049804934),(320,42041642827674331272930072724228243509),(323,326709125979822357955742429228096110952496),(324,7932942219393693646892),(325,1126004372997906579),(341,1126004372998037667),(353,69218936232266445296730165),(355,57430765630746264056610874),(372,3481969),(375,99516809420948),(376,77077913371531361301897382),(379,104466155389082),(386,864793393506000949),(402,11806208974139200757801),(405,563005483120959529),(406,69823731093387400749277341),(407,1148524020402372778),(411,1153027620029792432),(414,828761848245592197),(420,8449410519962276364451),(425,14363033752),(426,8449568168490229342342),(427,122060220711065),(431,12147990681),(432,9408924951217289167008),(434,11953868503918762827780),(435,887298196832829572),(436,109412279795844),(437,950348591616016516),(438,1022406185653944452),(442,1053966022695624867),(445,99517413482644),(455,954875284611965060),(456,1026932878649892996),(457,1026937276964839556),(459,14362935495),(460,15436677319),(461,1148557009174143198),(468,96718677764131256136867865),(469,1711436585461317677),(475,77077544409622790848413780),(479,14610298737421724516418),(480,138001595719744),(481,923326993851793540),(484,1040453574143320214),(485,986377388634980484),(486,1058434982672908420),(488,128657491853447),(490,140202900865211),(491,9298176942118483238965),(500,14020088508100255383581),(501,69219342056131922356371597),(502,828761848581136517),(505,472948711830464716528180838533),(506,102816686588054),(507,9298212976966775767068),(508,1139541012214743084),(511,12396644407632368042000),(512,1040457420017836164),(516,8523395679382079348902),(522,69823915709445276012167301),(523,1076457628526428294),(529,116559507161113),(530,2213848006016427655176),(540,8892371098750475092164),(545,14430126215),(558,8302025711408915816588),(560,1017936126030790834),(562,9445881507354093740192),(563,58337459959424590292328581),(564,70126220694603005678370949),(571,1603343596529229865),(589,68725181423645),(592,1085493419445952713),(601,1008928926708973726),(602,1144037465621479582),(617,3578961113415711752221),(621,842268249014116476),(623,9224173766658688598148),(628,626473226191728028211454714004),(637,76171182099803298023538741),(670,1711436585461702716),(694,1135039063399366828),(698,1139534415213011092),(705,77380661420846271475875974),(708,9445881521098995515567),(710,1080995317913796782),(711,1144046262788374702),(712,76473229105302061301964933),(714,4612194985665668710460),(719,4612194985665668546608),(722,8375812718491019174022),(729,7416419866284607570065),(752,15034138836),(753,141304291893499),(763,631424986422665525107220693142),(764,77077544405119192026914968),(781,42373889023965450083813969075518480553),(783,70730462482209603961151701),(785,7416374830838089588870),(786,5071142204432273437151764843610246),(787,3416445),(788,14647012050793696116740),(789,1715907196317302832),(790,15089787958356128956422),(791,4169229902176451895304),(792,4612172457768705761316),(793,66498779337591455989800996),(794,8560320691627646886052),(795,3547421),(796,8117526774608331972644),(797,70730204146716229030150216),(798,1947304454500553425822304321011718),(799,2150158270771006118235229424582662),(800,3547437),(802,959366238378950813),(803,137451907014810),(804,1144052856702607413),(805,8781695141208057897161),(806,8560230603689764896913),(807,15034024021),(809,9445818439364506812550),(811,3449129),(812,140200283259030),(813,3547433),(815,89070240825423),(816,122060220833990),(817,9408879910272810295440),(819,571997517086077953451578597528),(820,4612194985665198948412),(821,633902377437140868958155702406),(822,900808995714924616),(826,3547457),(827,774708206148550700),(828,3252549),(829,571997517418119319837429170229),(830,1004422574141300882),(831,1135012669683114037),(832,1139531116543770772),(835,137451504263341),(836,3449189),(837,37782658519637950900699181),(839,9408924968811891335328),(842,756693807639068712),(843,139648849559684),(845,1026909785281298532),(846,12953493668),(847,76473192175779618567659616),(848,1126029113553207459),(850,176480005619772),(851,3416421),(855,9408668237791185019024),(858,386269332112014665571836854288),(861,126454710026372),(863,77076953929144504643879046),(866,117658617004164),(868,954852191243370580),(869,810737003167514676),(871,864780198695960640),(876,729666712316706840),(878,544758000333823975430472908932),(889,1134996176338190460),(892,633901773896604304574043013320),(901,1148557009979449564),(903,1153061708514549982),(905,42540468503563585627910612354994962631),(910,1044947826981871749),(914,106115691053190),(916,1008895386771816544),(927,1053962173800874068),(936,65894279507321682803384404),(948,12752142471),(950,1148547113166889158),(958,8449599694786998206597),(961,1053962173263904832),(970,138003005079700),(971,120960574963845),(973,231454446231588),(975,17114292394),(977,139649185104004),(978,1067470223769706644),(979,69823915520289693616095378),(980,120409476784285),(981,1153061708111864001),(983,1126029114828538034),(989,1148555360108077249),(994,1135012670756855861),(996,1126024165751054468),(1000,1080992568060772464),(1002,1135035763589218428),(1004,139653681987788),(1024,1148557009979580636),(1032,1044962122311188643),(1033,15034138776),(1034,15034138824),(1035,8892371076208808763528),(1036,14228717593),(1037,1013405584475791494),(1038,1153061707172241598),(1039,3416373),(1040,77380144857964064948953233),(1041,3449141),(1042,58336906516562834594365585),(1043,9445872513899808170197),(1044,16980598809),(1045,1148538315932745878),(1046,3481957),(1047,454900949786730532),(1048,169881795076132),(1049,1715907196317302816),(1050,71335257271255916770336908),(1051,209460992057380),(1052,1085494519158710445),(1053,1013416030708703366),(1054,9445818464105129156753),(1055,8634089657920746111004),(1056,37782916774041237596774441),(1057,1013405584475758726),(1058,1711436583582269469),(1059,3547445),(1060,8634089658472852021461),(1061,104466155503766),(1062,9445863492955114414240),(1063,96718234826097956214775833),(1064,1071983720276500646),(1065,75566202613610672527818884),(1066,117110337872019),(1067,3121521),(1068,631425892748050255377858920476),(1069,1715907196182986784),(1070,9408852905169263755376),(1071,140204713017537),(1072,1053965472738410592),(1073,1013427028241064093),(1074,4612194980714980483113),(1075,1135036313747824796),(1076,77380144857964063808299177),(1078,141304223498304),(1079,99517815881786),(1080,7859114700806403817619),(1081,69219378954121467426553988),(1082,9335178527112252727453),(1083,14020484870501961801788),(1084,7859141721854412218504),(1085,9408924972110023303292),(1086,1153060609606852781),(1087,101167217713299),(1088,7859128224799693914259),(1089,6789181034780523896965),(1090,17181942011),(1091,120960977641620),(1092,125906430894243),(1093,101167217844387),(1094,4612194985665198850096),(1095,869292046204256390),(1096,828760198776799376),(1097,9224214305103387164806),(1098,869295894897672342),(1099,1148544912666878115),(1100,76171182081789450343809184),(1101,1711436585461653564),(1102,1135033562819960885),(1103,1153061709118554305),(1104,8560320698775009566884),(1105,869292046472691846),(1106,4827787959671094094842332209004695),(1107,1040449725517078678),(1108,1148557009375518910),(1109,1153061709319864540),(1110,8560329674634894188680),(1111,8117522257818525302825),(1112,1153060609606656197),(1113,1148519071995912342),(1114,19647258416743740181028889),(1115,110514274631720),(1116,869299193633775766),(1117,1062977070912282820),(1118,1523770),(1119,2398342471100536193044),(1120,75564763609927145485369478),(1121,7010564481662302945414),(1122,1085473624947933318),(1124,109961364119576),(1125,828760199313776790),(1126,106115422945430),(1127,1148524020670529670),(1128,837764093053476917),(1129,37783101313557162728325168),(1130,140754602647663),(1131,124809335447700),(1132,140200283406486),(1133,15034024088),(1134,70730610069671343050891427),(1135,14362935448),(1136,8301741982433502462088),(1137,120960709206164),(1138,1139528917520195737),(1139,140754468946125),(1141,17047290008),(1142,9445881521098324631742),(1143,1148522920890466438),(1144,8449437547608159887508),(1145,9298167914030587977789),(1146,9297996750854388424749),(1147,1008895387174584452),(1148,1148547112965390514),(1149,1062977070777532579),(1150,8523395679382683590806),(1151,8707908163813708046537),(1152,1126002723126501533),(1153,140200551514246),(1154,1955571067137865056276),(1155,7121285480700699680902),(1157,8560329699926144762006),(1158,1148547663124029610),(1159,9408870918468261511252),(1160,138003474981012),(1161,1387144423317872676),(1162,1040449725517078681),(1163,1040449725718405273),(1164,1277980),(1165,8634076143824537829508),(1166,139654957146313),(1167,8560329682882238218409),(1168,9445602261634053832838),(1169,1130524467044917449),(1170,4612194984564277870640),(1171,959382182505422981),(1172,9335092958719332917360),(1173,8892344074404401520793),(1174,8523265054648699060358),(1175,8523427210077968965833),(1177,77380661357787080533024880),(1178,130857454854279),(1179,7822284280641524047925),(1180,1013428125672136857),(1182,9482639882014663319699),(1183,16980599013),(1184,1040457422299799716),(1185,309517654397435780976299286553),(1186,1031445275242807501),(1187,584378428746742609997659922589),(1188,1040457422434017446),(1189,968375086901149849),(1190,968375087102476441),(1191,9298113881829370470453),(1192,70126147164364328548991108),(1193,1603336998385950756),(1194,8560284658432313180356),(1195,8560320698774203957381),(1196,119859250946199),(1197,128655344099495),(1198,869290396399935622),(1199,11806208975238712369193),(1200,104465954054307),(1201,1144032516946600089),(1202,16980598869),(1203,17047289941),(1204,8707903660214080315556),(1205,544759510605645776477924524178),(1206,9445872497403777884218),(1207,486444289120182313),(1208,486444289120182317),(1209,968378385838784665),(1210,118211594469529),(1211,1414224295399751739),(1212,1085497268072390820),(1213,1148542164492017842),(1214,1031423832416952468),(1215,99517749108905),(1216,1130529413504868521),(1217,1040435979876712617),(1218,9371986435320738545749),(1219,631419243766632814098902392885),(1220,3481897),(1221,124809469681862),(1222,9371954913971772260502),(1223,17047289953),(1224,959367887847833757),(1225,959367887847833753),(1226,1711436585125814331),(1227,1153061704688738463),(1228,1013427027301343380),(1229,1387144423317872660),(1230,89467078367947381472043044),(1231,1035927430970384412),(1232,77380144853462115059105968),(1233,9371959387881564774453),(1234,1711436584387575837),(1235,77378373727306169065906310),(1236,1126026914529951907),(1237,9408924972660920434886),(1238,1148550411634647238),(1240,77380661366798129219289281),(1243,12953575568),(1244,9445881521096176894086),(1245,1040435979876638870),(1246,101167217746067),(1247,1148550409084141744),(1248,76775645036654204836135110),(1249,12349513892),(1250,571997517455021846525285482630),(1251,62870636635070971071570060),(1252,6789122479188067115144),(1253,1153061707239112891),(1254,77380661380310575825158317),(1255,968375085693083784),(1256,9445746397714729664657),(1258,999917327125627030),(1259,9445881522747860590797),(1260,1026938374327705637),(1261,4169459615997775708196),(1262,1008892082800304153),(1263,129205368479917),(1264,7121240442505805373574),(1265,1391648023146627104),(1266,15034138709),(1267,123155503644757),(1268,15033630805),(1269,1031425481885761709),(1270,1391648023146627120),(1271,9445881521098995851454),(1272,1139541012483776675),(1273,1153061709118161007),(1274,6267898469906725157120656382853168),(1275,76472860093849489249837092),(1276,9445818464106203160752),(1277,139103993372892),(1278,123158255886432),(1279,1080969475564830879),(1280,8412471985915394564120),(1281,1062976521022054601),(1282,3023157),(1283,828761848849531013),(1284,8634058123378244501636),(1285,815240603533221972),(1286,12953493652),(1287,8264956587270854148140),(1288,130857454854307),(1289,1711436583582261277),(1291,1139543212379906244),(1292,4746655844771576952659008524927060),(1293,17181941980),(1294,128657491935436),(1295,1148524020201046166),(1296,140200686035110),(1297,1153061705292882080),(1298,628950013739521336317990068425),(1300,1062976521022021796),(1301,1085498367583789219),(1302,8264956585624875040796),(1303,1085496718316462281),(1304,141303418986592),(1306,1040454672580345928),(1308,77380624486814178846965832),(1309,1153061708313116735),(1310,9372031484513367105608),(1311,99516809453715),(1312,127008023060627),(1313,4612194969169772781609),(1314,1603350193598996521),(1315,9408924972110828871878),(1316,4612194980714644938793),(1317,196271215050812),(1318,563005482785415209),(1319,1914091971287842864),(1321,37782916774043986845630496),(1322,1148541614467752134),(1323,108313908920452),(1324,99516943638678),(1325,9445881507354026614944),(1326,9445818456958840709280),(1327,4624884616427348721039927964770336),(1328,1148555906574164021),(1329,623997344674162589130818617468),(1330,120960574709908),(1331,1040457421292904614),(1332,140754468692181),(1333,13577312605488040771629),(1334,584377824689863854081204355237),(1335,7859258832487355433093),(1336,1126029114962755762),(1337,828761849185149081),(1338,120960709206212),(1339,1026942225304035460),(1341,127006345027734),(1342,11806479192865823391789),(1343,124808999780505),(1345,89466672372965465511075881),(1346,15385543939651505979445),(1347,990909029164490905),(1348,954878033391034500),(1349,11806353092076122800153),(1350,1053968221517553861),(1351,1085496718383702182),(1352,1711436584387567645),(1353,9408965510005369086167),(1354,9224358429639325401245),(1355,8523409174235895242810),(1356,1148541614467727558),(1357,128658297274572),(1358,1711436583984922653),(1359,9298113878530835587125),(1360,118211795796121),(1361,76473192162267170082390080),(1362,102264782725178),(1363,9408924972660920434854),(1364,999919524672323716),(1365,8855446054062535483441),(1366,1135024766324285493),(1367,11806425149670295044137),(1368,96718677764131257546350633),(1369,8560118005452542083217),(1371,1148557006153908358),(1372,828750302635278469),(1373,127005942374550),(1374,1153061707440677054),(1375,106115422945446),(1376,66498779337635443300679812),(1378,7822284272946888998961),(1379,963875884917202993),(1380,1144013822497169554),(1382,12349489287),(1383,8412674679794329354372),(1385,631424986680919950936589779111),(1386,64383085249239957564981382),(1387,77380661420844622813020374),(1389,9335047913369357680668),(1390,140754603065531),(1391,101167016493215),(1392,8117409651884117090444),(1393,122060220711059),(1394,986392784549593245),(1395,12752191623),(1396,127008962560169),(1397,1153060609606901989),(1398,1153060608600146093),(1399,1080978822957408400),(1400,16175194347),(1401,941344691298836612),(1402,6789217068525546578053),(1403,2213848006016427671588),(1404,10920981434130827100196),(1405,229256563884124),(1406,129205166956698),(1407,8449568151997353664669),(1408,123159530176537),(1409,1148543813423792240),(1411,7859128224800969089181),(1412,17047388185),(1415,1035953270700711973),(1417,77380661380311127124738249),(1418,140204712927445),(1419,1126024166086713522),(1420,8634112174270824202372),(1421,14363033625),(1423,9408965504506669834352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369359,get4 s2369359 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369359 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4a0b9c5cd1519 0x156450b83970746 0x98401f4545935a 0x3fc557808b029e) (w 0x199417489890032 0x20bc15288230ce2 0x16aa01fc26f084a 0x2742130c5a9013a)) (q (w 0x63c26646439086 0x16dc3898583081a 0x11141cc84410832 0x2382328c0eb094e) (w 0x103c02784c7026a 0xe942764135830a 0x125454343a589e2 0x21ae2c580b48e27))) (q (q (w 0xb7435780870b7a 0x9ec40b48c783ce 0x454314820e91d3 0xbb417581170232) (w 0x6d41378af6822b 0x44009869a822f 0x216c4d241198012 0x11ac352420f82de)) (q (w 0x1a960c080868c53 0x21a42dc0110db1 0x12b4300409d813a 0x3ac46649098b9a) (w 0x6340bd80869263 0x24ee112823c82f7 0xa2a4d7c0bd06d1 0x7b416449b38b9e)))) (q (q (q (w 0x17342568608936b 0x144421e860893a3 0x13c12b808693a7 0x134428a89490c96) (w 0x27be2e589ee942b 0x10cc218881d1519 0x762e6801c944f 0x14541ca837f0765)) (q (w 0x27860f389e09467 0x1f9a459c0e71165 0x24760f5891d12ce 0x14541b585911381) (w 0x1b8c4b183951482 0x1c244c784d10fe6 0x1f9a2c8c5930032 0x263c07c89678896))) (q (q (w 0x16462c88649101e 0x24724e0c44d0fcd 0x24763fe87f30dc6 0xe1c02489c51309) (w 0xf241b587e70952 0x1b8c4b1892f1482 0x6438487f301d6 0x13b42aa87d8925f)) (q (w 0xe3449346358c6a 0x13fc168805f124f 0x2a8422084a30c6a 0x270426880eb0832) (w 0xec0d481af0e9a 0x2474407892f0f82 0x1b8426885910ffa 0x29ec3c987d70f5a))))) (q (q (q (q (w 0x6438487f301d6 0x1c7c47287e689ff 0x6438484d30896 0x2b448246358fe6) (w 0xb4402481db0212 0x258c52085bf06d6 0x27dc3f3844d0f82 0x6d440786350ffa)) (q (w 0x9bc27f880310ca 0x3ac53d87930dc6 0x13fe00c87090fe6 0x1cda370c2dd1375) (w 0x1fcc07586e109fe 0x263a27fc0190e12 0x1fcc2c881ed1292 0x17c16645918ffa))) (q (q (w 0x79c55c898d120b 0x2a12497c73705ba 0x176c21587e70832 0x19bc40f8627054e) (w 0x2474324880f155e 0x299a48ec7930fe6 0x79c55c8905920a 0x12dc48e873705ba)) (q (w 0x1fcc07584d10b22 0x13fc19180190e12 0x6d431a880e8b23 0x1ff4497826f10ca) (w 0x6438487f301d6 0xebc01283928c6b 0x13c20783c70212 0xe4e12c80870b1e)))) (q (q (q (w 0x14443d182b91571 0xf242dd81610726 0x1f044b183951482 0x203c4fb87e7089a) (w 0x3ac3718865036a 0x164c00c87090fe6 0x1a5a1c9c8030c6a 0x18d60e782cd0536)) (q (w 0x1cdc16e81e71572 0x1fcc07585910726 0x13fc3c980190e12 0x1a5c52b80a28727) (w 0x285c49f8979004e 0x13fe26886e30ab2 0x259c3f982c3131d 0x263a161c649101e))) (q (q (w 0x1fcc161893f144a 0x79c23489048587 0x1c1c7455985ba 0x285c49f84ff1162) (w 0x134437181eb0c2e 0x24f43cb836883d7 0x16a225fc419097e 0x15342d581ef013a)) (q (w 0x29743ec8579151e 0x110425484a3097e 0x3ac37184191542 0x2a3c46e409d8a26) (w 0x27422081ed0946 0x28f422687e70832 0x3ac28982c30ffa 0x203400c87090fe6)))))) (q (q (q (q (q (w 0x24544c7409d8726 0x1fcc00c87090832 0x11ac54342c392ce 0xb0e16187fc8953) (w 0x122c23d80090f45 0x14645208a2f1216 0x12dc3f987c11472 0x27dc3f3844d0c2e)) (q (w 0x6438487f301d6 0x6d41c9880d0586 0x77225fc09d1006 0x10940fb83bf04be) (w 0x1c7c1d0819908da 0x32c06387c10d2e 0x106421b8915017a 0x176c23584290fce))) (q (q (w 0x262435485490a7e 0xdbc33288231062 0x1924407882f054a 0x6438481b5097e) (w 0x1e4c3f987d70f5a 0x18d204ec09d1006 0xb740f3851b08d2 0x1cda0eec0eb0dc6)) (q (w 0xe4c40681dd013a 0x2763f980190e12 0x1ff44c68395131d 0x1c243f980eb05b6) (w 0x1e8c166425f8032 0x3ac55080bd00be 0x186449043938fe6 0xccc49c8162884b)))) (q (q (q (w 0x294407433385b6 0x1b8c317874d084a 0xd446687790696 0x42c1c987e7021e) (w 0xb6c3f980eb1572 0x203a212c0190e12 0x20340f5892b01d2 0x16404a8097084a)) (q (w 0x43c1a586e3142a 0xccc0f983930fce 0xb6c55c810b04be 0x1c243f9809d01d6) (w 0x225431140598032 0x7dc4a981db0f82 0xaa43328989105a 0xccc02c8803036a))) (q (q (w 0x43c01a86e304be 0x42c1c987e7015a 0xb6c3f980eb1572 0x16600c8709013a) (w 0x1cdc370804d0e49 0x3ac371810f00b2 0x1c2404e82db0fe6 0x32c1c940598032)) (q (w 0x40c1c940978206 0x110426084310f2e 0x27043f980eb0832 0x7bc3f989490f82) (w 0x16416186e31086 0x10da04ec0190e12 0x106422084c1012e 0xb4204bc7f301d6))))) (q (q (q (q (w 0x16ec2df851104b2 0xdcc3e08963072a 0x20bc1b780970fce 0x7bc04e8803036a) (w 0x1b8c16188431346 0x6438487f301d6 0x7bc44a409780b2 0x1d3204ec2db02f6)) (q (w 0x11c06881ff0392 0x1e9c34b82fb1006 0x44c406829b0ef2 0x7740e782cd07ea) (w 0x1cdc16e81e70dc2 0x59404e8793012e 0x1b8c3f980eb00b2 0x236a02cc0190e12))) (q (q (w 0x6a42694097914e 0x7cc33389410dca 0x9bc46d80190dfa 0x236a068c0190dfe) (w 0x1c142bf85130c96 0x134437e805901a2 0x27a437d40d18032 0x34600c80d10207)) (q (w 0x77636c805f1369 0x11e430f855509e1 0x1ba40ee8797071a 0x2abc0d481af0646) (w 0x1ac437886f70076 0x3bc33084b709a2 0x2a1433784a70882 0x1640688b150e0e)))) (q (q (q (w 0x77600c86fd0832 0x184445282c50c0d 0x774382857f0a26 0x106437a83d70882) (w 0x137437d83b7162a 0xb9c06884a709a2 0x16437781f30546 0x1bd20eec0190dfa)) (q (w 0x129c1e481eb889a 0x6437e805901a2 0x21c02286d884bf 0x27140f781ed076a) (w 0xbc1ca85151292 0x97c0f580f101de 0x77406880190dfa 0x18e2068c0190dde))) (q (q (w 0x13ec26986e5092a 0x7cc500859304de 0x1bf420c86ef0e02 0x25c37e41dd8032) (w 0x25542d240978032 0x26ac25683850012 0x28ac28c86610db2 0x10642218395145e)) (q (w 0x25c46d80ef0afe 0x16420c81dd0e0a 0x6437f80d10dfa 0xb245418704812f) (w 0x1bb419f82991152 0x196c15289130162 0xb9c3778059108e 0x77600c81f30546))))))) (q (q (q (q (q (q (w 0x25e00c80970205 0x13ec01f860d01ad 0x1bd41ca84390e0a 0x1ac437b895306f2) (w 0x1a34273836f0dde 0x1c040f98a0103ba 0x1bf402c809701a2 0x11ac31940d78032)) (q (w 0x106438380b10bb6 0x25c06b86fb162a 0x1c0450081dd0d5a 0x16400c86fd01a2) (w 0x21d43a2409783e6 0xc4418787f10e2e 0x1c5a068ca610626 0xe0c0d4871309a6))) (q (q (w 0x9bc3f488151282 0x77607c881481af 0x34404b80d70fe2 0x3e43f840d780b2) (w 0x34406b8b031252 0x26ba068c0590fb6 0x17c42fe8a2714f6 0x110402f85c10b96)) (q (w 0x249c26880eb1542 0x25c02c80d78832 0x1db40f68a1884bf 0xe5448a85151292) (w 0xb0e22887b28553 0x97c3ee80590552 0x1e12068c09701a2 0x164068878701ae)))) (q (q (q (w 0xf4431240d1812e 0x604084425f93be 0x10644980c30082 0x1f1436f833f14c6) (w 0x28ca154c0430cfe 0xc42588861142a 0x25241e4876d083e 0x3ac1ca89150a2a)) (q (w 0xb9e02c844b0c9e 0xdac043871d0011 0xc40f781ed0962 0x25241e4876d083e) (w 0xe5448a8a410a2a 0xb9c04b433381d6 0xe2068c0d113ca 0xb9e19f82990ed2))) (q (q (w 0x1d143b880c7092a 0xc4418782fb0e2e 0xc8c45487ee8727 0x5bc269834f04de) (w 0xdbc33887130e2e 0xe4c152882f1046 0x1c5a1c9c1b500b2 0x1aa44d285db0952)) (q (w 0xa94417882306de 0x1fa41c987f10626 0x25c3f585e1036a 0x15a412f439381a2) (w 0x1d0c2f5833f09b6 0x107c42c89370e2a 0xe5448a8aa10b7e 0x1c4212fc5c30baa))))) (q (q (q (q (w 0xede22887b311ca 0x16418782fb04be 0x1c6212fc0970622 0xc4412f87dd11ca) (w 0x45a12fc393012e 0x17d43f1851103b6 0x14ec2f380590c16 0xa94332882d09c6)) (q (w 0x2a8453f87df036a 0x1642e183950792 0x4bc1db411781d6 0x7cc2288a5e876f) (w 0xa9419189e287af 0x1ee43de81b51152 0x5bc1eb845100b2 0x45e08b83b71232))) (q (q (w 0x218406584d70f91 0xdbc25684910866 0x2a8441784410c66 0x1fd43ee81b50832) (w 0x1642e180eb022e 0xe4c068809704be 0x277c1fb8038822f 0x1f1436f80c7067e)) (q (w 0xc444a7867f0086 0x291c3f140398626 0x29fc3ef87e510ca 0x97e02c83951542) (w 0x208c1b786a910ed 0x1efc0da82a5105e 0xede06384510f72 0x1efc0da88371349)))) (q (q (q (w 0xedc48c84510f72 0x45212fc25f0586 0x29d208ac8bd0646 0xdbc35485db08d6) (w 0x6d4152882f1046 0x97c3fd87f50fba 0x25c02c81170072 0x246201cc39301a2)) (q (w 0x10439441178622 0xa6426d87691366 0x112c3a38773067e 0x175418782fb022e) (w 0x45e07580590b86 0x29fc523803f0ff1 0xdcc1bc87b7146a 0x1b543fa81b5105e))) (q (q (w 0x16408b844b0f96 0xe41c980d1012e 0x298418982a8822f 0x146453f89aa84bf) (w 0x20bc1b987b7146a 0x1fd452481b50ff2 0x3ac12f844b0ff6 0xe4c068809700b2)) (q (w 0x189201cc1170072 0xcfc14c82890556 0xc1425684910636 0x110c22086390e1a) (w 0x1e1c075841911ca 0x112c3c241178b86 0x25c02c81170513 0xe43c581b50f12)))))) (q (q (q (q (q (w 0x17c4d4411781a2 0x10cc06580bd06d2 0xa242e184191542 0x16408b882f06de) (w 0x6d43c48787012e 0x45e06880390f16 0x1da44d980410d9d 0x1f1419f829901b6)) (q (w 0x106530867f0086 0x11c43c28a870e19 0x1aa42ed846b08de 0xa94417882306de) (w 0x6d408b87910082 0x1e1c3c4878b01d6 0x25c02c80d10072 0x2af42b48a1c8073))) (q (q (w 0x123c576833f0472 0x183438b87450ee2 0x234441f896c8083 0x23b417d8311067e) (w 0x18042c285c30c1a 0xc3c17d8041094e 0x16430685c30622 0x296c0b280fe8087)) (q (w 0x28743f78ac7035e 0x15142b2855307f2 0x209c02184dd13ae 0xe402c85c30c1a) (w 0x3444b787ea81a3 0x18342e188270a76 0x34601c804300b2 0xc8c25289ef1439)))) (q (q (q (w 0x19c41fd8aaf099a 0x3fc41189f502ca 0x36e1378059054a 0x36c0d7887d0e89) (w 0x170c4eb85450fde 0x217206dc0590c1a 0xdcc1bc87b5007e 0x36c3f581b5105e)) (q (w 0x1b443e380d10fb6 0xe402185d500b2 0x122c004891a807f 0x107c019884308ca) (w 0x129c3068441088a 0x18042c2858b01d6 0x170c306803f094e 0xfe01c809700b2))) (q (q (w 0x13c41c688530d89 0x80c2aa803103da 0x159c278404389a2 0x2aa2068ca8d143a) (w 0x249c2e0829b053a 0x10c06884a50836 0x1734068404389a2 0x6bc3a280430b96)) (q (w 0x1ed4581803b0352 0x16426880f9072e 0x1e743e386d1096e 0x136428840438626) (w 0x2f40fb86c503b6 0x1ed421b83a10196 0x176c499846b072e 0x18444c486a90a76))))) (q (q (q (q (w 0x208c418836f0afe 0xa9441787ef0cca 0x10c3f581b510ca 0x1fba021c31300b2) (w 0x7bc335861115f2 0x34649a850b03b6 0x2abc07f803d0b31 0x15dc2bf87ef04de)) (q (w 0xba44c486d100b2 0xa9441186710cca 0x134428a80d0807b 0x36e22687b481a3) (w 0x11ac239803d01a2 0x208c4c486a90bb6 0x12dc02c82a50cca 0x238201ec49b0626))) (q (q (w 0xe9c1b480e30172 0x155450884f3070e 0x34628a85850eda 0x28741fd84a5098d) (w 0x28a429d8567124a 0x61434787ef04de 0x123450e40f981a2 0x36c06880f908fa)) (q (w 0xf40d481af0e8a 0x1c5c0c2831300b2 0xf602187db0936 0x184429d89330f69) (w 0x20bc3f7883106e6 0x1fac0da8865054a 0xc4c02187db007a 0x97a01ec0590fe2)))) (q (q (q (w 0xec3f1404381d6 0x1f0c3cc86cd0f66 0x2674557403b8fca 0x19c422687bd04de) (w 0xec33288231312 0x2a24278403b854a 0x2494084853b0186 0x61426383fb050e)) (q (w 0x37401284f081a3 0xa1c49281090a76 0x34606884c707f6 0x36e2c583450c11) (w 0x9bc558862901a1 0x34615187e50fc6 0x10ac22685db0f7d 0x19bc40f8627054e))) (q (q (w 0x2abc22687bc81bb 0x17dc19180d101ba 0xec0d480db1086 0x16fc2db80331526) (w 0x35c1998441088a 0x6cc25384b701d6 0x3462688059007a 0x35e2e585cd0025)) (q (w 0xe401e804301a1 0x34602c8097007e 0x6d43ef844d0f71 0x16dc20c8a930076) (w 0x3ac22083c90b7e 0x16401e84a7096e 0xfc01e804301a2 0xee01c809700b2)))))))) (q (q (q (q (q (q (q (w 0x10643bf844d0f09 0x129c07584410792 0x25c01c803b0f0e 0x1043f8403980b2) (w 0xc4c188830f05f6 0xb6c57389b88077 0x170c00c86fd066a 0xf602c80390c1e)) (q (w 0xfe004801310b5 0xcd43d5801d11ce 0xe430785c30032 0x2ada00ec03d00b2) (w 0xf619a82db15ce 0x7602c8039003a 0x228c05280610df5 0x47436c889312ba))) (q (q (w 0x26cc3438769007e 0x1ea4323832d13be 0x1b9437485cf0532 0xc1c18f831d0dda) (w 0x40a020c3350696 0x2322030c0190cf6 0x1c045248705006e 0x1bfc383804100c2)) (q (w 0xe402c80190dfa 0x60c4834037803a 0xc7c18e87170e8a 0x17a030c7f1155a) (w 0x25e0758aa11572 0x27404b864f153d 0x22e42df89151262 0xb6c573806101d6)))) (q (q (q (w 0xe400e8059066a 0x7743f54061806e 0xe402c8b1f1492 0x178400e87f100c2) (w 0x126c036871680c3 0x32c3ca406d81d2 0xf0c03687db0716 0x38c4ac818d03da)) (q (w 0x22e449682c9143a 0x16e42e785cb0b9a 0x741a587f100c2 0xcd401b82db15ce) (w 0x1f72030c0590072 0x245432787b308a2 0x22e404e85bf012e 0xb6c573806101d6))) (q (q (w 0xdc01c8059066a 0x1bec07488ae806f 0x162c3b4883b109a 0x23b430385b90b9e) (w 0x1bf4383803f094e 0x18543d583350696 0xb6c0c8835c80c3 0x7430a8abd00c2)) (q (w 0x16419a8019006e 0x17e437e401d8072 0x6402c801d0dce 0x276a01bc0190206) (w 0x2b1c3a28543036e 0x105444185770fd6 0x16f436288c7016a 0xb244b080e301ce))))) (q (q (q (q (w 0xb7402c86e115ce 0xe600e872f03ce 0x6a412d89ed1225 0x14c28e88ad040e) (w 0x18617d81e705ba 0xc8c19f8771102a 0x21ec3f7803900db 0x7402c87870e5e)) (q (w 0x1cb204bc0370baa 0x7445b8aa10896 0x1caa04ec0eb0dc2 0x1cc404e80a588a2) (w 0x25c075801d0dc2 0x2454052409d806e 0x74225872d0832 0x29601b801d0e62))) (q (q (w 0x105420040d1812e 0xda206ec5bd03ce 0x3a60758aa114de 0x1d1a07cc44b0585) (w 0x240c4178883036e 0x1ca43fa800306e6 0x1644c387dd0f6e 0x3a416e80f903ce)) (q (w 0x16fc14d891501ba 0x79c07cc1cf059a 0x3ac04e80d105ba 0xdc01e8037012e) (w 0x134474403d80b2 0x2b9c3f780e7118e 0xb7402c80390dc2 0x6437e801d0e5e)))) (q (q (q (w 0x1643c3806d0073 0x7439780190dfa 0x271c1fd859480db 0x1fac00f85770a82) (w 0x63423380b5163e 0x16f42dc80dd0d8a 0x38c07388c713c2 0x258457382c9155a)) (q (w 0x1b419a8abf0dc2 0x1fc439782dd03ce 0x7402c80190dfa 0x25e052806d807a) (w 0x1b8204ec43d05a1 0xdc07582dd01f2 0xde04b81e700da 0xff42ca857713a5))) (q (q (w 0x1eec02087050a82 0x1bfc38387010dea 0x15c13c85bd0b72 0xb3c57382c901d6) (w 0x79c01b833505b2 0xf402c8019012e 0x484055403780da 0x1064226872c807b)) (q (w 0x129c1e484410e56 0x64373872f01d6 0x7601b801d00b2 0x2d450e85770501) (w 0x209c37c85bb0836 0x1fac101803b090e 0x2a5c030839714ce 0x1bf401c8323067e)))))) (q (q (q (q (q (w 0x740f387870032 0x16401b860d0b86 0x10422687da8083 0xcfc54b80610f6a) (w 0xe4191803700b2 0x743c380190dfa 0x66c09880008083 0x266c48981b90142)) (q (w 0x1a2417682eb069e 0x113411d8675108e 0x226c35186ad0d52 0x299c3f580410fe2) (w 0x2a5c03083970f6a 0x79c01c8323067e 0x1b4400c86fd003a 0xdc3c3803b0f3a))) (q (q (w 0x16f4357400180b2 0x146c30880b51042 0xe616e81e70afe 0x23457380e7118d) (w 0x419a86150dc2 0x1bf416e80390fde 0x7401b80590032 0x145c268861a8003)) (q (w 0xe60f388510b0a 0xe401dc44d0df5 0x16425384090dea 0x740f380370002) (w 0x2c5401d40398032 0x16425384090dea 0x740f380370002 0x8c408a40418032)))) (q (q (q (w 0x9c42bb86e50c12 0x1e5449285950912 0xdbc1b8839f086e 0x6e427080ad035a) (w 0x1a2437d82a7054a 0x1aa4226823b108e 0x150444d86a30d5a 0x1c0402087070162)) (q (w 0x1ac437886f70072 0x16425384090dea 0x740f380370002 0x12a01cc0190dde) (w 0xe438240418c2a 0x1040f382f10032 0xdc00e8001094e 0xb744ea403980b2))) (q (q (w 0x4253803901d6 0xdc02c801d03ce 0x1dd40b788be8003 0x2b406383d50e36) (w 0xe641c1843310e6 0x106455089270886 0x6438188090fda 0x239438d401d8002)) (q (w 0x2c3c43284d3100e 0x112c3f0801d0ffe 0x1c0c3f682a304de 0xde00087330032) (w 0x1d24439855d09d5 0xe6413283830a3e 0x2a8400e89270886 0x6438187ed0832))))) (q (q (q (q (w 0x401b88050e66 0xe622587e0803b 0x76000878d003a 0x273405e80cb1631) (w 0x9941b787490866 0x134c208882f04b6 0x1c6c2c184910622 0x170c472860b0c72)) (q (w 0x12b455083990886 0x1c0c07584190882 0x43f688090032 0x176c254871a8083) (w 0x208c1b786a9134a 0x201c02182a5105e 0x1c0c40487ed0082 0x1e3401b88050032))) (q (q (w 0x743ff82a3161e 0x401c80010e66 0x17c46586ba803b 0x14c43c810d0196) (w 0xb740758aa10732 0x64381801d0072 0xe200ec0010fda 0x16fc14e829b01d2)) (q (w 0x7419a82db1172 0x6438180eb1012 0x240a00ec0010fda 0xe6c47682590c86) (w 0x16dc22280330c1a 0xde25380eb0882 0x1ffc294819d0749 0x95c432858d03e2)))) (q (q (q (w 0x230c30482d10e66 0x126c38d81351206 0x16fc2dd878d113a 0x110420c87e10b6e) (w 0x19443088805100e 0x11140198399006e 0x1c0c3f680eb094e 0x743fb88090032)) (q (w 0xdc32886150002 0x129c22280330732 0x1c0c075801d0fee 0x6400087ed1012) (w 0x137a00cc7650003 0xec200ec0c101aa 0x2042020c01b004e 0x1714538404389b2))) (q (q (w 0x7bc19d82d08097 0x15c480808680af 0x2e406186c480af 0x18605d86c880b3) (w 0xabc0e881c1049a 0x2360d582a480db 0x25e0b3816d00f5 0x28605d80c909bd)) (q (w 0x1ca2052c26506a1 0x32436740b183a2 0x93c0f840bd8176 0xbca068c2d105e6) (w 0x188a06ec2d1034a 0x374068402d805a 0x22e045863c81a3 0x3760ea81c50e51))))))) (q (q (q (q (q (q (w 0x41a07cc1750d49 0x1b7207fc04d0302 0x72c362411586d6 0x72c3644117837a) (w 0x72c3674131837a 0x2e43944135837a 0x72c39440b98186 0xc4438b4175837a)) (q (w 0x9fc04341818eb2 0x60e0dd81ff04e6 0x16fc0cdc05f12e9 0x6ae0ce84de834b) (w 0x1ea068c29901a1 0xc54052407b84da 0x42c0498890835b 0x6be0758093821a))) (q (q (w 0x2a8a046c0af0119 0x6fc45640af88fe 0x4320d9c1e70a2e 0x10ca086c0bb01c6) (w 0xf20dacacf004e 0x71434a403d8842 0x99453e41b983aa 0xf6150803c8377)) (q (w 0xd32010c0210721 0xac20dfc265062a 0x28614985c90142 0x1aea0eec47f0d3d) (w 0xad20f8c1c503aa 0x1fc039420783a2 0x48410c801080e7 0x153c39f41218542)))) (q (q (q (w 0x8e61498a728433 0x4a2127c0c9140d 0xc0439d412982b2 0xc641a741598e96) (w 0x4a417c425782de 0x2c415a412985e6 0x2c605882b684bf 0x21fc36481310679)) (q (w 0xaca136c2e31116 0x1ea138c2970176 0x19d44238351011a 0x2ec064869680f7) (w 0x25041aa843284f3 0x75415b427f8706 0x31415b42818192 0x40e2298102850f))) (q (q (w 0x17aa144c5690bd5 0x72c36c42a78ac6 0xa444bf42a9837a 0xb6614982f2859f) (w 0xbae14882d50561 0xbb60e581bd0029 0x1102153c497054d 0x8fa178c42101de)) (q (w 0x120c09b89f1042e 0x71447d41378282 0x4ee09d8afc8283 0xbe614880e30595) (w 0x1c840e881c10d29 0x6f40e58676860b 0x6e2182c305038e 0xc6442241b9839a))))) (q (q (q (q (w 0xa1e0e38286860f 0x16d426c8af509bd 0xc6e0d1836c8627 0x29aa18fc3fb075d) (w 0x46c055432d84d6 0x174400840ab81da 0x3b6570806f0242 0x46e00880090c75)) (q (w 0xc12045c0290115 0xa1a090c9c305f2 0x9cc043428785c6 0xcce0b6835084e7) (w 0x3c601780f1010d 0xac35b826f03f1 0xf9401040298052 0xae14a8b068043))) (q (q (w 0x7720fcc5e31109 0x12dc08141dd890e 0xcee0c688248207 0x200219ec3191349) (w 0xb8c57a43558b86 0x43616b810c86e3 0xbe21b9c2991201 0xa7405542f985ae)) (q (w 0xde616e86ae8157 0x270a0c1c00d0305 0xc4445a438785ae 0xe4e28b85588717) (w 0xfca074c41901d1 0xc64107439b8006 0x15e14c8056841f 0x7e203dc31100f5)))) (q (q (q (w 0xa4c4f541f98b86 0xe862a0879a873f 0xf22189c2e30625 0x1d643af875301d6) (w 0xf6077803c874b 0xede004801309bd 0x1c1a1ebc2d51305 0x19b21f2c7f101d6)) (q (w 0x30436c43f38192 0x11c56743f581aa 0x9c1b343f780a6 0x10062e485ea87f3) (w 0x102618b854b1285 0xadc15782951415 0x3540608014882b 0x10a63cb8ac0884b))) (q (q (w 0x10ae06a80c10e51 0x2bfa21cc55b09d5 0xa4c32244438522 0x9ac0db838a88cf) (w 0x11a600087568717 0x11b62dd84d90851 0x1074068837301e5 0xb5c4b940d18b6e)) (q (w 0xf5c3f0446f8522 0x2c00186d888e7 0x125e29285b08907 0x126e3af83950eb1) (w 0x13b2254c0e30d91 0xc5c47a44bf94da 0x9dc11e415982b2 0x136e16a82b689a7)))))) (q (q (q (q (q (w 0x13763ce86d10c7d 0x33c275c1d50569 0x81e067820689e7 0x206c043848d00cd) (w 0x19e10d821d0026 0x1a4210dc4630cf9 0x1f1c26e41d983b2 0xf4400883b6843b)) (q (w 0x239c2f3852908c7 0x13ee349832c89bb 0x13fe56682d50d71 0x13fa29fc5cb1439) (w 0x20cc2ec44ff8522 0x152619f82c88a8b 0x1d7a2acc57b08c5 0x43ad45658002))) (q (q (w 0x160e2a7890c8af3 0x51a2c6c54114a5 0x47a2c8c14b0122 0x1204430411f895e) (w 0x152c3ef44af8926 0x26c0ca45958fca 0x10e654684388b4b 0x80655982730401)) (q (w 0x8ca139c5410fbd 0x106c2314233853a 0x5c60b8834e8ba3 0x129c1788131055d) (w 0x113c3ed829105aa 0x14ec10485948bc7 0x17c619184728413 0x113c356867502e2)))) (q (q (q (w 0x8243f141718522 0x1f740b885d90a8e 0x13fc0f186bf0bc6 0x1d0c18b829105aa) (w 0x113c234844f0fca 0x29f20f1c44f0fb6 0xa4435686750be2 0xd2c56283170bb2)) (q (w 0x11a43a187e30a8e 0x11ca104c611089e 0x282a239c291067e 0x73429082b30282) (w 0x176438a853b0b2a 0x5c4239876f1522 0x1f9418b829105aa 0x18840008757089e))) (q (q (w 0x1f940f182090fba 0x506227834b0e86 0x119426281510b49 0x5c625384190882) (w 0xb220f1c41910c5 0xb22104c29105a6 0x4b20d0c19d0342 0xbaa232c41d0836)) (q (w 0x14c4304447381a6 0x4415d85cb0b82 0x29c2290c29110e2 0x48c1b345958b96) (w 0x47c0cb807d0b22 0xb5c409411f88c6 0x236a091c2911322 0xd1416b80031036))))) (q (q (q (q (w 0xe5c10187ec8b4b 0x35c00985c10832 0x68c21b84810926 0x11cc069829103ae) (w 0x111a2f1c5a50572 0x21c41b484df0bfa 0x48c03e81390832 0x8d41488197086e)) (q (w 0xaec1a382d701a6 0x48e2f1802b0b4a 0x206c24184550d8d 0xb5c2f1802b0246) (w 0x24ec0eb4123868a 0x4b4005800f0226 0xf1c24983e30296 0x48c0108391078a))) (q (q (w 0xcfc23980d30b4a 0x10ca091c347068a 0x544079413981a6 0xac103836881e7) (w 0x7140ea83688297 0x156431043919282 0x182430284950926 0x11ce2328590888f)) (q (w 0x134a09cc41d0271 0xbac29081d7027a 0x1406989bd0c8a 0x14dc295800f0016) (w 0x107414885cb0b82 0x120e24984810022 0x99a269c41d0865 0x1064219426781ae)))) (q (q (q (w 0xa44322802701a6 0x120424484468a43 0x12242908812888f 0x18022acc0d3049a) (w 0x120c2e086210a62 0x122424a8235083a 0xa44249848108c6 0x15662ac86c48907)) (q (w 0x15b42d0850b0fd9 0x1fb22b6c5390c02 0x67c0d1856d0b0a 0x125424185590056) (w 0xae424984630c8a 0x120424484b3088e 0xae61488991046a 0x7143d7841d0d89))) (q (q (w 0x124c23182b909e6 0xae624082910c8a 0x120e24984810a7d 0x21c4168801f0355) (w 0x5540ad815f0286 0xae40418347088e 0x191406982350906 0x114c01f41438522)) (q (w 0x120424485cb10c2 0x148435d41ab8926 0x12040d584630b2a 0x106413380d3049a) (w 0xa4424986450286 0x1a9c27387fe8357 0x2a943b942b98cde 0x1fec2298706888f))))))))) (q (q (q (q (q (q (q (q (w 0xc0415c834c8907 0x1e2422986ee8573 0xdbc22384830572 0x188430183230272) (w 0x14dc11e825b04ee 0x75c09e852b0a62 0x16543d788710b82 0x2ac00880ef0b96)) (q (w 0x6ac002800b007a 0x6a40a1841904ce 0x34c126864505d6 0x122424a82350522) (w 0x1bf2002c4930902 0x1fc43a2872f0812 0xb543c387e90fd6 0xc2c3b340ab85ae))) (q (q (w 0x4e60ac87910e7a 0x20c32c819712d5 0x137c017803100fa 0x106c055802b040e) (w 0xa4406985b7083a 0x1f616b8005046a 0x1f400280d30861 0x1da4013831a80fb)) (q (w 0x173c23383d50516 0x34c21a8291067e 0x238c03e40ab800a 0x1faa03ec00501a6) (w 0x78c16a872f149a 0x4e403e81e30fe2 0x1f40f18745046a 0x4b40918146827b)))) (q (q (q (w 0x106c26f80830ed2 0xa4406985b7083a 0x1aea041c863000a 0x118c0a580310406) (w 0x244420e841b09be 0x20c4cc837d10c6 0x4f4015864503a2 0x1f4002829101a6)) (q (w 0x15c00f845c8057 0x3440338157022a 0xdcc57280ab0ed2 0x119c17982f50516) (w 0x78c015833f0b9e 0x1414880d300fa 0xdaa015c2d705aa 0x13cc3b48057838a))) (q (q (w 0x173c233828b0156 0x137a033c291067e 0xa442db841d09e6 0x1f600280d30862) (w 0x151c35d89ad0029 0x6ec33786270bb2 0x1da436186770646 0xc01986df09fe)) (q (w 0x4e4148807d0016 0x8d4015844300ce 0x23e40b985c080fb 0x94c1114083886a) (w 0xe5c0d382030a22 0x1fb426a894103da 0x13540e280830832 0xac221806700fa))))) (q (q (q (q (w 0xae002829101a6 0xa9c4fd85d109d1 0x532033c64501a6 0x99c0138237023e) (w 0xf1420d86810ade 0x19141aa823501a6 0x19c2f4860d0bd6 0x1f614880050b86)) (q (w 0x17ac06983e3086d 0x118a041c0050b86 0x1f62e1829100fa 0x534232801f00e5) (w 0x1421b401f828e 0x11cc481407381a6 0x340ce82d1068e 0x3cc039802703ae))) (q (q (w 0x1e7c20c841d003e 0x155c295852f0b82 0x17ac033808300fa 0xa4406985c30c8a) (w 0xac16b82d5000a 0x7e0ea8056800b 0x34c14880050561 0x9e0f2886a800b)) (q (w 0x1762015c54b09c5 0x1e4439e80578a96 0x77c0c140678f16 0x1f6060813480e7) (w 0x17b42f485c701bd 0x20e3c78617090e 0x29d41b78a4b09c9 0xc843c5854b0f0e)))) (q (q (q (w 0x1a2452240ab8e1a 0x2ac23585dd0d52 0x20c3c8854b0642 0x20e3c587270e1a) (w 0x219c055c5c50b81 0x83412e822881a3 0x18dc320805b00ba 0xc242a585dd0d5a)) (q (w 0x16c057879080b7 0x1b043c0877b01a2 0x1c343c4816b0e4e 0x4a202ec46b0dde) (w 0x34609380af8782 0x1b0c216805d0ece 0x1763678199015a 0x1e343c9841b112d))) (q (q (w 0xd543c940af815e 0x11c402d40df8f1e 0x2bc3b380df0f22 0x20c3c4816b00ba) (w 0x2b436087810ef6 0x34c38680cd0dde 0x30436781990e4e 0x1aa4033405b8f16)) (q (w 0xc243c587910742 0x11da033c73d00bb 0x1c9c35480838d12 0x114c43685e8815b) (w 0x16c03386ef1052 0xab40cf81a30e7a 0x30436781c50382 0x1f4069870d0046)))))) (q (q (q (q (q (w 0x1762033c1a9019a 0x150c3868321015a 0xf141e7856e815b 0x1e4420085c90252) (w 0x34c0338767015a 0x1cf402d85930f16 0xab40e2819f0346 0x30436781c10352)) (q (w 0x342033c07d0046 0x1743b340ad8d86 0x2ac3c1405d8e7a 0x2b402e849108fe) (w 0x1cf402d8067085a 0x7140e0819f0346 0x34c03e86cf0e1a 0x8c0d482ad0182))) (q (q (w 0x17628d8aa680b7 0x16c033c0010e9d 0x20c32e822880b7 0x27c4120407d8a86) (w 0xb5447840ab8382 0xc541a840ad8522 0xc0c15240af82de 0x437540d1836e)) (q (w 0x10741c286c481bf 0x3ce21884370832 0x10642e082950851 0x47e33c8682822b) (w 0x48e2a383210bbd 0x49e25386110e1d 0x10ba094c2510a71 0x24008836706d6)))) (q (q (q (w 0x286a09ac3d10026 0x11b42e04139890e 0x1d9421482951012 0x4e430686e30002) (w 0x4e624381f90836 0x10bc1be86a10269 0x1fca09ac29503f2 0x1a5c09c81350832)) (q (w 0x1c2c24380c101aa 0x1af209ac48703f2 0x121c38541398002 0x7e409a8019027b) (w 0x4d42ba87f2826b 0x50e0008758826b 0x4d60fc813d0269 0x282209ec5cb0b11))) (q (q (w 0xcca0a5c38506fa 0x2a741f4863f04c6 0x11c409141578a7a 0x5ae19a846e82b3) (w 0x5ce28d891f1305 0x8120c1c4d112d1 0x17720cbc0530a3a 0x184432841998c4e)) (q (w 0x68e36d88090fda 0x6ae38d81e30fd9 0x1fb40d1861102e1 0x20140d5812f1012) (w 0x5c62b285d50696 0x6b433786a70055 0x49c42441ab8362 0x5c440487ed094e))))) (q (q (q (q (w 0xcf43fb4127900a 0x1ffc18c889b024e 0x5c418387e082e3 0xc8c237870282e3) (w 0x6de1a8834d02d2 0x5bc38181a30fed 0x49c3f041a382d2 0x1c0c22987f7089e)) (q (w 0x68c1a7832308de 0x1d7c0db826f100a 0x1ab433a80010fda 0x49e0b883190baa) (w 0x22a0b8c6a71489 0x7d40fd814f0486 0x22e32d8675069a 0x53e2a6855b0011))) (q (q (w 0x16e406282e10561 0x17342e58a9a8347 0xabc14a899e836f 0x3fc1bc41e3856e) (w 0x3fe16e80e3053a 0x7961b881bd0d75 0x1aea106c4530e05 0xb540de81cb10aa)) (q (w 0x8a6066824c8447 0x2a3201cc20d0072 0x23e4218843308f2 0x8de20c87ec841b) (w 0x17042178389036d 0x30435d84d506ea 0x8dc47c820d01aa 0x202401c87f70522)))) (q (q (q (w 0xe6452a87ec836f 0x202401c87f7026a 0xb5411182ae826b 0x4d440381270e66) (w 0xa44002871b036e 0x1cca09ac8090f1a 0xabc0f281f1024e 0x1c0c16b829110fe)) (q (w 0x1e3409a87e1089e 0x1fb2093c8070e36 0xa4409380c5035e 0x1f84227870305ae) (w 0x2ec4e44127826a 0x111401b8398836f 0x49c3f680eb094e 0x1c0c40480390fee))) (q (q (w 0xde09a87e1089e 0x202201cc31700ad 0xda02bc03702d6 0xcd44044127941a) (w 0xabc0f2c1a1026b 0x1aec01b82d30522 0x49e09380d50182 0x36409781e503c5)) (q (w 0xdc169800f000e 0x8ca02bc057024e 0xb4c01186bb026a 0xdc34e8057006e) (w 0xde3f68037141a 0x15e11682470441 0xeaa093c0d5056d 0xa5c44041358616))))))) (q (q (q (q (q (q (w 0x79628f88fe83c7 0x15920f8c60b1155 0x9bc5454037806e 0x12e425d8a52841b) (w 0x88e04683be8443 0x3c14f821b05e9 0xbdc150821a845b 0x181411680e105e6)) (q (w 0x88a070c5cf0c06 0x2a7429e83e9103e 0x8b62a588408447 0xda11bc7bb006d) (w 0x80c01b42438afe 0x1acc52c81388407 0x2c47b4139889e 0x91e25b800d0006))) (q (q (w 0xcc1238aa10da5 0x4e609c86c8848f 0x2c018802f048e 0x1b4a123c00d0006) (w 0x91c36b803314aa 0x34001800b0d2e 0x2c018802f0272 0xda001c00d0006)) (q (w 0x205c01b400b8a26 0xbe2688036801b 0xda018c4d7006d 0x140c01b403389f2) (w 0x91e27a80368273 0xda129c505006d 0x142401b425d89ee 0x99e286803684c7)))) (q (q (q (w 0xda145c50b006d 0x144401b429f8a1e 0xa9628c80368543 0xda153c515006d) (w 0x145c01b42ad8a3a 0xbde28d80368573 0xda0f3c1e7006d 0x161c01b430389b2)) (q (w 0xc262808036860f 0xda18dc585006d 0x13f401b43338b16 0xdc62c08036867b) (w 0xda1b9c395006d 0x78401b41ed83da 0xdd6283803683c3 0xda0f7c1ef006d))) (q (q (w 0x252401b4395914e 0xeae4a080368733 0xda1dfc9a9006d 0x284401b43c18eda) (w 0xf56515803687a3 0xda1f4ca29006d 0x28d401b44019406 0x10b652080368813)) (q (w 0xda21ac92d006d 0x22b401b4443935a 0x111e5178036888b 0xda22eca7b006d) (w 0x192c01b44659176 0x11c641c803688cf 0xda239ca67006d 0x23f401b4477922a))))) (q (q (q (q (w 0x120e4d880368903 0xda1e4c3c9006d 0xe4c01b40b5816a 0x10e02180368727) (w 0xda249ca47006d 0x27bc01b44959626 0x36e06d80368973 0xda25dc6e1006d)) (q (w 0x214401b44d1923e 0x1366331803689af 0xda272c9e1006d 0x2aec01b404b8096) (w 0x13a648b803689cf 0xda0d9c1b3006d 0x2ba401b427f84fe 0x13de4c1803689eb))) (q (q (w 0xda1ebc3d7006d 0x11b401b43138626 0x13e62c1803688db 0xda27ecaa7006d) (w 0x17401b44ff8b2a 0xe461c8803680bb 0xda0b9c173006d 0x60c01b4197832e)) (q (w 0x9e01380368307 0x1b2a01bc1e704cd 0xa441db45018002 0xf0c1e583cd0a02) (w 0x1b121dbc0030b86 0xa4426f45039532 0xda428188f68a0b 0x140e34b800306d6)))) (q (q (q (w 0xc282450781ea 0x9ce13987e28a0b 0x21a284c0010ec1 0xc46040878006) (w 0x2de00180b68a17 0x105a286c0031189 0xc13b44178006 0x9f6001827c84ef)) (q (w 0x23ba287c003119d 0xc48145118006 0x44e00181128a27 0xdaa1e1c0030785) (w 0xc1e6436b8006 0xf2e00183ca879b 0xd9a1b6c00306d9 0xc45143678006))) (q (q (w 0x145e00189208a2b 0x137a28cc0030ca5 0xc13d44df8006 0x10d6001843484f7) (w 0x269a28dc00312b9 0xc560451d8006 0x14ae001888e8a43 0xe4a00ec0030039)) (q (w 0xc0bd43938006 0x139600184e482f7 0x2b52050c0030141 0xc13f452f8006) (w 0xc4e001831284ff 0x11b2214c0030851 0xc100446d8006 0xfe600183f88403)))))) (q (q (q (q (q (w 0x52a07cc00301f1 0xc08a414b8006 0xe001801e822b 0x9240a88099010d) (w 0x23404b401f86ba 0x1ee188884700f6 0x1452046c2dd09ed 0x1344db409781ce)) (q (w 0x984289417382e6 0x59c1a742618c06 0xa6c2e04311864e 0x5d409344f78606) (w 0xa7a298c8550e52 0xa443ad453985ee 0x3ac3f4453d8002 0x156604186708a7f))) (q (q (w 0x6b22b2c2430c01 0x11b22b6c71913ba 0x106427f85c103ba 0x43ad82910fd2) (w 0x1f743fe87fb0b86 0x6bc3f441dd889e 0x1bfc16b82910adf 0x15d6000875b03ba)) (q (w 0x2ec394853f09cd 0x1bfc16b85750192 0x776000875b03ba 0x13aa140c2d70501) (w 0xbc2e044eb8192 0x4de09b80d88aeb 0x15fe1c880c104fd 0x160614a82970e51)))) (q (q (q (w 0x77419089910e31 0x1616191846e8b07 0x2a322c3c2430c05 0x146c13e458992f6) (w 0xcec4db82ca84fb 0x1ff219dc29105ae 0x1d6c16b8291143e 0x6ea2c5c53f0002)) (q (w 0x1ab433a87e90b0a 0x7743a383170bb2 0x162c3c480010eb6 0xc8c33881ba8b0b) (w 0x38c0fa82cb0cae 0x2c27687290352 0x1fe43fa8281005e 0x161429d85470a96))) (q (q (w 0x1d6c14882d703ba 0x1e243a382650002 0x1cc40ed81ed0b16 0x14fc16644ed83ce) (w 0x1d6c14882d709da 0x17640ee42cd8002 0x148e291895689db 0xb3445080d90569)) (q (w 0x4bc14a8007001e 0xa9c26a80010eb6 0x82c0f681a681b3 0x6c4134807d0606) (w 0xa543fc82ad0e62 0x77419080010eb6 0x1f606c87f50e8e 0x3f62a3808301f9))))) (q (q (q (q (w 0xc0c0f0840904cd 0x1fd403e80fd0e62 0x1d1c3fc832101b2 0x2c0203ec39d03ba) (w 0x1f438c87fd000a 0xb3437f80010eb6 0x1e2419787fc80fb 0x3f418588f30ee6)) (q (w 0x5d40cf87f50e62 0x1d1c2ea807d01ba 0xa5400781dd0ff2 0xb22007c0010eb6) (w 0x3c46d407d93fa 0xb344f3400f859a 0x82e00287fc81b3 0x43ad80d90fba))) (q (q (w 0x11ac079432f8e32 0x9ac0b48a5311b6 0x10ac15982d30f12 0x1d6c2a382cd0dfe) (w 0xc8429e800f0002 0x1fe43a381dd065e 0xcbe16686ff1602 0xf4c1b2811f07fd)) (q (w 0x36411a87dc823f 0x134a1b2c0010eb6 0x3f43fa80dd0706 0x3c06c87dd0856) (w 0xcbc3a384550f6e 0x43ad82cd0dfe 0x1e22007c7f903ba 0xc84479871906ca)))) (q (q (q (w 0x7742ea8731001e 0xb7c3c4400f8e8e 0x7742ea88f30b06 0xa5c06c87dd0e8e) (w 0x1d6c197800f02ea 0x40427640d98002 0x3c0e687f501b2 0x1fe42a3832f0352)) (q (w 0x43ad874703ba 0xd9c22b82f0801f 0x219c21983850296 0x204c46d80f30832) (w 0x77409782cd0baa 0x366000875b0856 0x16dc20c841b15ad 0x3ce0f68a2081bb))) (q (q (w 0x366000875b01b2 0x17618181e100b9 0x1c6206cc0d90ff9 0x43ad80d9046a) (w 0x1fd434587b681b3 0x1d1c0ee800b054a 0x10f425940fd801e 0x40630385cd02be)) (q (w 0x184c0a2827d01c1 0x4506875a81c3 0xca407087fc828b 0x40424140e1801e) (w 0x90c11b8a1f066a 0x11d407e87fd0c26 0x3c14881ed145a 0x43ad80d90fba)))))))) (q (q (q (q (q (q (w 0x3843b9830b028a 0x1f206cc74703ba 0x43ad80d90522 0x1f6000875b05a6) (w 0x1edc3fa802f03c9 0x176422a853b0a96 0xc5c007866f0c4e 0x1e2422787dd0e8e)) (q (w 0x77416686ff00fa 0x364105856c81b3 0x1f74000875b0e8e 0x1bfc03e8789089e) (w 0xb54298407d859a 0x1f439887fd00ba 0x1bfc007844f0fba 0x3e000875b059a))) (q (q (w 0x9d202ec579059e 0x38c46c407d853a 0x142c0a340d985ba 0x54442540e18b22) (w 0x360b9800c81fb 0x4063c489bf0ff9 0x82407d81e90161 0xd6c17c861d143e)) (q (w 0x22640c6817b136e 0xa440ee85d50202 0x119a058c789001e 0xa94121837314fe) (w 0x113c37f864f0bc2 0x15ba07dc7fd0fba 0x113c37f82d7018a 0x11bc2f041018522)))) (q (q (q (w 0x1ab433a8aaf0646 0x1bfc08087191426 0x7743ee844f0602 0x17439880fb0ff2) (w 0x3c04b80b08203 0x287c4f4878905a6 0x1e243ee82d30522 0x25e3fe85790202)) (q (w 0x1ff43ee816b13d1 0x2bea058c5790fd2 0xb5c1cf41018a82 0x1dcc00780010eb6) (w 0x1f7422786ff012e 0x3ec08087f8828b 0x23542cb410183ba 0x1fd42a081010d22))) (q (q (w 0x1ff404b8773028a 0x1743fc87891556 0x175407d80b10c42 0x2e417340b183ba) (w 0x11ac23a8719020a 0x1dcc3fe800f0162 0x113c37f81dd012e 0xb5c4c940978fba)) (q (w 0x86c21688da8163 0x18143f482f508de 0x1ff400285cf067e 0x175431080010eb6) (w 0xd2c2c9809703ba 0x189c11140b98532 0x1ec356815681f7 0x3ec33783250622))))) (q (q (q (q (w 0x8a404b407b8602 0x1fd450783aa81f7 0x19bc31388db1136 0x1d6c07d86ff0752) (w 0x1e8436a871900f6 0x1cc400782270f96 0x1dcc180809700ba 0x25a03dc1dd0172)) (q (w 0x1ee03d85790416 0x3c21581c10d39 0x1d6c04b807b0f12 0x43ad8a0d0002) (w 0x160203dc07b0f12 0x3c15b82b103a2 0x1fe423885788173 0x1252080c00f00f6))) (q (q (w 0xf5446d41458806 0x33421587fd0486 0x1fe404b80010eb6 0xb5c0d7414780f6) (w 0x3ec3ad41518522 0x10ca07dc8db0002 0x24240a541578746 0x3743f48433088e)) (q (w 0x1fe404b87fd0486 0x37607d814700f6 0x8f428882550449 0x12bc22b80710c12) (w 0x25c00784310866 0x1ec3fc8243028e 0xf0414f85b510c2 0x104420181570926)))) (q (q (q (w 0xa9412180970b46 0x374000875b06f6 0x3c0a3807b0ff2 0x7dc01a83b480e3) (w 0x6a4271868d0cb6 0xa7c2de81db056a 0x102415282430926 0x1cc403885ad0a76)) (q (w 0x17408081470fea 0x43ad82a50486 0x17603d87f9073a 0x78a038c39d0811) (w 0x104304872902b6 0x16f415a8513057a 0x1c4249829f0b6a 0x17414282770b4e))) (q (q (w 0x2e41528243012e 0x374000875b06f6 0x3c0a3807b0ff2 0x16fc20e825e80bb) (w 0x25c007837b00ba 0x3ec000875b028e 0x2b143f1400f8ffa 0x1c61b9826680bb)) (q (w 0x4c00880090cbd 0x25e2b1840080f7 0x3a05cc26f0b31 0x185400740dd8316) (w 0x406306800e81f7 0x3a0a3c617001d 0x123c0074157890e 0x57e0c4800e82b7)))))) (q (q (q (q (q (w 0x3a0b9c185001d 0x184400741758912 0x626245800e830b 0x3a0c5c48d001d) (w 0x101c00741dd890a 0x796253800e83c7 0x3a0f4c4a5001d 0x12f400741f78956)) (q (w 0x86e260800e8417 0x3a111c40d001d 0x104c0074225881e 0x6460c8800e846b) (w 0x3a11bc479001d 0x11ec007425f8986 0x9f623e800e84eb 0x3a142c4a3001d))) (q (q (w 0x5f4007417f82fe 0x5e60bc800e82fb 0x3a0c9c193001d 0x133c007418f831e) (w 0xb36262800e857b 0x3a17cc4c9001d 0x131c00743118996 0x3e266800e865f)) (q (w 0x12d21b2c4b70965 0x12dc310439f896e 0xf4e25b84988747 0x2b6a201c4b70939) (w 0x54c07e440782ae 0x36172800c81fb 0x10e2090c2d70241 0x55c2f44153878a)))) (q (q (q (w 0xb960f2860082af 0x198437b845303c9 0xd5a204c37309d2 0x112c37b840d83ca) (w 0xdcc20487c3089e 0x1dc03a87d7043a 0xef41dd83b900f2 0x103e22786f68813)) (q (w 0x104614882af05ae 0x8c05d84e70a09 0x1bdc12680eb05ae 0xad2208c411089e) (w 0xefc017801d036a 0x10443e18419162e 0x1dc03a821d0522 0xef41dd83b900f2))) (q (q (w 0x170c20480010eaa 0x79410e401d8fae 0x77449187b0836b 0x172c2e6807b08aa) (w 0xbe404d82cc877f 0x8dc18d807a8137 0x964043809b03ba 0xefc302860102ba)) (q (w 0x1bda0aec4190882 0x1064220815d01d6 0xefe1b9843e82bb 0x13fa0aec15d0fad) (w 0x8dc32f807b052a 0x10bc06a80c103ba 0xbc47f407b8866 0x3345794409854e))))) (q (q (q (w 0xecc1d681cd03aa 0x15fc1c183ab04fe 0x5743e3427f854e 0x78c0ee82cc82bb) (w 0x1d40da87d68823 0xeec1dc807900ee 0x5760ae81b5877a 0xdcc223814b0759)) (q (w 0x1622209c223050a 0x10ae20c84ff005e 0x10ac18c86690f99 0xa44002807b0d6a) (w 0x43aa821d0832 0x1e043eb81850f9e 0x1dc03a83f107de 0xef41dd83b900f2))) (q (q (w 0x7600e87d302ba 0x57400e80fb0fad 0x11dc22986f6803b 0x87420c84510f62) (w 0xee403c807700ea 0x7600e83bd0776 0x1f0c0da8357081d 0xeec10e8373003a)) (q (w 0x1d403c80770772 0x112c22687b1077a 0x2b200ec01d0f86 0x7941664025804a) (w 0xeb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,1031440325292630162),(2,140202028212381),(4,128657491853445),(5,16175145189),(6,1085473624880914585),(7,1153043564357484640),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(12,2080948),(14,79),(15,77378373754333815217905815),(16,125357748953229),(18,1031432628711268485),(19,1148542164156145833),(20,1333157856262234119),(21,1603350193598996516),(22,905319193217540233),(23,1876195),(24,1925347),(25,15638225063),(27,127558517047465),(28,1711436584656052269),(29,116558433689624),(30,968376734759157907),(31,1053962173263577112),(32,8560226109437932511365),(33,15570878627),(37,139103993217202),(42,756688309946753156),(43,1053939631060721826),(44,963859391236481173),(45,959372284820365376),(46,8855392024066247000113),(47,13356130436),(48,64079746890597291390959700),(51,12886376512),(52,584378428267149782079415623825),(54,64079857656643872074440788),(56,1044959372793946278),(57,6789181034780322676872),(58,9445881504604979069024),(62,101166211080339),(65,1896077572308312105),(67,11678236816),(69,589385011825203737134635424578060276695064),(70,104465551401113),(73,828760198239928468),(75,139103590523081),(77,1153043565162668128),(78,8228216240208503783590),(80,9334894775594569187481),(81,1126024166086426771),(82,11806208974138261184544),(85,76472601686289733853143180),(87,11806353092075317469213),(88,117110136520857),(89,1144053409278304469),(90,1071980970490798246),(91,122607426191521),(92,13577312605486631624745),(94,7084364964907732607040),(104,1387164214527172653),(107,140204578537635),(108,1148520720659325075),(109,140204511576239),(110,106113677893728),(111,12080840728),(112,75565981135577753012355220),(114,122060220342419),(116,7933059319581679755410),(118,66498963701488990584733843),(120,118209178165392),(121,140200686035107),(124,95668317429913),(125,141304358510688),(126,102816686547103),(127,9408600672250828587155),(128,141304359002208),(129,14228324449),(130,102815948365981),(134,99516071174280),(137,12819243169),(138,9224389971331270746293),(139,963869837402349714),(140,1053967671761666148),(141,1053962173263970376),(143,29017319088586640263872516),(144,855783445270724648),(145,14020088508101261893661),(147,959367887847719045),(148,75566645439072129009574063),(149,71032730632416633300484259),(152,7822234731705210650708),(153,1026915284316102803),(154,1711436585461309485),(155,42041318304159240249712386381813268612),(156,16040878247),(157,8670965112976415367317),(158,1153061708111528111),(160,631425590184373861138412404761),(161,1753268),(162,9445881516151260422345),(163,141304224686176),(165,1053962173867958469),(167,1085497817693896837),(168,118209647943828),(169,72846414752968926645887181),(171,1153060609606721632),(172,14020088508101597437981),(173,139103053258848),(175,88521223315552),(177,968378385838784671),(181,1148536115432956057),(184,1878069770868596777),(185,88521223381088),(186,121510330343520),(188,88521357631584),(189,106114550341785),(190,88521357598816),(191,106113677910112),(192,963869286773301309),(193,129757741392036),(194,141304358903904),(196,139103053652064),(197,121509793472608),(199,88520954880096),(200,106113677860960),(201,106113677795424),(203,7416419872882549883033),(204,1878069771338743868),(205,968389380619313284),(208,104465954021539),(209,1130509621490065561),(210,118209513726084),(213,37782658398018768581427229),(214,11806208965891655467037),(215,968375086901043348),(217,1031417233669243016),(219,6789217058628868137096),(220,1031423831544315944),(221,11806479192865823367209),(223,11806208975237772812317),(225,8634058123377171128378),(231,118209849376915),(236,202868284817468),(238,121510330736736),(240,11342766243),(241,132505178579040),(242,140202699579488),(243,1384615),(244,140202699612256),(245,109961364021272),(246,1368227),(247,1433767),(248,1148557009375559900),(251,140202699120736),(252,2072827),(256,70124486718683272657010846),(257,140203504746662),(259,815249400700051589),(260,106115624247462),(261,122610379268192),(262,96718234970215894344867865),(263,563003284097728541),(268,76473450488741795987030100),(269,122610378874976),(272,37782916796570781411147824),(273,132505178546272),(274,114912455172192),(276,14295670937),(277,959372835650158745),(278,37782658519624205663051817),(279,94568201232428),(280,140203706269883),(281,118210252177555),(282,132505178087520),(283,121510733455456),(284,842274297536028825),(285,3383611),(289,17114734831),(291,16040927459),(294,12147957908),(295,828761848849571973),(297,15235342503),(299,11806479210458210877469),(302,15638225095),(303,141302076547168),(304,77380661420846273020133608),(305,130857454813382),(307,127558517047462),(310,954862638147510356),(312,828761848245592211),(313,8855464092652247294036),(314,139103053766752),(315,132503030833310),(316,1144013822027309205),(317,132503030800542),(318,121510732996704),(319,125908377215157),(320,125906229338245),(322,122610245099616),(323,815246651652546713),(324,1139548159443837101),(325,130857454813350),(335,130857454583974),(336,130857051930790),(338,16175145161),(339,15638241481),(340,6678482553739794333720),(341,1126004372998037667),(342,15638012073),(348,15638241449),(350,1153042464845856864),(353,116561655111764),(355,57430765630746264056610874),(358,1153043565163184224),(359,12148121769),(364,1126004372998103210),(370,9445881521099197046880),(371,77077138410093290701660308),(372,3481969),(373,12148088980),(374,8855252399832945541232),(375,99516809420948),(376,14899929235),(379,16175145129),(380,1153043565162791008),(385,1859747),(386,815242252061605928),(387,16040943791),(388,16040878279),(392,9445732885816805687392),(393,8375637058864568017042),(397,17114718443),(399,905332389907071057),(402,11806208974139200757801),(405,563005483120959529),(406,13577312605488040910893),(407,999920077515260000),(409,17114718383),(411,1153027620029792432),(413,7121258456903442415764),(414,16040927399),(420,8449410519962276364451),(425,14363033752),(426,140204713058524),(431,12147990681),(432,9408924951217289167008),(434,1004422578033639521),(435,108312768168068),(436,109412279795844),(437,116009349562500),(438,124805442584708),(440,16175194287),(441,14430052551),(442,16040648871),(444,1148515772857000080),(445,99517413482644),(451,12148048025),(453,34155880939179279372230681),(455,954875284611965060),(456,8449568162993879294098),(457,125905424031894),(458,118211594494102),(459,14362935495),(460,125908511432870),(461,57732997049617274966818949),(463,1144036915529629793),(464,1896084170183843876),(465,1157563658807017569),(466,999898083590996020),(468,96718677764131256136867865),(469,125908377215140),(475,1148557004073222276),(479,122060220809417),(480,140203505025222),(481,112710814679172),(484,122060220735638),(485,120407396073604),(486,129203489095812),(488,15973810339),(489,9298154428528259072097),(490,132507124703395),(491,104465752801449),(498,138548599554072),(500,129757741654180),(501,69219342056131922356371597),(502,828761848581136517),(505,60452969431753403866955848),(506,7859128216003466666008),(507,68916630976858103976460425),(508,108312969625746),(511,12396644407632368042000),(512,129757741686985),(513,9298154428527721807969),(515,1139532208202743836),(516,129757741752521),(518,1148536115768270944),(520,9445818455309573267552),(521,72846340925452537707438176),(522,828761848245624916),(523,131403519107230),(529,116559507161113),(530,8855396521617889861744),(532,990909030104211618),(534,14430052499),(538,106114818711696),(545,140203907653830),(546,1044928033289609352),(547,132506923491529),(558,12752019606),(560,1017936126030790834),(561,1126028564334477490),(562,129757943210180),(563,1071984269831364809),(564,14228553812),(566,124809335447733),(567,118210252152985),(568,132506520559789),(569,125907370320038),(571,118211594494105),(576,999917328870744214),(586,9445881516151260446921),(587,77380144857950869198864553),(589,110514274730036),(592,1085493419445952713),(596,7822149154515257950292),(604,140754603040958),(605,104464947290262),(607,71335183677961896250147016),(616,1044936280633639081),(619,130857253019814),(620,1148519071995863184),(621,99517145055380),(622,9445872513900009439410),(623,1125997774250328196),(626,106114751733913),(627,12349366422),(628,118211795820697),(629,1031423832416788613),(633,1031423832416821381),(634,15369552041),(635,16778936483),(636,1148557009375551658),(637,15495773989153834278957),(638,1148550411701731494),(639,140203504844978),(640,98966919331972),(641,89070643593348),(643,89070240825369),(644,16107602032),(646,132504104607902),(647,140200686117008),(649,17114325136),(650,106114751766686),(651,1153027619828375712),(652,1153054008711487648),(653,106114550341789),(654,9445602261634053841053),(656,8117526774613701574788),(657,8449626709787021705349),(661,106114751733918),(663,7859263336088862007444),(668,1085498365368934566),(674,4612172442925433061408),(676,1148520721666162854),(684,1445717609571262505),(690,1153061709118578910),(698,137454323122354),(707,1153061709118578878),(710,309519165702405851792168845344),(711,1144046262788374702),(719,4612194985665668546608),(729,7416419866284607570065),(787,3416445),(789,1715907196317302832),(790,15089787958356128956422),(792,4612172457768705761316),(798,1947304454500553425822304321011718),(806,8560230603689764896913),(812,140200283259030),(813,3547433),(816,122060220833990),(822,900808995714924616),(826,3547457),(827,774708206148550700),(836,3449189),(843,139648849559684),(845,1026909785281298532),(846,12953493668),(851,3416421),(866,117658617004164),(868,954852191243370580),(876,729666712316706840),(889,1134996176338190460),(903,1153061708514549982),(910,1044947826981871749),(927,1053962173800874068),(936,65894279507321682803384404),(958,8449599694786998206597),(971,120960574963845),(977,139649185104004),(978,1067470223769706644),(1000,1080992568060772464),(1002,1135035763589218428),(1036,14228717593),(1038,1153061707172241598),(1045,1148538315932745878),(1050,71335257271255916770336908),(1054,9445818464105129156753),(1063,96718234826097956214775833),(1066,117110337872019),(1067,3121521),(1071,140204713017537),(1076,77380144857964063808299177),(1079,99517815881786),(1087,101167217713299),(1089,6789181034780523896965),(1090,17181942011),(1091,120960977641620),(1092,125906430894243),(1093,101167217844387),(1094,4612194985665198850096),(1096,828760198776799376),(1101,1711436585461653564),(1103,1153061709118554305),(1104,8560320698775009566884),(1111,8117522257818525302825),(1113,1148519071995912345),(1115,110514274631720),(1116,869299193633775766),(1124,109961364119576),(1129,37783101313557162728325168),(1131,124809335447700),(1132,140200283406486),(1135,14362935448),(1137,120960709206164),(1139,140754468946125),(1141,17047290008),(1156,1153061708313092311),(1159,9408870918468261511252),(1160,138003474981012),(1164,1277980),(1170,4612194984564277870640),(1171,1031441426750316677),(1183,16980599013),(1186,1031445275242807501),(1187,584378428746742609997659922589),(1189,968375086901149849),(1190,968375087102476441),(1192,70126147164364328548991108),(1195,8560320698774203957381),(1197,128655344099495),(1199,11806208975238712369193),(1201,1144032516946600089),(1202,16980598869),(1208,486444289120182317),(1209,968378385838784665),(1211,1414224295399751739),(1213,1148542164492017842),(1214,1031423832416952468),(1216,1130529413504868521),(1221,124809469681862),(1223,17047289953),(1226,1711436585125814331),(1227,1153061704688738463),(1232,77380144853462115059105968),(1243,12953575568),(1246,101167217746067),(1253,1153061707239112891),(1255,968375085693083784),(1256,1148548761561784510),(1260,1026938374327705637),(1263,129205368479917),(1269,1031425481885761709),(1273,1153061709118161007),(1276,9445818464106203160752),(1279,1080969475564830879),(1282,3023157),(1285,815240603533221972),(1286,12953493652),(1294,128657491935436),(1296,140200686035110),(1297,1153061705292882080),(1304,141303418986592),(1309,1153061708313116735),(1311,99516809453715),(1313,4612194969169772781609),(1319,1914091971287842864),(1321,37782916774043986845630496),(1330,120960574709908),(1332,140754468692181),(1338,120960709206212),(1339,1026942225304035460),(1342,11806479192865823391789),(1350,1053968221517553861),(1354,9224358429639325401245),(1360,118211795796121),(1367,11806425149670295044137),(1369,8560118005452542083217),(1372,828750302635278469),(1379,963875884917202993),(1380,1144013822497169554),(1385,631424986680919950936589779111),(1390,140754603065531),(1391,101167016493215),(1393,122060220711059),(1394,986392784549593245),(1397,1153060609606901989),(1399,1080978822957408400),(1400,16175194347),(1412,17047388185),(1419,1126024166086713522),(1421,14363033625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369359 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27fc04c8211010d 0x8fc032828e80ef 0x1e609582170492 0x4fc1208077047d) (w 0x1ee22f846080ef 0x1bc4ff812d0291 0x1be0828013128e 0x145a04cc1e50ac9)) (q (w 0x8941d740ad8a3a 0x4b60b282bc8257 0x135a09fc193136d 0x78c15e414983ce) (w 0x6d600e862c82bb 0x22a108c01d0c79 0x6bc3ed401d803a 0x93c0e086c9052e))) (q (q (w 0x1bec06282d7056e 0xa4404484d88117 0xc9419387e70422 0x1ab433a8a7d014a) (w 0xc5c13286cd0bb6 0x1d5c3f286fb05ae 0x5d411c86fa8423 0x85e0ba86fb05ae)) (q (w 0x4bc108808b0e85 0x5d43ab815b08d6 0x22c10b876e8117 0x282a045c1750eae) (w 0xf43ed413b8276 0x714364873f0276 0xa4c279813b056a 0x1d5a01ec7570e7e)))) (q (q (q (w 0x4ee0ad810306be 0x834108c90f0fcd 0x42a106c4510f66 0x1bec16b80eb01f2) (w 0x7b40f78a0b041a 0x11443ed87b30732 0xc042ed86ad0cea 0xdcc1e087e681f3)) (q (w 0x11543d982a70fb6 0x9f40c5808b0e7e 0x22e3ab846b01f2 0x22e045813b0fc9) (w 0x1c3a07cc46d0229 0x28ea08ac1e5030a 0x96c13b834d03ee 0x10641df413b830a))) (q (q (w 0x85e14885c0841b 0x1e4a10ec2a50825 0xe841d481a90d3a 0x1c7c35686a90cea) (w 0x150423581750bae 0x52c29982a08473 0x3e42368a7503da 0x87440682390852)) (q (w 0x10641b9843f050a 0x23ac3f387f31006 0x114c07a80010eca 0x87421f4239889e) (w 0x203410ec41906e6 0x6211fc8eb0fe6 0x8e407a88eb04fe 0x82211cc44f0fce))))) (q (q (q (q (w 0x5841cf424983de 0x3ac4b183c9083e 0x2ae405d87a284ff 0xb5c4a580eb035e) (w 0x9fc4c742858522 0x1fcc14882d712e6 0x8e438480010eca 0x1d9414287f284ff)) (q (w 0x3ac44842858002 0x1fcc0c7829105ae 0xa1600082850eca 0x8e611c870904fe) (w 0x9fe3ed857708cd 0x382147c2750e7d 0x17a2070c5d3024a 0x81c3644125880e))) (q (q (w 0xa4c50580e101da 0x156c39f40e1820a 0x9ec2d840ed8a9a 0x20f42e6873e820b) (w 0x181c28986010e1e 0x15842a8873e840f 0x13ac44486c8864b 0xc9e14982e110fe)) (q (w 0x1f6a1abc50f0fcd 0x239c147439f9296 0xa3e2e181010bd2 0x170210cc55f0431) (w 0x173c14986590272 0x114c0f287da8753 0xea21c3c3870df6 0x74436480a9014e)))) (q (q (q (w 0xa4c17a82ab070e 0x1aa42eb40a78b9e 0x29a054c5410742 0x29e3f38add0bfe) (w 0x16ba155c5cf0fcd 0xcfc3f3438784ee 0x29c19f89ca8753 0xb4c05640a78fce)) (q (w 0x90c48487da815b 0xc9619287e70773 0xeee1e283cf0ad5 0x1c521dec1e71295) (w 0xb5c0d780c504ae 0x1f6c14881e50206 0x180430182578646 0xeec39f85290b96))) (q (q (w 0x176435686750baa 0x29c3b78301064a 0xf3e0f686c88777 0x252c0d780bb0192) (w 0x1d21f7c29105ae 0xf743ed83ef0206 0xeee3f383bb07ce 0xf761dd869d0f09)) (q (w 0xfc618680ad0e29 0x6a41d086a91136 0x1e14053876f07ba 0x1f7c19287e30776) (w 0xa5429186c8864b 0x27ca1ddc5bd052e 0x1f9c2cf83230b9a 0x1ab433a826f155e)))))) (q (q (q (q (q (w 0x1cb41eec3010bb2 0x1cfc34e8785059e 0x15742b385550fc6 0x29c3b7832503a6) (w 0xa4416b806c864b 0x17a413a810300db 0x15a42ab873f0b8e 0x179a192c3250fca)) (q (w 0x103e1928407910a 0x90c23781030275 0x19d43f387db068e 0x1e1418085d90d5a) (w 0x4ee3f1828304ee 0xa82141c2430fcd 0x161c1b285b5013a 0x1f9c14b83c50c0e))) (q (q (w 0x2144ad82510d92 0x20d411e81d10382 0x16bc1ef81e30482 0x29c3b7813b0506) (w 0xf1c20787e5064a 0x252c37d409d8fc6 0x80415688190fb6 0x71c16a81e715be)) (q (w 0xfbc3ed413b8522 0x1cb2141c84f0df6 0x19d414183658276 0x27418685d90d5a) (w 0x29c3b7840f0fca 0xcc403489b68507 0x1f9a034c3c706b6 0xcc628b8515132e)))) (q (q (q (w 0xa0c3c282d300d2 0x1d2034c325014e 0x1f6c1f781030316 0x1a603487150fce) (w 0x249403ac26f06c9 0x1dbc05687850602 0x27420787e5014e 0xd6a056c06907f6)) (q (w 0xb4c41a823d04a2 0x249412d80750f0a 0xf7c0568715061a 0xf1c04e806907f6) (w 0x1f94053876f064a 0x25dc11e4069881e 0x1d4048835680eb 0x1dbc2ec86a30476))) (q (q (w 0xc9420787e5014e 0xd6c1b183f10646 0x1f9416980a70ede 0x1d61698331081e) (w 0x81c39f82570971 0x1a43f382430772 0xc042ec86ad0cea 0x103c3f280750f0a)) (q (w 0x1cfa048c0a70ede 0x2abc1ee83230972 0x1f8c09d87e70e5a 0x176435686750122) (w 0x1a403a87850602 0x29c3b7840f0fca 0x265c28a835a80d3 0x79421f4075866a))))) (q (q (q (q (w 0xfa41f584f08123 0x144c25c409d805e 0xe1c11a81e30e7e 0x81c22881e903ee) (w 0x1a429d87e70486 0x207403d82cc815b 0xa8203dc2910e7e 0xe5c04381ef0666)) (q (w 0xf8416681e503ee 0x144c25c8aef00f6 0xf8424f407b805e 0x1f6c0f2897b0136) (w 0x13c43f3845100f6 0x2b413981d3005e 0x1754034853b0f66 0x74c1f4407b8522))) (q (q (w 0x16ac12d820e815b 0x1f9c24a82430446 0x1ec0568273054a 0x1ee034853b0e2a) (w 0x9842e685cb0e7d 0x4ee12182a5028a 0xd7c0a2c4550df5 0x1f9c09d87b300f6)) (q (w 0x1a429d878504e6 0x22c1e2806e840f 0x1cb41c7807900ee 0x28fc27882411416) (w 0x13cc056897d0306 0x74c238802f013a 0xa8c3c2807b040e 0x1a429d80a70ede)))) (q (q (q (w 0x1d43f3406f8522 0x1be03782d30a2e 0x14ec03784070fc9 0x92428d406980d2) (w 0x1be3f38a23066a 0x1d63f3816b0fb5 0x3fc09840778206 0x1e606282e3056e)) (q (w 0x19c4237832312bd 0x1e439680830fb6 0x15640d640798e2a 0x1ec136872c80f7) (w 0x1e143f3807902de 0x1a43a1810300ee 0xb9203bc7e30fbe 0x1f943f381f90aee))) (q (q (w 0x189c1748135065a 0xd443ed866f0ce6 0x1f6a03dc2fd02d2 0x6fc191809d88de) (w 0x9b439680830ce2 0x1a43a1807b0df6 0x1e43f3407b8fbe 0x221409240798fbe)) (q (w 0x20c3968141014f 0x1a43a187e70ce2 0x20c1eb872c815b 0x29c3f240ff8522) (w 0xc8c07f86a9026a 0x1e437d80ad069a 0x1e1402e82fd00f6 0x1f7c3f180690e86))))))) (q (q (q (q (q (q (w 0x5fc295407980ee 0x1ee16f835b06ba 0x217c1478529113d 0x29e3f287e7110a) (w 0x29c09a83a10d51 0x1d0c03d872d0362 0xcd43f3407b80d2 0x1f8c03b807900f6)) (q (w 0x26f409840778fbe 0x79c1cf4079882a 0x29e14883d680f7 0xf5a04ec09d0205) (w 0x1dbc1d480ad8526 0x2b743f340ff80ee 0x1a4c2cb85770263 0x17407f872d0106))) (q (q (w 0x1f7c03487430a86 0x3fe03b876f0fc6 0xd7407e84170261 0x3fc19482d3066e) (w 0x252a03bc0770ede 0x92c09e40fd83b6 0x4c614888b281ff 0x4d62a5831714a5)) (q (w 0x1f9413a81890e7d 0x1c3c0b2846b026a 0x88c0f2800f059a 0x4f607a8102826b) (w 0x15942f384570431 0x1f9403b85c306aa 0xd843f3416b8fce 0xa4421a828d031a)))) (q (q (q (w 0xc420b7c2e100ee 0xd5c20589f90326 0x242438786070e7e 0x90c08187db03ca) (w 0x181c08181f68327 0x90c0c9850d0672 0x5be3f3816f00ee 0x7d43ed82d701f9)) (q (w 0x6c413281710caa 0x1cb4171807a81fb 0xa44034874301fa 0x1f7c0b7878502d6) (w 0x3f60f9814080f7 0x40c40c81350fb5 0x1bec07e872d04ca 0x5bc3c287e700f6))) (q (q (w 0x1f7c03b816b0baa 0x12fa03bc0690e86 0x4ec23285a907b2 0x90c03b802f0016) (w 0x4d60f4856480f7 0x1ec1cb890901d9 0x1f9c03b84430486 0x1ec2c9821080f7)) (q (w 0x2224505407b80ee 0xc2c52140ed941a 0xe7401289508277 0x73401782b909de) (w 0x8141d38472804b 0xbc15c84ef03ce 0x943d982d5039a 0x119c3ed402580ee))))) (q (q (q (q (w 0x8845274141854e 0x12e419181bb0ce6 0x1cb413483170fce 0x1a43a18547004a) (w 0x1b220b5c07b0fc6 0xa9c02783d1021a 0xa4421a82810aee 0xc2c1fe859f0f66)) (q (w 0x1e14193876f0276 0x1dc2a3810302d6 0x1cb4034874304d2 0x13e03d87e3004a) (w 0x1f94086c93f15d5 0x85a027c077009e 0x17a4473873f08b2 0x13c03b802f127e))) (q (q (w 0x3b616980ec809f 0xb5c06285b309b1 0xa4409e86fb0fce 0x165a0b5c4510f66) (w 0x56435582e904fe 0x1ecc153816b0e2a 0x13c3f2854708a2 0x1d0c012872d04d2)) (q (w 0xbc03d87e300d2 0xbc0a0402580ee 0x76413485970aee 0x1dc03487430642) (w 0x1cfa027c07b0fc6 0x1f6c1b9897b0782 0xbc3f382910283 0x13c3f28097054e)))) (q (q (q (w 0x1cfa027c0770e2a 0x24fc2f28275021a 0x14ec2a384010fca 0x1d0c03b8025009e) (w 0x13e03d87e300d2 0x13bc1f183bb0281 0x7340c1802f054e 0x1f9c03b804f0e5a)) (q (w 0x6bc0f68060809f 0xb5c14882811296 0x1ecc0a287db00ee 0x24fc092404f809e) (w 0x1bc0274061825e 0xc21087da80df 0xa4416b85c10566 0x115437d80c5005e))) (q (q (w 0x167a04bc077009e 0x1e1402e831704fe 0x1d0c2a3802f00de 0x1f9403d87e300d2) (w 0xa9c012804f00c2 0x1be03b80970f66 0x52204bc15f010d 0x22c2cf872d0aee)) (q (w 0xc2c076878500ba 0x62c13e803d0ede 0x1f8c3a185470546 0x4b4052403d8fca) (w 0x1ab433a81490e5a 0x24942ec857707f6 0x1e1402e83170b3e 0x1f943f187430a8e)))))) (q (q (q (q (q (w 0x940278061007a 0x22e034807700f6 0x260439682ab115d 0x1bc04580dd0346) (w 0x940278061007a 0x9603d807700d2 0xf61c980e30365 0xcea027c02508d1)) (q (w 0x1fca030c0bb01c6 0x1a617181e7129a 0x222c56481270d2d 0x1c2422787e710aa) (w 0x28a034c2d500d2 0x152c4b8406f852e 0x30406a83c280ef 0x22e11185a880f7))) (q (q (w 0x1c2051c2230579 0x1f42038c30303c2 0x181206ec18904ea 0x10741b540ed8a26) (w 0x63c0be8086821b 0x24620c8090824b 0x3ac04380270031 0x16f414884bb01ce)) (q (w 0xd62093c435136e 0x49c0c684e505ba 0x41c01183cc825b 0x4b419a82c10b1e) (w 0x340f382dd016a 0x49c0c6808109ca 0x4b614d829d0b7a 0x3ac08380230335)))) (q (q (q (w 0x63416e85bf025a 0x163c05a4023824e 0x62083c3cd06da 0x8e011808d066a) (w 0x72c4a58335020d 0xa441eb8061037a 0xb7409380810046 0x36272800d03ce)) (q (w 0x1340fe84d10869 0x3627282dd001a 0xa4414e829b0a01 0x7fc023804d086a) (w 0xb740f384e5001a 0x1b1414d8378801b 0x13d2011c047009a 0x14c01e4047872e))) (q (q (w 0x45c0a1403d808e 0x79c0cb804780fa 0x16f401b405385ba 0x111201bc053072e) (w 0x13416e81e7008e 0xde01b87f306f2 0x2b7c44180730d89 0xb7403e802306f2)) (q (w 0x39c25d40238fe6 0x1b144418513010e 0x8c2de829b004e 0x1fcc16e81e700fa) (w 0x344502832c804f 0x2d43ac87710aee 0x79c2de82910532 0x1a6433a834c808f))))) (q (q (q (q (w 0xc8c05a8577065a 0x1341898142809b 0x79c03e8047011a 0x1e1c01e87eb05ba) (w 0x340138ac70e8a 0x9c17b87ee804f 0xbf43a24027806e 0x77c2a480230ee2)) (q (w 0x343c382dd0536 0x1d12011c0270fe6 0xbf43ac8717050e 0x287201bc2fb05fe) (w 0x16454a82e707ce 0x18c0e481810482 0x1d1409089df058e 0xde42e7833f03e6))) (q (q (w 0x8c06c86c50532 0xdc3b888d901ce 0xb740068787004e 0x2843f8403d8fe6) (w 0xf418783170eb2 0x9c01180370ee2 0x3600682dd0f0e 0x8e00680eb0975)) (q (w 0x692013c18f021d 0x3ac16e82bf0736 0xb741de8023001a 0x1fc448400d801a) (w 0x39c14880bb0216 0x2ae43d1402385ae 0x1fc1488adf1122 0x8c16b813101ce)))) (q (q (q (w 0xb5c14880928047 0xf607587f2806f 0xf42738279006d 0xb4013403785ae) (w 0x9e1628255010e 0xa8201ec0eb09cd 0x13f412182a5072e 0x13649f8574808f)) (q (w 0x19da029c239101d 0x67443f824d0192 0xa4416b87451296 0x8bc16b8291055e) (w 0x32412640598e72 0x3340d7874480c3 0x1ce4031c29105ae 0x10640f283be80e7))) (q (q (w 0x1ba4229874d0e8a 0x1ce02c874300e6 0x1d0a038c2ad00e1 0x16639c805900c6) (w 0x1ba403984550e81 0x143202cc00100b2 0x7c1ad406382fe 0xd74031835a803f)) (q (w 0xb44e740639462 0x1fe18d860880e7 0x10ca040c5350541 0xd22046c38501aa) (w 0xf341cb81ed0102 0x13c45468383071a 0x106420e841b0006 0x25a040c2910b76)))))))) (q (q (q (q (q (q (q (w 0x90c130409382f2 0x2861258602812f 0xb2205ac34105e5 0x126c33040d18a26) (w 0x11543a9845303ca 0x1d9422787570eb2 0x39e092800e81b3 0x48c42b85470b2d)) (q (w 0xf0c1e583d2820f 0xf0c1e584028217 0x45e181836c821f 0xda2090c44f0e01) (w 0x48e00980090022 0x39a093c49103e1 0x16c15840e78446 0x10436c405b855e))) (q (q (w 0x34432681cf1566 0xb540f38071055a 0xeca020c3730522 0x1c636c83f90036) (w 0x3bc57185ff05a1 0x4b615d82ae81a3 0x4c614885ff0902 0xefc256871d007d)) (q (w 0x1c409882d101e2 0x16ec19980d10db2 0x80c1488267053e 0x1bac38486fd06e6) (w 0xe041d740718002 0x25ec01f80d1880a 0xa4416880f1008a 0x342098c0010dd6)))) (q (q (q (w 0x34602286fd06e6 0x3440a0c97b007d 0x91c19981310a26 0x1bf41b982030522) (w 0x1c400086eb0e12 0xfc096882a80e3 0x80c148851301a2 0xdcc00086eb0e12)) (q (w 0x23408140d18dfa 0x16ec068860903ca 0xdcc03882a10b6a 0x437587090dfa) (w 0x34621686fc80e3 0x20c349831f0b35 0x74400d80590a86 0xdcc36c807107f2))) (q (q (w 0x1bbc13783990e02 0x1bf402086e71442 0x34400086eb0e12 0x1c604184fa8037) (w 0x17fc095820d0205 0x502068c3730a26 0x34422e80f1080a 0x43758291075e)) (q (w 0x7b415083330406 0x34638486fd06e6 0x170c2f58b1714ed 0x223427087070a76) (w 0x226a096c70106de 0x25ec05541318602 0x23c04a81310e0e 0x189c09680d100aa))))) (q (q (q (q (w 0x854376826f0d4e 0x16414881c1034e 0x10c153870100e2 0x7b408b82a10aee) (w 0x1b6407986ef06e6 0x1bf402086e7085a 0x15600086eb0e12 0xdec2f58b17026d)) (q (w 0x14ec2a087070b86 0x23e36c81c1022e 0x23c2cb80550d21 0x9bc380807100b2) (w 0xa8437782a70aee 0x45c079804303da 0xdcc148842d0db2 0x1c2437e80410dce))) (q (q (w 0xec2020c0010dd6 0xefc37e4043880a 0x11420283ae80ab 0xe0402a84b1010e) (w 0x16dc2e585cd0012 0x7bc38486fd06e6 0x15602080070036 0x23e0ea82a712ad)) (q (w 0xa440f28b170205 0x437587090dfa 0xcf41da409580aa 0x3c43048045044a) (w 0x7bc1b983c9058a 0x1c00d80550206 0x25410687090082 0xb1430440558dfa)))) (q (q (q (w 0xe0402140958902 0x12b40438009008a 0x4e401980950962 0x1542da85bb0062) (w 0x104003801b03de 0x1e37e870906e6 0x1bd400dc45103c9 0xce37e8709000e)) (q (w 0x2b4a020c0071191 0x16ec2da82530272 0x1161548ab28087 0x15637e80331315) (w 0x1c1c09883010c55 0x1804373810104de 0x15412e8309008a 0x1c042da80ef0576))) (q (q (w 0x28843778041005e 0x1bac37e80330086 0x1bb428983230002 0x16ec2208709067e) (w 0x10fa020c6fd0066 0xcc02086090612 0x1bf438485b50b76 0x1bf4048803a8067)) (q (w 0x10638480070dea 0x173401f81dd0075 0x1702021c6050136 0x10ec07880430bde) (w 0x1bf4020837505a2 0xa4401980070dea 0xc6c19980010dd6 0x74434e40418e12)))))) (q (q (q (q (q (w 0x114402040438db2 0x10a020c0070dea 0xb4c07980590466 0x1c241fe83a30276) (w 0x1c37a85930dfa 0x1bac14883d70dce 0x149a021c7070002 0x148453a83d10712)) (q (w 0x113437d81dd0f2e 0x170c2e5803f0086 0x181c4e886ed0b6e 0xf5c02082310c12) (w 0x1bac14886fd0e12 0x1c37a85930002 0xee58b803a8083 0x1bac14886fd0be6))) (q (q (w 0xcc00386f50002 0x1c0f540438e12 0x8ec4bb81a6808b 0x226c26d86a307ea) (w 0x5240e787010552 0xc0419182d503ce 0xcfc37683350dde 0x11437d8b170bf6)) (q (w 0x1bac37e82910066 0x26a02ac7090002 0x1b9c137820f03ba 0x25ec27f803f00aa) (w 0x1bec00284190dca 0xa4437e8043008a 0x144c01980010dd6 0x1c2402083350dde)))) (q (q (q (w 0x1c1c2e1803a8083 0xa4437e87090082 0x1c37a80010dd6 0x74c02c40338066) (w 0x1bd400d80328077 0xce37e8709000e 0x6e384801b0df9 0x6c22881850821)) (q (w 0x25ec01f80330e0a 0x1bf420c829109fe 0x6e38480010dd6 0x1bd4020c2a508cd) (w 0x1c1412186fd0036 0x43a00dc7090066 0x87447180ef011a 0xfd44648419072a))) (q (q (w 0x1c24002801b0606 0x1bf401987050baa 0x262002c0010dd6 0x16d40028043830a) (w 0x1c1437e87090036 0x40c02140058066 0x1c1437e87090b6a 0x16200dc0050066)) (q (w 0x1040f54045907a 0x1c1438482430036 0x1437d86fd0066 0x6e00f82ca800b) (w 0x170c37e84490085 0x157c01f401f8e12 0x170c1528447012e 0x106121860b1212))))) (q (q (q (q (w 0x13fc01f855f024d 0x1bd400f86fb0832 0x1c1c30589090082 0xcc3828243000a) (w 0x1bac38486fd0522 0x26c07640058002 0xffc0da8684803f 0xfe01287568067)) (q (w 0x1c9a020c0d90dd5 0xd9c2194043801a 0x236109805880ab 0x5204ac2ed056d) (w 0xb8c1f6888b10fe 0x21542128094802b 0x113c3f182d51116 0x43b080150e0a))) (q (q (w 0x17b42e280dc802b 0x113c3f140958bce 0x14a417287ee812f 0x259404a85e901ba) (w 0x2563f1880d0202 0x11bc4a58023004d 0x1fbc013c29105ae 0x1c14225844d0f7a)) (q (w 0x16204bc7e3012e 0x74402c4099838e 0x2ae0e080588137 0x162068c56100b1) (w 0x159c02c40d98aa2 0x3b6113821e81bb 0x162077c22703ad 0x89c2b9406b80d6)))) (q (q (q (w 0x43e2ab805881e7 0x16208bc2270ae1 0xdec02c406580ca 0x4b613b8058824f) (w 0x2762098c75100b1 0x27ac02c4137844e 0x4ee16780588273 0x4ca0a0c20100b1)) (q (w 0x89c02e4133844e 0x566127805880bb 0x16207ec22701f9 0xe1c02c415f8512) (w 0x1b6036805882d7 0x9c202cc0e100b1 0x26c08640e18266 0x4ce137858c8137))) (q (q (w 0x5be00880090a05 0x26e093809b0569 0x5ba090c1210fbd 0xc5c05241278026) (w 0x3d42c9823e814b 0x22140ab416f9612 0x5be229816e82f3 0x6da0bec2590249)) (q (w 0x141c1fa417f85ae 0x30606680c101aa 0x113c142800711d5 0x12c05940078896) (w 0x1fcc14880f90832 0x14c00081f90eca 0x5bc40680070fce 0x1a439b80370e12))))))) (q (q (q (q (q (q (w 0xde0c4815e800f 0x2462025c1751231 0x1c00c4053818e 0x660b98918800f) (w 0x2462034c135000d 0x24439740b386be 0x2462048c007116e 0x28405b40c781a6)) (q (w 0x157c0c485af02ba 0x62450e40a1828e 0x82c0f840b784ea 0x2b7407640d38a9e) (w 0x5ac08a804703da 0x153c06985af01fe 0x14dc0fb81470af6 0x51c2bd860109f2))) (q (q (w 0x9d400f40478b86 0x34e2e1814703d2 0x7e2e18147003d 0x4c0048011076d) (w 0x282023c0d3008e 0x6240f1801f0486 0x1c8a00fc5c3008e 0x15f409440478002)) (q (w 0x34e0a887868143 0x10200fc01f000d 0x7bc14540d58002 0x3fe0ee894481db) (w 0x237c08ac1e5000d 0x352094c45301ea 0xf5c293413581ea 0x17bc2f9829507a2)))) (q (q (q (w 0x10bc1ec82cd030a 0x1c09a842901f2 0x4a422980ff03ba 0x3d446f88190832) (w 0x4a6080800681ff 0x1e5c336811505e1 0x237c40c841908a6 0x3e406a414781ea)) (q (w 0x20640a3800701ae 0x35e07f80f511be 0xc403f82c10b81 0x1c0f284410b96) (w 0x46c07a88df0832 0x206406b80ff046e 0x25c284407f88a6 0x13540e288a081af))) (q (q (w 0x146409f806281ff 0x2462031c2d31462 0x299404d413f829a 0x19bc53e409b8862) (w 0x1a0a3c26502e2 0x114c0c2414d830a 0x57e000803f000e 0x226a02cc18b00b1)) (q (w 0x5be427866f0c4e 0x246418c80ad0e5a 0x2b606b80010eae 0x2b457280590261) (w 0xa4c2e783a905e6 0xd2c1d18757000e 0x1662ea8001007e 0x1442cd826f0e59))))) (q (q (q (q (w 0x3c4044812b023e 0xdbc21f85b701b6 0xdcc0f283c9002e 0x1a2417484e309c2) (w 0x1aac22a88191636 0x1643b789950d52 0x57c06b82730746 0xd2c2ea8001007e)) (q (w 0x40200bc7df000e 0x1f94003804f08a6 0x166305804e80a3 0x1bea00bc01700a1) (w 0x1b42344051801a 0x2d200bc0170df6 0x2bc059406d811a 0xfc3f281010206))) (q (q (w 0x19c4000832b0eae 0x1f7c13580070106 0x343964089802e 0x40401f408d8112) (w 0x23437d813d0716 0x23600b87df000e 0x43ab82d500f1 0x23448c80890e5a)) (q (w 0x1c07e805080f3 0x5c044872d00f2 0x1bec02c80fc80a3 0x35c00b8007001a) (w 0x164003407980a2 0xfc04e818480b3 0x51c03b83230eae 0x1cb402c87e5062e)))) (q (q (q (w 0x1c02880d700f2 0x12a200bc0170fbe 0xa0416482cb03da 0x43ab814505ae) (w 0x13c2f980170b72 0x7d4396403f800e 0x6a4356865b0292 0x13bc0ed899500ba)) (q (w 0xdfc145853b01ba 0xfc3d982a70802 0x1cfc3b7802f030a 0x24fc3f285cb0b9a) (w 0x173c02785ef002e 0xb0a01fc0070696 0x1cfc01f83a30942 0x24fc2e585cd009e))) (q (q (w 0x5c01780070696 0x1bec20687da807f 0xb0c3d9800708aa 0xa0427386c8809f) (w 0x10ec40c86fb05ae 0xe5c017806f042e 0x11a400b803f009e 0x10841e78398809f)) (q (w 0x23c01f82170fb6 0x5c017804f0eae 0xfe22580178002 0x822027c3c702a5) (w 0x6e16982910036 0x12028c06d000d 0x7a40034059889e 0x1b6049891880bb)))))) (q (q (q (q (q (w 0x2da019c3770065 0x1be2f485e7021e 0x1e9203cc01f0129 0x5c3c2407b80f6) (w 0x15e0cf8056802f 0x23a03fc45500fd 0xc7403b4089805e 0x23618e822c80ef)) (q (w 0x1a047c269020d 0x172c00340938b9e 0x2762e68006812b 0x1a056c33f000d) (w 0xcd400340af8486 0x2de1998006816b 0x1a06dc347000d 0xd0c00340dd868a))) (q (q (w 0x3ee07d800681e3 0x1a07ec1f7000d 0x180c00341018c0e 0x41e30280068207) (w 0x2462003c601000d 0x31448c411d823a 0x2fe05f8918818b 0x246208fc1871231)) (q (w 0x30c48c40cf819e 0x1ae03589188187 0x2462032c0651231 0x56c48c412b82ee) (w 0x4be09781948263 0x17413d89a10295 0x28c29282cd02aa 0x3640b5413d8446)))) (q (q (q (w 0x51e13d8496828b 0x27a0a4c307000d 0x30c088409f80ca 0x12c21b40498092) (w 0x8dc44340c380a6 0x22e152808a82a7 0x55620c81150881 0x10a0adc0af0a71)) (q (w 0x48c131404383e6 0x57e2da809d012a 0x34a0b9c45b00d1 0xbc10b40d3818a) (w 0x116c0a6806882eb 0x27404a811880d3 0x6060a6800682ef 0x40c10581610209))) (q (q (w 0x21a2082c2f7000e 0x58629282231462 0x4c008836b00a9 0x15611b80cd0012) (w 0x1cbc0c1c115000d 0x14a4296814d020a 0x61608a8660820b 0x7c1f3810501e5)) (q (w 0x440c286c4820b 0x36409180090026 0x8dc1f381050013 0x8dc1f38008820b) (w 0x18c0dd87868013 0x18c40cc87590cde 0x40c08a8323026e 0x53429d846b000e))))) (q (q (q (q (w 0xf9c07985290a5a 0x2419080f3803e 0x1fc2004c1050096 0x1f5429685290306) (w 0x5341f382370012 0x26dc0804009803e 0x454007859d046a 0x1bec3ed80170322)) (q (w 0x240a6807f089a 0x27404a811a8013 0x2bc0c187b4820b 0x5341f38009020a) (w 0x48c08a843e8013 0x441b58a1d020b 0x1534034814f0026 0xeb2004c3e70012))) (q (q (w 0x48c009801106ce 0xf9c2a6851f029e 0x1d62008c0090446 0x584397808d00c6) (w 0x7c3f8800908d6 0x287406c80110fd6 0x5a4025401387ce 0xc8c37e8353069e)) (q (w 0x21407e810101ce 0x3cc3974063829a 0x1ab433a8063028e 0x4c3c383170bbe) (w 0x443f88a1d01b2 0xf9c29d846b003e 0x5cc0048223029a 0x2540824009829a)))) (q (q (q (w 0x240c185b7013a 0x26057814d07ce 0xf6c4fc8113001d 0x16dc04e8095020a) (w 0x1fc408a81830202 0x46057801f029a 0x4fa009c88b0181 0x12c04d40218042)) (q (w 0x12c4714063818e 0x840614069818e 0x21614881348043 0x4a2046c11d05e9) (w 0x142061ca6908a6 0x3c404640518126 0x21fc34d408d8126 0x48416b81590156))) (q (q (w 0x1a6c01e87ea8157 0x56405582b70176 0x1faa055c12105ae 0x2ee06682d7035e) (w 0x1fa06cc2910156 0x1fac073c18506e6 0x36438080ab08a6 0x77c56f81408157)) (q (w 0xa4416a84db0182 0x3740d040998132 0x12408880ef005a 0x5fc0f7802c8093) (w 0x1c0203ec2d700fa 0x2ee14884530176 0x1702060c1150419 0x5dc3f584190062))))))))) (q (q (q (q (q (q (q (w 0x77408c8701010a 0x1faa018c0bb046e 0xc4042c0cd02a2 0xdf40bb80f88063) (w 0x1ee43f58419085e 0x214380803108aa 0x1a6c06481508063 0x344a580e103da)) (q (w 0xb5c14880ab0fd6 0x6a018c0310242 0xa4c028401b816a 0x216049810680a3) (w 0xc601880010eb9 0x8602580530041 0xd42055c0eb02a9 0x1d3a00ec675003a))) (q (q (w 0x1d4a05dc00101a6 0x34e00080c9889a 0x1dac028808d010d 0x194035886f089a) (w 0x11ac354813f132a 0x1ae2a080a90742 0x1ac046c1a905dd 0x1ae01880d3018a)) (q (w 0x3660a181150749 0x35c035839d0002 0x1ae00c80bb084e 0x45404380510ee1) (w 0x1941fd832f01fa 0x1a4c09f89950b36 0x2a41d0846b0d52 0x314046854104de)))) (q (q (q (w 0x2ec00c80d700d6 0x1ed2028c031084e 0x34c062844d02a2 0xb404f808680cb) (w 0x3f4096816b06e2 0x88c15e800f0012 0x64028814d00ca 0xb4226872a805b)) (q (w 0xadc03e830480a3 0x11c06282d70046 0xb601680510032 0x18c028c0ab0285) (w 0xaa016c02d002e 0x6c4132801d0d1a 0x12415b401d862e 0x1c8c06282d70046))) (q (q (w 0x1cac011c03100ee 0xb400e8019089a 0xae01880f50176 0x8201cc6270071) (w 0x7401580170046 0x3d401880bb005a 0x11343df40218032 0xd41f281088047)) (q (w 0x3d4346865b03f6 0x9c3f8402b84de 0xfec2bb80b8805b 0x3e08a800f0306) (w 0x1d8c01ac02d0045 0x4a409885e88093 0x84024806583f2 0x4a40ab40498002))))) (q (q (q (q (w 0x2444031876300d7 0x5a029c04b00a6 0x8400080530092 0x14e03287348093) (w 0x150c0d8802b09c5 0x43b180c50062 0x8400c87911016 0x1fc2015c0650092)) (q (w 0x53400f82f9022a 0x8400c802b0022 0x26a008c02100a6 0x43758019818e) (w 0x7c00c8134803f 0x4402c80170096 0x7e0fc806a8033 0x113c00b80690f0d))) (q (q (w 0x5a010c0010e9e 0x84377402b889e 0x3dc0fd40218022 0x5c43378655014a) (w 0x7613281b1003a 0x1a4488806b0fe1 0x5c0258135018e 0x6400e8005089e)) (q (w 0x6601080110062 0x12c06388e30e5d 0x1b9c00084230e46 0x41a008c0110032) (w 0x4540c182f902fa 0x2f200cc12903f2 0xb5c4a581af03da 0x763c380670522)))) (q (q (q (w 0x113c00b80e70f0d 0x49a00ec01d0dde 0x25406d816b01a2 0x860c08101013a) (w 0x1260a28045024d 0x5c000844d01b1 0x1384122803280a7 0x196c3448aaf0052)) (q (w 0x1ab4354859f0cea 0x177c469816d02ce 0x113413785410266 0xfca014c31908ea) (w 0xb5c0a880eb09ce 0x11343da811501ca 0x294c0b280a28067 0x16c429d800904b6))) (q (q (w 0x88c05782a50116 0x11d401480d70066 0x5c00e80110632 0x1ba019c0530062) (w 0x1fc2031c7f103f2 0x6fc191810303f2 0x1c404185770ce2 0x212031c03100c6)) (q (w 0x19608a8777015a 0x9d408781c309b9 0xdc00c85e7000e 0xc5417f806503f2) (w 0xba40074019822a 0x9641a681250ce6 0x7e400381070646 0x18c08a8019006a)))))) (q (q (q (q (q (w 0x3ac220400784de 0x45405781830b6e 0x1c03c80d70fe2 0x5c00e80110066) (w 0xa4011400780a6 0x25c014802d0062 0x1c094814d0062 0x14c00b801d0022)) (q (w 0x1e00b844f000a 0x1a007c1dd00a9 0x66003822900a2 0x49c0a581dd086d) (w 0x174010402382a6 0x36c04382350092 0x254093402181ba 0xc640b74029813a))) (q (q (w 0x1fba016c031000a 0x114097403381ce 0xa407e81dd02ba 0x1c00881030202) (w 0xcc05780210032 0x1c00c802d000a 0x12010c011003a 0xc401081ab02d2)) (q (w 0x86008801d0032 0x840a680330e09 0x1c00c8011005a 0x3043f84011803a) (w 0x1c0bc801d80fe 0x8600c8011000a 0x1c01081290039 0x1e00c8011000a)))) (q (q (q (w 0x1cac02380270e5d 0x2ac3974011889a 0x460038011002e 0x1b9c211809100fd) (w 0x56a003c0070022 0x10c003401183ce 0x6401586ee8033 0x7606d81628033)) (q (w 0x19c14882d500b5 0x5a00cc019000e 0x34002402180b2 0x360038017089e) (w 0x522004c0090279 0x49412f821b012a 0xfdc2188111001e 0x1c17180cd0a5e))) (q (q (w 0x140068051001a 0xb5400982ea801f 0x1c09d80408027 0x9e007800101ea) (w 0x29a014c135001d 0x19bc53e802b8646 0xb6018826b0072 0x2bc400480a10205)) (q (w 0x10dc48888d700da 0x31c02580a30046 0xe5c0084009829a 0x238c01680150012) (w 0x12c0138029018e 0x3d40068019000e 0xab404c4009801e 0x1512008c13500fe))))) (q (q (q (q (w 0x442a581350056 0x1c004831902d2 0x640078031001a 0x2400987628013) (w 0x7c00680070002 0x2d41ae4007801a 0x2607d819105b6 0x1a006c09305b1)) (q (w 0x4d2004c0050012 0x2400380fb0036 0x1c2258016800f 0x7406e80728013) (w 0x3ac55c81a512e6 0x1d642748752801f 0x1c000801188a2 0x22009c00901be))) (q (q (w 0x2600280130452 0x260048453000d 0xf32009c4530009 0x2200ac0bf019e) (w 0x1d4a00cc0df05b6 0x3a43ab844908ee 0x25cc11985bf0536 0x437580b50eb2)) (q (w 0x4d400480070032 0xa4411580748033 0x6400380050896 0x1e00384530012) (w 0x47c4db8249010d 0x10741c840098256 0x98c58b85c1072e 0x2c057804f02be)))) (q (q (q (w 0x142005c007005e 0x1a008c0410022 0x75400340198ac6 0x8e2a98006803b) (w 0x1a013c4a1000d 0x249c00340299112 0xb60dc80068057 0x1a001c003000d)) (q (w 0xa9c00340318756 0xbe01780068067 0x1a01ac081000d 0x13400340378812) (w 0x10604480068073 0x1a021c139000d 0x3fc003403b8076 0x11e3be8006808b))) (q (q (w 0x45a003c175000d 0x434003807b012a 0xcc02280410076 0x2c03f80370062) (w 0xa4405880050522 0x1d4a005c0010022 0xd4003401188a2 0x30c093403183f2)) (q (w 0xdc0188010806b 0x8c01a40118016 0x2c00280110032 0x640118462800b) (w 0x2c002801e8023 0x32c02340058002 0x13dc01c829d0796 0x7e4002841b08fe))))))) (q (q (q (q (w 0x460fc80108033 0x106458b802b00bd 0x16002802f1542 0x6414880110061) (w 0x7e400281430016 0x2dc07640058016 0x3c0a1400b805e 0xb6c019800b02f6)) (q (w 0x1422687568017 0x354000800b0ea6 0xfc1ce80d88017 0x5c3a780c9000a) (w 0x3540058001000a 0x42c00688ae8003 0x5407d8057005a 0xa41ac801d017e))) (q (q (w 0x2d434e8a0d0036 0x2600282d30012 0x24005c0050041 0x2600080b30002) (w 0x4c07d80590049 0x2e000800b000a 0x22e40f680e30d89 0xa4405a846f0412)) (q (w 0xa44021400d80c2 0xb4157400f85ae 0xb5c43f401190fe 0xf540af84de8027) (w 0xcc01780af004e 0xf441b48262802b 0x5404b808f0aee 0xbc019800f0026)))) (q (q (w 0xa4416b801100c2 0x14006801708ea 0x19b401e87b4801f 0xb5c0078013089a) (w 0x14006801700c2 0x4c01486f2800b 0x2c002806105ae 0xa002c0010012)) (q (w 0x1c16b82af10fe 0x4005829103f2 0xa 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h59 h60 h91 h94 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u64 := (R u60 (R u59 (R u44 Z3058 44) 59) 60)
  have u52 := (R u60 (R u59 (R u44 Z3060 44) 59) 60)
  have u28 := (R u60 (R u59 (R u44 Z3062 44) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369359 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4156,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,Z2048,(R Z3258 u123 123)⟩,⟨(R u71 Z321 71),Z1222,Z2362,Z3689⟩,⟨Z578,Z1504,Z2632,Z3954⟩,⟨Z795,Z1751,Z2839,Z4068⟩⟩,⟨⟨(R u65 Z68 65),(R Z1072 u69 69),(R u121 Z2106 121),(R Z3316 u124 124)⟩,⟨(R u1 Z392 1),(R u121 Z1280 121),Z2381,Z3868⟩,⟨Z631,Z1520,Z2686,Z3980⟩,⟨(R u65 Z845 65),(R u44 Z1833 44),Z2896,Z4089⟩⟩,⟨⟨Z178,(R Z1128 u94 94),(R (R Z2219 u108 108) u123 123),Z3385⟩,⟨Z476,(R u91 Z1379 91),Z2465,Z3909⟩,⟨Z696,Z1594,Z2764,Z4005⟩,⟨Z895,(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4113 u63 63)⟩⟩,⟨⟨Z284,Z1189,(R u101 Z2316 101),Z3564⟩,⟨Z520,Z1432,(R (R (R Z2562 u49 49) u52 52) u58 58),(R Z3937 u63 63)⟩,⟨(R u71 Z751 71),Z1657,Z2795,Z4030⟩,⟨Z947,(R u101 Z1936 101),Z3186,(R Z4135 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4161 u51 51) u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,Z2052,(R Z3263 u123 123)⟩,⟨Z334,Z1226,Z2368,Z3778⟩,⟨(R Z594 u108 108),Z1508,(R Z2641 u123 123),(R Z3959 u63 63)⟩,⟨Z799,Z1755,Z2847,Z4072⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1098,(R u44 Z2128 44),Z3321⟩,⟨(R u65 Z431 65),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2415,Z3876⟩,⟨(R Z647 u69 69),(R u91 Z1580 91),(R u101 Z2729 101),Z3986⟩,⟨Z864,Z1850,Z2906,Z4096⟩⟩,⟨⟨Z182,(R u71 Z1161 71),(R u44 Z2234 44),Z3433⟩,⟨Z480,(R (R u91 Z1389 91) u123 123),(R Z2484 u108 108),Z3919⟩,⟨(R Z702 u94 94),Z1603,Z2770,(R Z4012 u51 51)⟩,⟨Z902,(R u101 Z1895 101),(R u121 Z3138 121),(R Z4117 u43 43)⟩⟩,⟨⟨Z289,Z1195,Z2325,Z3570⟩,⟨Z526,Z1447,Z2586,Z3941⟩,⟨Z770,(R u101 (R u65 Z1698 65) 101),Z2799,Z4052⟩,⟨(R u91 Z954 91),(R u101 Z1940 101),(R (R Z3207 u94 94) u122 122),(R Z4140 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1050,Z2056,Z3298⟩,⟨(R u71 Z362 71),(R u121 (R u91 Z1265 91) 121),Z2372,Z3827⟩,⟨(R Z598 u108 108),Z1512,(R Z2646 u123 123),Z3968⟩,⟨Z803,Z1761,Z2857,Z4077⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1108,(R (R Z2166 u108 108) u122 122),Z3333⟩,⟨Z452,(R (R Z1337 u94 94) u122 122),Z2427,Z3895⟩,⟨Z653,(R u91 Z1584 91),(R u101 Z2738 101),Z3992⟩,⟨Z877,Z1867,Z2910,Z4103⟩⟩,⟨⟨Z186,(R u71 Z1169 71),(R u60 (R u44 Z2240 44) 60),Z3472⟩,⟨Z484,(R (R u91 Z1393 91) u123 123),(R u121 Z2516 121),(R Z3923 u43 43)⟩,⟨(R u71 Z736 71),(R (R Z1632 u28 28) u64 64),Z2783,Z4021⟩,⟨Z907,(R u101 (R Z1904 u69 69) 101),(R u121 Z3149 121),Z4125⟩⟩,⟨⟨(R Z295 u69 69),Z1202,Z2345,Z3616⟩,⟨(R u91 Z538 91),(R Z1494 u94 94),(R Z2592 u122 122),Z3946⟩,⟨Z777,Z1724,Z2803,(R Z4057 u43 43)⟩,⟨Z966,(R u37 (R u7 Z1974 7) 37),Z3240,(R Z4145 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1058,(R u121 Z2093 121),Z3306⟩,⟨(R u71 Z368 71),(R u121 (R u91 Z1274 91) 121),Z2376,Z3832⟩,⟨Z609,Z1516,Z2679,Z3973⟩,⟨Z811,Z1814,(R (R Z2884 u52 52) u64 64),Z4085⟩⟩,⟨⟨Z158,(R Z1123 u94 94),Z2207,Z3353⟩,⟨Z467,(R u91 Z1372 91),(R u44 Z2446 44),Z3900⟩,⟨Z682,Z1589,Z2748,Z3999⟩,⟨Z884,(R u37 Z1873 37),(R u121 Z2941 121),Z4108⟩⟩,⟨⟨Z190,(R u71 Z1175 71),(R u101 Z2307 101),Z3512⟩,⟨Z488,(R u91 Z1425 91),(R u121 Z2529 121),Z3928⟩,⟨(R u71 Z745 71),(R Z1653 u94 94),Z2790,(R Z4026 u43 43)⟩,⟨Z914,(R u101 Z1932 101),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4131 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z1213,Z2356,Z3635⟩,⟨(R Z567 u28 28),(R Z1498 u94 94),Z2624,Z3950⟩,⟨Z788,Z1732,Z2833,(R Z4064 u63 63)⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),Z3251,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4157 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,Z2049,(R Z3259 u123 123)⟩,⟨(R u71 Z327 71),Z1223,Z2365,Z3691⟩,⟨Z584,Z1505,Z2633,(R Z3955 u51 51)⟩,⟨Z796,Z1752,Z2841,Z4069⟩⟩,⟨⟨(R u65 Z69 65),(R Z1073 u69 69),(R u121 Z2109 121),Z3317⟩,⟨(R u65 Z415 65),Z1288,Z2409,Z3873⟩,⟨Z632,Z1553,Z2689,Z3981⟩,⟨(R u65 Z847 65),Z1845,Z2899,Z4090⟩⟩,⟨⟨Z179,(R u7 Z1146 7),(R (R Z2220 u108 108) u123 123),Z3386⟩,⟨Z477,(R u91 Z1381 91),Z2477,Z3910⟩,⟨(R Z699 u94 94),Z1595,Z2766,Z4008⟩,⟨Z897,(R u101 Z1890 101),(R u121 Z3132 121),Z4114⟩⟩,⟨⟨Z285,Z1191,(R u101 Z2317 101),Z3566⟩,⟨(R u91 Z522 91),Z1434,(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z3938 u63 63)⟩,⟨Z754,(R Z1658 u94 94),Z2796,Z4032⟩,⟨(R u91 Z948 91),(R u101 Z1937 101),Z3187,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2053,Z3292⟩,⟨(R u7 Z339 7),Z1227,Z2369,Z3780⟩,⟨(R Z595 u108 108),Z1509,(R Z2642 u123 123),Z3964⟩,⟨Z800,Z1756,Z2850,Z4073⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1102,(R u44 Z2130 44),Z3322⟩,⟨Z436,(R (R Z1314 u28 28) u58 58),Z2418,Z3877⟩,⟨(R Z650 u69 69),Z1581,(R u101 Z2732 101),Z3987⟩,⟨Z866,Z1854,Z2907,Z4100⟩⟩,⟨⟨Z183,(R u71 Z1163 71),(R u60 (R u44 Z2235 44) 60),Z3456⟩,⟨Z481,(R (R u91 Z1390 91) u123 123),Z2485,Z3920⟩,⟨(R Z703 u94 94),Z1606,Z2771,Z4015⟩,⟨Z904,(R u101 Z1898 101),(R u121 Z3142 121),Z4118⟩⟩,⟨⟨Z290,Z1197,Z2329,Z3589⟩,⟨(R u91 Z529 91),(R (R Z1469 u25 25) u61 61),(R Z2588 u122 122),Z3942⟩,⟨Z771,(R u101 (R u65 Z1703 65) 101),Z2800,Z4053⟩,⟨Z956,(R u101 Z1941 101),(R (R Z3209 u94 94) u122 122),(R Z4141 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1051,Z2057,Z3299⟩,⟨(R u71 Z365 71),(R u121 Z1268 121),Z2373,Z3828⟩,⟨Z599,Z1513,Z2674,Z3969⟩,⟨Z804,Z1763,Z2859,(R Z4078 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1112,(R (R Z2167 u108 108) u122 122),Z3335⟩,⟨Z456,(R Z1338 u122 122),Z2430,Z3896⟩,⟨Z675,(R u91 Z1585 91),(R u101 Z2740 101),(R Z3994 u51 51)⟩,⟨Z878,(R Z1868 u108 108),Z2911,Z4105⟩⟩,⟨⟨Z187,(R u71 Z1171 71),(R u60 (R u44 Z2242 44) 60),Z3501⟩,⟨Z485,(R u91 Z1421 91),(R u121 Z2519 121),(R Z3924 u43 43)⟩,⟨(R u71 Z739 71),Z1639,Z2784,Z4022⟩,⟨Z908,(R u37 Z1906 37),(R u121 Z3150 121),Z4128⟩⟩,⟨⟨(R Z296 u69 69),Z1209,Z2346,Z3617⟩,⟨Z541,(R Z1495 u94 94),(R Z2593 u122 122),Z3947⟩,⟨Z780,Z1726,Z2804,Z4058⟩,⟨Z970,(R u101 (R u71 Z1988 71) 101),Z3241,(R (R Z4146 u43 43) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1060,(R u121 Z2096 121),Z3310⟩,⟨(R u71 Z369 71),(R u121 (R u91 Z1276 91) 121),Z2378,Z3854⟩,⟨Z626,Z1517,Z2680,(R Z3975 u51 51)⟩,⟨(R u1 Z817 1),Z1817,(R (R Z2885 u52 52) u64 64),Z4086⟩⟩,⟨⟨Z160,(R Z1124 u94 94),Z2211,Z3380⟩,⟨Z469,(R u91 Z1373 91),(R u44 Z2453 44),Z3902⟩,⟨Z685,(R u91 Z1590 91),Z2753,Z4001⟩,⟨Z891,(R u37 Z1879 37),(R u121 Z2942 121),(R Z4109 u51 51)⟩⟩,⟨⟨Z261,Z1182,(R u101 Z2310 101),Z3515⟩,⟨Z490,(R u91 Z1426 91),(R u121 Z2532 121),(R Z3930 u51 51)⟩,⟨(R u71 Z746 71),(R Z1654 u94 94),Z2791,Z4027⟩,⟨Z917,(R u101 Z1933 101),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4132 u43 43)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1215,Z2358,Z3641⟩,⟨Z573,Z1501,Z2626,Z3951⟩,⟨Z790,Z1734,Z2834,Z4065⟩,⟨(R (R Z996 u28 28) u52 52),Z2011,Z3252,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4158 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,Z2050,(R Z3260 u123 123)⟩,⟨(R u71 Z330 71),Z1224,Z2366,Z3696⟩,⟨Z586,Z1506,Z2636,Z3956⟩,⟨Z797,Z1753,Z2843,Z4070⟩⟩,⟨⟨(R u65 Z70 65),(R Z1075 u69 69),Z2112,Z3318⟩,⟨(R u65 Z418 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2411,Z3874⟩,⟨Z635,Z1555,Z2692,Z3983⟩,⟨(R u65 Z849 65),Z1847,Z2903,Z4092⟩⟩,⟨⟨Z180,(R u7 Z1149 7),(R (R Z2221 u108 108) u123 123),Z3390⟩,⟨Z478,(R u91 Z1384 91),(R Z2482 u108 108),Z3914⟩,⟨Z700,(R u91 Z1597 91),Z2767,(R Z4009 u43 43)⟩,⟨Z899,(R u101 Z1891 101),(R u121 Z3136 121),Z4115⟩⟩,⟨⟨Z287,Z1193,(R u101 Z2320 101),Z3568⟩,⟨Z523,Z1437,(R (R Z2564 u49 49) u52 52),Z3939⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),Z2797,(R Z4033 u63 63)⟩,⟨Z950,(R u101 Z1938 101),(R Z3205 u122 122),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4164 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2054,Z3293⟩,⟨(R u7 Z343 7),Z1228,Z2370,Z3783⟩,⟨(R Z596 u108 108),Z1510,(R Z2644 u123 123),Z3965⟩,⟨Z801,Z1758,Z2855,(R Z4074 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1103,Z2150,Z3328⟩,⟨Z440,Z1322,Z2420,Z3879⟩,⟨(R Z651 u69 69),Z1582,(R u101 Z2734 101),Z3990⟩,⟨Z873,(R Z1865 u108 108),Z2908,(R Z4101 u63 63)⟩⟩,⟨⟨Z184,(R u71 Z1165 71),(R u60 (R u44 Z2237 44) 60),Z3458⟩,⟨Z482,(R (R u91 Z1391 91) u123 123),(R Z2486 u108 108),Z3921⟩,⟨(R Z704 u94 94),(R (R Z1628 u28 28) u64 64),Z2780,(R Z4016 u63 63)⟩,⟨Z905,(R u101 Z1899 101),(R u121 Z3143 121),Z4120⟩⟩,⟨⟨Z291,Z1199,Z2339,Z3613⟩,⟨(R u91 Z531 91),(R (R Z1470 u25 25) u61 61),(R Z2589 u122 122),Z3944⟩,⟨Z772,(R u101 (R u65 Z1704 65) 101),Z2801,Z4055⟩,⟨(R u91 Z958 91),Z1957,(R (R Z3210 u94 94) u122 122),(R (R Z4142 u43 43) u51 51)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1054,Z2058,Z3300⟩,⟨(R u71 Z366 71),(R u121 Z1270 121),Z2374,Z3829⟩,⟨Z602,Z1514,Z2676,Z3971⟩,⟨Z805,Z1799,(R (R Z2880 u52 52) u64 64),Z4080⟩⟩,⟨⟨Z141,Z1115,(R Z2168 u122 122),Z3337⟩,⟨Z459,(R (R Z1339 u94 94) u122 122),Z2432,Z3897⟩,⟨Z678,(R u91 Z1586 91),(R u101 Z2742 101),Z3997⟩,⟨Z879,(R Z1869 u108 108),(R u121 Z2939 121),(R Z4106 u43 43)⟩⟩,⟨⟨Z188,(R u71 Z1172 71),(R u60 (R u44 Z2243 44) 60),Z3509⟩,⟨Z486,(R u91 Z1422 91),(R u121 Z2523 121),Z3925⟩,⟨(R u71 Z740 71),Z1649,Z2786,Z4023⟩,⟨Z910,(R u37 Z1911 37),Z3158,Z4129⟩⟩,⟨⟨(R u7 Z306 7),Z1210,Z2348,Z3619⟩,⟨Z546,(R Z1496 u94 94),Z2621,Z3948⟩,⟨Z785,Z1728,Z2805,(R Z4060 u51 51)⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 (R u71 Z1997 71) 101),Z3245,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1067,(R u121 Z2100 121),(R Z3311 u124 124)⟩,⟨(R u71 Z370 71),(R u121 (R u91 Z1277 91) 121),Z2379,Z3861⟩,⟨Z628,Z1518,Z2683,Z3978⟩,⟨(R u65 Z840 65),Z1818,Z2888,(R Z4087 u43 43)⟩⟩,⟨⟨Z161,(R Z1126 u94 94),Z2214,Z3382⟩,⟨Z470,(R u91 Z1375 91),Z2463,Z3904⟩,⟨Z687,(R u91 Z1591 91),Z2755,Z4002⟩,⟨Z892,(R u37 Z1880 37),(R u121 Z2943 121),Z4110⟩⟩,⟨⟨Z264,Z1183,(R u101 Z2311 101),Z3530⟩,⟨Z491,(R u91 Z1428 91),Z2541,Z3932⟩,⟨(R u71 Z748 71),(R Z1655 u94 94),Z2792,Z4028⟩,⟨(R (R Z943 u27 27) u51 51),(R u101 Z1934 101),(R (R Z3183 u58 58) u61 61),Z4133⟩⟩,⟨⟨(R u71 Z319 71),Z1217,Z2359,Z3663⟩,⟨Z574,Z1502,Z2627,(R Z3952 u43 43)⟩,⟨Z791,Z1749,Z2836,Z4066⟩,⟨Z1012,Z2028,Z3253,(R Z4152 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4160 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1021,Z2051,(R Z3262 u123 123)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1225,Z2367,Z3776⟩,⟨Z593,Z1507,Z2639,Z3958⟩,⟨Z798,Z1754,Z2845,(R Z4071 u43 43)⟩⟩,⟨⟨(R u65 Z71 65),Z1076,Z2117,Z3319⟩,⟨(R u65 Z424 65),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2414,Z3875⟩,⟨Z644,Z1556,(R Z2699 u124 124),Z3984⟩,⟨Z859,Z1848,Z2905,(R Z4094 u51 51)⟩⟩,⟨⟨Z181,(R u71 Z1158 71),(R Z2222 u123 123),Z3412⟩,⟨Z479,(R u91 Z1388 91),(R Z2483 u108 108),Z3916⟩,⟨(R Z701 u94 94),(R u91 Z1598 91),Z2768,Z4010⟩,⟨Z901,(R u101 Z1892 101),(R u121 Z3137 121),(R Z4116 u43 43)⟩⟩,⟨⟨Z288,Z1194,(R u101 Z2322 101),Z3569⟩,⟨(R u91 Z525 91),(R Z1446 u124 124),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3940⟩,⟨Z761,(R u101 (R u65 Z1692 65) 101),Z2798,Z4050⟩,⟨(R u91 Z952 91),(R u101 Z1939 101),(R (R Z3206 u94 94) u122 122),(R Z4139 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4167 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z2055,Z3294⟩,⟨(R u71 Z361 71),Z1233,Z2371,Z3823⟩,⟨(R Z597 u108 108),Z1511,(R Z2645 u123 123),Z3966⟩,⟨Z802,Z1760,Z2856,Z4075⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1105,(R (R Z2164 u108 108) u122 122),Z3331⟩,⟨Z446,(R (R Z1336 u94 94) u122 122),Z2424,Z3881⟩,⟨Z652,Z1583,(R u101 Z2736 101),(R Z3991 u43 43)⟩,⟨Z875,(R Z1866 u108 108),Z2909,(R Z4102 u63 63)⟩⟩,⟨⟨Z185,(R u71 Z1167 71),(R u60 (R u44 Z2239 44) 60),Z3469⟩,⟨Z483,(R (R u91 Z1392 91) u123 123),(R Z2487 u108 108),Z3922⟩,⟨(R u7 Z713 7),(R (R Z1629 u28 28) u64 64),Z2781,Z4019⟩,⟨Z906,(R u101 Z1901 101),(R u121 Z3144 121),Z4124⟩⟩,⟨⟨Z293,Z1200,Z2341,Z3615⟩,⟨(R u91 Z535 91),Z1489,(R Z2591 u122 122),Z3945⟩,⟨Z774,Z1712,Z2802,Z4056⟩,⟨(R u91 Z961 91),(R u37 (R u7 Z1962 7) 37),Z3239,(R Z4143 u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1056,Z2060,Z3304⟩,⟨(R u71 Z367 71),(R u121 Z1271 121),Z2375,Z3830⟩,⟨Z605,Z1515,Z2677,(R Z3972 u43 43)⟩,⟨Z809,Z1813,(R (R Z2881 u52 52) u64 64),Z4083⟩⟩,⟨⟨Z155,Z1121,(R (R Z2169 u108 108) u122 122),Z3339⟩,⟨Z462,(R (R Z1340 u94 94) u122 122),Z2435,Z3899⟩,⟨Z679,Z1588,(R u101 Z2745 101),(R Z3998 u63 63)⟩,⟨Z882,(R Z1870 u108 108),(R u121 Z2940 121),Z4107⟩⟩,⟨⟨Z189,(R u71 Z1174 71),(R u101 Z2304 101),Z3510⟩,⟨Z487,(R u91 Z1423 91),(R u121 Z2525 121),Z3926⟩,⟨(R u71 Z742 71),Z1650,Z2788,Z4025⟩,⟨Z913,(R u37 Z1915 37),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4130 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z1212,Z2349,Z3620⟩,⟨(R u44 Z564 44),(R Z1497 u94 94),Z2623,Z3949⟩,⟨Z787,Z1729,Z2806,Z4063⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 (R u71 Z1999 71) 101),Z3247,(R Z4148 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1070 u69 69),(R u121 Z2102 121),(R Z3312 u124 124)⟩,⟨Z386,(R u121 Z1279 121),Z2380,Z3866⟩,⟨Z629,Z1519,Z2685,(R Z3979 u63 63)⟩,⟨(R u65 Z843 65),(R u44 Z1829 44),Z2892,(R Z4088 u43 43)⟩⟩,⟨⟨Z163,(R Z1127 u94 94),(R (R Z2217 u108 108) u123 123),Z3384⟩,⟨Z472,(R u91 Z1378 91),Z2464,Z3908⟩,⟨Z689,(R u91 Z1592 91),Z2758,Z4004⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z4112⟩⟩,⟨⟨(R Z270 u5 5),Z1187,(R u101 Z2313 101),Z3534⟩,⟨Z493,Z1431,Z2560,Z3936⟩,⟨(R u71 Z749 71),(R Z1656 u94 94),Z2793,(R Z4029 u51 51)⟩,⟨(R u91 Z945 91),(R u101 Z1935 101),(R (R Z3184 u58 58) u64 64),Z4134⟩⟩,⟨⟨(R u71 Z320 71),Z1220,Z2361,Z3665⟩,⟨Z575,Z1503,Z2630,Z3953⟩,⟨Z794,Z1750,Z2837,Z4067⟩,⟨Z1017,Z2033,Z3257,(R Z4153 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
