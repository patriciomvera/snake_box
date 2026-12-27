import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2031751) (lf 286739) (lf 286739)) (lf 88859811084653856798556166) (lf 15906513101) (lf 69826572574767)) (node (node (lf 1695919) (lf 12214460470) (lf 1695919) (lf 1695919)) (lf 62125695688749) (lf 9076770979996205891734) (lf 16846250171)) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (lf 1116998272785121432) (lf 9298167940976811344076) (lf 3473689)) (node (lf 53328528793629) (lf 1581247) (lf 62129454227529) (lf 3424599))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 11342749833) (lf 1712209) (lf 13577312605488510992432)) (node (node (lf 10403111059) (lf 1695936) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 119311441764505) (lf 210015244501054)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 1843297) (lf 3457321)) (node (lf 8265006124671490523280) (lf 97926681115943859833552900) (lf 128108474212521) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 125355600674856) (lf 22541666164741) (lf 22541666164741)) (lf 129205167022243) (lf 14295916691) (lf 1126035161941164210)) (node (node (lf 117108257235091) (lf 16107044931) (lf 117108257235091) (lf 117108257235091)) (lf 12148056213) (lf 14967087323) (lf 16712081633)) (node (lf 85837127663781805736280084) (lf 106115557138605) (lf 15504007331) (lf 3506487)) (node (lf 24741763391493) (lf 98531217785703672605851654) (lf 9224444023324234498218) (lf 3449251))) (node (node (node (lf 42334217707533) (lf 13087703092) (lf 42334217707533) (lf 42334217707533)) (lf 8707709976289488486564) (lf 121510330671253) (lf 9372063017957162926262)) (node (node (lf 30238247673875) (lf 14362001487) (lf 30238247673875) (lf 30238247673875)) (lf 16711688375) (lf 53332555767837) (lf 3482023)) (node (lf 6375596059) (lf 69823216705583) (lf 1612345848116068390) (lf 3375433)) (node (lf 125905692565637) (lf 8560262142083443769540) (lf 132507057823949) (lf 10201653272)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 15906611405) (lf 110621361578709332567638062)) (node (node (lf 9731940489) (lf 16644489270) (lf 9731940489) (lf 9731940489)) (lf 62125695639569) (lf 53332287348821) (lf 1711436585126035516)) (node (node (lf 10330573015638421454868) (lf 16644751446) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1414164371814563866) (lf 53332690034775) (lf 3277083)) (node (lf 53328528744465) (lf 12953460897) (lf 13282160193960349040712) (lf 3391835))) (node (node (node (lf 11074183301) (lf 12886179868) (lf 11074183301) (lf 11074183301)) (lf 32438747504683) (lf 62128917192777) (lf 16175194349)) (node (node (lf 1220629) (lf 15302393956) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 136904298930389) (lf 17114833089)) (node (node (lf 120407060603027) (lf 139654083887216) (lf 120407060603027) (lf 120407060603027)) (lf 11658900734477227950108) (lf 12986944728738600517664) (lf 3375405)) (node (lf 11476967587) (lf 117111478853765) (lf 9150666052579047833768) (lf 3211631))) (node (node (node (lf 40133852274697) (lf 139649252048936) (lf 40133852274697) (lf 40133852274697)) (lf 26941055131685) (lf 8043744303020015894674) (lf 827477)) (node (node (lf 99516339658901) (lf 16912449603) (lf 99516339658901) (lf 99516339658901)) (lf 34638307581975) (lf 14967070931) (lf 1144052860462170336)) (node (lf 121506572230805) (lf 139101174472877) (lf 130307497681061) (lf 3440955)) (node (lf 29140078338053) (lf 8486430125394151096454) (lf 68727060930661) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 116560312827956) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 990909030104334484) (lf 16712130777)) (node (node (lf 47832446984211) (lf 15436734566) (lf 47832446984211) (lf 47832446984211)) (lf 12953493673) (lf 68725718491165) (lf 3244303)) (node (lf 86441664369572614550798358) (lf 11732696719070832476190) (lf 9076870068535266394310) (lf 3539273)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 139104127590573) (lf 12483354682)))) (node (node (node (node (lf 1335443) (lf 10201194520) (lf 1335443) (lf 1335443)) (lf 57727649128487) (lf 663631) (lf 140203773485287)) (node (node (lf 14026940553) (lf 13087752250) (lf 14026940553) (lf 14026940553)) (lf 106114751766697) (lf 48934106505241) (lf 139105067180221)) (node (node (lf 88520954929301) (lf 16644833376) (lf 88520954929301) (lf 88520954929301)) (lf 9224227824150620029082) (lf 69825498701855) (lf 3522847)) (node (lf 88521223381137) (lf 565315) (lf 128108608659625) (lf 3408225))) (node (node (node (lf 188423) (lf 138548935098396) (lf 188423) (lf 188423)) (lf 96218878664867) (lf 101553901283135817486237712) (lf 2023635)) (node (node (lf 29139004465171) (lf 16913006716) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 136903762026649) (lf 17114734785)) (node (lf 981886983952621714) (lf 106115557187741) (lf 15101321437) (lf 3424565)) (node (lf 15235113123) (lf 125907840311429) (lf 7449960491) (lf 3375473))) (node (node (node (lf 110512261243017) (lf 125355869110316) (lf 110512261243017) (lf 110512261243017)) (lf 90673421238059478307651620) (lf 121510599237843) (lf 16712130791)) (node (node (lf 99516339626117) (lf 116561655005256) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036613654) (lf 16846119067) (lf 3227907)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 1062977070778040516) (lf 3244349)) (node (lf 99517413499043) (lf 99135164195684672269221896) (lf 62129722466349) (lf 3539325))) (node (node (node (lf 112711552966797) (lf 126455917625396) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 1540282755513507862) (lf 16712016089)) (node (node (lf 118209782210711) (lf 2031823) (lf 118209782210711) (lf 118209782210711)) (lf 16711590041) (lf 139103053766813) (lf 3375377)) (node (lf 14966595743) (lf 140200686117051) (lf 9076870068535266164902) (lf 3260747)) (node (lf 1368103) (lf 1794243) (lf 9298240007368016167084) (lf 13422362631)))) (node (node (node (node (lf 1089541) (lf 125354526933016) (lf 1089541) (lf 1089541)) (lf 10920940888539839889416) (lf 1712335) (lf 1974385)) (node (node (lf 10134659219) (lf 1572931) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 53332287234073) (lf 1139548160517701820)) (node (node (lf 7969714099905612644488) (lf 16644866148) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064504365) (lf 123710025195679) (lf 3227943)) (node (lf 106113677861009) (lf 1728707) (lf 132506789388489) (lf 3514795))) (node (node (node (lf 1237127) (lf 12886278184) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 8265082710607389065360) (lf 2056371)) (node (node (lf 29138736029701) (lf 14228676692) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995733) (lf 9150593986187708924056) (lf 16980582593)) (node (lf 33537319477269) (lf 139100906021045) (lf 15504023779) (lf 3359031)) (node (lf 29139809902627) (lf 8412670172895966150788) (lf 15906726059) (lf 3482023))) (node (node (node (lf 7379454317793297612932) (lf 100067638165556) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318390292621) (lf 117112149942421) (lf 17114783959)) (node (node (lf 6641530511650192507012) (lf 138551887888456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953510069) (lf 68725987057755) (lf 3326211)) (node (lf 8117414157133615890572) (lf 1564735) (lf 1062977070777794724) (lf 3547567)) (node (lf 125906229469349) (lf 99135754527527676485861384) (lf 139104127639781) (lf 3441023))) (node (node (node (lf 9961593105864873607174) (lf 139650057355316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 119311441649815) (lf 16980598971)) (node (node (lf 7896026205551489900678) (lf 117661971955796) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16711491737) (lf 139103053717709) (lf 3211543)) (node (lf 12819095703) (lf 140200551866543) (lf 57731273498665) (lf 3178833)) (node (lf 56628003282983) (lf 7315529805) (lf 1957999) (lf 14362402902))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 14832738501) (lf 69826438324327)) (node (node (lf 927837191354318982) (lf 13893025846) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055115281) (lf 9076798002144061472918) (lf 16846119099)) (node (node (lf 18143619768329) (lf 139652204838996) (lf 18143619768329) (lf 18143619768329)) (lf 1531963) (lf 8265136760400524181660) (lf 3490073)) (node (lf 53328528793625) (lf 12953575585) (lf 62129454227497) (lf 3473751))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (lf 15637749925) (lf 53331750395977) (lf 13577312605488510795824)) (node (node (lf 12013723795) (lf 14228652116) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 136904298930391) (lf 1720444884026638398)) (node (node (lf 10404368998033204142098) (lf 139653412798566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661785629) (lf 53332689952801) (lf 3506473)) (node (lf 1335331) (lf 117111747322053) (lf 136905372803273) (lf 3506535))) (node (node (node (lf 40133852209157) (lf 131952670539816) (lf 40133852209157) (lf 40133852209157)) (lf 1053937981860438178) (lf 14698602707) (lf 1024101)) (node (node (lf 99516339626131) (lf 16107724912) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 14832853203) (lf 16712081601)) (node (lf 85837127663781805736230924) (lf 106115557138589) (lf 15772442787) (lf 3522871)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 1941613) (lf 3219847))) (node (node (node (lf 24740957888517) (lf 109963242962996) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488486540) (lf 990910679573217476) (lf 2040055)) (node (node (lf 47830433718291) (lf 14362992726) (lf 47830433718291) (lf 47830433718291)) (lf 12282306713) (lf 68725987057741) (lf 3547567)) (node (lf 4228112407) (lf 69823216705567) (lf 13208364209916567142438) (lf 3424585)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 132507057823917) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 12886147096) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 14832738445) (lf 132507192090855)) (node (node (lf 10805715085) (lf 138550679928886) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 48934106603545) (lf 16980599021)) (node (node (lf 10330573011789929414664) (lf 138552827412566) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 138001528610971) (lf 69825498701915) (lf 3375389)) (node (lf 106113677910173) (lf 1581233) (lf 132506789404901) (lf 3490139))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 32438613270563) (lf 53331750363153) (lf 8892402629997261095088)) (node (node (lf 15944596496403) (lf 15436611686) (lf 15944596496403) (lf 15944596496403)) (lf 12550824099) (lf 123709622493337) (lf 17114800369)) (node (node (lf 120409073885339) (lf 16913465468) (lf 120409073885339) (lf 120409073885339)) (lf 11658900734476825231388) (lf 12986944728738600452128) (lf 3522861)) (node (lf 12013838499) (lf 125907571875973) (lf 9150666052578913616040) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 98967589650476) (lf 40134926016521) (lf 40134926016521)) (lf 59926672416805) (lf 1744981) (lf 827445)) (node (node (lf 117108525703317) (lf 17047249022) (lf 117108525703317) (lf 117108525703317)) (lf 170428463505446) (lf 16846151899) (lf 1144052859925168320)) (node (lf 121506572230797) (lf 139101174472861) (lf 130307766132933) (lf 3506491)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 62129722662957) (lf 3441021))) (node (node (node (lf 95117487743109) (lf 117659824472116) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 990910679573102740) (lf 16712016089)) (node (node (lf 84023517438318590189256710) (lf 16107044943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953493657) (lf 123709890978005) (lf 3260687)) (node (lf 10805829787) (lf 106115691405495) (lf 9076870068535266394278) (lf 3162443)) (node (lf 8412526037914533249156) (lf 1679555) (lf 130307497500845) (lf 1572871)))) (node (node (node (node (lf 1597587) (lf 13892780056) (lf 1597587) (lf 1597587)) (lf 57727112241161) (lf 647239) (lf 131407411994799)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (lf 97318390276241) (lf 53332287332425) (lf 16980484317)) (node (node (lf 10268876937) (lf 138553498501216) (lf 10268876937) (lf 10268876937)) (lf 9224227824150619963546) (lf 69825364451415) (lf 3391779)) (node (lf 106113677893785) (lf 581699) (lf 136904835915977) (lf 3440993))) (node (node (node (lf 319495) (lf 139648446742556) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 123709085556937) (lf 2023603)) (node (node (lf 15944596496389) (lf 17047224446) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136010772) (lf 123709622395033) (lf 17114603713)) (node (lf 1286173) (lf 139101174472891) (lf 15101321377) (lf 3473717)) (node (lf 8338730055520019054755) (lf 125908377182341) (lf 16040960235) (lf 3408241))) (node (node (node (lf 6198790635083801870468) (lf 16644407340) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 90673421184014633310388236) (lf 119311307530437) (lf 16712130775)) (node (node (lf 117108525670533) (lf 125357748158536) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036613654) (lf 9224371956933029675162) (lf 3252619)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 1062977070778040484) (lf 3277117)) (node (lf 125905692565667) (lf 99135754491495030974873608) (lf 68726792233005) (lf 3359103))) (node (node (node (lf 918820095555379332) (lf 131953475846196) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 1540279456911376406) (lf 17114833147)) (node (node (lf 6715326495144419672198) (lf 16912449615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953395353) (lf 123709890928845) (lf 3408145)) (node (lf 10671579287) (lf 105015911309487) (lf 9076870067985174806694) (lf 3293515)) (node (lf 30239321546787) (lf 1925315) (lf 8855504637150434525356) (lf 13422878792)))) (node (node (node (node (lf 2483101701) (lf 131951596797976) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929608) (lf 1695943) (lf 62129856946257)) (node (node (lf 10403094675) (lf 1597632) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 123709622509781) (lf 2089087)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 140202833862871) (lf 3375401)) (node (lf 123708011454609) (lf 1859779) (lf 132506789388457) (lf 3539297))) (node (node (node (lf 1368199) (lf 109962437656616) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 8855446076609906966672) (lf 1859795)) (node (node (lf 46730922074117) (lf 14362894422) (lf 46730922074117) (lf 46730922074117)) (lf 99517816152213) (lf 1794139) (lf 16980517089)) (node (lf 51129505521685) (lf 103916399599773) (lf 15772459235) (lf 3408183)) (node (lf 29140078338083) (lf 1630279) (lf 16846282987) (lf 3506545))) (node (node (node (lf 1155085) (lf 102266661453876) (lf 1155085) (lf 1155085)) (lf 130303739125901) (lf 121510599237829) (lf 16577781975)) (node (node (lf 7822122132367603810436) (lf 139651399532616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711606453) (lf 53332555816989) (lf 3350935)) (node (lf 4228128799) (lf 34638576148527) (lf 1892455) (lf 3227973)) (node (lf 125905424130181) (lf 119310502125765) (lf 130307900350637) (lf 3473791))) (node (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 9076798002144061571270) (lf 17114816747)) (node (node (lf 7896026205551422750854) (lf 125358553464916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 864791196094234776) (lf 121510330736797) (lf 3375385)) (node (lf 14966579351) (lf 140200551866527) (lf 62129454243913) (lf 3375445)) (node (lf 56628540153895) (lf 100344827939109294114897932) (lf 69826572574827) (lf 15033491552))))) (node (node (node (node (node (lf 1106053) (lf 16912539772) (lf 1106053) (lf 1106053)) (lf 127004935774371) (lf 15906480325) (lf 69826438291503)) (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 9076798001593970114710) (lf 9372081034554964132026)) (node (node (lf 48929945346057) (lf 126458199326806) (lf 48929945346057) (lf 48929945346057)) (lf 1414164371881812010) (lf 9298167940976811278492) (lf 3522841)) (node (lf 53328528777241) (lf 1581245) (lf 57731139051561) (lf 3490135))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 14161240211) (lf 14362869846) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 136903762043081) (lf 17114833145)) (node (node (lf 102815008792731) (lf 16644964464) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 53332555735073) (lf 3522857)) (node (lf 1306066984232058915) (lf 125907840344261) (lf 136904835670185) (lf 3539303))) (node (node (node (lf 40134925950981) (lf 16644374568) (lf 40134925950981) (lf 40134925950981)) (lf 1053944578930204834) (lf 14430134419) (lf 1024085)) (node (node (lf 117108525670547) (lf 2031683) (lf 117108525670547) (lf 117108525670547)) (lf 846776247694688404) (lf 16846135515) (lf 16711950529)) (node (lf 88521223397525) (lf 139101174472885) (lf 8634112179769926238370) (lf 3359035)) (node (lf 29139809902597) (lf 127008023060679) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 42334217674757) (lf 12080242740) (lf 42334217674757) (lf 42334217674757)) (lf 8707709974640019669132) (lf 990910679573217428) (lf 136905775456473)) (node (node (lf 30238650343447) (lf 15033172047) (lf 30238650343447) (lf 30238650343447)) (lf 16711606441) (lf 53332555702301) (lf 3383707)) (node (lf 6375596055) (lf 69823216672815) (lf 131407277777095) (lf 3457353)) (node (lf 6641602578041397330052) (lf 8560262142083443769480) (lf 132507057627309) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 15906480269) (lf 140203907735783)) (node (node (lf 11879456909) (lf 139650191573046) (lf 11879456909) (lf 11879456909)) (lf 106114751783085) (lf 53332287348809) (lf 16980599005)) (node (node (lf 10330573015638421454856) (lf 139652339056726) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 7010609527555859234970) (lf 69825498701911) (lf 3391773)) (node (lf 106113677910169) (lf 1581217) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 13221798021) (lf 13892812828) (lf 13221798021) (lf 13221798021)) (lf 58827831877675) (lf 62127843385361) (lf 2056439)) (node (node (lf 29138736029715) (lf 16107700336) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 136903762026697) (lf 17114800353)) (node (node (lf 120409073868947) (lf 17047683198) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187765) (lf 12986944728738332016672) (lf 3375413)) (node (lf 15235063971) (lf 125908377247941) (lf 1925227) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 100067101294636) (lf 40134926082057) (lf 40134926082057)) (lf 59926403915789) (lf 51132995510293) (lf 696373)) (node (node (lf 117108257235077) (lf 13422420040) (lf 117108257235077) (lf 117108257235077)) (lf 170428463505430) (lf 14967070875) (lf 3187075)) (node (lf 88521223348365) (lf 103915996946589) (lf 130307766132901) (lf 3522875)) (node (lf 95119098552483) (lf 1646665) (lf 68727060930637) (lf 3473789))) (node (node (node (lf 95118293082253) (lf 123157382692916) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 1761367) (lf 2040041)) (node (node (lf 118207768879251) (lf 16107823216) (lf 118207768879251) (lf 118207768879251)) (lf 16711688373) (lf 139103053766869) (lf 3293455)) (node (lf 10805829783) (lf 106115691405487) (lf 8781695141208057757862) (lf 3195211)) (node (lf 8412526040113556504708) (lf 1794253) (lf 139104127393965) (lf 1572999)))) (node (node (node (node (lf 1597603) (lf 116558433779736) (lf 1597603) (lf 1597603)) (lf 57727112224777) (lf 778319) (lf 9372026984762365821102)) (node (node (lf 7674638256168252833928) (lf 16644522042) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 53332287332377) (lf 16980484285)) (node (node (lf 14563877013) (lf 139653010145376) (lf 14563877013) (lf 14563877013)) (lf 9224218816401005428890) (lf 69825364418591) (lf 3522851)) (node (lf 106113677893777) (lf 1614019) (lf 136904835915945) (lf 3473761))) (node (node (node (lf 581639) (lf 94569274638376) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 132506252353737) (lf 2056419)) (node (node (lf 29139004497941) (lf 13422362691) (lf 29139004497941) (lf 29139004497941)) (lf 12148170917) (lf 136903761928345) (lf 16980582641)) (node (lf 18143888236565) (lf 103916399665325) (lf 15101305041) (lf 3506485)) (node (lf 1351717) (lf 7822338331541218279556) (lf 15906726115) (lf 3441009))) (node (node (node (lf 7379382255801213173892) (lf 138550008840236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307602444) (lf 121510330785989) (lf 16712130743)) (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 12819292311) (lf 1810525) (lf 3285391)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 1044961022799544484) (lf 3277119)) (node (lf 125906229436579) (lf 99135754527523827993837576) (lf 132507057873125) (lf 3383707))) (node (node (node (lf 918828891648401540) (lf 16644472884) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 12617996333166656798742) (lf 16980599019)) (node (node (lf 7895918115861830975622) (lf 17046683727) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711688361) (lf 139103322218709) (lf 3457297)) (node (lf 12819095707) (lf 105015911309471) (lf 1908841) (lf 3342667)) (node (lf 56627600613411) (lf 1925339) (lf 9298240007368015970476) (lf 1695879)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16644243480) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331913224) (lf 1827023) (lf 62129856946225)) (node (node (lf 12013707411) (lf 13423345736) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 119311441764553) (lf 210015244632158)) (node (node (lf 32437673631771) (lf 139653278580836) (lf 32437673631771) (lf 32437673631771)) (lf 33539064438813) (lf 140202699612375) (lf 3408169)) (node (lf 8265006124671624773784) (lf 1613893) (lf 136904835899593) (lf 3359079))) (node (node (node (lf 1630343) (lf 11274936360) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 14430150867) (lf 1859763)) (node (node (lf 46732801155093) (lf 15033172035) (lf 46732801155093) (lf 46732801155093)) (lf 12685058213) (lf 6376087579) (lf 16980517057)) (node (lf 33537319477261) (lf 139100906021037) (lf 15369789603) (lf 3424567)) (node (lf 55528894275619) (lf 56630687899719) (lf 16040943787) (lf 3539313))) (node (node (node (lf 24740152582149) (lf 12886376500) (lf 24740152582149) (lf 24740152582149)) (lf 130303739076749) (lf 121510599237781) (lf 16577781943)) (node (node (lf 7822230218758660702340) (lf 14227767375) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953510057) (lf 53332555767885) (lf 3424517)) (node (lf 6375612447) (lf 34638576148511) (lf 1612349146718330950) (lf 3227975)) (node (lf 99517413499013) (lf 128107668906181) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 1433745) (lf 12886392886) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 8191327264458147414166) (lf 17114816731)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 1116992775226982552) (lf 139103053717661) (lf 3408153)) (node (lf 8191210140627843104918) (lf 9371810785588483047582) (lf 62129454243881) (lf 3359063)) (node (lf 56628540137507) (lf 14027432133) (lf 69826572574823) (lf 16107233392))))) (node (node (node (node (node (lf 1204357) (lf 17046757502) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 13758931085) (lf 110620845065368920025317422)) (node (node (lf 82209907429036952849055752) (lf 131953610063926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672337) (lf 1777753) (lf 2072701)) (node (node (lf 84628054144109948558278664) (lf 131955757547606) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1414164371881811994) (lf 1826911) (lf 3244315)) (node (lf 53328528777233) (lf 12953559201) (lf 62129453998121) (lf 3539287))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 53331750395921) (lf 13577312604388730732592)) (node (node (lf 7748434236364146507923) (lf 15033958496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388643) (lf 123709622493385) (lf 17114833137)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 68723570745373) (lf 12986944728738600517712) (lf 3309867)) (node (lf 11208532131) (lf 125908377215173) (lf 8855486620552901755048) (lf 3228009))) (node (node (node (lf 22541666230281) (lf 138549740404776) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 14698569875) (lf 1024053)) (node (node (lf 117110136283283) (lf 2031811) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 14832853147) (lf 16175079617)) (node (lf 86322065875085) (lf 106115557073053) (lf 1876069) (lf 3391803)) (node (lf 55528894308389) (lf 7896134315035445444742) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 13893009460) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488437388) (lf 972894631594852500) (lf 16712130793)) (node (node (lf 47832447000599) (lf 15302516836) (lf 47832447000599) (lf 47832447000599)) (lf 16711606425) (lf 68725987057693) (lf 3211535)) (node (lf 6375858207) (lf 69823216672799) (lf 135805324288167) (lf 3490121)) (node (lf 8412526040113757855906) (lf 8560262142083443753096) (lf 139104127590605) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 109961363914776) (lf 1335431) (lf 1335431)) (lf 57727112241189) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 11879456905) (lf 12886425658) (lf 11879456905) (lf 11879456905)) (lf 132503030849709) (lf 53332287348761) (lf 139105067180253)) (node (node (lf 10330573015638421438472) (lf 131956428636256) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 9224227824150620029098) (lf 53332690001951) (lf 3440927)) (node (lf 123708011454623) (lf 12953460897) (lf 128108608659657) (lf 3375457))) (node (node (node (lf 73735) (lf 16644276252) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 62128917192721) (lf 2023651)) (node (node (lf 46730922074131) (lf 2031808) (lf 46730922074131) (lf 46730922074131)) (lf 6863008549520194945170) (lf 119311307448473) (lf 17114800321)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187757) (lf 12986944727638820388896) (lf 3391797)) (node (lf 11476983971) (lf 117111747289221) (lf 7449976939) (lf 3342703))) (node (node (node (lf 110512261177481) (lf 12886310956) (lf 110512261177481) (lf 110512261177481)) (lf 90671650296583557193433100) (lf 12544200349672429617172) (lf 17114800375)) (node (node (lf 117110136316053) (lf 13893173320) (lf 117110136316053) (lf 117110136316053)) (lf 170427993604118) (lf 14698569883) (lf 3195139)) (node (lf 121506572181645) (lf 139100905971885) (lf 130307497435301) (lf 3195197)) (node (lf 125905424130211) (lf 99135754527527676485877828) (lf 68727060930605) (lf 3506557))) (node (node (node (lf 95118293049477) (lf 125356405981236) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 1540282755513507910) (lf 2040025)) (node (node (lf 118209782145171) (lf 2031695) (lf 118209782145171) (lf 118209782145171)) (lf 16711590057) (lf 121510733455517) (lf 3326223)) (node (lf 12819112095) (lf 106115691405471) (lf 9076843046387410583718) (lf 3244363)) (node (lf 8412526040113757855876) (lf 1925325) (lf 9298240007368016167116) (lf 1597575)))) (node (node (node (node (lf 873787397950718084) (lf 117657945423896) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929636) (lf 909391) (lf 9372026984762097385646)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 48933972287513) (lf 16980353213)) (node (node (lf 14563942553) (lf 131956697071716) (lf 14563942553) (lf 14563942553)) (lf 1548349) (lf 123710025195735) (lf 3211559)) (node (lf 123708011454621) (lf 1630403) (lf 136905372803301) (lf 3490145))) (node (node (node (lf 1122439) (lf 98967321215016) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 8855446076609906966728) (lf 2056403)) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 9150593986187843141784) (lf 16980582625)) (node (lf 15944730714125) (lf 103916399665309) (lf 8302034753247350751392) (lf 3522869)) (node (lf 24741763391523) (lf 8412634141899923931268) (lf 16846266603) (lf 3457393))) (node (node (node (lf 7379454313395251101828) (lf 139649520484396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318390292645) (lf 121510330785941) (lf 17114783975)) (node (node (lf 117110136283269) (lf 16644636744) (lf 117110136283269) (lf 117110136283269)) (lf 9076653868811560468630) (lf 53332555817045) (lf 3293443)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 1062975421309026468) (lf 3350935)) (node (lf 125905692598437) (lf 99135754527527676485877768) (lf 132507057873069) (lf 3408255))) (node (node (node (lf 918828892453707908) (lf 138550545711156) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 119311441748167) (lf 16980599003)) (node (node (lf 7896026202252887867526) (lf 17047347326) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16711688345) (lf 123709890928797) (lf 3490065)) (node (lf 14966579355) (lf 140200551866551) (lf 62129454243941) (lf 3440973)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 9298240007367613317292) (lf 14228185172)))) (node (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 11342766245) (lf 1958095) (lf 13577312605488510992464)) (node (node (lf 14161191059) (lf 1572943) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 136903762043093) (lf 210015244632126)) (node (node (lf 32437539397651) (lf 16644882534) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860077) (lf 9371954918371161129118) (lf 3424553)) (node (lf 8265006124671624741008) (lf 46734412128261) (lf 136904835899561) (lf 3424615))) (node (node (node (lf 1122313) (lf 13892911144) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 14698586323) (lf 1728691)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 12685058197) (lf 1558297154291458074) (lf 16980385985)) (node (lf 51131384569877) (lf 139100906021021) (lf 15772475619) (lf 3473719)) (node (lf 29140078370853) (lf 98530627489893313900199942) (lf 15772442795) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 12080144436) (lf 24740957921293) (lf 24740957921293)) (lf 6936768500368374268044) (lf 119311307415701) (lf 16577650871)) (node (node (lf 1237015) (lf 14228774996) (lf 1237015) (lf 1237015)) (lf 12953510041) (lf 68725987057749) (lf 3449251)) (node (lf 2080595991) (lf 69823216705591) (lf 1612349146718330918) (lf 3342663)) (node (lf 125906229502117) (lf 128107668971721) (lf 139104396091621) (lf 3539327))) (node (node (node (lf 1433759) (lf 109963377180726) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 9076798002144061571222) (lf 17114816699)) (node (node (lf 18143619768341) (lf 16644735060) (lf 18143619768341) (lf 18143619768341)) (lf 1116998272919339160) (lf 139103053652125) (lf 3424537)) (node (lf 1318945) (lf 12953575585) (lf 57731273269289) (lf 3408215)) (node (lf 56628540203047) (lf 14832771277) (lf 62129856897071) (lf 2031623))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18261ca89ea834312940d04607854226ba100c033040110ee20b8608886310442184419882e181a1d0c39107410f0e01a83c2878300d41e043bf806a0efa189c41906250ed61cb899e80af0e541da4037806e015a029c03700a5015601b80548873106421c4437883210ea105c419086d03d601c80f481f700e407d40f3807203ca07cc03901f100ee01d820a8a3f107428f4449873211221dbc395076d185620f86148c2f107c30b4545873615121e5c39707950f1e1cb83c687930e5c1e440f7807203da02cc03700b128ee1398a3a93d305244f449d1883a27424b5c03912d5296e2fe855e93ab196c1e285688df3039c23846eb8dd601e2075c0eb0006275437c4a598c5e155a4cbc11b02a9081e103827a8d9f1b3c00147d583f608623a6c7590e991d163ea87448533024c4cb428f85320a3c0414a57846e0c3a3d4c681061d1c1e11c81b28da3048c00186d10e0d1db61f486070eda1f0c3d4496d8a0e11ea000c123000208ba3d5c4090816098a28ac68104760c3a289c5150a2625fa3aac65b12d9120e0fd85fd0ac511f623e863109050da61b4875500f11bae3d586ea86270ffc21d430d862618e41864851838e214252ac4c5098e0c42529c359061d2946076847e949f17e434f4a4d8986130423d4a4b88060ffc1f041cb839606fc4204a49854a0cc41884a478852189a522c03f0431290e29c8568948316642a84a3f81be11fa51ec0df0a0e11fa51dc5bd048528e60e6823704bd28de036819102b11d6e3df875a946b039c0854a338ad222aa518c0e102151e06073818508e214a436fc6df0f011dd63ba83e8945f0a7c19a82c4945b170c34c4a2b89fa1192514c43d093a1192513c4670c7e0b12512c7930a5d288e07280e11279265628384848e4326543904a2181ce0b3250fc57f077a158250ec295051a020a504c1850a5d1bfe37f87c10f26280624c8a088f9f126450047038f9e1c0a382c7c10dfd1b8e37187048dcf1b9c03c472f8e5e043a50dc2f51165045631b8463022a11a249bc17702611b9637280e7126d286603882648dc31b843904a1785da24b250ac6350cda154a38fc7c10e3d284e0ef82c49423101c2ab4a0f8b16154a506c0b71401282e17688b2941310a4297476f8ede0fa2503c673140b24b435c88b2940306145004a03892e2806026810e93ff16442a949fd8bce154a4fdc3ad0aad1dc60e0821c8dab0fa436a877093f301c413349f783ee0d6c16549f58f321c0a4f9c3ab0aa927c62c3842907ad27be29c865b078a163c2b741a18ca2164c0d049ed83f60b2a4f5c459076927960fd857f04311df627689e483df1f543be41e783ce00240f749e98136131c09747558dd61eac3aa49e7875a118a4f2c43f08d1278e29c83a70b1e15524f0c1db076615524efc517088611ea4eec43f08c51f4e3e987d50e59276e2ea89d98a7615423b5c0cd08cd1b36366876b07d1275e2fe850d0d4527563e186ce93a716cc30a827904e60c3a0d0c3c5134a18ec2b7419d833a01ec0d049d182ee133428f49cf86be0b32426c84d010604941ba8310909b08cc42649cd874e15424e5c5fd0c3d272631a8698938f0f14242487b8a7a154a426c373061d0dee43d831910990de61bc837b01051b2633c867f0d91271645485df1159270e1af88b2938308dc18a49bf819626f627e843d08c926661b6899893771434350428b8516020a4dcc4af019604624c1c63b08c91e764c1879c936f08dc13049b58c9a191c48049b390ea193447f49a7934e21a4324886e936314e42a849af869e26b60e882c49357077c4d4c5e90aa51c363e4870c87cb264c1f183e5074a10ea4d3c64b0c9a23ea4d2c3c50cb612024cfc6510ca60f2a1dcc99f0771268e316831093430e9c2aa4203839a0a2c1018224933f0f941f183a30875267600b899b872a0e5c1f1407384be0984206807293330dbc04147cf8f321f3a4cbc26d02de020a4cac6e10e65264e20c841b07c90ff621f846487730f941f183fd07711b7e36f8792931b18ec29e898d08cd26460638890931f0e942ab48b99172005a25ac4b5095e23fa4c6c0c1002d224622080a68fd322443f480169317167c46b498990ba21dc35c8874930f25cc3c7498592861c6a4c1c7d50f6126061af86a08e731ce43ea86fa92ff01e41f486e70f861db24bec3f50a09114e31d84530aa925ee27b84648f2f1e643cb47c78f8e1f243c8496792ce2364323886311ae0bb444e4979887a12023d9c9490f6525de310869d12eb25cc3d8479f8f821e7a3a1c6e30e8525ce3ea87d292e31e7c3e087d892df19e4320496d8a7216442b5496b82e6028407949698a1a14a24b3c95f11ad259627e869892c71f6439ec7c10e79258646c895f8d7222724aec7d912b71f043c04959887e19024abc1fb0abd1cde371873692ab10f423d472f8e5e1f2437e495381aa0b12377c75f0db701e436d86ee92a301b4041494f89ce14a24a5c597129525362f181df0aa5252e2f1855292931f243e34947888e19024a2c7d50f39250e3ea87389283001c00881e8927f050c0a08063023e047449ec00300f21b3c3e186e68da7000c368c6d30da124ee00183e90da21efc3b747318dbe1cc249cc12b062924de39c82cc926b1f2439743f387e6005a499c0e7091e11ca272c42509ca14ba284c4db0a1214a2498c3a708c5) (ReplayFast.packedGroup 6 0x21e1c4950a420614227432b8d72021e32688a28003021c000424d8d72025e35288b28003000404b41a1802a004c005877682470054009800b0f09025e35c870d0d4a1ad445187eb1132227c42788ad092a22cc1428a6d012e0cac51089ed139e0b2c45288ab01be03840f881f30342227402685870852048c1e186e10e221bb410e824d0c4d0f0e21484950f2a1c043ed852f14061a7c26b84dd017617ec49d432b8e7e1d0439e86f713ea1e5c3ec844d0d421a7c44e85070a1a17e42fe88a5113622ac25283c50b26288a04bca6d050a227c44c87eb0306062436d8097144227b44e782cb117a229445b88ab01be040c0f881c1034222742c389f1043a05863928768812f0a1444f88990e7e1cf438887d90d421a7c285850d0a4617e42fe85fb114a226c45587750ba2189c2ba85870b06227445483c5148500064c48001010f1ae435289c28003091c1a786b911461ae438686a50d6a226444f8495116622b419580010ea629b444f88990fd620a404b8a2113da273c16588a51156037c0f881a1113a013421481230512058450180a902a6056408d805b060e1d1c04341618df61c043a286ed060e016c4cb4123809a273c0728495117a22dc05d8a64812f125439d87410e7a1b543a389f50fb21c2418386a102c212f404b400194da227c3f581850306062437580790db61c24393875f000228844f689cf059622941e188ab01be038408181f1034222744f887610e8a25cc18386a1097a048a000c73b0e7a1d1c3ec8307060a1a8434f84bd0b620002195c6b90d4a22cc35a88ad14da1c3424a889f11321fac537875106561d4e4cd80b7120a1384415803f0082011c45e89430e7a29243ec85930d3e17f4455475194da125444f88990fd61d443a987590daa28844f689cf059622941e188ab01be03840f881f30da6068402080bb113a29960878a6513e11b563a0873d0f2e1f64350869f0a22142c2fd86eb0daa10bc26e852e94df06140c1818906561d3c3734a6d83ee1804535c2cb12c61a7a534c6b91015299e06880c30f11299637b8700812f048c04b80e102112986212897e8007000c393822e944715a431d847a889b125402685870852280c1ec844d0a5d241635c86a511661c342708487133612945304493830a138424a8905092523964f68985042d22f61af8a23139d1d9e00a80130ecd113e05b810f0212010402388bd09c214bc22784110722288a45ec8bd11ca288a531c04d093227c2506c1f714192986452850d0f01297e176886a927f005400987888e1b1ae435b88a682871bec37e89430e1a0b2c406814303e6017c49f4a5d845224f2415c9eb1056039c4524a498ef61e3c227852f073a10841f34a25808e01044a18a2385962034506c1f313a520ae1af89eb021e037c37d894313da0b2c41588aa93d7042c39c89ce93471d0438a8472933f282c43c499b816e1ae435b86b5113a229c45684e1030a1f3c482c4290e0a2892465c2850c4d231e313871f8e3e1ed2461c8ad05da21ca45fc1f3036e086245dc2ed114d22e644e82ed10c522de20986ef0785226e3288653120921862c68539109b15542a9840500ad1ba602f842b0dd120ae0f881a0901b07dc16540fb82e6028407d47fd867601b412f47fb8c6e11923fcc2370f52005228ac2ad0a2a004a3fbc47d08fe196c1e447f58a7619023f9c2ad05560fc23f7c12b0d06267a3f1c7c90f56098c3f0c40708d11f26204840508d11f0e34185d706210dd6092837506191efe15283770cfe0c3a146c32f051a0a543df47c18c66268a3dfc999010604941864571898e1a0c2b887b985560c523dbc63708cd1e9e31f84688ae31a0c1f885d7055a0c522b6c56d0c5e15c22ebc12d07e10f961ca846883d7098c12f85d70bc6005400581ea87730f941dc47a18676213200bc7fd002d1e363fd878c8f171f843c5478990021e223c2c7ed0f091dde3f387768f331fdc45c47738ff21dca3b3c7e30ecd1d9640387648eaf1fcc3ab4609805618221fbc7f507ed0e5e01e8396876b106c1da43cb88360f2a1e3c41b078d0f2620d83c88787104c1e143c188260f021dfc413077d0f0e1c983c287830e4c1e043bf87260efa1fbc7ef07ed005600a83f68017002c1fb401380260fda00bc8c3002d1e3645f80168f17203400b4789918e005a3c2c89b002d1dde43080168ee722ec00b47679056005a3b2c8cb002d1d5e45b801687e30fc400b4397872e005a1ccc399002d0fae1f58016872b0e5400b439b8736005a36cc7570db10fa63c683e880f31e3403c40038f1a000a3aec7bf0f4d1c663df87188eb31efc3ae46cf8f861b3a3a7c7c30e9d06963ac81a482d31d640b447258eb21c92395c7590e5500763e0801c8ec71f043b146f58f921bd2379c7c90de51d1e3e48746897f1e6425f46e98f321ba238ac7990f091c4e3cc87668ddb1ee437647118f721eda387c7b90f411bde3dc8764897f1e2c25f46f58f1212fa1fdc77707f50fa63b983e8834b1c540d246f38e2606920b4c71102d11bc63878168810f1bcc04346ed8dea021a374c6f7010d1b76378808680f31bb403c46d78dd201e200ec6dd0039000e36b80028db31b64001493f863a24fa1dcc99b0771274e0188a22909b0a94426476d882e1db2249c493141926be20f89d2931b0e6c4c646f989161be24cfc36b1491)) (q (ReplayFast.packedGroup 6 0x2bb6382810c95d705ec0794ae9836a1552573c0e709220ef4572c4730f0e1d0c16747e985420a8c3f44ae38e862882570c6a1130e14a256fc43d093e194c54a8979159a05ec2328add8982147a376c6ed0d3d02ee05780bb0d9d050e313814307b128963718725144a043256dc0610bfa1bb2535c56f0ad207c42fc8a6a95b325cc53f4ad789aa119256ac42107c1253e0c2894e92e325c42b1455d8aee17f42ae4ad38aee296a568c2a70cba082416b4acf885214b2566c48108f605ec565c09901e52b2638a8470958f135c55ccab90aa12b162f481d709ad2b0e21e8462958314fc3204abf89da119255ec3a90ed529862178a60957702d43e74ab9805a015a55bc4290b0e189255ac5cb0c412ace3ce855c956315743d1871508dd1ce6167873902151c8639085b0955f1c942d84aad876600a42ac4aab8dc61f3a554c57d03f617f41678a890abd2a9e29e81d513412a960c28108953b100c2ac47958dda29fa37bc6f70f29225e1a2888e912b225454e885b0c8e225c35c888e9547074c0f083f2954314e42b74a9d953a225254fc0df0a0e1fda54ec2ed111d2a6e31f8464953311a42a78698952f12bc2334a958ca6127c4aa4a578556295a549c2ad024e0c42548c7970f451bbe17a88b083f3157c2ae81f90ddd2a3e4fa8797021228f429446ef8dde0efa546c16d01e52a2e0fd89ed0ac62a26387873e8f6f1edc20187fa80830104059810e950f0a9c1548394950b0e9c2aa8a838c76119a413c343104d25d64ba861e95031ecc31047058e0a1e4a53fc50d0d3929f6328856f0ad229ee13b803a94f31c543a04a7781de11144d24a75869a030c1624a7385460a843c44a7186be29be4dd8963144129a6431859310e129961af835d93da258c030435b86ba0d6c36b4a4985461902520c53912991e6606880c30f3124fe072893e944b0b2410d4a2386be1a7a501c18301ca04324fcc5fb0d3d272620884150a4d271e29c858f0aa5266e0db86d30ee301043b841b7836e07cc10b49978a7a0e6a4bbc53d0aad25761e68056927f0d7416649058cea19dc091403186ce0d94373402f806200bc08648bd868a0d4441442ff858a0a7417f489b87320e6c32047178d9e1c5a1fdc65b0b1e0fea446c5e90d3105760ad815d0d41180620b84150d390d8e288836286c30d84300869e90a327242ab475f8002211c3af88449057077c2f48a150d311d7e35c88388c730b844454001800218e43af89b28fb71c44399477b8bfa1a723bcc6bd115d0d8e1b186a08ecf0e94520475f91120b644574753874a163c2a847518afa17f44bb47098236141c269429b80fe01ec14d46ed92ea1882375c6750bb21a6231cc0010c72221417088a28c73193431c46dd85c221fa091c8a102451b6600587668dab193c32a888c8d9b06fc42840f181e21202218c4310d9a1de231cc0010c721b54170885c8dab0b6c31cc85905da21f20d0c5e70bb2219c0d0456183de1bea078c0f10a3e11ea26ec285109d135e29c858d0aa512f6008800901b510962b4856f04ee18521fdc3c50a7227bc2b482770c2a00ec2d981a70aa50f0e1a5815887831a744ae846e873f0b8440540618bfa1a7a000c00100c22402184c6d70eb20f0210ac1fb0af215820a1c7630f6904060f8821880c3193449588b105da2622000c001111e1ae444a401d8b2615aa000c001115e00741af86a912590176005893e803b23fc32688ff103a22bc35f8911092a1aa449686bd124a23bc3ff88c510ea0d1425e828500ba20bc00e85c30b9617142e88699123218dc3168061128625cc51089ed139e0b2c3508909123e037c0f8850713de12e423f40618df61d840808047031210bc03086dd0152016c0ac410194da23bc3ff88c500ca1a843ef8743144227b44e782cb117a242448f80e503e2010445b89ef13e2235a032c50b0a2225fa030c0470312043a02ec495063a02dc0c284e10786050c0848a25021d00761428a6d092a23bc3ff88c5042a250c4b989cf05961a8434f80e103e6142c2fd801d015202ec07f810102b222f436c805b085e1dd437684dd0f2a14ba00ec9cf01c2125402e88bd0382007202ec285008e0624217810f0e021bb4030805d127500764e780e5117a1b6c0208775084a1374032839f003a0fea10ac28514da23bc3ff88c5042a02a405780bb02b2054c02d811b0c721cec3a38309045608b436c86d309ad18e64e788bd01fe040421786dc89af1cfc39e87d90d42142c28887750dae109402381890dd908563d886fb050a29b424a88ef118a135c0e081b7089a062445e89d30e7a27ac3ec82150d42148c31344d78e3629b424a86491232135c3ef8743144227b41658909123e07c44f788d70b6301342c3821c89af1ec438d86fb11de2314350869f0a1a17e42fe8909123e14e426b8217043a189c0f980410a46113226bc65b0aea161c2b483c511ad12f64578875068a1aa449686bd124a1afc48888ef0ffe231442984bd0d3218dc31684d7105e124c46b83c3128625cc51089ed139e1a84484891f01be141c4e343c389c2061453684950df61dec3c783c309ca14a4297873d0a161f6434f85fb0a2210bc4bf44d7868a1a6433b86750c7223c41c584d7058207740ac8071127d135e47882c513f2005453344bd90a617a4227c649123111360878109008e274a000ca690656) (q (ReplayFast.packedGroup 6 0xcec17d837f133201b413181eb04160252595c00f0012270419d867909fa1a64581c5ed0bba0052105c401041519a63188669028d07ae13185e503d528660e88b02922f17ac00a4147846e003c00489c106760aac3db8a75002a1fe42a187b90d0205d432086550c9e245c4a881471432098c0e885dd1635052e439806110e1051e0a5814708c92546136895096372c6c43b8af78c96246a50cc23706760aac007827504be2546146837c8293118c0a48466922f0e9c50c47b7846e003c00489c106760aac3db891703a614f413a8a19075a00542ed87b904ca05d44a84a198a7a074c231855709f6176c00a49178f6e08dc007800913820cec3e3891708c613ec0a487b90029245e11b833b0556003c00483b7080a100c2038a1904c606b414c826d051a055418581750c821954327837c8f6f08dc007800913820cec52b87f9061a19e43db84fb00e2049406a8463080a098c50e8aee91a7245c2c1858711a5245e48b858511a92bbe42e8ac78c8e22c253ac3a309f6118a530c8b30d5a229a528c15302ae022c03a497d86be0b2a0b8c3ef12f900de28f807b02e200dc08c4a1b86a617a433b869893830cec09586830fe62702507c4ad1261282e1d987a6933f09043dc499383aa0b123d6c189008e043203cc0790f590db6340823f86da08fc187493d8d8622223dcc6810f71248e2ea85528f531a0c0958310832b16e43d44069832a01a40ac491d85da222248ac44514a10716026810c837307140dc86d2921f18ec2a8490d95061542481c9cd074e12bc54148b7808e22da46dc651158d1f0e00687c28bef106c20f856c8be317c41f785f6916f10bc57743d78afe0f5a3c0c4950f0110462088a608dd300cc49e4513882a144a032c41500c90ee64c983b881e3197c0784187830e1ba23fcc2ab0ff121262c78af690570d3c41547c38d061f0a410c539141d201e1518a748ea714e43a947678bc21d9a3f4c035116d1e6632f8b2a8ecb1b0448746d581aa1e6202ec8f100b9199e14f87e8876b00f41da43cb807a0f2a1e4c03d0791071e327899f0c9e071c326890287af27940b083d68ccb2cfc48a41e78c5e21320e3c64f03ce24743b281c70c9e194c486865112461b5431880d705de19a4178884908ce20841d48a0a83cf071c3278653121a194449186d50c620ecc0f381db005221245a8846683cf071c1d9864f0ca6243432889230daa18c43178b410aaa236c2cf86651092119c0668b4c838f193c329890d0ca2248c36a8631038e286c42481e7100e2474333887916a22d0446d8b491042032c23284fd125f191c4974b418c5e16744d046678c9e201c48e81e714362124329890d0ca2248c36a862f0cce0bc44d08b4e94172d2446d48078c9e2d043b241e78c9e079c5058806943f08ec18a4807923a1d96325887883cf079c327865112461b5450d8849038e194c486863103a61d940628b5108ce0e9c46d8b49168a20820f3c64f1436212440383b50ca6243432889230daa079c5a2882116922d4446d859d074e0f841f189358122014a0f3ca1b1682079a42bc3a708cd20ce073848f1549071e50d86d50c9e2d0443c88331696194c4868651124621240fd8b53125e2d5439d873f126a1c3c5ab80a9056606d40e381bf143e247442b85e914b12d5e5aa873f0e1e193c36a86511246194c4868b4110f221245a881fb0c62119c50fc64b123a0e9c50f88da96ab193c36a86511246194c486884903f60b3c0738b43968620825a9c64f1682191c43c4b51895a12c45a7c8db169b2d244104b4b8c9e267c3278325049a24ba4f4c17513d12d260fd8ae6968f170c3444b458c9e2d0a3edc7db0c4d2d0e17b88b29683193c5054b3f8d8a22ca50dc64f14352cf64318ab110d52cee47f843d12112c3e1b683150352090a3e1c12d055a004400383f50f862c3c18a4b3985521e2259bc5e904cd2cd6069878893b30e9c2d089d890a30ecc2ab88510a7613b427c800a954316445504b33956222aa563c5390ad210941f785b3158d0f1e01e83c696631e5c5674ab18af617f45584b2f8a8208142b54b2d92921a22595c44501de1212594c33b024e055a593c02b00ad2c9624c84290f291f1e233846508060eda3cec32110511e560c284e70a5e1f1c34440f58f3a1882050c0a101e915de2bb85fd0f292c8e1af89ba964319e414f833906212c7e58f86c30d72249a58fc8ad0d6a22c2360c6c10d8a22b258ec6c310b92c6e3238b198c8621ba58bc8a30d72240258ac35f00c12c4e3c286c3002d2c462328463018e0e52587c27104852b2601886e70a221a82494c929115a1aac45949298d5e1b0c494490f914e1b0c48747038d8623f2169c0e706be0b4c4b189ba820f1c0c083478189c21e020b9c50d0bfa05cc56487a285a70d7c16941738aee157a07ac17301e92c3606584af08d5010e05c8043021d20b615383968db320b436c4ab1877a12342868ab0961723c42ec85e700b92c260268499021d09d61388275036528462068a10960f0c741834b058752289a581c34d12a52c0626d850b0a512bfe21485269483162c5204afb832a2bea57ec60b0a7e15aa57dc18b01052be60a98151081601d257bc53913de29ec4ea4af5887a127c2324af38c2a01f402a4af181ce1b8c3a1810d02b62882577c1890512043431387110e0124f60fb81f31279) (ReplayFast.packedGroup 6 0x88202ac08100a91e860408b0282df02040b7477b8102214239cc08115f5002e040800a80270204009451581021452377c0811439005604080148db302044cc40838102020a364c5390bc62732338c5eb03c20ec42ac46699052184e18d88948bef2cc439a42dd85ba21122e6c109147a2b3a2d3c4630056119216ec2dd115d153627684f900b913a629c86eb084912c6265864088fb1af4495441f893a24c220ec6750cee017220dc0271422015a200c6bd12490f5e445888509fa20921dcc91f1212235c4f7891886f30e9c235437791fe20bc27e892a86eb13f427684f90db10a4e19e8698851f00b41db408191e2228417a8081107d0a362568a8481030204478428b8b9a13a43444275961e0c4209fc1fb15a504e609f81390a51020613a88e9041a0a3c336808084eb228413a828f11061abc47b8aa911420a4c433828f1106106c20e80df05ee204c14680e705150c2e0ea81e3053311041cc428d851a013446784ad06150a364418375053223a4146864b11cd0a660738487053207ec46f80bd0e710dd620d841d11c62a54185c64d11bd06be0d7803a851b163414642e3837e0aca16bc1df145d0b560fd82d0853312c425688131692233a149c2ed1141020620d8081083e19442b485f70a8200ea147c2e111410a3620d841f0ca2290a13ac27511d90a2e23e88e284f30384167427591e21b0c450425f8e8e1cea110c4ff09e200520c8c1910dde088417a88a084430bd404b82e505ea19e419f82ef10ba198c110827504f2097a13ac6790556150c320843d010d088617a869b05de21743318679067e1adc1558619001200441e588a51666169413c825f07ea150c12087b90c820c3c092844906fa12b403e827504420ee213cc4ff0d32179c131c64b115107360e781cd0be5097e02a833f0cf20bbc15580090022005409584f1062a29440d8895905f203720c8c6190a82194410285950bee15ac17a82e5116219442a082ab0cf21904352833f0cf20aac4d78541055618dc34c84c309fe005412087b90b82184c187812506f90526325885c81432d2446a4055814208dc19d800f0322074412f828d00aa0524105c64511450076328801c832308dc00780a10676015400489c10322269a0a4c33b001e00244e08237014206440a48b031236082c12f81d10c9621da105c009001e270411b814916060a344584203928a25cc2ae877b077625b20f5ca3d0d41052611b800f01420cec131828d00aa00244e081911152192445140a1801e00244e0833b00e2082c3fc4055846e003c00489c1067609e43fc830d00e204940a480a103d60cec0078009138209e43fc8071046e0c3409280a10292295c31b87e30196015441c41eb851a20e2050c00f14720a4c145405580aa0aac50c80a105f9052611b833b04f2295c007800913821fe431b80550292080c3f1414980aa0aac50c820d01960a3c45780a1846e0cec1868125001e00244e087f900e2295c316863700aa0aac50c8a1d04c6097c0f586c9080a069c0a482d709360282147c20d05f909e61058b2b0676003c00489c1046e064402a891904db190c4954203851a22ba0e2c8b1028f190c454405580aa12b4007800913820aac50c8b2b028e18dc11b833b061e082c0c88b1a811f191c42e40558556015450c8b2b011d06460e9816f04c9023e3628aee80ab0dd459586690556286411b800f0012270419d8055019612c43db863b0c6e0c3c18a820b02ea0714101808f04c6097c0da81a705ce03ec136837906e228dc0c884fb0232005401f8279114e22b4452889d10fa20e4455848d08520ef41eb426d85ee1b2a047c175053209b4041808f02320b5407d4203841608dc19d800f14720b8c149837912a10716155823706760c3c18a81750416003c00489c1051e080c0f540558676015452b86370cde051a0a2c1d30bd627ea02acb2b046e0cec007820b00aa09f414c826d051a07140ba808305260a3c0a28265036a074c45388ad1016227445888a9107217242c0825d8b6210a4463414580aa003c1058299038a05d4147830b046e0a341ba8669067605143df8b3f05561504104825c828b003c00489c102de170c02a820b053207140ba828f04da020c1498237051a09f41ac8375114e05144524375887a127c0a34145915a22740a283738c32234c2c08840838b08dc007800913820cec0aa87b909f600520b7c5db122d051644e84290c4e1ec44a1880b144221f202ac20b0cd20aac50c8237001e00244e0833b00aa15d4101805904c6097c0f585c30a9a069c0d685a704f2005427d840502de100403e809515f60dcc18a864104ba051421e837708d60f1c2b985f9114a121c0bf8839115a227445384290c3e1ef4371880b10fa039c0e243738c6e19c40a3416f93320de412e830b02aa05bc0cf425d8c8226bc12e42798d0216cc320825d8ae610f41e3420b846e003c00489c106760aac038806d002a26641bc85430f721a040ba87a106fa09d413c825d0b81080e11b800f0012270419d82ab039a28e43fe8071002a150c3dc827506e5015611b800f0012270419d820b039a28e43fe807100aa005410187b906e705d4041420b96560aac50c8237001e00244e0833b04161efc1ba836b06e6020c03681eb0d952cfe4528b33914e22b444e8b331165082e00480590556286411b800f1382)))) (q (q (ReplayFast.packedGroup 6 0x2ca246fc67911bd1ede2ce87b68d93162c36444f189e2286a0a2c53d0289254632f8b328f1b13d43c6465d8cba25421b9c3cd06e528661508a1884df101c5a641af84de06ba4d4c53913512d7632e891e8a27144c2384b5b83ba28ba5a7c04d04352ca65ad86810025293e2bf884490f707540f18016888f250c4b98a4f12f9053e0ea887a8117049c0458b29014e01c431b844716b502060a784f101021e8411c82649683009c02b4a6794ce20ba57fc85315fe20ba599c44501de11fa57fc05514cd291627f8a4495bb11cc2b0c56102152b563468000957f17b40914a458bce1a62157c59f055d28e604c80dc9457177411d826093af14ec2a949c58bda1a62173c2e71165265e2ce85590aa60eac4cb4915874e24544f149bf874e289c48ac30b08cd240e066898c91db012c37446698a7623b22d1c43f157d11be2c8855486bb13543df42e7915e0be401b42af8a7617642a94037806e229a089c2f1011d00de4578b4f006e2b1a076c65315ea119c1d383c9152a12040bd8adc806f22bc5a780ed006e22bc173887d16ba2cfc089835f111e0abc33c865116de098c3b585390f0a0ab432042af85ce21f459f8b5d115e00dc076811306be223c452883911560f2c0fd82af018203343c2864b0d0e22a429e8427163e22ac30c857d16662cac1d3859d16821c6c1f181b514890abe59f8b5d115e00dc07688a504c6119c1d386b51665044e51588a5107221f408986b50ca20abc05480c1019a1e145b7866913761f7c39b864b056622a40da8b728227229428688ab0796275c4f688ad0e821c541ae889d0b4611bc089864b07c60e9c454446f8c9627121aec48d077a11ba076c8af169e2d7421f8037115e20e4173887d167e03b422b845912060d741314903914a1a1c45583cb03f6192c4548b1f0c3215f45958b330f6216743db8ad5147103b607682628f7f14342468afe81db22943438b1f0c3203b41e38b67166503b631d83a70b3a03b44e6435d8b1a26c42ec87be855f098c343883910fa2c7c30c835d115616345b383c7074e240c076c69308d500de5ae88af05ce21f459f843d0ca60bc442e80ed06be223c01b80c1019a24543c2403785e22174329843d15ea119c27684f902462dd4131843d0ed60e9c01b878481db20e41738b3f16ba22bc178885d137e194c21e887d055e02a406080cd0f0a2ddc33481eb0e5a192c15988a9036a06fc29e884f0bd203b25bbc43d122b109c29e8262855f20e41738b3f16ba22bc178885d0ca610f443e8af508ce13b427c81230cea2ddc32588a90ed60e9c29d87f50bb200dc15781ab01db135c2a988ab0b2e0d74456403781da00dc48a41eb928625cc0f582cc96ef2bd427684f9024619d4178885d0ca610f45ba864b11521dac3fa82ad0f092dd62a18426825f0c3c097831496e7278c1e38b6696e310142f94b6f8a82109a5b6c59d1399109e155896e8823104420c876d0f5e109c36d4a9f928625cc16686a1953e1a825b5c07d06f92da6323892a96cf163429c865114f62d9621285d909ad2d8e326885c96c30eac2ac4b2b8bfa2caa5afc6451161275e4eb87df0e8627b25aec8af010e2d3a527c1f1149e15aa097c175025d258e4be89630d41251e156894696b70ab40938a1f00252d660fd897c936f07444db4a3f8c6628fa5abc2c516ab07540f18788947f18fc51f82cc96a70774162478d89da1e325a8c58f0a7226aa5a7c2f110b92d3601383b690c319442c68860969715fc46b4a7b8ade15a40d38a7a968b0a7c4b74b3f8cde22ba430c53914fa15bc00481a710c12ce603d837c94eb29d4162444f889e23fa59ac2db115d2cc624488fe965725142af4b1b80a20e9c2d083e29457032c5154b0f819a1e22581c53b0b811b3627686cc95a7089c0d94449899e1122351c3590ae617e435149c5915a22a44e28ad295f70e9c2cc83e095d714342384ad38b32240a560cab1002d0f961cc83e49553112c4d94a998bd225da53ac1d503c61e12184c4130611114627684f908a2298432083f700160054009839a85cf0b9c45748db8b1a236a530c6751581245e54c86eb122d25462a08950937b03544de4a43818e035c44d478b89f21e2a51ec02b0aa91e2e00580150f1528e62e185e909ba189a51bc5db0aad1dae1d9876a80cf17440338254943b0ecc0ccc1e10aad06360cc818d010528462f085d500b923c6478882e93f72cec23349c183b6073c3c449a983ae26a24d7c5eb0bb601724ccc4a1137d1e2e009878a92db13bc4334951841215ba48dc7f510cd16562ca85a50791245e33b8866883f10f420f490f818a2cd247bc5dd00b923c627884ff00b923b62ec855691d32b3423348e790ce238e33d87f487b711941ed84688f1b13e43c6419f90ce1552045c15302ae05b4045819e91bf0cfc18848cf887a127453a48a1888a1902416c2a91059220e24d886715851e36009800b002a1e3243bc00b03c9219e1d983ad10a30fdc420c013002a0e5241fc6a9125520d629e864090270eb42f585588ffb13bc27d805c8ff30ea4235403d854e2ce201cc039007a12020b1c1630219199633286af14c11f8e0d3803a8c1b18342b547bf8bce048a366c4f90245072e0e586cd1069115631d84550aad1ee6575847a8f6f0e9c4878a0e883f0d4c27e86990b4e118c2f683b6844310f420f40818102) (q (ReplayFast.packedGroup 6 0x13d6276878a883f1b640ca4357901622cc453887d0fda194421e8adf093e2d141dd83c5112a22741af827086ab090418742718d4207b63b08a628293078c3c28441149102465a488a4806f22bc0a488a903da0244160802904e20304065878503a60d5c35b86a5006e0932138c271029222a40f6883901220c5c160885d015206d440582b30e6a1ccc4fa86e106aa227455588290f9e1c345cf435581220b0442e814911521a5456342718582091604b885c83db07b40e7827083db00a43c280c501220b040f688b106ae075c0a341ed83da075c13841ed915e024416080290f0a031404f81ed06aa1ad44568697141e02a40488317058221740da82b30e6a1e5c4fa8737018a20a4060880b013e026444e824d0e1a1a940788245114a107c43e43018cae183204bc647163d0246160885d012222b445786b5158d02462a4889d04e202442ce88ae812309c404881ab0a7a152444e89cd173e16942ec85e7024622bc33189588123025c42782710a922274160885d005202a40da8785013e0314414832305661cdc4578a0f0d46024204bc549113a09c41d382c110ba00a40eb81d30f0a027c060809d06020bec256859d171a283c32a80970796254426084f516da14ec09184f9158d13d62f585db0025025e29c89b10c8217ac2ed84c50025024645884f50122025a2a4c8af0a922e7e35188b0955700a40da80cb018a202c3c285b103a61372351c2c1011d152613882c110ba00a405481b50a920be417281d7039e202c43e884f0f0a026404f80c510520c8c159873513ea1e5c122870c8a9309c41608029015220e42d286b7114e093450f880b0a921a8c27e8091155620a2568c6431161287e35286b705cd09c6454814985820522122c3cd0fda061424c8833159e2294283849f0fed090e31a853b048a090c13883109273026c04e8a1e8d472174375888d0d32213c0f285e706320c8c0d481ab0246223c49c88288a9306d405482c1107222bc35b885d00520acc39687370d460244375888d0d3207942f3854903562564091409189fa11840488828955b1f3c44e46a3838e194432a88ab08ba21f22d2c6350cea19dc433812309f2179c5ae85510cd622ba2c9c3ed07ea17ca2aec49f158514ae340812e88bb2514189c5fd0afa255a078c48f0a1a11b43cd87870ed222741e387bf08522ac456784d511560614328882908e2039c081887d0cde0b9441c82db0b0e21741ec8087073a1f7c3c3846308d618ec22080d308e21e1406f80e710fa08243518ad08123229c34d82e7101606143cd84d512d22294329845708ba135409987a50f36229c34d86190fda03f40c28a01113a164c2958507152a11fc1dd83c5013222ac2ae88a90b3a1b2c0788693062602445568997133a075406c4593913a22943d2842101e31a6c30c86cb0d2613e42768123173e16942c9859d107222ac454813f0aba21f41dd80f0973f0f841dd83c511561574454853b1399022e062808a973b214c35c884e971f22a442781c3107110ee0f181d5073105ae0ac816b026105964f181d503c60e5a0b1c1650599056e0ad816280f3105c03c843a96530a7c19a81df05ae2e3c5c480c7148625645944b8f853e2e3c16b408b86760ab4045496d88ce25b423249d78c8e2bda0b6c5db13ad03ce4b580f302da054247bc1d70cd117b62f688f697370cd414f8a2f0c820c540d88a428b93172459245e190ce17824cac995159d2e6620485f48b9b12642e64b7582de155a544c76107a908564f68a890429263e0ef898e87ef0fdc0098b74972f26bc4294b9581a22d4a5c9c0d103c60b12115c22b06092dc63408b70943f1a0450f4b41880e2d0255ccab90aa507fe43883c510d507f616582cd03fe07f44e94969891e25a25c8c67906721a625b0c0c716a920960a78b5516c21e221ebc44b104a0f5c5be4b8f8a7a290a5c6c4ad0b3a2e12428c5a708c60e8c4284b85874e0f8c1f0809100a6008400f8a848f6f18ec2a08b7e8d2b1a5434b87b691072dbc4414b718b720c525aec6370cea19dc5ae496f8cde1192397c0b50e5d220e4b782ad072d109e39b82b2883f10f424f86530cf20a944b7853907922e1427a8882807310f401c867909fa107c19f8b7d0d322b0c213854316e11cbe39782b297130a7c5c44b8b81ae031c3c447758ba6171c3ba47f58d021fd25c4c33712a517862f08550970f195421e803912f22a5407880ef0982132c56185a7072a2a1c41a4b858caa10f401c82a5079203b44bc8a9501e2026426086831586169c320853d0729277e3418866910710f44ef87f511052e0e2bd857d10752df65be84649703034c0ac46a192e6250c35089ce96ff169c5884b7d88c6169c0628394802f035c0638016924714ec4914b0f81822c3a481c3a70b4226844818a84852719e41494b7b819a1fe25bcc02d07292dde31b86810d062d76433846291db011447647a18f421a62045c08b143713ec2778a1a8b7f2ac440b45458caa2d72224c5bf03621512052c0a508912dd60058015113521361628a3d109920364a1880c96e7196c29c88a116a92d364a1815f05992cce3e18b54965308dc09749a98b2226a254cc1d31531104620b841094db0d94536496386be258a040c353010128ae2bc8956867b0cf4515446f8a7211ba184c03506112af62578abc936f0cd44db4a1b8676) (ReplayFast.packedGroup 6 0xdae1c08310833318f43f9802b03310a961b582a5061d1cd6500870515751cc62578b1a8e5f0d2444646938256294222cc8ab08b21a4c32388708de3286c0a946c1887a128423240cd81520334159898d0e6215443e58b468d6f1264026872e8d271a4c45546a185462642349c2ed123d17962e788ca8bbb0a143b8441986ca2032010c0210129104620c87af0a161444208876d09c614bc0c486da8b9b039c57545a789c228222cac68715a9116649086b9123d0b3621f84590599149e0378b8087871ae450f42f98dd60ecc3be800a85cf032c1e1428d8b3a0a32172c16f12ed0b3631d844116ea0e62157c5f90c410a6627d83a3161909c629c89fe843f133449b41bd89ce1cca0d2c307060a047408f8a5c81ef026407b411182220264546419187520e8c42041039206168458d89e1039e0e5a080c1ef08e103c6144821a808717f4559862080731adc35280390b1a167c2ce8191020500e604586190d4a069402188390d6e040c32a81910a7200e407883c7036a2d92021c1a50d4a0b9402186b7020106960d2863b0a761b3450741a5874e27344d085d9006e1b34235404385ca21f4352808b0c321fb417c853910161c3435b85dd00860a6434989cc82070404045861910722d9c01c83c6808714e4328889d0932022c21488b30c321fb44f082ef10ba06941dd83c7087a010c3208883111e0d7c1ab86fb0ec209c439e82cd147e141c2938acf09aa040c561839d07a1069629c86511542109410f82ae8203227417388b3114e022c45583c915622b7c45240f1913a0b9c405804d114e022c2c388b30caa064429c8039114a0f1c078856f0e4a04020c8c8a71166227404588ab07922ac45c388a48087194c163869b0a420b9c56f83c9007220e4177885d0116186424f86cb0b2a202c44e8499087a1fb444f88990f1e1e6c4b983570e6e1b8c0c8888f1052061405a81090086043c06f804908fe27440f5835906ca0b244e981bd05660c5c1868227034906f60de81bb11522b14427435786be1a82138c08b093e10f432987930fb206444148185016a17320c8c68701161fb427e8b7d03222cbc44785f9144500e6453889d05ce202c24c88b30116127c21e86190ca61fb402685a7058e09c456f888f077627c43b487630dc61e4c1ab85e5105200e436545e58f9e06140548ad714010d5e17385a7058e083404586190a720bec1ab86ca8b4f127c21e808b0c32194c43e86c1115214e42c68b870bca1b2c320882d0b4e0ecc34985508d8321f432587348d6b17ac2ed81228d1b06fc10b45e5811618642eec6cb0d1a2d72295c71f02e109c61af8521058e03f41e68adf093e10f41dd827088ef11dc1e3437d80920624086430b816a20ca122c50f023a11d44ad86f08467177455f4215811622ba0bcc943059d05c62bf8b4e825b0a844d6408b963e022c105409181360c42045c6c1115a1aac173880b0f1621f412289290eca2c7c04b885d0116223c185835f114a2b7c17783bb107204b40488037018e1e14486814681230eec21e849f01221f1c45483c5042a22aa096c43d093e0d7c3f680d70122119c454839d075222743508499009a1614544408b8d561ad419a829f011604b406b8b5281171aac173808b053e0cd4008823703a2198c3378171025e14ac31b81230bca0994203840b08c505c60e8833510fa202c3f6843f0d062e6c52b89d112d60d6423f8a6f114904b6173808b053e0cd43f68785018e11043378b1108ce05c42018123025a15c452a8891046605e41be408b853e0cd450c8b9501161e12486c53d1295091658f884f048a24341938829041625ec0a34337866e20a2486cb1f028e1b0445686ab05ce202c1228765163e165c48d897b105225b4054803701ae031c48687850fa20bbc29e86e310722684556497b81aa25b633780909237082c58f490d81aa035c06388290f0a139c5a3814e8f172c7c16d808e8e6b0b6c42e45d585de20e2185ca7110f9052634089de81db0b6c43e409185de20e404886630cda22c458f80ed08ca1a4c366868d029e14ec0a4855281230bbc41c8663012222cc4948735114e0bc440580ed08ca119c26a839d07660e9c44e804d0852161c24c83d90ec61e4c5008185105225b452488e281db1cd445382f110161fb431d843f087a1104452843b091e19b454285550aa622741ce88670b86176c02684290b0e13740a140918d0e1cd43f6869b0d9618642cb82db05de21f441c85d50122119c541830b0aa9024639a82f110160ecc1d38867113a10fc23284c5012214e44ac82a305422c4a048c8ab01da02422eac59705de20e434d82db10fa1cd445382f110161fb429d89230baa0af415a81d516da243453a8149113a0e7422086810b76013424c888f14e20d7c4528adf01da2a7c1dd8afd0ec20f4401d842104d618aa39ac2f110161fb429082db05de21f441c87350d6e22c433186650d8219b43c5863b087e10f422088a508762a142aa8553113a0f1c43385b3169228ca3c5c46512f6119c26a84eb10520ecc433878b1236292615182a10f091e2e29d86810b6e223c2a98a6506be077c455884f088e1f143994735828e1adc45847338b9e0c9c34446a38d02190234ac65b087a19041508b7e853314e44f1893113c2073c14c460d8a1a11d22d2c34301aa05622a4c74d0e860b2c18281f115a5))) (q (ReplayFast.packedGroup 6 0xa140df87211229032650386770cea219c11980c90b2e167417b881b09ea203c5ae855d0b7e12a2064c6750cee219c06482338cee19d431a85510aaa179c2f48231802a21da064c6750a9a1ae435e800f11fe2d74257881c8127146429b4081909e17fc06180d10f0a0744064844b010212c406180d10f0a07441a68231012608cc5af408196be015404086870ebd12c614d84f116bd0a6e32488a884cb1324258414d899e13443204093829a099c04982648463186410a40938536024c11845ff85de22ba118c23101050a062ff82810c49033e2c784a702ca0e9c3e388cb07c60f840ec81e3019e24d23c6c58f0a722732209c3c50f71091644f841310ca0bb44774181830209123a9c57f0f5d1a4e1f686928bc30fb42f04051895e0142389c4a70f190b9e0c982e686fb12641be46cb895e2dea353c6bd0d4d148629086ca8973148425c45058a421412281c5210a0514062908500896f148425b44398a4210e221bc521086d0676290819c8a3f148428f45378a6e21b20cdc19b10d9063e0c7886c8a2f145c43644eb89d621b224dc49b10d912ce259886c8a6b14d44364435886a21b2299c53310d9146628c886c8a37146c43645318a6221b2279c4f310d910ce219886c89ef13dc43646c78d8e21b2255c4ab10d91b16362886c8d671acc43644a3894621b2254c4a910d9065e0cb886c8d5b1ab443646bf8d7e21b2253c4a710d91aee2048a9c8d4f1a9c35d891e8d5717644e646018bce1d4a20bc651078a15ba209c41311dd10560eb8270882729044088a3f107a25c420a84170826290c4368a3711e6180446e86ab11d6227c35782e111ea220434e87dd0e261c5453188cd13922384524c48f149127261e28ade8d571aac361891e8c03290c4368495148621b426f889f13921abc3c788f512e618024b8c89f14ba23bc41e8415082e104c170888103f61abc36188f511d61a742be897094bb0bd44774a4981ce11d2521c8ef0d8a227a520c2f7113d28fe17a889e946f1ae4352891e946715a421285b31019108e21184e30a5d247e457808b0c32247c365426384c622ba48fc8af010f021c131c66f0072098a2a4c35f0a91111e1af844692270e9c257891e9223035c5ad4903927224a40b648bb8ca20f1456646f1824e1bc2436c91310da22ec48847319336086c02386d6880716644d0426b84d61f8a0edc40307fe0f9a028c3a700a2240c39881cf03b60f2c490843d0182119a489c6471225287e29e839a8603162c29c830088a70e9c542845308d1286e29c864093ff15f42e7828515b527be30b854112b204ba3b2c6190ec9278e220843b08a505960b280c71195277e2ef87ec93b3127432d4913922624423c6c78d10a127562ec89d8820712bc08149d18a82274238bc97d139e0804070871693a315141538640938f0cfc4b2468d850a1a32489c70d122526fe1d2859d0aa126c601480d88def280437b8a62935b0bd445649a9819e1b024cec645163d04be008823700aa04ba43dc43d0ca219022f8c2ed1249107e58f892480d31e9c034841e802f22b44ce8017134a21ca00bc009000e0a7c00b82c510f607742f849a58c8e249a0ccc8ad0332267635c89248333249c456892505da191c4394005800a0662066c00501990b3600282cc8877001421d441f800a107a34ac0050d290646002819086af00141ab4997800a2de2081c005020526460028b2887af00141eb47b7800a1eda481c005120526360028b7e91970014465497b800a265a4b6c005137d0f9600283e4831b00140c6494b800a290a49ec00516211ce60028738926f00145434929800a2a8a44dc0051135175e00285d68fe700143f946ef800a1bba1cac00507290e6e002839a87e300141f84921800a26721f9c00507e50e6600283988ae300142b843eb800a0faa3fbc0050fed1b6600286d8923f00144c64083800a020a0d2c31d0349246e29c858d0aa9245619182e28d270cfc349488790fa24f444345298a220574294490d895a119a3dcc49d08f5156e05a8aa488b31ee424044498ab61122138c27108b11a5634a845882cb059422c430186021162441c88308b11d563aa8458888f111c22c47b78f6e1162483cb7308b1236e4d484589197245422c446f88de1162455cb6f08b111462288458914f29ec22c489196a21162438c8db08b1218643084589093298422c465d8cba116200ec01d08b113a627484588d931b2422c414b8ab6052a421ca4108b1210653584589043275422c4425884a1162406c9b108b12016424845890032bf422c47ed904211623f3ca7d08b11f5653b84588ea71d4c22c47cb938e116226bc4d708b10fee1fd8458840f081c22c47c793c61162330c9ef08b1196e4d28458840b081422c4209841211621e2c3c508b1183e30784588c23184422c460b8c1611622a0c54108b115962b284588b1b163422c45678ace116232bc65708b1194632d84588c2f194422c45918b2211622c7c58f08b115ce2b984588adb15b422c456b8ad611622b7c56f08b115a62b484588b53156c30b453f8a7e116229cc53908b10f2e2ad83ca8793156c1e4458b8b161162007c55b0b5100362ad8660800b003c002800d0f0a200435c88050c8e0bb43f3413b827604323d7c04d0fa91e2e0ef853b146d06260c4852e8ee3191c43a40a19036210c48380a1110d) (q (ReplayFast.packedGroup 6 0x1a8e21a84a7019e0f2c57d453f878a196c4388954834b14fc351406390a6069403142bd895a0a3415e896c80c7214c4258063173a213c176852090972e7442a86471095120e2be8482815b02b42cb44258a7215a421288a70b66135a438c17b0a3d05ce0fd817290db07ec16748658b1a2032427c8530d8a213a41ec4ed13b9018e0318852834b1abc42740638d86213a02fc06300be0692413c2e9108920461a48b36845717e42b5411d824204742ca41a5845606920f3c62f03cd1f86363892483cf28f40f347d3961e23fa229c5a108a51ee6220839883fb11041d48398804b03542258009004a009c3d381fc843f087c0a940e981d211c219bc7b9065a0cda3dcc827111d1ede25789308f5f035c17c4091813a02423bac5390aa51dce19c88968edf031c06b83ea8ecf1c14567475f85462282078c58d0a7215aa023c04701e11d6e31f82a308b10dbe2d089a081f3049c5498275062a029c1b785bd104203e23abc4d90b29128e251847a8dab1b6418741fd86861b541624085810a07f2398c5fd12ea018208fc11f024216fa20dc5390f96106c2ab47218ca20f14526419b8e42228a0c7c18f0336020a390c2ed11fd1c4e0fd804d0ea605c445f81c104fe0a0c119443980fa10e2165c1fb0ea6261416546e98a720e9c36e87c7019e1b243b389db04611b9e266851e833f248c0cf46dd887e13ac4984141823e02ac0a044b1816a12c20b0c5b102c2298a14ec29d0a8a190236dca510fc2055a34ac0c90dd62914009468f8bc2004c09484ef14a119ce1d386ab0efa004a335c29f0cf20d141b544138ca210f4209432b8eb61342111c7b70d29073642e81a18656045633780388193032408a82230342076419581cc8343088c34781a107bf0bb441c41a1822a1a3c0ea866b03be088c0d081b5019219cc31a86dd0db6022c178889d0c3213742c3880b009a125c1ef858d10e215441dd839d07aa2abc3b443df8446281c08a868f03aa19ac36d889d0116161c0ef84dd0cf222540da83df01d91b760648687162e088a36dc6b9044519ae11181a1022a19dc33a86350b3a19ac2a88013132d1a3e343868f13111b5e17b88088d230b8442c468f81920cac111466b8446068431a89be8447088c4574245848a1cc2208c2450821069612281a4886309142184613848a1dd22dfc245127507f612281fc8b3f0914476459b848a2b222cbc2450dd10da6122836883f309140fc435b848a0d6a018c24500611656122897e87d309141f444f5848a1b6a278c2450dcd13a61228a0c89a309143b744cf848a1b5a226c245089908ce12289d281d725f44e78b2303e603aa111c233022a0764064884505d619e411144c985b222221efc35f03f623920d0c6750cee04542f38013001600543c283df03420bb45aa43df822a19dc33a85e70026002c00a87850bd20ac40f282f516150456064811506560f7a255c687162d109e26488a287bf04541588233819226ca08ac6770cea18d408a81cd05d222bc091859f13f9073642e82f510e9045634381151312032433c81cd05da0bac4228223871a16520e6c679112a281c33b8675115e048c41c887d0116179c53284d6822b045416c8b34822b2174170887481b30e340ac40c98cee19d431a886701b204542ab85e7024603240d082ed1615045633a867710ce18dc08a822309f211a40e6823306eb075406383ea8467036443a80c9115d073611184f916ba19ac0e642238cea19dc4338115002600543c286b90839073606c86750cee219c31b86350aa21554119868f058211a208ac6770cea18dc014800b09f211a206cc0d9022a16844c5411581b219d433b88670c6a15442aa89e10bce177c34781cd00262d743ab84ad099d036633a867710ce19cc31686370c6a088c2a8855513c2179c34885df0d1e07340ec801308d20e5c0d084e9006e045406c42238cea19dc43386370c6a16442cd82230aae179c3478013002a002c23481150f0a0ba40d080d981b204cc1ba41158cea19dc4338a070c6e2d7423484ab09420304560877281930dd433a867710ce0ac411980c90d720f7c08a43758cea19dc43386350d7213c427a86750cee219c31b837508d2032c15884d10466032435c8427015219e40da8895108a20744878a99173a0c6428cc2850e420aca268c4d109eb1ae441744d18cea19dc433863706ea11a431a86b909a213c6585855689a3073c48744278d72100208ac81d0cea19dc433854d0229103e4b98b2287bf1afc42286750cee219c33c8635030a133c2ab81b50c261ada064ca070cf203242cb88950b3e16742c688d51076299436e40c98cea19dc43386370192153423440c98c6a19d433b886705620f7c099840f0aae112c01484d101b2109c07e81cf0192163c46b44d1815219d433b801309f22d7446b86350cea19dc43382b107be04cc2078557036a281c33c86370b1e1664389849d112a2494484831b0bfa29fc3e982b2884f18d433a867710ce0ac41ef8133081e155c014844b01b21d5c07e858f0b420322207c6750cee219c31b85e70d1e004c00a800b16ba11a43ab84af01b10f7e33b86b916161ae446b86350cea19dc4338557036a18dc1ba846901522d7450386790b1e1664389822107be10742078895124a20bc48485fd00e229fc5ce87df0632109a267c6771615132635c88fe8963) (ReplayFast.packedGroup 6 0xe3417a8837009a161c08585e50152018c23380550de20ecc3bb41ad803a21740ff885d07760a5c0d642a58a7228ca14bc20710f2007421484990c3203f416383cd041a01342c383d9073a09ec59e8275163109ee329849f087a23a213ac6170b1a109211fc3670b2e0b3a00ec989003a218c25682258c8a21a2103c6af10b908160c28aed113d07fe53181ac83d30a5c03141cf865e018a0d4c1a910dd06b617a8836803b007442e40f581ea28aa00ec6c310e600740d4886f10c616740d685fd05ea20dc2be82e110b207ec17b88090fca262436283850cc60e04532889508ba1c6c02381cf0e7e1cf438787d909061a7453f814b077e14441b28759099d073e43987e510be072c03185fd03f60c4c3cf87d90d3a29fc283886b039a11fc06f82ce839b18fc31b8443088a0c3c52b889b047619c400541cb8bfa15f40fd85cf050a27fc310836506ce1ec43de89430e4a09e4122401d803a06b63578878803b185c53482f505ee2024170885910c61a6c0d4886f0a72109436283bb03fe143424780e708ea1e1c4ad87430fb229fc2fc801d03e20b3a0d4c6431311064e1a4806282e70c7c03140fb87220cac1d0408789360d5a03ac6370cea19dc0c8846880d3073c4254025884e005c0318025010e22bc46b8075103a05cc40e834b0d7e1aa449684fd0326242407d80c9074e1f1c52286eb00d20174487843f035627444448a71112a04ac13a419389fa12744678a29087a225c20e89d1121d03ee32589188113123c39681ef0b9901d604388af0696005c46b842709fa266406582e703260a6436582df00ea02240a980fb137105ce1a586a7124a1aa449685fd11ae1afc27e8173112a0c64325891901920e9c522822100d224240548a7f14e21f7c444873705c60b720b9c8d706961aa427e8679138e192c48c83a7148a2c2c1108069087e1fbc0068877121d021e01286b9010d04a62568850804b109c27e8017004a072c35c889d011600e442e88a901aa0d4417782f105b626f4232846b15360ff44c187fb0d4a20e4405887d114a18c422083a912a606444b288b301ce226c2d9870d0cda069c2b5848f02e5009621384fd002e22bc43a88d706961aa416c80d502520ba435f892d111228a4484850d05d6207424780e7004a29cc4a981e9035a06a40d381cd07b6119423483dd074610744b286410d7a17cc00685b30ad907361a5863708e2256c1c087d913020c3c44a402589fa00941c685a4839712b44af408d8046037200bc01711fe12ac00bc01706960d44457802790ba192c0e688a8802f009c00b86b9011a0bac43a408d804e005c450806303960232094c0c912ca13f43758a4501aa1ebc0348a5110ce153c094895305420f920e5c0c912ca291427e8875161603543d7843f0efa29cc48b895282d7126440e408d880202341b9842910ea209c40e8919050a070c06cc5cb118e16c2046c2e910e900ee234835508d5005e01388a109fa0f340b5801712ca18dc064846904de036200bc3cd0d7a1ae435484fd0076005c37582f900d2219c2a58693011a266417383c700ea01f430a82df124a22540e581f1125a2424558856c839724b44448909026314344b1408d89fa0f3435c803b002e0be452886eb00d2219c09483e50b461a4c21f854f0a961a2c35e84b7071a056403a808d011204c40c5c65f054d04c62e182b10d520bf41128205124a10a42bd8895125a22241af873080d313f417c86eb0efa11a434a8015073100ee27e8405081a1f2423582e706a9005e1e686bd0b261ae427e80630be6005c234846b0c6210f42208477096e0b9c0c9815300760fcc03a807b02620e040c1403b8326054c02d85b50b66164c2e1800900d204c403f82df05e600ec0e58573124a293c0318429108a0a1431387bd0e561c9412a868d03f60dea00bc5b30b720f3434586bd0d721aa427e839d04de0edc0ac815705ce001c0c5873907060e3c3738131047e09ec15280170c6618fc54d81f112d610a424384b7090a0eec1e4820706e60f3c3b487250d1a21120b5c0270d7203140698789004e2284031864b02d6098c4b288950556246458583810f51098e33c80c9112505ae06980cb01521aa427e83190d4e2464496881d02d62494064853d085225942e182ff108a0b74444835f14de1cc4484820504c50bfe0df82850fb60aca131c6510b221d5422385f90f62187a0b5c575079a1a9c48c892d103a249437585870af6211416e8205039e22241af8a6f071624241128af30ea9045e16e8888804f009c131885c804f13f406a8027167e11aa013c0d509fa0f342ff816b12a62a6c15082a307ca19bc01382ff022e05620b5c02d02d62594202854f076d05ae01684fd0c6e19e448280c90cee1b6c203894102d5228635f88a0885b10b431348a18e1a22ba1aac43d096d060e34082ab06a903960c1836701c91c261af83070e12260244fc4e7141114fe45d83c50a7e19445268a28889b01042264897887a22ec2d1853e91030ea406b84668a7f194429f41eb887a19440f546dd887a126c2324169894e1b72072c0e5169a14440b446e782ee1b9a38cc719099d0a3e23487c9051e0b1243bc53d05561902438c5390aaa155c2c585f490ab25ac3fb485388760b12307c60f04f5213e0648a1a8a7f10f424e853e854f0a9c41a41fd83fa11aa425c53d06dd))))) (q (q (q (ReplayFast.packedGroup 6 0x7de17588ae830f0d7c18f89cf04be0c1a0afc9190b06249435e826c806700cc48c8583124a22bc23e80f98c862462019c57503f614e407c83ed07ea0c643438033124a161c46b815f048e17d44e6805e82bf018c3b881df0f8e19140cd405f8c8a23fa019c8af00661b1a02dc32d166500ce30c80b9125a0c6407c84bb07ea0fb40fd85390a8e22bc46282130422083c2ba81f703e200cc3b8894d00c60cac44a831f00be20bc1a1815f030e1ca43e2825104aa1a24113805b09aa137c47f85a506fe0e243078738830f25cc2238b230ca224220afc82f0a7215d44a680630c32151c46285c30b8e174c0a7880d0eea1344533802d16aa1d74347895d0b11017e1af84e700be184c2e385d309a21db43ae869f0fbe1f743a1874d0b12061c4e78b0702be13d202fc31f06be1a243e287d10e8a1cac02f82548657018c196829f0f862d543ba82eb058a170c40e80a90c8a23fc06a87c7105e235c3e7832709ce2cb437e4319915e24ac35e8547125603e405c892d115e084c0fd81f1124a161c1dc88d7063223fc19783ab06a2143459889b3068a22441758a730656207416280e70df202a42b0435192560d2635f88ae865f07ec05c80f903e2151c492858707720c6449588af0d7e24ac2ba85390aa217a42aa88ff15520cae495892d115e0d141758b55103a1f0c5388894863324942c388d7125603241fa8539125a22bc2ba844b02d210fc2a689a1074e1cbc23487b700c60094054881d011220bc48a817281f315d40fd81f106560b9c49280f90b0e24ac46b8b0b0f190b9e29c8a11139a0c6207cc2e7017224b4195854703f607c449285870772235c3b8878d135e0e9c29c857513421a1c22588af058e07540f18b550f722e2c53988cb08d21f2425a8b990a0a20742db834314e203e2195c8ff0c8a22bc495840112562c2c2ba81fb0192151c17380b9125a22bc0f885870772235c30089b3068a0bac4128699103a140c5378a7106b22a4c44a42e785ce23fc4578645064b1afc49540f981f22252180c2eb10390b9e2ba81fb03e2083417389250602284418cc80d10ce20043058651078e15b2180c4a70dd10b9e2c388d7019e1e3414cc87504172c2c5b441d383c629ca085c8fd0b0e234205dc1d300c502e617380bb0d5e082a056c21302161eb405c80ac84170a640fd85750cae07c429c856f0116161c44e82f9060212b4105430182ca082a17cc64700a90a6635786a51161033600a800b00260e5a05dc1fb0aea195c0f882e70a7215ac3088301124a22bc2c388d701762074066883f0aea1a1c32283ed0a7223fc25a878d134210fc2fa885703a61f4a066c1fb0aea195c0f882e70a7215ac4578301124a161c46b80bb103a1acc308856f041e01741d2860112560be418c88ff0f1a0a640b28409105e21d41bc84e7064a033218cc8d70c020c4e322892a85f3235c300892b103a235c32284b4817722bc35981f105ce151c0fd8301124a161c1dc85750cae14e42b783bb017624ca0b9cb6110e902ee0f882e70a8e07ec18089250b0e0ee424788af05f2039c46b88c50aea195c29c856b0bf21a6c109821103e607dc01987870efe1e0c3718af112921c44086810b0f5a13c41b480bb11fe1aa43c689a11256170c323862310ea14940ef81730d110be60f882e70a8e07ec18089250b0e0ee407388d7118a15d432b85390ad617e42b783bb042608440f981f700661acc24786e50df61ec4501810d02161eb427880bb11fe1e342e186230a4611d4571878685cf0be41738583124a0bfe35888ae85fb039c05e848b15b90be617385830d5e022a0e2c1c500c50b9e48c86af11510b8e4a68062854f194c452429781ce22943258a5e81eb160c07a428d8c72242c362848f01ce236407e82ed0cc619b402a8af70a1a2e341dd83cb08ea14e43c3895b0e861f6416781f10ad617e434e427b8e3e2ada06cc1c30b0a0a1421480d8844b14342fe86f912b61f6453f42078c8e22e20ebc1d700c507fe2e785e50f661a220e2c1c505da022c30c85210c9e081c44a81ff0ba9081e14f8335145e244433f894b046e15c409741ff85da022c30c852105e2202c45881c509aa07fc4548207044a130427788290642061413d85c3164a22742568881051a167406389a10a7a0fc213dc2f11016022c26b827b113a0f2437b8a95077a2292112c2ed040e1ad426b827b05b6089213dc28d018e25ea112c87d0c9e0bc4405889d07922d24452849f0eb6239c13d4207887e1ad422a41ff85da2b420e2c2ed03be07120fac2f1101506b61f583f10a0106a602a887482970d7c1824111822214da072c1f514b5015602a8b1d10e5015642e86c510ba1b5c4c4822510ba1a44072886b040e21e40738a7100aa2252072c85d093e10f40d480e510b61a44103887908da186400e83cd10ba273c1af83570e7a1bec3b087d906fa052c1b183610fd207fa0d4c43d093e194c103801d079a037c23f89790a0e1b9c1dd83c90ca6081c43c801d079a21740d4838507020bd4170883710b2298c3b0835712e6225434e830d0bf206bc07840e590ba1a4402ac20710f2007442f87e5131206b43b087690ec625cc07286e30f260df402a886b14de29fc3df83650bf6138c3ab4055803a12644c48429035a1d8c3c9889f10461ed43b486e3093e06a421e885d0662262400e84290932) (ReplayFast.packedGroup 6 0x7d4212832b027e0c0c4148185075222a4331866d05b621f412682ef1072022c004838f03a202a40948677087e256434c85410362170c2fe8a6501ea225413e835104fe01cc0ba8b6a82530a5c04584750c6a18dc33c8129112a227453284470df62c2214bc3f50cea11d209fc2ed084a13e436689050cc604fc1c782a10a86115c320413f866a0bb421284ed065613e4482866f007222a433186cd05b621f412682f105de20e4030808b03ea1ee43c282a31092299409f88950f4a0d441d0874312d61b9c1ac82d508fe0a5a19ac2ed084a0cac331866f0cda01840fa84fd1052061426a82db10fa093417788390116035c0ee84df066a0b1444a889d0c7a29942238372889306144b487051065109617680610116186429043bd87761d844f843738f1e280219ac0d703ba2c12181c0d512de0c3c06a820e848f18dc19a84df025e1ee2107c12d041e0b1210fc4ad131a18fc31b87b912961fe20fec1fd08c901863568060841f07743dc411181ce27aa079ca651129018638687650d8a022c0308895116622c407988a30cc6091c224814681e71c343628b5e80c31b14076870d0d8a22c445980f30eca022c4e1864511460dcc06380d705821e743c28643054222a4166853d0a921f7c030861702221902079c2ef0d8a1c3445880f303be051a079c6c51166022c18182db10fa20e4532861706be1c3445881f505e219b43378425062e1e74162812d06e60ef431e863f0fce228c3c283bb041e01bc45280f308fe14c4299821e884b19bc336870d0d8a22c416d887d028e185c459853909ae111c2e184770f8a1a2432284d507fa228a1edc16f0aa50dce254830f06e613dc06a83db0c7e1104235899705890dce27b80d509521192123c6c51146091c0a3811189520bbc41c81f50c6e18d4067858d03be246c44e82db02da0e740a48867009a161c43e8425112a132c26283fd088e0eec1e3876107a611fc2108110848f12a436281f50c6e0bbc41c82470b6e0dcc09185ef02d2132c1e4889d152a22945a480ec86e710142048462848f051c0ef8a1480c70dcc031405b848e016a291c2470b25005e1238016804b091c01241cd839a018a28ac24710e1144640880628a07271403144f5943a018a278c90300c5137e488806289bb27bc031412f825e018a118c2470461105620a8062859b0b340314005800a018a268c84300c512de3648062896b091c5cc44ab9272018a244c247128111de35a80628487091c12144758f42018a1bdc37b00c504b6096806288e7091c5c7446d8bda018a22ac8f700c505b60b68062889326440314427931e018a149c29300c5107646d8062867b0cf403144079026018a16bc2d700c50fae509806287bb19c4031416f82de018a1edca1900c50f3e52b8062828b051403143c1848e1f0a1dfc92900c50ef64038062876f26ac03143a99056018a1d1c24709b90e8628a8062873f1bbc03143998f56018a1c8ca2f00c50e3e303806280e701cc031406d80da018a035c06b00c508d611a806284b7096c031425784ae018a12cc25900c501de1238076847708ec03142398472018a1c4c2470be90dfe2ed806280df01bc0314237846e018a1a9c35300c50a46148806283cb091c0f2407180e2018a1a6c5eb00c50986130806284cf099c03143478bd2018a19ac33500c507460e8806283bb077403141e183c2018a14ac29500c50d061a3806286770cec031430f869a018a141c34100c509fe33c830e82b707ec02687530e2605c445f81c105aa0a0c13f86d302b6133a11fc7ad0b2e08fc16840af815e28c21bec9b700c502161ac80850db10dee2a1870686b726b449241818e7a273a0b3c35b0302133a0b1c16702c501462d0805086e7149c06a8a19100e0f9203cc285050601e21b4c63b157a244a1aec19b10d10b96172806286ab0a844c94351853e2d142248314869f0bb440e43378f2e0d72197c39f10390cae1a7806286330a1455a42fd8e5e018a17dc5c30b9e155c0efc1df00c509b60f1858f13e50956253893084271e2c03141f9911a018a08ac5e300c502e631686330c5e185c43d8908815b17f44a289730d3a15f42fe8429085e143428881f880fb0bb402a40338d7226d200ec01d00660bb402a8033012e01f42c3896680fb007401986b905da015403e80b9125d01f60fd8033003a0bb402a807d078a0eec36286b9022a191c464890b01ce123c537860d06ce1e1c37180ac80fb00cc00e86b90d8607ec30b80b90aea0b1c106842513ad0076019808b022a03f40fd80330c2e02e410981f1058e083430c85830b0e22a40788275077622cc44e8661114a039c10888a305fa122c56e801d08e602a405b878710521b8c3a1810d139e05fc4478337053e0b5c53a8b930022049c51d8af9061a01f459c4211895a059417d4115806609b408a870d03ea0be4458411584da00cc08a88a90b06022a08ac26d0066084412a80b9022a1482136c033042209540fd820d05ee206c2c185871032203c5c684ad0d72059412fc2f9103d084612a80330422206c17b808a8423097c12a81fb006602e40f8820d0b06161c13686c504220bdc40c42118c2e03c42fc82f7058e09d41dd8815101e0fec108881684db00cc0fa88a30c9a015212fc03301722d0a12ac0330c32022c36180328423143424483c0841f039c510848b1345)) (q (ReplayFast.packedGroup 6 0x2e144f1846900b605963fe829680b7231404484c8804b0664457810700b600940b489190b061f82012c199004a041c02d84a7115e15d410686c7124a160c48c878d170a059414c4025833200920f1c1731255057e16f88ae81f328443c64025804a24ac0cc88af05d612f202dc199115e0094495830f020e016c07c83a70f8e1e3425b85c3081e284202dc199004a24ac08389250b0624643e3878d00b618dc2db815f07da0e240ef84bc82bf01743e4802906ea12f202dc199020e24942c1891900b600940af892a82e70bac3b8415f8f8e14e40af8641088210ec3b8415f8a721dc41368a72816706ac487815e804b016c0cc8107089615d405989250b0624641d385390f8e1e3406486ab068e2c2c2a68025087e1df43db864102bf027415d89b0816706643bc405b833222bc083857502e6016c0af408989ce143424780e7089229bc4a780b301560d9c3c7879b12861b8c11f405b8f1a016c06781690531016e3c687c7074e151444480b90c6218bc457844b061e078c49586ab068e2c2c2a680250efa1edc14b80a9103a29c40448895122a016c0d441e38f1a170c3e383a70a8a222405c86310c661a1c25e82eb03be07540f1881d171628445388a6f08d222541ac84b5065a06520b9c62f033222bc08385750af215f448c8925139a177c495862f134218c413588570c8e05ca135c49d001a0b643b84199813e06640838113079a0c3c106857d0b0609ac36282e105da1ae40d483850c8e0a3440f4385822612b421e853e85c70e9c5c685390f8e1e3405d81e1069a0dfc3dc8397019a283c486809d098a2562135c113095a22a401c8b8d02ca2bba103c8ad0b0e2272083c107029a107c10386471185081e20f8107029a161c103426586fe13d20a6c8d70b0e2492083c107097a107a098c0ef087a053413280a708be2542083c619042a1b1c187847d013e2d2c2ba81070eea07545c5880d07661ee45398b550a720b8c30c8215041a09ac02d889505b2222400e8385026202e21c2c641029a229c26286a1078e11e4232426b813e1dd440683ad10ce0b9c30582d9043f09ac10f87e2820f11f404f8b4b0a72186410a830f083e15d42e181151422118c31484ef0aaa134c27b8385020e21ec06a8683063f0c7c44a41078a72027c1e389090ad215b42a281f1020d035621f88d70ca221ec13284c5135220740b5804d01a90e162aa845f070a0b1227bc09f0ee113be2e1854f081f1dc40f1c43f0a72078c0ea805b14e62e2c44a8469063e135426286890c820a743e280b9081e2222083c09f11120c3c363850d12c622545c482eb065a0a5c40e82c509ce02a422440d588ca1fdc05480d501be0a5c2738185020e1a22269c47d083e0ecc5398770897b191c0d4447d91a6027c46b85851231107e23e841f0b0e258446b447d8c3211de04f847d042911d61d58394860b13bc14b422f8a2e2154269416389e6279a090c305060e08bc090816288c7027c36388ae887323e40738884823b0c145838229023910965b48874812b0e2c04a43e9913a0fa445843b18c7a15441d88ab887470e8c45643e9860622b21e1c0d5052d0ede21e849d10ad07461d3816903a10ea61ef884482c70fa4393415d82c60574567437391b22ac4485434183f61a3438d894512ad044e08982f7078622c2089c2f70225032e0658296861f0c3c43c8a05125d07e61a08296820703240fc40c1874e040c0608441152d0d461918025052d0cd627b829686070a142e7830280cf0a140df8066832f065c14b430f942e22ca181c587148d0a5e14b882e845707c411542e5839e25dc11b82ab02921b5414a826085ab0a8441a42bf888210ea15bc7b9152d091e21f824682b710f44ec40af809a02bc0ad429790520bb402a86b90c8e20c2101c2030f6109f62fe857d0c4211743d8410f89321bfc08742398fe60c4210fc4390c55074605d82e4838b035c27a863d07d505d615180c707d5038e07180ab0211027e30c86c3011502060df818506461ada031c54304721702030c1df068e155a004c00905da228c03086a505da2d7a030c00905b60bc4176887d0cde19b433182ef00c602a403088b3114620e40fa808b0102125425e882909c206142498449113a229409687850132027c32d8481151e17f42be81fb07761e8c2b1412d892a00ac00f83e307ce0eec1e2842109062a442d3406385da0024451806303be0a6a031c00911460a6c00488a300c60b1431e8645116219b41db41298b3a27ca031c32b16bd00260308009062e0cac141830f1162022c0fa8829030a139c031889d093217245928a011152170c3c7879b03be135c4a1894505b615ec43e82ef107201344ab89ed0c3a2892031c0090506018c19588b1057a051a031c2bf0013018c00480610d4a0712031c2ed025204fc1ce80090c9e04b410f8af505b60bbc3528061011607d4458883910fa229444e848f01ce10a42c3804d040a20a41ec87690dc604340bf806302b2077c137413f8f4e083c234412980121a9403080a901ae035409482ed011607d445882c110520bbc0c284e7107201cc44e8147059a24c2039c073140104a606a80a900c2121c25682ed011607d44588829113a10a41778185113e20e4039c7051611002609f866f00120adc54d4009884a0cac09f86630cde00244c686371296083a004c06105da) (q (ReplayFast.packedGroup 6 0x1b8c39587250f1e094412981b7065204e409e844c81371c344548009049a022c04f809b06ea172c1d185768137022c2fe8001114612b400488a5054e10f4177883904060c6202bc1010df500de240802b82f612da008cad90f1d001e00088a3095a00e41d3859d000e00445b689a1006e11ac23384c3081204ca008c001114612b401c88b1074e18bc31a863d0a7a2a0c4a5808e800f167400088a3074e12b40b4800707c20f2c11083b709e600dc091853b0aa9001e00088a302d216741d384ad0866048c29d89a1006e14d4235400196c6001c00088bd16bd000614c800705e2112c322819d11620ce434b800106e9001e16d800705820bbc14d80070136185c0fa844b0b1a14e43ba891b080a00ac02b8011078a229432288b1014a1c32008c5390b1a185c004809f029e15a412685b30711001e04d81f50012112c045809f05b6001c17782c510720a8c15083a30f0a0a6c057858d0762246c44e8861040e170c1ce8497009a0eec1ea87690ec61c943da821b03e20abc0784007856a001c53a829a800f0bbc0da82db0136185c00484890b1a14e445383bb05320044004809f10720e8c0fa809b0116058444e880503ea229404d8539000e185c225864511620296052824c815f0b141aa863d054604a43c2409b813609345af409b8136022c17788390c8a22c43b98a6501d9026e16d8297011607d424a80af00120bc404f887d044a229415384a505de20e41d1857d0c8a29940fd86491162223c13188a9053e167422e84e1030a02dc04d82c514ea06d42228217151e1c8a04dc29f089604b406d809b03621d7a22ec29f0012117453a82c101a225ec44d85e70bb221dc221812288bb0a7c3af8127036306c418a429786ea19940fa8009011622643f5870d1162072c07640bd838e02f425140af86ea0a5c045889d0af607d4004809f11321fac126866507d21ec43de89430dc61c9405780ec852f0bbc41c82db113a07d4004809f0746022c43e81fb02e2117438d414f8a72163430b809f0ade15a43f3827708fa16cc0a741338266141206dc13301b50676099819c80ef04cc03b415182a20a5a0aac155052d055e0ab829682a7054c14b435386a60a5a036c06d052d01be037829681a7034c14b40d181a20a5a27bc4fd052d0cfe19f829686630cc414b434b86960a5a1a1c343052d031606282968187030c14b407180e20a5a277c4fb052d137627f8296825704ac14b4125824a0a5a093c127052d134e34d8684801b1a6c00644b78d36147a245c69b0b5111f634d8614861f1acc18744798a3a0c3a1b8c371061d11d6358830e88931aa4187443b8d5e0c3a21cc657061d10d633e830e883f19ec187440f8cb20c3a18ec67f061d02be24b80ae823b0c7408e42e38afe1c4a098c2a9026109a630b82e280f309a403c432385561372172c0bb05c9019e19180668633160c18c43db81760f6a1fdc63f10a5090e319875a81430d6c05041b18362090a1f7c683128d04be155812e84db14e413643df8a761aaa1dcc00915fd0e163dc893c84eb19d413a42658a760992123c29f048d0dd617783de8677027c50842fd81920bf2078c61701e10bfe00481f685771dbc3e442758bb22c0a060c369018109ce46b809f11a909ae3dc8640841f207404f881a8417231404f88c0829b13e4281405b817e02c42df401d803a083c0d4805b124a05342be83a70a72195c3e3820b087e19f432080b30efa2da2059c1ab08961f4c059420b841e06a402d814d124a15f4105878c841f016c00e8575124a05342be87c7154e14e432b826d0f1a2d540ef87b9171629cc3e4867311c60e22100c3ef0bc106be19d829683431c64100419982d2129c1d384350b322bec4ed80cd0bc218ec0b140bd8a360c3a00bc0b5017a005c14b4159816a2452085c63f041d041e11b8314812f056414b405b85fe0072012c64b0351007602d8025003a113a02dc05b0352025c00e80250b0623ec135805b813e0bb400e88ad0b0622a200ec025003a016c04f810b0c8a007402d89610b0e2c7a02dc01d004a23fc0a6805b115d007601285750332068447f82751112007408383750c9a06a445782bb04e623fc40e888901ce122c1068385035e15b41dd8ae4870b14e41368a73070909ce29c826d14e6207444488ff077209cc1c2c31301920e121dcc53904da29cc40e888911fe18542dd85bd06260e1618783450d7e0b4c5378a5311290aee29c83cd0a8e24241dc882104ee0aea1bac1a1004a23fc13581a103ed0aee30a85b3041a1f8c3ba41078342041c4574275834209d2152c2d9035109d601288ff115e0b6413541a1833215d4106809f0c2e06841e284a507f60a9432e87d508e9068613a80251146068414cc70d16bd068613a88a50226202c01288a30332185c29c830f0c8a22c40d0805504da029628682db10fa29c43c08a6f112a199c14b8359168a029446f42758332083436282bb05320094089881511f2123c04f830f041a0b844428275087200741dd82cf14f2183215dc09f05c20fea14cc64d00f906662be8215033200944ce870284d719340d4423f80be24aa0ccc57d124a0854083c02511fe016e35e8312804b0c3c2ba8107033222bc01285790afa2464492805b035208fc353892a847f0c3c3b8805b874e276c10682eb0d7a2a9c40e892b17160edc1e589090d46) (ReplayFast.packedGroup 6 0x4ba012c48f0a1a0c2c0738056800f080c126808b00d6002441382831112001c128892b0802299444a84df0cf20a7c0a683811642009413f400780d6002444481b1049a022c141828904a224ac003890914e229bc44a835909be19e414f8b2104fe0534012c3cf0bae08ec02e4007849a0a24045806b0012100444481b1104e001c0c282ff087a194405288d70932013401286fb0ec21e3c3e7810d14c60eec07f4025887a1944012889500d60024126808b0d7a209c10685ab05060d5c22386350c7a15044a5845102790096035829f1156042c12340078116056c00382d90049001e07a8027049a0a2407a806b0562001c157815b14e204b4012413f9082111c24c804d077904b615884f700d607e400483c3121204fc1c68a290259009e35c8888800f13dc0fc88950cf2009c149800708da09dc057812b070605ec0ab42b5860a017207ac25101ea24aa158c687042a2c5c47f406d80da1b62157c06b0362080a0eec1271641023e0fc808f073d03460ee80d105890a3e092815485130a2404541fd870a035c0fe424780d60cac33c8293048e252c1474135897a0c92088c35f009a1244073811114421cec3a0874713ea0c1c09a810c85331b143f0428982b6190c0ca427d851210b213bc0c5053108e65268037806e11ea10ac64902b5070e0958238834325f41b081a083070ccc4cf89e9030501ae101808b05da01aa03ac2f5011501ae128808b12561afc045827d0352056c03a82150c3201ac13b81c30b960a14175826e854f26ec4c387be833b01f4045412f84fa0d7203ac07501eb022c13e807c80eb056c321808b0406132407a824d042a022c4958203089e1afc0ad82770b060a143ff88c500ea0f342e5819d112a19e409782eb12122074286848f01ce061453788b706ca0d9c267830901561e1c524419d858e03d4126808b1256113c35f82a7103a29c40ce40f5849a0854045820304ee0a140ad85cb0bfa03d426442a7854e022a13bc2b101150676052890880eb094403a41958d7e0674495407580ea06540cec6c5011506560458075064904e6410819d082e09dc23e40758116080c176824d0116080c1a182af07860b6448e844b042a18644958377027201d448482eb0d3220742918a6f14e20d6444a829f032a0e3402e840d012d0abe04589a705da113a10ac203042a0abc2f842b1904e080a157c25108ed0aae47f8487091e27ea153c2eb04050a761e184ef075e04fa14dc8ff12122cec24e88ba8533034c3c4429783ea24aa07fc0df01fe265213ec64b02b509be40e825d11ad064631b8435083e01740c884ef08d1098e17688d684b710ec224892a84b3094c35e85f084a724ac04f892684a3190c0ad424d82b6022c10181f50c860bb4495422385da022a108c2e90751081e06180d107e5080e012815a83eb1124045410b80120cac2a6884908ae042a0f3c39d09aa1e9a0e3c845124a06a425888d68277039c04d8491027506c600482ff103906be0388154835b061439a41a5835e0544188840b00de1fcc280415b82b621bc0d289d6804301b404b81510256049c2808399004208dc0d6408f824a023a0d2c8a90d7224620cec5b50b662082003c2ab000d02be09580af02aa1b640bdc25b061905862cf821c82b7056c48c40ab8e4a1b8c0db899b015611320adc2ed1151053e24d890880d7249448c858111ad0086035840907fe00841334147824e0c4209ec28f0d3104e627b83c3145104be24e82230e4200aa096c26f012d04a6093815282471184593411d86be0472080c49b0ca21162076c62f0582079c230855481b710e431a8435083e03342b440d9863e24aa052c49d014900ae0ad802b082502f641381a8804f1ae401340af80da0552047c15504b20c32045c001115d013e06586c08003009c4588001011d00e61f183e1009e10da003c1af046e04bc095831480030dd40fa8009004e22c404588990fd600040e386170caa072c43e4001804e22c40a381f50072001c44e804d011615f4004809f0746009c16d887d03f6000410d871f07d100061e4889d0012027c1d180271162022c2e781f50002228c5a4827d114a10f405e40078002228c15e8007078500e610682f10002228c045809f0072081c2c182db01b222a204dc491146900e610682f10002228c01c809b1152163429c82db015e03661088b8c815f002404f83a3004e22c404585cf03ea22741f4804d085212643de81430e4a0e7457485b08137009c5684039804e22c40fa8001114600e4026809a8073009c4588001114600e404dc89d019e051a01cc2db10fa002404f83a3041a009c458808b0b9e19bc00088a3079a190c454858d0a7219940a783c7087a058c01c888f088e0d7c38d86ed043617e40f880f080730004451843d0a7219bc14f81a510f6048c2628b76806307bc073850d091e11c2013c027049a0004451808b03ea00c401c80c9095a127c254889d114a0f1c55886170b1a14e44f1856f168a0a740f8888f05a621f2018c1f50e1a00c404588a900120bbc06c883880631c3404580091152172c0fa82f1049a0004451809f113a12b404d82ef107211cc16d83a30b0621f401888a5014b10f40ad8413117605ec2d184b680630ac434388990fd614342478a6f01ce29c41ac836706ca22dc4478773061200c414f827f0c1a1d3c113878703de)))) (q (q (ReplayFast.packedGroup 6 0x62e0c5800684eb09d4003401d803a001a15ecaa7000d09a6134800685770b9400341c5838a001a0bac175000d0306060800685730edc00341d183a2001a15ac2d5000d0186030800683c3078400342b188aa001a0ebc1d7000d0abe4ea800685570da400342a187d6001a14ec3bf000d0a6e1a3800683bf077c0034293883a001a145c415000d0a2627a800684ff101c003427d87b6001a05dc0bb000d09c643280068427084c003426d85f6001a12ac255000d09ae17e80068207040c00342659382001a128c877000d07360e68006849b0fec003406980d2001a123c511000d08f6427800684671e3400340c98192001a0b4c169000d08b61b780068457106c003422188a6001a078c0f1000d087e2788006842b0f7c003405180a2001a101c403000d080635d800683e3180400341e793be001a0ecc591000d07561388006838314e400341bd859a001a002c005000d06ce3e580068347163c003419f8f8e001a0cbc379000d064626b8006831f1634003418788de001a0c0c91b000d05260a4800682f725dc003416d82da001a0bbc427000d05be3fa800682cf2e14003415b971a001a0abc825000d053e4838006829b2134003414596aa001a0a1c96d000d05063348006827b1dac003413b8442001a097c2d7000d04b61ee800682430514003411b8ef6001a08acb0b000d044652c800682172784003410186fe001a07fc555000d03ee1d5800681eb0d3400340db875a001a06ac3b3000d033e2a98006817b155c00340ab8ab2001a04ac53d000d024e29d8006810f0454003408383b2001a03bc3a5000d01ae1d3800680b3168400340578b3a001a013c177096d006604581a9060224ac45780bd0352006402b843908ea24940138283065a22541878007050a173c18b88890ffe00741068539089606142738b25037a07fc46b87c50fa210bc1d387c70b1e2a9c4a187250586229c40289f70bba06dc15583bb121208cc0558166804f11d4492830f000e10e400e8539004e0c9c2e78285037a2c943e688d70e221e343e3858f154e09b431081d30f7217e432082bb01b5009e00384e7030a077c3e388d700e602a40134057800e0064444801d0a72112c02b831705060cb444a8059019e235c0888b3b1212126c0358b8b05860ae414c85490f7a1f443ef85e50e66260421084d50a0e0e1c29b406b800e033c44486dd09aa0a6439980870f8901660038889003a083404489090172016446b858f154e201202cc00709ce06141af87ff01fa14e40b58ae10a160164223858b124a173c5924059809a139c0c286fb0e161c6c3c787c500d5015e003888900321ffc00e820d01fa14e422580d5019e235c02680f501522e2c06b81a303aa0a8402c80fb064e0a642e7828501062cec484849b00ae22541af854906ae1bb43de87d10e3617ec13e828b0bba086c08f84e9030d015e5c582a1018e03f402b807681070a142e78327009a1244073809b0df61bf438081ef08322524388828b04fa18842fd851280ef001c24d843d0ca204040b187f50199015e003861917160a840ea80d7019e235c29c83ed07ea13ac21f868300ee14541c4805705aa0e7422f87751212159c24881b3028608f4210818f0126025404140fb800e2e2c15081d50346035c06788d70a721344166892501f62254190835f0a92044453687d10fbe242405c828b130227e424d8507024211fc3a480df030103ee00382e502de1a0c1c083ce81eb001c06788d7009a222407a832705320a1407d85b1036a0b1414f8a73112a0ecc088814f144d03ee38e8723129227d439984d502761b7448440f5800e0d540ba83eb0f12071450584eb172d0356003888901fa14e4225818509ce022448480f501522e2c14d81d50542235c03989250b1613443f6819f0aaa0c9c2e1845f01a903d600387ff1112022405c890909ce061400e820d01fa14e41db88d7009a05ac0138327005624942c580f5112a0d7c2238ae10df61c2c38d878f0f8a142c035c041028222fc21186890b8e16fa013c00701fa05ac1aa853909a205d416b89250f12225421483b306420bec3ca4019800e03f429c834307860d5407c8019087211d4035892501b2009c46b804d061e00ae00388d7050a173c00e826f02d610a40da81ff0286079c1624027800e10e41e185390f8e09b40c881d304d50066003834301f20f0c4448019066a065c36e81531212046c0738187112a0a7c0938b568033001c013888901f2007407e844b0032173c14280ff01b22254538835f12121bb401585fb11ae09bc026842902d607040ff814309b2138c07d40ff800e03e4142861907860d5400e829f058a06d45aa826f0882049c3c682bb16e20e2207cc00707860d540ba83eb0f120994505829d0569006600383c306aa222400e820d01fa14e4492858b09a203d406c889514e2242405c802b088e235c37d871b0f1e01340b58a03117e00643a487470e7a1f5c4be822b14450066003835f124a13443ff814b060e08b411480190e7a1f64511841113010066003811b0b161ffc4be89cf03e2037c07082e70d4212ec1f880190da103d6003858b0a720804268829f058a2d541e082e701f2017419d860b043d01ae003829f063a0b1415f864080af001c29c849b16ee21ea015c00700560c1411040278a8e001e003808b05b2080a003c215000e) (q (ReplayFast.packedGroup 6 0x22bc175881d092a0d1435e89251722135426e806312121efc36f85cc80c70a7c06481c10ca21d7c0a78b45049a182405e4019915e016c03082e911120bac40e86bd000623fc0d18019121214345388a6f0f0222541ac8b210256049c08a815680c3000c4d9405b800608fa027c3b9025d012e0fc8683025606940368150808b0804280403f815204ba016c077015500660168018807b0a6c00181df04560e2c123402d8382068c09c401b9682099a00cc6510382068c1e288a70365000e00d81130006057c00d4003803200b40018348805b07dc00d40038006018200ac449115d000e01e88d7003206a435389250852000c2258351111223143ff80c9038222bc01f8115013600b4422801d037e0a1400a89090a1a013c55b86270bf217ec2e88045112a0ccc34c84d50a9a1efc2e0879b0f22089c39b872b0e4a093c48a81b7026e1bd402d40458a1a0d7c5918963054e1f7c0f984db00c500560018019007a06a43538925050a06fc00e88d7118a1ffc00d84a1087a005444a835714da1c6c394872d0f6206dc10e8067122a2adc0258045016217ec08e85bf023e01943a584db097d00fe00c803d03521a9c49288af11ae10a444488c50ffe000c06484bb09da00fc484850d005a211400e8285009e2adc31385fb0b86174404d86990666225459189630fbe07cc031c73700b62452027c285037e123428687b10f7a1eec4a181ef12e61c943cb80e902ba0584346402d805a22ba01fc01909da22bc44480030036128400a803f0d8200b444a80a9108a0d7c48a81eb0e5900f600d80c1007900fe27b804e807b000c00c801b00d612bc0d1819f03e2085441e8230802b006c0e084a10ca210f403a813d0139000e00c81c105360a240018545007a005411e403789ee0d4c0814003915e070400c829b051208cc14980c9003603f422586bd089209ac35f809b09aa13b403f87ff118a2224492884511ae153400e842901aa22541af8a6d054e242459d80b9094200dc43d835707761cb43b08003036a033c05e8565073a118413a806307a608d43c4803f031a028c08c4003863616b415980a9016202fc233839d07a6012c00187df06c6288c2cd80eb0b2e17e4367873b0de6089c13a40038e861d344be814b03e6000a06ac01904d613e4276829b0326070414482bb0f120e041d0409d803607042508651110600da03fc1c1006206a203ac43f07de067409e83f0805b0bcc00dc01b000200b435c801a805b006c111800105c2097c00d80010876006c1118055013a00b4323822300020bd42e1818f0d8a015404f81c104a6211c0df828500ea236409c828c80eb161c12e402d813a006c1118617031e027c0e08233032209c4016807503ca229c0d381ab078e03c4337843d10f605242dd84d308fa131426583fd00fe2b2c23f409d8036063c30b80010382027407a810105ea09a408580d502921a0c0c080cd114d042e44a822300020bd40c786170d8a070417c888b04a62364423835f027d035606a82f50c2e063c0e081cf06461f9c1cb83ef0199035606a81e1030102760c78617044600043628055038208cc0c88289051609c405d88a701b6265c3dc83bb078e19bc04e887b0292225408786470216222a087c09f1349027604e80a3055a2a6c3fb8895098204cc32383d704a6042e46c884706ae07b2030c1f50033231400c4015887e1ee4090820901760dec00a401b918a006c2a282c7089600641978117115e018416c86bd11ae06a449280b3002e0d440df851881671a1c14d826b064a026c26a81ac8137032427b834b0d31009e154843d013603bc3cc8027014d029606a80d30075026e1f88305018a04c401d401b918a006a030c06b0466067c08a843f0efa02cc11e401b8582006c14b403185360a2416180608037006445786bf003222bc35e8925103a222408780c90382006c4138345003a0a1401888d7013606d40e9826f0b6221ec5168723066e242204dc8af104e00c446b804d09320d1435e8925014a24242868a71112a0a7c16280a90786026c0c28766814b03240e08651087a21ec15a8a731716035408d877d022900c6035823303460af408a8b8b0ef9006e00c88af0d7a2074444810f01920b0422581c103520d4405288d7002e01240ec801b036a0994159872d0062242405c887b088e0ab444a40498352249440e80c9089621140e3801d037e0a141bb834b145a09ba00dc017093222bc35e89250852112c1a887ff0192070410681d9030e0754085839d022a13b400d89090062039c5378a710df6156c1ac8895067e070a00dc43f0382194443d87f3112a0d7c22388410e5a1d841dd82b307a2006c0dd80490342052c38482290fbe1d0c38b41a18e921d1c39e87d7127e0682052c10f089606a41a8881d111201ac119819f014a04540da89090efa00c4054872d0565079e21f849b045d043e160829b052608cc0f381df115e2074192884511ae06a4135804d021e10020f3c1c105360a2411982930582079c05e82c3035222bc40e8325108a235c492826b009a043e26a84f7030a02d408742c38536032419581750d320e54230838e858323143438018857f1a242e180bc854b0cc4095815484a30cc41e0401996d200620cec68304a100660ce88af054a0062003ca1f000d03b6076800683a7074c003416382c6001a0ccc199000d) (ReplayFast.packedGroup 6 0x207422482d90002001435e89250bfa008c47f8495118a1ffc4448029030a138405b800b05d221142be801f050a1bec38d878f0f62010408481b71602139431080e10b8a16fa005c001000a1af4492829b05d2002c07988448053000435e8925068a08445328895053e019c08a8b9111e20db424582750482081c162838103ba0512011c4c9000200141a28023030a009435e8925104e0a1400e868704b623143ff81fb14ca22540148909165629bc37d871b06ce0d94122848f01c500a6002813b057215340c18b8a804b0a6c0188175038a001a011c06b09ee0f0c030846880070014001844880431af41ad4003800626ca00fc0010afa06144a280ad08320394297870508990046042831080070004002800d0006007c49287ff121220740d482dd0a1a123c0108185002225a429684d5015a09ac3968158802300042fe80108043000416e803701360a142e18750803f01ac064843d02760ae432f849d09da13e411c8015019a19040a080291059000e000800d0006001400f89250bfa242440e81a9111221140fd857d06822cac01b86fb0615007e000800d000601ac002813b057224942fe801f0aea15340d48889108a05045328341112a064c255829c803f04ec27c84ed093a08540668166801b1af40024003800a0abc35e800d041a242440e81a9022e0094001400d855e0164035813b093a13b427c80cd0071001600686c5125605cc0024019961e0ada002c00500bd002e0ef839105060e041c5826104ce0df411d80230f12024431a868302ee0172002c00d061e0004016800b07960034253877105d2059c2ba819902d201ac002801909aa13cc49285fd003e173c010401980020034016800b0796129c3b882e902ce15d4035825503fa18ec0e8801904da0a140218035072620740e584c8805b209c3b8400b80020034253816900d6001421e813b0572058c26a830f0ee22204063800700160ea400c85fd0afa09b400f80218e660a14540401f8426017200cc1991249003600682f7001a01f44da8001000a007c40f8185001a094c464880300d612b400c83bb07960ed421e855d05720b8417a82ed08761354054888b108e01542fe81fb090615f454587a50f460d941b387430e4a2a3c4368279008e041426781b90431007e006864700f9006617a815a801b24ac0b9892b00be0064212800d000a2074422890909920004462808901ce07ec2478185003a139c1e6801f112a0c84167873b0e7e1d044a4870f13ea1e5c34489570f5a227c28483f90b5e186c218401f800207ec273832d063a0dc423a8925003e01b4399401f82ea137c1e7878880330ba4212400d92561dc416c805f00021dc4002806b087a04ec15c849d1102031c003800b111221145c58a73028a080c0bd8925081204cc1fa84c7098a12d43208283081e299408388948017020c1164005801a0bdc00686c5001a0bb4006843b001a0154002800b0002094c17082f51116211c0fd81bf050a15f410b8b2b0e3500161c6800d05c20004006800b04a6207c01689011116089448584a505ea0e0400280f3108d002e17c800c800b0004006802d03f2015c00283cb0032002c525850114aa18f402d87f28017003401681f900ae007c10f8021001603741d08127035d008603486830121007e0108153012e049c095806f000e09f40298920800b003401681f900ae194c0e68045000a012c00f847f0982140425b81db025a01ec029401f80ae027c00f400583f20c3411b81cd009e11fc0028480808b25ac092812b096e11fa002c1f9008a087c00280cd096e01c4147400583f202bc26684cb000a0c42022c153012e049c0378396803307e41cf8019024a012c18680f704ae05f42608044803f026456580dd00f603ec00f812d086e0f9a025c1f902a2012c0388500809f05540a9806f147100b602b809f00d612b4027815b005a00e2027c00100d6015c1e583b50aba0ae4277830501a6031400a827d072d003602782eb001a013c4d984b301960cd40cb404f801a10943ff88c505b224ac40e8827123a013c03c8925061e072c0004079801a118a027c82705b2247402786c7112a24941878a65000101de58a8000801b078c0064075800207ec036c1790f89018e031863d012a03441cd400d86260032034c12b06620a940468152801b003447f402d83ae016407a802c801b0004035842505b20d0c1e181430572121c030846909aa13bc182837700ba1ffc40e8827111203e448480930b5a00740fd80e7001a0364167873b0e7e1d044a486e10e1e1c544ab85cd08e2143c03c8217036a0afa006c00106860f0c03082d9053e05bc34082c5001a05141b8814680c3110412640158c6a18f404983f6800701a413b816500d60884234844104c9000600a8001002a1ae400a800300020bb400a4003800600544da8054802b22bc03082d90029016e07d81e101fd002e096800a802b005445786bf00b5019e341832d053e04ac1b540638546030c150403d818604a200cc2950db2023a00ac05b002a016c0648889000623fc0e088af0d7a249403082eb068a0ba401e881d108a1254142801911ae12e42148587009a124c031889514e22424328875f028a019c2e181150c4e110c1ab87b080cf032434c80bd09ba0e7409183d9049a0d5c3b04063915e018c08a812b0cd5018e46b800311fe))) (q (ReplayFast.packedGroup 5 0x6c4444818514ca01cc01f8894800f000400884e7002e003400383270416221c10781fb00161d4c0b882e3049601d4344400b80021264273857f0e361c8c4a2897313ea1e5c294800b12ad001e0008011002e00340028003079200240ef82830362082c44389250112021c0f4890904c2099c00384b91682090c08880bd054218ec5664007800a06c414181df0012000c0ba81c5087a001c5398789017a0a8411b845f015222543e783570df5002e00086030c0a139c0c2802f0016108c58085948023000400680170afe001400885fd00320c0c3d8894512ae247200cc0050686002432280f9033500460068017110e083c24c8011000a1a1c17680190026017a00cc00103f6225406c8b5906be1cec39f82cb0e8e1b840a5824902e1004e0008005078607ec5738909087a01341a1829f058a06d40a289e504a2049c38d87230d42250c4fa80df021a0b440bf8359007a1f04277816f002500460028343000600240ef8063124a03e404381e90021005e1088004801b000c006887e802b072c00488d6801b0014001800d05d6203a006c0010006003441d87f1116a001446b827303960022006c2e9000b001421d800505ee0032008c01b0179003600686c500090036006800500660152006c00505c200040018005013e0f2400680a100aa191c35c8372801b194c21e849f04722b342324005826a00142248424800b2aa4002400b88560622002c8ff000a0b7c0008425019200141638003103a06a446b8117041a10043538ab10166242459d81c7031613dc13b80010cbe10f41e480a500760f9406d8937004e03bc3cc8015099a029a002c8ff0002109400281a905e6000c1e4800b0c322e0c2fe88d7111221145588a650682242459d8895032609ac25082390a9a18cc11d836d091609d2005c401084900162128003000a06a440e88d711fe2114005808101661002005c8ff0d0e000c01b86a7009100160008425000600140d487ff118a207446b88ff1112126405a8185004217f455884290af62cec0058351001a272c31282810ba21714143824b00ca17dc159400d80021ec43de894512e61b8c2af869f0592156a005c0010006235c558890904d60a440eb84d50a9a280419e82b10f1e225422d8356800b000421280c90d0e000c1a58021118a20740d488d711fe22241bb857b085200dc04d80a506a2005c2e1811513961ec43de894312e61cdc03b82b3112a07243f9812b0021000e00186b90009000e00182eb00060b7c0028449035222244d98001000600140358051095e0aac0068845107a249400e81150bfa02f41a081e101760062001c0030d7e0012001c0050006) (q (ReplayFast.packedGroup 4 0x141758005123a0004003830e80030004003825a8003000400b81fb041a001c0028003079210ec23a881d11ae003c4928b491212002447f84b90926090c00582850a560c0a005c0050686000c0ef8063029900260008003000e10ec46b8475124a10a400b820d001e05ac40e800500160d0c004400b8002000c46b8b49121210f4003840f009a231400283c9113e08143cd80df0e4a1214171847903be05b413f805c8013207400188d7009a05ac343800501f20f0c00980d90055001e0058005123a00340038017032a00042fe8005002200241768001000a0d140fd85fd103a00a424988ff004a0a142958ab6801300042be81fb1256207c004804d050a09ec10d4011800a000c131400d800e09640024007800a0bac002891d0002005c006857d0bfa00140088007036a077c2e782850c421ef43928753069d001e0008017001a00440fd8619041a001c0028003002a00240d8800f14ca2b9c44a8909025e017c00080050012000c1e4849b1716035c0de8acd012a09f431680ed03cd0056000801103f615f42fe80050b9e0a1431087bd0e4a0bb40b8881c802300040028003116a1fc400a880e801b001c14c400b85d60012003c00505d6000400680170afe004427380070852002c19381fe80170004003801109ce005c00680050012) (ReplayFast.packedGroup 0 0x45800505b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h58 h60 h92 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3934 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,Z940,(R u101 Z1934 101),Z2815⟩,⟨⟨(R u71 Z332 71),Z4039,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1186,Z2220,(R u121 Z3149 121)⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,(R u92 Z1446 92),Z2376,Z3436⟩,⟨Z762,(R u128 (R u92 Z1639 92) 128),Z2659,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1010 92),Z2011,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4069 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1270 121),Z2253,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z609,Z4160,Z609,Z609⟩,Z1510,Z2435,Z3512⟩,⟨Z810,Z1737,Z2689,Z3789⟩⟩,⟨⟨⟨Z155,Z3993,Z155,Z155⟩,Z1067,(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z470,Z4095,Z470,Z470⟩,(R u92 Z1328 92),(R u101 Z2304 101),(R u128 Z3307 128)⟩,⟨Z675,Z1537,(R u121 Z2529 121),Z3578⟩,⟨Z876,Z1788,Z2748,Z3861⟩⟩,⟨⟨⟨Z263,Z4021,Z263,Z263⟩,Z1124,Z2161,Z3050⟩,⟨⟨Z496,Z4116,Z496,Z496⟩,(R u92 Z1427 92),Z2342,Z3335⟩,⟨(R u7 Z720 7),Z1568,(R (R Z2618 u49 49) u59 59),Z3652⟩,⟨Z909,Z1865,Z2791,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R u101 Z1939 101),Z2830⟩,⟨⟨(R u71 Z361 71),(R Z4047 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1201,Z2224,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z569 u28 28),(R Z4144 u60 60),(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1473 u25 25) u61 61),Z2383,Z3446⟩,⟨Z776,(R u92 Z1649 92),(R Z2668 u60 60),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3965 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1025,Z2028,(R u128 Z2887 128)⟩,⟨⟨Z440,(R Z4073 u32 32),Z440,Z440⟩,(R u121 Z1277 121),Z2261,(R u128 Z3294 128)⟩,⟨⟨Z632,Z4164,Z632,Z632⟩,(R Z1523 u32 32),(R Z2458 u64 64),Z3527⟩,⟨(R u65 Z843 65),Z1753,Z2698,Z3820⟩⟩,⟨⟨⟨Z159,Z3998,Z159,Z159⟩,Z1077,Z2112,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,Z1358,(R u101 Z2313 101),(R u128 Z3311 128)⟩,⟨Z685,Z1541,Z2574,Z3593⟩,⟨Z881,Z1814,Z2764,Z3875⟩⟩,⟨⟨⟨Z284,Z4025,Z284,Z284⟩,(R u7 Z1139 7),(R Z2168 u122 122),(R u92 Z3088 92)⟩,⟨⟨Z509,Z4123,Z509,Z509⟩,(R u92 Z1431 92),Z2349,Z3385⟩,⟨Z728,(R Z1577 u32 32),Z2641,Z3660⟩,⟨Z913,(R u37 (R Z1888 u5 5) 37),Z2797,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z977,(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨⟨(R u71 Z367 71),Z4052,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1219,Z2232,Z3193⟩,⟨⟨Z573,(R Z4150 u60 60),Z573,Z573⟩,Z1496,Z2392,Z3467⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),Z2677,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1050,Z2034,(R u121 Z2937 121)⟩,⟨⟨Z446,(R Z4077 u32 32),Z446,Z446⟩,Z1288,Z2265,(R u128 Z3299 128)⟩,⟨(R Z651 u69 69),Z1529,(R u128 Z2464 128),Z3566⟩,⟨(R u65 Z856 65),Z1757,(R u37 Z2716 37),Z3826⟩⟩,⟨⟨⟨Z187,Z4011,Z187,Z187⟩,Z1098,Z2144,(R u121 Z3027 121)⟩,⟨⟨Z483,Z4105,Z483,Z483⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2322 101),Z3321⟩,⟨Z699,Z1545,(R Z2588 u122 122),Z3601⟩,⟨Z895,Z1840,Z2769,Z3879⟩⟩,⟨⟨⟨Z293,Z4029,Z293,Z293⟩,(R u71 Z1169 71),(R (R Z2193 u41 41) u59 59),(R u92 Z3098 92)⟩,⟨⟨Z538,(R Z4127 u60 60),Z538,Z538⟩,(R u92 Z1436 92),Z2365,Z3392⟩,⟨(R u71 Z740 71),Z1583,Z2645,Z3666⟩,⟨Z917,(R u101 Z1898 101),Z2801,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,(R Z994 u28 28),(R u101 (R u71 Z1988 71) 101),Z2859⟩,⟨⟨(R u65 Z415 65),(R Z4065 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,Z2241,(R Z3209 u122 122)⟩,⟨⟨Z594,(R Z4155 u60 60),Z594,Z594⟩,Z1505,Z2412,Z3501⟩,⟨Z801,(R u101 (R u65 Z1703 65) 101),Z2685,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3984 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1056,Z2059,(R u121 Z2941 121)⟩,⟨⟨Z454,Z4086,Z454,Z454⟩,Z1320,Z2275,(R u128 Z3303 128)⟩,⟨Z664,Z1533,(R u121 Z2516 121),Z3572⟩,⟨Z866,Z1763,(R u101 Z2736 101),Z3830⟩⟩,⟨⟨⟨Z191,Z4017,Z191,Z191⟩,Z1105,Z2152,(R u121 Z3037 121)⟩,⟨⟨Z487,Z4112,Z487,Z487⟩,(R u92 Z1421 92),Z2332,Z3327⟩,⟨Z704,Z1553,(R Z2593 u122 122),Z3620⟩,⟨Z905,Z1844,Z2784,Z3883⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4033,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),Z2205,(R u121 Z3138 121)⟩,⟨⟨Z544,Z4132,Z544,Z544⟩,(R u92 Z1440 92),Z2372,Z3424⟩,⟨(R u71 Z748 71),Z1594,Z2651,Z3689⟩,⟨Z924,(R u37 Z1908 37),Z2806,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u101 Z1936 101),Z2817⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1194,Z2221,(R u121 Z3150 121)⟩,⟨⟨Z551,Z4139,Z551,Z551⟩,Z1447,Z2377,Z3437⟩,⟨Z765,(R u128 Z1642 128),Z2660,Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3962,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1011 92),Z2022,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4070 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1271 121),Z2255,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4161,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1517,Z2444,Z3514⟩,⟨Z811,Z1749,Z2690,Z3791⟩⟩,⟨⟨⟨Z156,Z3995,Z156,Z156⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z472,Z4096,Z472,Z472⟩,Z1331,(R u101 Z2307 101),(R u128 Z3308 128)⟩,⟨Z678,Z1538,(R u121 Z2532 121),Z3579⟩,⟨Z877,Z1791,Z2753,Z3868⟩⟩,⟨⟨⟨Z264,Z4022,Z264,Z264⟩,Z1126,(R Z2164 u122 122),(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨Z497,Z4117,Z497,Z497⟩,(R u92 Z1428 92),Z2343,Z3339⟩,⟨(R u7 Z722 7),Z1569,(R Z2619 u59 59),Z3654⟩,⟨Z910,Z1868,Z2792,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3945 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,Z964,(R u101 Z1940 101),Z2833⟩,⟨⟨(R u71 Z362 71),Z4048,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,Z2227,(R u128 Z3186 128)⟩,⟨⟨(R Z570 u28 28),Z4145,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1489,Z2385,Z3451⟩,⟨Z787,(R u128 (R u92 Z1650 92) 128),Z2674,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3967,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,Z2029,Z2908⟩,⟨⟨Z441,(R Z4074 u32 32),Z441,Z441⟩,(R u121 Z1279 121),Z2262,(R u128 Z3295 128)⟩,⟨⟨Z635,(R Z4165 u60 60),Z635,Z635⟩,(R Z1526 u32 32),(R Z2459 u64 64),Z3534⟩,⟨(R u65 Z845 65),Z1754,Z2699,Z3823⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,Z1089,Z2117,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z479,Z4102,Z479,Z479⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2316 101),(R u128 Z3314 128)⟩,⟨Z687,Z1542,Z2579,Z3595⟩,⟨Z882,Z1817,Z2766,Z3876⟩⟩,⟨⟨⟨Z285,Z4026,Z285,Z285⟩,(R u71 Z1161 71),(R Z2169 u122 122),(R u128 Z3095 128)⟩,⟨⟨Z515,Z4124,Z515,Z515⟩,(R u92 Z1432 92),Z2356,Z3386⟩,⟨(R u71 Z733 71),Z1580,Z2642,Z3661⟩,⟨Z914,(R u101 Z1890 101),Z2798,(R Z3909 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u37 (R u7 Z1971 7) 37),Z2845⟩,⟨⟨(R u71 Z368 71),Z4059,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1220,Z2234,(R u128 Z3198 128)⟩,⟨⟨(R u92 Z586 92),Z4151,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1497,Z2394,Z3479⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),Z2681,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3979,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1051,Z2048,(R u121 Z2938 121)⟩,⟨⟨Z451,(R Z4078 u32 32),Z451,Z451⟩,(R (R Z1309 u25 25) u28 28),Z2267,(R u128 Z3300 128)⟩,⟨Z652,Z1530,(R u128 Z2471 128),Z3568⟩,⟨Z859,Z1758,(R u101 Z2729 101),Z3827⟩⟩,⟨⟨⟨Z188,(R Z4014 u60 60),Z188,Z188⟩,Z1099,Z2145,(R u121 Z3028 121)⟩,⟨⟨Z484,Z4108,Z484,Z484⟩,(R (R Z1367 u25 25) u59 59),Z2325,Z3322⟩,⟨Z701,Z1546,(R Z2589 u122 122),Z3602⟩,⟨Z897,Z1841,Z2773,Z3880⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4030,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),(R (R Z2194 u41 41) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z540,Z4128,Z540,Z540⟩,(R u92 Z1437 92),Z2366,Z3393⟩,⟨(R u71 Z742 71),Z1590,Z2646,Z3668⟩,⟨Z919,(R u101 Z1899 101),Z2802,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z995 u28 28),(R u101 (R u71 Z1997 71) 101),Z2862⟩,⟨⟨(R u65 Z418 65),(R Z4066 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1233,Z2250,Z3211⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,Z1506,Z2414,Z3508⟩,⟨Z804,(R u101 (R u65 Z1704 65) 101),Z2686,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3987,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1058,Z2061,(R u121 Z2942 121)⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,Z1322,Z2276,(R u128 Z3304 128)⟩,⟨Z665,Z1534,(R u121 Z2519 121),Z3574⟩,⟨Z869,Z1765,(R u101 Z2740 101),Z3831⟩⟩,⟨⟨⟨Z247,Z4018,Z247,Z247⟩,Z1112,Z2154,(R u121 Z3039 121)⟩,⟨⟨Z488,Z4113,Z488,Z488⟩,(R u92 Z1424 92),Z2333,Z3328⟩,⟨(R u7 Z713 7),Z1564,Z2594,Z3635⟩,⟨Z906,Z1846,Z2786,Z3884⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4034,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1177,Z2217,(R u121 Z3142 121)⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,(R u92 Z1441 92),Z2373,Z3432⟩,⟨(R u71 Z749 71),Z1595,Z2653,Z3707⟩,⟨Z926,Z1931,Z2808,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3936,(R u65 Z19 65),(R u65 Z19 65)⟩,Z947,(R u101 Z1937 101),Z2824⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,Z1195,Z2222,Z3155⟩,⟨⟨Z555,Z4142,Z555,Z555⟩,(R (R Z1469 u25 25) u61 61),Z2379,Z3439⟩,⟨Z771,(R u128 (R u92 Z1645 92) 128),Z2663,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3963,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,Z2025,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4071 u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1274 121),Z2257,(R u128 Z3291 128)⟩,⟨⟨Z628,(R Z4162 u60 60),Z628,Z628⟩,Z1519,Z2450,Z3515⟩,⟨(R (R Z833 u25 25) u49 49),Z1750,Z2693,Z3792⟩⟩,⟨⟨⟨Z157,(R Z3996 u60 60),Z157,Z157⟩,(R Z1074 u69 69),(R u121 Z2106 121),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z473,(R Z4097 u60 60),Z473,Z473⟩,(R Z1339 u122 122),(R u101 Z2310 101),(R u128 Z3309 128)⟩,⟨Z679,Z1539,Z2537,Z3589⟩,⟨Z878,Z1799,Z2757,Z3873⟩⟩,⟨⟨⟨Z266,Z4023,Z266,Z266⟩,Z1127,(R Z2166 u122 122),Z3086⟩,⟨⟨Z499,Z4118,Z499,Z499⟩,(R u92 Z1429 92),Z2344,Z3341⟩,⟨(R u7 Z723 7),Z1571,Z2626,Z3656⟩,⟨Z911,Z1869,Z2795,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u101 Z1941 101),Z2837⟩,⟨⟨(R u71 Z363 71),Z4049,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1210,Z2228,(R u128 Z3187 128)⟩,⟨⟨(R Z571 u28 28),Z4146,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1494,Z2388,Z3452⟩,⟨Z790,(R u128 (R u92 Z1651 92) 128),Z2675,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1032,Z2030,(R u121 Z2935 121)⟩,⟨⟨Z443,(R Z4075 u32 32),Z443,Z443⟩,(R u121 Z1280 121),Z2263,(R u128 Z3296 128)⟩,⟨⟨Z644,(R Z4166 u60 60),Z644,Z644⟩,Z1527,(R Z2460 u64 64),Z3563⟩,⟨(R u65 Z847 65),Z1755,Z2700,Z3824⟩⟩,⟨⟨⟨Z161,Z4000,Z161,Z161⟩,Z1095,Z2135,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z481,Z4103,Z481,Z481⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2317 101),Z3318⟩,⟨Z689,Z1543,Z2580,Z3596⟩,⟨Z891,Z1818,Z2767,Z3877⟩⟩,⟨⟨⟨Z287,Z4027,Z287,Z287⟩,(R u71 Z1163 71),Z2170,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨Z523,Z4125,Z523,Z523⟩,(R u92 Z1433 92),Z2361,Z3388⟩,⟨(R u71 Z736 71),Z1581,Z2643,Z3663⟩,⟨Z915,(R u101 Z1891 101),Z2799,(R Z3910 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3951,(R u65 Z33 65),(R u65 Z33 65)⟩,Z986,(R u37 (R u7 Z1973 7) 37),Z2856⟩,⟨⟨Z386,(R Z4062 u60 60),Z386,Z386⟩,Z1222,Z2236,(R u128 Z3199 128)⟩,⟨⟨(R u92 Z588 92),Z4152,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1498,Z2401,Z3486⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),Z2682,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3980,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1053,Z2054,(R u121 Z2939 121)⟩,⟨⟨Z452,Z4079,Z452,Z452⟩,(R u92 Z1316 92),Z2269,(R u128 Z3301 128)⟩,⟨Z653,Z1531,(R u128 Z2475 128),Z3569⟩,⟨Z864,Z1760,(R u101 Z2732 101),Z3828⟩⟩,⟨⟨⟨Z189,Z4015,Z189,Z189⟩,Z1102,Z2148,(R u121 Z3029 121)⟩,⟨⟨Z485,Z4110,Z485,Z485⟩,(R u92 Z1373 92),Z2329,Z3324⟩,⟨Z702,Z1547,(R Z2591 u122 122),Z3610⟩,⟨Z899,Z1842,Z2780,Z3881⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4031 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),(R Z2195 u59 59),(R u121 Z3136 121)⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,(R u92 Z1438 92),Z2367,Z3395⟩,⟨(R u71 Z745 71),Z1591,Z2647,Z3670⟩,⟨Z921,(R u101 Z1901 101),Z2803,Z3920⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3957 u60 60),Z61,Z61⟩,(R Z996 u28 28),(R u101 (R u71 Z1999 71) 101),Z2863⟩,⟨⟨(R u65 Z421 65),(R Z4067 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1265 121),Z2251,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z602,Z4157,Z602,Z602⟩,Z1508,Z2420,Z3509⟩,⟨Z807,Z1712,Z2687,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3988,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1060,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨Z456,Z4089,Z456,Z456⟩,(R u92 Z1325 92),(R u37 Z2291 37),(R u128 Z3305 128)⟩,⟨Z666,Z1535,(R u121 Z2523 121),Z3575⟩,⟨Z873,Z1773,(R u101 Z2742 101),Z3832⟩⟩,⟨⟨⟨Z259,(R Z4019 u32 32),Z259,Z259⟩,Z1121,Z2156,(R u121 Z3040 121)⟩,⟨⟨Z490,Z4114,Z490,Z490⟩,(R u92 Z1425 92),Z2340,Z3332⟩,⟨(R u7 Z714 7),Z1565,(R (R Z2615 u49 49) u59 59),Z3645⟩,⟨Z907,Z1858,Z2788,Z3885⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4035 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,Z2218,(R u121 Z3143 121)⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,(R u92 Z1444 92),Z2374,Z3433⟩,⟨Z754,Z1604,Z2654,Z3716⟩,⟨Z932,(R u101 Z1932 101),Z2811,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,(R u101 Z1938 101),Z2829⟩,⟨⟨Z360,Z4046,Z360,Z360⟩,Z1198,Z2223,Z3158⟩,⟨⟨Z568,Z4143,Z568,Z568⟩,(R (R Z1470 u25 25) u61 61),Z2382,Z3445⟩,⟨Z773,(R u128 Z1648 128),Z2666,Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3964,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,Z2026,(R Z2885 u64 64)⟩,⟨⟨Z436,(R Z4072 u32 32),Z436,Z436⟩,(R u121 Z1276 121),Z2260,(R u128 Z3292 128)⟩,⟨⟨Z631,Z4163,Z631,Z631⟩,Z1520,(R Z2456 u64 64),Z3524⟩,⟨(R u65 Z840 65),Z1752,Z2696,Z3795⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,Z1076,(R u121 Z2109 121),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z476,(R Z4098 u60 60),Z476,Z476⟩,Z1341,(R u101 Z2311 101),(R u128 Z3310 128)⟩,⟨Z683,Z1540,Z2541,Z3591⟩,⟨Z879,Z1813,Z2762,Z3874⟩⟩,⟨⟨⟨Z267,Z4024,Z267,Z267⟩,Z1128,(R Z2167 u122 122),(R u92 Z3087 92)⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,(R u92 Z1430 92),Z2345,Z3384⟩,⟨(R u7 Z725 7),Z1572,Z2629,Z3658⟩,⟨Z912,Z1870,Z2796,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,Z974,Z1957,Z2839⟩,⟨⟨(R u71 Z366 71),(R Z4050 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1212,Z2230,Z3192⟩,⟨⟨(R Z572 u28 28),Z4149,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1495,Z2389,Z3463⟩,⟨Z794,(R u128 Z1652 128),Z2676,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3977 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1046 u5 5),Z2031,(R u121 Z2936 121)⟩,⟨⟨Z444,(R (R Z4076 u32 32) u60 60),Z444,Z444⟩,Z1282,Z2264,(R u128 Z3297 128)⟩,⟨⟨(R Z647 u69 69),Z4167,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1528,(R Z2461 u64 64),Z3564⟩,⟨(R u65 Z849 65),Z1756,(R u37 Z2703 37),Z3825⟩⟩,⟨⟨⟨Z186,(R Z4002 u32 32),Z186,Z186⟩,Z1097,(R Z2139 u41 41),(R u121 Z3026 121)⟩,⟨⟨Z482,Z4104,Z482,Z482⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2320 101),Z3319⟩,⟨Z696,Z1544,Z2586,Z3599⟩,⟨Z894,Z1839,Z2768,Z3878⟩⟩,⟨⟨⟨Z290,Z4028,Z290,Z290⟩,(R u71 Z1167 71),(R (R Z2191 u41 41) u59 59),(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨Z535,(R Z4126 u60 60),Z535,Z535⟩,(R u92 Z1435 92),Z2362,Z3390⟩,⟨(R u71 Z739 71),Z1582,Z2644,Z3665⟩,⟨Z916,(R u101 Z1892 101),Z2800,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z992 u28 28),(R u37 (R u7 Z1974 7) 37),Z2857⟩,⟨⟨(R u1 Z392 1),Z4063,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1223,Z2238,(R u128 Z3200 128)⟩,⟨⟨(R u92 Z591 92),Z4154,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1500,Z2409,Z3500⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),Z2684,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3981,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1054,Z2058,(R u121 Z2940 121)⟩,⟨⟨Z453,Z4080,Z453,Z453⟩,(R u92 Z1317 92),Z2274,(R u128 Z3302 128)⟩,⟨Z657,Z1532,Z2483,Z3570⟩,⟨Z865,Z1761,(R u101 Z2734 101),Z3829⟩⟩,⟨⟨⟨Z190,Z4016,Z190,Z190⟩,Z1103,Z2150,(R u121 Z3036 121)⟩,⟨⟨Z486,(R Z4111 u60 60),Z486,Z486⟩,Z1393,Z2330,Z3325⟩,⟨Z703,Z1552,(R Z2592 u122 122),Z3613⟩,⟨Z903,Z1843,Z2783,Z3882⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4032,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1174 71),Z2198,(R u121 Z3137 121)⟩,⟨⟨Z543,Z4131,Z543,Z543⟩,(R u92 Z1439 92),Z2368,Z3397⟩,⟨(R u71 Z746 71),Z1592,Z2648,Z3674⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),Z2805,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3958,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z998 92),(R u101 (R u71 Z2000 71) 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4068 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1268 121),Z2252,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z605,(R Z4159 u60 60),Z605,Z605⟩,Z1509,Z2432,Z3510⟩,⟨Z809,Z1730,Z2688,Z3787⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1064,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z457,Z4090,Z457,Z457⟩,(R u92 Z1326 92),(R (R Z2299 u41 41) u61 61),(R u128 Z3306 128)⟩,⟨Z671,Z1536,(R u121 Z2525 121),Z3577⟩,⟨Z875,Z1787,(R u101 Z2745 101),Z3854⟩⟩,⟨⟨⟨Z261,Z4020,Z261,Z261⟩,Z1123,Z2158,(R u121 Z3041 121)⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,(R u92 Z1426 92),Z2341,Z3333⟩,⟨(R u7 Z716 7),Z1566,(R (R Z2616 u49 49) u59 59),Z3651⟩,⟨Z908,Z1861,Z2790,Z3886⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4038,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1183,Z2219,(R u121 Z3144 121)⟩,⟨⟨Z547,(R Z4137 u60 60),Z547,Z547⟩,(R u92 Z1445 92),Z2375,Z3434⟩,⟨Z758,(R u92 Z1638 92),Z2657,Z3718⟩,⟨Z935,(R u101 Z1933 101),Z2813,(R Z3933 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
