import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s1717386 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 126456722931776) (lf 548883) (lf 548883)) (lf 26940786663433) (lf 6107619411) (lf 3211559)) (node (lf 253969) (lf 12953460881) (lf 69825498701915) (lf 3359067)) (node (lf 100615985504407) (lf 69823350956079) (lf 1908937) (lf 12886007872)) (node (lf 53328528777241) (lf 1646665) (lf 8523833451) (lf 11275305000))) (node (node (node (lf 78582687194285503361908741) (lf 13422461000) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102815948431523) (lf 122060287959238) (lf 3522869)) (node (lf 5436219409) (lf 93696104730989123407855654) (lf 53332690051105) (lf 3408231)) (node (lf 84628054252200188107210772) (lf 105015911309471) (lf 15906480301) (lf 10200973336)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 17114710206) (lf 12482723892))) (node (node (node (lf 1368199) (lf 17047347326) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 53332287234073) (lf 3227973)) (node (lf 84672462880915) (lf 35737953542185) (lf 6778806307) (lf 3473779)) (node (lf 102814874558611) (lf 96718788228421268019740704) (lf 16040960209) (lf 92369446043676)) (node (lf 29140078370853) (lf 7315496973) (lf 3350935) (lf 12214362166))) (node (node (node (lf 92919001325701) (lf 15435874404) (lf 92919001325701) (lf 92919001325701)) (lf 11215908654132681342992) (lf 1810525) (lf 3211601)) (node (lf 83572884127876) (lf 8389091373) (lf 130857454854342) (lf 3408255)) (node (lf 6375612447) (lf 46734143692805) (lf 811091) (lf 139648446742556)) (node (lf 56628540137507) (lf 1827023) (lf 3277077) (lf 12482936890)))) (node (node (node (node (lf 1335429) (lf 1597524) (lf 1335429) (lf 1335429)) (lf 89464347826477860678582308) (lf 12544200349672429731908) (lf 3424553)) (node (lf 1187975) (lf 3959873587) (lf 69825498701855) (lf 3408225)) (node (lf 118209782145171) (lf 69823216672799) (lf 7449976939) (lf 14362402902)) (node (lf 53330676293649) (lf 99135754527527676485877828) (lf 8389501021) (lf 102266124582956))) (node (node (node (lf 10000375941) (lf 13422788680) (lf 10000375941) (lf 10000375941)) (lf 97318390292621) (lf 999917878962077846) (lf 3473719)) (node (lf 11879456905) (lf 105015642742935) (lf 106390194929471084095537184) (lf 3539303)) (node (lf 119307280507029) (lf 140200551833775) (lf 61030076833839) (lf 10201096216)) (node (lf 123705863905425) (lf 1794253) (lf 70927023841345) (lf 13422362676))) (node (node (node (lf 40133852209157) (lf 15435874388) (lf 40133852209157) (lf 40133852209157)) (lf 7449600047) (lf 14564384921) (lf 3375433)) (node (lf 46732801122323) (lf 105015911211163) (lf 59930162274341) (lf 3449251)) (node (lf 1286173) (lf 106115624206496) (lf 130857723297968) (lf 102265050841116)) (node (lf 55528894341157) (lf 14832738501) (lf 3522821) (lf 117659958689846))) (node (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 68725987057749) (lf 3375445)) (node (lf 30238247673875) (lf 8389140533) (lf 1071984270166769830) (lf 10200743943)) (node (lf 10805829783) (lf 112163609419970) (lf 8523800679) (lf 102265856147496)) (node (lf 100617059377319) (lf 53331750363153) (lf 3277079) (lf 126456320278586)))) (node (node (node (node (lf 1335443) (lf 1597540) (lf 1335443) (lf 1335443)) (lf 89464347826477860678565896) (lf 1761367) (lf 3244337)) (node (lf 1433735) (lf 3825639475) (lf 123710025162911) (lf 3539297)) (node (lf 1253401) (lf 106115691405471) (lf 15906726059) (lf 15436144742)) (node (lf 106113677910173) (lf 119311039013063) (lf 69826975096895) (lf 13892943916))) (node (node (node (lf 13221798021) (lf 14362001487) (lf 13221798021) (lf 13221798021)) (lf 130303739076749) (lf 48934106603593) (lf 3350935)) (node (lf 14027202705) (lf 12282282134) (lf 123709622460577) (lf 3309933)) (node (lf 720660063086346376) (lf 9371806279240076607646) (lf 13503584176538449985582) (lf 13892780056)) (node (lf 2617548835) (lf 1925339) (lf 3187075) (lf 14362001460))) (node (node (node (lf 40134926016521) (lf 14362116182) (lf 40134926016521) (lf 40134926016521)) (lf 12819226795) (lf 1008925627905540248) (lf 3490121)) (node (lf 46730922074117) (lf 12550750362) (lf 13134568224772871192612) (lf 3391869)) (node (lf 121506572181645) (lf 581699) (lf 129757943038128) (lf 10469629980)) (node (lf 95119098552483) (lf 14832738445) (lf 3293449) (lf 12214829110))) (node (node (lf 7379454317793297612932) (lf 97318390276241) (lf 68725718556701) (lf 3490133)) (node (lf 47832446984211) (lf 8389042205) (lf 57731273269289) (lf 11275395112)) (node (lf 12819095707) (lf 56630687899719) (lf 7986798647) (lf 109962437656616)) (node (lf 127005875364007) (lf 15101206729) (lf 3424537) (lf 13087801408)))) (node (node (node (node (lf 1089541) (lf 17046683715) (lf 1089541) (lf 1089541)) (lf 1044928033423917192) (lf 103367511432038939215052822) (lf 3391797)) (node (lf 3288473609) (lf 11363446580124630417428) (lf 8265145767599913156766) (lf 3457381)) (node (lf 31338296188951) (lf 140200686117047) (lf 68726792429645) (lf 17046757502)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 115457138711704186097745982) (lf 11543543852))) (node (node (node (lf 319495) (lf 15436734566) (lf 319495) (lf 319495)) (lf 1062946280693858444) (lf 48934106505241) (lf 3506497)) (node (lf 3422724115) (lf 31339772813337) (lf 1013431976446263456) (lf 3309935)) (node (lf 972865490711117960) (lf 4362592289) (lf 17114718383) (lf 10201366552)) (node (lf 93469629776035) (lf 6241787981) (lf 3260675) (lf 1015860))) (node (node (node (lf 79791760605864921497911300) (lf 15033204832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 14967087323) (lf 3260747)) (node (lf 83417800140907063963435012) (lf 8389140539) (lf 108203214782563847118798918) (lf 3506557)) (node (lf 990878240020267148) (lf 1630403) (lf 974899) (lf 123155772080156)) (node (lf 1368103) (lf 778319) (lf 3244303) (lf 13087752250))) (node (node (lf 112711552868493) (lf 11879686289) (lf 123709890863261) (lf 3424599)) (node (lf 84023517546408279781031942) (lf 69823350956091) (lf 15638257865) (lf 12214919222)) (node (lf 14966841503) (lf 127008023060679) (lf 8523849851) (lf 117659019165736)) (node (lf 1384489) (lf 8265082710607389065360) (lf 3195163) (lf 12885590080))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885917760) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 31338833158153) (lf 5839151123) (lf 3309863)) (node (lf 385041) (lf 3691421747) (lf 53332690034719) (lf 3277149)) (node (lf 118208171548823) (lf 69823350956063) (lf 1908905) (lf 13422362631)) (node (lf 53330676293661) (lf 44535120453701) (lf 8523833435) (lf 139649252048936))) (node (node (node (lf 10000343173) (lf 117661166649416) (lf 10000343173) (lf 10000343173)) (lf 129205167038635) (lf 999917878962077846) (lf 3359031)) (node (lf 10805715085) (lf 93696104730989123407855638) (lf 53332689952801) (lf 3424615)) (node (lf 84628054252196339615170568) (lf 140200551866551) (lf 130307833036972) (lf 100065759117336)) (node (lf 123705863938193) (lf 876635) (lf 17114579134) (lf 12885426228))) (node (node (node (lf 1630343) (lf 14362001492) (lf 1630343) (lf 1630343)) (lf 4228243499) (lf 15101272279) (lf 3211591)) (node (lf 1220629) (lf 35737953542169) (lf 55531981545509) (lf 3506547)) (node (lf 120409073885339) (lf 106115624206496) (lf 16040927409) (lf 94568469331996)) (node (lf 55528357437477) (lf 14027432133) (lf 3449251) (lf 109963377180726))) (node (node (node (lf 92919001391241) (lf 1015908) (lf 92919001391241) (lf 92919001391241)) (lf 97318524526761) (lf 53332555817045) (lf 3244369)) (node (lf 85771907383428) (lf 8389091357) (lf 130857454854310) (lf 3441023)) (node (lf 4228112407) (lf 55531042086981) (lf 811059) (lf 94569274638376)) (node (lf 88858040197222780681601030) (lf 1958095) (lf 3326229) (lf 117660227125306)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 89464347790445215167578120) (lf 12544200349672429731860) (lf 3457321)) (node (lf 1302673) (lf 3691405347) (lf 123710025195735) (lf 3440993)) (node (lf 118209782210711) (lf 96111964126363120197550110) (lf 7449960547) (lf 15033171975)) (node (lf 87045020344130017658339344) (lf 99135754527523827993837576) (lf 14020102025499227553884) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (lf 95119232770189) (lf 122060220711062) (lf 3506487)) (node (lf 14026940553) (lf 104465886920854) (lf 106390194929471083827036192) (lf 3211625)) (node (lf 119307817394327) (lf 140200551833759) (lf 69826438324271) (lf 13087473688)) (node (lf 123708011454617) (lf 1925325) (lf 70927023611969) (lf 647220))) (node (node (node (lf 40134925950981) (lf 1015892) (lf 40134925950981) (lf 40134925950981)) (lf 12819243183) (lf 15101272265) (lf 3408201)) (node (lf 29139004497941) (lf 12752216234) (lf 13134568226422340206660) (lf 3187075)) (node (lf 88521223397525) (lf 106115624206496) (lf 1071986469257216176) (lf 105563585773596)) (node (lf 55528894275589) (lf 15906480325) (lf 3547567) (lf 123157516910646))) (node (node (node (lf 6198790635083801870468) (lf 17046683772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702697) (lf 53332555767837) (lf 3391829)) (node (lf 30238650343447) (lf 8389140525) (lf 1908841) (lf 10201653272)) (node (lf 12819112095) (lf 109964384813188) (lf 8523800663) (lf 105564391079976)) (node (lf 127005338443943) (lf 12396576851988690042896) (lf 3326231) (lf 12483264570)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 103367511432038939215151174) (lf 3309873)) (node (lf 927837191354318982) (lf 31339638579237) (lf 140202833862815) (lf 3375461)) (node (lf 18143619768341) (lf 140200686117051) (lf 130857723322538) (lf 1015815)) (node (lf 123705863954589) (lf 128107132035271) (lf 115457138711704186634747998) (lf 11543412780))) (node (node (node (lf 7231862348606289805445) (lf 15034081376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792728653582860428) (lf 48934106603545) (lf 3375425)) (node (lf 7674638256168252833928) (lf 104465886920854) (lf 1013431976714764496) (lf 3162479)) (node (lf 972865490711134356) (lf 1581121) (lf 17114718443) (lf 10201235480)) (node (lf 6644097059) (lf 1053962173398220994) (lf 3195139) (lf 15033172020))) (node (node (node (lf 40134926082057) (lf 126458199326806) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 1794139) (lf 3162443)) (node (lf 46732801155093) (lf 4362559541) (lf 13134568226422339960868) (lf 3416479)) (node (lf 720662262378037388) (lf 680003) (lf 1007735) (lf 13892812828)) (node (lf 95119098552453) (lf 8707854109071898083468) (lf 3326217) (lf 139650191573046))) (node (node (lf 95117487743109) (lf 11879686313) (lf 105181121531399715726917660) (lf 3539285)) (node (lf 47832447049751) (lf 8388976669) (lf 57731139051561) (lf 11543085063)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 7986667575) (lf 11274936360)) (node (lf 6715398561535624495238) (lf 123709085524113) (lf 3473689) (lf 109964048269376)))) (node (node (node (node (lf 2483101701) (lf 17047249022) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957384) (lf 122610110881991) (lf 3424565)) (node (lf 5435957257) (lf 1499191) (lf 9371954918371161129118) (lf 3506533)) (node (lf 31338296188949) (lf 140200686117039) (lf 68726792429613) (lf 85772107743256)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 115457138711701987074490430) (lf 11543740460))) (node (node (node (lf 581639) (lf 1015887) (lf 581639) (lf 581639)) (lf 1433647) (lf 53332287332425) (lf 3522881)) (node (lf 10134659219) (lf 35737953558569) (lf 1013430876934635680) (lf 3482023)) (node (lf 10404224882845128286226) (lf 8657575999) (lf 140203773452463) (lf 126454038577176)) (node (lf 1351717) (lf 7315529805) (lf 3285391) (lf 17046683700))) (node (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 35737416622121) (lf 14832853147) (lf 3293515)) (node (lf 86321931657363) (lf 3959857197) (lf 108203214782563847118798886) (lf 3539325)) (node (lf 990879889489035404) (lf 1613893) (lf 1007715) (lf 10469802012)) (node (lf 30239321546787) (lf 909391) (lf 3260687) (lf 109963645616186))) (node (node (lf 95118293049477) (lf 106114751733905) (lf 123160135155916) (lf 3473751)) (node (lf 87421443301523) (lf 35738356211759) (lf 15638257833) (lf 12482723847)) (node (lf 1318945) (lf 7896134315035445444742) (lf 8389615723) (lf 123156577386536)) (node (lf 26940786663461) (lf 5839167571) (lf 3178785) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 139650862661696) (lf 1106053) (lf 1106053)) (lf 57727649128457) (lf 46734814781461) (lf 3375401)) (node (lf 385055) (lf 3557187619) (lf 69825498701911) (lf 3318163)) (node (lf 118209782161559) (lf 69823216705591) (lf 15638012073) (lf 13422878792)) (node (lf 53328528744465) (lf 40136939708425) (lf 8523833403) (lf 11543150636))) (node (node (node (lf 11074084997) (lf 123158724870216) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 122060287959190) (lf 3408183)) (node (lf 14026940557) (lf 93696104703966975552176150) (lf 53332555735073) (lf 3457383)) (node (lf 84628054252200188107210760) (lf 140200551866543) (lf 1957999) (lf 102264782405656)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 140203706269886) (lf 548916))) (node (node (node (lf 1122313) (lf 15033172052) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 123709622509721) (lf 3227975)) (node (lf 29138736029715) (lf 31339638497305) (lf 59930430971973) (lf 3539315)) (node (lf 120409073868947) (lf 12953567408) (lf 15638077617) (lf 10469408796)) (node (lf 55528894308389) (lf 14832771277) (lf 3482023) (lf 13893025846))) (node (node (node (lf 110511187435657) (lf 17046683748) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783085) (lf 68725718605909) (lf 3260753)) (node (lf 85772108734596) (lf 4362510381) (lf 1071984270166769830) (lf 3506559)) (node (lf 6375596055) (lf 55531042021381) (lf 679987) (lf 11274715176)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3211543) (lf 123157785346106)))) (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 89464347826474012186542088) (lf 12544182333624451366932) (lf 3522857)) (node (lf 1433745) (lf 3691405331) (lf 140202833862875) (lf 3490145)) (node (lf 6715326495144419672198) (lf 106115691405495) (lf 109412288176133265261609002) (lf 15033491552)) (node (lf 87046201075363972919820304) (lf 99135754527527676485877768) (lf 2089087) (lf 109962706092076))) (node (node (node (lf 11074183301) (lf 688207) (lf 11074183301) (lf 11074183301)) (lf 130303739125925) (lf 1777753) (lf 3522871)) (node (lf 11879587985) (lf 12752183462) (lf 106390194929469984315408416) (lf 3228009)) (node (lf 119307280507017) (lf 9371810785588751483038) (lf 69826438291503) (lf 109961363914776)) (node (lf 123708011454609) (lf 1794255) (lf 70926889394241) (lf 1695796))) (node (node (node (lf 22541666230281) (lf 17046683732) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 15101272217) (lf 3424585)) (node (lf 46731190542357) (lf 12752216218) (lf 13134568226422340206628) (lf 3219847)) (node (lf 88521223397517) (lf 12953452704) (lf 130857723101360) (lf 13087506460)) (node (lf 88253503491431971867082756) (lf 13758931085) (lf 3178761) (lf 12214632502))) (node (node (lf 7379382255801213173892) (lf 12953460911) (lf 68725987057693) (lf 3424597)) (node (lf 47832447000599) (lf 8389140509) (lf 57731273498697) (lf 10470088732)) (node (lf 14966595743) (lf 112163408068740) (lf 8523800631) (lf 11274838056)) (node (lf 127005875314855) (lf 15101206733) (lf 3375385) (lf 139650460008506)))) (node (node (node (node (lf 1597603) (lf 1015875) (lf 1597603) (lf 1597603)) (lf 1044931881915957412) (lf 103367511432038939215151126) (lf 3326257)) (node (lf 1187857) (lf 3557187621) (lf 140202699612375) (lf 3391845)) (node (lf 13745439023113) (lf 106115691372719) (lf 1941613) (lf 1106044)) (node (lf 106113677910169) (lf 119310502125705) (lf 115457138711704186634747966) (lf 117659287601196))) (node (node (node (lf 73735) (lf 819279) (lf 73735) (lf 73735)) (lf 1062946280693907620) (lf 53332287348809) (lf 3408193)) (node (lf 1204243) (lf 35737953558581) (lf 1013431976714764448) (lf 3211631)) (node (lf 972861642219094152) (lf 4362592313) (lf 17114718439) (lf 117657945423896)) (node (lf 11208532131) (lf 1679437) (lf 3227907) (lf 819252))) (node (node (node (lf 79790579942186610048679940) (lf 14362312790) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 6376104027) (lf 3195211)) (node (lf 46732801187861) (lf 4362559533) (lf 1892455) (lf 3441021)) (node (lf 990879889489084564) (lf 811075) (lf 974947) (lf 10469670940)) (node (lf 92370051022980) (lf 663631) (lf 3162383) (lf 105565599039546))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 84022336846697872777953286) (lf 1564735) (lf 1621353597059760200) (lf 425991)) (node (lf 12819095703) (lf 98531217785703672605851654) (lf 1908953) (lf 13892911144)) (node (lf 8486285992611741450374) (lf 14027399313) (lf 3490073) (lf 12885549120)))) (node (node (node (node (lf 4630585349) (lf 13422420040) (lf 4630585349) (lf 4630585349)) (lf 1044931881915941000) (lf 122610110881943) (lf 3473717)) (node (lf 3288604689) (lf 31339772698647) (lf 1843297) (lf 3539301)) (node (lf 31337759285257) (lf 140200686117023) (lf 13429720636300764741676) (lf 92369177608216)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 140203773386943) (lf 139649520484396))) (node (node (node (lf 1122439) (lf 1695868) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 53332287332377) (lf 3547567)) (node (lf 10403094675) (lf 35737953558553) (lf 6913040483) (lf 3359091)) (node (lf 87421711769747) (lf 4362543137) (lf 9372022478413690945710) (lf 10201563160)) (node (lf 55528088969251) (lf 6241755205) (lf 3293443) (lf 102266795671606))) (node (node (node (lf 92918464454789) (lf 15033401440) (lf 92918464454789) (lf 92918464454789)) (lf 35737416572945) (lf 14967070875) (lf 3342667)) (node (lf 86321931657349) (lf 3959857181) (lf 108203214755541699262988326) (lf 3359103)) (node (lf 2214846487) (lf 46734412161093) (lf 1007699) (lf 126454307012636)) (node (lf 30239724216359) (lf 1712335) (lf 3293455) (lf 12482895930))) (node (node (lf 112711552966797) (lf 12953460905) (lf 1826911) (lf 3490135)) (node (lf 100615582834835) (lf 35738356211743) (lf 15638257865) (lf 12483354682)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 8389615707) (lf 11275108392)) (node (lf 31338833174565) (lf 6107603027) (lf 3178789) (lf 123158187999296))))) (node (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 89462576903014139050622984) (lf 48933972254741) (lf 3408169)) (node (lf 9961593105864873607174) (lf 3557187603) (lf 53332690001951) (lf 3375457)) (node (lf 100615985488019) (lf 69823216672815) (lf 15638012073) (lf 1106004)) (node (lf 53330676293657) (lf 44535120437257) (lf 8389615725) (lf 100067101294636))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (lf 97318390292645) (lf 118761685827734) (lf 3424567)) (node (lf 10805715081) (lf 93696104730989123407757334) (lf 106390194929471084095537232) (lf 3506535)) (node (lf 84628054252200188107194376) (lf 140200551866527) (lf 69826438324327) (lf 105563317338136)) (node (lf 106113677861009) (lf 1695949) (lf 70927023841377) (lf 1597492))) (node (node (node (lf 22541666164741) (lf 819284) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 14564384969) (lf 3342663)) (node (lf 46730922074131) (lf 35737953443865) (lf 59930430971941) (lf 3252619)) (node (lf 981871590655615122) (lf 12953567392) (lf 130857723298000) (lf 100066027552796)) (node (lf 55528088969221) (lf 15906513101) (lf 3514795) (lf 12214501430))) (node (node (node (lf 110512261177481) (lf 15436054630) (lf 110512261177481) (lf 110512261177481)) (lf 11879702701) (lf 53332555767885) (lf 3342673)) (node (lf 1237015) (lf 4362510365) (lf 127558852591782) (lf 3539327)) (node (lf 10805829787) (lf 97926681079912863791333380) (lf 13651140118577370775602) (lf 100066832859176)) (node (lf 100616656707747) (lf 53331750395977) (lf 3227927) (lf 12483067962)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (lf 89464347826477860678582280) (lf 12544200349672429617172) (lf 3178801)) (node (lf 1302663) (lf 3959840803) (lf 140202833862871) (lf 3514795)) (node (lf 7895918115861830975622) (lf 106115691405487) (lf 16040960235) (lf 1106020)) (node (lf 88521357631641) (lf 99135754527527676485861384) (lf 69827243663455) (lf 11543371820))) (node (node (node (lf 13221666949) (lf 1695828) (lf 13221666949) (lf 13221666949)) (lf 130303739125901) (lf 53332287348821) (lf 3277119)) (node (lf 14027071633) (lf 12752183446) (lf 123710025179297) (lf 3359083)) (node (lf 119307817394313) (lf 9371810785588483047582) (lf 13503516619794991923246) (lf 10201194520)) (node (lf 8264866511433774596240) (lf 1925327) (lf 3162371) (lf 688180))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 14564270233) (lf 3457353)) (node (lf 29138736029701) (lf 104466155389082) (lf 13134550210374361710628) (lf 3375485)) (node (lf 121506840682651) (lf 565315) (lf 130857454665904) (lf 109961632350236)) (node (lf 88255274378863047984037892) (lf 15906611405) (lf 3211529) (lf 126456051843126))) (node (node (lf 7379454313395251101828) (lf 106114751766697) (lf 68725718556749) (lf 3473749)) (node (lf 47830836371475) (lf 8389042221) (lf 57731273498665) (lf 11274616839)) (node (lf 10671579287) (lf 1630279) (lf 7986798679) (lf 13087604776)) (node (lf 127005875298467) (lf 14027432081) (lf 3408153) (lf 12885450816)))) (node (node (node (node (lf 873787397950718084) (lf 1597564) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 103367511405016791359471638) (lf 3375413)) (node (lf 2214731785) (lf 31339638464533) (lf 140202699579551) (lf 3424613)) (node (lf 31337759301653) (lf 106115691372703) (lf 68726792478821) (lf 17046683655)) (node (lf 123705863954585) (lf 128106595147913) (lf 115457138711704186634616894) (lf 123156845821996))) (node (node (node (lf 188423) (lf 1695844) (lf 188423) (lf 188423)) (lf 1062946280693907596) (lf 53332287348761) (lf 3440961)) (node (lf 1543675923) (lf 31339772813353) (lf 1013431976714698912) (lf 3285391)) (node (lf 972865490711134344) (lf 4362592305) (lf 16040911023) (lf 123155503644696)) (node (lf 11476983971) (lf 5436448837) (lf 3252619) (lf 15435874356))) (node (node (node (lf 79791760533807327459983364) (lf 139652339056726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 104576584825608357357961242) (lf 3244363)) (node (lf 46732801122309) (lf 4362559517) (lf 61029808365639) (lf 3473789)) (node (lf 990879889489084556) (lf 1614019) (lf 974931) (lf 117658213859356)) (node (lf 94569074278532) (lf 647239) (lf 3211535) (lf 12482797626))) (node (node (lf 112710479126669) (lf 12953460909) (lf 123709890977949) (lf 3408215)) (node (lf 84023517438318590189256710) (lf 35738356244535) (lf 1908967) (lf 1105972)) (node (lf 14966579351) (lf 98531217821735768159698950) (lf 1900760) (lf 11274977320)) (node (lf 8486322024707295297670) (lf 15101206673) (lf 3522841) (lf 13893107776)))) (node (node (node (node (lf 2483200005) (lf 13893173320) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 119311441649815) (lf 3506485)) (node (lf 5436088337) (lf 93694038668630720082395158) (lf 53332690051153) (lf 3359079)) (node (lf 31338296188937) (lf 105015911309487) (lf 15906726061) (lf 94568200896536)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 17114710238) (lf 12214255668))) (node (node (node (lf 1237127) (lf 17046683727) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 48933972287513) (lf 3178821)) (node (lf 10403111059) (lf 31339772715033) (lf 7181475939) (lf 3391859)) (node (lf 102815008792731) (lf 4362477601) (lf 16040960233) (lf 139648178307096)) (node (lf 55528894275619) (lf 7315497029) (lf 3326211) (lf 105565330604086))) (node (node (node (lf 110510650499205) (lf 139653010145376) (lf 110510650499205) (lf 110510650499205)) (lf 11215841098488869093392) (lf 122060556427418) (lf 3178833)) (node (lf 85772108734610) (lf 8389091381) (lf 128108608413863) (lf 3383707)) (node (lf 4228128799) (lf 55531042054213) (lf 1007667) (lf 10469998620)) (node (lf 56628540153895) (lf 1695943) (lf 3326223) (lf 13893058618))) (node (node (lf 918828892453707908) (lf 11879653521) (lf 53332690034775) (lf 3539287)) (node (lf 118207768879251) (lf 69823350956087) (lf 15638257833) (lf 12885426183)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 8389615675) (lf 126455112319016)) (node (lf 22542605918217) (lf 5704933395) (lf 3309861) (lf 12885721152))))))
set_option maxRecDepth 524288 in
private def p1717386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4411b49e98126279e01f80410555279611182ca93c71c740e28738939b025445d4897912e27324f0c2f105be1d224efc5950b16149428a854c93bb101420448978626225c49545fb8bf6021a1c1c4a70706104a0c5c087031617ee2ea86cb0bf5276e046808b066127661f083dd097110a61bc84288c5f18bc04345db8d6e176a4ebc1c50f312756141894293a7116c16649d18fca1fb424287e291270fd444949cf80ea054a4e0c5790b2d26de4db89c086db0d5c1b649cd86260d2227cc4f90a6a153a07dc0db01f604ca305c2990c1608224e5c55d0b1510162b08405099d27261fd840a938f0f8c1ef84e891f30abc156810111f127161b789ba938707a415649c18a9e15441e7850f076526fe01680e2937b0c5c18a809293770d6c1cc49b9839207043be49b786ae0d641cc49b591fa124c2d249b386520cac04949b180c602ca4d7c3e307ba153a4d6c3fb082d26ae0f5853b09c526a60738424934f14d42cf49a583d614dc271447f84fe019c10d4401880211fc20949a38daa162a4cfc075133d268648e8923133f066c0ad45af8d9616bc00146418d8e19024cec23d0541266e0bd84ac9333039c20b4997889e141c03483a0932b14d427046798712104c33a86488b8712a42e18678932721a42b887d29323215c2b987d28c0b1a7c302465d8cba0e92450c5150aa1186621e80d308d2049c4508618931f081c0ec82b2931b12f4277893f12c613324c5c50111dd262614182a4930f0fa41c648d585620abc12988d4930b10941ca842a93071a2c256498187f610c41af840d11b2132a4bfc44f0a0e01a41ce497d88d2102a4bdc50112f3112c2bb49778aba102a4bac0eb01d216da4b9c1c512e30a0c14c46bd83b20ac2335c35f0d79186630c866b11a70a642b2840a8c17234c305496f81da15cc151496d86e2137236bc27504ca024a34cc4d90a4a15322fbc58b0dae1a622f8c6c90be1172e2e585f692d70b0c40245d78bae021a2e2c5c50c1518263648608929f03344a7488185ea0aba108c21106822204304496983b20dbc273496782120ac232bc65707492596450866a92c71a5430346bd897a132a338c4bd07f615bc20686710cd21b7c35e4961820a109a4afc4a10241257621e81870241256e06a895988d6254a4abc4cf0ac210324a9c43b12a525561af88ca92a70d7c207494f8302253a4a8c43f129f014c093494d81a610324a5c5050aa119660f382ac8b770e942dd8658929301f411c45f58d1e17d24a3c8810be1251608282b0928715c40ef82a0911f0d141a6831d111d250601b8039054924fe27781df041124f60ef84f1041924ee1a58493125519d636f867492730c341664937834e09ec1a5462f8bb61adc317493582da02b4049493389161082498c101012524be1358092925b07b4273492b850209b4049465387ea024a126c0ad049a024a2d8c5b10ca60e92494c6cd0b65026604c80970681142e284850b0995249e0b9845d0935166e1fd84148b330e2c04d83888aa7166c2a98598924b15642af8596924701d448e492184aa093410d466d8d9219b248fc56d060a0a8a48ec9170126246e09f83210599245e10f8916923319541d24917863e0b2a48ac325064e024a489c48f0b45244611082d0921f0c8415748db861e236a486c4850b2d242e19182ae921307a4483c31f0555241628388ee92070674098490185ca0b4c3c448ff8dba1b3a47ec31b063a024a0dac21b036a087247dc30d055d23e60f4809291ef227c20648f585d21cf2479c26b043523c617282e90f3523be227857691db09cc10e48eb86f2109a474c88509b9239e44284ce8daf1aec36b48e583ce0ac2471c1ab089a04da470c3190b41237e00b88dd86ae0d641ce48db8622024a46cc6990d7619ba46bc24b11ab05ac04948d38b8a1872468c26901251a563698694919f087410d81b503ad233618982cc87870e7c1ce83c306d9170e2e1868a91970fec20648c9897a1cea2fcc6cd0bf122d645a866a918f09cc13e878a918b21d431a48099012005a461c3f1073d2306383882f01251a5e36486968fb31f6437e8016917f1b7434348bd8242188e31186df0bd922ee04383a50bae1b3432a48b982ee168a45bc2ad056205d4087468d8d1e1a3245ac6d30d111a8e36486a28c5b172c31648b388d6060c25446dd8dbe1b72458c2c7068122be0b780bf021922b624284a891571b8c313c6c90c4d22a620a88a78dc6229636486788c43172c31048a38c32228636985ee913f171c30f489d8376087243cc31910f1226e35e8566913309f40ca834a8b9b021c02c85d50d96173244bc13f0599225603a82388bbf191c2e0c0870b82177a449c075016522460db81f6911f0684049488d833206b40494879863a09f443c8092911720a42d1888b0fe60c4c3ed82df0f5121e6031887891170ba43d4467187f6159a2e3c5c70ce1222616187a88da31b4c36844b787ee12da443c571097a070c0ef84cd09b62216349869f8dbe1a7a441c6df0c45220636486368b6f000c04385b30d9a175a2dac0030b6e16d243fc6bb0d3118ee2e5863a90fb1b4c335487b80060e942da86c70cad21e610d821d036a07da30dc5c30c3521de1fb827f0a9d21d6369861890e70b2411b48718346064c049486f89f607b410d486d8fb61f9c3f0835f08110af615a82bd0e41) (ReplayFast.packedGroup 6 0xd7c27984cb0ac21022538c3f1089612ea4fec44313f91b6633e862a82270fec21984690b161b3c36a86d90cea19b4346840b0226034c3dd4a6f821223aa465c4331195298621e846914c2162a536c64f0cdd29ae15f82c70f7d29a621989c8822711a41fd856b090a25f420a81130951299e18c834694cb26f41a34a63887a25f2530c6d50cda103a52fc275112929761ff840c82bb05740b284a894b7091c120820894b3090432a4a578cae13042da49578d2a21f41b281c712ad1ac616c82df0f450986043861304c1147628e83a50d6129561fe840894a714ac2ca4a5182fa03ac0924a4f80a60e2a526c34313e21b5a525c319055d28ae5158a3911751fc615087f10545292603e83d2948f031c2064a45907a005400580130d85290e10680e70d79290607382ae88e70c2418385d688ab115420583bd08e528fe23184a8806b00dc01a8124947b0fac256464187720edc20744cd8cc61334320836694770fac34684aa8b770f541ec84aa877b102c1de840c88e716ec341847294730d4c1a7840c88ab0ff422a840a8bf7121407c445787fa118c240845682c3057c0b08596831b17ec0c64a378a2a26024ebc0d3038a275a51ac011021d28ce27e857694630ff4231840a945f133c34e869b0c42171c14c856512990c5e1a68347062e1b5a516c41f0561204e3fb881293af10fc4f448078016201a0e0c1c113ad28ae01b8035024528a61b78a278a4a1382512c65b0c39288e24480f894430c0418185bc943b12f427784cc8b630fac2d8865e91bb03342358a1d11b9287e34a864a943b17bc43e89529437161417c890c90371eb440d4a198cea17b250bc25303e928562c2890c9427032406b887a9423164c4538412941f0d7c2674a0d88c6119c32e4a0b87d20f9c48c490d8ad62432504c5bd0c8a0dd2503c57103be13bc4fb495f81da0fec21e86170c3e19d42fa85c712bd27ee0ef89f7897a13724afc6c712be102a4f4c4f306be255a4dbc1c510c5202600588088917122c14c49198902122445d4891809a0614093487987fe102a40dc0150026002c35d4817888e1fca409c0150026002c35f481186f213f4270480f91561652405c4f313ed202600a80130fb1201e00a80130d5d1fc60ee81db129d1e9e28085768bbf0d84207437787ae177c1bb476f8ada0a823a6c07504651cae1fb85508e1309c413189e8891721d43124145828a122c22f422f845e08b40194707828624e2382c285050e16d2378c32305951bb602e80b284cb099413a88db012604fc16746df88b60b42369c741038a1d6a366c283054517f614182a0839f16bc2da85fd0cae14640e741d5846e08cc28f801500160752365c7f70446002c3fb82210446004c35f46c9863621e2363c57313f5005e38680168d871c5436146c18dd61b0235fc7010d7d1aee37b86ba8d8b1c1c40446b78e121ada359c7110d651abe37686ae8d5b1c3c35646a58e321a92342c6f10d0918c6382863086b3010c1ac43b3808222421bfc3df06fd0dee1ef837a86fb0f7c1be437787ae0dda1bac3d706e90dce1eb837286ef0d441bb437586a20dd21b9c35106e5005600a83b28017002c1d9401380260eca00bc80f002d1b0e40b80168d831cac00b46bf8fe2005a35dc7a7002d1ade40580168d67204c00b46af8e9a005a356c811002d1a9640d80168d0b1dbc00b4631900e005a1acc359002d0d5e1ab80168b7f18c42df46158c6218522f5c6310bd5178e31885e28ba718c42e943a58d0a0e92043c685010d000e34280028ba31a142e845b98d6e16e2332c6b70cc91a3e36386ac8bcf1b1c2f346458d8e1912340c6cd123116ce36685b28b931b2c2e4463d8d961aca010c63d0041183631e860c8c9b1b2432645d58da6175233ec68f0cf9194634786508cb71aec352464f8d76193a286c6df0a19115e36f84568acf1b042b345dd8d86159a2ecc6c50acd175635f85668a1b1abc28644578d02115a1d2c65b0749021e2ee80868b93175404345bd8bb2021a010c5c90041000e2de80028b7316e400145bf8b7e000a1c1c435070525d64d789b6929f00dc4ba465587b6195246ec43b129d0f0e46e83c2910f13bc44345cd806a17324fdc43313f503ee0c780fa88ff141423f4a05888e23aa48fc289123d078e01c81e281eb00dc07a41e580720792298c3db0a610fae1ea83ea86cf0d3c1b3452f87b614ba02cc03500b1015e01a805680ab00d402a437780760dda1bac03b06e90dce01d837281f300dc07c40f7806e03da4d2c4fb134909361f1824c926b0f8449a406f807a01ba035c03d00d501b601e806c87f30f741fc410f807e043a086c03f02192246127889083eb01040fa41f3808207ca0fbc04103ed126e1f0849a86d30d5c1b4436b86ae0daa24cc3e109310dfe1ac837e86f70d641bd453d87c614f21bec35906f901c601e8070924f0f8449348af807e22ba501c3f30125280625e84da93ff0c641a549fd891e12d24fdc3fb01da1052494c5e90bb7176c043462f800624a42f2430b8c5e0c2a2d9c5b3000527e602e821293ef0d7c1c549f581ce109a46bc0ad11ad27ce2b1829891371b7c44d426784f2099c04949b184420b2a449c065112519561d2852f0caa1b3435a43d184ae024a03fc063136204e41e8802900fd27c608582ae93df0ab40f4888c93db11642d149eb879e)) (q (ReplayFast.packedGroup 6 0x1e2432947e7833a0d32126c319068e0d14564824c8fb7123c2cf47898a6a167c0bc85a08e93026c04b84aa8a87250c0ef856309b50cc6140892b0a8626d2077c93b0f7a03bc19882b90f411bf612c821a86631fac3f3876915221f5419880450fbe1bf43d082ef13c21e2454f826f068a0d340c8809304a6140c10d43318fd60cc454887d486631f9c3b4827d0fc22a543f287db0fce1da4077893b0f7a1fac3ef86fd068a0d3417a817b02d60cc447e8a9f014e1d2406681270bda17bc441887d14c615942ab82a103b221b410d433185ea1f943f3876901de044449d87eb0fda0cc42d389d1011a094c3f1886d0aee085410d844715e700940364a958fb603bc3f58af1069a1d240bd87e1019a11c409385ef10fa29a454a87e28fb71f9c3b480ef085a15dc28387db087e1f82578c1a506992a56221857710db2a543f3c86d0fd213dc3f34a97863622322dbc1dd03b616da4ebc1ff02451f9e49d87bd01de275c0768573152e21b43f482bf0fc21e843f3843301a625cc30b88830cea0a944b489ac93af21b43f480ef12761ef415f81f902221f8c3f087a10fce034c4b9861f0c3a171c43f89d70fb613f4223837911d629dc210801115df05dc0864a9792761ef414187a090db03bc49d87bd057e1fac2b881df10da2bbc216844b088e1f943f087e30f4203b41418ac1152e0a92577caef09de1f9a577c7a112761ef4141886d03be15c426a80ef057e07e408887eb0dfa140457787e306fe03b455482a50fca189421b887d15821f82577c93b0f7a0a0c0ef857101de0afc3f387e1097a034c4b9861711061a7c15284dd15db039c1b7842690db21b43ed4aeb8ae203b421c837115d6105c2b28561054a280c26e4aeb8ae219fc33d862d0cb60a942b184dc95d313dc4ca4aa5857e2a92573c63b0cfd2b9623e842095c7061c570c43d08d212a2274c53509d12b3654185d69553112c1f88399073e009c03580a7015229c425c845912e927463f585790b1a24ec3de80ef01da15cc20887e513a2243437386e50c5a19f455448bf8b2e22fc254486d89e221b243dc517037a21ea50fc57101da0dc44d6486d81de1f843d087e7087e23da3eec0c701a216ca392c2fd05f60afc316860d041a083c0e381bd04ba253c2eb8a83054903be07787db0a021c9407788ef0fb51f5e2268adc820711242bb40ef8e4a040c3b480ef0f411bee2658a1f071103be1c087eb0df61f5c3ee87e10fce140c2bb842d0892113456687e30fca19a4337886d0cea1a7c327887f01de1fa256fc4ff0aed2b762818576959b1fac224844d0fc61f9456687e095b71a8456cc87d081119e62b881df127a0e1426e41038e4a1fac33c87e308921e843ef86fd15220bbc4f087d50f1206741a3834d0dae040c0bc842495af0bd456ac17b068519e633c87e910da2b4e27b857690db0e0437e841106f61fac22687e50fc211a443686690dba13dc27089950a4a1fb42bc85a714f119e633c837109e224ec3de81df0ae60e043f38ad30fc119e61b884f10fd611843f0846908e21f943a4844d033e10c41fd893b0f7a15cc25a84bb08fa0f943f3835f0cf12b4e25e886d09ba2b4632d866e927724ec3d04acf8d3e29f623e8a7c959b11a44364acb8a862382564c169055d2af60d08191137a2af2200c4ff125903be1af84ed097a15bc1b8866b099e10042cc84d909ba146428b81cb037e091c077493b8fd61f7c37e8a9113c20bbc3ea878904ee0c5c1a281a1137923de1af88f6895f0c642d184af12752b1e18c8ac58b4610741574ac3818604e2560c3fb01a625f255fc023005a0862536ca6d071d2a86550868881eb02dc07a43838d1a0e0c204495f857e257a1cbc397034e04da533ca670632064455ec6d7068922f645e86cc954f18ac313867d0dc62a9a454c2ad05620bd407388a90aa52aee1bf844706f92ae620f84e6956f22d42044aaf8b022aba55ac3fb08252ace1c484d915631a7c3244aaf8b0622ea556c0b104392aae0768aa9886e25bc2b2841489a315842684a1d838a2872553c4150aba2432552c5650aae1fc2509c46308ce284a532c4ed097a2992551c96512b92a8643e840a9163061c4584a658cee19ec34a864f0cb6133c1c581ff09b9039626c86a70d4619f437184130aba29e206fc0df000e0392468ca9f14ca26f40c888d106892a7e0d0827b06992a762358a9b87f6102c2098a9990fa19da4afc0d312be25ca54bc5c70c55236646c840891ef034c47b4a958a061da2436c3fb0fb610c44364a19882a28640904a9383020482540c371150129f653e859e95230ba416c87a0951f04dc09a819b01c51ac635887d4951b094c12a85a089a70d7c279895311b2134a545c1cb053126c654489b10d852a260a082cc950f25bc36c86c6925f09fc49749ef93de0d2a542c28305fe0a8a517c443091e108247bc2c5038a28bc2b1856111ee0a62322c3730c8a195a517c1c5145d0e861f883a09407196c3144931896a12ec2498a02890f26f415682af03e224c2077c8bb0cae121c2da80ef0b352a0e145828d0b652a062b884f11502158c2b089430db2104a540c57103be0aec26e86a90d4e18b433e89430aca104a53fc43d0b861b1a53ec52509b129ee13b834894f315ac2428592945315ac33a86dd082628a42c94a7789ce138412a81f294eb10344b2812294e7) (q (ReplayFast.packedGroup 6 0xfdc1a5825303ee002403681b48837140c13e8b39135e15dc20d844313de0dec4de840111720fdc593441b8a0609f459c89af0aee114420d841d083e22e4085840106960ab458981e9015e024a45cc27d167226bc18a89bd0552086c27380ab0aa22c442a7441d85622cd4215441b8a0609f459c89af0aee107420d82af056210044de8b13015e0d32257c11916a622e428185770f722c7c1f0871505721f4418c84af0b460abc20e845091732d4c5a68b4916ce04642818577161e2c344448b1904f610b45ae8b0716aa22e4599893908d20d7c27684bd139614542a485510a4a02ac10e821b0376076426786930d361a7c2e384db0aae10224e5cb53169a2d2408c8b190a0615dc5ae8939097a22242768b3306be2d9c13d8469085a132c34d869713fa171c36a87a3081216b44e54b4d8a0609f459c83e116992d9e5b3850304fa2ce454bc3e1152d2d9e5a9811916922c3c58688891632140c2bb8b5d08862c1c45c8b3312722c745aa872b09da12f42b7837110ee1454292866b110a13625b2c4170bbb19f42ee4b63869a0d1418d87ea96c329b44a94b5f8cfa1a6a4fecb5301a60ae416183e10d36171c465840f08c211a423889fd04fa0d141a6831906362cec37c888c93fb0f845a987fd161a2c6458e874b160e21c44fe4b5d932a14d41bd8b5b8836167a5a9c7210e7a1cc43758b4d05d21c9a5a6c50304fa27cc591834d02da02bc053854f043606d429a81f6952f09f41a28a9706992c6e58d87a305da1d1258dc2c305e21d2a58cc00d000a003c58a4b17807e01041584b0783d20ca4156488991121fca1cac27100ba0a460e9821c84f71ecc16187fc82332c5c13d82910a0e04641618b07163225e43fe85770632111c1ca4b19968e217a583c5070aee2c5c148827b160e2c6c4b54b07888e1274148811905862c5c1ca831906461ac458f43958a0e168c1f089e7055a0abc54681ed02ee024c1bf810f0932019c00383a906da0fd41cd4119962e09ec14885070dee1eb43dc87bb0f5e25e43d9843d160e15dc3d18447117216b43d88395163224e42d1856f08fa046258cc32315212c5e148827b167e141c5868b1704fa2ce45834b0190fa253213dc2910a0e09ec5808b1905722d345a187c8969b0ae459e8b4b0fa12c661488b0104f62d3458c87af0f722d2e21b85a716952d362838b43888e15da5a0c2df05c21e12580c27b0b1a0a442838577085a111c58d8b40817f02fc5804b41963e2c742d3856b16822cca58dc50704fa2ce44d78b1b055a11fc4de4b1b84fa0e5428389af167207a458983f5163509ee148850704f615dc22587b310ba0b0c3fe827d165d24e63db82c3100109ee148850712f22cea0b7c30d055e0ab40f48b4304f6024c0b7893896931ed416187fe85232d2439e87330e421ce45a9873f169a141c2bc846916b21c9c13e8577085a111c39a848507f60a425acc2e90e412d5e0f68806872b141c2bb81ed08020e5410d48b984fe24bc4d988b896ab26cc04988b991720aba5a9c6eb0e622c1c5a8c727169f23d43904b078a0e15dc2238b06969b1cc437585070aee111c5a6873f0e7a16b43938b07964609f40b6865300ce0fd4583837f073615440188b44969b169c39e4aa1830611ac5504b4b8ad62d025a3c50712f12d06242811987f62d1c08d8119168225f25a4c97b0e6d2d1e21b846909521a1c344867510fa166c08b8a68968b0f2c1b64b438fd60d0a5a0ca990b352cfe3dd82b90fa52cf63e382b90f5d2cee3d982b90f952ce601e804104352cde34386750b352cd60f68aba96671ebc16187f896630bc43aa4b2f96522cb616f80ee965703bc594c30d06892c9e58982b0964b0c64156834b03d21faa591c31b119314e42d048a185e22a7c38d44738ada11cc2eb84890b2d0a46450829111912a8655084a89643086c0da81f691431a1c36784a70b160f9445048c98ad628a4464889a857b0af4391496b92d61eea58fc7b90586200a58ec7fb05861ec258dc9bd01262b241a54b198f920ae43d84b178f5a0ae43e24b0f8f5a0b0c3fb4b0d961a2c3c3df4b0d85862c3258ac6bb05861afa1f0c3e307c2167a0b6c09311fa0d2c0b685a2962715442a782551623143c29e4b0f8f460ae43934b0d857a1e7a585c507161301a410e4b078a0e2c16033821c960716ac4864445830e0b1c2224b0182de043a57fc48d0b4507be0f782b080df01bc09b4afd8266008c09b4afb95f21dac161871c95f30b04162872695ef2bd43b582b50ecd2bd616082b70f7d2ade013836c938f1dc416087f2937f11c453448f7887e13cc47b48b789fe07b44e3892d09c60ac4156804304ae05d404980a9116e03f4082806306f6086c22788d7137e04e2054c2150152086245bc4ff03da24b415684e304ae271c02182b102ea024c2bb880780860ac420f8807116e086410d8007002209c40eb4a9585e20b9c4014a5783da13fc2714807872a0dea3a9c753100d284655b84a681cb0dc42b58435090a03942ad8561142111160298441024d06e6128825303710436009801506b21adc247842b0842111408649d793ae0a924bbc9770b1527ce18c8344818b071414380c50531278625f8a5693a327cc267453b8a760c6c2d049b5820204da0b4c13902d204d249dc241047a136a3f5c1a10fd521b613989488fd70644049465389f2) (ReplayFast.packedGroup 6 0x1e044bc873d12be2172110c8f70fe503d631780f483730ba43df417184420b2c16881710372003c488826704612d9e2bc890c8a27144c1a04b618f7e2d3e141896e8a27061c5a7423196c207520dcc221001e244403e8075002a236c48a82d102e2247419781b904ae08c42894b618442003c0e8874d05a206e40b8809283ab08dc29081d4963f0ba43fd49878892113c1bd495780a2261a3b7c3050edd24460a189108817034c205487981a2255a3dec0c710f10b3e18782ce86871e7c3e2834303421be458f88db0f7a0b7c3e84b538a9e0f1c2a44b1f86861be43e2819112560d121a1cb1f06860a041a643438df21f145a987bd11b60d0c1664b538f0e0b843e8434391b604fc495834296a301ec11c45938b2e09242c94b4d830a01340924b49810e1ae259ec34d068e0a0447e4b3b8f8e1f0c47b87cc966b11342bb497790fa1b444bb4b3385de1f42593c87d11a52c8613e834c963f09dc1a64b1d843e08ca58dc1430599046e08d857688db11b40c18485086a22fa58cc2f50b451a8e25e856d03be13bc26e86a90d4618b43718b0d924a250a311c1250c460a9a540ca810f711c960ef857100a61c945864a818aee218c27b88670a061e04280882909d62a0407386790fa2041439e8b1591ee212a33cc2b7038a12f4141857103be0a9431286290d2a171432d8679099d2c4e1bc8a76944b13bc5124a858ada2a12587c2cd15a20b42540c7a71501289625e857103be25cc51284dc95032a042134b0d83be15c4029862d0c1a250c153893d041e0a2c0e3825d04b6253a540cad306f928e6290851f148905660a1815888bf050c22f445594721152322c2bb15010d461a886449557010402184e4954b197c1f548a98ad622a222ac3d908a9275e15f89d68fe30afc3f8416d87c205b233cc4f10cf129b62b78a6c94170f6450548bd857222f22dbc0390b6d0d4e1a98aa493b315cc55545438ae2150a498c9d9126124661ec891889170ae4245464587b2191208bc439022d235658b88d4818b0b140624a1f8862287a571c5ad15c52b261958ac890db14844364ac1887a2b02554c501155125ce15b897293370afc4cd48cb84e2232a335c4ed0cd5286e088806c8d632a4435844578b06115a404c5ab14350dde01d83768fbf1f7c4044abb80862aea1bfc04306fd0df6021837c960f056c0aa807b02821a924b6c841001625b20dbc1b703e9122e14180d309160a92579c96f0bb318b42ec406b82220f0c022806b14ea02ac4dd4ad184a20cba549c4bd07f60dc4218835f09ba2b442064a6d88620dc41fd84bd09da0d7c26786930d3619d432885c7082e0e2c2068a2d81ce0114061813493fb07641f449f98712127c20449f78d3e0fa24f7c22305a1272e07684371525266e0ef84f115d525b6420801500261a924acc5ad10d524e6402892785d221aa0a3c6370681001e039800700620094113822d059a02cc1e9814f028d233e18682ac9197074c4fc4645890a1204322437b80860dea444c9bd13e2024a37dc1e9063e0ab2375ca6d0811193602e821c84d30d141a382690fd51506288879f057e1d92288c2b9058a1d9a20fc0cd12b10fa627689f6857b13b425e8a0e853b0fa40c484ac84f713b425e896c823f0fa41c740a5853a1372036c06d014a047208bc4bd09da0d7c50f8b5f099d029605285030aee10b403684af0232046c08f82bd125e09ec19681d9022e2d4220ec8f50e4d045e5a48939163a25ac4448b3306be13b425e856906e2045c26e432d856205d415641178d421a9c43e867d1196045c4d642bd96321baa13dc37d125e042c4f881790855047e5878730823710040f6804302350296281857700da046459c80a5023a10040f6811b945a0dea052c503095e046408d83e50149047658682bd0e4d046e2a885410a9d02962818577014a110c216806d095e046408d85250a92145408f872d0e661ce439a811d0e75047e58e8889169224e4599811d86be0dc427684bd0df5046e08e8b1d12d622245a4893902362cca08ec72d0e7e1ccc39c87350e76046e1af856b06e213b425e8ab2814b140c2bb842d00da12bc08c80a50aa20f945a8896b163e22245a4827b12722ccc2d3835f08d213b408d84ad0d121a2c43e864d12a604741c7411b86be047c08d8b60814b04642818577095e107c2288b3906fa01b42a0854f111a0f1c1fc808d011602ac052821d04360cb41ca802d0a460ec4288849b08f61074154815b059603bc4508b1b163d228639e82df0e410cb60da821b043a233c116832d055e042458a86c0865b0cb415482d1124e10aa20fc41f0a92153c1e383f9011a228220fc5410aa2266c0468255083d266e29e83ab07f222860558b208a83143c2a0853d1626023420fc92115e6085220dc5790b4e164a036c5030aee10b413e8b39095e046420d806d0886228459f8b3d083e2cec2d3857913361ed43cf856d0f5226bc1a68345111a0bd412b85250fd616543a286e1019a21f44ac499b88d20ae406987c30f9a254c1af88b98cda298434585150aa20f944cd834c9143140c13e8b39135e1cf439082df114203bc46d8344911b15242a783c7015e0fe2036c119095e106c281827d167226bc2bb845100da2694446834c883f1ee415c87d080db09f420f821504360094036808d10ee0fdc29e850f0aa1107e13e8b130962)))) (q (q (ReplayFast.packedGroup 6 0xe4627b8535132a1e242bb859f06f60e44225849909f2151c1d483b10a462aac133485f8002156443588570f0621944268aa7038a034c41582990c3e25ec2e38ac110bd24c640f89308ed30b7c17880ef0ed20c4c16685a3028604fc24c4af1962a218a577ca8d03e9247638c880510d621a43ba82f10ae21d843e98317923a0c5a553c78310ca23dc426424d91c22c5c12649eb8e2a200c398824d11c126f655389bd13d52af655e886895cf1c541e8868306462b5e4d88395106d2af62b78856904f15c44134ab980862d723e5c85b0ae21f2a553c8490ade210a552c8670ae21f4254fc7c70ae22122521c43f07b926f652188f71379299e2b88766936714041be486190c215c43e649a1934226ca526c7fb0ade2002521c8270ade208a51eca3d0ee213b43bf4a3d89e613bc41349eb8efe15bc3bc49bd90a215bc43049a18ae226824d9c7cf0ae6214a4b1c96310a926862b787c892c715bc43341c1937207043b142e195de1082134c2e104d10a9e17082a683ab0b840ea492f85c22d8a496c2e1167905c61708170821b0b84086488985c22222495c2e116a9234617088d092470b84592491d85c22af2329c2e10ca50cc61708330922b0b8453347eb85c21faa18bc2e1062d121e170848691fb0b84497400b85c2002a009c2e100251b5e17086d68e130b84384426585c2099200ac2e1002923ee17089bc91af0b8446b48f985c226ca475c2e11229236e17088fc912f0b8444b48d585c223e2133c2e104cd228e17088d4911f0b844d0487185c224aa41ec2e1124520e6170888e906f0b8448e482f85c2236a364c2e10d91024e1708092903f0b84438480783a621b23fbc86705d220020dcc1b90fa11f163df857110011eb63df85730ff51e460bc817508491dd63ce82ef10d508ce03e823313d600b40ad47698e8e15cc3ab47318fa215cc42a46fd91e2200c177878a8d0703bc35882d3100519962238a8087a32a543af82e90e9505be06982c312b900062b680010fa215b43418001800215a41e8877f10ce0b842b482e905e20b7c400875d01de2c5c0b743d185c2199408886fd09fe07b449684e3162e0ab4196880707a11bf617080010ad61de43c082e905e20b7c177876b0e821da43b188cf061a2c5c0f887eb14991a0e174834385e21efc1a187468ccb15a40008ad315ba1dfa058c0ab0162086a1f0c04109cd01ae23b845e800300042b5856900d620043fd83e10ff118f647b87fe87c3200c3ff80d3058a07e408885570ab2071447b82990fe6187c1f085c714c61ff2035c56b0ad201ac429884910c223dc4138429888e1e9a035c56d0ad6155c214806a8bff03bc07388fa88530b842b584f70aee10b458b842908ea110c2ff81f111120a042c88b2f10c516461708b17038a1334410805309e6164406587550fd60d322ffcab90561164616285590532187c30e85f50b8a290c09144cd838a0b142ab855901a623dc14c8829104a187c2e38a6288eb208c42188f710a110a616285570ab2111c4bd88551086214442780d3038a298c1f1c89f053101ae16281f902221f243e384f701a62cec223837907c223ac53b87cb01ce002421e806a80030ba400043e186f22aa2000c0010ad60e8e42a83a315010ee64b184ce8747217422188548003000421e80ce80030ba44db800101a6033e174884a8003061c06780010b560b142ac82990c3e186c2fa868d0c6e00d422288910b760d0418083030b2217241028aa50955033e1628559008e033c09388a30531000600082c505d2155c2ac83e10532187c2e383bd1095081625483b90955000612e825b030e16ac162856b0ada15a42ab855905d20b9c19b83e10532185c30f861d0dba17d42e3868d10fe00d42228121024e039c102800107460f8c4a6847508fa21544338829088e10a223ac5550956154c1f5850909990f8e1f1848902ba12ac23a83eb0cca1a0a1f1c5bb0bb61724341865f08ea28f2000c5bb07c6122448c85bd0002179c07c43e38956154c1f5852f0c7a197a1f0c0d310950f7e2e5863b05620ab407382f5024a0d0402286fc87bb0d7c4a641cd890a2a9a001c0030bfe073219ec37108250b861f183dd07be151c2818775106e140440f82e10e622db441742e1907a0f8c1ee83df067a1fdc2a385030eea20dc2a682770f22070c27b883904b2146c17087c507c21eb2170c3e307ba0f7c19e87f70a9a09dc1708790867b0cf441e49af86be0fec242837114ca104a19ec2e90f590cd619e8335117d1f7e07e82b08edf06242e0475383be0a7a1d7c1d316a10eb6144876e874f12144868ad709510b861d683af074e0bcc17087530fbe0674186834687bf0f7c41b498d95ce104a1efc3af074e0f7c29148418bde1a5433543e1856e26321efc84107be0eb41f18a3907c22a7c41c43e18a2a0f82474c1c5056e0832419c4bd06e223a433543e187c21eb22fbc4690bee19aa1f0c3e10af20eb41d783a7143a1a5c36a82e90fee09dc178875315e220cc2d3858b08d220ba420c775108209cc28189ae90830ebc1d3852287c30f844204b6d91ee1eb254fc4f709c109a654f88db04d12dae225844306f5058e0b18120854f099c2908236853f0a9c2ac829e96d3034c234843d0b161b6c36a86210cda234a57ac56b0f6125e657a87a305761e7a488c40d0c5f227c4b942318fa2) (ReplayFast.packedGroup 6 0x19d436e859b01ce0abc17a8b670f71274e36983d093430b9c3ac49838b562154425853b0ebd25ae2d587790eee1d0429dc4850a751b4e369891592721eea369c6d3120f1ecc47ac7fd11270ba442e4861812a024a369c44f085a1b4c3d187b10f521ebc2d584850f7211a41c18b6705ea0ce415784a901ce2cda369c987089e10b436987fb0ff21fcc24288030b4e11a427b8383144e106a1c1c3fb0dc21b9443e867d0705209e17487808da71b4c16980ee8da70b94174812b162e1e6c0b887d90da61b0c03d815b02a604fc0a1847b078a209c02d82670165209e58b8836825704ac27d47d981b6037436147cb81b6037435b47c581b6037436246d381fa0f8229dc3fb079107c60f8890689f7066c45140278aae0d6c0138409073e19b41f28982804b0094018839a89f3000457a87ba87c3050406040558716166402a43318662168a1e4c0d515410e5e1948836855707b4155439386ee0e321c8c3f509f10cc624b809284ab0f2423d4065834e0654049400180ca00041c8839707c209542268b3503560cc44d0848f145e12e41c9837c866306ac59a89ff162e0cc212ac06507c200041c8839704aa11244d0831908922684157803f09bf04ac0808871069509561f0800107220e5c2bb825510c22a7c3e58aa508d214044138a4d0cde140c43f86d3038a258a12ac319162e0abc47082ad0202095404981a715960d2a1f0c00107220e5c26f8a970632244c0008391152e137c1cb8737158e000439985770e7a11a439c85010e5a2934337850310fe1f121cbc4fb0fb21f3c22481050aee2c5c157896111f60e5c1be439187c2299c1c8448787ca0e3a1c8c391090d0f86243800107c225ac39e85750a762b7c16f82f101de1c6c18987eb068d0f86000848707c2224a243c001090e2b4c2218449088e1cdc51987390e661cb439e8469149a19bc27b887f02361f1638e89e312c51eb6435856d0fa1121e0008991122a2c5c243808b034e21c41a6473b892a167a0f9c0ff0269019603281f30f89137e39185710e7507ce0f98065000213fc26f872702061eb226fc1f309fe137c1c8810311e923360cd809291271c8c2b98734904f209c3e141f380ca1f1426f80650a6a13dc27183d10dfa1a0c546817103e521be4e9845e821b002c08647c58f8a0ba455244fd89fa040a42fc8fd10dd0ca613c819b1125019626f806510be23342248329132a15da47ac00111e9217e42f8b1493572c5c47c88d490bf217c27f89050235217e27f89ab10bd264e082842480cb137c4c98b15119a0ca4032837c865311244b04065820a11244a28b17055e0ca447c806503e92a5e39a856f0e75264e0008a9713261c9c533c44915a5264e26f8a9700021074224868307a21bf417483231362299c06e805b13252a9e29a857711de2a9a54bc39109bd2a3e547842f0876208a547c843086a2082533cb1711f20ab415781f10202024a4c9c19b0271137e26f8992949b155c1af843b0811264e0008a331322112456987cf932615a42b687ce932326442b6856b0f9128ce39f856d0e45283e0308afd026a235c0168212937b110c56e499589fe141c1be447f83da10044d2804306f60cb423f809292c715542798a0e923b110c56949158e7e15ac39a44df919a24e42b4856b0fee137c58f885489bf112408289450aee137c21348cd800210723f0c105084e010c1be8945055e1094129817903ea024c032c0110012019454747d9957a15a42b5885289f71cfc2b4873a89d313ec274477b90960b7c3f04769801a0014007871505d21afa2c8c0cf0ff1156616987d88a4701141c540158016004c00a86b68a230f942a644cd87d6129a1f0c53511c109361bb838a800304441f0806d00020f8416287690a2209343c143e18ed20f8448e84cd0a460df42ac8a2f1466258a2acc769099a24741f08a4d0ab22b1c5198aa48ab315dc28184cd923a0f84291837d137a28bc29189bd0ed224741f085910ab22b1c54f8861099a1b4e533877e8b23211442c84cd0ef5156629189bd15be0f841be8427132a24743b481110aae15642c880d314c619cc17882df0c4203bc14c88cd0da6070448a88ae8b231da41f08777153e211c4108319088215dc1568acb151a1642291c769123a1e9c223844b0a4529363b48523123b1da419983e1000224723b4c3e1164a2a5c3b482e90f8a293456283230d612a5e5928575152e0f84000886b154a200c57388f0964b2b7454b4b15949a0ba44b14a9787c21da454b837d137a28bc54b899505d21dac3fc84cd0ffd26f61f089bc952f10a454b4adf807e010c2134ab991f2168c2d08497155714e40494a97932a0f841748a4c932b0f844b185478cca24aa1f0c3e10a8e265427f8577088e00044d2827d152e2ce45ae82f116421fac3b04a3385be03bc189827d068926562a384ff07c200045198447132a24e2553caab16b92a5e435871516b928ce56f854693d72b1c2bb454787c227ac2a34995957226522a3c3e10002151c2238a3293d713dc4b5c535132a2d6c2bb492b8f022bc44144547954e20aa1f0c00102220f842a384af13d625aa2a3c3e1058a00041c8878287c300042a3892b13d613fc2bb852316d60f8454b49eb8e32264446888b692570e443b4485f89fe15dc58b892b16ae10023b4c0011271151e1c8885e8a470ccc4f5824d0ed1)) (q (ReplayFast.packedGroup 6 0x1f1443488490d6521a6484884983ce2a723f0c1e915391f1608087cb0cb20d662818abc86af1ac41bf813511ca03743e586b306ae25fc48442ab83da04144b0896705562394507835889f713ec012c025078513ee27d81368e1b04f406d870c8e3300f409a46d38a0a1b4a386c105027a258447280dd06b11ac607e80db026907c60f88906872f10bc45941f183e2200c3d187010ed603043fc87ff0e1a1fcc35883d1072e1bf2386c1c5100611a42bc85a70dfe1fd408884f30876277454a86890dc2058423e848513261fea0f8c82703e2163e2c887ae83e31c34060858f03e22c5c38c87b90d6223c417683970e891c6617482d310aa03bc217898305ca0e5c3cd41f18b562a3c0f887b50f521ee43d8835f08d212141fd8383081222d454641f1951e170c17487151076205438982d310aa20a44c180ef090a0fec27984c10cee0b9420a879b01ce05c40f8890f0fb2024c0cd81328e1b03042c7810512c207bc1bc813d055e109417a847d0e1a1ebc3e282e70ea91c3606185ab0e1a1ed43d487b908d227044a985c70dc91c3617488290fb210ec54f875e8b1f209c060858f0aed1b4e1fa839e8b1f14042c745c385d2218a2c7c0c10fc22a3c2c78a970f6d163e2c8824f0fee0ba443188290acf0714536453b9366258220cc67312b50cd62bc8779090a16ac3bb84690669100e04a8836827b041409a8133014e228a096c0a1095504ae1f284ac81cb120451f40c18da6039409e88690892215c3dd880505ce1d84060812901ba036c47286a48183113c4158371109a10b406080e7025a26b433b867b0d2a196c2818865097a13b41af827b099e07642c740c191ca1c64552812b00c2030435242b184f62ac41c542a9880602dc20b421383a2084c131827101250096080806911fa086c10e82a9004a0fd446a413d81ca04f4369885b0ffa106447287b305622b9c4d042b1827a0394369885b0ffa106415889a088331124427844f104a0dc4422870d085a039c080812d135a19ec32d850311fa086c0ec827b10b10ac609e870d01ca2a9420c80c1856207a4060441981ca239409e801700c204aa1e4c65b0acd04f6227844901ca1b4c216813d025223941e487a310021fec3f987f9090a24241b8853b0e950f26224842d0b5610643db884910a60fec24283c90eba037406d86b28833113c224842d0832170c484c48501861f1406e80db0c620dc454d84690fb1106622487b10f960f4209ec44f08920394369842d027a039c01f8101025a106440087fb0fe61fe424283710a0623f42cd821b0cf6076432d890888331b4c20c8b1f8fee1eda20cc13d025a040401f80e7089e03942168b1f090a2c9441083710832140c47e867b0436196c0ec827b108d2c9624280e7089e10b42cd867b0cea229432d86870dc62c9415681d9151a20a413d8862951b12142d58a8c964b040401f812d05522a762818a9c963f04b408080fd007e11242818abd0cb21adc46a83950f2a2c561758854957b00fc1548a9d91fa086a09ec44f08921b4c216813d10021fec3f987f906e2289c33d865b05620764484c3e90ffd14ee06a8a9c827b112407286d3085a14ec15782f5027a24243db884910a62af43ae4909827a113c224842d0b870f442acc5ab0f621ea43d78745090a170a09ec2b103d2003455280c1812604f4060453b81ca2394224842d0ab214ec03089088a7716ac35d86b70d8a14ec35742d785ae0b4c3a2490981ca04c42ac88e5162e0abc46b8908957b121454f490992121aec17386ae92132424281821c9213074c47849018f620b9c3ab455981ca23944848558825704ac09845598ab224040028061157a098c0e981e9042524265528909055e0c8458b809295eb23f410e4ae781ba2b9a0c7caa5031d2b9e06d8016957b018406e8aa50262063e0c78092954b018c0cd8130919b063c466458f837608622adc55b0b1e136a54fc46b030616ac45f855d0791236625e835f11b2133a2e1c371030611ac2e18a2681cb1b4c21680e50f461fd43f786ff100a1dac3fe88010892113c3fd87f30ff212141fd837109e2104c33b84c10ffd039607288930f650396369842d01ca1eec3db87650892113c54bc7b10f521ebc24283fb06e22a5c2094a8d88d22a3254bc7af0f6a285e1af8a6481cb1b4c072893891530ac450b82ae81cb1644413844f0fee1a0c072818b85d220a2072c449049e16ac27880e507b60ba41e888f1102a1c4c0c5424f85d221520dbc24f036d062e1fd8485162e16ac2168171122e20dc0fa8095055a0ac445482f501ce04a4296859b133e19dc33a88a508c221f434386e3094e12a42048b03076e05fc55741618b2612a42538161013f027c0c54a8d93820ce42544a6786e21d3a2d8c341040a12ac12e85b0939f00340a089cf012528ce15982cb049e07d24e4c46b01aa2722517c0dd0d75015e02b8206944f121455a4a0987ae2822509c5bd1442096c1a044c186be1a5443e81c5098123c647889e98f720bac3c24827904e1d92480c9010f420b543c245598ab21aea260c4cf13ba27a425f84c1142527761af869510fa27744a94a1582fe12a24f1ca910d061ee2236c84b0af211b24e9c485142a229c2cd4809890a2024372867d0b36212c17587928da710b422486d313a61ecc3d187bb0f621ebc3a285ab090a060c23584a90d0e) (q (ReplayFast.packedGroup 6 0x19740ee85eb05420a7c14680f6816f122423e82bb05fe16ac08887b90af211a437a87a5016e0e043da84ef0846189431486d10cb6162c4fd85170a320d4205bc4d508fa0df42104057890a0ba442a82e90e26205423e818300ae219c43180b7105204b61bc8420816f121424483d905760bfc2d5843b06be13cc26086350c4a192c34486e1150a17f40ee839280af0aec17f855b10c500de2dc82ff0b56060c02b8037016e1ee423489c10dc21b9443e867d0d1a1edc3d884f7085e0fec15180f1894e102451383e5138902de15d82ff0b56135405b837f0cd21a1c3dc87b108d210bc1fd82a3094e102428083e5137500de2dc805705760bfc2d58183022203c43dc846913821b9c370862d006e1e943db87b501e613f43d440f3887613cc22d40f185760bfc2d587b90f6a270435186e706de18b44fa875280af0aec17f85ab02220ba440a8713107604b442a842f07f60d7443384f710c60714151838106ee03c4314862b1106189c2e2867d0d1a18cc3718a270b2e154c1b783750b02160c29286470b6213942e98189067e076402b40f185060aec17f85ab150a17f407880f303b609521bbc0d706ca244212ac2bb04aa16cc12e81890c860d041ba898c854710bc15d837b05450d7621782bb05fe16ac32289d5016e189c31986690d0e1b8c0bf412d85d20b943cd883b0e26205416980ef02e20094208886306ba219c27b812d162620a2096c35d05760bfc2d5843b06be13cc09684c106de18d4312864b0d121b8454285fd03ba128c1bb435d838a0aec17f85ab13aa13bc1cb862506ba130621d84c08ab7071414181df13aa13bc25e86250c5221d434a865b12e6156c20285d487270e4c1bb4013828227bc00945b9804a06e43cf454383be2802250c15d013d11b6050846b810e184c12f416585fe13bc25e89430a8614b449f816504ba2b32211c4bd09de077c20889430ea60a3407380f7084617941b78a8309ba22140b24407878600c41ce4165838e05921c9c4a1093e0d0412e820107250e5e27789d5097a189443a869512e6101c267435d85fe077c27789d5097a1894314862b1106189c43e86950cb61a3431986e3143a133c26e84db02fe14241b183508557026c25640ff81b603fa0bfc5970aa615742c085830a5a16c40bf82aa866b077c13d4183866a060c3fe875905ce1eca0c1c335085a00940c1874b08921fec3d187f90ed61efc4e480d50ce618844b987fe83070cd42168183089225ac3b24183866a10b40128449089e17841ae82ff0576060a1aec2ed0fa1060e2d585b90306210c23688208307060c2d5846b05da205442a8829090a0fec1cb8645117e1a1c34886890b02160c36e863b10fa154c1a0835d081117862d5842d0e8e1d543af87570e9e0bfc13545b9830616ac3e087c70f921f0c235848507f612a445f86870d221a242c085830cea1b7431d887d144e154c1a0840906e20d761ae8a588b1305fc3b74037806e00e414f4335866a241a2acc58908110cd6012855915ee1e8c0128559089210b44bc83350f0115662278449085a00942ac876b0ece1ddc3bc87710b560bfc13587808ab3113c2248149085a009408885590fea1bfc3fc87fb0fe60fec24288030b4e15e4234838302c21a2443e840906be1ffa2acc987089e112421684fb0b72163c151c2ff0b560a8c3d4826b0f710a8e24282ff0b560a0c1748559102a20ec41482a310ce170c27b812c8b73093c3d84559806e07344a044fb8fa21296174879e813f12a404f84a681ff03fc1f044a387160e2410084a506810dde14e815d06ee0e2c1c4820107ce0d0455784a30b2d11fe2c0865488b70d7c43e89dd12a610240de81c707fe16e42f080d8855706242e08aaf141a129c1db840885470dc44ea86d9144d09ae242846907062d9a096c4f30982189437085fd03e2154a04ec09d0259095615082a301e216da0f8c52503b213920b2c365099d03d603d815b02a600cc22d825481831e641af878c816f220c36e8b0c804b009448a40ad91fa09fc08088a3136900960f880c1053609ac01288010fde1bfc3d187ff0ff202b4022806906fa1fcc4b080b70ff502b6482826b015a1fec3fc87ff10021fcc53681bb03920d5c3c54025818207c4135829b004a203438587b310b2216c155884f08fe01140348825108a02de1b884ed02220fec218835f14da0e2c0df81cb0c92192c33a887d135a104c2068165016e03d223fc0c103e209ac01287b3108a11fc482882488ff09ac155884f10b2216c53681bb03921e5c1abc50311d90aae4b080ad00d20df2135cb17055611fa012c1f1018200943db87af06ae0184031806906fa1ea44b0843b04d615621abc02503e22c5c06080ad120a1ebc3d8842f0f6a1edc3d4855914da140c1ab81bb02022bd2012c02507a102b60828961026e26541be88a3084a022c05680af093608744cb83a900620db2012c1f101821c34012806100c601a4547826b818207c43868b1709f6039c07e810101261bec07782f90b0a07a42d5850304d608542fb89d31012074436245f790a6214442188230d6e21540e885f70a361e5227dc8e509f6228c09944fb81b61f2c48486b2804b03040f8870d06fe009458b8a8f0a0e13ea012c0c103e21c341bf8b1706ae1ac428380248d6303040f88b170e1a0d5c08086b10fc2024c0cd813901ba) (ReplayFast.packedGroup 6 0x10f42d580d3003a096c28986330c6a18dc36e85f1024e011c4db887d146221d40e8829908ce157c382859501eb14ac32b401d8586034c2d5843d01ea0ba400e8489136e16ac06982c3040a05fa15ac0eb1179081631986350dba21d449282988403061c21e85ab01a60b0c2af8925117e1b9c37086e508ce172c43e867d0d1a08020bfc2c305d220ec3898815030e10f42d580d310c62bc415a82990c2e187c36e85c70d1a165c2a98a3102fe081423f42b5887a157c1318925117e198c37284671475007617489b70586034c2d5843d01ea0ba441d8815030e007414189710c2e187c44185f50fe20a8e023812681eb097444889470a25007616182e910761c4c40a8187087a16ac06985bd01ea18cc31a86370c7219d443a887d03a217c4346829908ce05bc0938263003903d616182e90e2620ec2e085bd102a061c21e85ab01a6144c43182630532185c30f86dd0bea1a340b780c508ce283407a8aaf097e09ae1ff889a84c7034c2b28705008e0d94093896512990986012841c826b034c0c3843d117a03ac14182c3026908ae27f811a842b19cc31089708403257400e81268307020c0c3843d0b56026409385ed0be2060c3458a0d014107ce27f81ed042907c64ae8081024d07960368afa83a321d4593418f830e16ac161840b0312157407f41838b02220c36e82a10b2a149c0f241618b020bfc29585950dce18ec316899d068104d617f86170c3e186c44185f50c6e0a840938341047a0264100846a813b061c2d5861b0c6e0d0430f868d0c2e1b742318467087a165c2a985810482027451540ff8306165207dc55d0b021152040c081003903d60798b030b2a03e4120892881e7119c2c08aaf141a09042f585fb0aa500762b28285050e253400e85b30b5e179431f8367070e0e142558a27144502062b28285050e0f744a683650b66173c2f28059010217ec3a440c5887a034c0c385ab031212a450984850bce031433987bd11a603e430f85f502dd031631085cb018a03e40b74025804a1eec49c8025804a1ecc01288f4814b07c42ca409f86e213b425e85d516ca1a840524037897a0f22012c0250f5e1644012c0f30f4603cc01b8025087624143f94025806e03cc01287bf013e0a0c40184690af2169c380811101ea0f4454a86fd0d0605c407f80690a0e0d5c19481d3080e237c1bf80fb134a024a07fc7fb07f6121437f87f50fe60dec1c18a7902c2149409a40f5952a03cc3a580370dfa03d434180ff02e21afa0b4c2550da9027e141880308d215e42d386ff0fea04442168449089e261c3fd87f3090a0fec13583830836164c54a83090a4a027c09ac6870cea226c51384d7100213fc27040f3806e009411580f3087604d448287a8826b10ec217803705d20b9c3af8855105201a437e835703a607443ec81f30d8503ce07987b905da00dc07987b908d215e4012822b0b720bfc2d581350f6212141fd826b16ce22fc370817b10fa1ea44be8069158504d607980370e8a27a43dc8a9101fe05c435d80f580c2074c1ab40f385ce0ba40128037045616e415a82ff0b561d7c07a82d310aa03bc07980e711e21c540b887d9026a04cc030818f0d86087c0a082d081eb009401b822b120a1d7c47886830e2a03fc0b887d90d86018403d81d301ea05a4019819b01260da413183cb1291095634b866d09a21022115c057089e112421685ab0bc213ec17f822b05d21ec413587a884570bfc224842d0b5621543dc82b505a603cc37e80ef01ce05c43ec825506ae1f64030822a84ab05c40e9822b87c21b0a0edc1b103c902760428489013906262448a1483070d04256824108d9035e06b83650306227c207409d825a283430a85890682027412f40a183120d0405084ac8307035c54540c981922972096c3db07b2154a07bc263163900de01b890681e30b440ba8ad080a3054c0aa807d04561b7c23d4037806e01442d3880280a300dc3d180370ff2200c2348579004a1efc078830706121bfc3fa811105060bc402887fb090a10bc1fd809f0d0e19d436e889b144e106c26b880109ee28a2028c037004a1efc3fc88030af22bdc178874b01e20c143ea876b08d21bf40b88225060e0c2437f87ef0fea060c08880ff0d7e00643ff81c501ee200427b8b130fe610ec279835f098204b4303864b08fa0144210836f0712255c50585b70a2e03242694051841208340288260825b10ec2608689013d03de14181df09de03dc31286a1054a2bb44fd40f789de12f40e2828310ea1a542ea840512e503c601b87f90306200c2d3846901ee1fec242842f07f62d9c13586e10dca1fcc43e867d0d1a140407840f7806e1fe40c180250f46200c23485790b4e1dac3df86ff0fde1fd4088828315ee03dc23e8481025a1ffc0e281db10ea1a5436889730b16032406b851913c21754202842109e60de43f941db8c4a26a4366412d9002156c3ff40f78b4e0bc423486ff0fea270437386e50c5a1a3436689d50bfa039c40081dd140a1fcc21d84a081e707343664037806e209a05bc669081100de01b805785ce0bb43dc4037806e1d14174875e806f163c2dc8037090a015c3d8818300ae02dc3dc847d02221bd43d287b70f6a03cc09687a881e711a42bc82bb05fe16ac21d80f30c4a1a2414e80f70b161b54336869714e503de242848909020f6428b85191232))))) (q (q (q (ReplayFast.packedGroup 6 0x105408a80e7131d02763cf8187087a1eac3d286f50b56104404e8b4d028d027607380f9056617a40ec85db009a081a023c2ff0f3e0c041818187087a1eac3d286f50dee1ee42d588f105da1d143da8403008d00863dc84690af200943908187087a1eac37a85ab05d61e1401081f9010612b41f2850304e61544096851501fe0312041c7b90af216ac34386910d121b7431d86d10b2a144c2c5852504b2145428185488043278c3b2809d010600843cf40838106027639087b908d215e416c843d0b56061c45f848905da1eac3d286f50d0e1a4436e863b0b2a144c120825d028d020e39087b908d215e421e85ab030e22fc175878505da1d1424486f7095a0f9409d812d1236099a010c7b90af21c8421e85ab08d2061c45f848909020bac3d587a50dea12b405086330c6a18dc441869f0dba1a5436886090b2a162c28483bb074a147435c816514b214bc041809d00410286390843d030e1ee423485ab0af222fc24480a0828f03cc3da413b8e421ee40c385ab08d210f4050c7ab0f4a1bd428980a104b604d602387b4825b15e431986350dba1b444ef40ff91fe162a079c4690af210f42eb85f9008e1a1c344887d0da21ef42c5813b0a32145c22b88ba808f170433384690af20394256804711760fac28b80e986be05a42c540478a32011c4d140c58b56062407f409b825a1fc404d855f08e500d60c3889104ba17c40a34021887a12b407286330c6a18dc36e887d0be210f401a812d024e103c320834f004102760ee8207022a0a7a04dca830fe100861c3802080b313cc4ee4047876e0eec12a402187d6198432f86810b921604529401d804a007439387f50fde1bfc3fe87f901a6079440183d10dfa1a0c177802103760a5402382f50ffe07140df81cb0ed6231c43680590a2a08d458d86ca80b311a42bc85a7087a29842c5897709860d8c36786d50bde1a2444d866d00b2026c1fe83ff030a16cc2df85d70cba0924121850c808f200c14a81bb07a21a0c37e817105de034c37f87ef0fea011c3b588c710da1ffc0df81cb013a145428b823504721b2c03d84530d7e02d40e7409d88d215e42d3843d0dfe1fbc3fa811314c2162c4bb87fb09860d8c1af86cf0daa17bc34486e10fe6226c33680590b2a165c22383fd07fe06140be847d084216fc2d983790cba175c2948800808f07143ff4021804a1ff40f28727087a200c2d3846907a21a0c37e817105de0b7c2bc80d30e021bfc3f787f516d2074431286890dc200843b588c70a06011c17a809b0ffe145c28c80c5013a08ec18382490f7e29e43fd82af13e2042404983950d7d0316069843d08d2074434481850556186204ec8bb0616085451840478a0614542bc85a70dfe1fbc2ca85970a4a14242a583e5095a06143ff8519123214b412388010bfa295c3df4021804a1c9c06987fd087a0794401846903a21b8434486070bde15e42d38b690dfe1fbc3fa88910042026c3ff88f70a2e146404e823f048a164c10382090902011c2628657081e1c141f1409d8b82246433384cc8137169c244815f15c10086069843d08d207442f788910dc215e42d38b6905de1bfc3f787f50b2a165c48685250a12120424487fb004223dc28c87f3123214b440888008043142406981d10c0e14741df83c1081e19cc3108299050a0a1c01087050b6616f4355824114b614b412384f500a6081a010c0470041026612284da80b310f420784ad024e026c320838707d601642e98666803b164400e8892810320dc13c8894803b098416980ef05d21da41e886fd003a0bd417f83370fa2020441380858a062b5a040c2e9136e0ba417f87d105a603bc20182c305d20bfc3e8830106060bd40c382d301de05c441d8713102a10f40698a210bce1a3c0428299118a0202042c713102a098c43140818b8207e421e80d305860a6430b861f0c3a19d42fa868d0b8a05bc22280e705660764104808109de03145048467141a289c55784bf04d603e2040c0e709ea1354519401d87a216ac130818705a603bc37e82e505860ba441d8713102a1da421e80d3004a0074413850304e602040dd8295010a06e445e82b501d20274289809908d6058411e85fd0c4a18ac313887d0bea1a343718127031e006c50685bf037e218a04cc2c301a610f40c382e90a0609cc0dd809d117a03a441d8713102a16ac04c81270bda220c15081b110c6072c2d985bf0c02060a04ec6330c6e220c2f882a1024e07640228216810b0f4437e827301a620dc0f98357112a1fdc02280670a2a049c414884110c5020616182e90a0616ac0c382d301de05c441d8713102a10f406981350fa220dc1ca80950d8602d404e80810c6618d431b86390cea21d443e81d10be21a3414c846703e1020604282c305d22054389883b026a10f42d580d30a26090404082990c2e187c36e85f50b8e1a342ca816f01e6063a040c187087a16ac06982c30abe15942ca86e70dc21b942e5887d0cfa1a340b78127077a020204ec2c305d22054389883b026a10f42d580d302fe1224102851304be184410082990c3e17d42e3868d013a0622100c43d0b56159449282010e0a1b841b28b00826b16ac06982c3026a25c20bfc2c305d220ec38985ab01a616f42e485e70c1e097c28986350c6e081443a85f1090a25c414c816f050e03e200ec2c305d220ec3898815030e) (ReplayFast.packedGroup 6 0xe0a01ac2c70069060e1aa89e082ff0014507417d89da20ca0b7c171160d05a600088bc82cb13bc2a141618ad6289a0adc573066905560078212828f16a4540410989e219e205fc56f017d03fe000848a81f315bc07c40fb80ce1b4a07ac56f04f503c62218a8080e3169c5b34049800217f2023c33313c50086010886305d21ed2010c02100e21f5c023849d00921cf40aa83fb08661ee406980f110ce046c3e882ff050603ec4b78a8715e60b9c31284bf02b503c601080710f7205541fd87d70e7a011c24e84bd01e21f4417f828301f62bca078c7d70e7a1ee40698155086625ec052882880930ba402440a587f6255404d8668809305940388021009203c43cf87b7137a008437b80470b520bfc176874500e2269440f85790a061ec4052837b07e229c4478846104e603d2052c0ed09c20294292880f02c103c608d87b6809303c426a81650af201c428180210fae011c2c6879f05fe0bb43a282eb152223c41398169009204241f885510a9e148428f853d1036095c58d404984e61bd43d284bd09aa07e43d8837f07f62bcc145828d00921ea41f8839901fe15442908ab6809310cc27681170092051a0b4c42d0896110c3d487b109da045c0a381bb008a0d5a084c79f05fe13542d4804700421634199837d0842109c0848491115e2c3c07740498092000a078c071004225ec56e87a9085a110c1af87b107f6026c334869301e1026e1b886751332026a0b2c07100421f5c5ac411b8a0625ec08d40fb85060bfc07d8a8682c30fec21980ed053e25a420b415b90fa115207dc28301a610cc4b782e70c4a21f407d413b88622552038c02112f6056c038813b12561cf20adc0710f71055624e83a2827700844bd807100421e043dc8829089a2a0442a8b3509ee218c2b3886680e30ba4038876482131084213847d01ce2704455891e80e300844bd813b021213dc088802105da2a44478874500e22dac2bb407182e213dc53b84f70b52055437b8917106e207c1fb827900ea02cc07a80710046118409541558dee0bd417c80ef13ca2c6c40d852107da11e403e855107a6099c1b5813f032600bc0aa40a58cfe229431686e3014a0a7a084c02112f60df409d85a90042011c08487b70f4a1bd43d587b50f521e7c277872505fe266c37387b11382110c572410986fa04ec01082ed0f6e1bdc3da87a90e8a13bc175843f00a61e145488171028e1ec422189330211051e1af83fb06e20e2c325887d0d2a03c2084c14711520c7c1908109103e024c133883d0d760fdc059802303aa0b240a941478dee279440d83ed08f201f425984bb0922207c10f82a68277008439082eb0f0a1bdc1768a910e8a05c40cf80a1025611dc23c810710361aec111807b03aa054c09f8266826b1c842268ad2825b207c0ab412b82e2056c0aa807b02821aea083c47708f2004a041c50511fa2c14049404781060b1c1618111008d020e0958107010504ae036808381060ccc08acaf712f21d9204dc69f0d7a0fa2041c09b0106041e3eb80208137020c010844d15a6026a050c0db145d026e04d87b705821dfa04dc021020e0ccc050809a820f020c1c0837d004211344b081150eca1df43bc8a6d0f020a5c2bc8106822b0b0427887b50f620d7c218837114da080c0fe82b0820f041c3b2877d0ef20d7c2188a6d052619c2083c2c10f6a1ec405f81fd14d903fe28288c281f30fec218833c81e3156433540838666020a05fc4ed152502864bd89c6813725ec3d4408383ca1c82010c58d0666007401087b280670f2c01940218666163400e87b906661634012801d0e4210f40c384690b56027405f88f100421d942818273010604ac07a40218b1a0ccc00e84690af216ac0128721030e10f405f88bf090a1ec4244847d013a2a4401080f90f3e026c2238425115e03c4166409b8b5611a4199858d004a0074390843d030e02743d286f5013612b42bc88bf09021eac01087a900a60a741f380a10a26096c0fd86230f6a071c0de894e81f315e44788a9105da1d1421e81870f561e9437b86f508d206ec2d5883701021ed404a8515038e06f407c40bf86661634012801d013a1c8401081bb05ea0be417f87a10f3e0abc07f87650df619642818107017e0b32083c6f713e2042447e80930c9a1aea07fc2ff0f3e0bd415780e7055a076418183010f561e9437a85790b560cdc3da843d08d206f407f87dd0bae2d3402685ef0be61b442e2858b098e083a07fc43d08d203fa04ec09d0e4103e62c586db0daa18ec33680f9142503fe4ae85ef10fa25dc264840e81f31ef42da40218b1a0ccc00e802081eb15e42a785510a4a145407f859481e7229c492409b830e10f42d586870d22220c36e863b0b9622c4062809a814310f43198637014217c4062409b8b56097412d809a818b034415140a18dba220c3f8809b0abe0a3414585950b6a03d2010c0250e42008404ec2c7008f01b43b2402180420be407782ff0f3e0c0418182f50f7200943908187087a1eac3d286f50dee16ac02382af0df61964073809d0d22172c4ae8125019a0114478835703a61ed435d80f3020e218204ec187087a1eac3d286f50dee16ac57184850f6227c404980950269011e3b282f901de0bfc3cf830106060bd43dc8469087a011c34386910d1219d42e5860d10fa1ef41768337013a1ec424283fb14d2)) (q (ReplayFast.packedGroup 6 0x5c438a80f10a0621740728a81030e2d740b4839506fa039c10386c28067000c02388f100ae1d7c4d882cb1636074c111886d1489000e02b804702220ba43a28033000600d4028c32312362a24087890a806b209c17487b10f6a1e7c01a80ed05d201744bd87b3030e11a42d68a7f08fa167c29285350f6e1d4c5018164806b0ba43d8879f0f520dec4cd8ae90f6d000e02b82e90e8a23c402380fb064623c402382e90dee015c3a280fb11d609c403a8327064a05c43cf80030a0e0fd4329809d03ee0772001c03306f60ba43d487b101da07e43da80570e8a1e9437a88f1044a011c03b8ae90f661edc234820109da2bac08b80c701a20784001403380ae0ba43a288f1008e00cc01a832300a100d641382e900ae1d14478804708520ba402882e90dee23ac04a87b50f5213cc1af8053087e1e7c208805d00f21ecc0c384690b5a00d406180a90376075410885ef0c0e192c10140a98dee0c9c13388eb00ea1ea402981710e9a08e411182c90a42054c1b4881b014e08bc39d86bb0a6a0f843db80e70ae2077c311407991d60c94247818300f101460b886f715120b2c58d82cd0d76087c111881b027e01ec04982670a420fbc0038238806723c4023805705d21d140b886f700a20c8c41b891b13ca2a2458d82cd0d7600cc40d405185d2015c3a288f1008e05c437b850304e601dc07d88eb01ca02a40e986bb0282004c16884950e7608b429a855103f602bc05d80508153140c37b80fb11d6039403a827304721d3428f881b0e7614d41d980a881f705c454482cb16361aec1118807103501de07d8076810b1c541918084840f10ac24a8012840b14940b2420384b6294449e824c84032a8c534403588d2061c02e803512a217b42f785f1110621f43458a63081e16ec1b08352834719241c540fb8dee23ac0d183f7064a0c9c281811d10ee143c2ce818301f6206a0fec09311d623220fdc425157610aa0f9c0cd137d07be1fa894a83bb235c053821a80cf019c1cd4079891e104403589130fb60c9c03c412b9286280c503410d86460ab207dc477096d01e6299810c80bb017438a80fb05ea0ccc1e886830dfa2c6c16589b1044604ac522403380f2052c019416394822862095c2cd027e0b2c10f8093163628e413383ef000e252207dc7b900bb0074199805d1229033e08880fa80bb0ba4067812b0f66017421982f50b46168423e853515c61edc343856f0cea29042cd407980f21c241d783c70dd90176174805c81cb0fbc13c80e480bb058c3d8403380ea017438481d3006625220b1c6f7019e0bd42d185a115721254299881b05b20fbc17a80cf0dee03bc17688f10de20b343a281710a4202040a080070d75051e1ec814682bf057c0b141cd827606ce54c80f882570ba417a807681f712bc0ee407795fe1bdc08889130b46168409587b108fa14d429984330f6e0dfc40d856f00ee1d14066847115360dc43d48aa9089603ea03bc9130f6210cc37b812b029211e40d18a710f5203e433b867b0d2a193c03b85150cd61ed203bc5a10a6a1edc48987b106e21bdc0958aff0a66206c3a2807708f20fdc0d983d30eca0d6c2788a4e819f033c17b84a4819f0bd406784a505f60bf419d833905d21ecc23481cd0af615f43d286f50f561bdc2d185a108fa14cc29c8a7f0f62125424b881b01260ed44e641cd85d21ecc25282e908d21bdc2d185a108fa149429985390a6a2b8c53f87b70d0e1a243d8869f0da2125424b858b1036024c28a83ef0f6a04740b2882681e71f7454180f30ba9033e06780ee823b23f42818550819f0ccc088811d05ea0ce417682eb05d21bdc3a2879f122604ac0d18b190f62168457f847d07f610cc07685730a66206c50c8479019d06ce2d18493025623f4281872a8307207c23c84b6828f0f5c55a88308257168c2d084931555027647e809c820b111c28083c281e715540d982a4819f030c069874502561e1204ec0670165017e02f8183099e21ec265405f88ca2952013c437115900860768437090a03ca00ec01d0f720004010884a803b00740e6809d088e051c067833303de008400085690ada140437b87b30f6e1e7c0c38469087a2a4417688f106f229bc3a281710d76009c1ce805f106d00760e6858d066613e400e858d020907364bd809c81e707344b780f313b107be3d780010b1a00743d7413d80020072082c7af09f20082072c5210aa10276199809d000200842c840c587da1484524409d819e044409e80c50f5e1ed43dc87a90f6600842d4843f06be11a40c3809d0aae15a42b684090a061edc3cf867303da0f7a062c13d019e04142aa855703ba1ebc37a87a50f561ed43dc87a90eca1ecc2d48053087e0d7c2798469030e293437586730cde19b41f385cb10fe1a2c22280c512c6132c07280c710f504f62c681050ad213e448e87b6820b00843d740cf820a000401080ce820b04143d741358892113427c8024807712f42ec8942807300ec01c84dc820b00842b685690aae1634390879f09f21edc3dc8105089204d42d481ef12c21ecc1bc813d084a1ea406180a108fa10ec550874483e3146426541dd858e0b0c3b240078752001a0eac43b13b906e627688d8836316ac4ac417d8ade05f20b2c57102c9067e21789c882c310bc0b040078116001a04fc56f013d064e27984c0831f15cc5794189886a) (q (ReplayFast.packedGroup 6 0x1e4a062c84b04ee1f9c5984081856e020205ec8670f6e0bc43ae405d920a09f428187d716720d141a6806504ae2232027c7010dee0ba438a40338f720b8c3a2402f83fe076a013c4bd06be13cc1dc893c80131c0400485030aee10b401384290892110c3f987f90e4e1ff43ff88030f46034c1af846901f6254c5ae866f1002193c43f84ed097a19ac26785150a36037c463804500b9009e00485030aee10b43fd802f0fe60dec3d1800100661c9c01384010ff21ffc40080d3014900ce3d18001005e1fcc00485030aee10b422680250ff21ff440083fb10060dc43ff846906be13b420481b90cde037c3278522804f1fec3d187bf005e1fcc00485030aee04440c187f908a212743ff8a95004d00be00485030aee10b44bd88ef0e4e01b43d187f90ffa000407d8803158219a4019867508fa0b7c2cd86c70faa039c48587be801300bc05e88010ed61fcc00487ff0f4603140e287fb0ff223dc536872680131fcc2ba842d017a20043b580090f4604540f28b35030a1ff43fc87fb0ffe200c1fd81c5009d00be3b5850111de00bc00440bd8ed613dc3ff85770ff21e8c072844b11de03ec39380e1017903963d184f70e021fcc5ae88f7026a1c9a062c4bd0ff20d7c3b584f30f46000447b81c50e4e133c0c284490d3a1efc08a81df018903862578afa81bf06ec0e488c70439031614186210c5a18344b882a5145a0832010c5a7004102f605e87ff11ee1e8a05ec7f30a02002600487a2813b03442ef405d890e1542027c4690371002600487f30aee013c3fd844900b9013e3f98577009e113402ec7270c7a1fe2027c577009e104422840098aee0024380844f0896111c3fc80fb0e4e1ff43fd868307a21bf440180491582022c13c807507ea00cc24c805d0b3a153a027c09d0f460024380868307a21bf4024819b133e039403a847b0286054a024c8eb03fa168c0b982cc804f0a0c000835f087e034c37f87f507f604ec0768a750cd219cc02788830b962d3c152812102be09140c6400b8d16009a004c00b0fe614042bb800b0fe60024227844b088e1fe439387fb0f4603840f280fb017602f423e80490cd219d436387bf10060b7c48587d480931e8c3fc80490ff902f607d87f90ffa00cc024cac1100500ce334888301be168c17a832316c1002e061800b006601243fc87ff0ffa0e04380857510061e8c234800103ca03ec4a9844916ba19a43fd88010d3e07341b884bd09da29f2024c0330ffe15dc28184f70ed620043fc87a3022a2be40e2804914da1fea019c7ff0016030c01987f906be02f43fd813b0ce619bc310887f0f460314078876b09e607144e840f18002140c0c380df90060b7c3ea40c58f461fe41c0872708a223dc56e876a817b00cc024c185001600243d180e101f602ec485868280671e8c3df800b0ffa0e0400480c30e0200cc281804910020df406280f10ff6040c3fc80e101be02ec05e842b092e125447e8283100611a44a986730cde188443f82990cd61a0c37e81bb0a2a0b444a486ca81e313b425e828300161ff406184350ff2200c1af89810b0e19c2062c00b01f5012600580fb0016030c019850307021c0429a8ae906f61cec4d3849711fa15245a988130a3e1bf2012c503154e0092019c7bf0ed602044b988010c2e13dc44180fb0a6a138c0ec85a105ea0122005c0c30ffe002c3eb844d0f461dac01987bf15ee02045698800810325cc30e887f0b8a13cc0e284bd144a24f41c284ce80671e8c226813d0ff100be0f287a280170e04004836b0ff21c9c3ff80c30f46038406f88f7017a1dac34186fd020e0314009814500662c6c22f82d10ff605e423e821f039a0cbc08d880080131ffc3d18023005e00243fe80810fe600a401687010dfa1a0c1e880dd0e4e1fe447b876b01e621b407b851f0016050c07840818896020209ecadd0ed6071447b8727166a061427b87fb14da2002040c5010741002640187f900121bf43d14009804600b43d187ff00120204393813d0a061404110876a827b1ffc1ab87270f7e1dac2bb895f11ee205c3fd40fb827a2012040c0dd07a1002601687a300021274011800906ae0b7c3ea8081004a061c08684f715dd02063d180df010204f449c40818e020c8c07d8080830f00942bb812912150616224857709ee14ea079c225118e0eba010c4690ada15e424283fb004203b453f86c706120c1c0c2867f0cee175c316887d14c603440794183943629ac3b541698af6145c2c5415987ea153a0aac219043609cc0eb40e98a3603a2096c22304ca08da08bc7eb043e0b3a07dc5a10a7e14cc2d18701059a11740b9881303fa039437e40f188ee04b2067c0cd139502a600e884d00061cfa04ec02500021e8a042c1e702a901e601f871880ef0f6c5a4853080d727dc324405d93da056202bc0030666164400187ae80a307b42744003803a000c49387ba8007033c0014033891a01aa001c111008e015c001875f00ba0144001805d10aa1ee4019882715e220a443181110f4e15d4118405d80061ee4019882715e200d621488288067000c3dc80d300ae1d7c431871511e2011c02e80850fa20a0c019885507f610cc076896f150e05a4312847d030e21f442e8a4314d2168c4148461064a112c49840338006199400187b9008e23c402b875f010a1f44069871500ba20a421f803311d6) (ReplayFast.packedGroup 6 0x65c10c41998332086213dc477043106ae0d5821884e312c410c426d87ee0862135c3f3043109a61f8821884cf124410c42618926086212fc48d0431089e2478218834b11e410c4191889a0862091c443043102f60d28218811f023c591814e804b02f439780250ee620d40918577105a20ec47b8191103a051e22582188247048c07140bd9076048c09d883f003a02f43fa413b81c607b44c38576817b0bc416f82ef0ea203bc05e878e804b20ec09181a10002009439788350aee10b441680d3032208642258443103a20c40a38a9902750646069857702460f641ed800108d2098440e89530cd2080436e841b107d009609181a1004a15da091c835044e048c3b980010fae0864281898b0206207454781911059048e12f881d09e200044168835097a048c0e2835f11cd099659a821884bf262c113c22704321cbc41d83d707aa000412f877304ca207422084f100a60e34324869f024620d2132c83b0e5e089c10c850104c9097e10c850304be2074132c82d04c30f641eb8001087a11a40698a9b168620c212fc82d0432110400081911069089e3978001105a20d41138773168e207421f8190844f23dc4bd881c84430884077419187b60f5c1ea84bd09da0d7c5594123897a13b41eb83db09b104861138120817b02f40c8814f02460c3c1a2421984c2097c3d988f50eb2086413b87e684c7038c100857684bf0984422873700061ff43ac825f010e1f92130c2610f6507960f28011001d0986178885c84bf217416f87b284bb03f4485424d80c626aa10cc24d0f6508360ce82ac805f09f4584802e834f08641a281a70121075603381d480a30144106806906f5096e25e81ec84ab15dc4c38182849b21741778796845304840918229027e017201bc3fb006e056a122c08701dd08f611e8243832a019a120c1730b3d08fe02082cc847b08dc1a2831500c908ee08d834a846f0d1c1a68281023508c604885a281ff2b3c33440eb86e215bc4d68b5f0cd501360ef84bd056e0a0c00080d301fe25c4512860b01da03ac30b861d06e61a7c2e28647127623a402685c0822b02f40788195024500160028114817b001405e422f800a0c5a043c005010d041e002810681f7001407d40f3800a03ca02ec00500b900be002802e825b00140964049800a012208bc005022d08b600288cc81e3001407841fd800a07f208ec0050239020e0028082815b0014056422b800a2a72112c005111d01960028064841b00141064223800a0a9a110c00504d10876002892e843300144964201800a080210bc005111105b6002816c842b001446841f7800a248a0eac00503ed053e00287ea827b001447e4123800a1b5a090c00504c9046e00288fa820b001447c4093800a23aa048c00511b5023e00288968113001446a4079800a099a033c00510e1013e00289348087001441c4041800a20ba01fc00503a900f60028092800f00141e283cf00f604fc0a786d7046608e4439821f000e024a00bc50507ea019a007c2e1084d003629c831b0b490016020800f001a001408286c10112024404788c1131618c401e80170d6e112456f4017801e0034002804f002e10ec342813d024215cc1fd803f06e21ab41af815b142e1a8435380f910fa19444fc403f801e001400686bf003a1a9402181ec807b003c002800d020a1b0434286ad001e001400680890122023c460898b0c6201e422486b70d76048401e800f000a00fc00681230c5e04ea082c00f001a001408d86b70112024404788c10d0a010c01e86bb0d5a23dc08286308237003c002800d0112024404788c102421a1402780170d5a257c35d404f8122023c044800f000a0034027844b089a230431886c100821a1408d86ac809f01040078005001a013c56f86b6823723dc35d404f801e0014006804f12f618c401f803d11c61b0434281211336084a07bc4d50235025e26a80f6805f13540174025804a025a028c051012d084e56980968423135451e420f8722025a106c85f012d081e26a87ce836f13540db42038456025a100cb5d012d07fe45b809683f7135455d41f78ca6025a0fac789012d07b6574809683d728a404b41e594ee025a0f0c9a5012d07760f5809683b714dc04b41d783da025a0eac4d50d91068627f8096833b13540fa418d89aa07da0c3c4e3012d060e273809682f3138404b41738a6a025a0aac4d506fd052e26a837c81c713dc04b4079807a001401f800d026e01e40ce80e2828b0c4c2d0413d89e61c3a020c041007a003c002850302a9048e06180d5026206743574121962e1be208dc2570a7901c624286750dba105403880e7110104560a58116817b0d341a38275105d025e43387b7012e0b7c3f44097812e200438880bd010f041c0d087eb105e021a083c347069a0a0441740fb91b60cc207bc3f5011a14142a78b1103dd03ce3f58117043e053411b409786662c7a043c26d0689002e336800a80bb045c0ab402f84fa1b2444c89370696024c0d5812f12422232012c001089a0174012402b80560f341b6401b81da034c14180010cd219cc44186750c42172c5a782a5135a0a64091812102be09144eb801b012e173404383710c0600ba078c34d068a069c41740c5818a1eba037cafd00dd039618c89e701c22b2c4ff8b2300c903864f3857709be0aba06fc3710255031642580c505de)))) (q (q (ReplayFast.packedGroup 6 0x3d4257821d0e8a0604066841f0ce619bc2e5887f024e0af407ec045113903d614d87650a822374021874481430d1c1a689db02ea092c01e409984fa087202ac64f0cb6015203bc2490131015605080550ba2180a01cc4bd00720fa426c8247123214c403b86b509060a8a079c2030f3d008e1598287050a098401140eb82d2162c28c823c81bb089c1bd40db8ac20ffc06bc1f100bd030607682b481770d1c1a2819900cd028626c84dd048e078a044cb411655021621e8084805f1e14017879302220a743cd82df05e209143a1408580362b02041c01b148501ee05e8b2080e70c644ff806704c2168a038ca1701f211f42cf85251566136424f8ada805f1e4c3cd871f005e01cc03d8787032211a4224879507f610b422780c1081219a43cc878d130e1e1400081c1037207b4038879c80f71c7c039844f08921e543cd8793032211a44c3842d005e1d8c03d83fb0f1a1e640608adb02b501ee3c9879507f611a407181ed01821e7420485790b4e12140f5866880e71e4c38f802f0ec61e140e082130e3e1e6403987870aee1e1415b87990a021e340408109145a009a039c1850f2a15dc4c580e314da1e32017c50304ca01cc3cd8793005e1e74234898b0f1a0304081843b0f2a0fec24281b3081101ce03989050f1901ce3c981a104ca1e6c234813b0f3a00742d3878b046e15dc0818991130e1e540bc84850a4a062420d402f827600bc3ca8503020500be3c280010f361e64482878d09da12f43c980c10b1a1bcc1b8843107f6140c2bb819108d206e420481bb0cd219bc336802f0cea1a7c327887f0d161e2c20b80f509b216642d6815d048e142c03b4061813e00ea028c2b3069500ae2a785510a1e03da014c01500ba1ed43d7807300c606a4014802b01ae04e403080c303b2075c11a80bf0f5100ae02e81908053017403981a900c6022c00e87bb002a1ebc1fd87b50822014409e826d02aa15bc25e80b30056005c3d4843109da0dc403d80290262039c20b80eb0cf6145432d8698805300540618129005202fc47286bb03b21f7a03dc1a900c602cc09c807b02a20a12039c01d13561eea030c10101fa018c46580850d7501760398101010601841ac808300c201cc08080e70112075c0ff81a1157e0172044c7b5002a1ebc217841102aa15bc04487a906e226b433d865b13fa08aa044c44f0a0e02241cf84071559020e03980fd0d76079c080801d0f7626ac031822a8063005c018808280bb01cc08080fd0cb21aec03080a100ba08b2050c07302020284030822a8143018409c87af00e6039c0ec81d7002a15bc217844f0f520dc44d6867b0cb603d43da4073855e036c0f381e9046e02ec3a28073045a02840828135026502ee0a480ba81b7036c47287df0d7502ee16b87450f42242c05d40db80c2036c195822a81b705fc11b8134802b0054224801512c200544a281d7120a052a06bc063035204da05dc2e7003a1eea039c74501422a9200ac2370ff62c5405d82370ff6036c3f1890b0202035c12e86b713560c8c3ca89e50e1201cc0e9890104721f2c58d8225079e005206dc2d30f61035e05d82370ff6079c08680d70fc60b543ca40d781761f7c12689ab065a232c04286b6817708dc3fd801d10ad01fe2ce888a80fb0184148407b80fe0a1202ec1e9045500b60d481970079008e135803c8027036c5448093064a0c9c0cd89ce800f0d341a38091062609d45a080ee800b0b7c17887750fda1d840b8800507560ec400986a500f6147c0964005800e08a405d8005004625b40a1805d00ea08fa011c17100fa055c0a0813f0d4a00b411980230472087c1e380b3007902ee003816f022e059c0a7814d0286087c111896c800f001c08b80bb079e25b422c80d710de0a840a940d781760f3c4b6870704f6001c08b884d08c205c406180dd0f761cfc21e8b3f0e0e1f4c14180011032219406b8b2114f61e0c17a8041038a02540e88625054902ee05d8a5f008209dc15c40bb800e045c426846102e206ec09080f305ea0104188830d00ea1f4c0a980c3005a1eec35280db01761cfc59f89710c2e187c44185c7052a215c160896d034a0f1414580b3130a0aea160c46104f611642128447057720ac4a98864800f050c003896c81e704840798348800f05c40a080070d490ae60b8823900f62a2435242b58002262210bc11b1386085a134c26912e907760ee88f281bb037406d86a484ff089c091842084a306641338218812f09fc04b42098412181407a42358a0e051c2bb40a3847208d4051816b04a101e603c854c856706640d6803c84e309b410c423b84da09c411d42b18f5e212c59887af010e1dea0ceca35033909be56589fe84a3094401e40af84de153c5a9828d015e2c820edc14702460dea026c1ad0332076a012c0250099008601280208037009400d405f804a017a155c02506150a9e0128352854b00943f842a3804a1a0211ec0250cb9073e01281ce846f08f411b42a180ea010214ec71f00061e2a14cc26b035a0862012c0250f55076e01e806703b6153a04dc56f01350136277804c814b15bc05240219696008200dc2b9003500ee2b8803a832700940c942978ade0cf214ac2b9169d06be24e81ae85271274228428d893a0fe2145c49d0935086625c8218850f12d410c4285897608620d4c1a9043106b60d68218832f) (q (ReplayFast.packedGroup 6 0x3c3b2803b00f5003e01d800d0f7600743d187b90f5e003c2388745017a021c3d0834d04ee2d02007c00d0f7600743d1800f00f21ec401d81db0aea00b439080530f6a13cc3d7843f0f721e9437a807100b20f94303864b10160dc4026818303b20d3412c82770416070c017400f805a1c8402987b503f200343dd801d0f4600ec3d7843f0f721e9437a857700c201c402c83e50bde192c405836f00e61ec4128842701ce019c071803d0f3e15040078ad5024901ce1b880e280b313cc21f835f10fa1a5443c805880e3014c279843f06be1bac1c7864b10fa1a5443c80da80c3014c279843f06be1e9437a846108de11c43a280bd050a0f941c7864b10fa1a5443c80db148e017a02cc0db081100ee00687bb003a01643d1402d801a1eec00e87a300760164016403b8f52113c04440298ade0dc433a869f14fa03e200cc177149500360068add001a00a4390808907021d942bb87af01c6000c0a587a300b22c8c13f82b30f6201cc4cd879e801b1ee43d7803b0f5200643d1807100ea018401d80190f461044149800d0eca09f45918050801b01d401d841105261ea400c87a3008e0dc42b787b506be1c84216899b14ca1e7c07c807308fa0034159407580761ea400c80750f45018601d87a900321e8c030872100eb01640c840618f5e00643d183190f3e0c4c3d082890afe0bd401d87a9008e1ed4216806100e301e43d84061897a0fec04f818e80771ed400c87a3008e12f4223898b0a021ebc3d887210f720fec591806102da0fd42a780710b460bd418c83130f3e1e842bf82890076063c08c8764807707e42a0803a80e316741a240618f7200643d180470f6a09dc140806704fa00bc04887650a36168c2d081770a4a0abc443879e808f038c59181f503aa080200cc07100c200641bd81ec803301843d480710f621ed4216856f097a0dc427680570f721ebc39083fb06be06440238469003203fc204406193160182038c44900c31ebc001872080b709dc017404982e607b406e859e806f0fec1af84f3097a0dc42b78070805b0644014c02d006e1e8c01487650aee13ac3da80890f5e0d7c3dc83810f4a1bd4109814b097a25843d8856f07f610c41b88a6d0136029450b82a9003e19a434980d6806f08dc016c7b50f3e00b43d1808900b206ac3d787b9020e1e7c2bb80e315ba1d94044838102961e842bf8289006e1ec413f80a1084d00de2b88036805b02243d787b9070200743dd8049005a1e842bf828905ee098c0a5827f0f620fec218806115ba1d92016c049011200743dd87af06be1ebc0448381005a11f411382610f620dec0fe83fb086207b413681a9052e0a1433b846115b100b62d18325012600b41384049811200743dd87af06be1ee41c084690876011c00c847d0482167c276814b097a15c429284210f620dc41fd8adb09b100663dc87af003a1eec00c83e505da23c4024874504f201d40cd8171002602cc02d86ba803310ec23485ad06be04443d284a714222a4417688f10d1215741ff83fd0e8a21f436880eb02e2004c4a985e30d76006406c406f811606540bb806e81131e9c3d44077853208c201ec7af00061e8c1c08059029610841338067068a0c54159834c801f0bd439080530f5e10fc3da84f306be0e043dc87a50dea0a6c15f856d007a12f40a5899b004e1ec40e38079001e109c05a80e70ea6189443e869501ad00f617a87210f6a1ebc3dc87a50dea038c03b8079007a095c129818680f301640914077857e014c21f84f306be0e043d286f50f620dec1fd80ed030629d40ec80d1018e0a7c312887d0d2a1024237805e807b0a6c17a8053087e13cc0fc835f03ca0dbc4058077012a1e4401e40778c92192c441887d0d2a21e406d82a5081a158c05c80d680b30e0402c876515ba140c03b80cd0526080407a8ac70f3d016602c81010e42022404e874480b31ed427987b90f5e10ec234835f0f4a1bd43dd80af0af2169c3cf856d01d200bc13b834d068a05ec17a816b117e04342408953081215841ff8059038e06f406b85bf0d2e1b54075405981d200bc2d3857909e610ec2348059080a1a243708697095a165436a83e50a4a162c28a807881d3169c2bc843b08d2070c074410182021ee2066c38104fa2b742818077040200fe591803f126e05b204ec381022202743b2827d15ba140c03b81f70526080407a879e813b1ee404387a1013a2c8c0a78006813b014c3da84f30f721ebc21d846906be1e9437a87bb015e1e7c2b68305168209dc1a6817b021a027420480db0d261a6c4418651023e0a9a057c7b900ee1d9411b872101121d14043822f16821e82044c7b50f5e041446e40778f721eec3d787b5087611a41c083330dea09f456e8103015e1c8403682930536080c10b84bd09da15a404a8089045e1d140c080cd083e0b8c3348673021a1a7c2e5807702be0aaa057c7bb0f3e15b408187210f721ebc3da850304fa10ec234838116420d140bd82f5021a107c3a28087029e1e8412b80af168104362d385790cd219b436e86d50d1616542c584ad0a4a145428841038f721eec2d385790f5e1ed4281827d087611a41af823702061ec44c883fb090a10240c4866d0d160e9a082c7b903f20b8c17980ef005e045413b872116521502080cb2300ca001a07ac7b50f5e1c842168123088e1ea459180fb0502) (ReplayFast.packedGroup 6 0x1ec3184037804610441bd81ed004a004401380070012005c2178829006e1e02014c1bb039202240228029034500fe00382d3001100c642a84491501009e0038009002e218a012c0070b1d008e3d3844f0007001c0048003002f0ba400640038e7a000c425401180fa00340038009002e15dc02484eb0a06052c13f80570022008c3b886ef0eda1de43c087770efa10c404f84bd06be01cc02581cb137206fc014851708ca19a406481ce8047001c00680090316001c0068591000e00240068049029609fc12780070012003400b80490aee140c0a5827f00ae004427585c30043071404f401180b21ca4374872d0e6a1ccc39e871d0862004200bc0070012015c0038191083a0032008c3fb0002071401082bd012e026c34940079646001c14080910b46013c1a340079646009c00b882900220acc0034011804e005c008877110522c8c0b68503004a05cc0188033014e001a00bc011004a05cc591898b00460ac4006842902da055400b86ef013a1c743bc8781010a1d9a008c011001a2c8c01181f9013a14040128173066616340b680a507ea154428a8a1d0d261a7c02f80990fa1008e280814700460184134401986660d0c3e8401183f200940b98525004e029400c882300221f0c0ef81650d52010c316872d057e00fa021c025004e01fc05140118632028c0084019804e023c00c87c2807f030400640259646009c0a288e10b4203bc17a831d0122019c01f87c3004a09b42a7850301c6009c3b8828900860032012c5a101220c74033803f11c2009c01287710a0600ec0234025804e23842d08091063a019c01f87c303f2009404780a0807f14040ac40258b420c74033800d11c2009c3e1803f0e5a1c0c05280250561010e15b81f9004e0294047812b10460b740218a66807f0c7403381a6804f003401380a500b60bbc4314027870201c41bd803f038a13cc0f6802701020ac404f80e50f91027e15e869b0ca21a4c33a835f06e229b421883fb01f206441c4849f0371020604f802700e200fc0fc80110e45009e1c0807106f600fc0f680ab004e11d439a402780e200fc1c0837b03da02ac04080c30212039c15b81c50562009c06a804512061d5a055c1df056e0a0c27981c501be082417a82590689027e038803f011723dc15840718702011c0a5807106662c8c07d8281011e00642c687d1013209fa038c27d0a06011c59180fb13d600cc0538b20806700cc10d403f870201c413e8add0a06011c591816d0562027c01f808b09da0e04149873504da01cc28a811c813f2c8c56e811105260acc590407180e21d9c00880710ece0c6404f8acb01c101c61c0837b03da084425e877901561c7404f82b100b6072403882bc81571bbc158808388720fec041409f8ef20e041bd81ed01460ac418d843107020844025878108e2010c3a0408f834e0ac4052800d0156011c214808f013e1c0c3b88025838a009204fc8f7013d023e38e808f0e59011e07180470aed023e04080d50e36023c59640ab8e7a151c00640a5814a0d2c5918863001a053c178875a814b0c4c077800d05be218a051cb2300ed02860f6820f06f5027e17882df0e82023c077409980120d0c04c80050632006447080110a720384032826e8033292c085806713e5004604e831906f623840f685390022292c08780190b450046008820c813b0c644c587a7055e168c562804700320ab4591819c813300241a1800500632b7413e82370632011c4ff8b23158a07dc0fd8ac9035e0a4c00bc08b03de005c0188b44805700ac1a540398ade00e2005c00b14d1025e3df87c700061c8a02cc059108d017e28083f5041e08142a7404b87f612f41af8029016d0086279835f03be056c1b8817d017e1a840108a170a320aa443e86950096017a02cc0590ffd01f60a387a6805f01f40174013802600ba04ac22f005d024e051802e811b0454017408986ae00ba03dc171005d01e6139802e80730dc421783fb08d20d7c27684090cd219bc33686750d3e193c43f86d501f216641c4866b02d20eec01c4005800a24e203bc065069501d62ee841280e712f4335807180521a4a035c865003a1ffa030c25f00ed0166001873880a7104413e8add03c20a4c032834c8037006c208811105262b7200dc41100a21cc43e88507120a15dc39e8119085a03b4425801b090a166c33f85cb0c5a033c48f82210ebd006e2838577109610b4482873d00a21f44389886b0f72006c0cf80990ebd0146281821503fe15bc3af82370e7a003c065857704fa01b42168863109612f41fd805110d6014c2428147047620a42a884ed146d014e11b873d042a07fc2b7875f001e032c13e806d0aee10b442583fb00a2218c0e68829012e08d408d818102c5014618c89ff0b46292c0bd847d01ce2862026c6210b9625c407e8126807b2bc43dc403b8a9e2d4c14680b1011a02ac019c1b5031900b6199800f05e21c6c393808716590086035880a801f00343dd801d0f461e9437a87b90f5e1ed42bc802d0e42003c3d48089088e051c3d885a70042044c3cf851b005e09dc1178b2900661e82007c02d0e4200343dd87b90f6a1ebc00e87a3070200ec007876515ba140c13e806d00f2076c3d8803d0e8a07cc3348883009a03cc0f0818301da01440ec82f5053d013633a83fb087e287c04d879e807b00343dd801d0f46))) (q (ReplayFast.packedGroup 5 0x1c00480130e9e021c00b80ee80270bc4007400d801a01f4414800100262b7439e803d0f01004e0008013007a1cf2009c00d0246001c004801310aa01443c04013800e002400688630562048c000873d0e261f4442a8083001d0036431800700120ac40098007001200343c08503003621543dc80d3085220a413e800100da10f4590834502f6006400a820303c21f440a7804d08321d7a00cc0d3087a1a7434d804d0b8e1f4420f82150ebd005633582bd0a2a06ec0e480928027000439e400d80021cf40098035001a001c0048003001e13e41628855109610dc242895f07f6034c3e880150ebe060416e85ff143100560038009010e025416d80ee8027003c003808b00110036001886a800f000400180a88003003c003850300020a6c001800d003a00244c58add04fa0644009801500ee006402980308033019413e80330056018c14683ab01ee2d4a00ac00715ba064413e898b0a06000414d8015069604bc0ee8921007500560038add032209f44c5850300020a6c129825700760952009c2df01e203ba006c003000a21aa003c98b00020a6c0018007001a00540778019002e1eb441480310f0221ac3898815018a004c07182550f72076415b81930c4a0eb200cc863002f0b7c0074015801a005c078828100810046122875a801b0024001800c800f000c0038009001b007448a4007832215dc00681ab0699000600081911316001c0d58add0aee0d34006c1ab00ce15140378218800f262c001800900d60074008882b001e001c00a84eb0a06038c010878280030004006800301c6005609a8576801b08dc00c800e800304440018001001a03bc00a898b046e1f4c10387cd0f861d9c2c284bd09da2b74216844905621f241af83fb090a0dc404f80f9039a01d400f867b051e015200ac00d01de00040018009003a1f4c3c182d300b900360008003001a0024035801d10321f4c3c181b10a06005409a841110d621340aa8039105601a420380ad16150036046800f046e2cca000c00d003a0024158800101de02344c581f900460c34012402380461f32012c8cf036e0b2a011c7c301d21f4200bc347048603c2006c00f0006262c0088007001a20aa009c435135d00060078001000f000c1588009003a2132000c00700020b7c018401180061f4c0c28856800310ec000800306e2003400e81610012285c11b87cc801b13c40108864800f262c16f88288007003400180070012004400b8030802300fc0778027004a000c0118011000e0024208842f06f6096c0f680370a06004c414835f09da0dc4014809e802710bc234801309da012a009c2e705de1d3c03c802f0026) (q (ReplayFast.packedGroup 3 0xc00680010059000e00380090562004c00680110006001400580070012003c1af84690b4e15e406982ef12a6298402d866f0a2a21fc15e81bb069a024c1a24013801a004400180050b4e002c2208579000e0024071800f0562034c177846906be254c02d88b8802300340038009001e0bc416f8010800b00340038009002e02ec0778041035a041a001c003001a0014007400b801a001c00480010006004c214807d0562002c38b873f10ae003c042809880170034003800900260ac403e84690852169c007801501a6005c07782f1010e1d5c005817b020d00560038009001a000445082f101de021c38d4013801a) (ReplayFast.packedGroup 0 0x70012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717386 : (runProg 6 (evenMask 217) (s1717386,get4 s1717386 0) p1717386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h30 h92 h120 h122 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717386 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4074,(R u1 Z16 1),(R u1 Z16 1)⟩,Z976,(R u57 Z2076 57),Z3500⟩,⟨(R u7 Z304 7),(R u120 Z1228 120),Z2385,Z3733⟩,⟨Z525,Z1562,(R u124 (R u120 Z2690 120) 124),Z3910⟩,⟨Z771,Z1818,(R u57 Z3116 57),(R Z3997 u126 126)⟩⟩,⟨⟨⟨Z61,(R Z4105 u106 106),Z61,Z61⟩,Z1054,(R (R Z2217 u105 105) u123 123),Z3570⟩,⟨(R u7 Z344 7),Z1363,Z2439,Z3786⟩,⟨Z569,Z1591,(R u120 Z2795 120),(R Z3942 u90 90)⟩,⟨Z798,Z1870,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4018 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4131,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),Z2241,Z3635⟩,⟨(R (R Z436 u89 89) u105 105),Z1405,(R u57 Z2497 57),Z3839⟩,⟨Z631,Z1631,(R u120 Z2888 120),Z3960⟩,⟨Z875,(R u37 Z1915 37),Z3328,Z4036⟩⟩,⟨⟨⟨Z181,(R Z4153 u114 114),Z181,Z181⟩,(R Z1206 u56 56),Z2329,Z3690⟩,⟨(R (R Z490 u90 90) u106 106),(R u30 Z1509 30),(R (R Z2641 u113 113) u123 123),Z3882⟩,⟨(R u7 Z714 7),Z1727,(R u57 Z2926 57),Z3979⟩,⟨Z932,(R u101 (R u71 Z1999 71) 101),Z3417,(R Z4056 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4086 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,(R Z2138 u58 58),Z3510⟩,⟨(R u71 Z319 71),(R u57 Z1248 57),Z2392,Z3759⟩,⟨Z535,Z1572,(R u37 Z2703 37),Z3924⟩,⟨Z778,Z1839,(R u30 Z3178 30),Z4001⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4112 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1105,(R Z2221 u123 123),Z3577⟩,⟨(R u71 Z366 71),Z1384,Z2458,Z3792⟩,⟨Z576,Z1597,Z2819,Z3946⟩,⟨Z802,(R u101 Z1891 101),Z3268,(R Z4022 u90 90)⟩⟩,⟨⟨⟨Z156,(R Z4135 u106 106),Z156,Z156⟩,(R u7 Z1149 7),(R u124 Z2259 124),Z3652⟩,⟨Z450,Z1487,Z2560,Z3861⟩,⟨Z652,(R (R Z1656 u94 94) u128 128),(R (R u120 Z2907 120) u128 128),Z3964⟩,⟨Z882,(R u101 Z1936 101),Z3338,Z4042⟩⟩,⟨⟨⟨Z187,Z4161,Z187,Z187⟩,Z1213,Z2341,Z3707⟩,⟨Z496,(R u30 Z1513 30),(R Z2645 u123 123),Z3895⟩,⟨(R u71 Z736 71),(R (R Z1759 u106 106) u114 114),(R u57 Z3010 57),Z3983⟩,⟨Z948,Z2029,Z3427,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4092 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,Z2170,Z3547⟩,⟨(R u71 Z328 71),(R u30 Z1289 30),Z2415,Z3764⟩,⟨Z546,Z1582,(R u101 Z2736 101),Z3930⟩,⟨Z787,Z1849,Z3230,Z4007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1121,Z2225,Z3613⟩,⟨(R u71 Z370 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2479,Z3816⟩,⟨(R Z593 u92 92),Z1605,(R Z2830 u56 56),Z3950⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),Z3318,(R Z4026 u90 90)⟩⟩,⟨⟨⟨Z160,(R Z4141 u114 114),Z160,Z160⟩,(R u71 Z1169 71),(R Z2271 u106 106),Z3658⟩,⟨Z455,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2566 u58 58),Z3874⟩,⟨Z696,(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2911 120) u128 128),Z3969⟩,⟨Z891,(R u101 Z1940 101),Z3357,(R Z4048 u126 126)⟩⟩,⟨⟨Z191,Z1220,Z2348,Z3713⟩,⟨Z509,(R u30 Z1519 30),Z2657,Z3900⟩,⟨(R u71 Z745 71),Z1773,(R u57 Z3014 57),Z3987⟩,⟨Z961,(R u120 Z2054 120),Z3434,Z4066⟩⟩⟩,⟨⟨⟨⟨Z35,Z4101,Z35,Z35⟩,(R Z1020 u92 92),Z2195,Z3564⟩,⟨(R u7 Z340 7),(R Z1312 u58 58),Z2430,Z3780⟩,⟨Z552,Z1586,Z2770,Z3938⟩,⟨Z794,Z1865,Z3235,(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4123,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1128 u94 94),Z2232,Z3618⟩,⟨(R u1 Z395 1),Z1397,(R Z2486 u128 128),Z3824⟩,⟨(R Z598 u92 92),(R u30 Z1609 30),(R u120 Z2841 120),(R Z3954 u114 114)⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1907 37),Z3323,(R (R Z4032 u90 90) u126 126)⟩⟩,⟨⟨⟨Z164,(R Z4147 u114 114),Z164,Z164⟩,Z1182,(R u101 Z2304 101),Z3666⟩,⟨Z461,(R u30 Z1504 30),Z2615,Z3878⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1698 65) 101),(R u57 Z2922 57),Z3973⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z3385,Z4052⟩⟩,⟨⟨Z289,(R u120 Z1224 120),Z2370,Z3719⟩,⟨Z519,Z1557,(R u120 Z2679 120),Z3906⟩,⟨(R u71 Z751 71),Z1799,(R u57 Z3106 57),Z3991⟩,⟨Z970,Z2059,Z3443,(R Z4070 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4077 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z984,(R u57 Z2080 57),Z3505⟩,⟨(R u7 Z305 7),(R u57 Z1239 57),Z2386,Z3746⟩,⟨Z526,Z1563,(R u124 (R u120 Z2691 120) 124),Z3915⟩,⟨Z774,Z1819,(R u57 Z3117 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4106,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1058,(R Z2218 u105 105),Z3572⟩,⟨(R u71 Z362 71),Z1364,Z2444,Z3787⟩,⟨Z570,Z1592,(R (R Z2804 u114 114) u126 126),Z3943⟩,⟨Z799,(R u37 Z1885 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4019 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4132 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1143 7),(R u124 Z2255 124),Z3644⟩,⟨Z440,Z1406,Z2551,Z3840⟩,⟨Z635,(R (R Z1653 u92 92) u94 94),(R u120 Z2892 120),Z3961⟩,⟨Z877,(R u101 Z1932 101),Z3333,Z4038⟩⟩,⟨⟨⟨Z184,(R (R Z4156 u114 114) u126 126),Z184,Z184⟩,Z1209,Z2330,Z3691⟩,⟨(R (R Z491 u90 90) u106 106),(R u30 Z1510 30),(R (R Z2642 u113 113) u123 123),Z3883⟩,⟨(R u7 Z722 7),Z1729,(R u57 Z2927 57),Z3980⟩,⟨Z938,(R u101 (R u71 Z2000 71) 101),Z3420,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,Z993,(R Z2140 u58 58),Z3512⟩,⟨(R u71 Z320 71),(R u57 Z1250 57),Z2409,Z3760⟩,⟨Z538,Z1574,(R u37 Z2712 37),Z3925⟩,⟨Z779,Z1842,(R Z3179 u58 58),Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1108,(R (R Z2222 u105 105) u123 123),Z3578⟩,⟨(R u71 Z367 71),(R (R Z1388 u89 89) u92 92),Z2460,Z3794⟩,⟨Z579,Z1598,Z2821,Z3947⟩,⟨Z803,(R u101 Z1892 101),Z3274,(R Z4023 u90 90)⟩⟩,⟨⟨⟨Z157,(R (R Z4138 u106 106) u126 126),Z157,Z157⟩,(R u71 Z1163 71),(R u124 Z2266 124),Z3653⟩,⟨Z452,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2562 u58 58),Z3866⟩,⟨Z679,(R (R Z1657 u92 92) u128 128),(R u120 Z2908 120),Z3965⟩,⟨Z884,(R u101 Z1937 101),Z3339,Z4043⟩⟩,⟨⟨⟨Z188,(R Z4167 u126 126),Z188,Z188⟩,(R u120 Z1215 120),Z2342,Z3708⟩,⟨Z499,(R u30 Z1515 30),Z2647,Z3896⟩,⟨(R u71 Z739 71),(R (R Z1762 u106 106) u114 114),(R u57 Z3011 57),Z3984⟩,⟨Z950,(R Z2034 u56 56),Z3430,(R Z4063 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1017 u92 92),Z2191,Z3550⟩,⟨(R u71 (R Z333 u69 69) 71),Z1290,Z2418,Z3775⟩,⟨Z547,Z1583,(R (R Z2748 u113 113) u125 125),(R Z3935 u126 126)⟩,⟨Z788,Z1850,Z3232,(R Z4008 u106 106)⟩⟩,⟨⟨⟨Z87,Z4119,Z87,Z87⟩,(R Z1123 u94 94),Z2227,Z3614⟩,⟨Z386,(R (R Z1393 u89 89) u123 123),(R Z2482 u128 128),Z3818⟩,⟨(R Z595 u92 92),Z1606,(R u120 Z2834 120),(R Z3951 u106 106)⟩,⟨(R u1 Z827 1),(R u101 (R Z1904 u69 69) 101),Z3319,(R Z4027 u90 90)⟩⟩,⟨⟨⟨Z161,Z4142,Z161,Z161⟩,(R u71 Z1172 71),Z2276,Z3661⟩,⟨Z456,(R u30 Z1501 30),(R Z2567 u58 58),Z3875⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1677 1) 37),(R u57 Z2919 57),Z3970⟩,⟨Z902,Z1957,Z3359,Z4049⟩⟩,⟨⟨Z285,(R u120 Z1221 120),Z2353,Z3715⟩,⟨Z512,(R u30 Z1520 30),Z2663,Z3901⟩,⟨(R u71 Z746 71),Z1787,(R u57 Z3015 57),Z3988⟩,⟨Z964,Z2055,Z3436,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1021 u92 92),Z2201,Z3566⟩,⟨(R u7 Z341 7),Z1341,Z2432,Z3782⟩,⟨Z558,Z1588,Z2771,Z3939⟩,⟨Z795,Z1867,Z3236,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4128 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,Z2234,Z3619⟩,⟨(R u65 Z415 65),Z1399,(R Z2487 u128 128),Z3830⟩,⟨(R Z620 u5 5),(R u30 Z1610 30),Z2850,Z3955⟩,⟨Z864,(R u37 Z1908 37),Z3324,(R Z4033 u90 90)⟩⟩,⟨⟨⟨Z178,Z4148,Z178,Z178⟩,Z1187,(R u101 Z2311 101),Z3668⟩,⟨Z467,(R u30 Z1505 30),Z2616,Z3879⟩,⟨(R Z704 u94 94),Z1712,(R u57 Z2923 57),(R Z3974 u114 114)⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),Z3386,Z4053⟩⟩,⟨⟨Z290,Z1225,(R (R Z2376 u106 106) u126 126),Z3721⟩,⟨Z520,Z1558,(R u120 Z2680 120),Z3907⟩,⟨Z758,Z1813,(R u57 Z3110 57),Z3992⟩,⟨Z971,(R u57 Z2067 57),Z3469,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4078,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,Z2126,Z3508⟩,⟨(R u7 Z314 7),(R u57 Z1244 57),Z2388,Z3756⟩,⟨Z529,Z1566,(R u120 Z2692 120),Z3916⟩,⟨Z776,Z1822,(R u57 Z3118 57),(R Z3999 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R (R Z2219 u105 105) u123 123),Z3574⟩,⟨(R u71 Z364 71),Z1365,Z2450,Z3789⟩,⟨Z571,Z1594,Z2806,Z3944⟩,⟨Z800,(R u37 (R Z1888 u5 5) 37),(R (R Z3262 u123 123) u128 128),(R Z4020 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4133 u106 106),Z141,Z141⟩,(R u7 Z1146 7),Z2256,Z3645⟩,⟨Z443,Z1408,Z2553,Z3841⟩,⟨Z644,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u120 Z2904 120),(R Z3962 u90 90)⟩,⟨Z879,(R u101 Z1933 101),Z3335,Z4040⟩⟩,⟨⟨⟨Z185,(R Z4157 u114 114),Z185,Z185⟩,Z1210,Z2335,Z3692⟩,⟨(R (R Z492 u90 90) u106 106),(R u30 Z1511 30),(R Z2643 u113 113),Z3885⟩,⟨(R u7 Z723 7),Z1732,(R u57 Z2928 57),(R Z3981 u90 90)⟩,⟨Z940,Z2011,Z3424,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4089,(R u65 Z25 65),(R u65 Z25 65)⟩,Z994,(R Z2141 u58 58),Z3515⟩,⟨(R u71 Z321 71),(R u57 Z1251 57),Z2411,Z3762⟩,⟨Z540,Z1580,Z2722,Z3926⟩,⟨Z782,Z1843,Z3211,Z4005⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4114 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1109,Z2223,Z3579⟩,⟨(R u71 Z368 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2461,Z3795⟩,⟨Z581,Z1603,Z2824,Z3948⟩,⟨Z804,(R u101 Z1895 101),Z3280,(R Z4024 u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4139 u106 106),Z158,Z158⟩,(R u71 Z1165 71),(R u124 Z2268 124),Z3654⟩,⟨Z453,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2563 u58 58),Z3868⟩,⟨Z680,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R u120 Z2909 120) u128 128),Z3967⟩,⟨Z885,(R u101 Z1938 101),Z3351,(R Z4044 u114 114)⟩⟩,⟨⟨Z189,(R u120 Z1217 120),Z2345,Z3710⟩,⟨Z503,(R u30 Z1516 30),Z2650,Z3898⟩,⟨(R u71 Z740 71),(R (R Z1763 u106 106) u114 114),(R u57 Z3012 57),Z3985⟩,⟨Z952,(R u120 Z2051 120),Z3432,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4099 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1018 u92 92),Z2193,Z3551⟩,⟨Z334,(R u30 Z1293 30),Z2420,Z3776⟩,⟨Z548,Z1584,Z2753,(R Z3936 u126 126)⟩,⟨Z790,Z1853,Z3233,Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4120 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1124 u94 94),Z2228,Z3615⟩,⟨Z387,Z1395,(R Z2484 u128 128),Z3820⟩,⟨(R Z596 u92 92),(R u30 Z1607 30),(R u120 Z2837 120),Z3952⟩,⟨(R u65 Z840 65),Z1905,Z3321,(R (R Z4028 u90 90) u114 114)⟩⟩,⟨⟨⟨Z162,(R Z4145 u126 126),Z162,Z162⟩,(R u71 Z1174 71),(R u37 Z2278 37),Z3663⟩,⟨Z459,(R u30 Z1502 30),Z2594,Z3876⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1678 1) 37),(R u57 Z2920 57),(R Z3971 u106 106)⟩,⟨(R (R Z914 u90 90) u114 114),(R u37 (R u7 Z1962 7) 37),Z3382,Z4050⟩⟩,⟨⟨Z287,Z1222,Z2354,Z3716⟩,⟨Z514,Z1553,(R (R Z2668 u56 56) u60 60),(R Z3903 u90 90)⟩,⟨(R u71 Z748 71),Z1788,(R u124 (R u122 Z3092 122) 124),Z3989⟩,⟨Z966,(R u120 Z2056 120),Z3437,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4103,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1022 u92 92),Z2203,Z3568⟩,⟨(R u7 Z342 7),Z1349,Z2435,Z3783⟩,⟨Z560,Z1589,(R Z2776 u56 56),Z3940⟩,⟨Z796,Z1868,Z3257,Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4129 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),Z2236,Z3620⟩,⟨(R u65 Z418 65),Z1400,(R u57 Z2490 57),Z3833⟩,⟨Z626,(R u30 Z1618 30),Z2858,(R Z3958 u126 126)⟩,⟨Z868,(R u37 Z1910 37),Z3325,Z4034⟩⟩,⟨⟨⟨Z179,(R Z4151 u126 126),Z179,Z179⟩,Z1199,(R u101 Z2317 101),Z3670⟩,⟨Z477,(R u30 Z1506 30),Z2618,Z3880⟩,⟨(R u7 Z710 7),Z1723,(R u57 Z2924 57),Z3975⟩,⟨Z922,(R u101 (R u71 Z1988 71) 101),Z3388,Z4054⟩⟩,⟨⟨Z293,(R u120 Z1226 120),Z2382,Z3722⟩,⟨Z522,Z1559,(R u124 Z2681 124),Z3908⟩,⟨Z765,Z1814,(R u57 Z3111 57),(R Z3993 u114 114)⟩,⟨Z972,(R u57 Z2070 57),Z3488,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,Z991,Z2132,Z3509⟩,⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1245 57),Z2389,Z3758⟩,⟨Z531,Z1571,(R u124 Z2693 124),(R Z3922 u106 106)⟩,⟨Z777,Z1831,(R u30 Z3167 30),Z4000⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4109,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1103,(R (R Z2220 u105 105) u123 123),Z3575⟩,⟨(R u71 Z365 71),Z1366,Z2456,Z3791⟩,⟨Z572,Z1595,Z2817,Z3945⟩,⟨Z801,(R u101 Z1889 101),Z3267,(R Z4021 u90 90)⟩⟩,⟨⟨⟨Z155,(R (R Z4134 u106 106) u114 114),Z155,Z155⟩,(R u7 Z1148 7),(R u124 Z2257 124),Z3651⟩,⟨Z444,Z1411,Z2554,Z3854⟩,⟨(R Z647 u69 69),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R u120 Z2906 120) u128 128),Z3963⟩,⟨Z880,(R u101 Z1934 101),Z3337,(R Z4041 u106 106)⟩⟩,⟨⟨⟨Z186,(R Z4160 u126 126),Z186,Z186⟩,(R u120 Z1212 120),Z2340,Z3696⟩,⟨Z493,(R u30 Z1512 30),(R (R Z2644 u113 113) u123 123),Z3886⟩,⟨(R u71 Z733 71),Z1735,(R (R u57 Z2929 57) u58 58),Z3982⟩,⟨Z945,Z2022,Z3425,(R Z4059 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4090,(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,(R Z2143 u58 58),Z3545⟩,⟨(R u71 Z327 71),(R u57 Z1253 57),Z2414,Z3763⟩,⟨Z541,Z1581,(R u101 Z2729 101),(R Z3928 u114 114)⟩,⟨Z785,Z1844,Z3225,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4115 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1112,Z2224,Z3610⟩,⟨(R u71 Z369 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2468,Z3801⟩,⟨Z590,Z1604,(R Z2829 u56 56),Z3949⟩,⟨Z806,(R u101 Z1896 101),Z3317,(R (R Z4025 u90 90) u106 106)⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,(R u71 Z1167 71),(R u124 Z2269 124),Z3656⟩,⟨Z454,(R (R Z1497 u94 94) u125 125),(R Z2565 u58 58),Z3873⟩,⟨Z682,(R u37 (R u1 Z1666 1) 37),(R (R u120 Z2910 120) u128 128),Z3968⟩,⟨Z887,(R u101 Z1939 101),Z3352,Z4045⟩⟩,⟨⟨Z190,Z1219,Z2346,Z3712⟩,⟨Z506,(R u30 Z1518 30),Z2651,Z3899⟩,⟨(R u71 Z742 71),Z1765,(R u57 Z3013 57),Z3986⟩,⟨Z958,(R u120 Z2053 120),Z3433,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4100 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,Z2194,Z3563⟩,⟨(R u7 Z339 7),Z1302,Z2427,Z3778⟩,⟨Z549,Z1585,Z2758,Z3937⟩,⟨Z791,Z1854,Z3234,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4121 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1126 u94 94),Z2230,Z3616⟩,⟨(R u1 Z389 1),Z1396,(R Z2485 u128 128),Z3823⟩,⟨(R Z597 u92 92),(R u30 Z1608 30),(R u120 Z2839 120),Z3953⟩,⟨(R u65 Z849 65),(R u37 Z1906 37),Z3322,(R Z4029 u90 90)⟩⟩,⟨⟨⟨Z163,Z4146,Z163,Z163⟩,(R u71 Z1175 71),Z2299,Z3665⟩,⟨Z460,(R u30 Z1503 30),Z2606,Z3877⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1692 65) 101),(R u57 Z2921 57),Z3972⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 (R u7 Z1971 7) 37),Z3384,Z4051⟩⟩,⟨⟨Z288,(R u120 Z1223 120),Z2359,Z3718⟩,⟨Z515,Z1554,(R u124 (R u120 Z2678 120) 124),(R Z3904 u90 90)⟩,⟨(R u71 Z749 71),Z1791,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R Z3990 u106 106)⟩,⟨Z969,(R u120 Z2057 120),Z3439,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,Z2205,Z3569⟩,⟨(R u7 Z343 7),Z1362,Z2437,Z3784⟩,⟨Z563,Z1590,(R u120 Z2783 120),Z3941⟩,⟨Z797,Z1869,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4130,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),Z2238,Z3632⟩,⟨(R u65 Z424 65),Z1402,(R u57 Z2493 57),Z3835⟩,⟨Z628,(R u30 Z1620 30),(R u120 Z2886 120),Z3959⟩,⟨Z873,(R u37 Z1911 37),Z3327,Z4035⟩⟩,⟨⟨⟨Z180,Z4152,Z180,Z180⟩,(R Z1205 u56 56),(R (R Z2325 u105 105) u125 125),Z3689⟩,⟨(R (R Z489 u90 90) u106 106),(R u30 Z1507 30),Z2630,Z3881⟩,⟨(R u7 Z713 7),Z1726,(R u57 Z2925 57),(R Z3978 u126 126)⟩,⟨Z926,(R u101 (R u71 Z1997 71) 101),Z3390,Z4055⟩⟩,⟨⟨(R Z298 u69 69),(R u120 Z1227 120),Z2383,Z3724⟩,⟨Z523,Z1560,(R u124 Z2682 124),Z3909⟩,⟨Z768,Z1817,(R u57 Z3112 57),Z3994⟩,⟨Z973,(R u57 Z2074 57),Z3495,(R Z4073 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717386 ok1717386)
