import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12482723847) (lf 57349) (lf 57349)) (lf 3959775267) (lf 120960776315076) (lf 132507057660081)) (node (node (lf 647199) (lf 125356405981236) (lf 647199) (lf 647199)) (lf 11363716796102272647188) (lf 14967070875) (lf 7449862207)) (node (node (lf 118208171548823) (lf 15033172047) (lf 118208171548823) (lf 118208171548823)) (lf 401441) (lf 107598678076773038304280644) (lf 3375405)) (node (lf 6509830161) (lf 1925327) (lf 9150666052579047833768) (lf 3359067))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 1351106279309082636) (lf 48934106603593) (lf 811059)) (node (node (lf 5436088337) (lf 131953610063926) (lf 5436088337) (lf 5436088337)) (lf 104465886920854) (lf 139103322218715) (lf 3219847)) (node (node (lf 972865490711134356) (lf 131955623329876) (lf 972865490711134356) (lf 972865490711134356)) (lf 55531042021381) (lf 13208364209916567371846) (lf 3211577)) (node (lf 3557105701) (lf 14832738501) (lf 7315742821) (lf 3408231))) (node (node (node (lf 188423) (lf 123155503644696) (lf 188423) (lf 188423)) (lf 11745452199) (lf 53332287234073) (lf 1892567)) (node (node (lf 3422740499) (lf 13422362691) (lf 3422740499) (lf 3422740499)) (lf 1531963) (lf 123710025195679) (lf 3211535)) (node (node (lf 6241394715) (lf 136354743648356) (lf 6241394715) (lf 6241394715)) (lf 98531217821735768159698950) (lf 66527500754985) (lf 3178821)) (node (lf 56628003282983) (lf 44535388905489) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 123156577386536) (lf 92919001391241) (lf 92919001391241)) (lf 7583703057) (lf 136903762026697) (lf 1007675)) (node (node (lf 117110136283283) (lf 16912449603) (lf 117110136283283) (lf 117110136283283)) (lf 4228341791) (lf 141302345474209) (lf 3195163)) (node (lf 10805829783) (lf 7969930299079227113608) (lf 132506789404841) (lf 3178833)) (node (lf 97318121824421) (lf 8265082710607389065360) (lf 62129856946257) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 990910679573102740) (lf 8892402629997261095088)) (node (node (lf 1302673) (lf 138550545711156) (lf 1302673) (lf 1302673)) (lf 12148048020) (lf 6510321755) (lf 210014103650366)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 680003) (lf 107598678076771388835266596) (lf 3522861)) (node (lf 123156108132496) (lf 1053962173398220994) (lf 7449960547) (lf 3408225))) (node (node (node (lf 4630585349) (lf 16912539772) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 66526963769431) (lf 8121131109)) (node (node (lf 11879456905) (lf 13087752250) (lf 11879456905) (lf 11879456905)) (lf 450585) (lf 139103322218701) (lf 3326211)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (lf 125907840344261) (lf 13208364209366475784230) (lf 3391803)) (node (lf 6778429477) (lf 1695823) (lf 7584194661) (lf 3457387))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 119311441764553) (lf 8121032793)) (node (node (lf 10403111059) (lf 14228676692) (lf 10403111059) (lf 10403111059)) (lf 11585104751532957909018) (lf 1843297) (lf 3326223)) (node (node (lf 10478164982626674442252) (lf 138553901154406) (lf 10478164982626674442252) (lf 10478164982626674442252)) (lf 8486466157489704943750) (lf 62129454227497) (lf 3342663)) (node (lf 96218610196643) (lf 53331750363153) (lf 1135037413930598604) (lf 3449251))) (node (node (node (lf 7379382255801213173892) (lf 136350717116456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 131953275027600) (lf 123709622395033) (lf 1711436586065756268)) (node (node (lf 117110136283269) (lf 116561655005256) (lf 117110136283269) (lf 117110136283269)) (lf 516127) (lf 9445746397716005191840) (lf 3473693)) (node (lf 12819095707) (lf 8560262142083443753096) (lf 136905372803301) (lf 3375445)) (node (lf 128104984289447) (lf 5704933395) (lf 62129722499121) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 14228185172) (lf 1335429) (lf 1335429)) (lf 128655344099490) (lf 12617996333166656897046) (lf 1007733)) (node (node (lf 1433759) (lf 109963377180726) (lf 1433759) (lf 1433759)) (lf 3691405351) (lf 6510321749) (lf 141304224686305)) (node (node (lf 84628054144109948558278664) (lf 16643981391) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1613893) (lf 130307497435301) (lf 3424565)) (node (lf 3422904355) (lf 5436448781) (lf 16040960235) (lf 3539297))) (node (node (node (lf 11074084997) (lf 102264782405656) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 66526426882073) (lf 8389566549)) (node (node (lf 14027202705) (lf 116560715481146) (lf 14027202705) (lf 14027202705)) (lf 434217) (lf 53332690034775) (lf 3482023)) (node (node (lf 6107127827) (lf 138552827412566) (lf 6107127827) (lf 6107127827)) (lf 125908377182341) (lf 62129454243941) (lf 3350935)) (node (lf 125906229436579) (lf 909391) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 13745036271621) (lf 102265856147496) (lf 13745036271621) (lf 13745036271621)) (lf 7583703087) (lf 136904298930391) (lf 16712016089)) (node (node (lf 46732801122323) (lf 15301640259) (lf 46732801122323) (lf 46732801122323)) (lf 104466222637210) (lf 12986944728738600517712) (lf 3227925)) (node (lf 1302559) (lf 57729796874309) (lf 66528037642281) (lf 3457353)) (node (lf 127005338443943) (lf 101553901283135817486237712) (lf 7584211047) (lf 3187075))) (node (node (node (lf 106501) (lf 12080144436) (lf 106501) (lf 106501)) (lf 3557187603) (lf 8265118743802991411352) (lf 141304224653501)) (node (node (lf 47830836387863) (lf 126457259802696) (lf 47830836387863) (lf 47830836387863)) (lf 105015911309487) (lf 6913040483) (lf 3211559)) (node (lf 270367) (lf 876623) (lf 136904835899561) (lf 3490133)) (node (lf 128104447385737) (lf 102762974726248130400632900) (lf 13577312605488242360368) (lf 10200743943)))) (node (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (lf 3288637453) (lf 14430036119) (lf 1007715)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 11437260579116744491030) (lf 6241820749) (lf 141304157569248)) (node (node (lf 119307817394325) (lf 117661971955796) (lf 119307817394325) (lf 119307817394325)) (lf 46734143692805) (lf 129757741613220) (lf 3408183)) (node (lf 93469629776035) (lf 100344827939109294114897932) (lf 62129722712165) (lf 3457381))) (node (node (node (lf 13221666949) (lf 10201194520) (lf 13221666949) (lf 13221666949)) (lf 11879702699) (lf 66526426865737) (lf 7852433461)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 991273) (lf 6510338079) (lf 3178761)) (node (node (lf 120409073901723) (lf 136354475212896) (lf 120409073901723) (lf 120409073901723)) (lf 1630279) (lf 66528037642343) (lf 3473729)) (node (lf 125906229436549) (lf 1958095) (lf 132507057873125) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 11274936360) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703057) (lf 136903762043033) (lf 8389615707)) (node (node (lf 46732801122309) (lf 16107044931) (lf 46732801122309) (lf 46732801122309)) (lf 12685099188) (lf 12986944727638820388896) (lf 3227927)) (node (lf 4228112407) (lf 119310502109321) (lf 136904835916005) (lf 3244363)) (node (lf 1384489) (lf 132506252353737) (lf 132507192090799) (lf 3416479))) (node (node (node (lf 253969) (lf 13893009460) (lf 253969) (lf 253969)) (lf 1482805) (lf 6107586587) (lf 140754468831420)) (node (node (lf 87421443301523) (lf 14227767375) (lf 87421443301523) (lf 87421443301523)) (lf 105015844126878) (lf 6913024035) (lf 3326247)) (node (lf 270353) (lf 1679555) (lf 132506789159081) (lf 3424599)) (node (lf 1044931881915957384) (lf 102762974726246480931749908) (lf 141303419347177) (lf 12080021511))))) (node (node (node (node (node (lf 155653) (lf 12483354682) (lf 155653) (lf 155653)) (lf 7181000739) (lf 120960776315028) (lf 141303419117745)) (node (node (lf 647215) (lf 126455917625396) (lf 647215) (lf 647215)) (lf 103915996881045) (lf 122060556427418) (lf 210014909087838)) (node (node (lf 118209782161559) (lf 15034081376) (lf 118209782161559) (lf 118209782161559)) (lf 175926021586976) (lf 107598678076773038304280612) (lf 3391789)) (node (lf 123705863954585) (lf 1794243) (lf 1925227) (lf 3318163))) (node (node (node (lf 872488965) (lf 16107233392) (lf 872488965) (lf 872488965)) (lf 1351139265060618276) (lf 66526426882133) (lf 679987)) (node (node (lf 5436219409) (lf 136351656640566) (lf 5436219409) (lf 5436219409)) (lf 450613) (lf 139103053766869) (lf 3227907)) (node (node (lf 972861642219094152) (lf 136353669906516) (lf 972861642219094152) (lf 972861642219094152)) (lf 97926090784102505085681668) (lf 13208364209916567371814) (lf 3277113)) (node (lf 6778331173) (lf 15906480325) (lf 8389501035) (lf 3424615))) (node (node (node (lf 319495) (lf 125354526933016) (lf 319495) (lf 319495)) (lf 12819226795) (lf 66526963769369) (lf 1892535)) (node (node (lf 3422773267) (lf 13423370312) (lf 3422773267) (lf 3422773267)) (lf 34638576050203) (lf 1008928926708973774) (lf 3244303)) (node (node (lf 6241345557) (lf 138553766936676) (lf 6241345557) (lf 6241345557)) (lf 127008023060679) (lf 57731273269289) (lf 3227973)) (node (lf 56628540137507) (lf 62128917192781) (lf 139104127590605) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 125355600674856) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849705) (lf 119311307448473) (lf 8255135803)) (node (node (lf 99516071190661) (lf 16913031292) (lf 99516071190661) (lf 99516071190661)) (lf 516155) (lf 141302345375905) (lf 3375389)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 136904835915977) (lf 3211601)) (node (lf 92919941079177) (lf 8855446076609906966672) (lf 62129856946225) (lf 3359103)))) (node (node (node (node (lf 9518817198302440767492) (lf 1695751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 1433745) (lf 102266795671606) (lf 1433745) (lf 1433745)) (lf 103366241058964) (lf 6241869909) (lf 1720442135247568958)) (node (node (lf 13745439023113) (lf 15436734566) (lf 13745439023113) (lf 13745439023113)) (lf 811075) (lf 107598678076773038304034852) (lf 3522863)) (node (lf 1335331) (lf 5436448837) (lf 8255299691) (lf 3440993))) (node (node (node (lf 4630683653) (lf 92369177608216) (lf 4630683653) (lf 4630683653)) (lf 3288719403) (lf 53332287348761) (lf 8121131093)) (node (node (lf 14026940553) (lf 109963645616186) (lf 14026940553) (lf 14026940553)) (lf 991287) (lf 139103053717709) (lf 3350935)) (node (node (lf 2080595987) (lf 126458199326806) (lf 2080595987) (lf 2080595987)) (lf 125908377215173) (lf 131407143297191) (lf 3440955)) (node (lf 6778298373) (lf 663631) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 136903762043093) (lf 1693419988130267224)) (node (node (lf 84672462880915) (lf 14362001475) (lf 84672462880915) (lf 84672462880915)) (lf 11585104751532957843482) (lf 53332690018385) (lf 3408145)) (node (node (lf 1279072873855795220) (lf 136355548954736) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 1646665) (lf 66527500738633) (lf 3375433)) (node (lf 100616656707747) (lf 62127843385361) (lf 1957999) (lf 3473785))) (node (node (node (lf 7379454313395251101828) (lf 138549740404776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691421747) (lf 136904298930329) (lf 1711436586065756252)) (node (node (lf 954846693886673028) (lf 117661166649416) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228341815) (lf 9445746397716005126304) (lf 3490077)) (node (lf 14966841503) (lf 647245) (lf 132506789388489) (lf 3391829)) (node (lf 128104447402121) (lf 6107619411) (lf 13577312605488510992464) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 14362001415) (lf 1597573) (lf 1597573)) (lf 3288686629) (lf 12617969311018801217558) (lf 958563)) (node (node (lf 1695903) (lf 12214460470) (lf 1695903) (lf 1695903)) (lf 3691405335) (lf 6510321741) (lf 141303956250849)) (node (node (lf 88520954929301) (lf 16644694136) (lf 88520954929301) (lf 88520954929301)) (lf 46734412161093) (lf 129757943210180) (lf 3473717)) (node (lf 11208532131) (lf 6241755205) (lf 15906726059) (lf 3375461))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 53332287332425) (lf 8389566517)) (node (node (lf 7674638256168252833928) (lf 117660227125306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 434201) (lf 6510338139) (lf 3514795)) (node (node (lf 6107389979) (lf 125359358771296) (lf 6107389979) (lf 6107389979)) (lf 7822338331541218279556) (lf 66527500755045) (lf 3375425)) (node (lf 99517145063557) (lf 1712335) (lf 8389501029) (lf 3457393))) (node (node (node (lf 22541129293829) (lf 11274838056) (lf 22541129293829) (lf 22541129293829)) (lf 401449) (lf 123709622509721) (lf 140754200363224)) (node (node (lf 5704458261) (lf 15302418532) (lf 5704458261) (lf 5704458261)) (lf 103366643761306) (lf 12986944728738600517664) (lf 3326229)) (node (lf 4228128799) (lf 99135754527527676485877828) (lf 62129453998121) (lf 3490121)) (node (lf 127005875314855) (lf 101553901350691461298487312) (lf 7584210991) (lf 3219847))) (node (node (node (lf 630797) (lf 13087703092) (lf 630797) (lf 630797)) (lf 3959873587) (lf 6376104027) (lf 141304224522429)) (node (node (lf 47832447000599) (lf 131954818023496) (lf 47832447000599) (lf 47832447000599)) (lf 105015911309471) (lf 7181475939) (lf 3227943)) (node (lf 6509830175) (lf 876635) (lf 128108474212521) (lf 3539285)) (node (lf 792726454291169416) (lf 102762089264516544363790356) (lf 13577312604388730732592) (lf 10201653272)))) (node (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (lf 7315267621) (lf 999917878962077846) (lf 1007699)) (node (node (lf 2214731785) (lf 123157516910646) (lf 2214731785) (lf 2214731785)) (lf 105015642742935) (lf 8389369941) (lf 141303889133792)) (node (node (lf 119307280490633) (lf 123159530176596) (lf 119307280490633) (lf 119307280490633)) (lf 55530236715013) (lf 1062977070777794724) (lf 3506487)) (node (lf 1351717) (lf 14027432133) (lf 68727060930667) (lf 3506533))) (node (node (node (lf 13221798021) (lf 13892780056) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 48933972287513) (lf 2040039)) (node (node (lf 3422724115) (lf 131953878499386) (lf 3422724115) (lf 3422724115)) (lf 991257) (lf 6376087639) (lf 3293449)) (node (node (lf 119857371898002) (lf 138553498501216) (lf 119857371898002) (lf 119857371898002)) (lf 56630687899719) (lf 62129454243913) (lf 3506497)) (node (lf 1026913085091496068) (lf 1712209) (lf 139104396091627) (lf 3391859))) (node (node (node (lf 92919001325701) (lf 13892911144) (lf 92919001325701) (lf 92919001325701)) (lf 3288670225) (lf 123709622493385) (lf 8389615675)) (node (node (lf 83418980840614172431630340) (lf 16107724912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 16912982202) (lf 141302345490649) (lf 3277079)) (node (lf 6375596055) (lf 128107668971721) (lf 128108608659625) (lf 3293515)) (node (lf 2751782949) (lf 123709085524113) (lf 132507192058031) (lf 3441021))) (node (node (node (lf 385041) (lf 116560312827956) (lf 385041) (lf 385041)) (lf 3557187621) (lf 104576584825608357357961242) (lf 140754468700348)) (node (node (lf 100615582834835) (lf 14228774996) (lf 100615582834835) (lf 100615582834835)) (lf 105015575691422) (lf 1876069) (lf 3375401)) (node (lf 6509830161) (lf 1794253) (lf 136904835670185) (lf 3473751)) (node (lf 1044931881915941000) (lf 102762974726248130400518164) (lf 132507057856689) (lf 12080701492))))) (node (node (node (node (node (lf 286725) (lf 1597575) (lf 286725) (lf 286725)) (lf 7181131819) (lf 118761551593620) (lf 9445818464107210014928)) (node (node (lf 9961593105864873607174) (lf 131953475846196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12617949348) (lf 1810525) (lf 210014909087806)) (node (node (lf 7895918115861830975622) (lf 15301640271) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 565315) (lf 107598382910851810972958756) (lf 3440941)) (node (lf 123705863905425) (lf 1925315) (lf 7449976939) (lf 3342687))) (node (node (node (lf 1409359877) (lf 16643981319) (lf 1409359877) (lf 1409359877)) (lf 1351139265060618252) (lf 48934106603545) (lf 13651140117477859147826)) (node (node (lf 82209907429036952849055752) (lf 138550679928886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691421721) (lf 123709890928845) (lf 3252619)) (node (node (lf 972865490711134344) (lf 138552693194836) (lf 972865490711134344) (lf 972865490711134344)) (lf 97926681079912863791333380) (lf 13208337187768711561254) (lf 3309881)) (node (lf 55528894308389) (lf 15906611405) (lf 68727060930661) (lf 3457383))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 16040452263) (lf 66526426767385) (lf 1761463)) (node (node (lf 10134659219) (lf 1695939) (lf 10134659219) (lf 10134659219)) (lf 11584834533905444192282) (lf 1008928926708908190) (lf 3260687)) (node (node (lf 6241394709) (lf 131956831289446) (lf 6241394709) (lf 6241394709)) (lf 7896134315035445444742) (lf 66528037642341) (lf 3227975)) (node (lf 56628540203047) (lf 53331750395921) (lf 1080994218402152652) (lf 3408249))) (node (node (node (lf 110512261177481) (lf 126455112319016) (lf 110512261177481) (lf 110512261177481)) (lf 132503030800529) (lf 136903762026649) (lf 2072701)) (node (node (lf 117108257235077) (lf 13422420040) (lf 117108257235077) (lf 117108257235077)) (lf 516151) (lf 9445746397716005191888) (lf 3391773)) (node (lf 14966595743) (lf 8560262138234951729288) (lf 136904835915945) (lf 3244369)) (node (lf 128104447402149) (lf 5839167571) (lf 62129856913489) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 128654538793122) (lf 48934106488855) (lf 9445818464106941382832)) (node (node (lf 1695889) (lf 12214362166) (lf 1695889) (lf 1695889)) (lf 103366241058964) (lf 8389369947) (lf 141304224751857)) (node (node (lf 1677910037) (lf 16107044943) (lf 1677910037) (lf 1677910037)) (lf 1614019) (lf 130307766132933) (lf 3375413)) (node (lf 2617548835) (lf 6241787981) (lf 7449960491) (lf 3490145))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 66526426882121) (lf 8121131061)) (node (node (lf 11879587985) (lf 12482895930) (lf 11879587985) (lf 11879587985)) (lf 8120623145) (lf 1135030266232520908) (lf 3416479)) (node (node (lf 3959676955) (lf 131955757547606) (lf 3959676955) (lf 3959676955)) (lf 117111478853765) (lf 1071984270166769830) (lf 3506491)) (node (lf 99517145063587) (lf 647239) (lf 8389533805) (lf 3375473))) (node (node (node (lf 1630343) (lf 98967321215016) (lf 1630343) (lf 1630343)) (lf 401455) (lf 119311441764505) (lf 17249018089)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 105016045559979) (lf 53332690018337) (lf 3440913)) (node (node (lf 1279072873855795212) (lf 138554572243056) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 44535120453701) (lf 66527500738601) (lf 3408201)) (node (lf 127004935774371) (lf 62128917192721) (lf 62129856929895) (lf 3506553))) (node (node (node (lf 139277) (lf 100067638165556) (lf 139277) (lf 139277)) (lf 3959857203) (lf 136903761928345) (lf 1711436586065690716)) (node (node (lf 954862087049461892) (lf 123158724870216) (lf 954862087049461892) (lf 954862087049461892)) (lf 4228341807) (lf 9445746397715736690848) (lf 3522845)) (node (lf 8191210140627843104918) (lf 876621) (lf 132506789388457) (lf 3424597)) (node (lf 97318121808009) (lf 5839151123) (lf 13577312605488510992432) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (lf 7315267627) (lf 12617996333166656798742) (lf 958547)) (node (node (lf 1695919) (lf 13893025846) (lf 1695919) (lf 1695919)) (lf 4228309015) (lf 8389402717) (lf 141304157634800)) (node (node (lf 84122774184073) (lf 16912449615) (lf 84122774184073) (lf 84122774184073)) (lf 55530505183301) (lf 129757943210148) (lf 3522869)) (node (lf 11476967587) (lf 7315497029) (lf 130857723322538) (lf 3391845))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 66526963769429) (lf 7852564565)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 991285) (lf 53332690034719) (lf 3547567)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8412634141899923931268) (lf 57731273498697) (lf 3408193)) (node (lf 125906229469349) (lf 1695943) (lf 7315693645) (lf 3482023))) (node (node (node (lf 40133315338245) (lf 13087604776) (lf 40133315338245) (lf 40133315338245)) (lf 401425) (lf 136903762043081) (lf 1024123)) (node (node (lf 5704425477) (lf 15435874371) (lf 5704425477) (lf 5704425477)) (lf 104466155389082) (lf 12986944728738600452128) (lf 3162391)) (node (lf 6375612447) (lf 99135754527523827993837576) (lf 66527500509225) (lf 3162443)) (node (lf 100617059360931) (lf 101553901350691461298454544) (lf 7449960551) (lf 3375485))) (node (node (node (lf 13691388045) (lf 109963242962996) (lf 13691388045) (lf 13691388045)) (lf 3959840803) (lf 6241869851) (lf 139104127525053)) (node (node (lf 84022336846697872777953286) (lf 136352864600136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015844192430) (lf 6778806307) (lf 3260711)) (node (lf 270361) (lf 12175328519692063703106) (lf 136905372803273) (lf 3359063)) (node (lf 1044931881915957412) (lf 102762974726248130400632852) (lf 132507192107217) (lf 11274616839)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 7315267597) (lf 1777753) (lf 1007667)) (node (node (lf 3288473609) (lf 125356540198966) (lf 3288473609) (lf 3288473609)) (lf 12819292311) (lf 8389369933) (lf 3187075)) (node (node (lf 119307817394313) (lf 125358553464916) (lf 119307817394313) (lf 119307817394313)) (lf 55531042086981) (lf 1892455) (lf 3522871)) (node (lf 3557072931) (lf 14832771277) (lf 7584194667) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 116558433779736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 66526426865689) (lf 2040023)) (node (node (lf 5570207763) (lf 136351925076026) (lf 5570207763) (lf 5570207763)) (lf 8120508441) (lf 6376054815) (lf 3326217)) (node (node (lf 119859250970779) (lf 126459138850916) (lf 119859250970779) (lf 119859250970779)) (lf 98530627489893313900199942) (lf 62129454243881) (lf 3522881)) (node (lf 1026919682161262724) (lf 53331750395977) (lf 139104127639781) (lf 3424627))) (node (node (node (lf 110511187370117) (lf 116559507521576) (lf 110511187370117) (lf 110511187370117)) (lf 7583703081) (lf 136904298930389) (lf 1007723)) (node (node (lf 99516071190675) (lf 16643981379) (lf 99516071190675) (lf 99516071190675)) (lf 16912982196) (lf 123709890961617) (lf 3326231)) (node (lf 86441664369572614550798358) (lf 119311039013001) (lf 136905372803303) (lf 3342667)) (node (lf 2751782921) (lf 132505178546321) (lf 1076488969238724782) (lf 3473789))) (node (node (node (lf 647185) (lf 117659824472116) (lf 647185) (lf 647185)) (lf 3557187605) (lf 14967087323) (lf 139104060407996)) (node (node (lf 118207768879251) (lf 14362001487) (lf 118207768879251) (lf 118207768879251)) (lf 516145) (lf 57731139018789) (lf 3522857)) (node (lf 794657) (lf 1925325) (lf 9150666052579048063176) (lf 3490135)) (node (lf 1400875) (lf 121510599237781) (lf 141303419347153) (lf 12214255623))))) (node (node (node (node (node (lf 548869) (lf 13422362631) (lf 548869) (lf 548869)) (lf 10994736881380318601250) (lf 120960574849172) (lf 9445818464107210014896)) (node (node (lf 1187975) (lf 136351522422836) (lf 1187975) (lf 1187975)) (lf 12617949332) (lf 53332555817045) (lf 210014908956734)) (node (node (lf 7896026205551422750854) (lf 15302516836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 581699) (lf 107598678058756990325784612) (lf 3457325)) (node (lf 88521290481808) (lf 1925339) (lf 7315742763) (lf 3375457))) (node (node (node (lf 2483101701) (lf 16644104312) (lf 2483101701) (lf 2483101701)) (lf 1351139265060569100) (lf 53332287348809) (lf 8389599349)) (node (node (lf 10805715081) (lf 12482797626) (lf 10805715081) (lf 10805715081)) (lf 450601) (lf 139103322218709) (lf 3285391)) (node (node (lf 972865490711117960) (lf 123159664394326) (lf 972865490711117960) (lf 972865490711117960)) (lf 117111747322053) (lf 13208364209916567142438) (lf 3359035)) (node (lf 3557072901) (lf 14832738445) (lf 62129722662989) (lf 3506535))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 123709622509781) (lf 2039929)) (node (node (lf 10403094675) (lf 14227767363) (lf 10403094675) (lf 10403094675)) (lf 11585104751532957909034) (lf 1004422578034032798) (lf 3293455)) (node (node (lf 1279039888104259596) (lf 136354877866086) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 8486430125394151096454) (lf 62129454227529) (lf 3260743)) (node (lf 88858040197222780681601030) (lf 62128917192777) (lf 1135039063399416012) (lf 3424633))) (node (node (node (lf 110512261243017) (lf 131952670539816) (lf 110512261243017) (lf 110512261243017)) (lf 97318457376912) (lf 136904298930377) (lf 14020088513050675347548)) (node (node (lf 117110136316053) (lf 13893173320) (lf 117110136316053) (lf 117110136316053)) (lf 516143) (lf 8302034753247350751392) (lf 3440925)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 128108608430249) (lf 3342673)) (node (lf 97318121824393) (lf 6107603027) (lf 62129856716849) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 14227767303) (lf 1204357) (lf 1204357)) (lf 128655344124075) (lf 12617996333166656897094) (lf 9445818463007429755056)) (node (node (lf 1302663) (lf 13087719478) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 1677910025) (lf 16107823216) (lf 1677910025) (lf 1677910025)) (lf 1630403) (lf 130307766132901) (lf 3391797)) (node (lf 2886000675) (lf 7315529805) (lf 109412288176133265261609002) (lf 3514795))) (node (node (node (lf 10000343173) (lf 100065759117336) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 48934106505241) (lf 8389566565)) (node (node (lf 14027071633) (lf 13893058618) (lf 14027071633) (lf 14027071633)) (lf 8120623129) (lf 1826911) (lf 3449251)) (node (node (lf 3959644179) (lf 136353804124246) (lf 3959644179) (lf 3959644179)) (lf 125907571875973) (lf 1908841) (lf 3522875)) (node (lf 125905424130211) (lf 778319) (lf 7584194637) (lf 3408241))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (lf 7583703087) (lf 123709622509769) (lf 17249018073)) (node (node (lf 5704425491) (lf 15033983072) (lf 5704425491) (lf 5704425491)) (lf 104466222637226) (lf 53332555735073) (lf 3490065)) (node (node (lf 1279072873855746060) (lf 138555109113976) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 40136939708425) (lf 66528037642313) (lf 3424585)) (node (lf 100617059377319) (lf 101553310987325458780586000) (lf 7584211051) (lf 3539321))) (node (node (node (lf 5167521805) (lf 102266661453876) (lf 5167521805) (lf 5167521805)) (lf 3557187619) (lf 9150593986187843240136) (lf 1711436585663037532)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 4228341791) (lf 9445746396616225063072) (lf 3522847)) (node (lf 1318945) (lf 745551) (lf 136904835899593) (lf 3473749)) (node (lf 128104984289445) (lf 1744981) (lf 13577312605488510795824) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 7315218469) (lf 12617996332616565440534) (lf 958515)) (node (node (lf 927837191354318982) (lf 116560447045686) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691307031) (lf 68725718556749) (lf 141304157634784)) (node (node (lf 119307280507029) (lf 16913129596) (lf 119307280507029) (lf 119307280507029)) (lf 55531042054213) (lf 127558718357668) (lf 3359031)) (node (lf 11476983971) (lf 7315628109) (lf 1941613) (lf 3424613))) (node (node (node (lf 11074183301) (lf 109961363914776) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122169894) (lf 53332287332377) (lf 7852564533)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (lf 335897) (lf 6510338135) (lf 3383707)) (node (node (lf 102815008776339) (lf 131956428636256) (lf 102815008776339) (lf 102815008776339)) (lf 8412670172895966150788) (lf 57731273498665) (lf 3440961)) (node (lf 125905424130181) (lf 1827023) (lf 8389501005) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 925745) (lf 119311441666201) (lf 8389615723)) (node (node (lf 5704687637) (lf 15436636262) (lf 5704687637) (lf 5704687637)) (lf 139100906021045) (lf 12986944728738332016672) (lf 3211543)) (node (lf 6375596059) (lf 99135754527527676485877768) (lf 132506789404901) (lf 3195211)) (node (lf 8486322024707295297670) (lf 132506252353741) (lf 7449927727) (lf 3391869))) (node (node (node (lf 13691363460) (lf 12080242740) (lf 13691363460) (lf 13691363460)) (lf 3959840787) (lf 6376087579) (lf 140754468831452)) (node (node (lf 84023517438318590189256710) (lf 138551887888456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015844192414) (lf 7181492323) (lf 3309863)) (node (lf 6509830169) (lf 1695949) (lf 136905372803241) (lf 3408215)) (node (lf 1044928033423917192) (lf 102762974708232082422267924) (lf 141303419363505) (lf 11275395112)))) (node (node (node (node (lf 873787397950718084) (lf 15435874311) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315169293) (lf 53332287348821) (lf 811091)) (node (node (lf 5435957257) (lf 126456051843126) (lf 5435957257) (lf 5435957257)) (lf 12282290327) (lf 123709890978005) (lf 3195139)) (node (node (lf 720660063086346376) (lf 126458065109076) (lf 720660063086346376) (lf 720660063086346376)) (lf 46734412128261) (lf 61029942616163) (lf 3178809)) (node (lf 6778298403) (lf 15906513101) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 16040468655) (lf 66526963769417) (lf 2039991)) (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 11511308763640348606488) (lf 105784551419033653416149022) (lf 3162383)) (node (node (lf 2214813717) (lf 131956697071716) (lf 2214813717) (lf 2214813717)) (lf 98531217785703672605851654) (lf 66527500755017) (lf 3547567)) (node (lf 1368103) (lf 62127843418185) (lf 139104396091621) (lf 3506547))) (node (node (node (lf 110512261111941) (lf 117659019165736) (lf 110512261111941) (lf 110512261111941)) (lf 62125695639569) (lf 123709622493337) (lf 1007707)) (node (node (lf 117108257235091) (lf 16644595832) (lf 117108257235091) (lf 117108257235091)) (lf 1564735) (lf 123709890896033) (lf 3375385)) (node (lf 10805829787) (lf 8560262142083443769540) (lf 132506789404873) (lf 3490125)) (node (lf 89464347790445215167578120) (lf 132506252353681) (lf 1974385) (lf 3506557))) (node (node (node (lf 385055) (lf 123157382692916) (lf 385055) (lf 385055)) (lf 3557072917) (lf 14832853147) (lf 8255299679)) (node (node (lf 100615985504407) (lf 14362992726) (lf 100615985504407) (lf 100615985504407)) (lf 516129) (lf 59930162274341) (lf 3195179)) (node (lf 6509830169) (lf 1794255) (lf 9150666052579048063144) (lf 3539287)) (node (lf 3959808043) (lf 119311307415701) (lf 141303419347121) (lf 12214919222))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c61bb88c507660ed419b836294df18a4315888113ea2472536c7d30dad29ae46f8a1f124529a63cc87b50edd299e2b885770aca23bc4798a0111e1299600f8a6383960a82530c6eb0f1e1f7a52fc23d02c6025a52cc6e1013a026c03c8027004a00a401180030e2211d424c8a589407194c301863b0c7a280a52ec8a11402227a52dc9211402247a52cc9ad026a0884136870705021ac43894a5787660ed41b34a5589221c460a786e70d5e1c443b682810c460fe2376c773029e1ad635a86ec94a71f743da870694a323bc505899d051125ee4bd8794949f0cac28b4a4d8f5e292e3ec87949493118c19581230a2e037c0d7801e837b07ec0fc81930379291e0d68284948b252c500894694872524500894c946316cc24d8a31044d28861fb89390eda12445104a41861a145a51fc7f710b62154434846d13ea18ec31e8349147b0d9c1b2839b066d28ee31583fb092210d45114a398d5e1e2a51bc423146b0f941fb4a33844228c60a787070f6a1ba2517c34306cd0fee248843507f528b6231812494571b5c514c7d30dc11c0e3ec8702944f03741434a2592f211b406e8122944713644edc9db0ed526464c8879494431abc373814e8e1f1c3c39a4a1d88c6287250fc463003e287606f812294371f4c37f4a198982120a50bc88713ea248a4d6c07b000a1bfc4f589ac942b221c4f689408deb01e403d805100a60a5c37a4a1393ea06b406e8a119192007a507c3e50c6a1892506c3d906cd27ce43a89f311d1282e43a81b511dd28263478652940f11b42318922940b0f642774a0386920d9a500c4f10b5214c411389fd0a0927fe113850913fb1c144fdc7c90f2d27e64548803003d27de42b88ef0ada23ca4fac0e708c6048a4f9c9f108ca23d24f8c0e7024527be2368457125d27b62b981b503ed27ae1b98133040d26b63ab86e100fa01e40038003026a08141ba46f5800a000c00080f5038e1b6c328c7ab0de914464ea89ad0a2223a431a88ef0ca2279c4f4c2a710ad279e2b886528ca31444474863111ee18d447788c30c7e194444882a710ae06d428a82890a2e170c01c83328fc71f8c18149e58d06275e4e087868a23275c28849e385d61a1a4ecc08506ea1b043e987568a232754288880911860a9c42b89790511269e22e89e08a230384144800f1186276447b8511095618fc44882a7134e215c41b81b508ca0cd4202451181c2276447b8289001e26b446184070a220cd41d186768a23101c288867693c3129c20149d981c20a2431789e111dd26b64d688f70c4e18bc31988f511de21d44ec89e1836a215c31f82a711211e363c7878c93bf134c4eec7d713b71f643c449d9935a23dc31388f50c6223a431988750512275e07389a7106d27264c687ae938727043d649bb81c20a1a4d6c9c3106e26b415d88f4935b26b44e18837139215c44dd49c9938620dc4e48875135a275c0da89ba93af26b44e489b110e9269e31f89ae8fc7269c3f149c993860acc41b49c39386272443a862d11ea0b944eac63f11211e8e3e487a29393270c4d688091186275406e89b313920a124eac28713930b5c17188aa938727244e188ec93931a3c47a862b0c5a23a443a80e7094e271622f84029387270c4e2887513aa23d431588e901ce11344e449d58c7a270a4e2c62d0c7a23d238ec6b50e39270e30888eb096e1a1c3f186b70e66271443a862d138623d24e9c2570605272e2b88514938b23ac30884b70d0e1fa435787790fce1ab439487e30d6e1e1c26489c5139623a44e8c41f139f12444e6c17d09a5272e23280e71393100c4e3c673050d271647589ad0c2a23d4315896f11d2104407380ef0c2e184440488c3050e0a2416b89b31156032c09482c893871a34479825702fa0c0a4e0c7e50fc526b6477862911ea1a3c476868d11e618d4474863710ea185430888c3138220dc31d863d0c7e23c447588910ba210ac25b80f305ca26b434249c188ca039c20184050ce612ac19a803b051926fe142828701c225e24dec7a30f921fa24ddc2b710ad26e63e487c6936f26243e149b58ba217b24d9c1b10372007a4d8c5150ce20a124d7c2a9112126b620889ab8fd226a63e48778934f1f9439949a5886223aa38ac6b50e29268e312866b0f721f943ea49a181be100a4cec8c301ce038c28b899d0a29267e24d866a933b0e8c199499b830a025a4ccc7b90c49265e3a486c9810a1aac3644995892a134a4c9c19703ad1dc6359877093231f6439a498f8e6a26363ec87d693171e4c4c4c7e50f3d1c5e3f287168377003c00c81ba8d4b053c0a58071025e04b400580850d3e1f4c36046a380161a9435149878f6a1e6239ec6b50e7926163ec876a9307002c1ba86a30f821d624c0c4a70ced25fe1ef82650c1925f63eb897b8fb21f12387c7d90e1d25e60d681b3003d25de2b081d303f125d645588b711620c5c1f84973832a08341c2c385003d0fce1f9861507f525c624484b109a525be4b78429087e23aa4b7c927085a23b24b6c429088620fa4b5c9190852246a4b4c32b0801259e44c8429113525964aa82bb05560ad415c888f105e213c4ad886c92c7258449e8539127d25862a285331289257e44e85451141257645182a712ae0aa4434884912b70a14143895981ba038c0d6801e92af0a8c155888692ab1ffc4a9c2ab104d254615182a91059) (q (ReplayFast.packedGroup 6 0x49453b8a21031202440b181bd04d2298c5428a589443008402780ef02da29dc0118029004a009c04d8119148a0494539895914ae09e404c8183012e07240de823d054229644f98a210ca5296615188a28653295c1b2836706520f8a528c6370c7224720b6c02300520094013809b023205b4522c46d08d2281c49c863914a905b6028807900060004528816d04f20084077804f024603b400c8a4494a309e401080ef009e048c07680190c7229165358a418c7e262e151889682db0a8c52c8a6d01e9046637a805500a201f403c80270052001c001800102da0464297898b10ea159c2b988831102280e27886290a0e1e4c3ca86b70d5a1e7c3e285250c96103407b89ad867a1b6c3d5874693170464297816d0dea03bc02a80270052013c4c5804b101227b42bc856714de2074411882109e229e43c986b70f3e1744291498b82da04a4077809f0136015404c80250052013c010898b1186239c50988e9147623b44d68979824a048c0c180dd012e007c4bc81c9140307cc11c8198931704640b680ef013e027404d8027004a00a4011804f0af2159c2b989f5140211a44c54a01823215cc2b38579013a009c01480231406234c46d8a0111ad280e077804f024a008c0148025004e026c04e809f02da04642bc85670ae627d44c581830246037404c8021003e25e45018a41012e07240f9823d05420aac52e4a4186ee0ecc1da833706c1280e0778099009e241c04b81c903e60aac11e82a11139262e4c58a031476296a501c937140224d24c5ca03123904660b680ef013e026c02a80250052013c0108119100a012c02687fb101227b44fa8811147a28ec2348818823305b409480ef013e026c02a8099004a00a402780210232230c43a898b142626b44744a258d5a287e3e2864a9427039c4df8a7d051126b620e8055013e027404d805100f2009c01280290046000c0008a3b0c5623b422988eb07ca0fdc3b686af0dce1c140a78221093226b435086d7055603d24c5c8e71186049409180dd01ce007c4bc88e903ee28ec0e48a4911d9256e32a85b30cd12566231832b149e06bc00f80df080904660b686f5025203bc04f809b0132009c0128029009e00844ac811912b60494234846310fe28ec43d495b8042013c0148025004e026404d809f01de04a437a816d12b2046427d81bd10f2256c4c58183148a025a4c5c0ef013206240b18a4092b721e411d8097030621fc51d887b14ee072c4ad411993ea262c2348a13144a07dc50f8119023e037400f81cb1461046608c8288943f0a2450f80dd0396007a4c5c4fb13ea29c4092812301ba29cc4bc801f03ee07244c58a498306025a4c5c62909f6007c51e81cd0672292451d898b123d29263148935131714cc2788a7913161492509c8c91476233a4acc16d025203bc04f809b01320094014804f0042256443988791102292443d8a3b10fe11a40928183012e284c11d8a45847a2906150895a942707e40e7895b855621b24acc9f5142625644f681b514820a2406e801f0396256c2348a1f14630aac44b4a1f94762856155889a92b706d4520828901ba04944f6823b04d206d400f895b0a2a065c30085bf06ce0b6c1da809702c60b524acc907123a28ec4998469024a048c0c18959012e08ec0fb4a1383f207ec5438193036a11a450f8a03947624ca0b6c09d00aa009c014802302da280c53388f48cb7196c3354a038af2159c2b9857b148a25020b6c0ef00aa013c01084c302d927fe4c5850693e718ec31e83488ddb29ec51e44c3900a012c02687fb1012209c4f689f508da28f20b6c021009e008c01480250132015404d80ef02521bb404e80271406230c43a88f513e6256c5098a3111ee29f4461895b05ae144447381f7051208ec06e8269012e007c34681cb039a194c478863d08d6046427882f513fe05b42cb84c308fa19da509ca5110e9280e010804f004600a4012809900aa026c07781290dda02740138a03142a284c46f8887144b28944bc4a1388da2a2409282690122062450988851402290e31d8882942711b40918a13141228c431d8a42942b078450a846d024a048c4ac89ed10e621e4542865304d218ec31e809106920624510c4e306cd256644088d312b1280e010804f004600a4012809900aa026c07781290dda0274028807d00f2009c0038003000207dc11d8269140613ec544891311be221c50b8a3113ea18d44a78289050a037416b801f117a0734099894709e227fc2da85a106ea1d5c35086d701ee102c1f28349147a10742348a20951313ec2368a8910f22a12544c46d13ea29c4542c6530c0618ec31e836906ce0c341a44a039406250450b85150b2e16fc113894f0e0e126c35886e9029d280e2368a030ca62a062ff85149407241c4698a028ddb07e40fd804b03261bb44618875003e289606e80ca8ddb07ec0fc8193009629dc5408a85037a289431a8a87083a11b423489ef12720f9424886ed07ed2a1e0fc804b03f6048c06e8a7312f12a160fd81f90326012c0da887310f2221c23681250ca618ec31e863f0692075c1b380911507138c0c44a2583f2012c0fd81bd11a628944a04a81940e21ec509812294a7089c529866894ff1ed43ee4a7d92f20a0c0654a7b86ce0d9419383e294f313c42998506943f234c50f891c94ef118c50e8a75803e29ce186830f06c9) (ReplayFast.packedGroup 6 0x13c07786d513ea130c003809f01360094014802308ae11a420e81470dca1b9c35686af0f121db423a891b123212dc26b44758c5628ec23a479f809e03bc36a89f50986001c04d8027004a00a401180210f3e2014025804d102227b40a3862b103a28f437385670d5e20843cb8a788f3f008402780ef0daa27d409180dd0986001c04e809b004a008c3cf88c9003e051c37286ad0e6a0c0c15582df14c6225a3cfc021009e03bc36a84c3000e027404d802500461e7c16084c30c56001c04e809b00a201ec03c8027004a00a40118005000600040a386e70dd21abc358876d0e0e28dc07b86d70d421bfc2c3479f824603740a386e50d5a1cd4181879f05560b7c4548a6511151e7e0a386e50d5a1cd417183028dab130c02a86d50dbb0ad443a46d58986001c077809d013600940148023009e008436a46ab8dba0dd4355875c8e2312dc34346d5856a1fec43981470dca1b9c15586ad0d5e21b439a876d06060b7c531801f143a21ec3158a370c8a21f2261c007013a026c02a8099004a00a4011804f00421b5426188f5028e1b94356873506060a544ea44c381de09e4261882711be285c0a386e70d5e1db43cf812301ba1c4400f479f883a11a41f9849112711c4607781470dca1ab439a830305be0a543cf44c393ea09e4236857b14e6295c2618a5c8dab015436a87108e8f073c17882a08e3f15ec2af471190ea256447a46d5800e03bc04e809b00a6014404c8079004e00940148023009e00840018001028e1b94356873506060b7c14a80f50daa1a7438f82bf148a0494091874701da005400c8711122629ac13588a314aa0a8449c81cf14911c462bd863f112e18e452a87111136126c50488a48e8f0fbc3a3882714d61e7e53188a28e8f28742bd8a7314ae18fc3ff801f0e8e2a1435b45878442089c2c382068f2b0f6423484ee8deb27043ea46b783f2064c0fd457f84c607e22afc46d0ca509ae4438639124508f6528887b0c6a22020eac1af03ed046602689f2800f09ac11e852f00a6014408c882b00aa215c37a80ef013e02740138029009e280c0ea856b0abe218c432862909e229e43c987950d6e1ab43cf87c50a4a27d402988630c52014402a807d00f2217400380030002192c1558423135a03d20eac04f00a603bc08c805510ae0144415826b03aa27d442e41d58042013c014802700a6027404f80ef0232015442b8051105608f41358a03013602640128a3b10c211a432387f710aa216c1558123024a213c06e8183003e025c0ea82a10486190c0cc81b10afd280e29788690aea158c2b789f510ce2194431885d09e218d428387950d5a1ebc2d485f284d7014c08c884d00a6046413582b510d109ae11e852f00a6015408c88570136014403c8027004a00a401180030002158c2b7886504d6218a11ec021009e008c0148025004e0264029809b01de046402a885700a220ac04f823d140627d4511c2b51099280e11e87f710b6215442e8a3b10c211a409181250306025c15a884d01ba007c155884f03aa0a8412186450c8606641a481b1147926ce3ec86e4847b08f443489b3109a27ae31f89bf8546213a4d9c86908da048c3fb885b10aa28fc06e8653136627cc28a85fd06cd08f643487f710b6215411e885d0e8f11b409289f30ca60d941b3832b09c61bb211ec86908da1fdc42d8855024a08f44268a3f0ca627cc1b384e3065108f631c871114aa126c4308a0910d5046637a805500a201f403c80270052001c0018001023220dc11e852f0ace15cc2bd88451086280c424423d80a20464515882d047a00843f988351446212409480ef009e26fc53e81f70512038400f81cb0dc30aac41746a78b7e1452206c5970587121433b423d80a204645118849107a18ac161841d004a00a402a88370136027c51d8841089e20fc1f283f70eda1abc38286e70dea027404c807d00f2009c011804f047a089c206814f0b2e121424d8677109508f6315800300020aac07a882f0dba08f43558748858704640288029004a026c04f8a23109220f451d88410c56015441b86f5013a026403e807b00f2009c011804f000a000c00082ab01ea20bc36b86db0d421a9c37086ff0e8e08f41ec840d14c212140a78a330dca27ac35681350e6a0b0c1814a6189ca13bc0b28186881b1a44425849b0caa053c530866a847b03bc423840d054207e411e8268881b001c00081d3108a14e42e885f10f5a1ec435b86af0f3e1f1c293864b081a0cf2533c3a3074219da52dc1d303ed28ae028811914460ad44244a2380a2046441d87f3106a015441b812901de027c04d8099004a00a40278021145620b45118461137e29f452d4a2390761fcc41a883d14ba107423388410922288c1f94a5d93e628f40da8a5b83ee07ec11d8a8504d128ae0288119144318fc151882e82db119c504411980aa05b408c8959056a23d24acc63f05462242389c46b141105b608c82b502d911d620e846908ae246c51a892682db046404d805100f2009c01280290046000c000816d0a5e159c2b9857b128e2504135c4f10c6e141c3cb87990d5e1ac43738713029e0a0423a826b04da04d451580f482db008c0148025004e026c08c8a4501de0264027816d009a023c4138367024a0624271865282db013c0118029004a009c04d8119148a29cc010816d12b2295c13c80ef0132))) (q (q (ReplayFast.packedGroup 6 0x1d16461801e8e63231400f43838706007a1bcc379003d0c36186801e80171cc400546f98e621be2369c7310da51af639886bc86eb1e0c1ba40858f06021235dc7830d751bce3e086f28db31f0436c46d18f821b4239fc7c10e89000e3e980028d3f1f4c34f46bf8fa21afa11bc73f046d057639f815c8dfb1cfc37e47098e7e1c22366c7c90d991d3e3e4874e8d971f6436547298fb21ca21ccc78f07311b0e3c786c28ea71e3c3be47518f1e1d4a2c7c7b50b1d1c2e3da87b28ddf1ed43d246cf8f6a1d4223dc7e508f518963df86248d9b1ef431246cb8f7618922c7c7a90b1d11ee3c0847a87331d7c1cc43758eb60dd211bc70b046d0576377815c814b1b3405246c78d960292361c6cf0149021636380848d7f1afc04246a98d860212005c6a9001529ce2138aa88f7318d43dc46e580261b92376c62f0dd91dae318876a94c30c2c5304a6d8c6a29b251eca731479257646f895c84fb185c13e49ad8c6a26b2187c629150d0466187811887f718ac1fd4a8d8c662a3253cc5791521196e319865a80bb118c02e45638a66158a003c0af000d28de3158a3693db019c4f644bf8c5229e20e3c043038d03d602080f487a30eac1e84325860a0c92191c3af097d01661828322807f00fc02c4341808a0d0219fc045067d0cf6022833c879f0eac1e743d387560f4a1eac3ab07a903de02080f694ab1a4c52a49f3861e27ca199c30d066501ae023806a80d3011c03443e187660f821f1c3b307c504160248104820f012408349938482264a0ebc04b03ad25ae551896a898b0edc2624335861a0cd2263c3b7098d0d261878348868b0c3c1a245dd877217721a3c30f068d01462e8805095730d0c53246c58d8a021234fc69f0015154639487d90fcd15362a68551127d2a6e164872f8e7e1cba393c7e50e4d297e0568a5e933314fc32547c78fca266217bc31107e10bd617b809105e90e9e4e087c286531f1c32a8328806b018454d8127074e00d403b4ab7884610f441f4a49949219aa55ac10308352ace4be8666956314e43254aaf82760b42556c4bd09762762555c1bf03f12aa6268834d081d2a9e2e586068f57195433546c58f561b12552c435087a2102551c4350846249a550c8b5096e22ca19bc30d066d2a7e07c8120944b0f941fa47d7944a1f5a54ec0fb023d03b601b80ec8aab2a742aa853f10c92a7642b854111e128be0338a2e953701840594a9987720ecc306476b8f8e1f143e487d90fb61dac335861b07e12a5e1f28412952b16cc2d6893e8dd3017c3744329865219aa13ec62304fa0fda549c1b70a292a46132806503f12a3e14d81f8951b09b414044b187d612c42074a8b8fb6199a544c6550d0d1d0e3e08742950f15143254a8580ce0da2541c53b067629fe1a98a7d881e1bfc3a54a3989a61de651c877894f7170433b4a778aee1a343294a71892a19aa3aec75d06e9052630b814894bb165c33e402394ba008c3354a6f8f32140a536c3e508420c5c1fb8a690a0129ae236857b14cb019c1b24a6189ee13e44c14a5d8c62123c1fa4a558aea119c3294a518c360fd24eac31713a9292601183f4948b0cec2924a3f8a021e6653f8798947718bc2d286688d831b040424a33867628ae27885209447101c1888354942f02143b087d10d7d284e39e8302941f08e41074a038aae14524f8c3c709b127ae0b4813c8eb31d641ba49d589e214023dcc4f107ca0fdc50787690fca1ee24d6c3170a8e142a4cdc49112b710cc4ad4979862e28d24adc31707e525662ad8514919315e430746e58dca06dc0fb85150a2e0e8c01983328f2f060c4cd47758c62195425b848f0edb1a1c37a866a8eaf18bc4ad47558946101a383c5d1096e17c420787ad0dff1f943ba447f818e11fc09d46ed8a8a1694325897d0cd11bae2b886e9836e07da372c1b70662145a36ac263012d1ac6072840480bb017419683648d3b1a743aa83748d5f174425b86888ac718a4278850287f3195433443298f921f6a04fc5850b12140204dc3e5082101561aa809f06a5014e31183f680a313c429140298cc20b1a013c61d0d0d0096122823f03f1008e3ed80218f921db2003c161150500060298001004e0084028882b00aa215c00380ef013600940148023009e27d442e862b028e1b9c357876d146e217c1558645109d052630e866a804f00840008053144500860298051000220ac02a8857000e03bc04f809d0136026401380250052008c027802110d211b4194886b0ac621344f8885d093618c40a486e70d5e1db41fc83e50d5b18f442f456380a600044f58868865321a4236885b10aa158c4268a030651158e236885b10aa0ca429785630ade219443184f10c6e141c3cb86af0dce051a194c6530232282434683290dd91a8619585128b0f06d442140018046009404d80070002051a23ac5b314a5000e3ab837480031ba435887070dca1ab439a805108ea008c01280270136027400386d5109201ec03c80050006000418182ab01ea1b5c35086ff05c6161a36ac63f105e0b94181873b028e1ace35986ea8987288441644758daa130c00380ef013e026c02a8099004a00a4011804f004211d440488c3028e1b9c357876d119223a40738a13023e048c0af845f0311232640488e7118618ac51d8a3711da23ac2298978915306d4144479f8d5a1dac1fb44758f3e) (ReplayFast.packedGroup 6 0x18ec20e846b08ce222c45c8831115625d4079833b15f21da215ec68f166e2ca442885710a2a06d416c42a5967a22f45968831054a0af44284b3d854a2caa3dbc491078e10cc0be87b6966b0cec4d24b2d965a18ac31688b101ce21ba573c68109ad0a9659682a5117a18ac31688b110de039c15d883095072b9c53142a5965a0a942b888b70c6e18d44378a8311610a9615288b70c6a22c431b886f165a2a0e0738b38854b2cb4541863f11160a94458863910de06d428a8517074600e4199855f16690a96541863f1116194c59683ff08ca145c41881b5054a21ba541cb2d167a21bc3198639117e22c4347868d11762cfc28b88b506220cac455863b0c7a22e4459842715052cfe01b81af13f2037c1598830967b2cb430a8611036a0a1459e88bf0c6222c407388310a2a145c2cb832b0c7e22ac31d863d111622e445980f3067610bc2098777135226343f4866d092a22d434988bb05ca237a59ec6710a292cee3a987a6965b2cb44588635116e18e4437862b117a22a45954b378cf619e42508b36966706cc0d689f88f6f13643db85f2965b2ccc45e8b2d080a119459cc8310c7e2ce2596cb33117a2cb445b862f117e18dc4378b3b08c2100c31f888b167a271e2bd89c70ca52cee59d8b330c7622f259dcb33117a2cb445b862f117e269c45c863d116622ac59688b7062222d431b886f0c5e22fc59988bd0816109c54188bb0d1a299c59d4b3d854e214259dc33500760a2259cc2a911152a0e45988b50c2a0f1c5508a82965b2ccc45e8b2d10de0a8c31f888a966f22bc2de85c3111d2cb65968288966b0aa44184b2d96662cb445e4b338c5a21bc31488b7057222a44284b318ada1a9a597c2b910a12cb60da8b2b90a22ca631f82a711152b6618185f30e161ce24c7c2570b5a0c0c4c78668919b23341588ad8832f09040cb820c8dab099436a4b27867612dc29084d70f1a1e9a592c3170c6a13c421d833b14da16243b4876f13121b3c29085e106a52c8e188836096432294154884a963f0f641b44b1d88062c6e01c833496330fac1f689828417082c0cc4b178c46103a58ac683138617aa4e4c3f9139217b2589ca350b662c464c387dd0cd12c3e25b8682961b19a44e485ea946b16cc55e4a25961a19aa4f2c9e509a116262128a3489d7109451244e98b121f1a1adc4eb06b613a2586c7db00420fc2585c3e907ed2c2613b83e90d952c1e2798500960b17542904b038eb213d43514b018f8a26344cf4aff87560ebc2684afd86120c141f8481b920a234440d89d895f717342904af98dfe104a57bc56b0665285e50b83ce95eb0eec2734af386221462578c5bf0ced233e4678aef8b7e170c487801d0026006c00f48cf927e241c2e0801d0026233a576c8850b7e2202543c3d909d51f9615c8a868e8305ec26c4487890e134a25ac4b509a50c963ae869d00161d0413a87e506492bae1d583af09ad0e4e1fa839307ed2ba62c4868282ab0f9c099848b02aa11ea573c2df11bd2b96184830507ed2b8e4808691121905561f3847307e9054e0a981550d0d2b861d883af0d052b4e33084b915a50bb633082ed0ba61a12543ca8710d218fc411884e95b3216c56c46cd8d9a1fa256fc5970ced2b7656b87ef0e7a274a56dc2e30d0d2b66009801d00361d6a56bc2e314212b460878412950f2a1c5684ad58ba21a0a569c2ef0d0d2b4615b8848890704a42578482959f17445088acd938617b2565c2e705d21aa2564c733158f270455f4ac589e214dc2814ac3840a2762560ca4b0e992afe33082e30e21233643c88cc957b068c2814abb818a0412548c98515212aa64c283f29547292c2814a8790462a1a526ca4d0bd91ede3c687b6952310dc069849107e92a1e15b895c9433198438845598ab21452508c66111bd27ce3888898936b07741aa49a58d0626ac207499789e216a40d185031327292c3d789b492cb0f241de88d292bb18fc41748e3892205f426c48df8ba21a1246dc74f0f61235e2788524911f004c4474873802621ca469c4b309722762467c01b0ebd233600e801b00261e0a462c5a913590f0e1e189d891872704342488f803a006c4fc4873803a006c3d2485587e6136418883bb06d10d061d68997068120d612b85f290470a9c154882a904318ec31e892a903b145c28a881587460cca408c06d07921b0a2cdc2510b362762406c0df01f61f6408f874700c2025a402c80512052026473843f1205201621488fe8ff71fec4d288368ff710b4222883e8fef106c3208346874b0e941d18406827304e424f8a188fcb13d43e347d981f204dc06547d38cde19a4246849d0cae1d623e8c30d080d1f26413895c82330ed408c47c18c8e259200fc823003d1ed640c87b48f6720a43d947a98fe61ea23d2c8270f491e3e3ff878e8f071fec3c147bf902228423c0c8150f011df6410877c8ebf20743af475b8fee1d6a3a2c8090e890e2640683888f7b0ed44f947bb8096264a1a4c3b506910d161da8344868f0ed41a34731901a1cc21a0c3ad06810cfe1d6833e867b0eb419e4341860e0d0219fc307067d0cf6183833c871320141c4401d803a0e22009c0130711006e00d8388803f236c00f47b5919e007a3d9c8e3003d1ea641a801e8f4b237c00f478f911e007a3c1c873003d1e06466801e8efb235c00f475f91a6007a3adc855003d)) (q (ReplayFast.packedGroup 6 0x2e7e2488b2897370acc5cd4b978c7618fc246857b049607ec0fa82fd06020aa45c7825711422e5c329835d17152e5e31f8a550d1a226c4528b95896e195424a8b289717183c3068245164316442ee4657931a1d5a14cc27305d60a622cdc59b0cae246c21589188caf10dc21289268b3720f4420841f107d12362bd841d0ca6092c0fd805f03ea012c5c582fd060228845ca863f0c762e3c5cd828505120334590810b172e0aa42158893112e22543fe888d113e226c33080e10d261a3c3c788a1114a072413088df012e1fbc3f381510d6a26342cd8485091a12744b486570c5e22722cdc261029619b4099859a972f107416d8a7717212c8631f8b9b050a2e5c16b8b20973b0aa44524b9b92a221b25cbc30105fa1074329863f171e2e5c154842b11361a4c5ccc25711412e5e41682890caa033412b88470d26210438884950fde1f9c35a898d029e08743364b958af610743298b8f083e10945c9c8410d262e4612b8846971f18fc31e8899055220fa510c2b314412e362bd806703f52e2e2bd8b8980ca07ea5c3c2d705c622f25c2c645170712dc497416782ce04125c0c44713c12dfe104819896fb04840178124918719542e883f913921f5417e88c2937f0ac44df4b7b90ba218420f885e815307d405481f696f305f432a8b77892a277a5bac7e70fda26343c68757108624cc4948177096e26525b9c7a30fd21e9c3a9840f0c361a0a15ec33b084e12dc15e86190c3e26925b8c9130b8216ec4394b6f83620a12502c45b14092db61fb861f0a012dae24484b309a52c0e2798b0296d303ec50e4a6f94de1d5a5b3c97d07f125ee4bd850296cb03fc0924161824e05840914b6382160ad445e4b6181f2047a5afc3bb0c1926de4db8526821718fc44582a902152d76144802f00d12d6e12581f896b3123c3d54b578a622aca5a9c03100d116ae04580688b3716ac2cd4b4b86221002594c68713ae134a566cacd0d092ace46f85d11599042e418810b117e0a945948851169622d42358b570a5e15942bb8ab3117222ec32a8b530cd227243ea82fd1382237a5abc63f1116042c45f82a50ca61a4c45d865505ca18ec2d688b90cd22d5637a88de969718f4264863f1116042c45f82a5092a2a8432a82e50ed92b062808ac106a5196632c84b1169619aa559c10b117e15dc2b88ab311752d4e2b2857711722d462e888ba969f1e844c283f0969b1a4c2b48652965b17445964b4b931a1dda5a4c77909a12d1e377876e968b27ec3ed83f8966b0fac25d85d116692d0e1738b4185d2276232bc2510b36276432b8668967f174c2e789d880470f94247802293bf277c3354b3d805e00dc0fb4033806600ec0fb4b3982ee26524c8c99106052cae0df852685870b0c3c448db80ae0f2c59588db0be12cde2e882e703822cb646f89bd0a4d02de05b80f4965714ec19d8356964f1e3453983f093bb199c4ee84d08ef31de42074af98db203d2515c5310ba228aa028c53100a128ce2e88a329567169445b4a6d9566192a2afc55f081d270e24a87aa936315a428b480381ce0a223dec5d113911c1e59d84148c9f145c28a85c3066519361e384d6881b237c30c85208217103434688bb0216200c31f863b0c7a1ef4326864f1362222c45c8aa10e0e0a9c15482e50ba21a24455885110621fac033870b06ce0eec5364707916622d457c842705fe14ec45a83c70ba222cc4e1833b164e0bf430f870695f322cc45a8427138526c6297840d0d1a22ec31f863b111622e415382a30a62214443788b7036a26c24edc9db07e129a632e8a68958b0f942074a7f86a614844c4874a94db095c2f84a698cbe27624e1c5d1116a22cc55086af06761fb43f587530dde103c4bac61f0a41223e07284050066048a1e6c4a308050f0e1e683c2881b103459c48018c3e14222c2c9890a4108fe3078605047e17720d2c1a51589157e30d8710881b270c45d840d115615d42af440d911e270c45d840d1162119453b8b2a881b0d2c4e188bb07de103445b85690b7e144c28a8a6700760cca206c3170a6a13ec08588b508660fbc1a582a51002229c456863d154222cc19d83e514fe103c1de87770b0a292c4ba840d13a9270e12b810b116a29a445583c70c7622e429d863f0c7a222c45985d105ca17c44e186ae94d32ca4428871f167114362d485ec858726141fa42bd8a421e9c3d187530fd2103c30d8b0e8217042c2358b388217282415e85970d1e14bc31e88b3058622c42868b37116e18ec45c810b165a22aa085c4f107ca0a94210810b062e1214280898794d20fc2286c50d111f18ec45c450d857a19d416188b10d1e18f4459852f0b2e2cb4455810b116e15c4595410b88420cec1f282a509e20c5c53685010f261e6c37f87510826103c1a98355095e0eec08584e508d620c2161c2bd08ba129c20089a70a1a0e8c01c8b2d06690af634782bd130222c215ec2bd058516163b789870d9e1da44c486ff09e20cec280840f0a4201542c285d715590b0e347863d11660f94161852f116e0a944578801114e22b431d86771172121425484a109e22cb459e888f11561da43b78583062e108419d86ff13121b3c4c38501081e14841a98055097612f42eb838f13b10b0e1f7868f0c7a22cc1f282c315f12cf61f283ef054a22ac2108974965b15ec5954af98c7a22cc1528a090c7e) (ReplayFast.packedGroup 6 0x91625b855e81e710744d78ba3178a0cec1f0853509e209142928bbf0f421e9c3d1845d14961d443a987e9172612c425b840f082a185430d83090082043c07985070a060d5c44983150b420f242f789d8848b0cec18b86350a6a13c4122458996ba07da1cfc5770c7e164431e863b004a098c125865303ae078400c8011148e0a241cf8ba301d6107422e83ff1726145c228c4b7055205fc44e8ba5173a1954548439f8ca6107441f882f05ca03ac22e83ff1082145c25b89c710962dd454442458a4a04363d087a7130a1d4c2c4810d152d009631d85770ca6008c012845d073e0eec1eb82450c7e11442c8cb9b0bcd11460da88a90a2e00e4199439f8c1e164430642458aee194c012845108ba1074011863f048a26bc5d18bbf178a0e7c1f0c2a911390e7e18b8635067614d42788ac114fe165c5534245906e20f4421883f108a091431a8317067614d427885cb1582165c3034245906e20f4421883f108a0c5c19d853509e229fa012c577004618fc01286070c1a0e7c1f0808b0be900962c8860f16a6022c122802496a717741be83e10beb02ac5ca45918b2217d42ee8b8b011600960128b5303e92f2632a8682978f26144cd4bc58552227a5e1c9fb00420c5c0698b6c9783104c3a98624977f0aa444b4bbd821e10525ddc7530f352b660bf83c715b12ee631a89d4976f263424284c2976310142018311090a14043cc84c2975b101420183a106692a8e3d7861915452e860fa80a904d12cee29a84f1062e00844fd895b0a0e03340cd828896232cec209466f8b4a2c445d0466d83ea00c40fc44c38cde184433640238986008c31f8b9a97571fbc39e82e302fe0c0a0b3c5ad07f10326064816696af063c0e345ef85ce175c34244c38046130a2cdc5970bdd119e02f8295836e07ea011c63d08ce20fc14a857b0046212c0b68841096e271c1438b571086291c0668841107e0a140d987a901c220f42cd83e5171f18d4161c17d09220b0a5abc1b50509271e0be8ba48047119c01182950af6195431f882f0c760b9442288df0fce26345ab8843036a14544e38597107a18c41fc4b578caa16945ab49c7836a293a233c023052a15ec1548467171e18fc31d8897113e17442308653138e293c142889d0a6205d45d488a50d1e2e9444d4ba98c5e16944e449c788c21ffc0cd81ad036606d45d3878f113a03844e38ba888cf119c5c74b4581a62e42233c023168a0aa42bd863f0c76226c44f8467141222942d686550c620aa433488c30fb614c4010889d036a0a2428b80cd062216225d4c8a5060318bc1804b458c7e2d125d2c2d702162afc17187e2968b12dc5d4817f084a0aa445280d309222d1426986110f222ca435a82df05c6052c08581290b0f0b5c168448d83660a32011c57b174a194c31f846108ce2e3c24680230552226c44b84b71751008e246857b174a2e3c3298461176220f40118bad0b0d12362bd8ba5171e194c2338461083a18ec31f82951756211c5d8884b105e211441e82e507ca1234353884309e22edc08582d70cf60a1c24280cd07ea1dcc0be8a12976f198455f86cd84e61b32246c635091a2cc44214bab8552228444d8897114a12dc0bf8491168a18d444e86a7836a1a9a5d2cbab174a211c346884a974b2eac154863f174a22825dac2a9176718fc4524bab971e2eac5d68bb105522ecc31f889a97671a4c31f88a09763211c52a8840975f0bfc4ef4ba982fe2ea25d6c4b70c5e19545d6817f08562dda5d6c62f0caa18fc41782e50e221f9c4c68a7097572e3c2bd8bab108e210c52a81b51082008c527883c8047195420f863100460a225d5c2a9175606d431f889c97570aa45c7857b0c7e228444e8a55113605fc25b8ba9149e225a5d4c42b0c62123c5a24b91893629263188a48852b18fc14a4b4589a61e1c3c486ff130a026c08684ea8eeb18241b1845587460cda180c5a5168a2e8214ac29506022e6a1aec6330c5e2202180c4550af6092c5c8829506ba06b40d9877505fa0c041548b99112e29543468461113622945c78ba7085612dc32a848516512e9e201840101c20c323bac455052a0fbc1548b9914aa1a343ba88a4974b1a344524b9985522e625d1c2a911312e4e154889a8eeb0bf41548b8f112e1dd444d4b91808e012c0fc4a91892a254631789de88ab0a54154835d052a15ec329846108ce115431f841d112e226444d83e5096e12440bb8b9b036a2274269863515221e2214ac2951722212c32a863d107e25443f38b9305fa1c424a8c35d052a18fc4178b91109626344a84ba18c5e16945cb495192a206d43ab8842972f13c4298850297231a345c8429586ba15ec3298461107a123431f8294891b18d431c8843036a20b214ac57b105e194c20e8461107a119c4208455107e0a5442582fd0c76211425b83e506ba1234330810b0602254416b867b050e121406682c38586134a5cac1f913bb1adc0eb448d896e0f9438887e70fda1d4c04d82930d9613c442181b512a10a5625b824b0c62123c32a848d108e277437f89c101360a5438849dd8f0e1f5426886670776165c30745e792a220ba246c655096e123458785e70bc62772246c7e70fda26343c686670bd213421aecb9717222e5c246857b049607ec0fa8a5510820d74346884b05fa0c045ca8b8e86bb15ec329835d0c762e2a011c0cd0045)))) (q (q (ReplayFast.packedGroup 6 0xa8c44a480991ce20244cc4bb181ba038c39848cd86fe0e041bb82851199293612b83e18b520f842988a4c939706bc4e54bab8666145a5cbc84f055621a22a6c8670a9a252a4c9c993172d2ea615882a710d92e8e2e88ba8973b12ec3434b6d8caa1c4259fc88511be220a4f9c9f31135152659f8549127a14f449f45498a6e15244a24b3f90c6219c298886495ef1694285497d92fa1d5a536c48f086a29b253fc5190a2a0e8457b45b98b721452539c593059d2036172889c8e7f12540be84b7084e2ca22a9c49b07ca1084524433f88d629fa12fc25f0aa5069600a880c82b318dc0d240a1876a0ee4296409b891e18c432a866b0faa2704587841f0dfe0f9425b840f0fb600841f887df0f1a29cc3888235013605641d8804109a6134405086a90e7e0cfc1c586bf0ec217441e84325860a0c9259dc62f1761236e31a8b3a838b15b40e245538aa6236a2fac3050be925961d78964966b18d45b64b1387622cfa1e1c3ab07852ab61d78aac8cc718bc58941558cc60552469c3af11a519be317866e8c9f00443274b258cbe2cd258cc3091631204629d8b248fcb07643f246e982f62042372c6e90dc928ce2988a32946b18bc51a4b9b8a6a2ee2233c57308cd0436084810c8f93108c04d4341808a0d023e0c7c10f912bee31f8b8495df16f45774873922621ca3ecc0df0fb10d260268348868f01341a348bd821622f23a4c59715e50cf62348b1e80170f9c1f4800b0e921d7419e8afa973311f42634b95818a04924eac3170cf219ec2cb8485130e27525c5c4f10c6a0f9419d8421062e14945a3cb4707ed2dd60338a3c96bb108419d83e50c6a13c429a83170a0e1e4c3cd86ff0ea21dc4209835507ee03bc0278b53819a048a375c05b0dd607ec11d81d6969728f45a4c0e3167306cc1444ad984fe141a568c465001e18f431f80e500b6223c560c161020d2a9e09080a7814e01aa548c56f149d2a061958404800f019c0938367000e048a53fc5770d26194a53ec08900c2041c0924a7190ea195c43e4a4589e214d428149af884e25d6322892e92a314ec19d88158dfe26244ba841287230acc1c847058c86251a064c64501910e461c882bb110d1ba62b986e88ab316f433c4345809a0d12220c0a900d207da1c8c63f07210f8631b81a90b522e5a1c8c1090b2104360bb80230b2226bc1c884410c762f141ff83e1021a2e4c32b8558821b14ec2e8863d174628cc19d87a10f4e292c4c687510ea604345df881508ba2d2c3824815890a129c5ce86550b4a18bc3334705867610bc278853b14fe0d541dd810f082a104c257861509ca140425385a5173904362178635062e043232bc53b0ba20af21ffc57113ce06d445487050a2e14541ff88148883164422081b30cae0f842b888d785121c1601c85168caf164422081770722008c4d78705021618ec32b47058a8e06cc142828905ae03a45ce8bbf0caa16943178a3b08762f0c3ed4657978a008c4d781770722151c56b87eb0dde28cc2acc63d174511060bb859100460e444d782a90cae1c1434c8b930ab20f842a38b990b522b6422082e30f1e042c3f9c2d7148d15661c882850ce20b5c2ac8b9902162f145d58ad68e0b26bc3478b9d0e0a0f842b8863d0c762e8c28a8bc5085e0cec28b85970ba214ec18888c30c26185429087a70ea21d4c56883548f6f14ec3a0c5ad11851c1615485470b4a18bc46185f68caf0aa41c8819b035a06d43c783e11732151c2d4844117261a3c5ce83010bef18ec44f44418722132456c869905c6042c3db82d713762efa1c8c2a9114105de0118577004a1a3434983910c7e16444d78b9d1726110432a863d174612dc0bb84950bee06d44a883e08bef05dc24a8b390f1226344ef84c30c5e165c28a83e08bcf14d446b458983a614b42fb81f48abf277c3c386150dfe103a282c0cd05850e4631f839089bb0f243a044718792135a228c53509e229121c8c3910c7621121c8c82f05ca0094346884b0caa1a4c4208023106e18f441f8427096e1c4419d87e70fda26343a9840f0c2a29c20e2ca8103f5070e31e883e81e70a5c29240258aee008c329841d004a092c132863f0b2218ec31e839f0abe1b540a880f3008606fc2c4819b035a06cc0da8391106e20fc422882f0f52210c19d82e5038a0a5c0e1853509e21144238845d107a18d42f38a9688e320fc20e8471108226ec25b8415138e1ddc32b884a88a302d44198839083a0c4418b831b107a1a7c22e80e10d82210420383c9096e06042428b490c362ca21c8c5770c7a194c20e89af17460f84154878f07220c5c5df845d08a226ea1c8c5770c762f141f084f10a6a18f45d1833b0ca6107438285210baa13742da85050f3a1e6c3848751044e0e441a947058f421e9c52587510ea6141c1aa861515a113762bb888d112618ec5e283e10a6a18f45d1833b0086194c20e81d90b96175c3f981c714fa063c38282230b2e16cc30288a50cf219dc26e845188a22e4a53ec74f135201541aa8aad17791fce37886f70006021425d83eb14fa01522fac3150636260a2f3cbbb0a0d157e3ff82a90fe50e7e41d82a9112903ce2bb863f0b2218f431d802504ca194c20e802302a20e7c2c4819b036a03cc4218837107e2114417853509e20cec17285250f421e9c3d18a4b0ea61fa4122884108ba20f418b86350a0d) (q (ReplayFast.packedGroup 6 0x27f45dd81b50c76216c2b880250bbe02541c083770b8e2e844e581d68beb17d44fe889490b7233442d40a1919a216c0e980a093fb009431f86431226242c31389e78a721d020e2c2570389272617c82a0938f0cec20749b18c7e244a487c8cd10b6074c2b280a0900b201447f48cd977e2332405c48514b9032606482a0900b0ed41db8ab48eeb039c20246938c362b52338c2e30cc71f8c50843b98a7a09741dc458987ca12dc161455d81c60a321dcc5d1038b16b44e4408d81de1052012c1c5121e19c42bb80250aba245a012c1c5004a243c04a808d07660ee434682670c15157648781c50ce215dc42d8589120e157448584f10a5e19543314671838a243c1dc83b3004a181434989030d1a245c2c489070eae1f544e086710e6318f447f46718caa1c441728bbc8b130234012890f07660ee40e285690c120254133890f038a00942b48431177221e2218c1b50a29071648981c50c5618a431688fb120e21e415d82b91076216c1d4c0e7115107a60da8b30838b244c1f581c5122e0ee41d98025121e07a43048913012a02341d4858908be11a413388e7004a243c1bb82ab056a225443c8671121610c448381b50512146c07183328ce3074c5e54589876a0edc2c488ff0836040c4cc4589922e19c447386550b12216c15582b5112a21e439880cd01ce154c47d47318eea048c07d8289036606b4398477583da0a222c4c095011a1622338c095011a2024133458983b2099a1d4c1c507720ecc012890f03d21a5c302425b8676239a0e2c3b90766009448781e90c0a1824489869104b60ae415a82bb10b621e441d8285050e291c0d981c484b7240c12582ab056a225443c82d7115e0b8c0be83030e66270455f864511fd07a64898025121e02541c083b30772162448b825b0d22182c15c82b50576216c43c883b03de07a4144828501ba038c16b8731041e0662145c09501260e0416782d1041a11fc0ca828a84b7243c489825b120e15b45e7425b921e244c15a8879120614bc15c82ab0576216c44a883b0af2096c473864b0f8a26141d480cd01ce266c47d43a98126023414481ad036607c40c483a88bf30b5c14345899226202c489890f0572216c2b685610af2241c48588e7086316cc3ab87db057627ec41d8b9b148a23ec0cd880287532a74398437f92fa192a12dc3b5076e10741bf402584b6244c15c802486ff2ad4402425b977e00920acc25b0605009642d802512260dfc0ac880a86ff0dfc1c086270c52233c48b4159921e05640128913075217e42ff859706fe0e042c489170b7e233c348867108621dd2404c06714ad1dd61da83b307720aec155883b112a074c4858285050e20240f181b301ce1dd2218c7c514960aac44a81d30862158c48545898bf217fc2cb838106ee19942e48b67036a244c4d888e7036a0ed44e3864b0a7e0aac2c449c7888a10e441d880311f526c60fd806707d51626485858911290ea64878159004a244c1d489070ada2a640f082b505760aac43c883b112a072c5d882888753202c1d481bf0a5e15842bc81e51216239c155889503960a2406689b10e62038432288fb171623fa1d4c3a9153126c607183ea8753078414483a913330aac44a43a983960aec5d8883a838b0374398402582b2243c2bb8025122e1a3454c81e1133221e44e38284804b0e041bb86650b9218ec04a8bb910f206d431f81d700220a241d481c5004a0ffa1d4c63d11fe06d42bb808d07660ee40f3860d0d26240c04d88fb1522039c0344159921e0e041bb815907521722405c2b510f10fae15d883a875315b41d483eb12251f06195835e87d70ad415d86e510f220ec0da89ed0512039c40e43a98ada18fc44a82a310f206d44f3851682b3243c5e5890b02b20dfc1c088cf136222bc1d483eb112a09cc3e0867b0556244c2bb863d0cc22a6447f8bbb0aee16fc1da83b314ee1074142828703da06cc06683fd11f611543dc8363062e239a3e0c68d0f8117d6155891287d70ea45e5890b0b2e18fc322891311fe0fac218c19b03520a1443c43eb8c5214cc2b18a4b0f8a0ad43258879084610c414388fb01ce20ea1d4cbcb1216165c04a80930ce2266443c89c7122614cc31482ab112a0be41d482a111ce19142bc8a9907d6066c0f6856314ae292c20e8a1e87d707dc144806715750ea6314853309e2202c1d4809501260be4150864501de23fc216833b0c961f0c3e286ff1312205452584130bce17542b1850107d60fb40c685f4938f15dc31f8a99112a18f412588ff055220ec19f89c7120526c65e1899910f20b3c14281ad13fa26c448940258e3e00925e1c2d7177721e44ccc9990c7e0ad448949fd856a21e4169828503661cc4063828693630254049863f05f50566487837f012a0e040fe89b1119e083c10681951786056442d8095011a0ecc1dc82670c1a1a34466c2b91225056642d8597179a242c46682d710f205644fe8bba979f0ae442d4bcd8aba190c48982ad11292f2e2b080a0978b0b5c1424bc39756244c31f88950fe60a8c43c4bab856a1fcc43c49b1921e02541c08377041a065c2e48011032a26c448982b910b615b415a82bb10f220ec14489ed01ce2eaa4d8c381012a08340cb819513622ee443c89e710b62efe1538bbd8c7e22524f3c56903ea07dc2ff83ff06b2279a5ddc2530342088a5dcc63f1333) (ReplayFast.packedGroup 6 0x2bb65dd83e5096e2f645ef82b50922134c3c4878b130a26e41f8864b15620c44297853311022bb42894be18a5e192c3e189c10af22d4425b8aa115ae24b221ec3b5087a0a825a8c52f0af2192c3e189c10d0e1a243308b5097bf0fbc315826a97bb0fbc322846e97b71a142f785d511a52f6615a888297af220c15a894697ab198456d43298c7e0ca24c3c4f1062e261c283432986522f0e43082b91271157e24d87aa8653157c5e186430abe2194268841d06522174226846301ce217c2aa8857050e12dc19d8bcf157e214416b886b17a719543138b76979f1fb43f487531372103c30a864a8653157c1f7862b179e21ac24789990c86107422b85550652192a5e7c62b0abe134420e817d0922191442f84b707ca134c1618787019a27041438abf05ae21422afc63f0abd2f2e19d8a3982fa124451c8ac4973f12dc0be8b9e8abf1344321841d17962f4c5e784b70572251c4a78a070caa23d419d817d092a157c4ca4bcf97962f3a5e9cbcf0572248c073817d153a0a1a5e7c2b9125e11344914bcb97962f3c15c8bd18136253a5e7c2b912e92f2e268841d057205f44ba84b707ca2a741438285019a284c16181b10cb318d44a044d196362f2c31f88868303026c44441738caa12dc3d589df0cb21f7c0b981810f1a27641de84d0979b026c4a44bcb96360ac45e1c63f10d12efe497846512312be657c8aca977b0c1c18488cb096e103a020c041008a10525ddc2b510f92ee62df856b0a292ec615a8782975712dc5bbc17d16ed2d7e1258b5e97472afc45b4ba1856a21fa238c38d03e505ee0bd8470970305c40bc86a8958b12dc5624b678082011454b8812969f09c407a4b27958e1f0a58dc2b50572213255dc8ff05112a765c382d7117a094c3f18abe9427037407187a48f2327c45098790953312dc1f2809b11ee250c0be84910c6a0c5c4ed84d28e7f195439f4a5f8fde05f41298a12945719542a9490f82fa243a41dc929096e20ea501c85f10ba12dc4d8c6391075266642f809b10b9245e1f287e70fda26143a98b26922717d4443490f8caa125431989de9217221c491826b10770f9441d49078562221a481c5bf140523fe0d681b30f4923ee14481b3175922565238287112a0a12473c35500aa00fa41dc0d7058512ae2558013003a20ea457c1d305411ac619886b0912b00dc3d2487987ee013c066811e90b703f4091483b80361ea2404c061012d2016252887283ab072c0ea479781160622398c731083e10cc47547319232109c47446d580b62df4091838d006e07ca2fac2b110d1171e39380288b8b16f428c43eb89560faa222c445127e152c47944458a9e1514477443d839e025a1f5c01b002600743da43b78712006c00e830c865b0cb420443b58092012c15043b3837e0ea616f82a0873f04cc4ec4025804a1b52009c0250025006e012801a834b00940d2401d804a00721c6c02514bd0e060128796812f009404b4377880200e420142af8802100c5338b1a815702ac05881f8851700e41b0425b865e0c32050c32b08110256269838d09ad024e4a38577128900960128093012a244c12d88fb0c560a2c48184350c962ac42a7890b11ce02844cc428b812a244c42d8025051614bc29c854f1216239c0508895055e20ec234880885170254489825b11f618ac049828b107610f4325428b812a244c12d88fb0c56024c14588e705f710e4325428b812a244c12d88fb0c56024c23482ab0c962254211880484b7025448985c7122e096c253828b11ce116c15d82b5107621e407384028517171c48b825b0516129c04a8913004a0ecc1db854f05f61074222842d09ce20ec47f83b502262e0217dc0951226024c42d864b0c5218b415d890710f20ea441d425b812a244c1f580951226096c47f86451331096e12d809512260094481809310b610a418789070bea239c2a782fa84b7025448980250126216c20e825b1076118c473830f0a9e241c17dc64b0c5a0ea443c428b8b8e245c1d983b7094e139422f883b04b7025415d8912812b1cc412d8903012a18fc1cf40958b8e245c347885b004a0ecc1db846b012a1c4c31d84e511ce15c44858485094e0cec48388fb14560c5c21083e50c6a2d3a12dc25b0c76242a12dc73110b6009432b88e70046025642d857b08da2022049c38112261714457825b1216243c44a85c7122e025404982fb054621e416b8377051619f212dc3811226096c39848cd86260fc212dc02504b6240c46688950f86270417286ae84b7171c48b8381122618f447f88cd112a00942e887c313820b94342861904b61c4c1cf425b804a0e0448985d10f86262442d852f0af6096c29048cd870226c22e2c381122619843e189c105c623321c0c2b510f22a6454e899886ef171c48b82d7004a177c42d838106ee171254ec5c7122e00942ef885b07020ddc54e88af05ae19f42e2c285036a171254ec7c313822a7254cc2b510f21f0c4e08a99055622544578a9d804a2b5c321890a9533171c48b82d710b60254049838117560a1c106847f05a5295e3798aca876b00942ef83b5076e106c223869a8143216c2b380a093fb03bc15042f787ca0bda3e0c1b30ab917d642d83b5076615cc3e045c7804a095c2e389070bea242c4e5c531174517d62fa863b12252336012863b11be242a2fac9fd1331171e332885b0bea))) (q (q (ReplayFast.packedGroup 6 0x9e420e846f051206b40d981b50f02067425b864b139a05763c687cc808301fc1948643008205741d98a0700ce18d44a08573036a075435cca1305110ece0ae86150c22251c20e88f502fa1914497846f096e0cec073840f050e1bfc4d487870fd226543888173970e253a0aec41d02ba281c23189ef096e273c3c389c1157e22f41d98bd082bb251c41288dd1222107447a8645125e11bc25b833b01ce0a1c14481b511fe2504065853502520af42ea85d702ba253c16b8b87117a286433087ef0fda1cbc3a98b170591057624a8172808301fc1948643083a19140208463054a057448f892b096e1ae445c818183022afa35cc4b7123e10741d98bcc854b019c3158629123a15cc0da81d50512037407187be82bb0ca403384630c8619141a4841d02ba12dc48c86b915420b8c5f0817d09221b4c3258533125206d40ea82a505111b4e17186610f861f3c3e689c10e7a1e3456b86850606136449685cb04960eec0fd860906c606cc0da84548d73118c48c8067083a05f424886231262195433587db0fbe00844dc878d0c961364297853307760d8c4948311036a14a41f9462385ae12c61438a47054b0374071878082bb118c20e815d0c962ac4297853309620a9435c862312421a9c48e462383020f9455f82c30c4622da152c2a511662f543c344b1883a12c41d986b98d722de449246b987ca026c34ec9430586188e0da8529819a0a22258c919054a24a42488789036a263414282d70f5624c20aec41d0f861f344e0878d02ba0a9455f89cf116105763e6878d0f8a263420e82a5076605744e1892482bb05743e643b385ae0a1c52380cd01ba038c3df83a587ca0b0a152c9cf1231010603f864504f20ca4321841d021211bc1f780e7050e0a240cd81ad036606d40ce80af00820ebc25984b7119623ac3c08929016a032c314817d0252192c3e787c50d6a292c25f8a4506220c5418d85a1080e1d7424286d301b6052a057c92b127a18a432587c30f8a27044c68abf0eae22e416b89488083190c194807f04f2191423780e7051206d40ce8287083a01043258629045a282c49482d7179e2afc152404180fe0ca4322846f01ce0a240da841d0f861bfc4c489c100822f7c16f82e3054222cc45588b7037e1142020c41d00fe19143e186ff177a1f343c687c514962704194846f01ce0a240da8643036606b40cd828705ae1a5c1d982df05d20b9c1da82a1139a07940d287d902de06240578aeb012a134c04c848517d2101c0208311066a29a425f837d074a2b5411f893e8767270437f8a8911ee2f74498419d833a23c42a5893c845b189c3148942833b14fc2998a0a83031fb40aec78d139d030637f8989081e186c30f86870766149203fc643083a06045eb88871222237441289471246281c22688f5177e01fc07780bf867612dc20a89a90fd21bfc3c3817d02ba2dac0bd80950c222c3c34385ef0baa2d0203fc923089a2efc25b841d00fe243c4a7407f924611345df84b70c86251c50388f50676209446e891106521074147810902fa00fc45e80050c22185420789a50dfe26a42ea85d70f0e1fa45b5817b012a2d04343403f82fa12dc19d866105c62afc1368b290fde1fb43f5849309121cf439787530f1a1bbc18182c9082a103c0bd812d017e187c060400582fa12dc19d882512220a3c0848747007e1fbc3f687eb0e7a1c543a887530f1a1bbc20a84b1081e05ec26984d7012a188c30f83ed090a0eec002830305d22be2002c65712960cec413882511ba24440ec828f0212092c060807f02a2025c030819d0b961754002419d86760af4294852f1555030607a86d70db6000c36285d5045a14a201fc7470cae252c25b833b104e209446e891103b20a3c084815d007e0b7c17482e714c60a840df80c10db61b1404c817b012e1e1c3ec89890f4a179c4a081b71661030619d80b701ea03041f6840f0efe1dec38a86ef0502179c0cd8b31128100fe0be8657129612dc19d88dd12220a3c34380270d12091430c865d0cbe172c2eb877f0ef61bfc39e87150d9e1bbc3c3830302f6134c26b8095049612141dd800586ea1a7437b86b9007e149400281c7019a0674140403f8a5e14d430485bf128100161478525038e001401f8a2282bb05f425b833b082a1dfc37f878716d605ec269809502ba0ba45f5415d8e2a1a1c01386890cba175c4ec875902ba04ac0a18281033a069c3514beb85ce276453485d5161d2f96313862d11112f3e29f833b179d2f665f58bd897af06045eb846317c52f5e0c08bd7096e2f945dd4bd78302190c20e8bd70c22185431687f910e221dc441887510f614fc226887d06760af45e7840f0baa175c34386ff02fa0ba43c3809516d605ec4ec4bd78c862f5c0c0841d17ca2fae15a8be697d30254575881314d21b245b586830baa1d725f3c7f910e221dc43a887d067614fc0be8bcf0c960af43e187cd0baa175c37f878d048a12c40bd8095168127363e8848513992f962268be3856a21ea5efc6870cc222ac4598bdd867609125eac9c117a906065ee818116b3253c04d89748303190c5ec8bdd16b2115c5dd82b503012d665ee8bdf083a2f8c3e2898d056a2d644444be38c9614fc36e44678c962ac42978533056a220444281d5004a119c3c14bdd97ba0fbc20e8be313de2bec4854be397ba115c321841d02fa) (ReplayFast.packedGroup 6 0x1e3447140878c8a1cc434984b712de021c4a3893d123e23c42a586290fb1021e3988637010e14cc29a88f4810f1c1c3588049010e023c0c481248e0f12dc38346b1896e0cec358807f019a1da44bc890b124525e631a897892df06d42b6890f8512038c40e46938c8a223c1d98693051224a4071856d10391a4e497892b0a6613c4349490b8c520572447c0dd01f6048a3ecc3170c961f0c3e286ff130a1f2451b80ef16a51c1e47a88e90c5202fe05f89d08d630584091802501de03ec38381bf03e6066c5ae86d28d271cc4497891911d618a418b864b0f8a26145258507033614a44cd46378e62250448e892911de18ac57c40058c7e00144d443298d261042002c0050302010419488870c86253c32a8633128e19141a4892f096e05f44e18495121e1f543ef842713821e3447a8ad509aa019c4a583bb0af20d9a194c0050c8a0ca42148bba86532eec25b8be5056a2de4444415d8a7e0cec55540bf82ba192a002c64303020104322834906521ac44138887128e24bc57d86371216001447a888f01f603fc05f80670fb1223e0338a1d111e04943d28a6302c6062451a80bf929600fe2e88a4c800b209446e8911051e04244d7803f017e22f407780048d630ca432283490302010431486b1096e10a415a888312de13c4299817d00ce192c3e287cd14961e3426b84d3077612141b383610af20c4434d8adf0a011f662bc802500ba2c5a358c64517750ca63228349030201041948887128e25044978afb12161ac43ec88f51577019c5c747d9904e209446e8911051e04244d78657007e02fc4a588bd01de15b42df8b310a2606bc18680df034a1f64091806103110ca63228349030201041948aed00ce2aec5c7c32b0ae60d92576c645056a25bc43e43298c8a0d240c0804112d60ca45c780670ae60d940ea832f176203ec092816f15da2f8a5c7c9cf096e281c4b58bd896d715e401281f8808f011c091425b904e25042b9836503aa096a5acc93d0ae60d940ea832f0ef92be629f8af8968f0ccc2894b418af2221251ac57914692c5e35b8a749217242c4914395872a0a8257cc33b096e2aae555864a95770ad4440496f896e221c3fc887110ee220c43a896f0a7e0cec5e7817d17ce0af403f86110baa175c3c3868702f60ba41d24aab80fe1f0a54ec46f1105060631f8180811b236c3c5407f8dfe023403f470788a2109c19d870694e30bc404b43e18ba20f8251ac3dd06cd26c625b841f136127fe07d80ca830306044ff8704940f18ac316887a93ff0604489c2b90beb190c432418183022f0a1d2c09512e227620c0c181074a17d4434891301ce241a489c8bd05c60104322892f157e1fbc3f3873d131a241c1438289153a253c1298757060625040b781b90362048407d87a48beb06042fa83a5030201043228b1b0512066c15c885110be19841718abf096e10a40be8b290fce2f3c2428a4b10ae1024188832b097e218a1d2c181074a039c4898181074a17d60738b1a874b060428e80410c8a0d241d28869125e12dc2fa894f02fa12544ff89af11ea281c3ab84c31282165c2d686a11295281e32a87d50fb61f7c4e089fb0f1a2b5426a894b0776281c4a08a2389e214dc51a4a07865615ac1af49ff892a195425b899513be1e1c3c486150c5e1bfc4e0898d081e250456a84c30676252c2cb86a111e917d61d288690bf2241a1d2c64513fe0ae442f886b096e10a45e94181874a29c449188bd0c8a24bc25b841f03010e962fa80cd140e288c491894f0c62191449784b7083e0e92511ca23140f17d40668645155624bc49184b7083e0f945038a1305ae2dbc5c78940940f281c4914aab954219144b585f5019a18ac15c858910bd17d62fa8a2316b2248a511c64515420ae442f809b10d517d62fa8a2314e221a44438645050e24bc54ec17d153929c6322896b14e22a8615c885c94e30ae4428885f0cc20b8c5cf4a238bf2221c4ffc5f9163517d64ff85f4940f12dc48549ff84f22c6a4f5c9eb0fcd1a862b586a093d726344e1490b883e242a4e7cbbb125d121e25984868faf1f5c33540418c7e01024e6c19b036a24cc31a84f10a6a0c5c4ff845092030f9418b8b47146520ee2b88577126628cc49b479790fa21d443d84b7179511be5388884872b058c3cb82f8865308f4440883b123901061948041139a0e5407d81170eaa0a221cac9cd008224e4321893506521074237846300ce0a941ca80dd01c61d543da81cb14c607dc16f852f0af20664142864b126e0b3440bc7c30ba222d44e086610d090e560208643065227342378457124e118c48d83e512720a941a58817120224d420e8289033606d43aa8933016a14cc32587c30f8a2704525898d0ac612fc3ab83950b420c8449d828705ae22d433082e3173a0c923aac1ad03661ed2237c939126a1074476853f0c8a249c237833b01ce0a1c144819b035a06cc0da87b51266032c314864b0f861f144c48a4b131a179c25f8757037e0c4449d82a105ae1d544f549cd808226a65d0893890331d1c40c805b00c21ed404b819d85e6298a060c69f0de2071a03fc9c10181010603f83290c8601040778049020603ec08b8abb033a18a414481ad036606d43af419d883a0674231877f13521b4c14449a9896e1f2437f8787139d1dfe1d982888da706b40d987be876706b40d98780833b)) (q (ReplayFast.packedGroup 6 0x18e40688b0a8bcb0ec41d78688813f02340028897013e1794436877902160e5435f8a771142095c0be89ae8d7f107422c82c3096e22622f2c09f000a225c31e89b1113115d60db8574813f001444b808d1146060404f85e910da1de41ca843502fa12444458661165212dc44c84b9095e179444e86bf06061cdc39d89b90f1a192c26c852f0a9614cc1dd8891145e227a35fc7ff0fb21964248817d086a224c44687fd049a095c12a86bf0ec22d243c782890316033435286e7136600843c483fb12b6136418e83d08fb3037407e812300ce1fda2f2c779072a05f44458661036a205c18187330e6e1cec4e089b90f1a1a1432584d90bca1f622f4c0050bd1027e00288a3086a22343fe808d0bd221b40be84910ef20e544458661165212dc44c84571122240c44e854b062e192c3e187cf0f8a1f344e0873d14961e343428303013e13641268964920705f40da899506061cdc39d89b90f1a192c4f8853f1142240c44f4995836a205e12b87d9966222823bcc2d7148e17e45a480dd0f1d19660d681b30f1d17a615a88a28aeb06bc3c7408d811a205a26ac08f051108ae1a2852c811b023400287d9045615d4427886b05ca19540be84950c7a217c25b8b6d0e7e1fbc3f387ed10ae1cf44c6878d060619ac26184d50c5e165c2f488630d42219a2bac22b011a1f6432c8005054e2ea445280e702fa18f444c84b70aea26ac30a862f113a18ec44f840506562244213833b0ef226524d5c2a7096e229424a876d1386109c3ed889113f618ec202889f0656288c4064575913212540be865513e61cfc3f787e711221cf44c683030cd6130c12e862f0b2e2284350889c84571f640468659000a27f442782e5137e213431e89ab10be042c25b8661157e09cc3f787ed0e7a1cbc3c6817d06060b1c164812d045605f43fa885310b2095c102825510ce0e9434684270ca615d442b49fd8fb2023400289fd054e2ea444c89ab02160e5452f8abe9357039c2fc42d3859e26ac16949fd8c7a1f624ccc8a51132259c4cc89db8caa2eaa4ccc8a30c4e2292356c2790c662f944a740d981b2298205fc5d1017d02363ec8005011a213c4df884d0d5a21ac31e89988d5b276c25b86ac93b7217417282c30c7a2dea161c49102fa2ca4308861b058527461f283e901ed1f8e59484d30c36276a046c2a70fb2001444b808d096e1f8a4d7c3030e66270450885f6935705a409d408d800a196404689a9914a026c3f1c63d113102364df886d011a0b7c1ca856985ae17e4167828501ba038c0ca878e811b17dc24887e311421a34329863d0ad215d444c889d112202343bf47e382fa09742e887e30d11266e1a38101083525ae4d586888edb19545d786550ed91f6600287d9172d0d9651e803b06c9245e33088bc921706c40dc87a487d7128c1f546598cb211940028b97000a1964232870691c7050c1f846598cb2205e4308005054e226a32cc41d000a205c427885d05ca12440be8b9708b211b4501885f10ae213425b83e50cb22ca4435861105871984161810b019a17e240bc005102e1f6240cc897114a226432a86311755205e2368459083a0a9c44b8899112212dc4e887870dfe2b1419d85f68fb3001438345058362141232cc6310cb11d565cb8707854e0ae445146938336141a32cc4b7091e245c5b64637837206c43ad450583721e3a1cac2e505c6222a194c317097d0a9632c89228303228c3158896811f2eb401d840480830eec59140058c7e0012005c0af111e021a002c0050302010400580af0c86023a057c06700b6039c14481b51759023e0c0800b00c20014020808f01ba03ec065812102be0622047c64500ce016c027808f065202bc282892e815f0a9439883950c6e1df44788a470a9602ba31bc4b70c5214cc0ae8706872b18a4398892b123223ac1d985330512192c0668bc70f89023e322806700b606d440e896f051207ac066811505420b7c0478939126a246c49b881912d618ac40b8ab0811f1cc404784b70d26251c48f83e50c560b0a194c939126a246c4768927126625ac314853306760c5c32583550d9e1f2a152c6371279002e00281810082223c04386430015021e073812305122d2402481ad061a1012005c0410302001444780870c8a0d245a486b10a5e15e42b9800b0f6a24dc4998939126a1d540e585d112d60a940f98ab104961f2c385850c80170d245a486b10ae615e4297888f00160e5428282a50652192c3ec891e8a0b0e5425b88ff12462504144863507ca1412194c4b7111e0a9432587c30dfe27043ec89210f7e1abc19481cb05be27f23ecc7cd0f1a1dfe25b89d08d63223c1b28a3d13da0754197804b06190e56214841f124502fe4c489c10a46186456a400b86920d2c447892f11fa204c465892b123224a44b582a509e214cc3bf864b019a038c3e187c50f9a05f42488a3d0f0226244c2878d07e615e40c583f509b20e2c190800b1259021e0208181000a223c3228087127224d448d88ed124e1d544b5853f0c560f9419d8289050a192c06680e30f861ed437f8a2b0396104c49d80ef05ae0e5409240878c8a1cc4043808f096e1a4c4a3891f11e22514315854f017d1a4e25b82790d2623d4474862b07ca141447982890a721c1c5054693896e195c4a589210c560572047c731125e24ac48c88eb125a18ac55883c70f9a) (ReplayFast.packedGroup 6 0x22f43308273157e2ca43f787ed0926122439e872f0f1a0c0c164802902f609340968ac287f70aac5df43e3914621b444c88910ef212dc445817d157e1fb43f48bcf0f1a26e444f864d11420ef444e86290d650ef62b086a6845f00040468005013e119431d8a77023218f410082a3113e228444c86571121080623280670af629ac1b3832707c502b658e8400813f0a8c2f44001811a0014000809f112e0aac49180ad10f6080438f846d00ce15ec11786988403027c002889705ca000449282ab124618f448c873f11d102b604f80051315027e046809f0002080438f846d00ce15ec34c80ad077a026c31e822f10f90ef62bd806708da1c7c444822f82322d241b38a3d0bfa10c2100c09f000212cc17280ad0c7a1cc4100848f0c62026c475876d0caa18c424787ab0faa270434287df0f1a1f8439e809b1196204c0be830309b208bc4b285d51041080625982e50c7a0234444893111ee080430887110fda1d4c562833b0c762522100c93107ca12dc54c84fb0d3902b600084cb013f027c000808d000a1a5c056841d083e10d421988a3129e24bc47a848f07f502b6266869f0136115c1de80ad04020aac49742018c62123c3d582e500ce1f8439e817d06060aac4ab80f7040102b60338631091e1eac3ef878d0fb626e4010809b0ffe228c44c886d0c961db429784af0fb219640fd817d10aa03340938161015a062222bc69f01360ef422b89ef0d4b0aac44c43bd8d3e1a94318848f0f561f544e0865505ca1a142e58a890fb6008457e87df0f1a1f8439e817d05560c0c26c882511ea092c051825707760ef44a58bdb0c1a15844a346a5899a1a7c318848f0f561f6c4dc88a3112221b4325854b0a9e22744b788a08d3f253c331c2ab114918964ab88a2899b0ad452c42c389621f6a04fc001013e023426682c301361a7a266c001013e132e15184b3800a26a2258c9fb004220041f84351896221f2161c889148e1f0451387b2813f00040468005013e0b0c1a843fb8c62019c41382e50f561f543f089c10e7a2a2425784cd0606255c10087d911fd0d463ff88a51146060432a848f056a10d4436817d16ee20644e184af0fb61f7c3ec802113721e3432c864b09b20a3429783bb019a0fcc1888351150a224204fc09f0587255c1558760813f124420e88a5114606040be8819056a115c43689c311221f6c3ef802113721e3432584d90a960d4444e83fb036a03341464001811a027c00082c305ca132c20e8a77124218ec48f84b30cc61572259c2c30966027a265c09f05860b9404680010996189453b89210c76247c151887b0cc70b5c085825702fa198a312c2e511f2231c4078459123212dc151887b05ae042c0be866104e62afc5d287ef0fda0954126872f0f1a00a41648205025a0e92265c09f058602342ae84b3854621ea1cdc0670af629ac1b3839b07c70f8c04580b113ba02aa161c001011a027c17286250586107420f8a770c7605f415186a505ae042c31e86c28587189404f82e5011a00040be82a3096629dc31d863d09960b0c16b84b702161b0e4968add1255132e43e88850996220a357c2570d1b16a455944b385ca05f4151849108b211b425982c305ae12dc0858813119623ac33082730dce24b4346882107fe24a446d872b0f161fa401484d90bde1cda1e3c5470b520f1c41a4625813e00040468625083e0a8c34fc6a5148e289c3e0869e8d4b18f443e4625813e0b94000808d0c4a291c51387c1058612dc34fc63d0f01189604f82e50002023415184b314ee18ec44288830c7a21f4265c6af13ae1dfa259c45908da1e5c521431f80b6048a000c09f0e32189404f808d000a0b9438d895505561d8416b817d05ea22f418f841f086624bc47a806701ee080418187330e2e0002100c24b04ae07ec2bc894a81ef23fc141885a8003019c49782730cc205f441288dd12220b94084872713820b240148ad30d0e04bc0ff8201095e132c3ec88ff078a06fc14c80f70dae1b6c34f86c500e2000412a86c30e760c0a1e2c64103ee251c2bc83c391be252a18fc661092205f41728b29095e12dc49787d911fe0f0c38b831e878723fc41288dd12221b8c399830304aa09345a487a50512062c06686a4863f124433082e502fa2ca425b84b9096609cc41288dd1222042439389c1059200a4342812f03fa07fc10082050b960f0c0df829901ee1b5c36d80030d3e1b14039831f01aa000412a83c515521b1a1e1c4b7125e12e425984af104a237439483030e761e3426c8965078623d44a580670af207da394c24b04ae07cc0fa82491296018403380970ac2266a38dc957013d189604f86250e330aac491455d948e289c3df86d30ab91ace2a5864a8c4b027c172841d011a0aac4ab817d09221d8416b88bd0cc218945c18b288c4b1d8416b88bd04e61984248817d104a2374172841d0212115c47a86e7129607a41528941062e1f8c25c86b302361cb40df87190532189418187330e761c9c3c44625904a24441258255049a07ec35485610db2251c4e884f107e21dc431247198e321c6c39487898f1a00a426c81ff0e6f08144b2472d91ea07cc0fb824b0ac20c0c4a388db0e6d046e08d82888d67066c47f828301fa032c09482c90e561cb4393802113f61acc39983f1029a0c0c30f821d0a111d865238a13050d1b9e12b87908d7f))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c1f98849105606d442185b30ac610de3218844858718c432a849b0cd61f6c01087e10d6a0a4c294884905ca20bc41c87f105fe0ba417382e3029e052c03686c114520b0c1fa8645156d00be0178039163d0b0e23c83e902690a36420828d172509ae04d83ef04d611b449d426b8586026c1358861000218c432a8841057624e40bb893702ea263a161c09b00022104172889b051b18fc2af426b8136000415b8840838707f42e341b18362145204dc26b000212c422b828d0002070c04d82c3086e05fc0cd82bb055212cc451866109222e14594445780020a34424809b154a2124315884b055620bc22b80cd08b111f64eb864c851b11f414682a909990a3623e82c300020a3223ec001056e11f2161c09b03860004161857785c613f60cd84b3891e2f1441882bb1179123e42582bb129d0fce15b82b910910b0e17282e30216066c14282d71765026e000826b0962026c16182bb0c62123c21b876d05522bec45142c38136070c0008849154a123c318819b05121eac06687db004226e41f9864b062214bc27e85171085026e2a880010135070e1f7846d038600041618bb51095070e1f782c3000212cc04dc09b038512ce1f785510585121e32a860d0c1e172c2cb84870d0912c61c8882c858711b400082c305ca0bfc25884370576253c4518655091e18c457d89de8963212c417809b08650b0e34b84b3086e05fc15d82b712222374412894f10d2195424786311652263c3d584b912961f543f087df13821cf43c68685060613642e5824b049a09541dd82c309621832259c6970002212c4248655091e18c455287ab0faa1f843ed87df13821cf44dc878d0d0a192c2e5852f02fa263c18184d916be211a258c56d1281121e37a866685871b243b38631091e195424384d9096227641e8859f062e0b0c33344b18c6216c42588a8a88db11b425985770c7e2e4a2bbc4b308da157e15d8938896711b42a884b2898b06cc0d6801e896712cc26282d708da05fc21b849105520aec4518b87117a198457d8b28898b11b4262855185520adc266c63f021a213a262c46d086e12cc26280d305520adc4518869050a06d4152858912e9132e3088a50898b0aec23644b187160e3c25844b3872211b6000846d109211f614988410fca0a3641581770046211c41b817d09220a32236c00104d620b44208aa5055620bc22b80cd0c5611662c4843288af17e4418866105c605f42488b29096e10ce322883e886306b40d987a8884f08c4291440d8d7a1d9a135c26b000228821fdc63f0b21087610e814685270b944ae428d88661b9a135c001056a0acc42441bd8d82094458985ec815f281c135409f82c20092003c0e303720a32000c005011a000404f8007037a21fc07380af142a0fec49c40078002027c49d8655000a226c172808d123618c41558939037a21fc213863d124e10343ea87db13820084218863b126a0d2446f89370aee194c5a4849b05261084476806706ce001c51e85fd05061452149c91b07ca0fc4149831114c910c632a891b081a1f54318841d08da0a4c23e440d8c62157a149c8ed0676147448d83e511361bfc4c48a9710760a4c14b80f3139a24cc40e8011045d08062a88028813f00040468005013e06f443f840d1272119431d8a77023208041f1440d800a000450a439b8ba226244e0840c813f0004002889b05ca023422c809f14ee046449b863b126a0e6c476853b037a21fc2188457116a24cc33086ae88b30004002889b011a107404f845908da249c0de887f086222d422b893311da246c1f2866104e618d4079847d8c7624d2079c33b0a6a13c43658bc10f4203ca22bc571036a18ec327822f0f6a10d606e8288884f291c21344318fe60b5c213c7c1144e1ed220fca93066508be2b886ea837b001400082a31135027e000800511360aac49c400180020234002822f013e039c05781bd07f7119431d834906bb115c38f857b000d06f607381bd06ba0fec313862f115225021fdc2e5055624bc4f58b6c86bb0aac4a741bd9332228a057c0e7089a101420183a1095a11f4057409f845e00040468005013e119431d863d069206f4444886d10fa0b945b687e7131a0fec38f80670af608041b3805d171e180c1ae86b70f561e0c24289a087f721f439f8874837b0a8c046822f013e18f400288a50c6606f438f83fa837b000404f808d0c760014117863d0692119434c857715a20fec0338367171e180c0de43fb913212dc45286551122109c5bb409f800a027c1fd4299899a0fea117c001011a0014117829908ca18ec53b81190c7a080454e83e381ce115a14cc001011a00141f1841f01ce10c417284350bf20aac48888dd104a24bc45e84b702fa19841398abf0fde1fb439e871d0e5e1e3418180290592092c12a8257049a0814096894b074a109c47a806713ea15e407781f9037e0a6221ac0e70806128c21a84b3015f1314043c0af010d131600a87d8896705942624457851206d447d443581ce02bc093443181ce228c3bc8395111605f433084311132259c25b8b29090a100a218c43100ce27d407e80868863039c20184850ef2222c330817d072a1ffc448843f165212bc3ec86591005107e002822f07f7255c43643e3845e00041f7808d000a1074226846307c60b941fd84b702fa255c155891111ba209447a876105ae) (q (ReplayFast.packedGroup 6 0x261438587c908b217c425780c7890a2bd201bc2df05c60f9c31f82b10c8a273c1da82fd04d606fc0e581d3039e0d240c9814b056a253c01b80c683cb03ec19140c7876a073c1c081cb07d212443d2403784d60ed415881cb039e19140e98349032623d44a381bf139e0fbc05780cd045e250410681e5006e03b406382d5032e0df42c98b46841b08bc4a0820d1662252a117c5351715083619d842107ca1744480853b0a4e25043d08989130a1eb41fb87490bd907ae2cb851882970fbc0578887110621d4211814a83270e04158846900ce2d940938125012e03141ed828b0645052e0ae853f06761a044db864a80230b8c06183e705fa0bfc17282df04d61994318820d0b2221b43ff82b5137e228c19f846b114200440a5819303d6019c44887b70bed07ae0fc8127070208e4161419387de07ac33281930aea031c14941eb829607dc02d8067103a064e44e89cb0bed052e2b881ea80230b9423587ff0cca0b7c00881e30296049c1c082410585052e0f18193006e0b743c787bb018e0b52008c2e507de052c00841eb913a15944e5889e80230cfc450846b0ffe004411781eb00c2019c40e889d1396227c0e881cd0702025c54f878e845f0cfc450846b0ffe049c1c0823b03a207ec44f85710771004619f88a108d61ffc008805b024e0e040e8889f045e0ee64e5889c8297195416f814a85bb1ffc0e881cd07022e543c7414b819a18c4332849b0cd61f8435a814b02520a4e16e82d0841b18c433282e301860f9c16f826b07de083431f864507720a4c150864301f60d240188323032a0b0e16e82ce8063066c1588655006206dc14f846906ca14bc2bc8457056a251c4a0866f12950a7e16182b5128e23d414f89408587220c43a8881053f1d5c2d9879914890a4e1dc80c3041a18fc17183e705be0ac41da826b039e078c1c0829f05260b0a1dcc0c3041a18fc17183e705be0ac41da863104d60ee423f81cb039e0e041f483230923016c14fc29f023d11fe15883e7076a0a8432180fb01fe11e402d806106462dfc04b4479856207cc0fb80250a5e115c15a89470e82252a22bc8830e8222121f4c3b501f6047c03080cb026e025a1dcc2b107ce0ed4332829305860a8416880ff022e044c08a82cf08fe07cc11c802504d21a5405884ee858703341da82b1039e0e0432289cf07ca19541dc82b5093628ac52488f5083a019c0928b6501f60b0a1f3cb6310dd0ee61f2888708462e42191cbb10f490ac61588b1b10d10ac615882b9110d0b0e1678197070e2aba149c66505b908360618203905a0ad4098c63f1091030e17282df018604c41ca882f0ad22292098c0c305c60b7c1358131040618fc1498a27041a22f45998b2e841b289c1da8287006e0c8c15c82c3035a1ecc1c283830b0e0b3c09d809104190b0e161875a8647284c161c195059d0a4e16f83b505c60a0c0b982b90526214459980fb0542078c0e784cc85270a0c1da82d710d606b40d985290f65080e418884b0bf20b5c2c38037059e031c0ca87a88263030c17181310c7e0a1416f83b505c609ac0b982b9040622fc4288289169203744fc81cb14c6191408b80ff022604540cc81f3004a283c11c826901620e1c26384e70ce613b2101c2d710d60a240c8c645076a038c06e87b30396298c08b80ff022604540cc81f3041200941348695016213b45cc84ee826320c45e2884a81870bf417286310caa0a4c16187fd112622341dc884f0186066c0da8659113a02d43ab85b30fc2294c38482230caa18c417482e7093601c4039806d15961a8c27a8203032227641f389a281870b9417f845711460a24172888d11261ff432a863105d20b9c13584c9019a038c06e878f0936062c33587d50fc21f6c4e086b50042053c0a5845900e201cc0368acb0d921a8c3c283e90262030c4ec832315d2268a22bc45705110ee632a863105ca09ac383846b093619ac3ed89fb0c76227c236880d169a0ee445044578c621954172849b0cd61f8435a888d11261ff417482e7019a038c06e814b029e1e3c038807300da062c56586a307d204c406189d9134613dc2fb42c385260bfc22b82870c7e0b0a23ac8ff10d1115e14986550c620bf417482e705ca0b7c135845708f218fc322864308ea0d2414186310cca126c16d866b0fb600844fd89b9092206d442f886507ca108c55883f10c96219c188852f0aaa0f64234835e8923066c1da84b1035a06cc248852981f60a843a381e3099b0e0408f44918ebe12443be44b190c62194248c5b30ac511d60cd827910d20afc4128911036a1c8c4a084750d8911ee0da863688eb01b423a44798506066c32a863105fa0bfc17482e7057218fc46e88251222126c33587d50fc21f6c35a870913f61914321892f128e0f942368941121602d407d80cb0252052c0a680d500e601b456586a309f21f1c0c882230b462ab423d89d888db16cc27885371579115e31f829305fe0a24161c6550c62126c33587d513822b843ed80210fc21ad417482e7019a038c06e8457029e052c038807300da116432286430f02232c409892b03160b0a22cc3e508460fd222bc6310caa126c33587e10d6a244441288dd05d20b9c0668a13029e052c0c5864300e201cc036894705872b2c36486a307d204c4061875d09ee268a149c6550c620b94417849b0cd61f6c4fd82c30336) (ReplayFast.packedGroup 6 0x1f1452587cf0e7a24c43118929119622cc2788317097e2e6c3308b090356067c10d85ef0d462e041814057809607641a580370c7e09e4029828f00220fbc4a788dd12220afc39087230e4a1d8432882d7117a1984322892f0842015c17b853b04ae2c94559859d0b5e0dd202bc941062e14d427883ef054a244446e83e508420cec02b82890336141c4c387930932122c4c48b050005015e21080cd142625e4117818b0ed2071c4e085ee809700dc31f805300220e6402582b910d60dfc31582fb0f861f1402b88630f9a1d444c289c10dfe216442987f508720a3c1f2815d0676104c25d84bd0736219c2df806b0bf20a24428847b0cc202d434285ef01ea1754037c6d70db6000c362831300a901ae06680dd146e11ec57940579496261442c88530fea10e431584f1062e12fc5cd819b178a0a2442880cd0356067c2da85a10cc205545848982809700dc31f80530022253c025864504d605644a5834b07de24bc0d8886904a6244441288dd07320d2c2fc8289117a066c48581b9016a03ec035866100ad01ae37d8733060605bc08f804f00d6077c0458089037e272202bc33b08420f9414786ff138201fc20986850bde12ec25e80f50baa1b5c36d86d900061b145c0806f07820c4c02b80550e9e02920d8c5bf0d22038c06e890b0a3229fc53d833282b321a41cc851d0696177c2c089750ba2094c488882511ba108419d825f164a0e6c39987ad060617b40b885970b5e16740d889d914262cdc2fc8916809721a41cc826b07de0a9418584f1062e068c28387930f3626243a8804b16ba25d2025c41d08a624bc19d89b508a100de31f851d00a6004413582d5006e07640ac83b905fe06d45a4828901ba0f5423480670ae627b40ea804b14e90f5627d89f713390bfe32a826b052618c428e87d50fb627044dc8a89095e0f54325852f0a66258c47783d908d2019c17f43d5883a108c1ea80670c8a0f9e1a4892d07c315e450643d5868e2ad447543b991ea252c23480670af20f6417fc3670c8a0d220acc0370022014c31f82d50caa18c41f7834b02b203b417bc96f1295056632a863101da0562161c2c30f89056601b81d90caa18fc13c8053051e00441358941057e1c94149891111ba14741a583470caa1f543ed89c113f62a243428b9b095e17542d882ff06ea12ec49740378022014c31f82d50caa147413583e1006e14bc1cc815905721554324886705260f6423486310fb6008424d86450692217c17b835e873314fc2a18868806f0044029863f07c20b5432a803702b20ae414986310fb626e41dc41598caa21a4149894b11ea15ac32a851d0faa1f843ef89c10e7a1a142f785d502b2126c544826b129623d41ec84691222209432a84c904a60c0c0a986c90ece0f54322882511ba24bc1a48aad06be16dc0398311073100de32a82930a3a0d2c1a3801100a618fc32a863104d61f543f087db13821cf401089b915121a142f782fb095e175446e882510d20bfc49786310936056401b43e186160f84299853710d10f861858655052618c43ed89fb137211b41dc415982f205621dcc8690c96108c1bfc64510bd0c2e43182b912810bfe2298ab485ab195446f87e70587263414940d78a62035a149c631133d045e12e84210676083425e8b37022d0a2e183830b0a4109062d68ab2841b0f9421089c684071fbc3f5873d0e160c0c2f8817102f2285a06bc5a51185014e21b80d7109618fc42482b5105a0fcc4158203108e014c0f4884280a71914135863f10920ad441680d70406211c008884b07e620ac029883707b215e429986910c562adc32587c3138208342cb86050cf2172c16b86850cc220c2106c8490c5614cc32587c5149626143e189c109e20ad4416883910661fc400885030a02066c0d5819f063a12cc14486611612033434286a302aa17543ac40538a6618ac21c83170c961f0c3e28727130a292c25f8b9b0336085c259828900520334029420390920ad441683f3105618ac008853904ae052c42181b5096619845088ab30fd2165c4dc864b087220dc2b985148297095c2d48ab31326198427e40d7886e18fc42482b5105a0fcc415864501ad03b621c853f1602192a06bc6550c5620fc55b83e50186210c0da8289019a2e42061c53306fd00de1f28aad08422332008c26b05ca030c00880370b2221b445282b50c7226fc451833f08d61c4c450857b0ae2159431e8891113a227c44c842116ba09fc48040378022030c17e82e905ce0b7c13583ef076a080c31f80af056219144e780370542190c07780fb01fe0d2407682b5129e251c06b88f508d2019c12d83e116d6252a06bc911104a23741f2842106762a5c3bb877b130a1bbc385811712961a4406b83f512f212145788940822f0cec2e8853b164a17c42f68521071e0f2c27b89d881db0b7c31f82b10c8a00dc3218349054203fc07d80ef139e0fbc05783b505fa09ac44388831112108c076811710ea11a40338467024e1f0c3e287cb0dfe292c38587c90d02052c0cd820d0776138c26f83d90cee166c442420d86ce0d842b98311097e22020a5c2b100ce0a8407f83b503e607dc012852f0ae622142f685a91101045e0ae853f06761a0432588150f8503b6443842301de0ac41f780af04d603340898117022a03b40f981f7004a14bc442864b0ba21f0c3e287cb0dfe))) (q (q (ReplayFast.packedGroup 6 0x26240ac807e819f251c1a5852f0a6a14ec4a0894b0d2216fc0208a9306660df41eb823e808315b42df8512806313c418b8ad912f10086015863f128e244446e88870406014c32a80210c8a273c2108141129601044a0856d006218fc46e88251222251c015888700a6080c0108645139e10840a0894b0caa01044a0856d046d01062108317008100c6067833b07ca19541f7802b0c7e02bc1018053051e004413586ff1382083454b8685097612f42ea851f006203d211bc0cf06760f9432a83ef005618fc057820300a60a3c008826b0dfe270403f8a970bde1a1425d84bd0baa00c40a484971449052625e84bb07ca000c55686d700aa02dc3cf874c80630fbc057834b068e0c441898517000600c40d7827a804318fc4a386550042033c015826b00a6114c4e7833b07ca1074443865507de02bc48888dd051e004437f89c1041a2a5c34284bb097a175428f826701eb1f1c11b8271029203d424b86aa804318fc4a3865500420a4a13dc6d7064602d407a4021805609ac0298453139e0cec1f2841d0caa0fbc057882511ba00443ea87db0dfe270403f874f00422a5c2f78685097612f42ea826700aa0fc424b8aac84cf244446e828f0626000c36b80b70aa5050619d86550022050212fc3e5051e1bfc03f87c7152e12f45a742378faa1f6c3e3802104f9050629d814080832d7413f8040840700ac26841418736033e3ea8292808309ec3dc402b80a6004401581410406190c13580570c56191440f890911aa23c41a4892b08d2019c211888f07c22d644b089450c961f143e5898514961c2c12b80cf0b5201042f942038056244c015805683bf18ec497414187de0d2c02b862b057210e40ef85f50c8a06d45a48289019a0374321892b0efa0f9451581cb0332252440e896f03fa01ac297894511720bec12b86610f861f3c3e287270e7a2614165830302820fd20efc0570c8a190c21c862b103e242446a893d12560c5c2a582fb0f8a03564c28a4b019f18ac1f28a3707e2033406a80cf0932122c1448b030d25051621083e500c7195401b40578c7e1c12025c79d0f361cf43b8830307ee05141f840378c62126c512402b80a6004413583ef0a3a18fc01b804b00ae0ae401580630c8a06d45a48349051203740ef806b046e22ac3308202846f11a403385730d61080e31588eb07aa108c05141df91ee1ecc0e589ec80c718ac28e885710d619141a4885f084601ac42880630cc2028c433406388d21a442df83d90ad608fc1b3860f0c0a018c2ec82668147237c1d38ab080d70b5c5e28a2708f500ae1f7826b00ae18ac28e802b0c8a0d24035861b0cba197c33080a3169206442348067111e0f8435889630362108c32587c30f9e1f143e586ff13821cf44c28a4b0e162d9c2f281c103be0a245e280cd114e22ec5a88393014a16a425e80030379077e0cd84c50b52158a0e0c75f0fe622da0d8c6231165064645582d7144e291c3a240a38cc2147432283490c56250c49888f7117e14cc211846900ce192c44783e10f861f144a68989138226142e880510d1206fc25780a316920a240d687b2814711a403383e10d2a223c41483ef019a038c26586b10f6612140d6835b08e20642035c62b0a3a09ac1a4806b08d2019c44783e112c6028c1f284230c961f0c3e787c50dfe270439e898516ce179434285ef0d0e237c2ea84bb097a23642628289019a0e4c05289d88147147449486af07cd01ae31588c1100e23bc475853307ca108c32587c30f9e1f144e0873d130a1a142f786870baa02945568499063a0fc2015c3ef04d6015c15c862b10ae21ac18584690a66191442f84230056192c33087c510a2261452582d7178a17e40cd80cd0ac6202c265402b8a6621643fa88570c560f94211864b0f861f144e089850d0a1a1c46f85d5095e12ec433869107b21394242845907e2033401580cf063a17e4192885080af14744a788f508d2015c1dc864500ce2d243b082570692223c35882d704b614bc45e85a9159d015e47a886900ae01ac33088bd05ae2f14513890a80d7094c47a84690992028c14485f9121603ec090816f03060c0c39980cb138204f446f848112960f6403540a384a623d4488882501ba242c5e28bb9117a252c2e888df0a7a1fbc55985af040607040ff823680af21a412984690a3a0a9418584f10a6e068c4cb894b07b201ac04e86450692015a04ec6910cc222f416b806f8cf619e42508b7080d71a4441384e509da12a4250838110e62dc42ec860b0472165202bc3d90d2211a425786870fde1f9c39e86fd14960c0c0b787950a0e128418884c706c203fc0b5804f054206fc0ef404b806e014c008804b00ae18ac29f82fb08721f0c3e787c50f9a1bfc4c489c10e7a26143a8864516ce01ac0da8289019a01bc1f2815d067612ec25e81b107262b942f286850bde17544ec81790606028c04e835680df06d4498862311662844598892c80d718ac29f82fb0f86262437f8439051e2d9c035815d067601bc0d8c61902b319fc290406f897a12ec19d83e50c5614fc17d87c30dfe10e420989c10bca1f343a887c5149626143e7873d0d0a17bc2ea833b087218ac5a4806f02b20a22037c4390a7e066c0d6832911a21d7c05a806f01e905661f280cd12f20e4c40d80a582f20954181406b8c5614fc17d87c30dfe10e45b389c10bca) (ReplayFast.packedGroup 6 0x76c1558149128100de1f28421006d076e0a4889c822f255413585df022e064c234806703b627b40da857303f608ec1c081d7024a00641348a7d07b610641b341db85aa1a7c0ed82ab12821d8429881c083b717442ef88a3113a257c3bc888b14221fac38580b68327224415588f4822f17440ec853b03b6045c34f806b03260aac46e8825122222f43308a1104e61fbc3f582570e7a1cbc38585ed0606029401482c90b3a16bc0b881ff073d045e29d811683b714ec16a869f03260aac4a087610383095c2d48ab305ae245a0c9c3ef114606043bc84391116198405140d78d4a24ba018c0f500820084008826b067e00c406c80d70283220c083c2a3113d036644282a31141035e0088021008203d4018826b067e11ac06b85711412194c31e811901b206f40338a6b06ce0cbc1ed84e3024a049c02480c5020e29d404882690d6d036601081590282036206bc26b07de08f40c880d702b21c4c0c9857b037b224415188748327064431e80d90ba214ec19d839b0f5a064a0c8c881054622720acc889028b0a8c45240d990fa0a8c44c403184d60cfc23583ef0062042c0a288f101b223ca0a2c57b00ce04645a5410b867e11ac0da8571028a2e3408c806713da08ec1b383db04d10366018826b05aa18f42358b4907de0d2406c83e50216224447b851111de064427886610d9a2842085c57b16e9036647589310af61c4a018c26b067e0fbc1a5863d00620f94210814501b2207c46a8945127a151c31a831704ae16a402585010a162c1c30c819b159a0a242e980cd12f21da43b9876f13821cf43858687014a17cc1df8aac81b30fbc135834b028a0cfc06c810b114105160da857111ae0562085c42104d60cfc2358647127e0c5c5ae819b021625345e28289117a033433082730f71042e49f83170289036619d834b07de14ec2e8839b0f5a2d240ac82d501b21984085819312860b5c51381c0832714ec05b40d98a760cec21088df01b21fac44e86ef146505263ab85b30fb627ec5cd4031869609e419f864707de0d44496892b0a762d240ac8929029218d43d6803113820b5c50888bc82b306d42b8881c829324b42e880b7125103d60208021002209ac4178591108a0aac42481770046211c41b853b0c7a20fc1f284210676036430886550cc2212c418868f05ae0ffc4ea884281b3237c59687ed052e1d4c54b40418042004401580d100821d52068c9bf17522132020c26b01b20104068814914aa014c30886550cc2031c08587130d1e2f1416b85f90a5e15bc0cd8a270cf219ec07180f50b2e12844c982d304ba06543ad414984d60364235804101a2295402988df0fce26340a4856f14120a4c063414981b2014c46f87eb0e16174407a8549016d03464f4889080830364068863d0081045e318874081a309ac1f2842101a2184432a8661018e042c389868f178a0b5c29789d50cf2143c07a40d1884209ac23580d100a62d3407a831716ba066c14480cd045e1ee40ed8291109d03d644e82a710c5034629d80d081b3227c153886481a310841f2833b11be17441cd8b2d0fda1fac4d287ad00861d4c37783af152e0a2c14b8117109d031e43582a71149014e45082a710cd010644c82a710bd00ae411882e8043190c0158021056a18ac323820300a609ac4418645139e0d24211804110ea11a403383e1110a174429c8ab10f961c2c12b80b70be222041dd857306cd02de12b850c8083008401586470c8a273c21183e5056a220c43b88710ff218ac101828f002209ac1f7834b0a7e0cec0ae82fb0f861f1437f89c1073603d44c28a4b152e22142f786850baa02dc444804111020c5c5cd83f1072e052205bc021056a00ac441862b0a7e0bec3e186470c8a273c211833b01ea0b0a010c643004102be02d83228043080c0158053002209ac010863f110e251c47a846900ce02bc4a7864506920f844a5803f00ce11a4413894104b615cc00c80fb06ce064c09284e309be1d1c16c867a815f019c23489470caa191414983490faa0f844e083c280f7019c2348947020603ec1a4825b07c2035c4a54031926224a406b892c8043080c0158053051e004413583ef069618fc443882711ba20944888947015e00844a780cf01a219144e783e508420cec03d861d0c32197432f866101ea22f438687330e961da43c987ad00622504020894b0ba214843d38b730ea612bc25e8a9701de02dc3a3835307e20e04063407b867610841f283ef005602bc488882511ba221c1a5820303b20a3c008807b04d503464a783ef005602bc488882511ba209c443834b0406014c147801104d6107422989cf07ca0cec068861d0c32197432f866101ea22f438687330e961da43c987ad00622504020894b0ba214843d38b730ea612f454b80ef0e8e0e0405b887906a902de188831300061b5c05b8281033602940de40d1805609ac0298453139e0cec1f2841d07de02bc488882511ba221c1a5820303b20a3c008807b82b22504020894b0ba2237c592839b134a1fac386874b0ed21eb425e86ef0a42149c03d835307ee1afc1df80d880f713e427b862106220c64189800314c21bc406881c7050201ec0cd81bd83d606f2020c6910ada16fc0208a67083d056610181d902b21da43c9803082b313c419d83e5051e26244e087c704be179c2f7826f0db619440e340f58c32)) (q (ReplayFast.packedGroup 6 0x3542128363009e07b4306860f019e172c33a8091048e10f40c380ef150e044425786df13821a2a01cc1cf03c2033a015c1e91282251c278869100de034c16b88bd0cca05cc1f782a507b215e404e8911104a237441381090506012c048803901d602d40628645125e0d241f280cf01aa0d8c0f382a102d6058c54384850952128433a84eb003618143b487730b06172c4e087c70d6a1a2c13a814f097600aa06aca67066d033e306860f0b76177201cc03907b215e402f802f06c6113c1a440638082008415d82a9114600dc1f7894b0e0a0aec15b88690566221c12b86650212018c12b8941054a16a429889930aee052a04fc0210576010415b88690566221c15488a3006e09ac04f894b03d2250432180d3062e10ec1f78947019e1914497833b12f21da43b786ff0d9e2a5c0878354813f0aec15b88690566221c3328257013e0a1c1448173033606d44a081751322231204fc2bb056e21a415988870552228c12b8665021203343228643125e251c408894100c706d425981750ce1012e2bc80250096073c0fa404b8af200945c48096806f010401082bb0552228c01b842512e900de01081090082123c15d86550552228c3228037125d01062a88020806f0f945a24033967a1102018c46900ce0f840918103069100ae0388073130500a60158177108d00860088021005200c402082990eaa255413583ef00660aac01b8117013e27b201bc0330556209446e87550e0e255413583ef12820a9401b869f0ec20b5c45e866104e6012c0c984690ace019c04f81f703f2066c23a8365050603dc125833901ae048c09381df0452098c077806307ca252c39987350b521bfc3e38703044e105c279807300da2ab204fc06708d207440e683811426049a025c033055600dc34f87550ec20b5c45e827305ea2504383895504d6012c0e485610d22035404f81ad08ea0a0c06b81d10bb6098c12486070b76084206bc381024e048403080f9012d027e3aa876105ae027c45e40d584d600dc34f804b03921a4401982ab12820c5c1a587550ec20b5c45e82730cc20fbc152870712aa1074229834501ae0f9406a8475050603b42e586850fde1f9c39789850592238c4bc40ed8ac225fc29681d103c60e045b0809681ab158408d81f7039a1ae2025c34b00660aac01b869f0eaa1d8416b88bd04e619841f782a51282209446e870704d6151c12b85a9159a172c02580d5060605bc04f84750506049c09081f103c603f4115409f8c82027a06ac661159a1ccc39c872713821c2c16486870be604cc0ab83cb077e2c4a04fc75501ae108404f404b862e09cc3aa82ab083a114c06b83e5009626b40cd809f851203345098979039a06640e18768806f00cc155875512aa09ac32a8037032611a42b3806705261f8439e8063024e037450988ff039a07da031c16f07020c0c0e88b5a806f00cc1558941062e195401b814880671d544aa826b07de00cc0e48063036a03b44b740638eaa00cc0e485611146255413583ef113a03540c9846900ce0f641f0833d06860c4406b83e50846018c34f869101da06cc32c845501ba027c30740ed80ce11a42b081fb03ee00940b080e305b903561f781811146223444987fd0872152c18b864b0f8a03540a440338eaa255413580f5032611a42b38067006606d44f6851703a20cbc1c082dd024d00ce07a81930bbe0fbc0c088a3111a224c3fe875504d622744af81530d3e1de444586610066035c211830f01da1f0c3e785990b4e270439e86850d0e0bb42f18aad02f20c0a019c0670ace11a41a18ab906ce28f41b283db006607ec0e8826881db19841f28423061e1f0c3e287271382261452586850d0e03b42e784bb063a0c841928277025e0b220a9c8a30bbe257c1f7818102ce1f6c4dc864b0846052632080d681eb0fbc0c088a3111a224c3fe87550a3a0d2c2a782fb0f8a26340b3869f0ef2222c07a889d022f06d42ad8b49103903d62a782fb0f862704330868505da1f343a887c5149626143e7873d0e4e10e418b80d501da178c2f0830306a6054c0bc834081db140459a86210c3e238c16440418c7600a2018c82f055618ec42440298042004402080f5006203b4014829881db227c1558946805325541358117039200a40da80ed032611a4033810101e70d241f040ed839206d4598869f07de0d2c07682ab05ed03b632a863101da228a014c1170392255413583ef005203cc0c981490d3d07264a58155855622820a4c06708d215e41ec83e10d220cf41a481010366115419b837d047d04062bc806708d204040fb40f38052064c033826b08d2045c4aa86310caa03cc1558941129613c42bc83e1067a0d2418887570b661f543ed89c113f614240cd83c5020307ec11d80250702040409240f380ce228c450889d0af213c4299833d06221d5c2d98a3e8053045c4aa826b07de0d2c1a381490d3e05541558941054a252c0678761013a1a4416b88bd04e6076c07980d700521a1c257841b0fb204045a487a511fe00941448113022a13b40f983df0392025a014c31709e21fbc3f3872f149600a45cd82170a0d03ce1f2842101e5076e20e845301ae0f94079415587de1ff4449888d114622740c087790a7e10e417d84f111161f0c3e28661161227044c28a4b0d0a0ca45cd85d503360a24066819f035616d40aa89828293) (ReplayFast.packedGroup 6 0x1894014810b0126212401c8005110e000422f86450c86251c49780d9129e1954356882511ba02bc06b866b090a268408388bd04da04043868281019a100a083c02910920014443894f0d5a000401c845f104e0bcc1788381012e01840928127053603943d281af08f1035e01488490caa001444380010072117c41387d50fc21c9c4e0873d0e2a237c4a5856d020e22f413682c9151a04a4066813f0606092c06b866d03ea06bc4ff832281af073c0e5829b0702035c5be8322820f0bcc17880250702025c0308a8f024902be014810b0126212401c8005110e00043228643128e24bc06c894f0d5a209c41288dd01a222f4057865b090a04043868a8d019a2712080c65b093a09b432a872713820b241638a890d0a17bc0a1858d155a2a3438780a4815f0014014888704da212432a80010072117c41387d50fc21c9c4e0873d0e2a1a1446f85cb129615b416482c7151a04fc0fe80cd0606092c08081cf03960e0406b80af024d0406150824903f203fc40440d188be0b040808107039e0e040d280d10645042e014800502161892088c0e50811042e0028029110e253c3568643053d036604980d9019f00a442482e511460b8c45e82df000a221c4a786ad000200e422f88270202033c083c10108fe0a840db81e48203072c0d7847e81e7174429d852081b300a417288a30c860014443894f0d5a0a7a067c1cf0702069406887a4812700a400282b0811b11a403383e114b604041a4405388d2019c322864301e501463408520807300a40108922806f00144838029800a00a401d8053006e023431d8571023218fc000833f0e262aec0a0863f0c7a014406c8159037a1744319803880a321f4436888910ea0b9432a8b3f0fd61bbc44285d10a760cec290861308ad00de01b80050052014c049800100760234028863f0289014634784a700a100de00280370c7e0642063c0cf0eb100de002802900a6024c046863b018e000419f81d90c6600dc31f80d881a71c9c4c489c1058e11442f78b5681a3016c0728126818f18fc083408d800a0232049c03b1102000404988890d1e129c046805180a20aba049c62f011a076419f8a43006e2212046c63f01a1014e029802b1481014e0028041805621ea01dc46b000100a600283fa80470f343488b711301001601580230052248c073800108be00144f0894e800b008c01580291246001445182e501ce00ec43488a90002117c07388690806121432a8941013a18bc093866b02de138426f87d50fc2270439e86850606172c12580411296121c305852f0ac2024c2cb84f1167501063178655131d00ee01480050e0d00a60118005005200ec020800108ca039c4d3886b1152031a020c0010082014c433846501ce04641ae405381ce195423280530c760234454886516aa039c20184850b5a130a046c2e51152213a029c053011a119407380c78806027409384e10e3e0f8a04ec06700b62eb2046c08d0c762192046c04101ce195423288df0fce26342018485152a130a029c2e5101a05ac2fb403b804600a400281d9007602340ec80e7134e031a01dc1d9004602340118029000a010401d82a70bed010623280e70082295426a403b804600a40ec8465000a00ec029865504ba14f4120403b81ce0b94450828904ba14f42e889cb113a16b428285ed13422edc3d740298056008c002889705ca0004014885d0aba0cfc085863b1242247448f853102d607044924029854e225a011c00504f200ac41e8849105e0b9404e882b007618ec4228029109629dc0b688471062198406988410c7a20fc011811081a7034c028863d108620dc04f883e8053027441782e500521954415863b108a05ac42181b50ae218f41448a91107e00cc41b81bf067614ec596403b813a20ac41782e5083a11742258461108220fc41b84b70076212c0be816d10622afc23e802882db2f14098c5f901c210c201dc45d1082118441b844b0e7e20fa002c02b007604c431f892310d2002c22f800482d718bc01b403b805600ec098863f1246253c0738287051217e45c388bd0cc2015c12980e70002117c25383cd1342242c4a085370d1a252c3488b710ced059e07480e10f51044632b88368077015c32a81d9005604c4000863f1246039c22f8289033610142018311007612140b381111281059e317853709e2141c3cc866a8223242c19580fb154e223a018c0e303720a22017c03108d215e40178110808b0114021852482a70aa4451414b86da16bc0398207044905263bc886c8277174452e85ec8223019c088412f8c6229b208dc42d179d045e57583a48223002c358410f8a62264a06bc01501ad040e00686d480df1a4403740f98c560bea07bc62f15ed01960328a3481eb129c1f540ed85ae161c14382cf144e0ed45e280e3032a0e0c09d809112e503ae0b783bb09d9035629c81c481a71a3c2b8805107fe1c4c41640518af605b201bc5310ba2169432a83f90602272c58687d504c209441d58989138201443428043031a0b9401b40cf8de6071a062c5d10a6202da04fc8df137a28ca04ec2a7105d018e25e86a8808311ac5a640398a76071201bca57038d00ae135802105660adc15d82a90082221c4518037013e23d403181750c861a4403780d30cca05cc1ec88690af207a404e810907de00ac14481b3007229e4322892f0692)))) (q (q (ReplayFast.packedGroup 6 0xde0028391000a01c4019810700e601c44a08071000a054c0388005129e017c49c862f006e25d202fc0710162221c038805f0066041c002807381ae0cac2b981b50a2d017e0388005018e01c44a08071020e001401c82db00e2253c002810700721d5c3ed89fb0fc21ad439e87d5138216cc02f82b710d20aa4451862f0066116c32a82c102ea02944c783031296092c126857901a2066c47f8283016a100c202848500f60c442c1850900e61904278894680e7244441288dd125e2a2425d84bd0d921b045148135029a01cc3ae40d1851207d407480e103961e9202fc071000a0aa44518107056e21a44a7862f0066116c41382e30c86191445e8947069213c40b5894b0b661d5c1ec857907c21f6c1af805f13f60c44193850903360a2402580e102721e9443981cb0415027e1bb8401064e0eda04dc5d1016d022600280390201009e330812d0972009c1644033806601c400282a90c8a228a01cc2b701a221a2019c09b117a00cc01c8071000a0aa415b82b3114621a444381b50c86251c0ba8b310112252a04dc0710066001415b82b3005621a4443892305ae034201cc071000a031c01c8071128223d4002892f104a23740198665013e24e404d817f124603440b982d7117a2afc3f787ed05521cf43a9878d11460294181824d00ae12dc217853506760af420a85d501e2045a04fc033007201c40028109020a041c04f81530d22129c0868289080e06cc53d8334821b1a4403780e901c20a0c3d281cb033211044c085930bf6083c2d581f2813f041445e8071129601c417188f50cc22504497809f000a0aa402b88a2820f01c40804105806600e403882d70056034449141018056248a06cc3910009033e16b85f907fa19ea044c2570ce101a601588e880a300ac490403380e2033c3228071000a031c028807111ea00e4034892f0c86251c01589230676001408481b5051203a407087a5039605d4019852f0ada252c1cd873313a501a632282e3117a0b7c01c805100e2001408482b30056221c49181b5051203a407087a50396298c0198199020a15b4104808900d209a40f940d7856e21a2068c9bb112901460388051019f228c154800480a301c44a080510071031e159888681630acc002405180a2191414781d900e2253c317865511ea244446e892f0b661d5c3ea87db131227044fd8a890d0a12ec02b84f10a6a17bc2288a450baa14040cf8315018d0146038894f11ea25d432189470a6a13c4002842f06761d5c3ea898900a201fa01cc071007221a2057c4f70a41024e1bb8ba680e318fc01c800500e2043400240718552213a01cc2b7000900de21589da805318bc2d98a6e800b00a401b894b00e2066c42480010072117c4138093015e15b42dc807b01ae145400281f50bfe1804012818309dd00160028029110e072c52c407b893e201201bc071033600a40028887007200dc058886900f602fe2b98a4e8163068444340378052001401c80af019e00dc43488490002117c25380d701a200a401b8869015e212401c8005110e000406780710336069c12b80b10c4a129c22f80d7031623d44138911104a19140e5892f0332190c10489470702174429d833b07361eb409d85f10bda0b341dd83bf0b3a02fc53140b1805200dc43480af109200e4000845f019e129c06b88f500e2066c17288a30c8a072c497819900ae0cec29d80b0819f00140148887129e1ab406788bd020212143d587d513822b5c06c4101819e024c0028029007202bc424800108be035c068c625000a00a444388bd04da0b8c038819b039606640fe810100ad033e0498029129e195400288870d5a02bc06780d1090a1eac3ea89c111be03664a386430c49034601480050c4a00a44248039000a221c000845f015e2684049894f0d5a209c321810701a1035e06689a10f4902be0388029000a221c03dc1a9128101c60388029000a1892038c029109200e4000807b094e117c4d08827012601c406b80670f4a0364085894b015e25042b981d4821715e401286b681b3060c5b240af80520362038c0930052212401c8005110e000403d84a708be268447a8645125e02bc06686430f4a251c0e581af06762cc40cc894b03fa14ec0588071117a09b4080c20115ad01c6014809300f6212400080af0072129c22f89a1019a1e940d78b31129623d4322892f0c86251c19d853b03960664058839b0f5a1c042e881fd0316209c488882504120e0412b8223044204ec2f885af0b3a0b341dd8a6300e202fe27380ef163212bc4b58416816317440e5818b005221240ec828f00720004253845f104e244441288dd05be0b8c17482e7138a298c45e80ff022a044c10481f3012e092c058809909ce2b2c36084af0de6286c0e38527017e1e8c38087e9029629a434140af815e01ea06cc005110e00fc02b40af805225044248039000a221c000845f015e190c4a5803f128d035e072832c819b0cc408840af894e1a44157407b800a00a43128029109202bc0498067129e195400288870d5a000401c845f104e0334195857306d20f6c06b88bd04da01ec335848512d1035e06882f314e10336014894f015e024c06b894080f700a44248093015e019c4a78005110e1ab4000803908be1f8438a8281019a048c321807a81af00a442481d90002014c321894b02d6251a057c029000a) (q (ReplayFast.packedGroup 6 0xebc1d681a080a7024c29785410a7214cc42c890d00a600940e9860e82db0eac049853f085a0eb40b6874b06ae036443b837106de0dac041808100fa0ec40d38527103607a40ee885882db0ebc37f89890322271a049c16d03fa2394002854b0c5206cc43b83af0762024c16b88ad03020b8c34487e91372192c15582b9057610744498859001620e2049c09303660a1443b4093800a07f4472816d040e24340cd837106de0dac041808100fa024c42c820d00ae0ab402682118c8a224a106c54b0c5206cc43b87c30f8a1f344e08a4b0f1a2b8430c86610a0622b42cb82d700be19e424281bd087e2bfa049c1fd11ca05b40d98877035a024c3e189c10bca04e417288928127152c31481b310ee03e432588f9083a10fc0e08092840f152c314819b075e0ec41d585a9162a2a8c2f5416d86e201f4041836b06de020440d8005040e07f447281b310ee06d40b68107121a165c00281b310ee0ebc1d883ab0a9e2c543308bc5115907f60fe820b81b221da103c2b910b107f6002802b11f207f4101c2bb10720ae415588590016224a100c0e703f507f623181fb857620e20bbc1c10cf5030630881768087010c060409f8372027a0c4c4c9031107d626484ac83e3132434d400189da00020f6c4e7000107ae272800083cf13bc0004185830a00020c1c18300010796250800083c7127c00041e1888e00020efc4690001076e1ef800083af0f6c00041d387b200020e8c4c1000107361eb80008393129400041c589b600020e1c45f000107062538000837b1a4400041b988b600020d9c071056a24420d3c4f10a6a05e20d0c6ff1312103c0c8c61f02f106360be8aea830300ac47c417f885a271a0bcc3ad07621482078c25712410006000828c80b30e2c02c80f1079d05de30c897b0c9505d622683e2815f25f402b407f867614ec2d6865507f217443de87d5161a093c12c898900fe0efc05740f587420e741b4409f81ea027a0b7c9890ba214e419d8b2b02dd042e0738110801b00340854093801a024a0b9c00d0fa100960068024826b00341c64097801a025a07bc00d00661ea41bc8383070a000409a84c908be03d407b416f867614fc2e8895101de0ea41cd41198a3a0462083c959020d0416082810682db0ef40834165915e041a0acc63b020d054e0e88106829714ac083414583a6041a0a1c641020d05062b08106827f156c083413b8ace041a09cc643020d011e28e81d6807314741a440178a3a15f200ac557020d0036002864712a61ffc00b863f104e00340008014801b209c00b8139001a005615d8038801b005c006801508be011c07383228273005c0068015026b00ac3df40af815e2ab2083c10701b2220a096c463157504661ee808b0af218345908062822f016c14a406f839601ba088c44d0805041e0838004821f06d428d4107820e0aac44f410d8cc2278a083c1070056247a083c071128e041c49a810d108a117c00582b910c9043603882bb128d041e2648071128e000415d8844804f0bbc013410580ce159c0fb40eb81d62112080c62d0c52220207bc389003a004c00d830d080103c63a1876481db0ad441640eb800a0aac321882e81a7291c06940e1937610c206cc2b500090086010883c81af128c25540718c8e01c2057c5cd015d034e0b3828681a3151407b40c786f60e1c2e440b58c5216a408740b1892a1f5a024cac10245011e0248046811b0aec15c882a81130614000407b867614fc2924073860e0c24209406f835e07d2031c3dd1191014e57788cf0b7624fa026c8fd1196204c4ec403385760012017c5d5038e148a008c021107a0044019804b123a014c42e880f11f2001415582b5112e21ec32289190aba0b5c45886610c86247c1a480731242013401787c30f9e23a44e0873d00de1a1c2f780a50de6018a039c0050a661aba029c05310b901be4e089890bde034c2288275038d014e492891d0eae1f6c4dc8053009b001415582b5112e21ec322891900ae23a4234857900ce223c1f086d3009a023202bc6290a9610b43254053924a00143ab87d513822a2425787dd0e1616cc32a86290c8e1a5449085450dda263c12b85f3083a03aa025c2b9000900e600a800d0f510046002802105be00441728897107a0b8c45880ed17c500460088033800209ac41e40238c8a22ca008c005045a0b9415c8011107a217448e8897124a19143218919123e13c40b585331242014c474842d0676057432586810b0a1f0a002c071000a054c002839100e202240198037020e008c01c80570b7e1a8201cc4a708b625a2011c0711282008c06c806f00e224e4002817500e600dc0838071104e00cc00282b7007221a45c382d70af222f43308645125e10ac25b804b1652092c24280d1035a024a039c071020e00cc224892f096e10742ef800502ea00dc48888dd06960adc01c8869170e0b5c0258579117a092c12a8661157e034459487ed0fd60a0c242849309121e3426b840707a20d643b189770006251c27985a1040a17542c7406f80e2022402bc0711272252c12b800502ea25d4025c03700e22e1c16b8303159222f2011c00500e200dc0838033094e116c02b894b00461a441ec806f140a13940b280c7000a01c441380330506012c06b405780e200140638107006e00140ba807104ae00e416b88bd0ce2015a02fc2d70cf9) (ReplayFast.packedGroup 6 0x3fc020805d025a04e4055856d08dd02ae08a840b027211bc048c02500de045c3c1405d801a03fc04880970156017409c40ab822a12dc0388887020210a400680ef0155024608a84b7110201c444381010852003407f80ef012202ae297864b0f861bfc4e084110c362c3c09c816d0ba202565a0887481230454034806710ea02260b6813880d3073c0fb81f90336092c0128885016a04e202ec061110201c44438101022a10a4020800d01f6102c01c85330c961f0c3e589890e1600ec43a8451037e07e413283c7110900ee030846300ba0d9c3c181cb015500360208115001a0594531803b0f06037c065863f110e12dc034843d023a057c4378181157e046c43a406980c2022408f403b82fa04540068165054206fc02d80e5023e048c20e846308ca21d4443853f00761e2c034403d866206dc01e4069822a25c40b287f910e2022425b82bd087a02540bd85d70baa0544049403b8f4626e403d861302f10066162861d0595003600681cf0082058c002800d028a072c0e787830206016c07282f30222047a006c115081604240ec803b00320244178886f00822afc1f784b7000a1fa421489b902d21e0c09c8039023601a40c68067001a0c3c4424169822a04e408d803100ce2da200cc03b00321e0c020816381be032c0b4809705f202240d2401985be045400c81390c7e221c02084b702060bcc04b806101120494231887502da046c30887108207045425b886f05f22afc0b1811b00d2019c516403b8206016c16f81150076010444380e5023e04d40b1808903e607e404b81b70a5e0bc408081dd10dd06760308185024904563228114826f037c0654115800a042406c887d026e004449480e7001618a4144841d08c6070c0cd83b311d605f407d80cb0a96045409c81290c9622cc3e187cf0f8a198417187270e7a292c1658303042a158a09bc8a901ce04da08ac747033a075453182f3012e01840448125022a070a0cec747033a070c091812100c206820cec11502460484030811d031206740d64115800a0b0420e846311d6036443e8139036224c432a8114835f072c1048199035e02720d6c78103aa0c7a09bc02b1231047606581370e8e025a018c069006204240d682b510ea013447780110c52191400588eb083a04740e1864b034a1f0c56388aa835b01a408481e5002201a407d80df0196047c091815f038602240c44069805623a4034874501ca2ce436e4069805623a415a887501ce06b414440318a5e14e429f853311e623bc03780690e8a00c436e40698a7e01a429f853311de03ec297853911e607ec06f80cb023e057c01281f9039e04420fdc06f00b61d140f2c04d0db901be0e581af033201bc11c802501fe0a8417985b9041d076e0ed801683bf10a432541dd883a06cc0e141d581be03943c041c5910a15b444041b38c960e9c50c41a7830a06860c18096825b19140968039027106460dc81d303cd04fe0e181c11341005609f801510cd063643d882d109a21d409688808303019c231812682f310fc3254159887e152c3eb414b8296182208ac6270a7e02c2088c089012d03c60a9857e800316d42d0819f0001023e314834b0a96023c20e80b10385038e0e0867680fb15e403e400797c6038c0788007124a24842d680050c4e044429c87bc800f00140ac8005015205e451881b5086a001c16b88a900621efc0e589ed033204541be83330b890456507820f03e6022c0488243022a10f20bcc04b10b9056615d883c800f2dbc51380070f7d038e00280a9057221740da856d01c60aec487883c81c702a400282b910ba15b40da82ab05760a2444b883d01c6037403381d50f7d04460bc883d015205644918aa102220514518417982b20aec491411984ca04620b6c42d15f1050e0d5831b0a0d02a60a18004813313c404c85450c52191c2d487c30f8a1f2c4c48a4b0e16158c28085f3033606ac02c834d0696179c00b81bf0151043e0b1810e82870aec0084111836a04fc4f686e51039043e12180968143078c4b440498222268402440018002260a04fc0011685024e00089d880070004001408580021d72041c001010902060008758803b0004354401b80021f4a009c01b003a004c07b407d83a60d7a026c1b5086900060008180806f06d40834001806e02844828001122a0ebc1d88bc90fda1fac3c686ef013e024c1b8836f06d6020c040807d021e2bfc21481430099027e299809e821f024c000849512290286105810f02da0284049416d8126107422187751071043e049832b11ca10fc050c001122a0ebc1d883ab0caa12544f2409f89e205e2049c1a1006f000401b4053813e16ec33b4001800a000415582108003001404980d910ee0dc41b7836b0106020403e805311f2000429785410a7e14e4299885911ca243440d832b0b7e043a000c00111fa10a404981910f0e0632029c3ad075e23f400084291471000647e80a1000a024c1d783ad034223e4315803307ca108c41c840f0ef61bfc37787c3156224340b688e503a6192c57181df03d600040f2818300a506860d081c303f5068606c820310ed028606c8877000a02840e2802b040623e2050c00511fa02840bb81808143024c06c8877075e0ec416b8181115a070417186890fce046c52588e5037219dc2cb820101421024482831109e218a429985008323))) (q (q (ReplayFast.packedGroup 6 0xbe0e0867c804f01c444382bb105a01c444382ab163600344364023856a221200ec6b7008d006e0388956802319144b64003885a13c4314854b0022006c0014011885a13c4314854b0022141c00dca4b143d004619d842d09e2152c0d1819f003600443bd86cf05560aec037401b867610b400084f10c52152c3d087a71312292c3a887c30a020d4c02a8ab10b6a0aec1e9840d11cd004619d842d0c52152c00880550ea21f34325401188a2152c278819f03460aac19d852104660114216803b012a1bdc18480730106056c4e3400985560ad415d80090021006641e81e1107d0046427882f1132225c0ba886c80130dfc08a8432800718a42a58142800318a42a5843f0c961f0c3e287cd1312292c3c68069060a0c540be82b90002093412a82ab00060024008837301320d34030401189e2152c022801d0de6024c2d08563033e00ba004c4f10a9610fc314864b0f862624022801d0de60c5418287cd0f1a1f1452584d309ae12241a68093007616840cf8562800705f42a5843f0c52192c3e6878d0006122425a40038a9610fc314864b0f9e008c15d82b505560004126817d057201a418d8315062e0c143e6878d0f8a292c35a87c313121c9c278864700221484291833b069a136426b849502ae000c2d085630336084c00c801a8007000c04086f10da2071c004819f01b608742b140118a9610fc314864b02fa01a43e6878d00220d3425c84d68037010403a806c802318a42a5843f0c961f144c68069060a0c54000824d0eae1f3c01182bb056a0aac0be82b90636292c35a87c31382262437f872709e213ec2f380110b42158c0cf801b0256010a008c0030de200ec0c58027048a00440208075109620b441881670bf101d608a837e80db12cc416404181222292011c2fd0001006e0cf8219038e010c0a386f1017602f40208002800305f42a5843f0c52192c3e7873d00d213c43e189890f9a1e3418180010bce148c1a68ae68003152c278843f0c52192c3e1898902fa1f3c39e830300ee0aac15c806906360c5418280450f9a1e343e2898d0e1200040cd84ff033e071c37986f90036008c00e806d0dd20284112834f010a1634290402385760ad4323807905c2025c03a80230123213c4178149111500062a584f1087e18a432587c3131205f43e7873d06060aac15c8069062a0c1402287c514961c242b185a10002000c3788091031e0884036809e8133026426c40a189ba0f2404cc47309ad025e21f864b0f86262437f82ab012b0cec2908233008a00ec02186f707da020c209815b02fd01a60be806880ef08d4213406989e2152c21f86290c961f14525850100d216d42d085070436067c0d187c3131201143e6878d0f9e1cf418182ab00ee1bc400080910a46027c340817a812308c40e340778a9610fc314864b0f8a292c278850100d216d42d0800300031224000407590d6123c08a88a48047008c58d81151059008e5e2802280df00ec47386bb0ded01a62d985970a9610fc314864b0f9a1d443e28a4b0f9e1cf42788307060a238428383530352086c4388001090a133c02f830305c6229a000c43f0a9618a432587cd0f1a137427887c313121f1452587cf0d6a1cf40be84d909a60004182828b0a0e086c3408302800316d42d084f10a9601143148061069a141c0d5821f029a053c23b80b90001018627880450bce148411988d280bb0484053812280b709cc17586610592120c086404f83720282020c58b09d100f60738180807714842928233038d00d64ed81c2802f128c200400d807a0424008803d001a0454205805b01ca013c02e80ff0226010409c80050076191c03088810a6604042788039038600d41328885002e16a41b083110a0227ec3d8809a806b02cc01a807703da0dec263406183ae076a01dc03d02020454205813900720104027805b01ca037c3c181cb07de220400681f90076092c1328875110a10b404c8ab0808304e40068115007a2204027805b01ca037c3c1805d01fe025c0028069008222240e081cb03860a742008311140214bc0cd819503de12fc12489fb1496172c3d887c5016e015c04a405d809e016c07280df0f06072c00681c3007a220408a819d024a0a8409c8183021e04d431f8097033207e444387470336010416c888902ee06f444282570169013e02d80e501be1e0c0c5803d110221c408a828f03b2013c0338875027213c429a833b000a0404216805702ba1f0c3e684bb13121d442f3852106aa175c2ea8315038e1be4042405b801a070c02e806100b6025c07f81830241016e02e8005022a019c43a803d1102003402d80af1111016e02d80670386070409f8173081206bc19a82d9074619f202ec00d038600f4440811502c2049c0c28097000a01a402088890382100a020c00503b202bc43a8579027605ac442403d801a010402d802b10f6070c07280cd024e00f40e4818500e9010627d804101f603fc02e8885038a024202ec04101de001408a802b10f604b443a8139085a0cec0b787c31562184c30a8b1101e5010600284fb001a0454205810903b204e401c8041005621ec0c6842d067605bc3e18ab10c22184c5f280f3027e1e8c3c187e91505010602e84fb001a22140e2806f0f0601040e180df01960484201811d0306078c09e405d801a06740e18040801b0454205800d01f6) (ReplayFast.packedGroup 6 0xa424a80150caa00fc3328629002605d41f1800311d5005e00a853309e216cc01c841d1675004e033857901ce00f400b846302c2012407a8025031207d40fc808b07ba0194063801302950036006801a8047191c00a85450059005602380050152000431382ab0052011444e800b022a107401a4003883a276a000c005004e02a4002804b00520aac15d801500120b5c073800108c600f403380170806048c0b08395111622740e086730cea18a4043818901fa00bc44c895f00450006054800500520aec00483e301520014014801505ae000c0e0817d090a0aec004841d089a013c08a84b709a61e1c09c89c1006200045d14003800a00a405482bb0012039c085840708060c440e1804f022a12dc09c80310006046c5d1404f800a0aac32381931116226444e8b2700ad005652389bb002a123407b404b800a00a4002822d0152191c24786630096013c08a81c3011223da027c647091e118c025c663001600a201bc067007a00dc0d34047804e0012022c2bb1085010e15d8008808300a4002403f8c52056201dc627016100e631380c2806f0504078402f84ca018a016c0110a9900ae0158006804f0ad40134007800e0012014c2b9001d008601980088037006c43640198622066c068400f800a003c32387550562023401086110c2e189c315862910d62174431806b01ce070c2268851003e217c07d8137025212dc56d82e30031008632387550052003c3238755011a217c015885d08c6070c0448856801f191c1588755011a008400780dd01f60174015828910ba2a040dd402988160dfa010c0210c8e1d54158808d0c8a217c015885d01ce1014201801f05120c44431819b0c5214cc27884bf0052292c43587c503be0702011c4290365008632381390ea9007e23d8288803b0fbc054401995361fba00bc46300150056073803302cd004e00e81f880230064028801111e601c44a58021110a118c00b401180422214008894d00e2252c1a580131242039c1f18289115210740cd893f088a023c54a80c080270d2c0108885002225340098071129607641f7849b003e24fc00a81b5121d007e21c854b062e1dac07c401780160552009c0711296008c038894b0026211c008894d0c4e0aac450802b1242039c00588a9083a007a008c01705ae0042010c071056a252a00fc0c3127d005e00b807112960084028815500e2252c49f801f00e2252c15a88850016118c479800102710086028807112960ad444281b50512039c00f401780e2252c15a8885002e004400fc2bb108d00463e08010802f014400b80198026211a00bc07112960ad444281c301ce100c0e082da802701c415d894a8023291c513801e80130014046800901b220b4069802080130024009884b00220184421806f00aa012a008c0111096004e00286270012008415a808d055620b441780131086030c09c40138fe220cc0da88a901d2059c05f81cb106e04e43228441107e15b403f88468023010c01081c10022210c00c8847000a00b4308802f0b2e16f42e1801304ae013c41b854f00d2199455982e3002d00be01686170c2200840e080111086006442380050fe220cc02f883105c6095c15c804110561fbc3f581b50e7a1cbc38581070606029416482c70ba214e40b88133040a07fc2f88acd071e024a016c021038200444218019108e0024002802d00be20c433082e30572028c01b402d805a00840e08011108600644238009000a165c12b8969106e153c32587cb0e1617b42e880ea805b00840e08011108600644238665001200140dc88370a9e192c3e189c101d62b5c00bc017106100660de8af080230044075401785ae09e4002864700420234070806c8023001431480090a66192c3e5870b0022026c42340118012001431485330c961f1452587cf0e7a1f0c4e089890dfe1c9c278802103820fbc41981bd01c6165c2dd85c10ac61404009802d033e0c4415a81a3002e20b40dc8019019e20dc418807b05c6016c0528094801300bc0108005001200440e04009800a0024008c96d055619144174009807600bc008884701d6107401081bd15e200e400481d3023207ac0c381d100a5002601d81d900420fbc0028837085a002201cc41d03ce06440e680ac805f0014046884b0022211c0758021000a00e44218073105e00fc017404381da001201fc32b008500e62d9800501d614cc27886270caa004442386690fb60aac4fd882f0a020c44017c645083a1fec01c896d00f9004607585d1000a0044425862701a9004607585df0042004441882e314221fac38580c5108601bc023401181d60014022884300e620bc01f8011005d00fe16b803f105900be03a80eb000a01cc417802104ae00bc2cb853915660b7c16782d114e6065c06440458bbe0014010806f00e620bc0e0841d008901d633088310caa212c002864700420ad4046806d026220b2039c2ab000901be423806f1096001431389e701d501be002864703e20084037867b0ab2035a037c847000a03b40be800505ae20c412b867100d304e43704061800a18a4155882f00c2192c299813880c3001415a882d05ae20c417182ab105e1f0c4e08a190865015600281e901d9012e025882a808f070420e8021000a0aac417804592d2010e32287fa806f00dc4154041807606d408388df03d2211a01dc08d0009)) (q (ReplayFast.packedGroup 3 0xd2c003801b001a0012000c0050086011c02080070002195400286470006005405483ef0386039c009800b024e10140d38311147600243ed815313f603440cd81050325003615a800c800f00140218015000616a400080050bbe008c32a812f000e011c0738a3b00761f6c20e89fb080a006414440098caa000c00a8a3b0fb627ec31785a90ba213c4298866f13962c3428081ab04b20162001c00300220102001c033000a00240148003008e005c00e80070037070c1f14017808e005c00180370151005e0028001008e007400380e7002d004e073809c8007001400180110051000e0028047003a000400382bb0012) (ReplayFast.packedGroup 1 0x1580050572008402380e7001e0084001801f0001000e0268001800a010400080430152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h63 h64 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3907,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u22 Z1028 22),(R (R Z2164 u105 105) u122 122),Z2901⟩,⟨⟨(R u7 Z315 7),Z4028,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1313 u30 30),(R u101 Z2317 101),(R u63 Z3231 63)⟩,⟨⟨Z526,Z4118,Z526,Z526⟩,(R u32 (R u28 Z1623 28) 32),Z2562,Z3527⟩,⟨(R u32 Z778 32),(R u101 Z1896 101),Z2698,Z3733⟩⟩,⟨⟨⟨Z35,Z3930,Z35,Z35⟩,(R (R u22 Z1097 22) u30 30),Z2225,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z343 7),Z4046,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1388 u89 89) u92 92),Z2358,Z3320⟩,⟨⟨(R Z595 u92 92),Z4136,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1732,(R Z2615 u59 59),Z3582⟩,⟨(R u22 Z875 22),(R u101 Z1936 101),(R u22 Z2760 22),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1167 71),Z2241,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u1 Z401 1),Z4079,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1447,Z2412,Z3384⟩,⟨⟨(R u14 Z656 14),Z4155,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1791,Z2656,Z3632⟩,⟨Z924,Z2024,Z2793,Z3854⟩⟩,⟨⟨⟨Z184,Z3992,Z184,Z184⟩,(R u32 Z1202 32),Z2263,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z476,Z4099,Z476,Z476⟩,(R u32 Z1556 32),Z2477,Z3443⟩,⟨(R u71 Z736 71),Z1866,Z2680,Z3689⟩,⟨Z997,Z2059,Z2862,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3916,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1060,(R Z2169 u122 122),Z2908⟩,⟨⟨(R u71 Z320 71),Z4032,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u14 Z2333 14),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u37 (R u1 Z1677 1) 37),Z2566,Z3534⟩,⟨(R (R Z808 u78 78) u96 96),(R u101 (R Z1904 u69 69) 101),(R u37 Z2712 37),Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3936,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,Z2229,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z366 71),Z4052,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 (R u28 Z1400 28) 32),Z2369,Z3327⟩,⟨⟨Z599,Z4141,Z599,Z599⟩,Z1750,(R Z2620 u59 59),Z3591⟩,⟨(R u22 Z882 22),Z1958,(R u22 Z2766 22),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3957,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1177,Z2251,(R u28 Z3072 28)⟩,⟨⟨(R u65 Z424 65),Z4086,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1470 u30 30),Z2435,Z3390⟩,⟨⟨(R u14 Z674 14),Z4160,(R u14 Z674 14),(R u14 Z674 14)⟩,Z1817,Z2660,Z3651⟩,⟨Z944,Z2029,(R Z2804 u86 86),Z3861⟩⟩,⟨⟨⟨Z189,Z3996,Z189,Z189⟩,(R (R Z1232 u86 86) u96 96),Z2267,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z486,Z4105,Z486,Z486⟩,(R u63 (R u32 Z1563 32) 63),Z2484,Z3455⟩,⟨(R u71 Z745 71),Z1870,Z2684,Z3707⟩,⟨Z1003,(R u57 Z2074 57),Z2875,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1074 u69 69) u86 86),(R Z2193 u59 59),(R u57 Z2915 57)⟩,⟨⟨(R u71 Z330 71),Z4038,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1343 28),(R u14 Z2342 14),Z3304⟩,⟨⟨Z568,Z4126,Z568,Z568⟩,Z1712,Z2586,Z3566⟩,⟨(R u1 Z828 1),(R u37 Z1909 37),(R u101 Z2729 101),Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1146 7),Z2233,(R u57 Z2952 57)⟩,⟨⟨(R u71 Z370 71),Z4056,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 (R u28 Z1405 28) 32),Z2383,Z3335⟩,⟨⟨(R u14 Z606 14),Z4145,(R u14 Z606 14),(R u14 Z606 14)⟩,Z1758,Z2648,Z3613⟩,⟨Z899,(R u37 (R u7 Z1974 7) 37),Z2770,Z3828⟩⟩,⟨⟨⟨Z152,Z3983,Z152,Z152⟩,(R u32 Z1191 32),Z2255,(R u123 Z3086 123)⟩,⟨⟨Z450,Z4091,Z450,Z450⟩,(R (R Z1496 u89 89) u125 125),(R Z2456 u64 64),Z3415⟩,⟨Z705,Z1830,Z2665,Z3656⟩,⟨Z950,Z2034,(R u63 Z2811 63),Z3866⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4020,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u57 Z1245 57),Z2271,Z3199⟩,⟨⟨Z500,Z4109,Z500,Z500⟩,Z1590,(R u57 Z2490 57),Z3500⟩,⟨(R u32 (R u14 Z761 14) 32),(R u37 Z1880 37),Z2688,Z3713⟩,⟨Z1012,Z2138,(R Z2884 u64 64),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1088 22),(R u123 Z2216 123),(R u57 Z2923 57)⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,(R Z1367 u59 59),(R u14 Z2347 14),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z585,Z4132,Z585,Z585⟩,Z1727,(R (R Z2592 u113 113) u122 122),Z3574⟩,⟨(R (R Z859 u89 89) u113 113),Z1931,Z2754,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3949,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1158 71),Z2237,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z392 1),Z4060,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 (R u28 Z1412 28) 32),(R u63 Z2392 63),Z3351⟩,⟨⟨Z641,Z4150,Z641,Z641⟩,Z1765,Z2652,Z3617⟩,⟨Z910,(R u101 (R u71 Z2000 71) 101),Z2780,Z3833⟩⟩,⟨⟨⟨Z162,Z3988,Z162,Z162⟩,(R u22 Z1198 22),Z2259,(R u57 Z3111 57)⟩,⟨⟨Z460,Z4095,Z460,Z460⟩,(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z2461 u64 64),Z3425⟩,⟨(R u7 Z722 7),Z1859,Z2675,Z3665⟩,⟨Z970,Z2054,Z2836,Z3875⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4024,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1288,(R u37 Z2294 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z520,Z4114,Z520,Z520⟩,(R (R Z1603 u96 96) u127 127),(R u57 Z2503 57),Z3506⟩,⟨(R u32 (R u14 Z772 14) 32),(R u101 Z1890 101),Z2692,Z3719⟩,⟨(R Z1021 u92 92),Z2142,Z2896,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3908,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u22 Z1030 22),(R (R Z2166 u105 105) u122 122),Z2905⟩,⟨⟨(R u7 Z316 7),Z4029,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1331,(R (R Z2325 u105 105) u125 125),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z529,Z4119,Z529,Z529⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2563,Z3528⟩,⟨Z791,(R u101 Z1898 101),Z2700,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3932,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u22 Z1098 22) u30 30),Z2226,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z344 7),Z4047,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u32 (R u28 Z1395 28) 32),Z2361,Z3321⟩,⟨⟨(R Z596 u92 92),Z4137,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1734,(R Z2616 u59 59),Z3585⟩,⟨(R u22 Z877 22),(R u101 Z1937 101),(R u22 Z2762 22),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3954,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1169 71),Z2242,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u1 Z404 1),Z4080,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1461,(R Z2429 u127 127),Z3385⟩,⟨⟨(R u14 Z659 14),Z4156,(R u14 Z659 14),(R u14 Z659 14)⟩,Z1799,Z2657,Z3635⟩,⟨Z932,Z2025,Z2796,Z3858⟩⟩,⟨⟨⟨Z185,Z3993,Z185,Z185⟩,Z1215,Z2264,(R u57 Z3124 57)⟩,⟨⟨Z480,Z4100,Z480,Z480⟩,(R u63 (R u32 Z1557 32) 63),Z2481,Z3451⟩,⟨(R u71 Z739 71),Z1867,Z2681,Z3690⟩,⟨Z999,Z2061,Z2863,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1067,Z2170,Z2909⟩,⟨⟨(R u71 Z321 71),Z4034,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1339 u89 89) u122 122),(R u14 Z2336 14),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,(R u37 (R u1 Z1678 1) 37),Z2567,Z3543⟩,⟨Z811,(R u37 Z1906 37),(R u37 Z2714 37),Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3940,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1132 7),Z2230,(R u57 Z2949 57)⟩,⟨⟨(R u71 Z367 71),Z4053,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u32 (R u28 Z1401 28) 32),Z2372,Z3328⟩,⟨⟨(R u14 Z600 14),Z4142,(R u14 Z600 14),(R u14 Z600 14)⟩,Z1752,Z2639,Z3593⟩,⟨(R u22 Z883 22),(R u37 (R u7 Z1962 7) 37),Z2767,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2252,(R (R Z3073 u59 59) u64 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4087,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1471 u30 30),Z2440,Z3393⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4162,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z1818,Z2661,Z3652⟩,⟨Z945,Z2030,Z2806,Z3862⟩⟩,⟨⟨⟨Z190,Z3997,Z190,Z190⟩,(R u57 Z1239 57),Z2268,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z488 u78 78),Z4106,(R Z488 u78 78),(R Z488 u78 78)⟩,(R u63 Z1566 63),Z2485,Z3456⟩,⟨(R u71 Z751 71),(R u37 Z1873 37),Z2685,Z3708⟩,⟨Z1006,(R u57 Z2076 57),(R Z2880 u64 64),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u22 Z1077 22),(R Z2194 u59 59),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z331 71),Z4039,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1344 28),(R u14 Z2344 14),Z3307⟩,⟨⟨Z573,Z4127,Z573,Z573⟩,Z1723,(R (R Z2588 u113 113) u122 122),Z3568⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R u101 Z2736 101),Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),Z2234,(R u57 Z2953 57)⟩,⟨⟨Z386,Z4057,Z386,Z386⟩,(R u32 (R u28 Z1406 28) 32),(R u63 Z2385 63),Z3337⟩,⟨⟨(R u14 Z609 14),Z4147,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1760,Z2649,Z3614⟩,⟨Z904,(R u101 (R u71 Z1988 71) 101),(R u22 Z2771 22),Z3829⟩⟩,⟨⟨⟨Z153,Z3985,Z153,Z153⟩,(R u32 (R u22 Z1193 22) 32),Z2256,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u14 Z453 14),Z4092,(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R Z1498 u89 89) u125 125),(R Z2458 u64 64),Z3420⟩,⟨(R u7 Z713 7),Z1839,Z2666,Z3658⟩,⟨Z952,Z2035,(R u63 Z2815 63),Z3868⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4021,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3200⟩,⟨⟨Z503,Z4110,Z503,Z503⟩,Z1591,(R u57 Z2493 57),Z3501⟩,⟨(R u32 Z768 32),(R u37 Z1885 37),Z2689,Z3715⟩,⟨(R Z1017 u92 92),Z2139,(R Z2885 u64 64),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z1089 22),(R Z2218 u105 105),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z339 7),Z4043,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1384,(R u14 Z2348 14),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z587,Z4133,Z587,Z587⟩,Z1728,(R Z2593 u122 122),Z3578⟩,⟨Z864,(R u101 Z1932 101),Z2755,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3950,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),Z2238,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u1 Z395 1),Z4061,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u32 (R u28 Z1413 28) 32),(R u63 Z2394 63),Z3357⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4151,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1773,Z2653,Z3618⟩,⟨(R Z913 u86 86),Z2011,Z2781,Z3835⟩⟩,⟨⟨⟨Z181,Z3989,Z181,Z181⟩,(R u32 Z1199 32),Z2260,(R u57 Z3112 57)⟩,⟨⟨Z464,Z4096,Z464,Z464⟩,(R (R (R Z1550 u78 78) u86 86) u96 96),Z2467,Z3427⟩,⟨(R u7 Z723 7),Z1861,Z2677,Z3668⟩,⟨(R u28 Z972 28),Z2055,Z2839,Z3876⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4025,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u28 Z1290 28),Z2299,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z522,Z4115,Z522,Z522⟩,(R (R Z1604 u96 96) u127 127),Z2541,Z3508⟩,⟨(R u14 Z773 14),(R u101 Z1891 101),Z2693,Z3721⟩,⟨(R Z1022 u92 92),Z2143,Z2898,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3914,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u22 Z1032 22),(R (R Z2167 u105 105) u122 122),Z2906⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4030,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2329,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,(R u37 (R u1 Z1666 1) 37),Z2564,Z3530⟩,⟨Z802,(R u101 Z1899 101),(R u37 Z2703 37),Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3933,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u22 Z1100 22) u30 30),Z2227,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z360,Z4048,Z360,Z360⟩,(R u28 Z1397 28),Z2366,Z3322⟩,⟨⟨(R Z597 u92 92),Z4138,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1735,(R Z2618 u59 59),Z3586⟩,⟨Z879,(R u101 Z1939 101),Z2764,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),Z2243,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1468 u30 30),(R Z2432 u127 127),Z3386⟩,⟨⟨(R u14 Z665 14),Z4158,(R u14 Z665 14),(R u14 Z665 14)⟩,Z1813,Z2658,Z3645⟩,⟨Z935,Z2026,(R Z2802 u86 86),Z3859⟩⟩,⟨⟨⟨Z186,Z3994,Z186,Z186⟩,Z1227,Z2265,Z3158⟩,⟨⟨Z481,Z4103,Z481,Z481⟩,(R u63 (R u32 Z1560 32) 63),Z2482,Z3452⟩,⟨(R u71 Z740 71),Z1868,Z2682,Z3691⟩,⟨Z1000,(R u57 Z2067 57),Z2865,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1072 u69 69) u86 86),Z2179,Z2910⟩,⟨⟨(R u71 Z322 71),Z4036,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1340 u92 92) u122 122),(R u14 Z2339 14),Z3301⟩,⟨⟨(R u28 Z549 28),Z4124,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u101 (R u65 Z1692 65) 101),Z2579,Z3563⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R u37 Z2716 37),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3942,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),Z2231,(R u57 Z2950 57)⟩,⟨⟨(R u71 Z368 71),Z4054,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1403 28),(R Z2379 u78 78),Z3331⟩,⟨⟨(R u14 Z602 14),Z4143,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1753,(R Z2643 u113 113),Z3595⟩,⟨Z892,(R u37 (R u7 Z1971 7) 37),(R u22 Z2768 22),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3981,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 (R u22 Z1184 22) 32),Z2253,(R u123 Z3083 123)⟩,⟨⟨Z440,Z4088,Z440,Z440⟩,Z1475,Z2442,Z3394⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4163,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z1819,Z2662,Z3653⟩,⟨Z947,Z2031,Z2807,Z3863⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4017,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u57 Z1242 57),Z2269,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z491 u78 78),Z4107,(R Z491 u78 78),(R Z491 u78 78)⟩,(R u63 Z1568 63),Z2486,Z3458⟩,⟨Z754,(R u37 Z1876 37),Z2686,Z3710⟩,⟨Z1008,(R u57 Z2080 57),(R Z2881 u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z1080 22),(R Z2195 u59 59),(R u57 Z2917 57)⟩,⟨⟨(R u71 Z332 71),Z4040,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1347 28),(R u14 Z2345 14),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z574,Z4128,Z574,Z574⟩,Z1724,(R (R Z2589 u113 113) u122 122),Z3570⟩,⟨(R u65 Z843 65),(R u37 Z1911 37),(R (R Z2748 u113 113) u125 125),Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1149 7),Z2235,(R u57 Z2954 57)⟩,⟨⟨Z387,Z4058,Z387,Z387⟩,(R u32 (R u28 Z1407 28) 32),Z2386,Z3339⟩,⟨⟨(R Z625 u5 5),Z4148,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1761,Z2650,Z3615⟩,⟨Z905,(R u101 (R u71 Z1997 71) 101),(R u22 Z2772 22),Z3830⟩⟩,⟨⟨⟨Z154,Z3986,Z154,Z154⟩,(R u32 (R u22 Z1196 22) 32),Z2257,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u14 Z458 14),Z4093,(R u14 Z458 14),(R u14 Z458 14)⟩,(R (R Z1499 u89 89) u125 125),(R Z2459 u64 64),Z3422⟩,⟨(R u7 Z714 7),Z1842,Z2667,Z3661⟩,⟨Z954,Z2036,(R u63 Z2817 63),Z3873⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z4022,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,(R u57 Z1253 57),(R u37 Z2285 37),Z3204⟩,⟨⟨Z514,Z4111,Z514,Z514⟩,(R (R Z1601 u96 96) u127 127),(R u57 Z2497 57),Z3503⟩,⟨(R u32 (R u14 Z770 14) 32),(R u37 (R Z1888 u5 5) 37),Z2690,Z3716⟩,⟨(R Z1018 u92 92),Z2140,Z2888,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u22 Z1092 22),Z2223,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z340 7),Z4044,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u123 Z1386 123),(R u14 Z2349 14),Z3318⟩,⟨⟨Z590,Z4134,Z590,Z590⟩,Z1729,Z2594,Z3579⟩,⟨(R u22 Z869 22),(R u101 Z1933 101),(R u22 Z2757 22),Z3783⟩⟩,⟨⟨⟨Z87,Z3951,Z87,Z87⟩,(R u71 Z1163 71),Z2239,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u1 Z396 1),Z4062,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u28 Z1414 28),(R u63 Z2401 63),Z3359⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4153,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1787,Z2654,Z3619⟩,⟨(R Z915 u86 86),Z2022,Z2784,Z3837⟩⟩,⟨⟨⟨Z182,Z3990,Z182,Z182⟩,(R u32 Z1200 32),Z2261,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z469,Z4097,Z469,Z469⟩,(R (R (R Z1552 u78 78) u86 86) u96 96),Z2472,Z3430⟩,⟨Z728,Z1862,Z2678,Z3670⟩,⟨(R u28 Z978 28),Z2056,(R Z2858 u127 127),Z3877⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4026,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u28 Z1291 28),(R u101 Z2304 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z523,Z4116,Z523,Z523⟩,(R u32 (R u28 Z1611 28) 32),Z2557,Z3515⟩,⟨(R u32 (R u14 Z774 14) 32),(R u101 Z1892 101),Z2694,Z3722⟩,⟨Z1023,Z2156,Z2899,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3915,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1049 u5 5),(R (R Z2168 u105 105) u122 122),Z2907⟩,⟨⟨(R u71 Z319 71),Z4031,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2330,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,(R u37 (R u1 Z1672 1) 37),Z2565,Z3531⟩,⟨(R (R Z805 u78 78) u96 96),(R u101 Z1901 101),(R u37 Z2710 37),Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3934,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u22 Z1102 22) u30 30),Z2228,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z365 71),Z4051,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u32 (R u28 Z1399 28) 32),Z2367,Z3324⟩,⟨⟨(R Z598 u92 92),Z4140,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1749,(R Z2619 u59 59),Z3589⟩,⟨(R u22 Z881 22),(R u101 Z1940 101),Z2765,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3956,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),Z2250,Z3052⟩,⟨⟨(R u65 Z418 65),Z4085,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1469 u30 30),(R Z2434 u127 127),Z3388⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4159,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,Z1814,Z2659,Z3647⟩,⟨Z938,Z2028,(R Z2803 u86 86),Z3860⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,(R (R Z1229 u86 86) u96 96),Z2266,(R Z3179 u64 64)⟩,⟨⟨Z482,Z4104,Z482,Z482⟩,(R u63 (R u32 Z1562 32) 63),Z2483,Z3454⟩,⟨(R u71 Z742 71),Z1869,Z2683,Z3696⟩,⟨Z1002,(R u57 Z2070 57),Z2869,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1073 u69 69) u86 86),(R Z2191 u59 59),Z2911⟩,⟨⟨(R u71 Z327 71),Z4037,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1341,Z2341,Z3302⟩,⟨⟨(R u28 Z554 28),Z4125,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u101 (R u65 Z1698 65) 101),Z2580,Z3564⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),Z2722,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1139 7),Z2232,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z369 71),Z4055,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1404 28),Z2382,Z3333⟩,⟨⟨(R u14 Z605 14),Z4144,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1754,Z2647,Z3596⟩,⟨Z894,(R u37 (R u7 Z1973 7) 37),(R u22 Z2769 22),Z3827⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,(R u22 Z1186 22),Z2254,(R u123 Z3084 123)⟩,⟨⟨(R u14 Z447 14),Z4090,(R u14 Z447 14),(R u14 Z447 14)⟩,(R (R Z1495 u89 89) u125 125),Z2450,Z3397⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4165,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,Z1822,Z2664,Z3654⟩,⟨Z948,Z2033,(R u63 Z2808 63),Z3864⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4018,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u57 Z1244 57),Z2270,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z493,Z4108,Z493,Z493⟩,(R u63 Z1569 63),Z2487,Z3467⟩,⟨Z758,(R u37 Z1879 37),Z2687,Z3712⟩,⟨Z1009,Z2117,(R Z2883 u64 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1083 22),(R Z2196 u59 59),(R u57 Z2918 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4041,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1349 28),Z2346,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z576,Z4129,Z576,Z576⟩,Z1726,(R (R Z2591 u113 113) u122 122),Z3572⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z2753,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3948,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1151,Z2236,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z389 1),Z4059,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 (R u28 Z1411 28) 32),(R u63 Z2388 63),Z3341⟩,⟨⟨Z637,Z4149,Z637,Z637⟩,Z1763,Z2651,Z3616⟩,⟨Z906,(R u101 (R u71 Z1999 71) 101),(R u22 Z2773 22),Z3831⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,(R u32 (R u22 Z1197 22) 32),Z2258,(R u57 Z3110 57)⟩,⟨⟨(R u14 Z459 14),Z4094,(R u14 Z459 14),(R u14 Z459 14)⟩,Z1533,(R Z2460 u64 64),Z3424⟩,⟨(R u7 Z720 7),Z1843,Z2674,Z3663⟩,⟨Z969,Z2051,(R u63 Z2824 63),Z3874⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4023,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R u57 Z1254 57),(R u37 Z2291 37),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z515,Z4112,Z515,Z515⟩,(R (R Z1602 u96 96) u127 127),(R u57 Z2499 57),Z3505⟩,⟨(R u14 Z771 14),(R u101 Z1889 101),Z2691,Z3718⟩,⟨(R Z1020 u92 92),Z2141,Z2894,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3929,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z1095 22),Z2224,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z341 7),Z4045,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u123 Z1387 123),Z2356,Z3319⟩,⟨⟨(R Z593 u92 92),Z4135,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1730,Z2595,Z3581⟩,⟨(R u22 Z871 22),(R u101 Z1934 101),Z2758,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1165 71),Z2240,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u1 Z398 1),Z4063,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1418 28),Z2404,Z3382⟩,⟨⟨(R u14 Z653 14),Z4154,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1788,Z2655,Z3620⟩,⟨Z917,Z2023,Z2790,Z3840⟩⟩,⟨⟨⟨Z183,Z3991,Z183,Z183⟩,Z1201,Z2262,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z470,Z4098,Z470,Z470⟩,Z1553,Z2476,Z3432⟩,⟨(R u71 Z733 71),Z1865,Z2679,Z3677⟩,⟨Z993,Z2057,Z2859,Z3878⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4027,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u28 Z1302 28),(R u101 Z2311 101),(R u63 Z3225 63)⟩,⟨⟨Z525,Z4117,Z525,Z525⟩,(R u32 (R u28 Z1612 28) 32),Z2560,Z3519⟩,⟨(R u32 Z777 32),(R u101 Z1895 101),Z2695,Z3724⟩,⟨(R u22 Z1025 22),Z2158,Z2900,Z3906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
