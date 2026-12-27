import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1647815 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3277149) (lf 141839281831940) (lf 141839281831940)) (lf 15235063971) (lf 1581121) (lf 16040943787)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (lf 8707709974640019669132) (lf 15906480325) (lf 16577650871)) (node (lf 118209782145171) (lf 1098981675319574676) (lf 53332287332377) (lf 70926889394241)) (node (lf 2214846491) (lf 106115557187765) (lf 53332690001951) (lf 3391779))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 106115691421873) (lf 1135037413930401964)) (node (node (lf 46732801122323) (lf 117659287601196) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 5704933395) (lf 8255135803)) (node (lf 84628054252200188107194376) (lf 100617327796375) (lf 6376087579) (lf 3260675)) (node (lf 12819095707) (lf 103915996946589) (lf 1144037465621446814) (lf 3424565))) (node (node (node (lf 24740152582149) (lf 3424627) (lf 24740152582149) (lf 24740152582149)) (lf 1450149) (lf 14228750533) (lf 2023669)) (node (node (lf 117108525670547) (lf 116560447045686) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 12544200349672429617172) (lf 14020102025498287898684)) (node (lf 32437539397651) (lf 94905178124558541550665754) (lf 53332555767885) (lf 3211535)) (node (lf 53328528744465) (lf 69823350956079) (lf 141302345474265) (lf 3350935))) (node (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 26941055082509) (lf 1925339) (lf 2007221)) (node (node (lf 47830433718291) (lf 123159530176596) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 122610110882003) (lf 115457138711704186097745982)) (node (lf 85837127663781805736280084) (lf 33539064504365) (lf 139103322218709) (lf 3424537)) (node (lf 123708011454621) (lf 140200686117047) (lf 7449665575) (lf 3457357)))) (node (node (node (node (lf 10872832132) (lf 3342687) (lf 10872832132) (lf 10872832132)) (lf 1351717) (lf 70922862583869) (lf 8389501035)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 15906480269) (lf 2007257)) (node (lf 963870386419851410) (lf 1499191) (lf 119311441764505) (lf 17249067233)) (node (lf 2080595991) (lf 103916399665325) (lf 69825364418591) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (lf 30239724199971) (lf 1153027620231151776) (lf 69826438324271)) (node (node (lf 29138736029701) (lf 139649520484396) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715651750) (lf 14698586323) (lf 16980598971)) (node (lf 88520954929289) (lf 1107989974220161190) (lf 16846135515) (lf 3449251)) (node (lf 14966841503) (lf 7084401006900703232156) (lf 53332690051105) (lf 3359031))) (node (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (lf 32438613270563) (lf 4765294601) (lf 2007219)) (node (node (lf 117108525703317) (lf 138550679928886) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 9003002018649834406036) (lf 9445872513900345000124)) (node (lf 87421711769747) (lf 138001528610987) (lf 53332555702301) (lf 3326223)) (node (lf 87046201075363972919820304) (lf 69823216705591) (lf 8302034753247350751392) (lf 3506497))) (node (node (node (lf 3288473613) (lf 3539327) (lf 3288473613) (lf 3288473613)) (lf 90673421238059478307651620) (lf 6241787981) (lf 2023543)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 31339638579237) (lf 9076798002144061571222) (lf 141304358985919)) (node (lf 121506840682651) (lf 68723570860077) (lf 139103053717709) (lf 3195163)) (node (lf 123708011454609) (lf 105015911309471) (lf 1612353545167224870) (lf 3424597)))) (node (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (lf 29140078338053) (lf 70922862583841) (lf 8389500973)) (node (node (lf 14161207443) (lf 1277980) (lf 14161207443) (lf 14161207443)) (lf 7449468971) (lf 6510223377) (lf 8523849851)) (node (lf 31338296188951) (lf 34638307680279) (lf 15101272277) (lf 17249050817)) (node (lf 6375596055) (lf 139100906021037) (lf 123710025195735) (lf 3457325))) (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (lf 11745419427) (lf 5704884293) (lf 16040935598)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 1369121227842879504) (lf 14698569875) (lf 16846250171)) (node (lf 720660063086346376) (lf 35737953558581) (lf 14698569883) (lf 3547567)) (node (lf 35736342749209) (lf 1564735) (lf 106390194929471084095537184) (lf 3506487))) (node (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 1477229061658427460) (lf 2023603)) (node (node (lf 99516339626117) (lf 138550948364346) (lf 99516339626117) (lf 99516339626117)) (lf 3959840803) (lf 1761367) (lf 2089087)) (node (lf 102815008776339) (lf 9224227824150619963546) (lf 68725718491165) (lf 3195157)) (node (lf 106113677910169) (lf 69823216672799) (lf 9445746396616225063072) (lf 3408201))) (node (node (node (lf 3288604689) (lf 100065759117336) (lf 3288604689) (lf 3288604689)) (lf 130304007577771) (lf 5167947789) (lf 974935)) (node (node (lf 10256777044239291965458) (lf 1835104) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 33538661720085) (lf 1777753) (lf 9445881521099733975230)) (node (lf 121508719730837) (lf 68723839311925) (lf 9298167940976811344076) (lf 3391773)) (node (lf 1335331) (lf 140200551833775) (lf 7449960491) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (lf 11611185315) (lf 96718788228421268288241696) (lf 139104127393965)) (node (node (lf 15944596496403) (lf 100067101294636) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 14027423888) (lf 8523833451)) (node (lf 84628054144109948558278664) (lf 93696104730989123407855638) (lf 1794139) (lf 3162371)) (node (lf 10805829783) (lf 139101174472885) (lf 140202833862815) (lf 3244337))) (node (node (node (lf 9731907717) (lf 3309935) (lf 9731907717) (lf 9731907717)) (lf 11208532105) (lf 5704884293) (lf 1007699)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 12953460909) (lf 12544200349672429731908) (lf 14020102025499227553884)) (node (lf 972865490711117960) (lf 1405154423445291032) (lf 68725987057755) (lf 3178765)) (node (lf 35736342732817) (lf 69823350956091) (lf 141302345490653) (lf 3391803))) (node (node (node (lf 385055) (lf 3506557) (lf 385055) (lf 385055)) (lf 129205167022243) (lf 876635) (lf 1728691)) (node (node (lf 7822122132367603810436) (lf 1572928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170915) (lf 103367511432038939215151126) (lf 69827243663455)) (node (lf 981886983952621714) (lf 35738222026805) (lf 139103322218715) (lf 3277079)) (node (lf 106113677893785) (lf 106115691405471) (lf 23891640356) (lf 3244363))) (node (node (node (lf 10805715081) (lf 123155503644696) (lf 10805715081) (lf 10805715081)) (lf 6936768500368374268044) (lf 14027432133) (lf 2023639)) (node (node (lf 100615985504407) (lf 2080894) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 6510288983) (lf 2105473)) (node (lf 8117414157133615939724) (lf 33538661785629) (lf 53332690034775) (lf 3440927)) (node (lf 10699336765825203077155) (lf 9371810785588751548574) (lf 16846266603) (lf 3490135))))) (node (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 35738356260921) (lf 15772442795)) (node (node (lf 1812111379) (lf 98966515908636) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 13758931085) (lf 2105591)) (node (lf 118209782210711) (lf 1098977826827436180) (lf 5973385241) (lf 17249067261)) (node (lf 2214846487) (lf 106115557187757) (lf 69825498701855) (lf 3522851))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (lf 12148056197) (lf 141300197744817) (lf 138554371571884)) (node (node (lf 15944596496389) (lf 123156845821996) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 6107619411) (lf 17114833147)) (node (lf 88520954929301) (lf 105015642742935) (lf 6107586587) (lf 3285391)) (node (lf 14966579355) (lf 139100905971885) (lf 1144036915530088606) (lf 3473717))) (node (node (node (lf 24740957888517) (lf 3506547) (lf 24740957888517) (lf 24740957888517)) (lf 1351817) (lf 13691822212) (lf 2056437)) (node (node (lf 117110136283283) (lf 117659958689846) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 119311307530389) (lf 141304224522429)) (node (lf 50031738724379) (lf 94905178124558541550600218) (lf 68725987057749) (lf 3244303)) (node (lf 53330676293657) (lf 69823350956063) (lf 123709890961569) (lf 3375425))) (node (node (node (lf 11678236816) (lf 3441023) (lf 11678236816) (lf 11678236816)) (lf 59926672416805) (lf 15705260236) (lf 16980549845)) (node (node (lf 30238650343447) (lf 1736788) (lf 30238650343447) (lf 30238650343447)) (lf 12550824099) (lf 122610110881943) (lf 115457138711701987074490430)) (node (lf 85837127663781805736230924) (lf 33539064504349) (lf 123709890928797) (lf 3473689)) (node (lf 106113677861009) (lf 140200686117039) (lf 196820501119046) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 29140078338083) (lf 35738356228129) (lf 7315742765)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 8707854109071898083468) (lf 2105561)) (node (lf 1253401) (lf 34638441930791) (lf 15101272279) (lf 17249067201)) (node (lf 4228112411) (lf 103916399665309) (lf 12913288357932669026334) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (lf 3691307043) (lf 1153027620231053472) (lf 8523735087)) (node (node (lf 46730922074117) (lf 100067638165556) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 14295916691) (lf 17114816747)) (node (lf 119307817394327) (lf 1107989974220161174) (lf 14832853147) (lf 3482023)) (node (lf 1318945) (lf 9298023808194401697964) (lf 53332690018337) (lf 3408183))) (node (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (lf 58826892337187) (lf 5436399625) (lf 2056439)) (node (node (lf 99516071190661) (lf 139650191573046) (lf 99516071190661) (lf 99516071190661)) (lf 3959873587) (lf 9002984002601856041108) (lf 9445872513899808129212)) (node (lf 102815008792731) (lf 7010609527555859234970) (lf 68725987057693) (lf 3358995)) (node (lf 88521357631641) (lf 69823216705583) (lf 9445746397716005191840) (lf 3522881))) (node (node (node (lf 2214731785) (lf 85772107743256) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307651596) (lf 7315529805) (lf 1040503)) (node (node (lf 47832447049751) (lf 1753174) (lf 47832447049751) (lf 47832447049751)) (lf 31339638579221) (lf 1108004270019068054) (lf 141304358756543)) (node (lf 86322065875085) (lf 68723570860061) (lf 121510330736797) (lf 3244315)) (node (lf 8264866511433774596240) (lf 140200551866551) (lf 1925227) (lf 3473749)))) (node (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (lf 3557138469) (lf 35738222010401) (lf 7315497005)) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 1513262256791060496) (lf 8389615723)) (node (lf 31338296188949) (lf 30239992635415) (lf 14564368537) (lf 141304224555201)) (node (lf 6375858207) (lf 139100906021021) (lf 140202833862875) (lf 3522861))) (node (node (node (lf 1677795333) (lf 3539307) (lf 1677795333) (lf 1677795333)) (lf 12282290339) (lf 630853) (lf 1007735)) (node (node (lf 46732801122309) (lf 117659824472116) (lf 46732801122309) (lf 46732801122309)) (lf 11879702701) (lf 981902380739747986) (lf 16846119099)) (node (lf 972865490711134356) (lf 31339772813337) (lf 9224371956933029675162) (lf 3383707)) (node (lf 53330676293663) (lf 35738356244535) (lf 106390194929471083827036192) (lf 3522871))) (node (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 12101460473105837752328) (lf 2056403)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (lf 3959840787) (lf 48934106587159) (lf 70927023825007)) (node (lf 120409073901723) (lf 9224218816401005428890) (lf 105180088500219139439820828) (lf 3277077)) (node (lf 123705863954585) (lf 96114251522628260181950494) (lf 15772442787) (lf 3457353))) (node (node (node (lf 5436088337) (lf 105563317338136) (lf 5436088337) (lf 5436088337)) (lf 130303739125925) (lf 7315628109) (lf 974903)) (node (node (lf 87421443301523) (lf 138553498501216) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608782372) (lf 53332287348821) (lf 9445881521099197104318)) (node (lf 6936696433977169445004) (lf 35738221912093) (lf 8265136760400524181660) (lf 3440925)) (node (lf 2617548835) (lf 140200551833759) (lf 13355992209000642732074) (lf 3408215)))) (node (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (lf 12148056227) (lf 96718788228421268288176160) (lf 138554371817676)) (node (node (lf 29138736029715) (lf 102266124582956) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 1728595) (lf 8523833435)) (node (lf 84628054252200188107210772) (lf 93696104703966975552176150) (lf 6376104027) (lf 3195139)) (node (lf 12819112095) (lf 106115557073053) (lf 140202699612375) (lf 3309873))) (node (node (node (lf 10268778629) (lf 3482023) (lf 10268778629) (lf 10268778629)) (lf 1368229) (lf 46734412128261) (lf 1007667)) (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 11879686289) (lf 12544200349672429731860) (lf 14020102025499227553852)) (node (lf 1269787) (lf 1531963) (lf 53332555816989) (lf 3195149)) (node (lf 53328528777233) (lf 35738356211759) (lf 123710025179345) (lf 3440955))) (node (node (node (lf 148437157003280) (lf 3539325) (lf 148437157003280) (lf 148437157003280)) (lf 1053937981860438178) (lf 181426532859980) (lf 9224480056518695862450)) (node (node (lf 7822230220957683957892) (lf 138551351017536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170899) (lf 103367511405016791359471638) (lf 115457138711704186634747998)) (node (lf 1286173) (lf 35738222026797) (lf 139103053766869) (lf 3326231)) (node (lf 123705863938201) (lf 140200686117051) (lf 23891312676) (lf 3260747))) (node (node (node (lf 11879587985) (lf 1245208) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488486564) (lf 14832771277) (lf 2023607)) (node (node (lf 118208171548823) (lf 139654889193596) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608667668) (lf 53332287348761) (lf 70927023841377)) (node (lf 8117414155484147122316) (lf 68723570810925) (lf 69825498701915) (lf 3522847)) (node (lf 11208532131) (lf 9371810785588751483038) (lf 15906726059) (lf 3539287))))) (node (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (lf 15235113123) (lf 35738356260913) (lf 9224444023324234498218)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 15906611405) (lf 2023641)) (node (lf 819742003801809042) (lf 9002857884217955877012) (lf 6510288921) (lf 141304359002337)) (node (lf 4228128799) (lf 106115557187741) (lf 69825364451415) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 869299194305052832) (lf 1957999)) (node (node (lf 29139004497941) (lf 1409068) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 5839151123) (lf 16980599019)) (node (lf 84122774184073) (lf 135802505322647) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 12819095703) (lf 139100905971869) (lf 1843297) (lf 3506485))) (node (node (node (lf 9887797112474236461060) (lf 3539315) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 96768164659336) (lf 712775) (lf 2007267)) (node (node (lf 86321931657349) (lf 123157516910646) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 9003002018649834406084) (lf 9445872513900345131228)) (node (lf 10404368998033204142098) (lf 94905178115550791936065562) (lf 53332555767837) (lf 3260687)) (node (lf 53330676293649) (lf 34638576148527) (lf 141302345474209) (lf 3408193))) (node (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 59926672416781) (lf 1679437) (lf 16980549813)) (node (node (lf 47830836387863) (lf 138552693194836) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 1108007568621101266) (lf 115457101795695841518534718)) (node (lf 88521223397525) (lf 68723570860085) (lf 139103322218701) (lf 3490073)) (node (lf 123705863905425) (lf 140200686117023) (lf 196820501119014) (lf 3375445)))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (lf 3020202019) (lf 35738356162593) (lf 68726792478765)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 1712209) (lf 140753999134936)) (node (lf 31337759301653) (lf 34638441930775) (lf 123709622509721) (lf 141304358772929)) (node (lf 6375596059) (lf 139100906021045) (lf 12913288357932668993566) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (lf 3691372583) (lf 1153027620096835744) (lf 1648386740300103726)) (node (node (lf 46732801155093) (lf 102266661453876) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 14698602707) (lf 17114816731)) (node (lf 119307280507017) (lf 1107986125593821334) (lf 14967070931) (lf 3514795)) (node (lf 35736342749213) (lf 9298023808194401632412) (lf 106390194929471084095537232) (lf 3424567))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 58827831877675) (lf 5436383241) (lf 2023651)) (node (node (lf 117108257235077) (lf 117660227125306) (lf 117108257235077) (lf 117108257235077)) (lf 3691405347) (lf 9003002017000365523092) (lf 9335178535360133824700)) (node (lf 102814874558611) (lf 9224227824150620029098) (lf 68725718556749) (lf 3522835)) (node (lf 106113677910173) (lf 69823216705567) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 3288473609) (lf 94568200896536) (lf 3288473609) (lf 3288473609)) (lf 90673421238057828838834188) (lf 6241755205) (lf 8523800663)) (node (node (lf 10256632915856673923090) (lf 138552827412566) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 33538661834789) (lf 1108007568621101206) (lf 9445881521099734106334)) (node (lf 121506572230805) (lf 35738221977645) (lf 139103053717661) (lf 3277083)) (node (lf 8265006124671624773776) (lf 140200551866543) (lf 7449976939) (lf 3490133)))) (node (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (lf 3020201989) (lf 96716463925156082222497824) (lf 68726792233005)) (node (node (lf 7748434236364146507923) (lf 139648446742556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 123709085556881) (lf 8389615707)) (node (lf 31337759285257) (lf 34638307581975) (lf 15101272217) (lf 17248821441)) (node (lf 86441664369572614550798358) (lf 106115557138605) (lf 140202833862871) (lf 3178801))) (node (node (node (lf 1677860873) (lf 3211631) (lf 1677860873) (lf 1677860873)) (lf 12282355879) (lf 696389) (lf 974931)) (node (node (lf 83417800140907063963435012) (lf 123157382692916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783085) (lf 1744981) (lf 2072701)) (node (lf 972861642219094152) (lf 35737953558553) (lf 1810525) (lf 3211529)) (node (lf 35736342732825) (lf 35738356244527) (lf 106390194929469984315408416) (lf 3211577))) (node (node (node (lf 918828892453707908) (lf 3441021) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167038635) (lf 1477229060987322376) (lf 2056371)) (node (node (lf 117110136348821) (lf 117660629778496) (lf 117110136348821) (lf 117110136348821)) (lf 12282405043) (lf 52232641470487) (lf 70927023824991)) (node (lf 120409073868947) (lf 9224227823600260169882) (lf 105181121531399715726917660) (lf 3211543)) (node (lf 123708011454623) (lf 106115691405495) (lf 15705333922) (lf 3490121))) (node (node (node (lf 5436219409) (lf 116558433779736) (lf 5436219409) (lf 5436219409)) (lf 130303739125901) (lf 7315496973) (lf 7986667575)) (node (node (lf 100615582834835) (lf 139653010145376) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782356) (lf 5973401685) (lf 9445881518900173848766)) (node (lf 8117288054694580748428) (lf 68723839311917) (lf 9298167940976811278492) (lf 3490077)) (node (lf 2885984291) (lf 7084410014100092207262) (lf 16040960235) (lf 3424599)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3457381) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413499043) (lf 96718788228421268019740704) (lf 138554371817644)) (node (node (lf 46730922074131) (lf 105564659515436) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 5839167571) (lf 8523833403)) (node (lf 84628054252196339615170568) (lf 93696104730988573316399126) (lf 6241869907) (lf 3227907)) (node (lf 14966595743) (lf 139101174472877) (lf 1008928926708973726) (lf 3375413))) (node (node (node (lf 10268844169) (lf 3359091) (lf 10268844169) (lf 10268844169)) (lf 1450151) (lf 5704818693) (lf 679987)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 12544182333624451366932) (lf 14020102025499227422780)) (node (lf 17044376608787) (lf 94902964506261946789871642) (lf 68725718605909) (lf 3326221)) (node (lf 53330676293661) (lf 35738356211743) (lf 123710025179297) (lf 3522875))) (node (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 1794253) (lf 2072821)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 103367511432038939215052822) (lf 115457138711704186634747966)) (node (lf 51129237069845) (lf 35738222026781) (lf 121510733455517) (lf 3375385)) (node (lf 106113677893777) (lf 106115691372719) (lf 195720318058532) (lf 3293515))) (node (node (node (lf 14027202705) (lf 138548666662936) (lf 14027202705) (lf 14027202705)) (lf 8707655931444491223180) (lf 15906513101) (lf 17114783959)) (node (lf 118209782161559) (lf 846776247694688404) (lf 5973401625) (lf 70927023841345)) (node (lf 8117414157133615890572) (lf 68723570810909) (lf 53332690034719) (lf 3178785)) (node (lf 11476967587) (lf 9371810785588483047582) (lf 16040943843) (lf 3391835))))) (node (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 35738356260897) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 102265050841116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719403) (lf 14832738445) (lf 2105589)) (node (lf 963857191877664914) (lf 1098981675319459988) (lf 14564384981) (lf 141304359002305)) (node (lf 6375612447) (lf 139101174472891) (lf 52232909938719) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 1153027620231151792) (lf 8523735147)) (node (node (lf 46731190542357) (lf 138550008840236) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 14430150867) (lf 16980599003)) (node (lf 119307280507029) (lf 855784546461073558) (lf 14967087323) (lf 3350935)) (node (lf 14966579351) (lf 139100905906333) (lf 70925010329693) (lf 3522869))) (node (node (node (lf 9887797121270329483268) (lf 3252619) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1400875) (lf 5436399685) (lf 2007251)) (node (node (lf 99516339658901) (lf 1490998) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 8117540287063797563540) (lf 9445872513900345131196)) (node (lf 10404369013426501148690) (lf 105015911211163) (lf 68725987057741) (lf 3293455)) (node (lf 87045020344130017658339344) (lf 34638576148511) (lf 9445746397716005191888) (lf 3440961))) (node (node (node (lf 1140957193) (lf 3506559) (lf 1140957193) (lf 1140957193)) (lf 90671650296583557193433100) (lf 5436448837) (lf 16443416757)) (node (node (lf 47832447000599) (lf 139652204838996) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 999917878962176150) (lf 141304358985951)) (node (lf 88521223397517) (lf 33539064438813) (lf 139103322218653) (lf 3522841)) (node (lf 123708011454617) (lf 105015911309487) (lf 196820500791334) (lf 3391829)))) (node (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (lf 3557072931) (lf 70922862583857) (lf 8389501005)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 6510223437) (lf 2056315)) (node (lf 18143619768329) (lf 31339772698647) (lf 14564384921) (lf 17249050849)) (node (lf 4228112407) (lf 103916399599773) (lf 12913288357382577635358) (lf 3391789))) (node (node (node (lf 7231862348606289805445) (lf 3391851) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1324087980348203042) (lf 1613893) (lf 17047609578)) (node (node (lf 29139004465157) (lf 105565196386356) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605713) (lf 14430134419) (lf 17114816699)) (node (lf 88520954912905) (lf 1107989974220062870) (lf 14967070875) (lf 3522821)) (node (lf 53328528793629) (lf 9298010295745849426076) (lf 106389051217826615441096736) (lf 3473719))) (node (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (lf 10994736874783114616866) (lf 5973352457) (lf 2023635)) (node (node (lf 117110136316053) (lf 1523770) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 9003002018649834291348) (lf 9445872510601273245884)) (node (lf 120409073885339) (lf 9224227824150620029082) (lf 68725718556701) (lf 3178773)) (node (lf 123705863954589) (lf 69823216672815) (lf 9445746397715736690848) (lf 3375433))) (node (node (node (lf 5435957257) (lf 98966247473176) (lf 5435957257) (lf 5435957257)) (lf 90673421238059478307602444) (lf 7315497029) (lf 8523800631)) (node (node (lf 10256777031044749778962) (lf 139652339056726) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 31339638464533) (lf 1108007568553951382) (lf 9445881521099734106302)) (node (lf 121508719763613) (lf 35738221977629) (lf 139103053652125) (lf 3326235)) (node (lf 8265006124671624741008) (lf 140200551866527) (lf 7315742763) (lf 3539285)))) (node (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (lf 3557072901) (lf 96718788228421268288241712) (lf 139104127639725)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 15034097868) (lf 8389615675)) (node (lf 84626873552489231146975240) (lf 93696104730989123407855654) (lf 1008925627905638552) (lf 1157564759124213952)) (node (lf 10805829787) (lf 106115557138589) (lf 123710025162911) (lf 3211569))) (node (node (node (lf 1188963496839159812) (lf 3285391) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 100067236438178) (lf 565253) (lf 974899)) (node (node (lf 83418980732527781374738436) (lf 1474612) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953460911) (lf 51132995624981) (lf 70926889607277)) (node (lf 972865490711134344) (lf 35737953542169) (lf 53332555817045) (lf 3293449)) (node (lf 53328528777241) (lf 35738356244511) (lf 123710025212121) (lf 3359035))) (node (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (lf 102816082649251) (lf 1477229061658427400) (lf 1859795)) (node (node (lf 117110136283269) (lf 123158187999296) (lf 117110136283269) (lf 117110136283269)) (lf 12550840499) (lf 103367511432038939215151174) (lf 70927023726687)) (node (lf 981871590655615122) (lf 1548349) (lf 123709890978005) (lf 3227927)) (node (lf 88521223381137) (lf 106115691405487) (lf 23891640388) (lf 3195211))) (node (node (node (lf 10805715085) (lf 117657945423896) (lf 10805715085) (lf 10805715085)) (lf 130303739076749) (lf 100344827939109294114897932) (lf 2089207)) (node (node (lf 118207768879251) (lf 2064508) (lf 118207768879251) (lf 118207768879251)) (lf 11363446580124630417428) (lf 48934106603545) (lf 9408965512754617893054)) (node (lf 8117414157133615939732) (lf 68723839311901) (lf 1826911) (lf 3522845)) (node (lf 2886000675) (lf 9371810785588751548590) (lf 15906726115) (lf 3473751)))) (node (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (lf 12148121765) (lf 96718788228420168508112928) (lf 130307833036972)) (node (node (lf 29139004465171) (lf 116559775957036) (lf 29139004465171) (lf 29139004465171)) (lf 12819226795) (lf 6107603027) (lf 8255266875)) (node (lf 84628054252200188107210760) (lf 105015642841255) (lf 6241869851) (lf 3252619)) (node (lf 10671579287) (lf 139101174472861) (lf 1144037465621479582) (lf 3391797))) (node (node (node (lf 83572548509828) (lf 3391859) (lf 83572548509828) (lf 83572548509828)) (lf 1368201) (lf 117111747289221) (lf 1666398940255895602)) (node (node (lf 99516339626131) (lf 105565330604086) (lf 99516339626131) (lf 99516339626131)) (lf 12953460881) (lf 12544200348022960848916) (lf 14020088513050138345532)) (node (lf 32437673631771) (lf 94905178124558541550665770) (lf 68725718605853) (lf 3162383)) (node (lf 35736342700049) (lf 69823350956087) (lf 141302345490593) (lf 3277119))) (node (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 1925325) (lf 2007253)) (node (node (lf 30238247673875) (lf 117661971955796) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 103367511432038389123694614) (lf 115457138711704186634616894)) (node (lf 51129505521685) (lf 68723839311931) (lf 139103053766813) (lf 3408153)) (node (lf 123705863938193) (lf 106115691372703) (lf 195720318058532) (lf 3342667))) (node (node (node (lf 7674638256168252833928) (lf 139648178307096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 14832738501) (lf 17114783927)) (node (lf 100615985488019) (lf 1098981675319574692) (lf 6510288981) (lf 70927023611969)) (node (lf 1302559) (lf 68723570745373) (lf 69825498701911) (lf 3359011)) (node (lf 12013838499) (lf 9371806279240076607646) (lf 16846282987) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p1647815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca43fa4abd89d613b4256859e957719cc4654ab991de19d44654ab78572109a097c079003e04bc01f4ab58a0e13a2559c2f51563251425d4aaf8d2e2ab62a586bc8fbf1f7c22d4aab94e62aa648c8418954f14040568aa582422a8e3cf82f495430b141ac82f4953f193c2624a9d8ada132254dc49108ad268e196832b0546268a504ca8f14121af254cc6b11469133e1b289b8898f131c32384ce952f18ec35f8a95903a1762549c49d09ea10d425e8a91935a175a547c54309752a3619a83b30596105448c8a72951718e425d4a89858628ca543c0e301be244a542c2c305ed249e1b289269507089c1964a81866e0bea53fc4350bad29f617b8a7b8c7a12ea53cca09097529de285868c94eb08cc4b94a7381ce19d418c4a71888a179a4dac2bd056a018a40ec9b510391d9e32586430a221c543464765934e1d923b0c8490ec11cc6398876694df0cdc46e47418e82016a536c79f024129ae48782f894d303541804a6783460562532c6191481298e11d832c94c31c3c47a49898a6a13024a4c35d12911f663ec845a929306d420c47e792921f9a41ec49d0ce212f44c487e510be20f252fc0fd09d529762d4811a94b714040e1811a947b023c51e4a598162295e2a28a5294ab1a8c47c4a5389fe293a528c4351331293e21a84c0949b143c3464a4b8a2a1a32524c0fd0655291e05684bc825304a41224a4584660ca23edc8010e47116c39187da9487089c2f34a4180a20a0a51fc29d0406097251ec19f02b124fe4098764922b24543b041d383a624fa183c0fd06590bf617e8649060d28ee38081c312d61aea51cc5610a22133a51bc0ad05f51fc642f87f0946b0b741ea834e94670dec1794a31811614ac0ab4a2f83c60afc2154a2d87021efe16b82fe87a7016c1e98745106e1efa3a7c19d0e3301ec03140b7800202dc38c884b0e9d28ae0d5841894530efc20b4a27922e213a512c3e10ddd288e03d829b00c52886162835905e5287e18c831701d208b41158912943b213438d4a1b8d221aea50cc84910a9285e036806b083928560d1852f0b3d284e24e84d89423115403784508dc702b428182f50c7a12f2370c6e30c661b82507c69d067d283631b863b0dbd282e3248643009a2812504c8550fd321243f446cf8cde0f2418c46cb8d96190c3674a078c761af2502c77500c6052c1f4834e8eeb09443ba4a038a6a1332500c60704dd27fe340832a92db1c1c4b647d78fae116a4fec389069d1dd61f3834c8e5b1cb43ba49fb8e061b221f7c35b11a10fb61f683ef00c527e6113820693ef1c144fac5950cfa1bc24f9c25306a527c635486af11f51c9e3ad845b0e4e1f7a4d7c3d7135d27be2bf86de93db065c1a78353139b066c4e649eb8566018a4f4c3930d91279e1f5832a93cb08d41f3832693c7198c4f0c56d073e1b224efc36d06b2226a4eec95f109d276e1f183e500c527661ea832a93af08d403149d38a26274a4eac9450979274e064813493a3094c13d49cf86da0dc445349cd853e018a4e5c98b083d1dc642987709393107c4e3c98b05f5271633f83f30655270e240847f0d890e8e33283a305fd270635186c4937f1abc1aa49bd8d2226ee30886ba93731a5c35e49b78c721af24dac83b10ad26ce11982df065926c61f0867f0ddd26be1ec8062935b207441d87ea934308d44d083dd1357194419749a984660b7c19349a7902621624d2c2991347066c03149a187ba0c9a3bbc7310eed1e4641d8790933f0adc031481990a620624cec21b05fd266e25484c88e531ca44074999893a12f24cbc37d0a9e1afa4cac7550ed321343b4478f90a61e3a4c9c2db01760c024c8c5b512cf259c3f3498f914a0ae446c498d8f461cae395881d0bb5262e48087c49313127431f481b9092206a4c3c6550d8d1e2641b8788930b19ec346498392be202a4c0c1a302ad25fe33c85070d1925f61e486de92f7046c3d4c7a910be1d724bcc05b08b61d044bbc84d0fad25d6230857492e70ca419681a5020d25c62b184c892df15b4364496d8d461b1a4b5c921083d2046409881092d316c4428c85112cf214c40649658f8a107a4b1c4a709d5253616d80c3060121764a6885c904f212441347b38e621eca4b0c545037a16c24afc85f10b9257616a832a92b71aa432d49598afe16c24abc8630f5b21243d6495590c6254e42487f492a312a432d494f8c0e1b1a4a6c85f0f851e9e39887a69297129c272411d823a1e7e3cf894990a61d7a4a3c63f0d7a20f442f884e928b24a43d24943817a12ac26449418a9e1af249fc1e500c51cce399849b127b20f431f493b81aa0c1249cc04d05051d2602d87270e9124de2a585b0926b0dec499c21305e524c61018236925f07540f48062925b0b1435f82f51257240c42a49298e5a1fb2493c2c505e9248e0e18922924b248420c492388321af4490c7c5123f214c428491d8a26197c346491b902e208e42f882292331f0c48bc85f0f51080610085d4922b21243e349138002016c38d884d0e811c7e000871d8e3e1c72488c5d9121f1e8c486c83b1039242e16182f48f971cc43e5490990a61f9a483c05d00be0fd2482c00108b61c7442387d892071ca43d0472580021c9c392490190a61e7a0efc05b05621cfc4258794839f077c0e7806291ff19d407384fb09b523f629d85790b6121be198833510dd) (ReplayFast.packedGroup 6 0x60c0c885b083030edc0c08418976b1a5c1b58940830306041a04ba38596038c5d143458c7a12841a24bb385fe0bf416d82d9171d2ec61af8365115d2ebe3b48144975b22441d088a48fb7223c1d088a28aa71f6c2a94bab83120d025d4cb91111d2e9e256865a974b06fc3904ba3878e0c625d0c67f05aa0f841944b9f8aee1b7a5cec1c308312e6e35286a708c52e6606e8a82879f0f441e78740972f20ec3ec4b9586ba2e4e0de84188aab20042aa4b91817e2e3e0688008971b14dc2d84b8b85aa0c025c4c46908ce1302400c4bb08da12f22aac72310021552389c71311e12e1e0568aa0970b15fc078477d943a03c20c3c185030e1b7a0e4c77d03912dc634e858316e129de33c8a76970721943ee85e297031e044314b7f8cde039c2bf8b5496cf02b41ac8b6696fb181c3624b7b87721b7a5bcc0d906052dde16a866106ae0d6c1ae8b4b0602229c4498b75844a087405f800896e7127c29b84ba96e30f3436f448b885e122a5b7c3b912912db61d286c896d710b421483df13692d9e55083b916cd2da61d3889093972a841ac89ca96cf262c20c4b5196a213aa5b2c3c107861c825b1c4350e571cac3f54b619042176a5afc69d077227ba5aec5f50c612d6e194832d034a2d66044810696af070c0da888e96ab12742808a5b09b22d4e3f8875c96a3040c2cf84e4969f1404053854509752d3634e89ee96970b5417f4b498a6e15043ef4b478922123c5a249ef8cda27ba52ec0e7093a14043ce87a50fe224fc49487c114ba12ea5a2c57b0b0625e25a1c4a101be1cfa5a0c4a109752cfe388870311b92cf605682f496771f4c3b14b3980122cde16d80bf06012cd6126890496670214598c145132a03ba597c6c90d962cb635286a7165718642314b2994e61f041d885770de12c9e32e866111712c96592888106b6221a592c35d06e6226a591c91502412c863378316963f152c0de81609633067c0478108940b0e3c0268278937f190c32984c890bf0e3c49c485385ba094c10c8233040e1934196832901f20f9c031803d05760912079c0bd01ea03cc09889e5109b00f4031484b85721092424c02d0c360a0a423c253160a118a422c2c30ffe0bd448087aa90871acc299484185ba0fac4df483f85ca0b8c004483b858e0b2438f4837890a1204266483385ba0fac357834c856b00e403f415187060ad415e883081e70b9425580f302a20252418c9af105f018c0a5834a90530b8c1a94813827204c42848108900f192432c84cc8fff0b0c18c47fd85860c5a0aac15500111fe638f860f0fb11f5e1c78a048f8319d458c476f8f821dba3adc7c10eb51cf63e0873c88b7201c22d405b900e016a39bc8070e6d000641b80008f0f211c3c34757908e1d5a3e6c84d0fad1c6e426871a8ea321343a8473b909a1cea397c84b0e5d07e63e681f8832b1f340ca40878f9a021a00ec7cd00391e4e3e687928f0321243c0477f90a61dfa3bcc8530ef11d36429874c8e8f214c3a347b990a61ee2292c8130a491f8640987f88fab204c3ea477b90761dea23bc83b08ed1f7641d88288fa720ec3e9474b90be1d2a39fc85f0e7d18fe421863e8f07211431f4781908218fa3bfc83f0c7d17ce41985f28ef720c42f94779905e17ca292c7ff0a491d363fe852488ef1f8423b445b8fba116a0fcc78303f11d2e3bf81f88e8f1e040fc41958ef606523a1c7790329021e3a680868e7f1d2c043405b8e8e016a397c73f00b51c863a1805a803b1cbc00e40018e42000250fc671143d111e27c8446940b0b745024a0b871e282a58cc4f7163127161f989c49473197451c477585ba1dd24f2c2dd13c91b3e16586ce962b0fac58a495d8cf625724bfc65f12fd2536333894c92630a744984acf85422b3a518c16d14612c7654586bc8e1b0f84386842a963716542e54b19893a039c26c4b178eb20d461a8805a943b000450e8754962b19fc35786f692ef116c4bb88028e371c6c0004b1380720912588c0dd09d52c3e31282a8961b0d043dec7cd0f791ede42f87b6934b01ec4d249eb857627aa585c8550d7d2c26080832a927b217c49e4345828a0d12583c25306992c16358834c8ed70aec031471d81660fe60a280010e3a1daa1fbc3f900c20fda581c57709c92c0634081030655271633f8599138a2bfe32a86f095fb0ca411a892e8a5314a429386f094f729ec17a4a7994f21af257dc0fd09cd2bde16e838f15ed2be616e8af78d6209541a64af38d6217d42fd8af30ddd2bd601e813095e719441a64af182ae0d3a3bec77d00b5111e2d6844709ad071e02d81c70efb1cfc425877c95df09541a544ed879223e2273c4e70c9e13b23a2c6910d790d4641b874486970d4432a834a95db14a4295834e95d701340b94ae98d221b7a274c0f709d12b9e24e84ba95cb0cac19480f913ad2b8e11a83288f431a443d04ae1885210b40d2899e95bf0f7c1ee806295bb0afc4cf49a78cfe17fe37986f10bfe18c237ac3f107e6018a379c6f50c961bca3f6c7ed134e1b0256dc6bd15b318e425c4ad7857e018a56ac49d09b52b4e01082449433037427447a18f42286435e4ad181ba15dc27442eb8c7a0bac25e4acf8c02096a566c21904a609e2565c253040d2b26162836505f12b1e251857909ad2b1642a86b895871a4437d86de95830a2418b4abf81ba136a3fac5b10e53)) (q (ReplayFast.packedGroup 6 0xd0266cc19f020d335e05480330241164e2c986ad0de1007e099801f026d33562a186bc963b1e94481892910aa2c72669c70111ed33463488ccf8a9625a2666c37d06de236a556c691155927f619b841893570b5c4fe432793560c9a5e2c4450cda13e42bf8bc496db19945b64719832e1c62299c49b0c722e7c2994ccb853e0a8c1034ba78d5a19f45d34cc986ce0d02663c6930c121aea662c53b0af616c2661c2270489330615f82b715be018c07c832e98fb03f4340850912c514fe29f8c7c98bf0df417d82f3013e02bc31d82c7140e1c7c35d853f0aa2317a65fc0f9026d32f609c8199026932ee26484c5012e10bc4c682fa99730a2c2da85b100ea064c39045e5851a0a242f24cb7841e1c7a65ac1dd039a018a0a4c149090f05dc0b9848700a532ce0ec842c94470f8433f8429084e2bfc5114c238a4e14a461186ec977301bc03585b2825f198438582b91772087c1ca82ff05fa109c16c812f07c632c611b8244995b197c253850709911e5638083bb077a1d243978795195a14e42a387df056232be349860d0d7532b639787950d7a1b04349869512f218541584cab83861c0420f4a298dfa28a2654c70917e1329e3918c13900a163a3a7c65f182517fe15f82b70cee1c2c4ed84290e9e17fa4dbc91f1212150c38089b71785047627b80e7058602b408e8b3c88e70b0c337869101ce29cc42287ab0f5a029448f886314361af457486dd0a3611cc2f68552992725fc3858c92994b21745ce4ca3841e0bca650c44509b931ae17a8c6b0d79327e38a8a7698eb198463a4c9d8ce6039c27e8445193a136c31e831b17db2fb42f34c9d8ce6326e3fb87dd0bcd32662ca84e509ce194c2578105034a1bc264bc1c3192b14042a185b093071b7c4c185b09927129c283865f0cf22fec4b18c3f034e1324293859e992319cc0738c8f888a2b52646c0d512e1322e40c85d699130274055871a990f03242634c858fe22b525fecbfd0cc22ce2639c695158e31cc35e4c838cc219dc3848a4a9903076463fc0c9026531f634a86bc98f71af435d84730a721f622d4c6910f561eb448f88630d7a16a45744c79876206ac2124c778cee1c2c48e4c758cee1c2c3464c73923e1fca2bcc5810af225e2638c7dd0fd52f762bb8bdc98df0cdc05281b514da2a02636c67b123931ae04b8535099131a654082f318cf02a441d4c658e821c8438d883b01360bd2631c6ab0d5a167431886f295ff06640ce8afe98c307740e68adf18812ac60568ab110b621543d387e914f52ac60568a070d7a2cf431c8ab098bf18243ec4c5d8de2316e271832a9487208c521832c98b30f041e18978941312742a18a0898af12740568a8e92d325a435e4c5592be2b0a48ac419122a047a629c221009e0a0c13c85fb04b931460db8936822b113408a84c0984b30944064c4f810203b2626c811088e12e2625c0fd14be139c32c86eb0655312616a866117960c0410483570bb2207640e86c0988f15fc2c083d2988b286c1df892495ff2bfc1954c4398161372620c9b5084d25ee4bd87fe987f13ac27281a701120412613cc27173930b63d887ad0fc2218c6164abd89ce13ac55e865903522c021d1c21f07451ce639787390089259e4b384b895070b045414c378d3230da61ec49d09ad30ee06e81369873129c2624c378d3625e261ac0c7060130ce06684cb004204d2618c0e709f629cc31e84d8985f13ec37f8b9d0f861fc44af8c2d89b218e44f74c2b858602b452e8b3c985315dc3764c2793160bd2597cb2f1135309648484ba98470f8c3184bc58bc620ac41387e110c6135c31c8bda933f30845e28adf039a267c2134c2183ba0afc2164c1f8a8a307624e84bb09ae306e48487f2983302b442249ad935a12e260bc1b509761f9e3f3811a982b24f43ce4c138a221a325a9c4d916a6046a608c2d914e9303e33b86a30cb530360db811a98171f844154c098e061bba603c223180b086c0044c038e061a325eecbdd0dd930061de8bff836610625fec37106be22b259cc35f16712a9e0e18337154d2dde5bb835911712fee33c850712952fd615182a50ddd2c8e05489c9083e003c591429d853a2fd25fcc21705ed2c1e1718b0697ef0b940a6834e97a729cc5e987c092a3197c4a84bf58406096a5cec6ff17392bf657e842a97e70b0c1df831897e319e4285859509ca191c53b4bef843e0b5c1c482fe93b3240448486e28e770b744ec404782c2058c0c580470e761d025f6c7dd0f5d2fae015844297d30b541964be789461294482458789b61374252871f0b0d2f9616f8be385c200222c3c7d90b0e1c825f0c0e501c2244a166c2cd059e1c6a4b5c96b0d812f7e3b0880e96730d5c1b8837506ee22b444d88871766089410e8b3897bb18942f14bdb8cda15fc36d4bd989fe13045b9843112f12efe053854f177e2ed25ebc341010a0cfc1a085ef028a1dbc3ef4bd5893e14f45de86bc96371c242858b1a97730e545dc4bd38fc21ec25e8c8a30736223a5e7cb3911012f365c78884933313dc4cc4bcb85aa0c0a573c4f715cd2f261e482cb169a255c5394bc787c21c2c2144bc595be10a25bac66105aa2d2c5ba83009787140454749238a86248a1e3c3c7078a1c825e0c91f0d792efe42a87e909812ef642a87e9097124e615e89389777128425e4bb9885210b415e89da976f) (q (ReplayFast.packedGroup 6 0x1a3443d88d919e20cd402a88c6825f21ec33b868707e604bc46c88f119e20cd43808661118e1a3417583750c222074471897f12e632c45e58c490412152c2ec88911036215463142eb85aa198438088a5043e2fbc5a58bcb1a32233c5d68973155e152c4718d1710a904be33b8687025e0fcc43d8ce911e222dc1f081eb0a0a1924321865f07e20cac51286f111c6069c318843500c618042fa82eb057e29fc2ed842b0c22082403b827d114904be1f9887b0d0e198463a81eb11e2316c09788cf114a1a5c3088369061623ac28388e30a86169e21a896c8617316c467812f114a0da430888c705961a5c330867318ea13c422280e718521d1c2d385d70bb210cc21b820917ce276c12683971122152c35f884f0f6e208c19f830b0bcd169e40b881b0fe2215426e86bf0b4e1aea1f9c87b0d0e0fcc521866118ea29dc0f584f10a2223ac463812f11c6324445284350fe618446454a4387e621ec343867719d20f840f58649065208f457e43f390f633c433b868710f619843468a7711b213c428888eb066a238c3388445118e10d416a8c851796025c5e8899907e61f945ac8a42990b082411d85db065a205c06e8c8499630b5433b8b4b060208ec5e8832d07e62d62631c357071634024edc99d0bfe276c216805f00f232c262dc38117db0f6c5f64747859619cc1158249041a179c3a388249853136c3f0863e93b7276c5f6c5ff084d0906216842707c632d202ac0550a16141c12085bb8d461bc437682a70c62117c23085f50d8a1b1c1d28572848319dc34685070a160b5435184e30b361384196865b046608ec2ea8b4b08be17dc1d285730d89015633b86a30d1a0b541d18bed06020c0c1d2823b0482086c111824306520cb41f981070dea024432d85d508be11842fe80550dda16ec2ce4bed8cee0b541f886a30d1a2f441f98b59065a08cc11f823d0dea2fb400480d70046145c2dd86ed0c6211842fe84b30cb516ee2de85bb00fd2fb635180c3011a145c32d85d50bfa17dc37685b70d892f4633b82d507e225744d381a716b12bfe3f0881e863b19cc5f6831c95af178c26e862518510cbe339844501ce310c2f141eb87c219dc3468ad7134e0cbc0f58cb515fe10aa56bc3e100c226841f8865505c21bc42718106865f19dc3468a77065e01844d083f10e1b0b84083432f87c2269c2de859915ae1c320f5c3e1065e017c03082b703d50cbe1f089a7065e2bfe15f823d00c6069c193432f87c2269c33b868d08562bfc0318077065e195462d8c62865f19dc1f0842b15fe109c4d3868d144a18c422f84610bea18042ce850709c615cc4ae832b065e1b1416e823b04fa0eba4b6c6bf10aa206c2eb42eb90f602b419b86870cc2208440f87a71252266417584c10a6a150c2a78bd112da17fc213842d07c20f8c4978cf497e30dec5f8496d86ae25b45f8c21305f12f4633b86610c9221ec46b8ce319d622241f881cf163525b65e88bf1111a0e6c45045c38d4619dc34685ff12da1b242168427090a170c0cd89db1842348c61184629a47121433b84610bea15cc376897f0b39302e60585e2903b150c40e8a7e8d0f1a1c43d4d218956301c32c830290a3152c0de885095b7242448f8ada9a3f15ac688c55d08c5340668886ba8d0f1b443438d009a3b132c264842f0a6a20742eb46e98996132423f84428d0f347416a87090df219dc3688d0911e21a1c11d821b0446087c1968009114a022408086110dd231242a188e28d0f1b44684870911e233f416a868b0d0e1be433b8bcb1a32347c47185431a2e215435e86c10d2e18444678bef1149347e06180d70012291460886eb129534763688cfd1a370cd44634d198cc21efa501c2db017e0c0a428c5b510a21b021f8c23507e20ca24b9c5070186035c60880088dd31b4468482d50cc21be433b89730652000c06184ab0dd20c0c32d821f0402229422f86110886280c6244d17886a1fa440d8a530bb6025c10483029a0333bc67e4a7585be29d2522c2df1489336625580890999044627d86fb02212a660478cd890630b741ea838506560ca411a82331a020ae415f80631062067c54c825a9a2b07dc1174d138cd60f0431586dc984b06f42a28c248f7f0d5c3df8bfc9a231a5c46741118cda0442687cb37170200244cec2d913392e060688b80822315fc0884d0787160c023f6c0a70a9e1fb425d4cf98d520b5c1c6834e9703088c17e41138dfe1a745af82cb1701044624e8d070226044467c8a8e9a1b102c4b44d0b86ea26f2683c4fb0a86341a684c8f70e0623e2683c5b1101620343f88909142604345734d05914e1c0c4544d03872e2e2a680c385196a109267fc8d90e2223da67ecced11b133ee38a88d899f3306c5094cf78c060a7c12d4cf5916a0ccc4624cf387aa109a1e7c66f079e1d042c186de984b30942d8486f90de21c2678c8d919df0cdc45b4a6f94de22ea676c70b11f133ae46a8337116533961d082fc99c7338c67288be99c70cdc671419d80c6276c215819d0de133a64638333116d07ae0f5842a99cf0b2c1e4831c90eb21d443c88e109f6237a43cc50109ee23a243ac87510f213cc43b4ce5915e0ccc4394ce390de22aa670c65f0cc222c2034c71b0e3e200c2c783b9067e106c14380690e41337e0e2840d067e07d4143891299bb1bfc4f74cdb86a21db44bc81450d3e) (ReplayFast.packedGroup 6 0x244a6d7c44509ad0c6e0f9831a9277199c49d4dad8eb62d22675c32919d60c9a6d5c1d9084936a633280c71715369e25580089b4b032c17e4da381ba1372534c66714d129263408a4897270dbc5c94da1871a0c02651cca30e3d35de1658d769a0703543338d0298f315fc4f78c790b61326633e8c988b830dc42e04d9f855e25e2590c33105860efc5904a4d8cf229326cec38d1599243e4878a209b37157c2314d998cca26726cbc65d0e1e159c3644d95870a30844d78a749b1b0b0c19882f29b1306941f380629b070dd42a1896a959b19844ce49f391f21bf446c482991c60a0645b887b1a0223c213bc829071e094c13b89f3159a269410c8d830502052c6c6498b9316242a4f9c38f04a609dc6c4834a90530e3c00289f304a609dc2318d891051170637e8a1a8b6f16dc2e086ec9b270dc42234d9190c21b726c0cd8111f11e7e3cf811a9b1f19b44594cf58cf633d26c6c48502f1362e48b895f17e62b4656886de860f19ec1834c4f800a27cc6278b2b11ed313e1c7825304ee08641404a1d943a313a423c371117d09de00289f3071e014413b88468c0b094c00289f3071e1814423834b00a236260a58d8393d62b323b5c6a90cc625ba302c2771b06269414c860503421daa6c3c8f911ee361634889ee8c0b094c00289f3071e05e4414856b08c5174e1618a7284ef094c00289f3071e0b8c028804d08c626bc1f685d310521ac40d087d707fa332c15382770c09360e129800513e60e3c1718219159a281402884630ba620a466581a100c5360637d88f082db13140b684ca939302940da89c89aff1c0c3518d7d8d8e12143644d7b8e1222a26bcc8cb0e1223126bbc3c91641281e480891f140e0bd26bac2d7060125d622f89749ae71e7c17d49f3871e053c359883f13e535c605684ba9adf02745a04d6d87ae0d2a6b5c56714aa1b226b4c2fd05fe0b645e64d67804e014a6b2c5431ac520e636f82950db5016e02d88388b4f18442d34a7d921229f26b1c37b0c22084c6b148298d6220a26b1c697159224ac35f4d6184a209e26afc6b3029e0d3a582c5fb160935760ee804902f913a625784e89ab7085c3fc4d5986a21d640784c55973a31543e14c6986e231a2633c691198e286c35e860f0a7225e2540c3711202247c54082f318ce1a1a6abc54b037a15fc27c89829aab153c24e84f514f10a7e0d28329040e0a7c1fd4d538cbe1c5428889849a7f0ec41d986f10d5e233a61fcd1f0991252e253894b187e069c374800302092fce3378bf29a73053c0bd4cb1829e210a617ca550cc6156c3624c17814e305a615c66d185d0d1624f8344909310fc4244c23806a32c2086c671021930663568c22970f0ccc60c4a098c8a2822428c70110a11e561998c2a8c470cdc5c342cf813a0b3a223c5430df61a4435e884f09e61fc424e866d0afe21543f484b910b22044223461d8c3a117c3114405880a1e522ddc6650b75309e19b8c26985f15fc61743458c720d12424c027109134be3388d3e9963141469c410d89fa0432089c66d022514ce31a8532865f13f419741eb8cda07aa2d4c6fb0b51308e2308c2298c30e6c630497b866625ea622c6fd188930c633a8c3092471c044914b23866e2c8a64bc3311a5d0c2e27e830a9413195c65849918a062642428c37710a1113e2798a08822b113c08a4c53800a314a637c36f18dd30460038c1096cf0cdc5b34b7f866a2dfa5a8c68116a1211e1718846823b0ccc08e4c9189ea324262bc701192d2f562808c5696eb0e845ba4b438d2a2f52167c2cf16852c7e1bb8b1e96270aec5894ce78cde339a1f8c67f07e1297e3408a5e9aa319845254c0f8cba303a49cc39b12712d7e37f8b5e96ef0d7c5bb4d4f965622924f6c05d13d925b6340896c9a9b33ec4784d4b8cc22fba6a4c66117952cae30b8b2a969719845a54d4794e61ecc3c14c178a9e305a6a2c5350971350e128834c9a8310d432586410d8e1b243038535135a29fa638c49d088a13d421a85e718e212f269fc4f5088a127421a85db102e207c3f887d51252136c22a84bd01ba00c404b81349a7b24f440b4d3b8196088c1814d378a2634da69cc4910382115c59dcb3b023d34de00186790cf6193c32080cd007630cc69accbd021134ce12a83529a5f0d646974d318c8219441814d2f87662112696c6170d8d34ae07384fb181934a630385d695532aa43fe4d278cee23e2692c92b0d81348e21b82170bb5346627e8aa30235340628087010a860dc4558452d835214b42cf4bd38afe2f4a67ac3d505ba0ca2589c221162533ae3408a9899170f543548c8a84bb097413e4ce395be2c0403143e785ba08d41f3832899631314264802b01120022645c38705ba28d454c832a990b0e7c2b786ca98b719642724bd18e220e7c4cf4ab7873a2ada57ec45d0a4e2abe6568beb098929d62138429056e32d24c8c1b70a8a2644521c0a714ad2896463833511b1276e0038a7492e71fc426b496d895e04042774873892207142da486f892216ca3a3c38f029a05ea343ccc718f5170e18785e687e710cc21b8904861710d464882eb95fe176a0f5c57f19ba18e426b410d888a10d408685e6834b0cb40d28328821b209441589090fc226640868ad4825f338c437887280ab04bc43d868711ee197402a85c303d60e6467440558d0e04bc47b865d0cee)))) (q (q (ReplayFast.packedGroup 6 0x2242ecb9510ba2d7a6ecc49d19bd37460be802f0ade11025ebc1d713452eae5d58bd69b9f199c18182230dd1363e06180d7001122ee03d8d8f117537363318df29b97053404a403788aa284401b4d058076091266fc0b11849335630c82828d5b1aac3568462891b12342284c8b952a1aea2b8c47f0ae1300e01e813690ff078c0e880628cd319a443f89f11576143c601407b80f63792426c133027203ec4264c8783ae018a630c70911e131761c886c6983318cc3808cd498131a8c6044a238ada321a03dca231bda19a460c807b10f51bd637a8ae49833143c6258c0394be191c34641ed80be07b25f6c65d18052f1e27f84f911bd2ec60d98cde957b167437b4a2394462aee3358aba95732ae4337866d1185288e3348abd144614544f88b078b7e191c52f45bf8a2a03f43468a5f09ce19642df8307047e04da55ec66913e2288c2878a6f81fa2af2511c07b10fd27c63358dfe90ff19ac43f49e78d461c1437649e185ce2ec247dcb0706de0d6444348f591da0d9446648f383260f4a470c1891329235e0bb817b033201dc0f7483387260d3a383c55f0d9118de38389e088af15ac682429b85ba279a14bc48d08ad073635782dd0cb501ee335810b00f6015447c407b852e01ec32f865d0c6a18dc419870b039a32a46fe8de31bee1fbc14d8dce839b235c14b88330e1601ec32e88f30536073246bc29710661c2c03d865d0c6a18dc46b80ad0a0223dc2a1829b1565235e03d865f11c520ce14b840100f6197c32e866b0c6a18dc4738df70fde1e9c67688fb16790a5e335810b05ce0a5c03d868900f6197c31a86371c0a20cc46b8ca91bea37f41b88dd091af20cc46c807b0cbe0dc40e68d0111c520ce702807b0cbe197432386350cd2378c46d88e5195213ac6fb88f301ba1fbc3988dd28b7b142c6f5429b86ae0d945f688ce852f015453741cd80f6197c470407b8cd6042c3348de10d1a27c40e688f518ba0a5c53b88d70ce6231403d835700aa238214bc66b02160a5c3348de10d1a19ac0e688f51bd227c46fa8de705360d5c62e8dfd0c6a18dc6e8429b87c22f1c2de8a230de5073608581cd00aa381214bc0551bfd07360e68de10c6a18dc6f6897f1ba2238a0e6c9f11bc219ac41988fb0b4a07341ab866911b201ec6fd836506fa233c6ca8dda80f70f845e3842700f62a4432a8329052e338a0e6c3570cd237d46f1836506fa233c6f886af07b61bc4377842708520a6c0e6863108c2167247dc35711ba23ec6ec837d0ce6225446588bf98c22daa419c66b13e220cc6458de114aa0d5c36386070d9235f42d286690c6a22fc60c857317a237346fc48bf9b9a239a419c669106622fa645c35713e219a46f0868d0cd6042c283896f1bea37c41b188cf1916379a548ca23136125be52a896e93e319a46f0868d0c6a18dc19b8a9113e23174470850b1ba237f26e4c9451bed238631a863711c2372c6fb88e098bb19a4283874f1bd123d647a850b1bfd27c654886691bc21a341b889f11b9213446f14a91866e042c17385a51bde2a4441488f6952337bc5488e05066e18d462e87a5125237dc4714c5d8d46378431b8b3d05ea0bcc05282131116227c1d386c71afe1b2430b8d9a952319a46f0868d0b4a042c6f785171c0a10041b883591bba233c4f88dfb05ba0fac62e49f1880238146ee83571bde3784334868d09e219ac31a86c70d92181c29a89f1152235c24f8c359119e0db43348df9113e0fac4f84def8cd2378434685071bd937863358cfd1c0a1c2408580551c060b9c4148e0306e23814384810b00aa1be433488f11bda070c2828507094e258c6f08def01ba1d7c04b811a9c0b19ac47c4e038cd63422700c22707620c9a6f0c6331bda2fec6f08cac9bff19c44774a619bfe298447d4dff8e061c244794dfd8ce2237a6fdc673119137e633988c09bef140c6e14b7d96fa17626fac67111a937ce2b089c29be319c44464def8c6618dc480891f18d537b633888ea9bd716542724de98ce223a26f3c8c70cea23aa6f2c673118d378e33888ec9297129c4a584ea9bc314d42bb89689bbf24441794ddd85ce1a8c3578bb1919e0d645d888da908f211c46448bf8ce622fa6edc67311093766454837b11f505660b9817d0a56056244ec9cf11b60dec44e4d0581a610fc2634ccd999a224c1b8888895db2bb42314b3f8d9235f43638d970ab2118c30b888090670d5c46e8b3f0d4635fc36486c71a0a118c30b85fb113a20cc1b088ce9a0b14a42af83eb160f22241b188ce93e30d6446782dd0d6a27c41ab8b070d6a0d5c1b6836f06b2233c4f8834f069a37645768ddb15f2341456786ef11512be657c84629bb735fc2b788949bb31ad44f886c90d9a1c0c68286170c3222540a784629baf10bc2634dd18a06374459e4dd5998e083c3fc4dd3815a0cdc52d4dd1928a370a3b5c3930ed52fae262802b0991270e26284c913862faa6e6c5031b9936f632e8dbc9b9f1e9c59e4dcd9b862a4621a8a908f431e841794cb1895a32c26e5c945167926560428145132a03c26e4c8f30a1623b26e3c6a90cba1b32234c5b108d216ca6e0c3b91b81371616e832c9b8710d45234dc186b21062616c57f185936fe32e8711070e1b1a6dec70f0d1936ee1c886cc9b530e946d44db983b2212a6dbc2231b4936d62a18ab09b67039c5c34db18106) (q (ReplayFast.packedGroup 6 0x2f8e1df83b911792df621a85da929f12bc6e5447f8dd200b4265400b801623e2076c21305f5002e00580ed017619ec330868d08fe236438b8da911e223ac44886f90cc2238c2bf82d50a8a253c68b880e81770b545be80bb13c92df601d80cf0cce0c0c10d8b7b9b4e1ba250ec09714a127960678667060634ec60240bb817603d409a40ed81da236209ec4450216127427a84351a5e115410782170f9e1f443f8890915aa135c25e819101022872076c8f1116e19ec005813d007600f4076865f047e090c4f280f501f2049403186e907ce195c32c829f001127964d98be3065903b6005847f13ca2f1c076413d801604f423f8b7a827b279433d800b16fa11fc5f480dd11d604f44484be9826a26cc5ebc0bd171b03340044b7d8016279423f80ed81da23aa4f2c00b08fe279401d803d171a2f1c5be4b8d807a00ec33d865f019229bc374823f048603d432b86590012362414f4b7d801611fc33d8b8d01ba03e45be8062971b19ec4d98b9502662f8c4d149e5801611fc4f28b7b89f223aa4f2c00b08fe2dec07c80dd171a018c0eb813911d615fc04b86ff0cf62e546508233148a00943fd8953076222943d3886306da084c4f24b8d8cf62df61f388cf11d615fc5af88670fc232825bdc67b026a26cc5ca4a9d923e133a537c0c9026a04cc707803b17ca268a4f7c663137d279650682f8937f032454e49a9858a37f24d2c63b1bbd253e279896091fb37fc44548cd909e116e3f88da308b522b653884f9088a310a444c4190f861f144af8901141a0bca1f4c0c907d11fd63d384cb012e0bea3cdc247040d1cae0c784d88a6314c42594689915a2d7c45945ab88d223f44bc447f8d0229ba1fdc665071a0bfa1f4c6630ada0e9c4df86cc875701d42d942998b56106210cc57b171907b60e387c480d3196452f400b801623e2012c21913d60912005c8f1001619ec01280bb0196049c4d98008804b19ec6a48c0701ea08ec5f4400b8a2619ec28784f10016049c4d98069115e2354469857f172a1114012888880d3144c28784f100d22e54076817a8017236400585130a1e13c40bd806901db238c2bf86ff093a337c448400b8016144c03488e30afe037433d84f114261fdc4a987dd10c62d7c46782dd01da0ca41138a7081db13c406e857f1426254c4318b5f119e1fcc40c86ff076227bc347868b0d12361c21a85d70726253a005c00b11b100960588c1e8017002c278850f0a2600940bd867b05c20cac1d880ec82f71bfc45988b1110615fc3fa40ed8a2613c403488e30afe381c44840698a1e23aa012c67b05c20cb411a815d047e04c2005c67b1366002401d80250cf626cc184813102f607b419582c10012233c34e81ab0a2613c4085800b00d22d7c430877f093a22c4076888a80d313c42878513119e0d7434e86ff030e22cc3cd888d0af6160c05885450532296410787e50fde1edc49e87cb0eee1284034816283db066c0f683fa86bb0d741ac888282f704c4012867b13660b746e2832b1346269403b817b00121bfc289850f09e208ec01786890882117422f84b30baa196c35488eb12ce238a14cc50f030e22cc44684350e5629620bdc00906ae144c11d802f088211fc24082831b8e273a012c67b136637ac33d89b307d223344678e0f0a1e13c409881ab17ae072c16086490caa275c1fd831f05321a2c122800904120ee434e86ff04420094475857f16be260c43488610a6a1ef440c8341027605ec5be83aa919b00246ee803b032a0acc110823504890fa670789e513520fa4031415d9c1e05723c2c71b0f0a08ba22dc95f08b502de00b80b68f371bfc3cd88cd16f6202a5edc09706051e6e46f8961111907ae4af87f1158607ac476445b8fe2208c26b86390dbe38042f3419580760314705415d8396018a09ec4450afe13744a98863027903b61b781bd0afe111437f869d07722d7c162898310d2219c43285490a761f2c3de87e110221f7420d834109ba37a409f808501da1d543ac87cd06a2189c14485e8827b06f42bf84450dfe13743fd87f1101633146f485b108d204f41e18bda827b1e9c3e5836f0dbe2834370841b0d3218ac22d89790fb21e6c0ca813d0562057417c820b04221c7a5edc3c112f230dc3138bda9353383c4d489d7039637ac09841eb888a07aa707c03d03ae04c25bdc95f16f538361bb84469c1704c4643c1cb190d2e7e2bf88ea93af275c19344ef893618e45cf84ee9c131bfc36e8d130c4e2d12703c545037a1bfc4c1863919bd2dee34e8b7a935b10d44d685da9c0b06f466747f5888a06f42a287f51879380e43387e11bff111461e4d918c4e1dfc6c84dfd982a28820d9c6910afe1bfc3a2896918e621640d981c51bf720444bc848f0b5931763548c5c94f7144c44541c79202242453d41878a26237a039c8390b6216b40c38073038d2bae0a68aeb00c537e61b788809beb15fc6f9c1bd06ee333a6f8c6dd0dc21a442bf88ec9bdf198c1d3896e9bd700ec0044de9837621ba6f1c5b108d214dc3e64bff87862ffa61ec57f1879378616480ec910f22345af8886939f273c45c8375112d37764ef88ad06b6225a6edc1b30b6136863328da092cf15fc24e8447112606f42a2843512ce16c26abc6911aad376637f88ed11ca224c2bf8dd8989b1274430886712121f846264bd782562f5a5cac0b9018a) (ReplayFast.packedGroup 6 0x29ec2d583bf0dfe042c0b98a6503ad05ce0de817283af02d40058a7b0b560cc417383bf0dfe042c44981d7166223b44678dd101ba110445389cf1226245c3f8895f164230f42f08df08883313c5ca8135026600ec0ae800904a20b940a68be906a5075e05a800b14f616ac268889306620b0c37f810b086a03bc0eb88cf13c214843ce87c30fca36343aa82f5180237045db820f012e06ac0e2871b109a0a143a041d7929e313c5ca80090076013c1108571197a00bc0eb806308820acc2408a4081df0cc417383bf0dfe229c4e789130426245c6c680ef17e516ae37f800b1192150c47e88ab108e1d1442a87e90b56296444245ab801623f445584ff001616ac464884701671bfc2a18745109e215442c88110fd22d0442d87a712be10d45298873097202cc24d863d161e15dc574841319462d92587c67909c9177640d85dc94f71bfc278850f14f606f469d83bf02e6221c706898a94f7143c27886ff021629ec2d583bf11ee2854532c543077e1bfc16183311b260dc41148745109e216c42c891712be1f2c3d3881117e62c8456c8c01121600060598000942b310c4c5c8b311fb19843a8488791722c9c3a8468993260022296c8a711da0efc37f8331113a14b22d5c8c91186364c22388ab1a0e2ff20bdc04f04422eea096c1bd025902d605a88e2825b2e4c55487c30f92257c4088cdd0dc237a434c82930b5502d646c84ff025a383c1df86ff0d1206f40b9817b016a221c45b40b58dfe0efc0de81730cba19e470588b7184a0e342bb88cf09ca316c24d8c070606025c165869d016a295a0bdc6ff077e06f40b9850f02f6221e5cf8c248d1304b4707888711fa22441d2868891fb042c4c548879c1e04b4443800b11fa22441d288b691fb0d5c1fb839311210fde19882c309a20efc37f810b07ee233c34e8a14910f042c287898b0d120e941c6888d110e219c3f088fc8d13220c45983931c061a224c5c357077e1bfc1988b31119e0e4c1c8888d110214b65328912825b13fc32e87511c1e0efc37f812d037a05cc45b417b82b6143c0bd41738662262a096ce0f001604b445b8e0f021614b45d886a902e623aa296ce0f06620b0c1df86ff0016042c268852d07ee233c34e8359142b14843ce87c31542370420b809703560aac09c8133047e037442687ff0f561eb43dc8863067e1b741238b0e8a5b383c448867906620efc29680dd0ffe1eac4808a15114a0db460fc2131b19285670586b5189e00241108cd48a5b1aa427584e70cb228542968832825b22dc085812d1763233c598cb31093a044a598c3590d3a1bfc1df8331058614843ce87c310162a845108dc11802105c05980a1038a2ec43dd87b90f5a21845f98001164104b63548173025929961df86ff0afe245c3f8895f164230f42f086e082e7127421a81730cba1f9440b84b90a6a34a436641738fe237fa096c6ff077e143c198888d16621ffc48b812d11420db4489412d8d6a313c0b98a65172a0024095812d0442307a598c50f06620efc37f810b01ba2994450836d042610d46c680ef8f4a240c49487c7176e03ba532c6b5189e05cc5ca8a650011275624d84e481030c5c04083188a430d6434e82c3077e245c3db895f17e60d045b886df010a148459849138f3a1f0c4858c010142244a21ec0b3087a27543aa4da3893618e4568473385861ccc6c54da18b06376a5fcc41d0b6a0a346d040ef882e300415782ad162e03ba114c0a11b45000600080ef04522c5a56cc1c5083a01d42da475581662fe23a8c99d132618fe0048c071b4902d6494863e8103020425d86391b521b743ac829306a1020604080ef0eaa1d643a88351016a0a4c00c8ad894cb088401d804f005e299460f4bbb931e0a0a5dbc0a11775000639280010e361d64077805900ae2edc1e78699169129960ae844105662992489c36d06621e743e1890b1b1a105c059820b055e0ab44894e0f8016231a705c679095f12bc07b84ea99ab0e9c01d80c5009e32f409c802f03ae018c1598cd5088135861598d609ad319944428d69074a381e59b8c069c0306f41b984189ad3199444283a5166e35a26fec92b12152b4648b895f15a21ffa05bc1f301d202da302c84f0d79115e302838f0cb2194c25484ab00120d3422b825508c5014e1d3848300a537d60678cc49b370d346cd835287d326fc1f484a91655362e1df8d8a90bb1bfc42e4ddd837a1bfc2a589249137229c1af889a9ba330b43ff4c258a8a06f437f89830c7230926d4c49d094203ba5a0c0a11681366e0d081569a6707f40044d0d8cc21a321fec0c7026505ce354839301720b940a68bf706a6095412883fd02e605dc0288d9a97830b940a68d3308c5104e34886ff0826100c68644138d221bfc574898310c2104c5e04d07818e198416b8d069b4712845594da180ea077a4e8c21d13a1262e1b780b11316106250cc6510582196450c83189b0f01bc2da4c5b8ca2316a4a7c0b9129d309634e8c25119e025c6624d3b8dfe232446186911be924961bb892494f71bfc278888514f6224c44683bf18852496492874495b32b6436e4cdf804e110a4a7c2e5129d331616b8da0929f03dc4a743fd83360ff23a9c0010ea602d2626c2090bb5256e16b895a988715fc2a18c4d1b090eae03883aa983f013c6e84571809e05f40b9802f0a5615c25f4c6530129))) (q (ReplayFast.packedGroup 6 0xcdc48488190b862dcc104820f042e1784463897b01be1c7c39282ed0f8611dc21c42ed8386140437f8a1702421d743b08477101e2d2456c41d78dfe070c2d5836d015a0cdc17687c50f561d7c20e8a5b03ae231c16180e3062e0d1e14481de83af070c2808337015a1d7c52d80dd0dfe1f1420e82ab101a2d9c46786a90cf60b740eb82090bc2207c19589290fae0f3c502885f0a6a0d1c59585331bed075e18481c30dfe14044068337015a1d7c52d87c5083a11043f787a705ee18ec1648a0d0dba160c0eb8bf888831bfc0e18b67119e1aa416e8501066e02b440687c5079e072c29a82f71b8e1e8c595890d029e1784139835285db1bfc0e18b67119e16ac28080ad066e242440c85c316e60824176820f042e1784463897b01be2a1c38f8725088210e63ec8b49087213022f0c6a90fae013415d82830c0e29fa2e1c9010dfe14b417b85350c7628346e38cdd0aee2cac65888ea8b570db445245a9800221ea2a0c56f0c321b32296c90114f90f3e0e186ff066e35c46d08639079d13a650b812088ef1a644af86270db9110634c83bf0c521b7443487cb0f662b0420e43e9997215fc3ab80f104530b2411443cf97f21b720f5c75503e60a2454341d783ae337436e80f1051a2c5a0ebc5410d3230dc5a4828d0eb62e1437041cb8c7a370a0e2c69b0af61b7a000c00111f1031e0638ce4836724d43088d2482e726346c6415d8c223112084c3310d221bf41df891712be04243ff84d515d104b619886fd0d220b0c1b883bf1b2204243ce884f1b1a242c2e08745002e028429e87f903e61e0c3d98b2082130b0c49e4001800223c2029c4450efe30a441285c2801724d449589bc8003236400080530016033c2898109022719443278dce82131c5c48e40ef8cce3482059c3571aea2ce2005c8b70002014c077800b077e0cc408480b31bba197c289871711222474064864f1a6e1ba2059c51311da15fc19883bf0dfe13e40598dd103d6224c06e87c3019228ac099410986620efc28986ff06ae0dc4666889d13c2110447680dd09f23742005c00100a603bc32f85130016211c089891d0c9e0422089c0530e2d0426461857f11921a4437f84f9088a381444280c9099214d468f87450bd6213c0d983c103d503be38b897e80a7000433180530a2622dc06780b70ca2196448e84c908fe1b0c17e40b7819e27942558dce80a7000437f800b0a2602d446383bf05860cc405b8053112206f45c98aa90f861f143e4891712be24044088bf311d615fc66e80e90d321a6c444890b03e602bc27c86ff08d22412029c5130cc603244df8a230ada03bc2558b19021201740e58cbd02ee05d401d805281df144c33180c9137e274c09986570cb212ac01d81ab02ba002420c82310486081c3e1824704ae1edc50788ce816f144c331836f06da22941f48890816b198c253867917f6258c0d3859f08ba156c55740b38dfe0cc41df8dd101d615fc096408184161c6a000c00111a6002c46083bf016a239437f80811162338405988df1b0a218448f87511aae222c1d08d0b113d02ce287867909d1020600088d30dfe002c46083bf016a2394085837105860cc46ee808111be361443487a70f66242c1798317016e2fca040c00b000223044698331058602d447283710dfe0efc28780810f86213c20b8419180207142d48ac118cd020633c88d306622394348873280e71bfc0eb4001816a02041ab800111b6111c46a850f0cf201cc27488ae80e70d5c46d844711aa143c085835711b6111c46a86790df6150c3a28859102221543f4884f12be1a4427f843514b212e4039801189362c0a000c6ff01020d5c05a810b01660efc00080ef178e044c3488543088e00643a288b30826213c42a885710b2160c3db895f0fd2204436e887302e622341d0838b1142233c16583411a26189c7048a0f079e2d1c5ec8615086211dc124808300221c6a0b9c6ff0d220d5c2a18745109e257c36e88591022216c3e581bd083616d41468627168d044e05980ef117223b424e81730226233a1fbc76f169105ce37f8d0712cd03be28786790e2e343445b4019877e377400c4001816a02041ab80b3077e1bfc085817300022f1c5988a651bb2233c1c7852c80030d5c059833105860efc37f810b09a2143c33c84ff01de150c3a28229109e216c42c891712be368c3e5881116422fcc5598c0115b20002077c50f06ae02cc27f84d10dfe0efc0b9800b0216224c21a80ef071e0fda059c00b1192111c27f88c30a1e19e405988ab09d31c5c68640818102236214cc5dd10a9020627f808083af213c42d895f0f960a645744081816a002c53d86ff03ae221c348808106ee37cc2238577131619e427488b70ae32b3431f4081816a075c443800b14f616ac1df86ff142a075c00580b514f6020426888870a861a442d583bf0dfe042c29088cf17fa10d4165874500322b6c5a1884f10aa104c40688610f6e1fa42c186dd141e0d0414885f10dfe21cc5ec83cf01062eba290cd4b116d020604088fd1105020604088870a861bfc08585210e8a21542a187e9086a294c30884b90bba128400b820d0ea5020644b8661159a36dc5e740198dfe150c3a288591022368442a87e9077e1a44427895f0dba216c3e5891714522b6414680810e8218f41668a8f003212e2290cbfd1a0e273a0ebc0b50016) (q (ReplayFast.packedGroup 6 0x1bfc20085e10386140419a8111082628942c1824b05aa352405980970e8a26dc53c88550f8a1d7c406886109421fa420d85b50dba0a3403a8d59022a04622f0c6610a861a4403982090dfe1004368800105321d1442788590f6e257c40884ff10e6104c6d0857b04c2233c1dc86dd0862025c00b83030582283c1a0829103ea36c2218c6ff0a861d14427895f0d220ee427f8859102221cc42a87e9098210c470442618dfe150c14c874510b220446d088550fd2216c3bb87cb04120cec16b830305fe025c1c4838b151e21b443584a1037a2c7c0a381630eda09841a883c10835100e1df88c884330ee434e86ff173a1f0c4af81c30a021f2440886df0b6a21cc0a2c48f1c1101ce03986d1080212d40a288f680e71b44200800110f601cc2a186910da2100425a81cb116e198437f81c30a02289420982d50b06092c05986bd109e216c42c895f0f96204436e841b0b6a0a3403a821881670d5c1ba83770166178459c424b8802289433d82d50a02070c2a186910dfe0ec41dc84030656233c35e80dd10b6215442c87310fd220442da8661022a046404b80a7060203c61c5889080e71b44200800110f61b4420084b500e60f0c1df8543039622dc33086ff0a0212ec4398c570afe1bfc2808543038616d41e183c1077e1a4436183750d7a216c42a87310f261fa46b78b650e821d5c0788a5b023e029c644848f168e18a4306824b04d91b0e1dc88cf0c7f352c45244bb8a02150c34886ff102a20343988909123e35bc3a286b90166025c5b98ae714b61304078846f0c121c9a039c5430d221b4420084b5039622dc33086ff000212ec14c84470d7a21dc427885b10aa2164039895f0f961fa4408801915861b7456c841717fe21c42bb828d05aa25b43138c0717b62f6225dcddd0d221b4420084b5039622dc330892309760d5c1af88cf05ae02cc2f0c2ff00522fbc4ce8bce8aab255450644679746255c5b8429986ee21ac1ba8b39016621b413b8b908433150c34882190b6a119c4bc8609086a0a6435c44678c1e119c56244bb8d220dd44914145828a23c21d1c555151505162f085a9028a0bb40538b6314ad0d0e2a280a707721bfc31f894885db0e9444841458b5214042f08665000205145128b8b169600a4176815b01b202244ae83b1184a15dc2bf896d11d5096e6a5825a85db199451286cd171505162d485e105da05141d883bf0772233c33286a905ae33e41a688c705a72e2c04583a2828b1bfc0a280a70a8a18fc70041458386140437f86650d86233c34e835b08321f0c3e287c70f921edc4af89090ec220445b88b4d043205141848b8b012e046c4ca8341068618f4169824d097636b4078414583861bfc280835b08321f2440882190f8e1d8434e87c312be1b745b887b7122e231c16586cf1aee0d0414986e101be0514090876d006a0d42370c1c30dfe0d6c20c87c30f6e231c1658a0f122e35dc0fb869d12be0d0428087c9102208645b880ab013a0fe2361c2d7198a199436182fe8d9b2d2c361c0290d332b3437080088c7f1f2440881c30dfe1a62176c5e105da0ec41df83b9119e1aa416b8cf9069a331404583a31a9622621d1cb4b005234ca176c5a90bc20e8c31f8acd17220bb231fc6650d350e8e0e185010dfe0e8c36186cd142e18fc56c46cd8f8e1f243b088111b0e04821d1c3a3119e1bfc0e186cd16de1074280869d1306160c3a887171ad11d46332869b159a2d2c2ee8029179d1c5e0ef828d05121b744ab8d768dc302fc44846c38cca1b0a366c6650f92204434c86c3812e1a6e56682fd0602088c16d80088c7f2f7c090460392122a2a1d1c63f05ae1aa433283a30c062b346a582ff113200a45bf80091142022c046867919f20d4c67b895a8c07199418043a385ae1aa4332867b17162d2c0148acd07460024044808b011a37141a9895b0c060a7234cc5010b6a1f143e389090ec21404090844d098118fe16b8665012e0c02314c00d0e7117c636486a9165d177616a83a288cf119c23585dc8bc3072c45b45c38abe32c22d5c6a9119d0fde0a285f107ed150635489e88a671da43a041cb91b2072c47144e9995e367a23bc7f91076026c61341cb839623c21f4c3710d221bf43e187c512be281c36e854d0c4e085c1f444418a9e249221cc53d0f99072e0e585a9066e340447b43e99202281c17a853d172d0f3e3ee876283d727742e041cb8396238a0ebc0e71ba1072e47886ff0b520cdc056850103862d9c46781cb077e0f0c0eb835707260f3a0ebc1cb07860efc1d885a90dfe070c5b388cf0a0202b419b81eb03ae0f3e17681c70f8a1d7c406841f14b60fa42d842ed8a8a22420ebc0ad066e075c176875f14b60374463867b05ba0caa176c901042628da0f5c1cb077e0ec42d486ff03862d9c467836f06da22440ebc8c7114a1974354854105ba20cc0a78af8839716a40eb83570395075e0e18501015a0cdc37f89fd184e1f0c3e287c70c7618f416182c70592257c48089090ec2337436f8a47146e296c2c1801b0ef9072e1b788910b521bfc0e18b67119e140405683370b56075c43488610f961e9c39887b3083a296c0908a170396231c161831703d62a120e5c819039608242f041cb9212140405681cb05ed075e0e18501015a0cdc37f81d705da1f143af84e885db075c37f81c316ce233c2d58501015a) (ReplayFast.packedGroup 6 0xba2163c8b71aa221ea0f5c70f0cba178443d413d877e1b34485412d893a29443f2810d888a1fc455f8536818f004400c8343018e1904323866111ee22dc3488371025a0bbc09e810d118d04f60568011077e36cc48586cd11d5043633088b706e21a4432186410c92004409e810d0f3a240c4af87c710aa344c20c85c10e8a331c088860f0871043600886490c82190c33088b7027a043444880ad06e21a443118b3d146e233c16382c90412084c10b83e90e3e229420b841914160e3c15585710506344c30381ea85df02b41b884f10a162ac4475853d0e2e294209ec3710d220ec41dc83c107860cac19488cf01ba08d409e890310aa0ff44de85c10e8a331c44888a50c1e14f43eb806518b104f61b88b3d146e0b1c1098217114a319403280630fae2c0444888eb09ee0852096c87b00321454348812d118e0bbc475849d027a13d401883390dc2148a063c343018e23dc45b85a906e20044281843516861c5c3718bb70f46240c486885514fe348c6ea85da8b531a4400c887b0a2a04b4463867b0b7e16a447588cf093a111427a813d058a148c614803103b630ea096c01910f614541b88691002204b424e88eb0cf21ccc3ce884f121612dc3a245a9803221ec28a83090cf60f9c2df81d311d613d409e833900621f9436c4111836204422b2c2c3167906b627a8a50818f0d0c00880c711ee06b446783b9021a16a40dcc891175a343a0d6cd4b0ac9031e1a180110c32233c34e83b911ee21ec5fe85a9114a087c0638891176a153c427885b124a257c3e581b9035a344c0ef84168c33352c1a188f70acb16a4452455986ae2c942b28b9b0d92156436345658aca186436545ab86b216ac387865d06ae0dbc1b68b3e8ab3185c2ac84628e4f159c2a0471786e21bf43f787e90f4e215459e8a371436331c16382c91ab51b863f281db0db3287409c46cd95a21e72361c6910d7a215440d85da8bc319ec5254215836a029c10a83fc8ae306c45d244418f4e0bae31188ce85332f043588462842b1d9408d410d836a1102021c92107f900760218215006600745b040118022100467884010022289433d80190cc20a643878dbd14ee13c416a867b021623ac2228435021a089c1968b5b01ba352456a820905d50a6614c83438dfa23da14cc0110802289428188f70b5210d44528d4b16ea233c5df88908023004437e8019053221ec25d86f90032145437e86611aa229dc32888c711d623dc24e843509ea34bc174cd4104120e342b88302853319ec1a1887a802321ec1748299002212ee45b8331118d004600888eb118e13d400c8515086a34bc10484bb11ee36f408a8d310ae3233c04b869d059620f225dc43509ea12743308691097616a40298523175a0b0461a40118032145433c8dbd1c1615c446388f70d2216a44528bad1a960ff4467884f0596257c49e80110dbd16a6685861110aa206c53f4583807a04e219cc445093a0c24411895f127a0ce42f38d13058e1d643c4822e8963208c258845a8a6f208c2f38a8312790ce624e83090fe2116c49e8ad50b123782174c87b003219ec28a8dbd05de0ba447b42ef8a2a19ec58342e98672006443d85150d2210d445b88eb09ea34bc17782e91079148e44884350977153c5de83fc89631b642f143fd86ee250219cc2e710f60c2414c80190cf614543308dbd0b7e0ce43da88f70032198416a80b311d612741fe843509ea1f944278b430972331c233c54d0f990ff6348867b0a2a0b543f8895f15d215dc57d88eb09ea11141fe8ad503ca03744d143fd89ea111456a80dd07fa04cc44880971aa910c624e84f51b5d104e29e86bc87f7256c08a8cc5011a0fde0148008868714546de88f685330efc463829910f50bb623086b115e10a661dc88cf05ba0ec433d80190a2a092c1d883b9119e0b7433d8329044e0cac07e809718e223aa146ca4500110986014834d011634ca125cae5007a079409c41478a4612840a34219937a184454a41458cc2343a00cc01911e104460df8740812b053446b8747012a014432984b1178102263308b4b0cf625745c5832900eb00a404481fb0011006620086d1096a072c00c88b680e70b2c467401980e6082420086d1000201d4467814510f60d0c00c82fd0222034434c4111828a1004368800100ea233c43d83431121006603982090032044403a88cf028a1004368800110f608641a182ec84330d0c34e86610dfe098446482cb08ce092c1ab8b9d04321f0c29b89170f6e257c3678a0f06821b7406f83f68497224c50182fd133a092a130c6611126280c6a4867b16ee025c1258b9d13661f1c06e876114b5051603a8111003201cc104826111ee14042008a2516960bb461288cf0d3a151416a86610dfe345c4c8886309220512130c4010da216a2125cb8f112501d600c807500e5044603980190221045616b83fa82230ee4467807585ae198410482ff071a23da00cc6d1080212d40e588b70d2201cc10486610222006403a87bf124501d628081c30a861a4437f83b9077e0f041e188cf05ae12ec18182ff18ae16d404b83570afe26dc53c87c50ebe12846558a5b00ea356200cc1110cc2150c03982090dfe1b4420084b50396000414c84470e8a213c42a885912be1fa440884ff10e600644388d49012e2dcc13088cf077210c456141118cc2150c34880730412))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca089cbeb01820022063c8710002042c08985c5022621c4000829f000210042c28a25018e22cc45588b5077e039c61540c7880200045128605027a2d5c0e1814511d223141c587db01ce233c06386d2827b161c2008a250da22ae420d85890279161e1df8be3110a0b5c221c38b14d104f6462888f027a1f6c0a2441b9186223409e80d511420e8434d429f853e06d445b85110cbe1ffc4488659095603546038302853f100451286d115721bf43c388eb118e00cc01a84fd01ce11141df8c45193a10643078609045608b43e187f10b0d044e438800110a6129c283865f0da219ac2df88b7022606d43ff411397f615dc33d850712c6040436885bf094e1bf432f840105aa25fc2dc8c071b9e30e45f58d8f08862914119848107622ba443488610f96247c20d89bd055622943708113040a0a7a429c8710002042c429885d116e161433586fd11e223ac0dc84450afe2334369485d80021614302c8f10c0a23aa429c8b70a2219ec16a89db1b1e03bc6e747ff916e323444846058d2218123c3c8c711d60efc07384fd122918162bf87888b8b197c2838679129516fe32f8507094e2fec57e8b508b1315fc62a45858a0a13f4474451b8a36128c26b415f8c1e057a086c69100f61e843a2863d021a213a28ec2270dc5092e03d87d7107630520afc63d1bbe1e84304851d0aa5057610f83a1176504f61ba815c82270fa4221848104f902ee3548dba814700b40044001814602ec43d813d116e01ec36884010002044c47b81098e1e158414c8dbc81e71ffc24d8cba814702ec43d813d116e1b4420083710dfa044c07988c709760efc05188eb02121e743e1884f121610643a280970356057c29a84c7026622441f48b1902e903ce03d86d10802000437e83710d22169432f84b5061219ec2df88eb049603cc46781d30b821d14663860f0a6a1614448855303b603245378519098e28f41f481748b0b1bf41b8869103a61d1429a85c10c1e331c162807b0a7e1f643c38585102e348c2c4820f0ff22f9c0a08b0d0f05162640b879d1592176c04b8dd68b0b1edc411895f067e1b8c6898d1483a70b1403d884f10aa1edc411895f127a206c19f86e31a26129469181f70f0903ce03d86d10802000437e837104960f9c0e980f30b0a26f44528853001200ec06681388b0b111434886fd109e2154411895f10361b8c2f18d1315d2089c31385890b0a2174032897908660622125c3b10772291446782dd0656092c07a8b8c8533193c32587e6827b04f403d80118022238a09ec0bb10da22c2089c50f0a2a22ec00040a38cf21a441b886fd094e044c05185350c09044e34883710dfa01ec2538cad012e04f204ac0950ad6157414c40bb90f602ec173886d0da21004670887102262aec00041138a26033c089891d016e196426484030b8a04e2089c513019e044a201c03b0dd1045608a840290e321b447140bb90da21ec4718513017521b633580108313183c2eb4085831202146ac43f793fe0bfc180899d02020fda130c3b1077221b4467411587622f8c67c82d70d520e3408a8261198914c6049853090db0e3435482d519f20b4c1a641cf839e05f2435c50b1b7910ee21d84c090bf02c41b7890a8a4b127c2924473866611ca423c6fb18cd20f6380884681470cc441e401d81460072169c66105a5203e37d880e90bb0b746c44765866e1d9237ac67f0de918de351863688e71d4c2394847866e2a02422c07b15a120f603d8d8a80a719c402948338cea351a00ec43700390a7e16f829e8c6b14e463944ef8c6a13ba407c37d19a11ffe03d89a88ffb1c046c147e78cc6270a3ebc33718d10fee33283fa83670dec0d940b58a0e02d2314c0670c51042633681088f6b19c445647898e0237ca3bec38f15d51d961b789c88ec701ec4bd475b8d02312a3acc07b108906e633081b88eaf0ee442e408985aa02223aac6fb155916fe33c85be8ea719d46d9475180f6325a3a3c67118e11cce03d8b868d37198434d47178a1e382a218c67108611b8e3388a708dc30e244e84299871e0a6236cc66312dd073633f81cc8c6f198c31b46d58cc20bfa369c6fd1a151b3637d8d848c33078c57a45e180f61ffa2d5c07b0ff916a63308b8a8a6f19dc60445238cee2fb214dc67f053512c61cc8d9889071aa46df44398cba35fa1f4c48319bd0e8e0818062868706d4053811a867318e41d141eb8a9a183c35c40c7944e1b3a00cc4f51216251452840118032031c0f585ab002210d419c89d90fe60d0c4638c9111d619e4285843513b21eac056890b17e61e9406e892909d6126c6fb434383d610d40088019018e16ac19c89d90fe602b4281870f0cba19ec53b88eb088a2944218812d0fca1b542584339886a0064387865d10f614546de8a7711d6127427a8d2f1a82084c19c88cf0d3a0b1441e88a501622da219cc39111490c2e393888c85d3140c0da80a70fce29420f5c0c703d60064387865d14ee0ba2177c5f70ba90ba6174801111d622dc46380e719220c2c3fd82090f66045436788ce85d3197400c870f0cf61a3427888eb088a22dc16382e90daa1b4c605843085d31114163869d0962233c3f28a1d19890b1e24e84350cf604b40868097102e31346a441eb8032031c387865d14ee031c475849d003207ac387865d086a13d446388b710f60b1c28a8d2f0ca2) (q (ReplayFast.packedGroup 6 0x3c3a483c30431110e47c86f70cfa23aa007c85905ae0ec423480f10e920d3c404813b0b1a0fbc0eb8503001d10ee69381f998c21bba007c8f905ae0ec423480f1069a21543f4885b001e07e4055843a83f3213c16b83b108d203c41a7813b059e0d34123874110b6097c166871b03e22b3c2218209045607e2007c2470e821e4c398800f0156322439c820d04d911c61de800d05160abc000853d0a9a13a442d88550e621e4c1fec3fd08d31abc47c43fd8e921d042a6853d05ae0ec4078834d0fbe075c34983fd0a06003e123811b024218a4136800f041a2a1a221c661060a2ea469387090ddd0ff605584b7059a19cc3c040478c861abc465889507162e2a006c001021600346a58055115100361d880bb008e1f14006828b083d011e2a780a7000224244db8ae70a9e1dc448f816107fa04ec34789ab1152228c4508d7b13e9003605d85030a9e029c006841f0f8a242448f8a8b07f900362a780a70886216c42a87310eee1fa40908163098201b40068471008d110e2a780a707fa1b0454587ef0e621ddc090816300da003423a8046842b085431c8c16883b26dc4068c9488370f0c66389790a9a183c36044138e1227d21f7c6950a7a149205dc0bb0cc2352c5668bcf170222021e7c91f07861af43608adb0d2611bc39143c38d2a104a1e0c2d10492283a130c6b104c10eae03681de8633226c1ba83ee843b0b1460a892683971c7c41d820b146505161128993018d045618b8319045a08ac543410989f62562008c0e709f60042079c277119d00462bf8010818f002410e88a481770e2c1c48880816b12746e48622802330b453985551861000606386d110e2000405a865d0e1e29da000c1450022031c00081090176233c67781ca8177045467785850176231c47588f101e622da05dc65d022a33bc2c286d1117623ac47888b7038615fc2228bc508b6189c31587c310162e7420e85b108d20db41d582b10a6a22943cb80bb165614643e6410990e2042406343bf94e623aa0a2c871018e1b4408480b50002031c43881090b0a004432e810b0da204544f888eb11e215fc0e183bf119e1a740a28b5f1306346c43085350cf6304440c8d8f01de35242668209085e176a1dfcd9d1b1e33121dcc65d05930e9468742618bf60d4a0e5c8b711d623c41ac81ca828b045447588f10eae2f244488145118d072e6528b5e828b0b541d28a68822b1bfc4784011818e00041dc88cf0d521b4408a8011028a141c253829f0169051633c86d1080222dc03d886b039500461df811500221b4445d8109118e19ec1df88c711d6051447841098a2204220a2c2dd0289004636881151176004208ac6b504c2045214fc70f1b99092e53682fa84331b040ebc6150c1a1f7a0e9c2dd0885057e39787e309250516222857f0a0a0ec4194832b044e037464d84dc827b01ec0e540f380f6075a063c8f710e203cc000810b0b8a21c407986d10b7e21c406380f3094e141c0008337027a21c406380f3028a129c28386910dfa01ec0af86df0aee2fea0afc2130d220dc437e8001066e197c43488610f961e9c48f89fd18d606d41628587119d051600086d10772233c2df83370a0e129c09e82130b0e02940da83370a0e129c09e821307820f0c33c83710dfa258c06e81450f8a1d7c20f8117006a077a0a2c20f042e0dc437e8144827b0dc437e865f197614d43618745085e1fd442d410d8a6a32ea079c0c7000203cc08683710dfa057c20d829f0279057e2c2869106e21bf419b83bf07860f0446188c5038615fc4b485470a72074c10b820f043104362d283710dfa04344758473118d04361df88c681e7031c43880f30002043410b820f0496057c14fc20f042e1a441b886fd066e01ec4748b9d18aa1f142bd891f0b821a1c6638476849700042c2824b11d5086610c8cc70c12216c42c8a3b0f4e20441d58c6484971a441b886fd00f6111447881c30afe18d45e289690c4e151c10cc7d906e20cdc62c883b0e3e00d404d8aa4821b0004086813d02bf0a7c478413d8d220dc419b88e9107a1f145ce410d80020ee446786fd06e208641d883c307820b7409e85850cf60cdc25a810b0802074c451815f148a31bc086832b111e14d454c838f039e235a0e9c4450d220dc437e807b038620f42bf8bc50c6a203423485b30c4e124462c413d866e161433d869106e21bf447481c3107a0cac3e2875f01ba32ac08f80350432077a079c0c710e223ac079813d0002085c1078445042613f42d283090d220dc437e807b096a092c2c388cf058a074c2e086bd198e183c5f385530efe1fcc28d424b841e085c1b886fd066e06d405284190f8a0516480891f05ea1704663853f05921fe209ec21300020ec41dc88cf05ba13f4288867b066e197c0a281b5014a0ca4195822701ba1b8c1e7811a81e7144434883710dfa000419b865f0432092c09e8587119e0b1407985350f41161e288865f0289092e00083b9119e23ac27e85110b4a0dc437e865f096a08640af8c6f028b229444885630289057e37e837104320f041e18691066e00cc01a81df16ca1d943eb824b02be244220dc29f08e6231214fc371066e01ec2c441cf8182034c0044145871e09dc089865309561dd400480d3009e073a09ec337036a02944e384188227044c26440c791ee21c4063835f119e22dc32f80b385ae) (ReplayFast.packedGroup 6 0x3c32a83b101b2003446783b7076a1a3c3258643096a042c194832b044e0374078807f10ea01541af88f10386150c04e86bc80ff1954325832b01ba2914080808900fd03c606c80f1001d044638489a7047616645ac8d4881e303c427b8ca911d503c63478ca911d602ae6f682c6813b213c42d87cb0e62107c08f811b00da025c04e80ab0e42077c181871f04920824168874a81b3003403ac041119d003e0078015800223e2007c00d119e0ecc1d880010216005437c8d270de2231c16a895d008e069c0074015801a233c1d983b10082257406e88cf002a1a5c1af807501e2036425a810b10ea1a5c1af8055043e08546a4888f111a025c22740f192ba03740808c0716960e8403f40bf800a0fc41d182bb056a125c23e845f04b901fe08588f11122140402a821480eb0b540008d270652257446780150d2e0d7c35a840100fe03641d685a900ea2d2a048c95d05aa19846938a45017e024407f865b0baa11842fe8abc81b3042c25a80011a4e21d44ae82d50cc223c40e18543148a02fc4b480910aee196c37b85fd0ba903463308517130901fe0008d270d6a100403f40bf9a4e2914044c009171e088c6a4407f92ba040416a8661148a0fdc6038009075a03446a4404792ba198437884e3130901061d988c6802b0004693810b08261c243788599118e0b544ae800f96b20ca411d8d48801b00040068469080227cc20884090e021be416b83b1000212d4085800f002a0e2469386f10dde01040038acf06aa04ec07880a70a9e05843b987e915ce23c4022c9f511d5010633082d700360d54567800503fa2de200dc52f1301005616b834f069a349c37886ef0a5e068c150860102ae001c12d400f876200040ad800f04be02ea007c2d707160d3469386ef159a2b3a006c00d06ea0ddc05d400d801a06d400780ba80271abc6af8bf70dde0d342598acf040a196a007c25f001a070c0da83b1000200541d8800d081a102c1dd801b0cea039c00081b500820b5c078834f069a04ec1238611037e06c400783c3195e1b042a68978801f213c42d89170f2609ac13485710222004c00782cd0635006e00081b5038606fc0d8857100360442020c6430d5e22541c58d0e80371d241a888050b1a097c16b80f108d223e41a7834d008a04ec12381f10036075c1e183ef10b1006e00783c3195e119c360400f909e216c16787930e3e09ac0098268801b0b5c19d83b10002042c006800f066a346c00d80a70a9e010428089b7083a1d7c40681930cf616d419580dd023201bc1e98295051e153c28080a7136e20342da875f02321fcc20e8047089e18cc2258ad4808f14040538001008e1854306807f0786329a03fc85b10aa1ddc3f48b1f151e2dcc0a3876f03ad011e2a780a70d821fb442a88570c72127c3f4877b0b1e2e244bb4041821600041d8800d001e0cd468d801b08d2056c12f83b105ae23e433f829b065207e40208355033e023c0ab852f18c21bc2020c6010539006e16b801b008e0d3c1a6804119d6022c101800900522d2a023c38b00aa2252020c2d70cc20c0200dc64b0d5e011c4658895017e29145c7400f801e153c006801b0c2225aa00dc00d05160abc007854f0676006c239818f0a06085200dc28b0a9e029c42d877702c2058c0c582650e821da40a385030fd9003e006800f083e1f1448f8caf0f861fc412f801b008218443fe404189ee247c1e183b1000200541de87c10b16200c40287cd0a9a0f3a00dc00f083e1f1448f83c30f922044006825f0762000400d80150a02150c64a83cf0326304a00dc00f083e1f1448f83c30f92204400083bd003614042a18c95079e304a00dc3bd07760004078800d001e107c3e2891f195e0f0c484878f0f8e1f0c12f82d7076211a447c834f069a04ec12382cf008a07c403f896b0d7a086430a8639120a02ac02084bf0036099a03fc2d7076203c4234834d04be23e40228257069e1d8429a83fd00ca018c0a58197111e2c6c446404585ae03c4234834d159e10ea00ac0f105ae11a41a7834d002a110c0458acd0111005616988ca801f003c006828b055e0aac12f833b00020054022850100fe0f0c6578c190d8211cc30a818f0326315c4058815101a208c3988adb023e1f3441a862d0892178a03fc859102223cc64a404581e20b5c19d83b1096a042c23488f9008a0d3c1a683d3088605fc0c780971462022c044800504ae096406c8063029e05ac0b28463092a01fc01881170ebe242448f86bd0d8218e4303848b097d02265e68acf0cf607e200ac0f10516097c19d83b10a8614f42a6846911f20f4c0c7844308e2140c16b834f0116025c1a682470276046c3ae875f0f1e24243088014808b02244624015995e025c35d863b0c721cfc25e8045002a006c13640458fbe1cf4482804503e209b45e68209169511c612f88f90886025c42d87310a06046a221c2d701e211a41a6844303fa0bf2221c2d701e211a41a68acf1a4e16a46bc86ee801f003414582af00020ef42388473109e216c42a87f10e621fa4007849d09ee039c33a84db0972112408f400f90b2204442a87e901e20b5c0078501192a1d24404858f16e6025c22186430601110e00780f105ae0ec4221834c88e70f0c27486150d81110e280825f0762215442c87e9102232543a487410aee20242c78b73191207c456784428433))) (q (ReplayFast.packedGroup 6 0x22644880410e4e169406c80ad00f61ad4175879d0f4a24a446782c5011223ac24e84f7127a1a7c350833881bf224406c804101be14d4200800d0002295408a80ad00f6140c0e387ab118e23c41618085154d037e06c80410a8204ec46786230f3a245c48187c70f4a24a449f87b70002295436483a70802003408a80ad0a06231c47888a50e66038c06f85ab03862a9c5b9841519ae01b41568a8719b60d440fb88010eda0d1208ac5670e4e27040968115118d04b633e89f70b2a04b40cd89e7054e0fd209dc2c3058a22f2096c9f70b2a241c09685cc81b3036445b412d88fa126206cc8910592010647b8041096a042c414804101b222dc384867f096a042c09687c51202188c46786af07d6104c37781470de104b602080d9116e043e056807b0e1219fc53b868d09e2043c475812d0d6e2a4a087c00d08322ac429a8709015a01ec475810f121206b2087c445093a06ac3f987d10862136c2bb810f052e173206cc041096a042c414810b0e12036408bc8c7001a22dc08ac75311d502ae2b282c30f3a2a9448b8085806a00cc08a4041808223da03ac70111e101be59d845480830104448406787d60ca2020c067008213dc037838b119e1a5c26880aa80df381c5a540678082343c1c588cf001a1a5c463849d059620ca020c00d1a1e0e2c4678697124623c400ac08911d5003600680148027029c3988121014e06d43988777068605840b180670109003625a810b03260104268800d0b4a011a006c04109ee127426880011a4e0ec40c98a550e061bc42bb85370cba004c056833700f612d40858075080e003402288cf0c460b143ce8ab30fe214d450989c101ba17d402389c5029d011638186f10a6e197414d81191532069c1c88841020e001c567400d800200340098337032629540208075080e07bc20681bf036a02b424e8d2707621c0c378857709ee01ec08b865d118a22142c9806f1b2e1c9c2b383a708c6233c4e0889908ca0ed431182c50c0e1e8c21e82130f22011203ac013008213dc0008d270762064c52a87030de215dc24e8337015a01ec5a980dd00ea0a6c46783590c460b143ce87a5154a1fc449484d70892266203ac04100260cdc056849d00f613dc0008d270762064c52a87030de215dc0888b5280df15dc29b87030cba17d43628535088a3072020c0011a4e0ec40c98a550e061bc429b865d021601d402081b5038601bc474888d0b32159c4e085f5029d01be0e1817e808b1ce413740418026010446786230f461e443d28811127e0b141db83b506b201d418480011a4e0ec40c98a550e061bc42bb865d066e12d408580450b4a14045538dd300de14d42a286c913822da402383b10a6e17d446785770e0619742cd861f0276353a037c2290b5e01bc6ac413b88ca0edc1da835905ce100412f83a902b615bc4e086290c0e084c0b5826d081e01b4126813a808b000452a870302fe0114474417f800229544fb88f082d7056c232856f0c5228044e040418762004c0c9807502d614040008a550e061974693811907260d5c0568337112215140e3875f0082374a0b5c0010762064c52a84b500ea23c4381865d1a4e1bc429b810b13ee051e2cc816b029d01d60008d270762064c52a87030cba004c03a835706da1b2436385291a9d01d603a819300020ec452a817f028e231a0bfc7030cba06d40e1817f16ae23a40c5839308721b1c579846282ff27dc18541478326140c0008a55076207e44758013066e064c0008a551a4e0eec1de80ad05862a942b287a5102224a4396833b07621c0c378857702fe0e4c4788147112105fe381865d087206c20a3c545169e05fc2d7814700de14ca0fcc9f711d507be2b2879d0fe2245c1618d270f2a298459440138216015400940478a2e148a009c0470326004c45b414f829e18c208cc6ef0d9214a46be86c70bea118a068c601054218c2009c00114aa13441d884b5021603440888677076213446f3800114aa003408c801311e2342444886f1014e15dc5aa40138cca29541d884b5074a231c68483b316da1b1c467855f16560b5c0094119876213446f3800114aa13dc24e87050de204642bb8891036a029c5a941198cca0e946b5411181ce231a023c04711d5034616a867f0e062574068832917ea0442023c193023222dc1d883b3008d06c633e86f10dde1b1c2cd85f51656187a023c00114aa231c33e8703008d064e00688f68097012c13e418b8b36170a0acc1ef02b105fe2a2816082330ec40068119000223dc45b88cf0cca0e3416b834d1a1214dc21c86c90c022bb209dcde30e81046635186af11a10036000800d11f1003e0858054801b042c02a800d001e12d40858828801f0464007813b0d1e1abc467807b066e02b40bf849d043905fe329867f0b7a23aa0b5c6010bfa210429881cc829f017c1f8870d13ad04ee08c80ad001e19fc1d8870908261bc44758577025f06b460d84308233003445b404181ba0a6a007c041001a003c200810b025e0a0208bc185031e2d4a078c0ad0aca13dc04ec0e70f3d003e007800d00ff0dc445b400f919e1abc33b800d0802042c09783b1116e231c2098709015a34fc475890b0aee1e743f887c0801b0054007800d0762233c1d9807f0e0223c432586430caa042c04e40d98a16326204ec8c712ba022419483f1022102263848a7680ff) (q (ReplayFast.packedGroup 6 0x8342268a87023d010e021806d0772197435187030232233c452865d0e061a8c00688e30ada1b1430388b70426243c2ec406d80da2292040c1c3021e0202036c06d0c2223da036c0430da202cc04886550d5e0c64055806d19a6197c06a8a690606082454a81208123010c05986d1015602444e7806d916e011e32f830911ee01b41098507094e011c0868a968123010c05980ab19a6070c04e86d103a60b5406a8a6901de373c18c850701220ec420c87c5123e048663188f6822f22dc036c8f711d6016602c806c821f185430682c50d2e1c041ba82af055a098c2bc8a2112d21e7448185390f6e1f1c0c08978816b1f6434a8c7a8103185430684fb0e02070c03d8375055e0ab4131857901021e743d289030fe224fc40887c70b6627f41e9818f09ba112c08f40818e02070c1ba8a330fae18ec3ec853912d101b627d870103860dd4036810f195501b627d8701038601ec1ba82af055a0204036879d12061fc43e3885513fa1aec62383d30c721caa040c4fb0e02070c03d863b0c7a1aec427885b0fe21f2c4fe8c470e560f4a036c07b05ea28cc054820b17c231942c0806d016a1aea036c4fb109e216c42c87f10e62204426e811f089616ca02cc2c50d2e1c041ba86bb1476213c42d82af055a1edc3e587a70302249c51087410152026c040404382b6003402186a30cba1c0c1dc8121113e226444b856d0ed6277c16186c5119e181c1d981171142039c2e987510f561ec404b80a9013624043dc8819127e3634107871f0f3204b445181c309f62a346a7811f00da0ac428c8059050e0fe419e412d947210bc2eb4121801a010c38183b90da204b409088c6825b0d5c1b686d911610486021870301661dac4678121076615b438186a3022e23ac2e987ab1202307a090c3b9116d045e28384a70fcd045628884c48087010c46340b58d2a32bc35d86c10c76151c05a410f8f8a25ac51d8b231202151c29c863b0d2602d63ec82f50136072a021c8a50156010c4e788f703861c0405a84190f8a240445b82c3126902d645b80b5021d010e45288f7001a04540e1870106ea10643e2891f0086233c34b89ba822b0ecc02188ce821f1c041ba81c319561f14480891f1512242c657820b0422026c38f872518f61a540eb89050a8e25aa05ac3bd07760dd41578405125602d206cc6110177084c2ec40b59512082c544821118c902ce00688e281570034044409d8da2349c384874e81131b446938c6111c602163a788f080ff0ec469f86ef0aee1894197404791ee18441098dde808b0274485404387160b5c53488e28083106448c85e08073085c65b400d8002003447c4015802a37e444b401586e60db4441400d802a003401c836f11221974381800114aa00341ab86c90abe0db46a786c680730054381865d001a12d408580390082010c2ac8046808700046938a55001a12d4085852106ae197438186c70d9210e4291861f0a2e17d42db40418002295400683570cba1c0c36384391a4e12d402088cf164a0d7430b855908c6166c2dd40418e0619740008a55001a0d5c36386c9087212d445b8acd05ae29dc1778ba70ae500e600a865d0002295400683570e061b242af86c716560054006835702b6197445b8b81159a00e45e7835b119d00e60ad865d17020b5c34c8300805f039c3b1401591ee005403f800c802b005400682e7164e0ddc1af88cf06ea02ea00ac8f7001a01fc47b800d06be233c059800c801f00e4110802e801b000447c800f0019004e3e78454801b0034020801305ce12d408588290026010c00a88eb001a190c32086490e1201141f580b5119d01161f884f700f6042c37886ef065615dc31880dd15321804509884108821fea021c01305ce005408b4013802622da00ac015001a010632e88f6802b004c25a810b1052003432386410b79004e330800d821601540098015008212d40858047001a06d40538879008623da009c0450082022404285450a02134418480a700261f140e388b68027151428080a7036a003420a88b700f6071c52b8825002502260068041036a029c00a80850a02010c02280011a120b54693815b096a261447b8a550b76166c27184e11366303c17785d50d8a117c2b94085802a23c2022c5030112005402080a7036a00340228545014e06d400688b7118e37940424045808a22d2044c0150082029c0da800d0a0602ac02188f711e2231c339800114aa349c05381b5001a037c52b88cf0fca1fbc1658088808701d402140ab8a06010405381b5001a000437c80431a11004e2f280130fdd011603d80ab118900560008d270e120054278868c802b0054268811501b20004085810f11ee295402288cf016a22da087c11501b20104053854f116e07b4087411581b2010400a82d50002349c05382e917321d1a06fc38d1b3a0fec17786c6810b0b0c55281c70f56021206cc709008229dc46388eb01ce0ba2021c54f0832010c30187c48113245c39880850241010e02184188083042c02a80410e062244020800114aa037c08c808901b212d408588cf008e188c3d28929127e1e743db82c5061202b400684d10a06045429a8ab31516127c1a088e11ba623c208cc67f07260fac08c41158a06150446786230f4a24a449f879d0f6e0b142688309015a00344788dd316e623841a086391bed011633f83eb0089) (ReplayFast.packedGroup 6 0x22dc44888f1012e02f42b4855b058613e42bf800908c607c42f5816b114a353c1ce86c682d7084c1bc812d05f210cc21b879d17ce25ca0b1c6a30cba27ea061c2db0186373a0b0c641153d057632986a70d4a056641b8462802f005c1788c64829f269464541218e1e1c0c090414b8d2e24f2005c6fb0015051e1bd800a827f0294695413d8b0204fc26e89530e8504b64c682f8824304f446e411f84be05ea08cc1b7101d044e6a6844719f9043e0108058820f1a4c30486b881bf15fc26e40678cfe019a05fc2cb0f7a1ecc18b833f044e1e6a059c6430c920f5c6a140ab879a0d040c686de81530b14109836105e502764d78b0481370e3c65a82511ad902062808db480ff144c291407587960cfc14886dc80db1aa4364405f8a0e30e202dc6b11b350096119802480b334d409a40578332041a028c1fb03fe0ca2023c2d50651011602d862c802b010c00a86d10e0602cc6f7865d0d46097c200805100ae233c47d8045058a02744bf889111d62d5c2c280a51542011c5528d190f3a240c1d8803501ca208c3e386e3068e1052022c6d10e0602cc6f784010d46197402b88fb02161714463889111d602ac0da80a509f6011202bc39118ba1b242ad8b2a80a3010c00a80510bba22da028c04300fe22da027c82d0bc5010e059840100da013c02b89e100be010c47b4047858a2a8468c879d01ba208c28e8326808702742c288cf002a097c03a80bf0086043c368801504be233c04e858500ea02fc04080430152025c0e188eb008e0ec432f86d11a4e233c34b82c50d16111402c86550ca61aac3568329147e014441b823d047609f2040c043013602a4693810b13b6197c69381c30d2e23ac023844507620ed41db808101ba308c39081df0e3e107c107883d0f89020603d83270656089c32c85e70102044a021c1c3124e240c3e3804313f902fe04e88f080bf01b402b840113c202cc02788f70da2349c4bf8bfb0dd629142bb850712c6040437c84a7119e197c04e80150802042c34b805f16ae23c405f850512d102fe29a8beb0011017e3688d2712fe2fec3758a450a0e258c37c84a70cbe02740898535021a025c23f84cb0dd20fa4010805f02de02fc1908b13048a0acc1d140578166013c3688d27013a005408586af05ba0fac1f3829b148a015c54c884104aa18c458a81a70b3a17544a840578da2349c1f58a450536027432f8507094e073450485d515ee25d2027c06d009e233c02b88c711ee01d408c81c311e1016638081c300f61bc437785770c4a25a42f18547104a247c41e877f198e083c5f3405780da013c46780df0166197c00a825f0e1214444638059021e158c0ad840113c2016404b80a9013625c426384ab09520fa408f81ab11ee015c475411f82ea299c2e541198766011a02cc0830ea1013e036804f01be02cc04e88f100b2043e0528890812b196432b8aca80b3231c2008ccd00b213ec475404f8d5e02cc00a8401021609dc1c7810f0a22073c04a80090442013c6b081170232118c12a827905760fb44174119871e08840278d61087e15ac007880702fa27b40314095871e0b9404a41178aba34e2087c015016609dc32f81cf16f60e3c13b8221009e358411b8b1307da018c22b814b15de30fa02cc1c300b2020e07388ea80db02cc3688d27002a042c041810f13b622dc6c7806c821f1b446938507094e25fc5fd86eb148a022445b41038a0e197c4a5408391ee02cc32f80150106233c5fe8103013a043c0ae807516ae2ff446383b3059610643e18917077d043e45588b511660ecc16581c30e022aaa081c10b0b89020e2908014810314d454e882480bf013c3688d2700de32a402f815900c2040c629823d064d01be1708b0880db087c6a440578766174c3d589011b1a0b0c34b87b9067e07d438f878d0e361e5c1a08a8d050e093c158845900ae0fe2020c3b30081017e02f82bb18a501663cf890a809708840254047858a1a5c1b884190f861f143db8901123e0cfc1a089271442133c35d81f50bde020c28f80a90ff1010e1db83b5058a272c1d58aa4806710dc019806e802b010c04080b300da0c2400a80470e061b4447b8c6111d622444528059116d011e036810b0cfe010c0598081002a276c38186f911ee318444888a51b1e18442a58c48802b19fc28384a717f61bac5228089002a1c0c36888f718c2229445b8611008d022616a8d8f1b9d020604080b300da010c087867f013a16145ab810b13b6003404488eb1bda22444528373088a045c45b80a504260bec125879d0f4a1e8c01a87f1104624fc4868ac70dc6178c08d85d905260394305861312f1045e32f86a30cfe027436882d51b1e3524077823b0cb606941778201185e17f42ce86ec821f0204059806d0cfe042c4ed804306121b4400688f70112224445286110e02152c08b8d8f189102064bf80b280b302940da837309f61c042a58059140e02044b2410d899e24ac493406d80da010c44888a500fe231c1b980df015622dc47580a505862a8c69540df82161714059407f8e0619743688d270d460034463852311c63794278850701be23ac467807f01ce11141658a730f5e1ec43ee87e115ad024618a85e680db23dc45280ab012201b4463409180862242036c6110a960dcc38086c110aa206c42d8731036a25ac15682af0a0a176400e88510bae)))) (q (q (ReplayFast.packedGroup 6 0xec400b8d4f046e0804011802119d1008e3318201118e008445b802306f2016c4484023858624cc3ce89170ba623ac2538116802f20fc58283b104c217ec2fc8201118e17dc23084b511ee08dc32f8021116e33a400b814d0126224432d80a506fa19e40418758802f17ec2fc8201096a20fc58283b1046e11840108ce9116e23dc04e8065118e23e430380091b3607c413b88a506f6005c37c8c20802f0b0c348866f1436213c42d891712be1e9c2f085ab0dba0bcc48580e30526005a010c94d14d2366a007c8d9001e008c23085f9040200841a9834b0ca2196416b83d9005623dc1d888c7000612d446c8237021633a4082802d11e235343a7402d91f219bc2d286fb0b3e004455a88ea8057008c2fc800f00420d4c16b88b711b20d2c1ec83b111f20804463866f08c212d435a8d4f00da16942cf823719fe33a43b5889106f2029448587590f3a039c48b88eb0a0e2862010c8d9001e008c2308003005a1ad4010802b02ae065c0d0804880db198c47887130ac201b2024c8d919fe10a2015c56d01a60452010c461005a353c2fc8201118e000c303842f00560084024805b8e221daa024c4611122016c0ab82c105ae065c0cf88b704260de42ef88210f4e0bcc199813110f500b6024802d004e187415c82788093181c2fc8201118e23dc11288b7009223e4348800301ae045429a856311e2360435c884f0fe2257c0a986490cb205b447c866f09e2141c28988eb10f6039c22280de82a723dc2fb85f9160a0ec436688eb094e197c08bc6790cb504564038d5d0139035e230805b0c92196440384cb0a2225d2024c461000623e4069802b1122016c1be86590446240c42a81148047003c46c805700920d2c08b80230052035c22e815302fa188206bc00f11b2015c024834b043e089445b811701a6000c00d846302ae11f40cf80d70402192c39d40d791ee034c448837d0462181c06b421f890a087a08bc34b0462045c3248659100e20dc10fc52b08c5045e1a686430ca6087a024c225116e0ec44d783d50492224406980491aba045c2428462844b001416b8d8f0cce0c14112861c8493231c11888f7096a23e430382e706fa08dc67480a512161d6448180e710aa23ac2538114846f03a443d417d936a09e2007c8d90bf6003c02bc66303da15a42ad8462801f17ec46c8057001e05f42428d1082fb034c2fd82311aba201c4d78d5f08c612240be8cb504a2187202bc5fb04620b741ea821d00ad08c6240861a8437363c333830080af000c10d84c70a26015a10dc003019a015e1ea85fb0cf633d432f873b053a017c02b82710849003e44888d9001e231a06bc21b01ae22da10dc0cd10f6197c02f88eb118e23e417382230f4a240c674893f10aa04fc08a88f11a9a130c2e341158cbe1a4450d86bf1b0214d408a400f91ee17ec47c86070c3a186c128827304e209d4424848508fa086c45b837d001e240c42a8a1b0df23604288892f0ba1003e242865f0446201c0074223812e03344858221866621ea007c837001e194c4d7806313da109210dc2d70da9058e467821b02c5087e41b861a82c723641ed86d119fa2bcc0b1861d0da21abc1ed81b5043e0d2c0d18c40843f0f6c138842682c71b446938163087214a4231421d890a2bb210dc8cf11b20e0c1c3861c843333f467942158a1e1d6c346420d814a30320e3c57f038d082e1c3818908520afc4d7414f842618440a742058cba1a32100c3d505ba0d320ffc39d1a5907f62bf87f112be136436680dd07620caa0fdcb1d121507e62a189b8825721fc09589a083eb00e43ec416582ca026a0f7c42d08520af44d741ed8d520e1c38886c883af0b8c212887f03a208c412b82ed0c5e0aa2005c37b0015074e1c38cf2839f0e141ea8daa839b129c28484c88397198416b86af094e196c0678c831a0e37d41818cad12ea08020e3c69d12f9070e15b8426837f10b421483df15b906d6693870b0de105e61c7809b02f106c638085430365005602a8014833313e424885ac83270b6410d893a831b039c03d87e50fe2323a0c4c42d084e078c4d7410f8dd2132c001810e82d71b341be8861123e1d520a2c8a5072a051417e40e9880205ac471865f0a2631dc0748cff19f635340c488eb094e19e44b184e501f6062e57e859e8313144c63b88f90cbe1b344308867123e1f842bf866b09f2111426b80df093603746198c810dd222440c0c0cf0eaa0df445b40e98a2631dc47c865f123a25fc63686690c9a19443278d37016e1ba446388f711d6111445b8097019202f434882c3112200241be81f10302062c0748759031a20b441287a710321dfc17c8d230412062410386270c12091c3bc418d86fa0b0c34884450bc6189c0c684a509460fcc09682170ff206245f3881b0aa22c2a0c6c4450bc61a44029877f09f21fcc47884df03ce15dc36b85cb0a6a251a0c4c4a509462f9c1f9818881d30b0c22280eb01d20c3c485879d0f4a1e8c48b8823127a1f5448685e309a6128c6918627143e0fcc508418b85861114371831d104a20ac41380e910321dfc3ea88631a46134c25184d50e361b9439a862707e600da0c0c227046208fc18e887f187505fe371891b0bb105ae0b588e282f72e0c372416b8cba1c442898c77123a25fc63689f111f21944327864b1a6e23ac46380b713de0a7c37487e7088a) (q (ReplayFast.packedGroup 6 0xf5451a8429056e1c62048c0a315a5023e327865910fe078c1ee8ae481130e1c0c4408395be10aa036c37901d9015e2118add00a303e4193404381f2018a020c36305f1006e2838679094e197c4bf808317f6069c00d8051018601b446c8c07000223e43848c610e06166c375850500ae21ec06781cd0806132c37482fd102610fc0b78574803725fc00d8c7d10f60104368870300aa010c67e404192fe23e42df800119f5006e2838679094e197c4bf808312962fec07d801b11f2000467d818a8037197c33c850712961c5c04180fb116e2fec06e897f0df2231c25386d10e121c0c373859b0dd633f468484bb06e201046568beb1976025c064800904261d4400d8089114901061b888c7058614d40d988a50082025c0668a310ea20024044c8cf04a620fc1aa4041918e100c265847f0dd2204c21f83e9035615d4020816f190e3584467406d97f619e4253850709d6069c2bb865f00a2030c4bf88d9180e1be400088f91a12318437587bf00ae040c0e580cf119e073420186970a6a204c0d5896880af291404440518cce141c5fd8c9f010631d40d385bf0b3e324c29380cf0399013e20088a5131e0e6c120404b896a0374028808309e2144c28888eb10f623c407280e701c2231c34586850e7637b42228057119e22440db804b11ee01b447c83e100aa14dc4ae8ab70c4a22dc452804f0f4e02a2036c73b119e1114017808b00da1fc44118ac71b5e179c2f1863d044e189c193832d15be0b5403288b70e4225e40528363007210cc096406d888a022c34e81b70f3a1f3c40580350e4201b4313817b07620cac4ae82c1116e02941b1803905f1022e34e83cb0c5605ea036c06d0b5e123c4bc84a3158e050c3a687f280db14ec2a48978806b00d454d404b912219ec39d88cf11e21ad434b836b0a96012c47c8d81005e25a2025c9a10cf626cc39d83e106562574193865505c208f454889b1001206741d780d116ba012a02bc08311d62f444cf8d0311ee0e6c45b88a50c22084c0bf85d9044e205c193895f07620f8436688f880a3238c06e808311d6197c028864f1a4e19ec46380e710f608dc6408c3307920c4418a830d1122233c32786510cbe1a0c37480b70dc6025c45b882d0f4e0bd41ab8379002e2292028c0dd0106197c6f688eb08021a3437c8cff19fa353422284f90afe014444880570116116c03640838cf2141c4b1406d822221ea028c57f0cd61a4437c80dd088a13e4036882312be1b7c41c86db0762189c02888b712ba0244463406d9016213c628893710f606ac28981810265017e1be875480af213c405844519fa35342bf866b19fe1a4446c86f900da36bc21880df158e126c31e88e301ba020c3a286bb0a8e0374471815b011621ec073805700bd022e2898c808107056c46c8357011e22940dc88b706ca00844678007023e20fc00480c11b9501b60ad880b0fca111467e8d4d0afe19ac67f869111b21be44a988630dbe1b6c03683b10c4e022c1ab808f114a06e44c78db9116e31e443d8bd50106238a047c35706f60da445b88cf0cc2381c516408b99fa33fc348866b0df235342bf895310c61b6c31388d910161b7c0368839109e111408988e30106066442340838afe1a444a988631072202c3e785350a72151c041897910f62ee424885130192375c2294075888a353427d8cfd0afe19ac67f869111b21be408c8365058a044c31a808b1016213c26786bb0a8e015c06f87fb12a61ef443180ab00ea1b6c313808280af2244222857f0cd6037407388c7011e21a443287bd0fba2eac1d883cb064e015c11386270bd1023e2bf866b10721b6c3138056811733f46a6857f09f6111433586f912be071c22d88c6810715fc3f8880b0a72151c4bc81c110dd01b61e883cd00bf231c467805b8cf620c202bc7cd11c613e402b85b3092225e4072818f046d015e06e81ab03061d040e0887b0a2631fa028c54b09f215fc1be880f02d61d5431a8185037637ec42c402f8aee15fc5fd88ea805b0f5416e8381145a014410d402186ca0084467402b99fe2a3c6a64023801a1be467f80811a99005e0f7818903a226d2007c0cb0d11001e0b188cf0046197c46c800f002e186c47b800f107e00ac45b88d9000e002447c8485090200b4278805f0a261444475887b11e215fc08c889104ee1872016c481090a23dc007883f005622dc46c8007001200b447c8607098a30e40b084c70ca623ac04b802111b21a3437c8d4d1436213c42d895f0f4e1b3448583b1118e0d341018cf480430df41bd889104ee2292003c83f005622dc016801711f2001c2558021095623dc25a805707620f5411b88c7005e118c31086b306a609d402d855d0aae2244478837d014a37f43aa405b80f6210c0bc857711220df405287591216039c3ce88eb12be164456188f0805f12ac2428481106e017c2628097018223ac2788511112200bc0db88f080af12ac10e834f0d661d9c23188f1090220dc02f84c5018202f447584f1112221ec024c57f023100b600b883f0cbe00b41ea867b1aa60874195828d095601bc0478cd901fe1684240884308c500b641f80170cbe00ac25a8ce910f608dc28983b1043a250c004861d04ee0ae40eb402b85fe2534063825f0c39008e46788d902c6003c00b8056804300240aa808b02b1005e41f84b508c217e42fb85fb160a) (ReplayFast.packedGroup 6 0x192c33c867b11d6231c3c1849d0792238c11b819919d2034a075c6d102521844109807b01a320843fd88f7008213c45be88e301ae141c017804b01d5018603081d1109902260ac80888043008400440cb94fe057440b40b5858a034204fc7010a9606f41bb88510b6a183c3048815101a1e9c48f8a0718be027c05a40b38e02152c0de87890b6218e440587f102d9028e13b816903ba32d404d8165016609440a681670196028c40384cd0ca6065a094c8f90002236207fc6910df606dc2bf84fb199d034e09f80a51ae5017632f80e301ae034c07f81510252131c4cd84790b4601740d1817702ea0e6c6b3416b85960f24507415d8ce211143f8882317ba10c2059c3830165047608e887f07c6070a0a1c0e3010904c6071813082571c2c2ff8240823b10a40c7842c81ab1c4404940378fa61f7401b40bb8942127c4824037825600dc39b878a808b179c2f18293168a18b402288350afa1f32057c3610d3a1ef40bf80af06ce1a7466483c10285024647180bb11b20e7c048871102ba03245e88221118d02461cf80d4800b001404840bb81760e7c46c40bb91b202ec06ac6630ada22dc08e80d482bb198c2b686cb02ba278a05dc8d90ada229403c8711119e1b2c30380bb0f4602a205dc90d0175035606a84cd100e12ac603893a82b3067c105415382521bac0a9411d81aa199c0c982fd023a028a09bc691033a2fda098c0d3085904ae2f185e7052608ba08cca2d119d0446280818d17a903f61cc865d14861fac4868b7d14fe082430389870da903e61f0816b0de619543558631054a0ca207ac7bb0f6e206c42785d708da1afa074c627049a17cc3de8a0e81b70d5c1b2842507aa233a068c361042604b2063c6090c1e07d2024c4fb009103063d1890d0bad023e69787470412330a034c701177a07e2031c8eb0a1e23ac57d808f00c623ac340819b0182297c32384ad042a0562031c08f11d603f409b803d00d20c1c11a80628183023c47580fd022201a418382350182018e03181a915f5030601e8119026d023e475850f00d2292202bc02911b10146068867f0dee2c543558a3e80871a842518c2880831c44102402b858a0102014c02901fa268402b887f018100a602880f9005204ac56e80c713e2144c27880dd0056082402188e3088a2b5457f8b7c808700a4095805101f22b7406380e501ea00ac104818711de301c21a88b30bb6207c40d892910aa296444681cf17a2233c47688f50df607e2014c051005608240218029011e078c0918adf0cf62b94324847f11d634bc4714043848600aa014c043005604e404b805101f22b7410480c70052032406d88ef1a5e239a06dcb9f026100a6028802b005203d4602867b005600a402880f501b612d40048a45076203a2021c13900a2010c192802b0052025c02880f501c624740df8d0d01b605c40a88577026323ac09788e28087038c021405180a2015e0158239007a2b7c1934051934221fc098802b005219ec5f28a6280570144475802b00ae06cc060c50f026d020e3a388e280a300ac028822701060ec456f8619012e1d1c0744083835e00ae028823500560302028c02b00ae06fc0418add08420142060c0f9064628bc0314057833e0302021c1b5085500ae38588f901c6100467f868b00ae08cc11a8043034e21fc0c888eb0ce219ec04b840117ae238c279849d005607f43f241b5997e2b720c8c0fd18060642021c87f016e010c099405780ae09140d9c03d15be069c33d8ae4835f069c33d832a82af149c0ab41a7834e06bc12280c106420c7c215868b026d06be328823d1981069e17082df1bd5020e12280c1007a020a075cca111d501c648187c70f3a245c2f085ab01d6105c20c828900e2077a0cfc2b710fd04263948108822f1a4434e887d11a2045c1c08992822f236c6038a2d11a1045638981bf022e045456e8426833b0ec44d78ae90dba0c5c03285ed05262d120c0c0e3030101e632e81ec80ef0e0c0f782b901262adc4d7807700f209e4498824482d305a404d41918d022b7c5718ce282bf0644149815e8333198c07386c48207040c07084e4832f26bc1a6411795be045c0df41438282050c482418f87ca2b720c5c42d03130a0c13d8077139906161cd88be83071a5c4964181870607bc2138117135d04761cb8b3681e30e6417e406b80f60b1417a879d122e2e8c52e8a7301e204741e2806b03910486388812082ff0b143d387bd05f2332419f83c10422050c0a08b3482fb0c4c2f3417b819e144c32f810f08fe35220bcc67901c21a3209ec1af0279022e338808a81571a7405540118cea00420b7c33110bd00d6282803482db19c46d7413f866604fa074c10b01d1037e33680de81e30ccc0784015821600520b5c6d10369058e19985d282c30ccc2b241598b4a167a0abc5a50b3905562e788f082a7172447841518b9623c2094c5d111e104660f288f0822f07a4478411583aa23c2089c1e711e1044628688f0820b165c47841038b2a23c207fc56311e103b60ed88f081cf158447840e58a2a23c2071c71511e1038628588f081af144447840d383c223c2066c48f0a8e16d200bc383002d032e1c1815104f1031e38583e10855030643f82350252268205ec2b9072a109a01fc42d196a0a8c01f8244813f027c01c40b783c6160a04ecd3d0bb1024e354838703a6))) (q (ReplayFast.packedGroup 6 0x6c4638029001601544f888f910f623ac33d84fd009602142228033005e1ed404587f30fee254c11388190fa61f7443180350bc6189c02188b7011a011c47b4043888a1a7446382c51a4630a402184a50f0a07cc2ec85db015e11bc4528979030a0f3409e8890801700a443d867b0802014c44880fb17a2018445b88f7058a01740c280850016229202ec01b00ea23aa029c02910f6006c47584fd0096100422280530df233fc67680e30a96037c0db810880a7006c475867b088a37b4014887b09fa012c32f8085036e00cc3fd89530e62218c106811b116e025c0468bcb11ee08ec023cba1008e23e41d886cc806719ec26e80df0aee03e200ec8e3003623ac025865f08020c24165805d1bce224400e8d2719fa23e4042868d123a0154278887b088a32740db8c23045a08ac01980530e3e050404c84a5010e1fec47f4053878e04f4390401d80ba224416588e3003623ac025865f07921a7411b806f06d6024445b809b14e6339c11384fd01fe038c04280d70c9a194432780c300a608ac6e78c071b1e0bfc1038395048e229419f8611003a03a407a8be681370f2400d88eb0f561ebc3d687b90fba218c0b586cd048e038c04280d70c9a194432780c31b9e301c37189f91b1d024605283330eb101be00d88eb080223dc67f808d116e058c3d4806e811b12c41cc894d1b1e020660380f080df04fc04280e701ae0a6202ec8e30036012c32f840101f6007c45b833300c20f2436787ab0f5a2404431805d11ee33fc04889e3165a03aa02ec927012e1b4447586cd00b9018607d88b7080233f447c8637009e23dc1098611122202a200fc87b0052231c00f8385119e0184471823718ee13b2030c01f070a233c1cf88f701f622dc1cd88a506ae21ec01488c70586013634b807b0c22084c21a809d016a12dc2d3401f90f60764200804d003e018467f8c2114ea32cc570806f056e065200fc1d901ca038c6108a7515c2007c0374061825623e434880fb116e013401f887b0052231c16181d902b6150c37d8081119e02341bd84470d7a23ac42d850f0f4e2fc404b8061016e2b744d78424811b365445282771b7200244d780c50d1602da040c6fb0a861a44161807b07920d940fc8447109e215448b87b712be1fa41a0816b015607145998ce703ee294c050871c80df03ec45b812b11f207642008d95184232cc46782b915ba263c0d081a9090e025c0378d6511ee197452688eb0afe04ba037c0e502aa054423d8498809b21ec01481d911c608dc0648513076202dc09981390036212c58c803b090d00fe001804d184200fc43d8cb303b202e415c814915b900fe0268a750762267c4638d950276233c09588f902b6100417380ad19d200fc475806b17a60d84037403f809a267c1738ce9015a042c4638d950276233c53a8c21000604ac47c8401010223dc32e80eb0c0e10d405a80c1131e0bdc104803e810329d41d8899f1b2a04ec46783650e66037404086fb0262038456e810509cd02062008147010201be4c78130809b04ac47c84010df233fc071804d06f601ba026c0e3080233fc37c812b11f20134037c44711d601bc43d81d90172143c07b813280df150c3a288550fd2213c4af844711d619e417380ad01022f0c674806f02020ec4277404d8802263c452812b11f233fc34880e30a861be403d82e706ca233c0a6809b084a036c4d783d907ae231c026877d0586025c05c808d10f61404674811111d6047435c8607127209fc104834903d614b43d58861026d047633c842507621be4427868b1089003600688d901f622dc05680e30a0233fc2a18ced0df2047442a87e9149d047634887450d720dec303811f114903ee33083971a1d02c643d800d19fe23640718ced0df202c445b80fb0fd221545da8755119e0dfc31f40fb90f6029c00688d914ae038a058c87b014e003446c80e319fe33b402f88550fd2295a02bc8d901f6015c46380b1022621543f48a58816303ec0588a590fca1fa43f8885500be23dc32e8a4d11d615fc526843111d502c60588a5901f502c647c82c301621fbc3d3811d06ae0be410988a5073a005c47b8093119d03e607c88f8822733fc02f8cec81f700a407180e5022602c421a80fb11d606b409784f5088a1fac2bb87d3091a055207dc0e301ca231c16181130cf2293425780410c8a192432388f7020613ac1be80fb025a2b741048213085a10ac452838307fe332c1518d05001100de46c800d10f602c409087ef0fd61e9c0b788c700c6243425a807b010610d45be84f5088a348c0f980368243153c058867714ae06b421a88eb097e126c08140d388020ae41c181810eaa33f447c83db084d02ee10988a506fa1fa442a8093119e0e0c0c087550431024e3f488550fca083c10b807b0d2e0b144cb893d0c12183c05d40778fde1e9c00688d9096a0294173865d0242024c1ab837906c617c445288cf0d5231740ff821f146a231c6748a85041201da049c00d11b212d409087eb121a1fbc3d380a502c2231c04988cf005629fc10482130c0e22944c7839d156e06245b540af8da204a400082130c0e182c308861311ee33fc32e8483119e0b14075889101a61e9c057802b079202c405288c711c631b443d40eb873e32145cd86c681a7181c36881290c2223dc24188cf0d3a0b141b0800119fe084c03d82e701d6) (q (ReplayFast.packedGroup 6 0x4a433088b7006e2244323864311b2005443d867701ca31840768139006210d408188eb02ba13d42228012800b000c32f88e30002001c0948661116e00dc448864911b2005443d8677012e02e406280090016231c03189b3148a001437a81270246049429a854302a601f4047400b800e2364094801510f6000c32f88e30002198445b8037112202e40628009012e0dc4323867706620b0c17a890310aa002c00c810311d5002e1b88701036207e407988a48007000400388d90252005443d86770016238c00d891d11d61be463084f9001e22dc1b88003012e2f5c0648891037a152c00288c706620b0c0a7809f140e0bd424887c5120601c420f88550809001604b823313660b7c0d28067024a233c0128d631149000e00388d9000204a400a887b0cee002c471801b001e22dc1b8891d18c21be428980111a3a1ba408784cb0806132423f86070c22000c6198027197a055c45289eb04fa001419180508023001c46c8129002a21ec33b800b11c6006c00788b7000223ac48e8c6109f2111437c8ded0a26196424d8011118e0fc437a8065007a04e409a81ab190e037444884db0a9602cc3f987f70fe2247c3ee880b020e033402240118956126c32c865706e20c2419882c300b2053c01d823f048622946d38095119e0ecc34b80bf0f05003e06780ef02f5002e00381290016318433b88d9002a21ec27f80010a861be400782150e2e143c4638435002222dc60387bf103a2b6c308880d114a06e45f78961119e15dc4ea8068802310d427f854306e20cc4114881d1686031c0b9400f800e04a40058c6111d637b400086f9001b1114279849d0a8610d425c87e50fd61fa43f888230fa6243442a84311422114453f810708d60112005c001000e2364094801510f619dc526868d11d637b427880e5093a111421a87010a8612e43f287eb0fd21fc4411815d0fa62154218868f1422041c0f580448003001c46c8129002a21ec33b800111ee342432e85230d4601fc52684f111c623ac24e80cb086a181c0ae89c10fca3512003c401000e002c43d801f1122015c45b8661001a23dc1cc84b11326003c040400d800e002c43d8401003e224402b88b70cc200a446386b50a9e003407280e302f231d44758ded11f2127427a8d2f022e10d425c82090fca28b4039893c801b003435a8007001621ec200801f1122015c45b866119da045c37c84ff086a153c2008057116e00442608097028a0dfc2d340118fd61fa4486885516fa2ed41048118801b001c005801f1122153c43d840100ae22dc3308029118e12d45268de511d62f1c24e8445086a26b425c82090fca28b43f88823119e136c0be814a8017002c45b8007021603ec44880b1014e198425a800d11ee153c008817911d637b427b849d15ce020c0978445086a1f943f58a930fe2208c3e9860f09b6178c508815f08a1004600688f7001622dc003810b01f62244058840114861fac4868b7d14fe08243038611114a263c05e83950315003600588b7000e042c07d8891016200343f287f101fa002c45b8399000e042c07d8891016219840bc811511d63244463400d801622dc003810b01f6224405880a70cc203f40bc81ad11d5002e003800b001a004447b8077148500460068007001602b452b800b06fa003400380ad021610043f787e90f4e21540b0805f118e23e402a806d146e263c05d400d801a233c003800b0a0602b421a801111ee153c1be84c10fd61fa4486885501a603644524011815a01dc4c48078801b001c085800b0162140c05682e706c600344528435002223dc03b839d156e06b46fb8115076223ac24d88c719d21d6433c80e1162100462a784c10fde1e9c049802a801b001c056800c8017001c05682e70802224400580e31b2a233c1628011118e33a400b836100d623ac33c80e10082013447b4017880222944c7839b026100466ca88cf000e0614452800d886a02d2005c007015a0b9c085800b119e0034674805517a223e447b86fb0a860d940fc88550fd2294a006c00b119e0b1403d80070802003447b8cff0cba0e7c075812b14ea23e41d8801117a2353c46380a904262f4c3d388eb0cf20342008c6a70e0d003600588cf000e02b42a18365021a060c01186fb11f21844027400b800e140405682e708020e146ca803f0df233fc2a1805b118e33a40fd800d0041001e20088e30cbe006c475800b119e0074463802d116e0b0c00386f919fe33b4071801719d2004402483b11122051c1c28401114a263c0518424802f001c67688e3003623ac071857f0cbe002c467802d116e100400e8de70096007c4488113109e1fc422284f909b9001e00e88c711c6197c00588cf005a22dc161801b1b2a2244003887b0a26247400b80890c9e229447b810f06f20364109809714d5001e00588cf1b2a2244471865f005a22dc052801d19d2231c161801b11d6012c200802f000e120c47b837d01220ec421481ab1a3100be00588cf1b2a2244471865f005a22dc052801d19d2231c1ab8387070623dc452890b0f46243406c402d945a0e044a68c06803b002c46788e3003623ac32f867b00520354016883110f623dc45b889100a6015447c80490285002e471801b11d6100400e88c7005221ec27e800b00aa23e434e80330df233fc071805d005e22dc6818891036e152c1b589688067) (ReplayFast.packedGroup 2 0x1865f11c600040048543000e236438080050252198445b803711220dc400a887b09fe10d456d87c5101a21cc00588eb00c6143c4638331180208a4006828508361c8442d80390f4e3632006cc871099002e000800711b2002438080030cc222dc03d865f001a238a004c0050006197c4718001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1647815 : (runProg 6 (evenMask 217) (s1647815,get4 s1647815 0) p1647815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h60 h84 h92 h116 h124
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u50 := (R (R (R Z4154 u56 56) u114 114) u120 120)
  have u51 := (R (R (R Z4158 u56 56) u115 115) u120 120)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s1647815 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3746,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z847 65),Z1606,(R u101 Z2742 101)⟩,⟨⟨(R u1 Z389 1),Z3961,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1127,(R u101 Z1937 101),(R u121 Z3041 121)⟩,⟨Z535,(R Z1337 u92 92),Z2236,Z3280⟩,⟨(R u7 Z707 7),Z1527,Z2389,Z3479⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z902 84),Z1634,(R Z2803 u120 120)⟩,⟨⟨Z450,Z4009,Z450,Z450⟩,(R u71 Z1171 71),(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨Z572,Z1381,(R u37 Z2291 37),Z3323⟩,⟨(R u71 Z745 71),Z1543,(R Z2433 u103 103),Z3566⟩⟩,⟨⟨⟨Z259,Z3837,Z259,Z259⟩,(R u116 (R u84 Z1009 84) 116),(R (R (R Z1759 u97 97) u100 100) u114 114),(R u121 Z2930 121)⟩,⟨⟨Z473,Z4041,Z473,Z473⟩,Z1235,(R Z2143 u58 58),(R Z3184 u58 58)⟩,⟨Z605,Z1470,Z2340,Z3384⟩,⟨Z776,Z1562,Z2473,Z3613⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1088,(R u101 Z1901 101),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,(R u121 Z1277 121),Z2197,Z3235⟩,⟨Z675,Z1505,Z2367,Z3434⟩,⟨Z800,Z1586,(R u51 Z2613 51),Z3675⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3757,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z864,Z1610,(R u50 Z2758 50)⟩,⟨⟨(R u65 Z415 65),Z3965,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),(R u101 Z1941 101),(R u124 (R u116 Z3092 116) 124)⟩,⟨(R Z545 u67 67),Z1341,Z2253,(R u124 Z3296 124)⟩,⟨(R u7 Z716 7),Z1531,Z2401,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,Z928,(R Z1655 u92 92),Z2821⟩,⟨⟨Z454,Z4016,Z454,Z454⟩,Z1177,(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨Z577,(R Z1389 u92 92),(R u101 Z2310 101),Z3333⟩,⟨(R u71 Z751 71),Z1547,Z2439,Z3572⟩⟩,⟨⟨⟨Z284,Z3861,Z284,Z284⟩,Z1028,(R u36 Z1822 36),(R u121 Z2934 121)⟩,⟨⟨Z479,Z4048,Z479,Z479⟩,(R u57 Z1245 57),Z2166,Z3207⟩,⟨Z626,Z1488,Z2344,Z3390⟩,⟨Z782,Z1566,Z2483,Z3618⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3886,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1098,(R u37 Z1907 37),Z2999⟩,⟨⟨Z509,Z4140,Z509,Z509⟩,Z1290,Z2219,Z3241⟩,⟨Z682,Z1509,Z2372,Z3443⟩,⟨Z804,Z1591,(R u51 (R Z2620 u49 49) 51),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,Z881,Z1616,(R u50 Z2771 50)⟩,⟨⟨(R u65 Z428 65),(R (R Z3976 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1145 7),(R u36 Z2029 36),(R u57 Z3106 57)⟩,⟨Z552,Z1353,(R u124 Z2261 124),(R u124 Z3303 124)⟩,⟨(R u7 Z723 7),Z1535,Z2409,Z3531⟩⟩,⟨⟨⟨Z141,Z3806,Z141,Z141⟩,(R u84 Z944 84),(R u36 Z1723 36),(R (R (R Z2855 u103 103) u115 115) u120 120)⟩,⟨⟨Z459,Z4025,Z459,Z459⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2109 121),(R u121 Z3149 121)⟩,⟨(R Z593 u92 92),Z1395,(R u101 Z2320 101),Z3339⟩,⟨Z764,Z1553,Z2458,Z3578⟩⟩,⟨⟨⟨Z293,Z3874,Z293,Z293⟩,Z1051,(R (R u36 Z1839 36) u52 52),(R u121 Z2938 121)⟩,⟨⟨Z483,Z4063,Z483,Z483⟩,(R u57 Z1253 57),Z2170,Z3211⟩,⟨Z637,Z1497,Z2349,Z3413⟩,⟨Z790,Z1572,Z2487,Z3653⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3943,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1106,(R u37 Z1912 37),(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨(R Z519 u3 3),(R (R Z4149 u56 56) u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1305,Z2223,Z3260⟩,⟨Z697,Z1513,Z2376,Z3452⟩,⟨Z811,Z1597,(R u37 Z2716 37),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z891 84),Z1629,Z2799⟩,⟨⟨Z441,Z4000,Z441,Z441⟩,(R u71 Z1163 71),(R (R (R Z2060 u100 100) u103 103) u120 120),(R u57 Z3116 57)⟩,⟨Z568,Z1364,Z2276,Z3317⟩,⟨(R u71 Z736 71),Z1539,Z2418,Z3547⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3824,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z999 84),(R u50 Z1729 50),(R u57 Z2924 57)⟩,⟨⟨Z467,Z4032,Z467,Z467⟩,(R u84 Z1219 84),(R Z2138 u58 58),(R Z3179 u58 58)⟩,⟨(R Z598 u92 92),(R (R Z1418 u20 20) u60 60),Z2332,Z3372⟩,⟨Z772,Z1557,Z2464,Z3591⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3878,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1067,(R u37 Z1885 37),(R u121 Z2944 121)⟩,⟨⟨Z488,(R (R Z4075 u56 56) u120 120),Z488,Z488⟩,(R u121 Z1270 121),Z2193,Z3225⟩,⟨(R Z651 u69 69),Z1501,Z2358,Z3427⟩,⟨Z796,Z1582,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3665⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3953,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1123,(R u101 Z1932 101),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z525,(R (R Z4164 u56 56) u120 120),Z525,Z525⟩,(R Z1313 u58 58),(R u36 Z2228 36),Z3264⟩,⟨Z702,Z1517,Z2383,Z3463⟩,⟨(R Z833 u49 49),Z1602,(R u101 Z2734 101),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1607,(R u101 Z2745 101)⟩,⟨⟨(R u1 Z392 1),Z3962,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1128,(R u101 Z1938 101),(R u124 (R u116 Z3083 116) 124)⟩,⟨Z538,(R Z1338 u92 92),(R u36 Z2238 36),(R u124 Z3291 124)⟩,⟨(R u7 Z710 7),Z1528,Z2392,Z3486⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z904 84),Z1641,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z451,Z4010,Z451,Z451⟩,(R u71 Z1172 71),(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨Z573,Z1384,(R u37 Z2294 37),Z3324⟩,⟨(R u71 Z746 71),Z1544,(R Z2434 u103 103),Z3568⟩⟩,⟨⟨⟨Z264,Z3840,Z264,Z264⟩,(R u116 (R u84 Z1012 84) 116),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u121 Z2931 121)⟩,⟨⟨Z476,Z4042,Z476,Z476⟩,(R u57 Z1239 57),Z2147,Z3200⟩,⟨Z609,Z1471,Z2341,Z3385⟩,⟨Z777,Z1563,Z2474,Z3614⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3883,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1089,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2978 121)⟩,⟨⟨Z499,(R (R Z4136 u56 56) u120 120),Z499,Z499⟩,(R u121 Z1279 121),Z2203,Z3236⟩,⟨Z678,Z1506,Z2368,Z3436⟩,⟨Z801,Z1588,(R (R u51 (R Z2615 u49 49) 51) u52 52),Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,Z869,Z1612,(R u50 Z2760 50)⟩,⟨⟨(R u65 Z418 65),Z3971,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1137 7),Z1957,(R u124 (R u116 Z3095 116) 124)⟩,⟨Z546,Z1346,(R u124 Z2255 124),(R u124 Z3297 124)⟩,⟨(R u7 Z719 7),Z1532,(R Z2406 u39 39),Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u51 Z932 51),(R Z1657 u92 92),(R u51 Z2824 51)⟩,⟨⟨Z455,Z4017,Z455,Z455⟩,Z1182,(R u121 Z2100 121),(R u121 Z3142 121)⟩,⟨Z579,(R Z1390 u92 92),(R u101 Z2311 101),Z3335⟩,⟨Z758,Z1548,Z2442,Z3574⟩⟩,⟨⟨⟨Z285,Z3866,Z285,Z285⟩,Z1030,(R u36 Z1825 36),(R u121 Z2935 121)⟩,⟨⟨Z480,Z4049,Z480,Z480⟩,(R u57 Z1248 57),Z2167,Z3208⟩,⟨Z628,Z1494,Z2345,Z3401⟩,⟨Z785,Z1568,Z2484,Z3619⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3939,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1100,(R u37 Z1908 37),(R u57 (R u51 Z3010 51) 57)⟩,⟨⟨Z512,(R (R Z4143 u56 56) u120 120),Z512,Z512⟩,Z1291,(R Z2220 u99 99),Z3247⟩,⟨Z683,Z1510,Z2373,Z3445⟩,⟨Z806,Z1592,Z2700,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u50 Z882 50),Z1618,(R u50 Z2772 50)⟩,⟨⟨(R u65 Z431 65),Z3978,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1148 7),(R (R Z2035 u39 39) u56 56),(R u57 Z3110 57)⟩,⟨Z558,Z1355,(R u124 Z2265 124),Z3306⟩,⟨(R u7 Z725 7),Z1536,Z2411,Z3534⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3809,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u84 Z945 84),(R u50 (R u36 Z1724 36) 50),(R u57 Z2919 57)⟩,⟨⟨Z460,Z4026,Z460,Z460⟩,(R u84 Z1209 84),(R Z2112 u97 97),(R u121 Z3150 121)⟩,⟨(R Z595 u92 92),Z1397,Z2325,Z3341⟩,⟨Z768,Z1554,Z2460,Z3579⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,(R u36 Z1840 36),(R u121 Z2940 121)⟩,⟨⟨Z484,Z4070,Z484,Z484⟩,(R u57 Z1254 57),Z2174,Z3213⟩,⟨Z641,Z1498,Z2351,Z3417⟩,⟨Z791,Z1579,(R u121 Z2532 121),Z3656⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3945,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1109,(R u37 Z1913 37),(R u57 (R u51 Z3014 51) 57)⟩,⟨⟨Z520,Z4151,Z520,Z520⟩,(R Z1310 u58 58),Z2224,Z3261⟩,⟨Z699,Z1514,Z2377,Z3454⟩,⟨(R u1 Z814 1),Z1598,(R Z2722 u49 49),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z892 84),Z1630,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z443,Z4001,Z443,Z443⟩,(R u71 Z1165 71),Z2064,(R u57 Z3117 57)⟩,⟨Z569,Z1365,(R u37 Z2278 37),Z3319⟩,⟨(R u71 Z739 71),Z1540,Z2420,Z3550⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3830,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u116 (R u84 Z1000 84) 116),Z1730,(R u57 Z2925 57)⟩,⟨⟨Z469,Z4033,Z469,Z469⟩,(R u84 Z1220 84),(R Z2140 u58 58),(R Z3180 u58 58)⟩,⟨Z599,Z1447,Z2333,Z3373⟩,⟨Z773,Z1558,Z2466,Z3593⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3879,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1072 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2945 121)⟩,⟨⟨Z491,Z4077,Z491,Z491⟩,(R u121 Z1271 121),Z2194,Z3232⟩,⟨Z652,Z1502,Z2361,Z3430⟩,⟨Z797,Z1583,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3666⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z3956 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1124,(R u101 Z1933 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z526,Z4167,Z526,Z526⟩,(R Z1314 u58 58),Z2230,Z3267⟩,⟨Z703,Z1518,Z2385,Z3467⟩,⟨(R u65 Z840 65),Z1603,(R u101 Z2736 101),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z856 65),Z1608,Z2748⟩,⟨⟨(R u1 Z398 1),Z3963,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1129,(R u101 Z1939 101),(R u124 (R u116 Z3086 116) 124)⟩,⟨(R Z540 u67 67),Z1339,(R u36 Z2241 36),Z3293⟩,⟨(R u7 Z713 7),Z1529,Z2394,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,(R Z1653 u92 92),Z2806⟩,⟨⟨Z452,(R (R Z4013 u56 56) u120 120),Z452,Z452⟩,(R u71 Z1174 71),(R u57 Z2080 57),(R u121 Z3136 121)⟩,⟨Z574,Z1386,Z2299,Z3327⟩,⟨(R u71 Z748 71),Z1545,Z2435,Z3569⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3841,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u84 Z1017 84) u92 92),(R u51 (R u36 Z1773 36) 51),(R u121 Z2932 121)⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R u57 Z1242 57),Z2164,Z3205⟩,⟨(R Z621 u5 5),Z1472,Z2342,Z3386⟩,⟨Z778,Z1564,Z2477,Z3615⟩⟩,⟨⟨⟨Z334,Z3884,Z334,Z334⟩,Z1092,Z1905,(R u121 Z2979 121)⟩,⟨⟨Z500,Z4138,Z500,Z500⟩,(R u121 Z1280 121),(R Z2217 u99 99),Z3237⟩,⟨Z679,Z1507,Z2369,Z3437⟩,⟨Z802,Z1589,(R (R u51 (R Z2616 u49 49) 51) u52 52),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 Z871 50),Z1614,Z2762⟩,⟨⟨(R u65 Z422 65),Z3972,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1139 7),Z2011,(R u124 (R Z3101 u92 92) 124)⟩,⟨Z549,Z1347,Z2256,Z3300⟩,⟨(R u7 Z720 7),Z1533,(R Z2407 u39 39),Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u51 Z935 51),(R Z1658 u92 92),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z456,Z4018,Z456,Z456⟩,Z1184,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨Z581,(R Z1391 u92 92),(R u101 Z2313 101),Z3337⟩,⟨Z761,Z1550,Z2456,Z3575⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,Z1032,(R u36 Z1831 36),(R u121 Z2936 121)⟩,⟨⟨Z481,Z4057,Z481,Z481⟩,(R u57 Z1250 57),Z2168,Z3209⟩,⟨Z631,Z1495,Z2346,Z3410⟩,⟨Z787,Z1569,Z2485,Z3620⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3941,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1101,(R u37 Z1910 37),(R u57 Z3011 57)⟩,⟨⟨(R Z514 u3 3),Z4145,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1293,(R Z2221 u99 99),Z3258⟩,⟨Z685,Z1511,Z2374,Z3446⟩,⟨Z808,Z1594,(R u37 Z2703 37),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u50 Z883 50),Z1627,Z2773⟩,⟨⟨Z436,Z3979,Z436,Z436⟩,(R u7 Z1149 7),Z2052,(R u57 Z3111 57)⟩,⟨Z560,Z1358,(R u124 Z2268 124),(R u124 Z3309 124)⟩,⟨Z728,Z1537,Z2414,Z3545⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3820,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u84 Z948 84),(R u50 (R u36 Z1726 36) 50),(R u57 Z2921 57)⟩,⟨⟨Z461,Z4027,Z461,Z461⟩,Z1210,Z2117,Z3158⟩,⟨(R Z596 u92 92),Z1400,Z2329,Z3352⟩,⟨Z770,Z1555,Z2461,Z3582⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3876,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1058,(R (R u36 Z1842 36) u52 52),(R u121 Z2941 121)⟩,⟨⟨Z485,Z4071,Z485,Z485⟩,(R u121 Z1265 121),Z2183,Z3214⟩,⟨Z644,Z1499,Z2353,Z3424⟩,⟨Z794,Z1580,(R (R (R Z2537 u97 97) u114 114) u115 115),Z3658⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3951,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1112,(R u37 Z1915 37),(R u57 Z3015 57)⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,(R Z1311 u58 58),(R u36 Z2225 36),Z3262⟩,⟨Z700,Z1515,Z2379,Z3456⟩,⟨(R u1 Z817 1),Z1600,(R u101 Z2729 101),Z3719⟩⟩⟩,⟨⟨⟨⟨Z61,Z3780,Z61,Z61⟩,Z895,Z1631,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z444,Z4002,Z444,Z444⟩,(R u71 Z1167 71),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨Z570,Z1367,(R u37 Z2281 37),Z3321⟩,⟨(R u71 Z740 71),Z1541,(R Z2430 u103 103),Z3563⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3833,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u116 (R u84 Z1003 84) 116),(R u50 Z1732 50),(R u57 Z2928 57)⟩,⟨⟨Z470,Z4034,Z470,Z470⟩,Z1222,(R Z2141 u58 58),(R Z3181 u58 58)⟩,⟨Z600,Z1468,Z2335,Z3380⟩,⟨Z774,Z1559,Z2468,Z3596⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3880,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1075 u69 69),(R u101 Z1891 101),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z493,Z4078,Z493,Z493⟩,(R u121 Z1274 121),Z2195,Z3233⟩,⟨Z659,Z1503,Z2362,Z3432⟩,⟨Z798,Z1584,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3668⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3958,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1125,(R u101 Z1934 101),(R u121 Z3037 121)⟩,⟨Z529,(R Z1335 u92 92),(R u36 Z2232 36),Z3268⟩,⟨Z704,Z1519,Z2386,Z3469⟩,⟨(R u65 Z843 65),Z1604,(R u101 Z2738 101),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,Z1609,Z2753⟩,⟨⟨Z410,Z3964,Z410,Z410⟩,(R u7 Z1132 7),(R u101 Z1940 101),(R u124 (R u116 Z3089 116) 124)⟩,⟨(R Z541 u67 67),(R Z1340 u92 92),(R u124 Z2252 124),Z3294⟩,⟨(R u7 Z714 7),Z1530,Z2395,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R Z1654 u92 92),(R u51 Z2817 51)⟩,⟨⟨Z453,Z4015,Z453,Z453⟩,(R u71 Z1175 71),(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨Z576,(R Z1388 u92 92),(R u101 Z2304 101),Z3328⟩,⟨(R u71 Z749 71),Z1546,Z2438,Z3570⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3854,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1023,(R u36 Z1819 36),(R u121 Z2933 121)⟩,⟨⟨Z478,(R (R Z4046 u56 56) u120 120),Z478,Z478⟩,(R u57 Z1244 57),Z2165,Z3206⟩,⟨(R Z625 u5 5),Z1487,Z2343,Z3388⟩,⟨Z779,Z1565,Z2482,Z3616⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3885,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1097,(R u37 Z1906 37),(R u121 Z2982 121)⟩,⟨⟨Z503,Z4139,Z503,Z503⟩,Z1288,(R Z2218 u99 99),Z3240⟩,⟨Z680,Z1508,Z2371,Z3439⟩,⟨Z803,Z1590,(R (R u51 (R Z2618 u49 49) 51) u52 52),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z873 50),Z1615,(R u50 Z2770 50)⟩,⟨⟨(R u65 Z424 65),Z3973,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1143 7),(R u36 Z2022 36),Z3105⟩,⟨Z551,Z1349,(R u124 Z2259 124),(R u124 Z3302 124)⟩,⟨(R u7 Z722 7),Z1534,(R Z2408 u39 39),Z3528⟩⟩,⟨⟨⟨Z87,Z3803,Z87,Z87⟩,(R (R Z938 u3 3) u20 20),Z1712,(R (R (R Z2853 u103 103) u115 115) u120 120)⟩,⟨⟨Z457,Z4019,Z457,Z457⟩,Z1196,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z583,(R Z1392 u92 92),(R u101 Z2317 101),Z3338⟩,⟨Z762,Z1551,Z2457,Z3577⟩⟩,⟨⟨⟨Z290,Z3873,Z290,Z290⟩,(R Z1046 u5 5),(R u36 Z1836 36),(R u121 Z2937 121)⟩,⟨⟨Z482,(R (R Z4061 u56 56) u120 120),Z482,Z482⟩,(R u57 Z1251 57),Z2169,Z3210⟩,⟨Z635,Z1496,Z2348,Z3412⟩,⟨Z788,Z1571,Z2486,Z3652⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3942,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1102,(R u37 Z1911 37),(R u57 Z3012 57)⟩,⟨⟨(R Z515 u3 3),Z4146,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1302,(R Z2222 u99 99),Z3259⟩,⟨Z694,Z1512,Z2375,Z3449⟩,⟨Z809,Z1595,(R u37 Z2710 37),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z884 50),Z1628,Z2788⟩,⟨⟨Z440,Z3999,Z440,Z440⟩,(R u71 Z1161 71),(R (R (R Z2058 u100 100) u103 103) u120 120),(R u57 Z3112 57)⟩,⟨Z567,Z1363,(R Z2271 u100 100),(R Z3314 u120 120)⟩,⟨(R u71 Z733 71),Z1538,Z2415,Z3546⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3823,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R (R Z969 u67 67) u115 115),(R u50 (R u36 Z1728 36) 50),(R u57 Z2922 57)⟩,⟨⟨Z462,(R (R Z4030 u56 56) u120 120),Z462,Z462⟩,(R u84 Z1213 84),Z2124,Z3160⟩,⟨(R Z597 u92 92),Z1406,Z2330,Z3357⟩,⟨Z771,Z1556,Z2462,Z3589⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3877,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1060,(R (R u36 Z1843 36) u52 52),(R u121 Z2942 121)⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,(R u121 Z1268 121),Z2191,Z3219⟩,⟨(R Z647 u69 69),Z1500,Z2356,Z3425⟩,⟨Z795,Z1581,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3952,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1121,Z1931,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z523,(R (R Z4163 u56 56) u120 120),Z523,Z523⟩,(R Z1312 u58 58),Z2227,Z3263⟩,⟨Z701,Z1516,Z2382,Z3458⟩,⟨(R u1 Z823 1),Z1601,(R u101 Z2732 101),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z901 84),Z1632,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z446,Z4008,Z446,Z446⟩,(R u71 Z1169 71),(R u57 Z2070 57),(R u57 Z3123 57)⟩,⟨Z571,Z1378,(R u37 Z2285 37),Z3322⟩,⟨(R u71 Z742 71),Z1542,(R Z2432 u103 103),Z3564⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3835,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u116 (R u84 Z1006 84) 116),Z1756,(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z472,Z4035,Z472,Z472⟩,(R u84 Z1225 84),(R Z2142 u58 58),(R Z3183 u58 58)⟩,⟨Z602,Z1469,Z2339,Z3382⟩,⟨Z775,Z1560,Z2471,Z3610⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R u101 Z1892 101),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z496,Z4132,Z496,Z496⟩,(R u121 Z1276 121),Z2196,Z3234⟩,⟨Z665,Z1504,Z2365,Z3433⟩,⟨Z799,Z1585,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨Z386,Z3959,Z386,Z386⟩,Z1126,(R u101 Z1936 101),(R u121 Z3038 121)⟩,⟨Z531,(R Z1336 u92 92),(R u36 Z2234 36),Z3274⟩,⟨Z705,Z1520,Z2388,Z3477⟩,⟨(R u65 Z845 65),Z1605,(R u101 Z2740 101),Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1647815 ok1647815)
