import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478605 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 46734143692805) (lf 1024085) (lf 141839281831940)) (node (lf 10330573028833030774806) (lf 14832836821) (lf 3326223) (lf 10330573028833030774806)) (node (lf 30239321546787) (lf 69825498701911) (lf 3514795) (lf 30239321546787)) (node (lf 132503030800529) (lf 1080992018976014504) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 24740957921293) (lf 14362935495) (lf 16846119099) (lf 24740957921293)) (node (lf 10478164982626875817996) (lf 53332287348761) (lf 3375401) (lf 10478164982626875817996)) (node (lf 1035923583082487970) (lf 106390194929471084095537232) (lf 3416479) (lf 1035923583082487970)) (node (lf 1414164371881811994) (lf 139104127639725) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 5435957257) (lf 5436448837) (lf 9445881521099733975230) (lf 5435957257)) (node (lf 1318945) (lf 6376087579) (lf 3408193) (lf 1318945)) (node (lf 129205167038635) (lf 15906676963) (lf 109963645616186) (lf 129205167038635)) (node (lf 69823350956079) (lf 69826438324271) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1286297) (lf 12396644407632368042000) (lf 3227907) (lf 1286297)) (node (lf 8265006124671624773784) (lf 51132995575837) (lf 3440973) (lf 8265006124671624773784)) (node (lf 12819226791) (lf 57731273498665) (lf 12819226791) (lf 12819226791)) (node (lf 140200551866527) (lf 111225898279994892218925104) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 4630585349) (lf 117111747322053) (lf 17114783927) (lf 4630585349)) (node (lf 1269787) (lf 1540282755513507862) (lf 3375385) (lf 1269787)) (node (lf 56628540153895) (lf 69825364418591) (lf 3424615) (lf 56628540153895)) (node (lf 1396149973103861798) (lf 15906726059) (lf 1396149973103861798) (lf 1396149973103861798))) (node (node (lf 42334217805837) (lf 44535120437257) (lf 140754468946156) (lf 42334217805837)) (node (lf 990879889489084556) (lf 48933972287513) (lf 3506473) (lf 990879889489084556)) (node (lf 10920940896786378440712) (lf 9445746397716005191888) (lf 3539327) (lf 10920940896786378440712)) (node (lf 137451504222362) (lf 139104396091565) (lf 137451504222362) (lf 137451504222362))) (node (node (lf 14027202705) (lf 14027432133) (lf 70927023743041) (lf 14027202705)) (node (lf 35736342732825) (lf 14832853147) (lf 3522881) (lf 35736342732825)) (node (lf 1417261) (lf 1612349146718330918) (lf 1638472) (lf 1417261)) (node (lf 69823216672815) (lf 140203907735787) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1237015) (lf 123709085524113) (lf 3424517) (lf 1237015)) (node (lf 1368227) (lf 139103053766813) (lf 3391829) (lf 1368227)) (node (lf 35737416622121) (lf 62129454227529) (lf 35737416622121) (lf 35737416622121)) (node (lf 1581121) (lf 9445818464107210014896) (lf 1581121) (lf 1581121)))) (node (node (node (lf 22541666164741) (lf 116561924391109) (lf 17114833147) (lf 22541666164741)) (node (lf 10404368998033204142098) (lf 8191327264458147414166) (lf 3490073) (lf 10404368998033204142098)) (node (lf 10847144912193109418018) (lf 140202833862875) (lf 3441009) (lf 10847144912193109418018)) (node (lf 135252682399894) (lf 62129722712109) (lf 135252682399894) (lf 135252682399894))) (node (node (lf 112161730035853) (lf 7969930299079227113608) (lf 2089087) (lf 112161730035853)) (node (lf 6375596055) (lf 123709622509769) (lf 3457327) (lf 6375596055)) (node (lf 25841543503907) (lf 9445746396616225063072) (lf 102265050841116) (lf 25841543503907)) (node (lf 35738221912093) (lf 8855504637150434525356) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 1237139) (lf 15906480325) (lf 141304359002337) (lf 1237139)) (node (lf 35736342700049) (lf 9224371956933029675162) (lf 3227975) (lf 35736342700049)) (node (lf 11068532865974057410572) (lf 9076870068535266394310) (lf 1867876) (lf 11068532865974057410572)) (node (lf 106115691372703) (lf 140203773452463) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 47832447000599) (lf 14698586323) (lf 3211529) (lf 47832447000599)) (node (lf 1417379) (lf 139103322218653) (lf 3211615) (lf 1417379)) (node (lf 62126769446957) (lf 132506789404901) (lf 62126769446957) (lf 62126769446957)) (node (lf 96718788228421268288176160) (lf 2056439) (lf 96718788228421268288176160) (lf 96718788228421268288176160)))) (node (node (node (lf 9740205152083120300036) (lf 179226167279687) (lf 17114816747) (lf 9740205152083120300036)) (node (lf 981871590655615122) (lf 9076798001593970114710) (lf 3391773) (lf 981871590655615122)) (node (lf 127005875314855) (lf 1008928926708973726) (lf 3252619) (lf 127005875314855)) (node (lf 35737953558553) (lf 132507057873125) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 11678236816) (lf 1794253) (lf 1720445434923302974) (lf 11678236816)) (node (lf 14966579355) (lf 1008925627905638552) (lf 3359035) (lf 14966579355)) (node (lf 32438747488291) (lf 15772475619) (lf 102266124582956) (lf 32438747488291)) (node (lf 69823350956091) (lf 69826572574823) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 14161240211) (lf 62128917192781) (lf 141304224686273) (lf 14161240211)) (node (lf 123705863954589) (lf 51133398294557) (lf 3162443) (lf 123705863954589)) (node (lf 11879702695) (lf 9076870068535266164902) (lf 2080894) (lf 11879702695)) (node (lf 105015911309487) (lf 1974385) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 819742003801809042) (lf 14698569875) (lf 3162383) (lf 819742003801809042)) (node (lf 1876137) (lf 8265136760400524181660) (lf 3408225) (lf 1876137)) (node (lf 62126769446929) (lf 128108608430249) (lf 62126769446929) (lf 62126769446929)) (node (lf 140750441922736) (lf 2056403) (lf 140750441922736) (lf 140750441922736))))) (node (node (node (node (lf 1335443) (lf 55531042086981) (lf 827477) (lf 1335443)) (node (lf 10330573028832560988168) (lf 990910679573217476) (lf 3457297) (lf 10330573028832560988168)) (node (lf 56627600613411) (lf 53332690001951) (lf 3539297) (lf 56627600613411)) (node (lf 8855301943827497320616) (lf 1925227) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 42334217707533) (lf 15436677319) (lf 2072701) (lf 42334217707533)) (node (lf 10478164998020239958042) (lf 48934106505241) (lf 3408169) (lf 10478164998020239958042)) (node (lf 1384489) (lf 106390194929471084095537184) (lf 3359103) (lf 1384489)) (node (lf 11584834534455803985946) (lf 139104396091621) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 82209907429036952849055752) (lf 6241787981) (lf 9408965512754617893054) (lf 82209907429036952849055752)) (node (lf 18144022470681) (lf 14967087323) (lf 3440961) (lf 18144022470681)) (node (lf 129205167055019) (lf 1062977070778040516) (lf 1523770) (lf 129205167055019)) (node (lf 69823350956063) (lf 69826438291503) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 1745049) (lf 12396716465226405969936) (lf 3252619) (lf 1745049)) (node (lf 8265006124671490523280) (lf 123709890978005) (lf 3178833) (lf 8265006124671490523280)) (node (lf 16040452263) (lf 62129454243913) (lf 16040452263) (lf 16040452263)) (node (lf 140200551833775) (lf 141303419363565) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 4630618117) (lf 125907840344261) (lf 16577781975) (lf 4630618117)) (node (lf 32437673631771) (lf 1540279456911376406) (lf 3408153) (lf 32437673631771)) (node (lf 30239724199971) (lf 12913153249393756520478) (lf 3260783) (lf 30239724199971)) (node (lf 1396149973103861782) (lf 9224444023324234498218) (lf 1396149973103861782) (lf 1396149973103861782))) (node (node (lf 9887797112474236461060) (lf 99135754527527676485877768) (lf 140754468946140) (lf 9887797112474236461060)) (node (lf 2214846487) (lf 53332287234073) (lf 3522857) (lf 2214846487)) (node (lf 89464347826477860678582280) (lf 8302034753247350751392) (lf 92369177608216) (lf 89464347826477860678582280)) (node (lf 35738222026797) (lf 139104127590605) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 7674638256168252833928) (lf 14832771277) (lf 70927023611969) (lf 7674638256168252833928)) (node (lf 53328528777241) (lf 14967070931) (lf 3547567) (lf 53328528777241)) (node (lf 11068316686594672508940) (lf 131407277777063) (lf 1736788) (lf 11068316686594672508940)) (node (lf 69823216672799) (lf 140203907735783) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 30238247673875) (lf 1008921229187940496) (lf 3449251) (lf 30238247673875)) (node (lf 1400995) (lf 123709890928845) (lf 3359063) (lf 1400995)) (node (lf 35737416605737) (lf 62129454227497) (lf 35737416605737) (lf 35737416605737)) (node (lf 96716463925156082222497824) (lf 8892402629997261095088) (lf 96716463925156082222497824) (lf 96716463925156082222497824)))) (node (node (node (lf 40134925950981) (lf 125358017413317) (lf 16980599019) (lf 40134925950981)) (node (lf 102814874558611) (lf 9076798002144061571222) (lf 3522841) (lf 102814874558611)) (node (lf 100616656707747) (lf 140202833862871) (lf 3457393) (lf 100616656707747)) (node (lf 135252212498582) (lf 62129722662957) (lf 135252212498582) (lf 135252212498582))) (node (node (lf 148437157003280) (lf 8560226109437932765320) (lf 69826438225983) (lf 148437157003280)) (node (lf 10805829783) (lf 123709622493385) (lf 3359031) (lf 10805829783)) (node (lf 32438747504683) (lf 15504023779) (lf 123155772080156) (lf 32438747504683)) (node (lf 1564735) (lf 1957999) (lf 1564735) (lf 1564735))) (node (node (lf 1269907) (lf 15906611405) (lf 141304359002305) (lf 1269907)) (node (lf 53328528744465) (lf 1810525) (lf 3342663) (lf 53328528744465)) (node (lf 7449468971) (lf 9076870068535266394278) (lf 1884262) (lf 7449468971)) (node (lf 140200686117047) (lf 1080995317913796782) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 47832447049751) (lf 14295916691) (lf 3227913) (lf 47832447049751)) (node (lf 1876131) (lf 139103053717709) (lf 3244383) (lf 1876131)) (node (lf 35737416572945) (lf 128108608659657) (lf 35737416572945) (lf 35737416572945)) (node (lf 96718788228421268019740704) (lf 2023651) (lf 96718788228421268019740704) (lf 96718788228421268019740704)))) (node (node (node (lf 110512261177481) (lf 179227241021511) (lf 17114816731) (lf 110512261177481)) (node (lf 981886983952621714) (lf 1777753) (lf 3522845) (lf 981886983952621714)) (node (lf 127005875298467) (lf 1144037465621479582) (lf 3449251) (lf 127005875298467)) (node (lf 31339772715033) (lf 139104396091627) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 1187857) (lf 1925339) (lf 14093889002892771967038) (lf 1187857)) (node (lf 12819095703) (lf 977398781112287384) (lf 3391803) (lf 12819095703)) (node (lf 58827026554915) (lf 15504007331) (lf 109962706092076) (lf 58827026554915)) (node (lf 35738356211759) (lf 62129856897071) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 1253523) (lf 62128917192777) (lf 141304224555201) (lf 1253523)) (node (lf 123705863954585) (lf 53332555767885) (lf 3195211) (lf 123705863954585)) (node (lf 11745452199) (lf 9076870067985174806694) (lf 11745452199) (lf 11745452199)) (node (lf 105015911309471) (lf 62129856946257) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 963857191877664914) (lf 981902380739747986) (lf 3211535) (lf 963857191877664914)) (node (lf 1876141) (lf 1826911) (lf 3440993) (lf 1876141)) (node (lf 132503030849709) (lf 132506789388489) (lf 132503030849709) (lf 132503030849709)) (node (lf 140750441922720) (lf 1859795) (lf 140750441922720) (lf 140750441922720))))) (node (node (node (node (lf 1327250) (lf 46734412128261) (lf 17114783975) (lf 1327250)) (node (lf 84628054252200188107210760) (lf 1761367) (lf 3277079) (lf 84628054252200188107210760)) (node (lf 30239724216359) (lf 69825498701855) (lf 3391845) (lf 30239724216359)) (node (lf 8855301943827363070096) (lf 7449960491) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 24740957888517) (lf 15436792007) (lf 141304224768237) (lf 24740957888517)) (node (lf 10478164998020239958028) (lf 53332287332425) (lf 3424553) (lf 10478164998020239958028)) (node (lf 10920940896786848227366) (lf 106390194929471083827036192) (lf 3383707) (lf 10920940896786848227366)) (node (lf 137451705688234) (lf 132507057823949) (lf 137451705688234) (lf 137451705688234))) (node (node (lf 14026940557) (lf 5167947789) (lf 2105473) (lf 14026940557)) (node (lf 53330676293663) (lf 14832853203) (lf 3473729) (lf 53330676293663)) (node (lf 129205167022243) (lf 1892455) (lf 138550948364346) (lf 129205167022243)) (node (lf 69823216705591) (lf 13503521126143666995246) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1745053) (lf 132505178579145) (lf 3350935) (lf 1745053)) (node (lf 2886000675) (lf 139103322218715) (lf 3211601) (lf 2886000675)) (node (lf 16040583343) (lf 62129454243881) (lf 16040583343) (lf 16040583343)) (node (lf 140200551833759) (lf 132507192107217) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 1170973287317045253) (lf 125908377215173) (lf 16577781943) (lf 1170973287317045253)) (node (lf 32437539397651) (lf 12617996333166656798742) (lf 3424537) (lf 32437539397651)) (node (lf 56628540137507) (lf 12913288357382577635358) (lf 3285391) (lf 56628540137507)) (node (lf 1396146674501730326) (lf 1941613) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 9887797121270329483268) (lf 119311039013063) (lf 139105000063196) (lf 9887797121270329483268)) (node (lf 2080595991) (lf 123709622509781) (lf 3162411) (lf 2080595991)) (node (lf 10920940896786848227336) (lf 9445746397716005191840) (lf 1245208) (lf 10920940896786848227336)) (node (lf 35738222026781) (lf 139104127590573) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1204243) (lf 15906513101) (lf 70926084087873) (lf 1204243)) (node (lf 35736342732817) (lf 14967070875) (lf 3178821) (lf 35736342732817)) (node (lf 11068532865974057410602) (lf 128108608413863) (lf 1753174) (lf 11068532865974057410602)) (node (lf 106115691405487) (lf 140203907735727) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 30238650343447) (lf 1080978823225868432) (lf 3547567) (lf 30238650343447)) (node (lf 11476983971) (lf 139103322218709) (lf 3424599) (lf 11476983971)) (node (lf 26941055115281) (lf 57731139051561) (lf 26941055115281) (lf 26941055115281)) (node (lf 96718788228421268288241712) (lf 9445818464107209818288) (lf 96718788228421268288241712) (lf 96718788228421268288241712)))) (node (node (node (lf 22541666230281) (lf 1630279) (lf 16980599003) (lf 22541666230281)) (node (lf 120409073885339) (lf 9076770979996205891734) (lf 3195163) (lf 120409073885339)) (node (lf 127004935774371) (lf 140202833862815) (lf 3482023) (lf 127004935774371)) (node (lf 1107989974220062870) (lf 62129722466349) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 1302673) (lf 8560262142083443753096) (lf 1720445434923434078) (lf 1302673)) (node (lf 10671579287) (lf 123709622493337) (lf 3424567) (lf 10671579287)) (node (lf 32438613270563) (lf 15772459235) (lf 1277980) (lf 32438613270563)) (node (lf 35738356244535) (lf 62129856929895) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1728659) (lf 8707854109071898083468) (lf 141304358904033) (lf 1728659)) (node (lf 53330676293657) (lf 53332555817045) (lf 3375433) (lf 53330676293657)) (node (lf 7449468967) (lf 8781695141208057757862) (lf 1966192) (lf 7449468967)) (node (lf 140200686117039) (lf 1144046262788374702) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 10256777044239291965458) (lf 14698602707) (lf 3178765) (lf 10256777044239291965458)) (node (lf 1417385) (lf 139103053717661) (lf 3277151) (lf 1417385)) (node (lf 62126769446953) (lf 128108608659625) (lf 62126769446953) (lf 62126769446953)) (node (lf 96718788228420168508112928) (lf 2023635) (lf 96718788228420168508112928) (lf 96718788228420168508112928)))) (node (node (node (lf 1155085) (lf 179227241136199) (lf 17114816699) (lf 1155085)) (node (lf 1286173) (lf 48934106603545) (lf 3359011) (lf 1286173)) (node (lf 127005875364007) (lf 1843297) (lf 3187075) (lf 127005875364007)) (node (lf 35737953443865) (lf 132507057873069) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 1140957193) (lf 15705260236) (lf 9445881521099734106334) (lf 1140957193)) (node (lf 14966579351) (lf 1008925627771322520) (lf 3350935) (lf 14966579351)) (node (lf 10994736881380318601250) (lf 15772442787) (lf 1409068) (lf 10994736881380318601250)) (node (lf 35738356211743) (lf 69826572574767) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 1286291) (lf 53331750363153) (lf 1157564758318907584) (lf 1286291)) (node (lf 123705863938193) (lf 53332555767837) (lf 3244363) (lf 123705863938193)) (node (lf 12819226795) (lf 1908841) (lf 12819226795) (lf 12819226795)) (node (lf 140200551866551) (lf 111225898279995991999184944) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1253401) (lf 1744981) (lf 3244303) (lf 1253401)) (node (lf 125355869667490) (lf 53332690034775) (lf 3473761) (lf 125355869667490)) (node (lf 132503030849705) (lf 128108474212521) (lf 132503030849705) (lf 132503030849705)) (node (lf 1613893) (lf 137455464104146) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 872488965) (lf 11953868503918762827780) (lf 17114783959) (lf 872488965)) (node (lf 10330573028833030774792) (lf 52232641372183) (lf 3326231) (lf 10330573028833030774792)) (node (lf 56628003282983) (lf 69825364451415) (lf 3359079) (lf 56628003282983)) (node (lf 1499191) (lf 16040960235) (lf 1499191) (lf 1499191))) (node (node (lf 42334217674757) (lf 1646665) (lf 1153060609606910172) (lf 42334217674757)) (node (lf 14832345243) (lf 53332287332377) (lf 3457321) (lf 14832345243)) (node (lf 10920940892388331929608) (lf 106390194929469984315408416) (lf 3441023) (lf 10920940892388331929608)) (node (lf 137451705688218) (lf 139104396091597) (lf 137451705688218) (lf 137451705688218))) (node (node (lf 11879587985) (lf 100344827939109294114897932) (lf 70927023743073) (lf 11879587985)) (node (lf 18143888220177) (lf 16846135515) (lf 3506497) (lf 18143888220177)) (node (lf 1053937981860438178) (lf 1612349146718330950) (lf 1572928) (lf 1053937981860438178)) (node (lf 69823216705583) (lf 132507192090855) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 116558702772370) (lf 132506252353737) (lf 3391749) (lf 116558702772370)) (node (lf 159432004911139) (lf 139103053766869) (lf 3342673) (lf 159432004911139)) (node (lf 1450033) (lf 57731273269289) (lf 1450033) (lf 1450033)) (node (lf 7084410014100092207262) (lf 9445818464107210014928) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 1122313) (lf 125908377247941) (lf 16577650871) (lf 1122313)) (node (lf 50031738724379) (lf 9076798002144061571270) (lf 3473689) (lf 50031738724379)) (node (lf 56628540203047) (lf 123710025195735) (lf 3375473) (lf 56628540203047)) (node (lf 135252682399910) (lf 62129722712165) (lf 135252682399910) (lf 135252682399910))) (node (node (lf 112710479126669) (lf 128107668906183) (lf 140754468831452) (lf 112710479126669)) (node (lf 6375596059) (lf 119311441764553) (lf 3391789) (lf 6375596059)) (node (lf 1400875) (lf 9445746397716005126304) (lf 94568469331996) (lf 1400875)) (node (lf 33539064438813) (lf 139104127393965) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 1812127763) (lf 14832738501) (lf 141304359002353) (lf 1812127763)) (node (lf 53330676293661) (lf 14698569883) (lf 3227973) (lf 53330676293661)) (node (lf 90673421238059478307651596) (lf 131407143297191) (lf 1835104) (lf 90673421238059478307651596)) (node (lf 106115691372719) (lf 140203773485287) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 47830836387863) (lf 14430150867) (lf 3178761) (lf 47830836387863)) (node (lf 1384611) (lf 139103322218701) (lf 3539287) (lf 1384611)) (node (lf 62125695672361) (lf 62129453998121) (lf 62125695672361) (lf 62125695672361)) (node (lf 96718788228421268288241696) (lf 9445818463007429755056) (lf 96718788228421268288241696) (lf 96718788228421268288241696)))) (node (node (node (lf 40134926082057) (lf 56630687899719) (lf 16980598971) (lf 40134926082057)) (node (lf 120409073868947) (lf 9076798002144061472918) (lf 3277083) (lf 120409073868947)) (node (lf 100617059377319) (lf 140202699612375) (lf 3539313) (lf 100617059377319)) (node (lf 35737953558569) (lf 59930162339885) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 1433745) (lf 181426532859980) (lf 1720445434923434046) (lf 1433745)) (node (lf 12819095707) (lf 123709622395033) (lf 3522871) (lf 12819095707)) (node (lf 58827831877675) (lf 15369789603) (lf 1376296) (lf 58827831877675)) (node (lf 35738356244527) (lf 69826572574827) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 10403111059) (lf 1712209) (lf 141304224686305) (lf 10403111059)) (node (lf 53330676293649) (lf 53332555816989) (lf 3457353) (lf 53330676293649)) (node (lf 91277957943850287122169894) (lf 9076843046387410583718) (lf 2064508) (lf 91277957943850287122169894)) (node (lf 140200686117023) (lf 1144046262788341934) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 118209782145171) (lf 14430134419) (lf 3244301) (lf 118209782145171)) (node (lf 15369347241) (lf 139103053652125) (lf 3375457) (lf 15369347241)) (node (lf 62125695639569) (lf 132506789404873) (lf 62125695639569) (lf 62125695639569)) (node (lf 141300197744801) (lf 2056419) (lf 141300197744801) (lf 141300197744801)))) (node (node (node (lf 24740152582149) (lf 127008023060679) (lf 16846250171) (lf 24740152582149)) (node (lf 10478020867438799962124) (lf 53332287348809) (lf 3227943) (lf 10478020867438799962124)) (node (lf 819750800968704162) (lf 53332689952801) (lf 3219847) (lf 819750800968704162)) (node (lf 1414164371881812010) (lf 139104127639781) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 5435957261) (lf 1679437) (lf 9445881521099734106302) (lf 5435957261)) (node (lf 14966841503) (lf 1794139) (lf 3375425) (lf 14966841503)) (node (lf 102815948431523) (lf 1603340847951945796) (lf 1490998) (lf 102815948431523)) (node (lf 69823350956087) (lf 69826438324327) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1745043) (lf 62128917192721) (lf 3195139) (lf 1745043)) (node (lf 123705863905425) (lf 53332555702301) (lf 3342667) (lf 123705863905425)) (node (lf 16040452267) (lf 62129454243941) (lf 16040452267) (lf 16040452267)) (node (lf 140200551866543) (lf 111225898279995991730552880) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 10330573015638421454856) (lf 1531274456747122756) (lf 3260687) (lf 10330573015638421454856)) (node (lf 1368103) (lf 69825498701915) (lf 3490145) (lf 1368103)) (node (lf 132503030833297) (lf 1049465172316979368) (lf 132503030833297) (lf 132503030833297)) (node (lf 55531042054213) (lf 1024101) (lf 55531042054213) (lf 55531042054213))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac0da817103d9 0x156e2a1853d0aaa 0xc8a2aec20d0505 0xc9a2afc2d705fa) (w 0xa2216fc25905be 0x8f2039c0730606 0x122b0c2e905ee 0x3bc002456381d6)) (q (w 0x37406c80388acb 0x118428c84dc81b3 0x79a06ec001046e 0x13a22b3c035006e) (w 0xbcc11e44e98a42 0x11b4264456985ce 0x423184608993 0xb4046847708c3))) (q (q (w 0x11ea231c0a50146 0x4019845f0a3e 0x15ae28d84c288ef 0x64a2b6c00301f9) (w 0x15be002812100a2 0x12fc2b8c5250965 0x5ac08481eb0312 0x14942834573832e)) (q (w 0x15de29084c08aeb 0x119601984650901 0x1474237448189a6 0x11be019801908f2) (w 0xd22269c525097d 0xe3421445798212 0x12d628d84b48af7 0x3cc002457d8a4e)))) (q (q (q (w 0x160606481f48aff 0x1e22c1c3010645 0xff22c2c0b500ae 0x146c2934587882e) (w 0x149429145898a12 0xb7406783228b17 0x12de23684b68b1b 0x148a284c51b0a11)) (q (w 0x162c28744d389a6 0x163e1ee84350a47 0x131c27fc50109fd 0x1ea2c9c3230b23) (w 0x16560c781930176 0x8dc23d851f09b5 0xeec1da847b8066 0x12cc29284888777))) (q (q (w 0x165e292850e8967 0x13da2ccc5710941 0x6d42b9459b8b16 0xade15b854e8ae7) (w 0x14122cec5770931 0x148425745778aee 0x12522cfc4c1095f 0x104c2b444958a3e)) (q (w 0x13ea2d0c429085e 0x1484282446b88d6 0x126e236849a8a0b 0xa521a7c34f0885) (w 0x109a2d1c21f0816 0x12622d2c251049e 0xccc1a144998a42 0x141e2cb85068b4f))))) (q (q (q (q (w 0x104c2cbc4150479 0x16ae0ee81908b53 0x11022d6c3010871 0x16be2288313080e) (w 0x77e0ef81e10071 0x8da2d8c4090321 0x87c14c44db89b6 0x16d620781908b67)) (q (w 0x62a2dbc20d0685 0xb3418d45b9838a 0xd407140b98172 0xe9c2cb403581c2) (w 0x386217842b0736 0xf540b2815f0349 0xde411040e3870e 0x824141415f844a))) (q (q (w 0xd0a166c569044b 0x5f401c43d5866a 0xc3c13a828e82fb 0x83e107823c8b2f) (w 0xfe41418413082a 0x11e02380388b77 0x11d2275c52509d5 0x8dc01584d90a3a)) (q (w 0x7b226cc25904be 0x16a22dec1bf0892 0x16fe0708429049e 0x4a608483670251) (w 0xd9e1b081090249 0xd5a2e0c1090311 0xccc205821f06e6 0xdbc12d822a8b87)))) (q (q (q (w 0x171e2b5848c8b8b 0x1a40d9808103d6 0x12422e4c193031e 0x2d404d44918a02) (w 0x14060d581ec8137 0xb322e5c113031d 0xb362d4841307f2 0x21a017c02f0151)) (q (w 0x173e15485cd802e 0x9fa2e8c0cb0b99 0x26a0ffc2a503fe 0x354040409b80ae) (w 0x145424745d3854e 0x3240f744a7894e 0x137626e82368bab 0x17522ebc4110ab1))) (q (q (w 0x1dc0c945d5835a 0x176e12d83268bb3 0x7cc2b5c56b0949 0x164419345dd825a) (w 0x129628d84a48bbf 0x6422b5c56b0259 0x1442b7819302c2 0x63a0b0c3f10006)) (q (w 0x4642e4456f8232 0x138c28e84788b93 0x85c1a345e18066 0x11b623684928bc7) (w 0x62a246c51b0919 0x1ac23b449380e2 0x13ec19345e580da 0x17a617382d08bcf)))))) (q (q (q (q (q (w 0x7d22f5c38d0859 0x8da2f6c0850b8e 0x11ac276423789be 0x32c144832308d7) (w 0xcec1fe44df80e2 0x11ce28c847289db 0xe2267c519099d 0xe20f2c1e303ca)) (q (w 0x8f20e8c1d1039e 0x87c14745ef870e 0xb1c16481a68be3 0x11fe286847e8be7) (w 0x17d6205821f052d 0xa4614883f5052d 0xfb214bc3b306b5 0x6921f6c24b04a6))) (q (q (w 0x11021fac41f0282 0x692163c2c70586 0x4fc0d245f7883e 0x5fc0bd8038827f) (w 0x5fe1a7819482f7 0x12e21a7c0770321 0x117c00044b98a4a 0x117e23f80328003)) (q (w 0x11fe205821f06a1 0x17a22fcc3b90691 0x6ac2b945e984e2 0x174615285d08ae7) (w 0x32233c4670019 0x11f4019400d88d2 0xce23c803288d3 0x39a021c4830085)))) (q (q (q (w 0x12c40ab40e7893a 0x91e270824682af 0x135a073c52501cd 0x145428944798a2a) (w 0x10e28a804288fb 0x12ea0abc51502ad 0x148423344838a42 0x3628d800c88cf)) (q (w 0x12b224ec4cb0955 0x147401944ab8a3a 0x628f80008067 0x1342256c51f09b5) (w 0x146424f44b18a32 0x12ee286850a893f 0x17a2243c4bd090d 0x25c00244bd882a))) (q (q (w 0xd541f983588997 0x108426581a686ab 0xfce19a83fc86b3 0xa44149840b0445) (w 0x134621082d08997 0x62226bc133033d 0x136e26b85e50202 0x5c00a853b0a82)) (q (w 0x123404080870022 0x12fc26185710972 0x171c04344e183de 0x15040b5801703ea) (w 0x138627081b50a72 0x142e0d681b10a71 0x142c29781ab0a61 0x65c0cc852a8a17))))) (q (q (q (q (w 0xc4c21c85588a1b 0x16e42ac451385f6 0xcb4148845100d2 0x153c2a9821f0a26) (w 0x15cc2a485570a9a 0xa9c14e82a9036a 0x7d425f858b0ae2 0xf8228ac16b0192)) (q (w 0x120410e451982e2 0xf842528510843b 0x96c24685e68a23 0x20c25985b88a37) (w 0x147608085e48107 0x442b884b909b5 0x4cc23b44db802a 0x21c26d808088ef))) (q (q (w 0x7b425f84c3091a 0x150c29a81b50192 0x66c14d850b02d6 0x4b424e852889b7) (w 0x5c197836f0a26 0x66c15d8549057a 0x147e17d83228a17 0x119a28ec1050a39)) (q (w 0x4e01282010026 0x104c20a83af0479 0x622100c42b085e 0x4400a84678a3a) (w 0x152228ec0870102 0x1442a685530b46 0x124c2e085cf00aa 0x12fc2618571091a)))) (q (q (q (w 0x32407885d5000a 0x14b42a18535036a 0x147a290c50d0a96 0x87c2a7829905ba) (w 0x154c2a4840b0562 0x173c02a80510a9a 0x123427f84930b82 0x12fc26184c70ae2)) (q (w 0x32407885d5000a 0x14b42a18535036a 0x1434290829b0a96 0x66c23385b88a3f) (w 0x16640924467838a 0x146c2e845218b82 0x146e06582dd054e 0x1702280c16b0a01))) (q (q (w 0x120c26045258ae2 0x5ac0d581ed0342 0x10c12f830a8907 0x13c41e2801501a2) (w 0x125c24a84bb08be 0x4dc0548091003a 0x120c0cf80890582 0x24604e816b0356)) (q (w 0xd44068c3fb051d 0x1b4048430b843e 0x16e421b843900d6 0x6ac26b85c10926) (w 0x3542e74091836a 0x10ac04885d6878b 0x162c25c8571098a 0x120e0da8501097e))))))) (q (q (q (q (q (q (w 0x1224ac25908f5 0x12ee078849780ba 0x4d40cf451f8a3e 0x4400a85e50a57) (w 0x6d426b85d3010e 0xa9c06a84b90356 0x1564228854f0a5f 0x15c426284830122)) (q (w 0x123425f858b0972 0x2460da85010986 0x1a42a785130521 0x1384040852f043e) (w 0x136c29a80c90a2a 0x17042a685530122 0x15c42c5848d0926 0x6ac28084bf0986))) (q (q (w 0x155c286851f0a7a 0x150c0da852d0a96 0x6242be84368123 0x1472082c105077a) (w 0xa46153819b0196 0x5b60b6802102a1 0x179209ac13501cd 0x66c0438081002a)) (q (w 0x14f425d85348907 0x1386201855089b7 0x11ea286c53d075a 0x10dc1db830504be) (w 0xc9c25a82ff0a4e 0x13dc14882df0646 0x66c08282a70912 0x16ca148c2dd0196)))) (q (q (q (w 0x15342a9806905f6 0x124c2e085b90872 0x152414885710b16 0xfc425d85350a36) (w 0x14f4286842d07f2 0x155422d854f0336 0x151c229855908b2 0xd4410f85488523)) (q (w 0x1436205835d06de 0x404008831f0905 0x1434092812d07c2 0xee42a685530666) (w 0x10e421b83010766 0x143c25084890336 0x5c1b7812c863f 0x3fc2e185490a1b))) (q (q (w 0x17040c4854d0aa6 0xc7c29484b70926 0x41415384030aa2 0xc7e0b784a10336) (w 0x9c102800d048d 0x4411b825905b6 0x16e4036846708ca 0x7c06e400d8336)) (q (w 0x21c24780430046 0x5bc00a80d304be 0x16e403582a7001a 0x40417f83b70336) (w 0x162c0c48439086e 0x66c082831f0ae2 0x540698086801b 0xbfc182847a803f))))) (q (q (q (q (w 0x170c2e285488047 0x1b407f8011043a 0x624233854d0aa6 0x12dc24985c10b72) (w 0x41401184390a52 0x122426a801f0336 0xaf414940278336 0x1a407f82fb0b86)) (q (w 0x62421c854d0aa6 0x162c24985c10b72 0xfe41f880270ae2 0xe441ca842d0aa2) (w 0xa44006838d0726 0x156422c85550336 0x116c2a782a708a6 0x9e2a5852d0a8e))) (q (q (w 0x10ba021c2010a79 0x36021800d071a 0x149c2a684b50925 0xbec28584390562) (w 0x8f4126832f0662 0x10ac2178413082a 0x5bc006854f0336 0x152c29682010a7a)) (q (w 0x10e20a842a801b 0x3842aa406d847a 0x175c215400d801a 0x36013800d020b) (w 0x7142ac845303f5 0x2442a3800d0366 0x12c410d400d8a86 0x342ab402788d2)))) (q (q (q (w 0x2461dc8436801b 0x6e40f6820589a6 0x876074811e8437 0x170c123c35102c6) (w 0xf12126c21f0666 0xa46261848d033a 0x14ca15ec4eb0911 0x1ea18fc0d50192)) (q (w 0x64c05d833180a2 0x6e42d64395831e 0x122c27481fe878b 0x11a20ffc2dd0ba2) (w 0x1752233c1c10386 0x11442a744698372 0x6e406a84b18ab2 0x6ac0ce850103ea))) (q (q (w 0x8dc0378464896b 0x3240b680290102 0x1534054829d0a6a 0x740ce8275059e) (w 0xd041fe4237857e 0x4cc09b82370683 0xe7c0a8814d047a 0x6ac1c684250756)) (q (w 0x130c24684c1095e 0x8f211bc175096a 0x104c20a83430416 0x152411b842d07ee) (w 0x12d426184a50a1a 0x154a26ac19d02ea 0x102420685590436 0x175c11b842c8a03)))))) (q (q (q (q (q (w 0x13541b985530436 0x130c252850d0a92 0x5d40d58501096a 0x4bc0a74237833a) (w 0x104c1cf842c89ab 0x3ec11b853c8a03 0x8de29685430a96 0x244285c52307b9)) (q (w 0xecc21b45138772 0x3fc092451586a6 0x152c11b84e08a3b 0x95c12a42378a7e) (w 0x9fc193801d03fa 0x126427484ff014a 0xb742ea84c1098e 0x8f425d8535035a))) (q (q (w 0xea42168413082a 0x95615380d50a86 0x138228fc33b0aa5 0x121c27345238746) (w 0x234014826300ea 0x28c05283270116 0xb742e885d3003e 0x6ac15380d5033a)) (q (w 0x14be291842c890f 0x1522298c0f3092d 0xd741bb812d002e 0x8a28ac11b0a2a) (w 0x4b41df83c3002a 0x154c1b084370872 0x14c42a884970a2a 0x104c20a823d047e)))) (q (q (q (w 0x121c29a852f07ee 0x13fc1e2854d081e 0x162c24c848d094a 0x12fc26084c3098e) (w 0x95429e816b096a 0x113c2a785590372 0x67411b855508ae 0x14fc2a1852d0a96)) (q (w 0x95607d84e0846f 0x125c243c0f309c1 0x1541a080fc896b 0x152c25a80670006) (w 0xd941dc858e8683 0x10342a685530602 0x10b41c68341081e 0xba1a0c53d02de))) (q (q (w 0x63c0c981d10136 0x1522017c49701d2 0xd741b783430416 0x82c1b983428137) (w 0xc9c27f84a88a2b 0x152400b825b024e 0x64c07f809b0a2a 0xc028816101fa)) (q (w 0x14d403380cb05ba 0x1054212823d005e 0xd041fb83f10826 0xa9c12a853d02de) (w 0x11642ac854f0aaa 0x8dc2a3845308b6 0xbe29f852d0a96 0x8f421783ab09c1))))) (q (q (q (q (w 0xbc2158413082a 0xe3c1ee402f8a96 0xee421a409b876e 0x36006802e81fb) (w 0x7d2017c49f0221 0x5d40ce80d50522 0x3600685568223 0xa5a11bc1b90121)) (q (w 0x3429b429181fe 0xa5e1de8436801b 0xeb421641c7838e 0x102c1b9824c8683) (w 0x90c120827e849b 0xb5616a8322871f 0x10960d680cf03dd 0x21a24fc3ab0479))) (q (q (w 0x109a063c015018e 0x3540f7452f8746 0x9862f082608a63 0x492299c0110259) (w 0x102c2d941018202 0xf061e084368a73 0x103419d811b06a5 0x10f22a0c3770a77)) (q (w 0xc8a2b9c3c90832 0xff2055c0ab0162 0x15f4048458f84f2 0x16ce0e285998b82) (w 0x16b42bec57d0925 0xeea2e1c1c50b5b 0xf841ee825f04b2 0x22c06180a28777)))) (q (q (q (w 0x16060ba85808187 0x17160ce80c90b9d 0x170a094c0170251 0xc0421a45d18336) (w 0x178624684fa8ba7 0x14961b385250941 0xa0a008c011010d 0x58c1e945e78426)) (q (w 0x41c240821882c7 0x14c2083c349068e 0x6040be42198896 0x6062b581f482fb) (w 0x13f2240c39f093d 0x142c2e9447988f2 0x16fc1fb834289fb 0x202285c3a30852))) (q (q (w 0xaf404045318196 0x10cc19242bd8512 0x130c27d83df03e6 0x21c247848d08fa) (w 0x5d400b825b06de 0x14921b7c19d01aa 0x104c21443df82d6 0x142429385d28867)) (q (w 0x15a40364509868e 0x1b62d0839b074e 0x174a293c39307b9 0x97c24a456b8b36) (w 0x16861378282892b 0xae01984750055 0xa3c05e805100f1 0x46c0ca4295852a)))))))) (q (q (q (q (q (q (q (w 0xee42f145bf881a 0x178e1af85f88ba7 0xd1e1af83b9068d 0xede1de83b708f5) (w 0xc0e18182fd08f5 0xef621c859b0645 0xa2c27784b70319 0x166e03882a3042e)) (q (w 0x2141f0847d091d 0x862042c0d302ee 0x2fc21f417789a6 0x2fe1e58405087a) (w 0x86617b83a70859 0xc82247c3710b4d 0xbfc191432184b6 0xaac04345e985ae))) (q (q (w 0xe6c11e45fb802e 0x16f21d3c3a70bfb 0x112410d45bd8332 0xab417685e68437) (w 0x85c28445e784de 0xc4420d84408a13 0xd4c117835a8bff 0x1ee05a807a8c03)) (q (w 0x2d606a819d0bf5 0xa2226fc2dd09bd 0x5740a3460389d6 0x181602f800482bb) (w 0x69a303c2d30855 0xf0c21b4609882e 0xee427e43c38382 0x15c03d44fd86be)))) (q (q (q (w 0x1ee08c819280af 0x63a283c50707b9 0x10a208bc11703c6 0x594305c3d3070e) (w 0x18362088441087a 0x183e13b80770531 0xd8c1dc84470a11 0x1846028800486c7)) (q (w 0x10a2309c06900fd 0xdf41ea4615873e 0x8bc149420d841a 0x5740d4422f8532) (w 0x25c001823b06b2 0x5763098192812f 0x7340d480eb028d 0x152c137854c828f))) (q (q (w 0xdf60ce858086b3 0x2021eac1090b35 0xa8429845818b8e 0xe84214453180e2) (w 0xd940ba81248b37 0x123e1d1848e8c27 0x1762307c40f0c1d 0x112411b45d9881e)) (q (w 0xf1622583c4846f 0x45a28ac3330a29 0x108404b41178812 0xf560cd83d4812f) (w 0x322e9c35f0ba5 0x113408846178246 0xdbe226836e8223 0x13f226fc2a709bd))))) (q (q (q (q (w 0x97c04244fd888e 0x60c01b8184810b 0x60e155836e806f 0x1342042c0150109) (w 0xf1c1c54185812a 0x62a1b7c141073a 0x121403a439d8966 0xe6c214407588be)) (q (w 0x86417485fc890b 0xe242fb44b38852 0x108404a81a689a3 0x17f607880048bef) (w 0x107c0e681430349 0x2a604a80a88287 0x6220e6c2f10209 0x94c2154619838a))) (q (q (w 0xbc233461b8852 0x346068835a805f 0x12076c0ed023d 0x69a08fc0f304e6) (w 0x15ec1ee4147828e 0x105c1d4842c834f 0x9ce2ab853d0aaa 0x90e19182430649)) (q (w 0x152c29a82f50aad 0x15ee209859a88cf 0x15720c2c2750309 0x107c1b7461d855e) (w 0x9bc30e436f8672 0x35422681f48c3b 0x176a310c1710c3f 0xddc1f345db889a)))) (q (q (q (w 0x46c2ca46238796 0x186c173823c8b2b 0x9bc1fe46258856 0x18a613b83fc8c4f) (w 0x8f2315c44f0855 0x114421e462d879e 0xd3c002462f8822 0x18c62c881f4869f)) (q (w 0xd5a181c3830605 0xbac11e46338236 0x18d602483e885d7 0x9aa31bc5610a69) (w 0xf9c1f485a50092 0xccc1b8848f08fe 0x106c18b843c8093 0x106c18b844287d3))) (q (q (w 0x1261d180488c73 0x18ca001c0030b29 0xe9c21645958676 0x18ee1fc82750c67) (w 0x109621284d30789 0x12190c4470641 0x84424744d380b6 0x31606283228423)) (q (w 0x10ac21683a908b9 0x84612782108c7b 0x10b421583a308b9 0x18603085348c7f) (w 0x8a320c0630a95 0x112c21b83c3077e 0x3be07784d28787 0xa2216ac2ff05a9)))))) (q (q (q (q (q (w 0x121c26942898602 0x121e031854b05ff 0x134e121855f08f5 0xe2a13dc2cf04f5) (w 0x13442b042cf866a 0x3f2268c42b0852 0x13842a540fd8b16 0xecc07f83548c87)) (q (w 0x91e12383568c8b 0x14dc2a381970a7d 0x5ac0d881ec86af 0x106020832683db) (w 0xfec21d82910311 0x1a40c5429185f6 0x17d62b885f50c8f 0x14f2324c3a708b9))) (q (q (w 0xfc050464b81f6 0x2dc04c403f864e 0x2de1db84368133 0x168a326c2e7041d) (w 0x112c21246478c8e 0x193e12883b0884b 0x2660d280990351 0xa7e180829f0641)) (q (w 0xc860cb81bf0b31 0x166606781b103dd 0x5c42ed859103e1 0x31618280c48ca3) (w 0xda41c9825b0a31 0x84e10985a08a33 0x18f22d0c1090c25 0x140c1934653882e)))) (q (q (q (w 0xbdc1d7842c8cab 0x196618283b68caf 0x96616d8259064d 0xbe2101c20304fd) (w 0xba4054465b8be6 0x196e30d865a8153 0x8462978211091d 0x196621b86590871)) (q (w 0x10b232ec4170855 0x121c296465f8756 0x61617481848cc3 0x11fa331c46d0169) (w 0x12ec29e437786ee 0x6740f9816b08ff 0x12ee33080d50896 0x138c25683c10065))) (q (q (w 0x7c1e0c26309ca 0x13a416a83d9071e 0x162c24680b50982 0x35419380c5097e) (w 0x12ec26182a70896 0x154a1c7c661033a 0x10dc1e183b306ee 0xc042a6844b07ee)) (q (w 0x4dc0a9802286ef 0x2240d581a3086e 0x14f40c282d10a86 0xddc216863d074e) (w 0xbec180854d0c76 0x7c2a4844b0872 0x2d41c782d305b6 0x130c25c858b091a))))) (q (q (q (q (w 0x67415384bb097e 0x198c281401f8cc2 0x158209bc661003e 0xddc011842d0706) (w 0x14f41d4844b077a 0x192c10185508347 0x198406a82a70346 0xddc21c41a38a92)) (q (w 0x68c16982db0c7a 0x5cc29e81370a92 0x13a40f9816b02d2 0x140c27c858b0992) (w 0x112c0ce801f09ee 0x7e29b866101aa 0x18ca09bc0f90aa1 0x21a0b4c417030a))) (q (q (w 0x15920b9c151007a 0x7e00f818580ba 0x68e100857b0ac1 0x162c193825f0cb1) (w 0x13fc12c82d5097e 0x112c15380d5098e 0x19640d581728407 0x19742178543071a)) (q (w 0xb5412c820305a6 0x162c257848d09fe 0x12fc26084c3098e 0x354153844b03e6) (w 0x159429b417382e2 0x67402ec05d0407 0x15540d1853d02e6 0x7e330801f08ba)))) (q (q (q (w 0x190a0b9c0f50a6d 0x3ec2a842d181f6 0xdde168853c85b7 0x8411486590781) (w 0xb540628327048a 0x13fc052827f010e 0x162c24c84e9091a 0x12fc26084c3098e)) (q (w 0x112c1bb81b10b32 0xb7433080d5054e 0x190a00fc01f0a6a 0x3160ce853701f2) (w 0xb6a00fc661003e 0xb4050422983fe 0x1954236849b0022 0xcc273847504c6))) (q (q (w 0x13ec01f402d88ca 0x31c245848d0932 0x3d429b8229005a 0x8fc30d845d07b2) (w 0xb242b082f90a6a 0x105c304863d0112 0xa9c2a1853d07ea 0x7040e181b90366)) (q (w 0x198422580d5003e 0x150c329853c805b 0x7c0dc802d05a6 0x7d42ce80a2805b) (w 0x29c216403f8362 0x134404a845d074e 0x354225803f0a6a 0x28620b86090112))))))) (q (q (q (q (q (q (w 0x282053c0530ac9 0x1824053853702d6 0x7c0dc81b30a86 0xaa016c02d0cc2) (w 0x254324402b800e 0x105c30484d1085a 0xb4c16e85430a6a 0x7c0dc81b3005a)) (q (w 0x2860538608805b 0xb40ce85430a6e 0x198400f81b30372 0x97c2ef81f2803f) (w 0x104043402d82f2 0x130c263848d09fe 0x7e00f854e8083 0x197a053c58103e5))) (q (q (w 0x10042ab417985ee 0x122a00fc01f0453 0x5cc29e42c98932 0x9dc03b829282e7) (w 0x7a413e801e80ef 0x125c29a401f8862 0xbde206856e85ab 0x18240d280530ac5)) (q (w 0xbfe17f852c86ef 0xc2a1c7c1710a4d 0xe9c219430b8816 0x38417782e5047a) (w 0x67407c8536877b 0x6442e586108783 0x14d21e1c5370366 0xffc2ab4433830a)))) (q (q (q (w 0x3e423ac55108cb 0x1442b2448b8a6e 0x115c1de44bb8326 0x12ea271c555077b) (w 0x9f406241198232 0x98225dc2ff018b 0x124a00ac015002e 0x112419042618ae2)) (q (w 0x17142e384688643 0x6a4029809889cf 0x2442c485d28ac7 0x15ee06480a68adf) (w 0x20225bc4b70925 0x10342a945818192 0x16761b982208b13 0x1652076c15b01d9))) (q (q (w 0x10242d5415b881a 0xfa620383e88b2b 0x1da2d5c4070c71 0x10443154077881e) (w 0x15e61b085788b8f 0x1682212c1b90849 0x103c1a74197832e 0xae01e802a869f)) (q (w 0x13420bfc40902fd 0x34c02044d1882e 0xb6226802c8083 0x142a069c44d0ca1) (w 0x103400145a188b2 0x172e20786268007 0x2da016c0d70059 0x15fa05bc2d905c2))))) (q (q (q (q (w 0x169c06bc481012e 0x6a41c684d485b3 0x27c1698089085a 0x3340108417014a) (w 0x336314857e813f 0xa5a170c40b0666 0x140411e42978b16 0x105c17885f702f2)) (q (w 0x6c4264837c89ab 0xeb41ee853d0a2e 0x14f21d6c175071a 0xb9401f823d07ea) (w 0xeb421682d305de 0xd9426a85350192 0x5d422485530772 0x8a420b82ff033a))) (q (q (w 0x1824044801f09c2 0x6e42a181b30452 0x16602c827a807f 0x1641fe833309c1) (w 0x105c13e81b30c12 0x9ee01f840d0452 0xeb620b82e109c1 0x150c01f822904f6)) (q (w 0x8140f9403f8372 0x6740ba84490192 0xe34289420585fe 0x81429a82f1085a) (w 0xfc00f81750892 0x8a420b855306ca 0xbc40608616840b 0x6b4264853503e6)))) (q (q (q (w 0x150c11b821b0a52 0x112413e8553040a 0x5d4114842300fa 0xfc00f82ff033a) (w 0xff41998642840b 0x103413e860900b2 0x1661148417040a 0xb640fe80b704fd)) (q (w 0x152427080fb06e6 0x162c274848d0b8a 0x12fc26084c300de 0x112406481f3014e) (w 0xa74114819d02ea 0x180415d421b85fe 0x125c022832b0236 0x12042c380a90596))) (q (q (w 0x10b407184e10666 0x86c29a82f101b2 0x76c0ec80390076 0x10c413e854d00b2) (w 0x7c17f807d07b2 0x105c102840d007e 0x81411483ad0452 0x9fc12280a4808b)) (q (w 0x31c18380b7076e 0x13a42468439086e 0x130c037858b0932 0x6b405384bf0982) (w 0x5d422480c90baa 0x16617f829d033a 0xccc1ad859d06a5 0x162c21b83b309c2)))))) (q (q (q (q (q (w 0x3640f9811d097e 0x14d417886170182 0x112413e854d00b2 0x5d4114842300fa) (w 0x103400f82ff033a 0x14741ad40598a86 0xc2c147835d07f6 0x10e421b82fb0766)) (q (w 0x162c252821f0562 0x139c25f84c30a92 0x6740ba84490baa 0x150c206801f05fe) (w 0xfc102804500b2 0x87c15880d080df 0x29c2e78548814f 0x10dc053c2fb0766))) (q (q (w 0x130c2c5848d0872 0x3640f9811d097e 0x14d417886170182 0x1034022805900de) (w 0x1f4224827d040a 0x6740ba82290846 0xfe01f801f05fe 0x1c42bd84b50a69)) (q (w 0xfc29f81bf053a 0x112417f8175033a 0x17d41488646808b 0x17142a4821f0562) (w 0x130c2b8858b091a 0x112406481f3097e 0x6fc17f819d02ea 0x16619085530816)))) (q (q (q (w 0x10e421b80ff014d 0x15c42c5848d0c32 0x3040f984bf0986 0xbc41d685430c2e) (w 0x153420580590a6a 0x6fc1908553008a 0x1f4224827d0a7e 0x6740ba82290846)) (q (w 0xfe00f803f05fe 0x6cc0dc80a10a85 0xa1c1a38136808b 0x172202cc3b90876) (w 0x162c02c8553081a 0x15ec0f984bf0aea 0x5c422480c90362 0x14dc02280f50a7a))) (q (q (w 0xbfc14e8229007e 0x1dc158822280b3 0x10ec17d85650c1e 0x162c08c85530772) (w 0x7cc2a684bf081e 0x112425d801f00b2 0x11407a853d02e2 0x14dc0c285350192)) (q (w 0x16617f8229007e 0x6fc2a9857d0121 0x14fc17f81990892 0x1222037c54d00b2) (w 0x6fc0cc858104c2 0x1de17f8071053a 0x8841aa837509c1 0xa2c25b84ee8143))))) (q (q (q (q (w 0x2841bc8355042a 0x1c414e8497022a 0x10b407185350a9a 0x2861ec8431082e) (w 0x12fc2ad80f709c1 0x2842a185b90ae2 0x1bc03b853505e2 0x11241ec854d00e2)) (q (w 0x66401f85370452 0x14fc00f81bf05fe 0xe742c0405980b2 0x17429a406f8332) (w 0x13cc239801880ef 0x14dc07c84e08143 0x1ea01fc03f014f 0x13c03a407b881a))) (q (q (w 0xffc2a840a9815a 0x10041de8556815b 0x2de01f8555003e 0x2de05b86410a59) (w 0xe4c0f68577067d 0x70401740d186d6 0x36620b8340805f 0xbaa07bc4170859)) (q (w 0x11e4115411585c6 0x5ac0c04119864a 0x2d624680b48237 0x47629e80f10c09) (w 0x152c09bc05f0405 0x7b6032853483b3 0x17c2b242058192 0x152a10dc54b042b)))) (q (q (q (w 0x152a115c53500ca 0x3cc302427b8452 0x9ee13d8475050f 0x6a20bbc1770789) (w 0x11242b741a98712 0xfc271801e8523 0x141a158c27b0a96 0x181215dc5d30772)) (q (w 0x9820adc55302b6 0x56c250853f037e 0x154c1aa80ff0256 0x11141c681750576) (w 0x10b407185550702 0x8842a683bd0856 0xdb405b8017033a 0xbb42a885490a6e))) (q (q (w 0x9ec20b84310562 0x10dc322812a81c7 0x12fc261858b094a 0x4ac10281f28257) (w 0x11240ba82910aa6 0x8842a685550702 0xdb405b8017033a 0xac42a885490a6e)) (q (w 0xef407185430372 0x60c2a440e384f6 0x7b2095c0b70a6e 0xefc27d825d09a6) (w 0x85c28480b50232 0x152400b82a30aa6 0x2dc06a83010896 0x16fc30240b58a6e))))))))) (q (q (q (q (q (q (q (q (w 0x182429f8057016a 0x6cc0df81c30382 0x9ec05b854d00fa 0x2d60b585dc80af) (w 0xfac1fa81db02f5 0x14fc08c83b304ae 0xdfc1ea82170a12 0xdb400b82a30aa6)) (q (w 0xc042a885490a6e 0x9cc1d4856906de 0x108c02b80b50a7a 0x15441b68017033a) (w 0xac409585550896 0x2dc06a854d0a92 0x14dc071854f04f6 0x150c21281ec80af))) (q (q (w 0x14dc0ce854d00ae 0x2dc071854f0562 0x155402c821a80af 0x38e13d8057077a) (w 0x15c071801f0435 0x67425d81d880af 0x35c21640e3816e 0x1642a582ed01b2)) (q (w 0x105c02b83bd0aaa 0x5ac09b40d784f6 0xfd429e81b103ea 0xc8c28184c90366) (w 0x2dc06a83010896 0x3642cc864a81b3 0x119c19185030992 0x152c31f82d30ad2)))) (q (q (q (w 0x7c06a844b0602 0x105c07180d70a9e 0x10c413d842303d2 0x152405b854d0546) (w 0xf0405b40d780ae 0xa8c2e640d980ae 0x130c24685490a9a 0x2dc06480d903de)) (q (w 0x4dc06b85430372 0x6ac02c854b0892 0xef42aa80d70a86 0x1642a581ed04f6) (w 0x192c13d83bd0aaa 0x1094115405780ae 0x153402b854f003e 0x15e06c80d70a86))) (q (q (w 0x4da02cc1b902ed 0xe4c19f40d7833a 0x15242a8836903fa 0x35c2ea84c10a0a) (w 0x150c0dc8449016e 0x179c128842d082e 0x19429a82ed0506 0xfc1ac854b055a)) (q (w 0xa1413d83bd0aaa 0x3c429e40d980ae 0xfc2a5860501b2 0x36613d83bd0aaa) (w 0xc3c25e85850995 0x16ec19b820f0b96 0x181414180d90a02 0x152c1ac82ed055a))))) (q (q (q (q (w 0x1f41de8555007e 0x9ec02b8285016e 0x1d626b8074807f 0x7e01f801f0a95) (w 0x134405c816908b9 0x150c29a84670c12 0x2d40d581b10366 0x2d621181e90236)) (q (w 0x2660a0805f0131 0x18f4173856905ea 0x12342fd40b9882e 0x2e42a184690986) (w 0x9f41b680b50a7a 0x38c29b8549002e 0x7c2a780d50896 0x2dc13d8057007e))) (q (q (w 0x15440f681e90862 0xfe00f8287003e 0x7e01f8215003d 0xe3a01fc0590a85) (w 0xcec30240578772 0xa0c104823c816b 0x187c2cf814c8173 0xfe421080b881b3)) (q (w 0xfd408a8605027e 0xacc0d981b90a86 0xd642f840b9803e 0x4562d1855281e3) (w 0x153208cc11f0ab9 0x12bc0a6411b80e2 0xdf40d284c1025e 0x105c0d881710726)))) (q (q (q (w 0x1142a1853d0a6e 0x2dc0d981b90172 0x11622482b104f6 0x3440c082410029) (w 0xd741bc83e10a6e 0x3240f784c508fa 0x3c42a640158726 0xfe411285a88173)) (q (w 0x47e15982ed01e3 0xc2400a853b0c09 0x16241d982fb0172 0x8dc21b84390aa6) (w 0xacc18e827d038e 0x12fc2c5801f0562 0x324224804503e6 0x158a00ac1b1016e))) (q (q (w 0x7f4097828304e2 0x85429b80d1029a 0x15441c981b1013a 0x2e400a85428173) (w 0xac408f82b305da 0x1304257801f04f6 0x11242a8804503e6 0x13b200ac0b70192)) (q (w 0xee430285530b12 0xdac11e83dd04e2 0x14dc1c683a1075e 0x5429e80f5085a) (w 0x3240f984c508fa 0xac408f82ed016e 0x114224801f04f6 0x5c40b940158aa2)))))) (q (q (q (q (q (w 0x35c00a404582ea 0x5615880b7008a 0x138a05cc01b0a6d 0xc8a00ac27b002a) (w 0xbc21c40d18c0e 0x54c07280290046 0x49404d83dd00ae 0x11f40b680d902a2)) (q (w 0xdac2c584af094a 0x12fc26084c3098a 0x38c10a86210a6e 0xac405b81b10726) (w 0x1554022844b030e 0x16a42cd40238a9e 0x14f410082f30ad2 0x10c40f4845d0046))) (q (q (w 0x10d2011c27b0562 0x12b41c6814d070a 0x98c16984e501ee 0xc942f482430646) (w 0x126425784ff013e 0x12fc26084c70b16 0x85429b816b03ea 0xc0407184250a86)) (q (w 0x89c14d82af0a9a 0x32413d82b1003e 0x6c41ec844b016e 0x154c1b0833e8053) (w 0x1814141854103fa 0xe341d383e304e2 0xbc078842c805f 0xbe10a853701c2)))) (q (q (q (w 0x181204dc2a10b05 0xd6420783fd067a 0x16a404d809f8a9a 0xbc16982f30ad2) (w 0x1304263850509fe 0x85429b816b03ea 0x7c0d8802901c6 0x32413d82b104fa)) (q (w 0x8c2a7844b016e 0x150c14082728053 0x7c157854d084a 0x38c1ec82b10846) (w 0x3c431e402f84f6 0x26604c853c81af 0x150c0d68059013d 0xb9c2b485a90132))) (q (q (w 0x38c01780d705e6 0x7a401180290a7a 0xac413e801f0862 0x153c05b809d04f6) (w 0xac40f68551002a 0x8e0748394802b 0xa617682b30231 0x18fc2a68417007d)) (q (w 0xa42a784310c3a 0x7c13d82b1002a 0xfca017c1e9016e 0x16a42a68359081e) (w 0xb4c17985690136 0x7d426384ff005e 0x8540d8853702d6 0x35413e81ed01c6))))) (q (q (q (q (w 0x54014854f0896 0x2dc00f827b0562 0x124a00ac0150c96 0x12fc2b881bf0332) (w 0x5429f81710b7a 0xd7c02b4029816e 0x15341ac8646805f 0xbc2a98029007f)) (q (w 0x12fc262857108fa 0x66413e81710b7a 0x5429f81bf016e 0x11141de85550566) (w 0xac400f811f0856 0xa6158811d04f6 0x19429a81b10239 0x80a014c2b10052))) (q (q (w 0x15c401f855307be 0x17c29a8599097e 0x35c29e827d00ca 0x1534157843103d2) (w 0xa42a7844b0b5a 0x5429f8199037e 0x9ec158801f016e 0x43c08685e48053)) (q (w 0x94017c1890316 0x15c401f85530042 0x108c2338599097e 0x112c2d6854d055e) (w 0x6fc13d82ed0a9e 0x5429f80b70332 0x29400f82b104fa 0x6c42cc84c10932)))) (q (q (q (w 0xc7c211846705a6 0x153c225827d05ea 0x6fc13d802905da 0x2dc00a853f0332) (w 0x96158811d0562 0x157421682710901 0x16b2014c2b3023e 0x6fc05b81990896)) (q (w 0x153a01fc0150a7e 0x18742a6803f0052 0x7c012855104f6 0x12940cb40298562) (w 0xdcc26185550aa6 0x14dc22581ef06f6 0x153c18f81b10b6e 0x119c2408335041a))) (q (q (w 0xb9c2b482ed05ea 0x9f413d84230052 0x14fc0df80b70332 0x7c0128551002a) (w 0x942a8864b0562 0x7e20f81a8802b 0x14fa012c3a30851 0x2e402540298332)) (q (w 0xb6a01fc16702d6 0x10742a2405786d6 0xf2411e40598822 0x10fc30d831700bf) (w 0xb7405140658882 0x100402c83768133 0x1662a182290366 0x10a204fc5af0a9d))))))) (q (q (q (q (q (q (w 0x19205bc317074e 0x175c2038555089e 0x160429a4065802a 0x2e62da8069030a) (w 0x34622082fb01a1 0x33206bc36b0249 0x3360bc823d066a 0x14dc06680d70aa1)) (q (w 0x9d429c8162819b 0x33411d83170b56 0xf64203819501fe 0x3340348080819b) (w 0x4442a480d5094a 0x130c24680b90a6e 0x16bc2a780450c3e 0x2a2066c0150bae))) (q (q (w 0xb742c080a3018e 0x2e429b80cd0a6a 0x13042618499091a 0x1142a7861f01aa) (w 0x175c2d780650a7e 0xb1c02f4065802a 0x113c10c85c7087e 0x6d40db806480bf)) (q (w 0x153411480590366 0x19604f854c80b3 0x16415385570bae 0x16620081b3002a) (w 0xaf2054c0710a7d 0x12cc2e340b98192 0x196c2e340cd889e 0x113c2a184d1077a)))) (q (q (q (w 0x9f429f8555036a 0x36600a85d70366 0x110429a82fb0171 0x175c14e844f00be) (w 0x1a42aa80150812 0x17e0d980d90b62 0x10a42f983890479 0x150c0d2861b0856)) (q (w 0x175c0d9853f036a 0xb2404c40b9802a 0x53a06cc0d50b02 0x13042f684af0056) (w 0xe3429e862102e2 0x8f407b823f0cae 0xae29a80d50ac2 0xac071c14505a9))) (q (q (w 0x4bc06c85350bee 0x150c30481a50112 0x153c0da81bb037a 0x2e422284510a7e) (w 0x175c14e81b30152 0x1582015c05f002a 0x2a62158429070e 0x2e630d85ef0851)) (q (w 0x113430f859101a1 0x10fc05485350192 0x2e206cc0150bae 0x3642a780f18bfe) (w 0x114204829d087e 0xac0d980150bae 0x1a40c840d980be 0xae0d9802b0812))))) (q (q (q (q (w 0xb4c2b083030645 0x12340158080821b 0x153c06a861f0986 0x17c02280d908a2) (w 0xae02c8229053a 0x175c0d280eb092d 0x150c11481b3002a 0x1640d5847e80b3)) (q (w 0x14c2fe40598056 0x17e1af83ba80a7 0xb4c086825f064d 0x3ae271854e81b3) (w 0x150c29e80530c11 0x16429a81ad0362 0xae114802b0366 0x114422083150661))) (q (q (w 0x1532029c09f0a9e 0x10240c78113069e 0xbec30140598a6e 0x27e068844109ee) (w 0x1254221838307a5 0x16342af832705f6 0x84237410d85ba 0x29413f82170012)) (q (w 0x126c274828b00fe 0x140c27c84eb08da 0x113c2aa810d09ee 0xa9c16e8059013e) (w 0xbdc08b855300a6 0x175c03e85350a6e 0x10240c88069002a 0xa420483c28013)))) (q (q (q (w 0x192015c02b033a 0xeac2d34053854e 0x542ac40598b4a 0x324051402b8056) (w 0x27e153854e80cb 0x28e1d2837b07cd 0x14d2086c02b0b81 0x541148451039a)) (q (w 0x1cc17e805e821f 0x101c202854d0aa6 0x13fc19182fb087a 0x131426384eb08fa) (w 0x15440f78171097e 0x120406a853d089a 0x68c29f80a90aaa 0xac066809f0a9e))) (q (q (w 0xe3421582e905a6 0x8a400a85d70852 0x1534126864280bf 0x4342a484930aa6) (w 0x15c40c285370222 0x155406a81ef097e 0x17c222854f0a7e 0x175c015827d019a)) (q (w 0x17e114810f002a 0x35422685930c41 0x27c2a785550a7a 0xe6c1d0843d05f6) (w 0xb4c174823d0172 0x175c21584290c36 0x542039c409002a 0xf841ee83b509b2)))))) (q (q (q (q (q (w 0x9e42bf40a986ca 0x2a42a9833307fa 0x10b42f58481057e 0x15542a784450812) (w 0x52a054c05d089e 0xbf426c80dd0262 0x13413b854d01b2 0xe0c19a83fd0afe)) (q (w 0xb4c2b083270646 0x17400884090152 0x111404f854f04b2 0x190c325844f0aaa) (w 0x12bc246847d09fe 0x130426184c5098e 0x155406a804503de 0x1cc222844f0a9e))) (q (q (w 0x175c015827d00be 0x14d4114810f002a 0x1340ce8076809b 0xc740758228809b) (w 0x2e4172842a80bb 0xc4c31780150bae 0x1ba02fc229080e 0x14fc2a6829d00e2)) (q (w 0x13402f806f8056 0xa64117822280bf 0x175c078843e80e7 0x17c1148409002a) (w 0x5408282288153 0x67c09c847a8173 0x23c005824501ba 0x194052827f011a)))) (q (q (q (w 0x12e424c84e90186 0x1140f584bf0982 0xbbc172823d0706 0x150c01d80b905a6) (w 0xac05481dd03ca 0x17c02e82290192 0x182c21e408f809a 0x14c2a681e30626)) (q (w 0xf64204808f053a 0x17c02e82290bae 0xbbc316405d802a 0xc4c2cb8329087a) (w 0x15340f2821f04d2 0xaa414e80530a92 0x102402e808f0536 0x5402f82290bae))) (q (q (w 0x175c05b806e80a7 0x1760268229002a 0x8a400a85d70c35 0x542eb842880bf) (w 0xc401f408f8452 0x25c03c82990446 0x23c1d483e50a7a 0x1f401a81df03c2)) (q (w 0x10f422081e9013a 0x8f413a80150bae 0x101c02e857300be 0x134029822900de) (w 0x8b429183ee8063 0xa6403982930446 0x59c01881e70176 0x10f41e6844103d2))))) (q (q (q (q (w 0x8f413a80150bae 0x101c02e857300be 0xc6026822900de 0x21c003803d005d) (w 0x15c424c848d014a 0x7ac25f84c10986 0x32401585530062 0x14c2a782dd013e)) (q (w 0x14da017c53f009a 0x188c0be854903fe 0xe9c17c824b07da 0x2fc02483e90aa2) (w 0x9f4215802f0796 0x542eb854f013a 0x134029822900de 0x4ec08580e6805f))) (q (q (w 0x13d423084ad08be 0xc34018c4f309e2 0xb7c003806b0582 0x160404383230156) (w 0x123427f8099014a 0x130426184c70932 0x113401681ef097e 0x1bc142802f0aaa)) (q (w 0x32401580150a7e 0x14c2a782dd013e 0xe8c321402d809a 0x9f42aa8229011e) (w 0xdc02b81a6805f 0x12c1d9807b0a6e 0x95c0f2843d0c1a 0x344034800f05f6)))) (q (q (q (w 0x1634193801d008a 0x13fc0528581010e 0x131c24c848d08fa 0x7bc26084c3098a) (w 0x102401783d9089a 0xb7411485d7005a 0x32401580150a9e 0x1f40298035013e)) (q (w 0x3140f4804d013a 0xbe2278228805b 0xb04186800b0061 0x13c05880a504fe) (w 0xb7429880410132 0x153c2c0858d05be 0x15541148451013e 0x13a424684ff005e))) (q (q (w 0x130426184c70932 0xa429f81ef097e 0x1114064802b002a 0xc622882288053) (w 0x42a180ff0269 0x11c42ca81930a7a 0x102429b801901ea 0x65407f83488003)) (q (w 0x40c30940198812 0x12c01b814908c6 0x640ee81e50a86 0x48c1b283bb07b6) (w 0x15d40f485530002 0x11f426184a5097e 0x1c00e800f098a 0x7bc2608499014a)))))))) (q (q (q (q (q (q (q (w 0x62aa804504ae 0x110c0bf834b0465 0xda003c409032a 0x1c0f2804b05a2) (w 0x95c0fe800100f6 0x9fc160801d0a92 0xbec05285db064e 0x1a402780b1001e)) (q (w 0xb7402080990bae 0x1604043858d05be 0x27c01a854f0452 0x123427f85550062) (w 0x131c24c84e9005e 0x1f40f784c10986 0xac00a827d03d2 0xa422280c9013a))) (q (q (w 0x1e018802c8003 0xecc004813302ad 0x63c221854301fe 0x175c204809d0c12) (w 0xac0f884c5002a 0x28403f40098192 0x8c2007c075061a 0xa1415c823502be)) (q (w 0x150c00d808d001e 0x95c00481dd03ca 0x8400581fd05f6 0xc9c04480af0582) (w 0x194052827f0b1a 0x1264274848d09fe 0x130426184c70972 0x34c0f88549097e)))) (q (q (q (w 0x3d42aa853d008a 0x153c16e8229089e 0x67429b8007013e 0x1f401481870002) (w 0x324015801504fa 0x15640168445009a 0x95429e4001802a 0x425a85350362)) (q (w 0x1e29b821b0003 0x63a004c59b0c49 0x178c04880ff0366 0x35a005c5750b16) (w 0x8ec1d8400f82de 0x6c40fa40198472 0x102c313401b819e 0x12242b8818c803b))) (q (q (w 0x142a010c0710a62 0x91419f402986f6 0x11da015c39702a2 0x6840cf808b011a) (w 0x7e00f8146805b 0x1432017c4470b59 0xa22018c5cf094e 0x72414b403580e2)) (q (w 0x113431885da806f 0xfe1cc83e6807b 0x154a020c3710aa5 0xce42a940458666) (w 0x12e1a283d68093 0x154a026c3cb0aa5 0xd4c2a9404f86a2 0x15e1ad855280a7))))) (q (q (q (q (w 0x48202ec34507a5 0xdcc2a9405f868a 0x1a6205855280cb 0x154a037c4050aa5) (w 0xf3c2a94073878e 0x1e61e8855280eb 0x154a03dc21f0aa5 0xd140b0407d869a)) (q (w 0x21e28a855280ff 0x154a044c48f0aa5 0x91c2a940038006 0x23610885528117) (w 0x154a047c2e10aa5 0x1642a94091816a 0x7600e855280b3 0xb204bc2af051d))) (q (q (w 0x2cc023402d835e 0xb2023c1fb02b2 0xabc08a402d8a56 0x27e026843c8133) (w 0x17a050c04507f9 0xa5202fc5d9039e 0xa32052c06900f6 0x21a054c2a100e2)) (q (w 0xacc2a740878756 0x2be22d854e8157 0x153a058c4570a9d 0xad42a740b385da) (w 0x2de22a854e816b 0x153a05cc2ef0a9d 0xc442a740bb8626 0x316133854e817f)))) (q (q (q (w 0x153a064c2ad0a9d 0x36c2a740cd85ca 0x34e06f854e81a3 0x153a06ac32d0a9d) (w 0xc7418c40d7865e 0x36e18e831a81b3 0xbe206fc31d04d5 0x2ac16640e7863a)) (q (w 0x28e13280a28157 0xb2075c44d0a31 0x2cc215402d835e 0x25a055c0ab01e3) (w 0x104c24f409780f6 0x542a340f5882a 0xc2085c5d7020b 0x14b429f816f0336))) (q (q (w 0x152429b853d0aaa 0x7dc02881910a96 0x10bc222800d0182 0x8f402d824f0416) (w 0x108c1a185a1000a 0x104c20b83f107ee 0x3e407a8287082a 0x152a006c0fb01e6)) (q (w 0x66c2904031850e 0x14fa060c1c50212 0x15540b780c100fe 0x16c032837b0a5a) (w 0x15fc29b853d0a92 0x3e42eb84170a86 0x306006835d01f6 0x12e4009c0130059)))))) (q (q (q (q (q (w 0x5bc09384a10946 0x74407f85550076 0x6440c980410366 0xfc4028807f05aa) (w 0x16c296801706ba 0x31c009402d8a6e 0x12e425182a905aa 0x71425484910942)) (q (w 0x14b40cd84170a86 0x5bc2aa401380b6 0x4c094812d0082 0x5c016853f0336) (w 0x14dc29e805b0a5a 0x175c20b85430afe 0xd7407d80f301f2 0x42c0608031001a))) (q (q (w 0x4e0cd85b2801b 0x137200ec0910039 0x25a016c207099e 0x7a018c06904de) (w 0x1bc04f401f882e 0xfe039803e8077 0x92028c58907f9 0x342974025801a)) (q (w 0x2e207800a80b7 0x109a03fc07b0701 0x2e411e40918172 0x2fc01d4097819a) (w 0x27e00684288077 0x3061a1824907cd 0xe2012c4590049 0x86a01cc0d301a2)))) (q (q (q (w 0x152a053c537014e 0x3e42a882150806 0xa141b18002818f 0x11e02381f881a3) (w 0x10aa050c00d0141 0x193c14140d3801a 0x3c421783f90826 0x2ae05780aa81eb)) (q (w 0x29207cc0110905 0x144428640a584de 0x3fe155852c81f7 0x37a085c4130c29) (w 0x141c2bc40df8c6a 0x236006808c821b 0x432081c1030bf1 0x147c002410d86d6))) (q (q (w 0x43e16283fc800b 0x44622c806d0c85 0x1902089c0150a8e 0x193404641158802) (w 0x14a02dc08900b6 0xe6c1c3805700fe 0x41a03fc04900d2 0x96c12f8301060a)) (q (w 0x15d407e83650772 0xe940604089888e 0x25c2d484848183 0x2c407080b10172) (w 0x2c60b78526812f 0xec202ec16500b9 0x5240a340b98292 0x26004853c81fb))))) (q (q (q (q (w 0x7a083c1490ad9 0x52400c401f8292 0x3d60a480f48033 0x45e12882530505) (w 0x20e0cd80710105 0x3402880550afd 0x9bc04c4055808a 0xb5c061813c8133)) (q (w 0x133401684ab0066 0x81c0aa80e5070a 0x3c058814d02da 0x3ac299802b067e) (w 0x6c4000836b0726 0x130428284af0932 0x131423e84c3094a 0x5bc0ce844d0036))) (q (q (w 0x6e01d8558801f 0xae138841500a1 0xe2a016c2e90a69 0x1164036403381da) (w 0x14603d808a8077 0x156203dc0df07cd 0x2dc2ac408b8176 0x10e0578042816f)) (q (w 0x11e0c780470321 0xb3a05dc0bf0ab1 0x33402140bf873e 0x2fe20980be8087) (w 0x3c201fc041007d 0xdac05840c3882e 0x1fe1cf807e8163 0x1562069c0d301e9)))) (q (q (q (w 0x101c2ac40df8812 0x3ae20c855881cb 0x156207ac41b0ab1 0x114c2ac406f80de) (w 0x47e22785588233 0x1562026c04d0ab1 0x1e42ac412183a6 0x4960ea855880f3)) (q (w 0x1562093c1d70ab1 0x10fc2ac407580ea 0x4ae22085588253 0x12a096c43d0ab1) (w 0x10c406d404b8862 0x24e049853481b7 0x19a04ac0950a69 0x2740734067813a))) (q (q (w 0x4b402e812a813b 0x15c045822080bb 0x39e0248075025a 0x84a05ec0bd01b5) (w 0x190a06dc26f022e 0x1ea046c459011a 0xe8c020805900e6 0x16604b800d00b6)) (q (w 0xc202dc03b0119 0x442018c099017a 0xa622c805b0052 0x29202dc10700cd) (w 0x3ac11e4067855e 0x6c11e407381ea 0x151a00dc0b700e6 0x1ee030852d0002))))))) (q (q (q (q (q (w 0x22e04580e50259 0x882046c0c901b5 0x15a027c04f0116 0x1bc03a80eb0066) (w 0x15441b485488067 0x1b42aa40578aaa 0x22e12d80fa80db 0x11a04bc0190139)) (q (w 0x3e2023c12101be 0x26624e846d0202 0x39a052c0790071 0x3c205ec06f01d6) (w 0x429640c98962 0x3262eb80c881b7 0x155a06fc0630c85 0x32605686430192))) (q (q (w 0x14b206dc0db0a95 0xe1c05c4007800e 0x14b2073c4290c36 0x4742a540eb81be) (w 0x47c2aa40f18002 0x10a404b842a81eb 0x3c42a340978c36 0x411540f181d6)) (q (w 0x1544078800f0a8e 0x3e07585470192 0x152c00780f500d9 0x3ac23a85470002) (w 0x3942a6400f8a6e 0x1c077800e80db 0x1e2a3800f0246 0xffc2ab800f8222)))) (q (q (q (w 0x25a075c5510aaa 0x4642eb806100c6 0x1c07583d90192 0xe9a030c55108ca) (w 0xb621480e1005a 0x10cc0078137012d 0x1c08c80c90a6e 0x46c0c640978bae)) (q (w 0x1284094857101ca 0x42429283670366 0x15540b7853f0336 0x14b404b800f01ce) (w 0x11c2eb80610aa2 0x3e23a80070232 0x1552030c0970915 0x3c00385570052))) (q (q (w 0x1fa04bc55107fe 0x49c09280d9043a 0x6405c8129025a 0x175c214861b01ce) (w 0x48c007806f0192 0x11c030809707b2 0x155a007c557000e 0x3e003800f0232)) (q (w 0x14b42a4819b0115 0x15441ff800e8033 0x12403a8052801f 0x84036404980de) (w 0x860cd810900ba 0x46400780090c85 0x2b42ab85d7000e 0x155a004c113000f))))) (q (q (w 0x262aa8009022a 0x38401684130c6d 0x29c091805a801f 0x155c01d8459001e) (w 0x2400380150a8e 0x262aa855107fe 0x1532007c1ed0c85 0x2c2a6402d80ce)) (q (w 0x2c429f850f09fa 0x15441c983b9021a 0x2ac22380a702de 0x542a385570c86) (w 0x5c0070012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(1,963870936511217766),(2,15234908262),(3,1867902),(4,15301738541),(5,1026931224281407533),(6,16980599013),(7,1867804),(8,84628054252205136379322373),(9,316951037621258178709734891545),(10,1040449),(12,33233783137829458072926227750080348201),(13,8892384597999451160672),(14,137453383622758),(15,9335119960524142624813),(16,2854835707660427207658228397992698967746650137),(17,1108003168359571608),(18,139104396026049),(19,3763460089245669244944),(20,139104395731046),(21,9335070435223637778534),(22,7859218298991129968726),(23,314470925711950900654416257049),(24,65894390228326215200850017),(25,584378731273421983326170759270),(26,103367843486943064868970521),(27,15237587135462965174319),(28,95668317397088),(30,18777313062001057206856291759597944864),(31,9445818462457472614502),(32,132506789388390),(33,139102919336032),(34,15369789542),(35,140750441865342),(36,1058473466921992294),(37,1080995313886421095),(38,132507191197798),(39,42540367076656659825509152104693678176),(40,609136625364841449492237844582),(42,139103590342758),(43,131956697792617),(44,9445872508951535878246),(47,532372554610990411323010080871),(50,128108474212454),(52,16577650790),(55,16576921702),(57,16845996158),(58,131407411134566),(59,327708),(60,131403384602726),(61,12885598236),(62,128106460668006),(65,314463369556517323109019361288),(66,174243349399718713272202334999125107589137),(67,1139536613565079654),(68,124826276857168573766443049),(70,71637267518374519974199392),(71,137454323163238),(72,9445872513899808006240),(73,102814740275228),(74,120409073868828),(76,71946574860351725299702227024182771737),(77,871548477969045276132028710937),(78,8154442781860312129565),(79,140754468831461),(80,1139545961024602214),(81,9445818464106740031689),(82,8818268830894268399712),(83,40),(84,103366736668787292517097497),(85,1139527817203556448),(87,141304224292960),(89,139103053717600),(90,119311307055200),(91,141303418437728),(93,122610244370528),(94,77379923325862104066211936),(95,1139541563380900010),(96,77380144857964065217855693),(97,1153060607123480672),(98,132505178546272),(99,169),(102,139103053766752),(104,453135323713980694441245728841),(105,633901773527633392103808827437),(106,9445732885817342558304),(107,9445732885816805687392),(109,14228324417),(110,3911115109376611991556),(111,1867929),(113,129205167022108),(118,100067035119783),(123,139104060407995),(124,5679292583396372769274654231887897),(126,9224425985283003203629),(127,83569393999945),(128,89464347826481709439066147),(129,108203546837467972772372515),(130,1572991),(131,125355601059885),(133,140754468823269),(135,1126035161941254363),(140,141304224292990),(142,1744940),(143,141304224686206),(149,9445859000900962992254),(150,9445859000902036996222),(155,1744936),(161,129205569806511),(174,693320777689975230534252699656),(246,1744924),(317,252),(323,1876181),(335,106390158108042179981795401),(347,119310501748832),(362,1327132),(367,871548477452536439868466921501),(423,118210252169378),(427,105565331456057),(565,2892119),(566,3547417),(576,139104127590618),(579,153),(600,141304223744096),(621,360476),(623,316941969976562750889574768665),(640,139103993372892),(653,2596428233035879711148225352409113),(691,864796144299327633),(693,13023977846617617997911),(698,3383655),(703,1876114),(711,1126035161941237907),(726,316951037030890312406325977113),(737,316951037030890310757058535449),(744,316951037030890310756991311897),(752,2892057),(756,871548477969045275582340005917),(770,1745058),(772,139100973129882),(788,1126035161941205139),(795,139103926198300),(801,1867988),(805,1876012),(814,140754468700347)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2478605,get4 s2478605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2478605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x37c29685d10059 0x190c0558447014e 0x2400a85470aae 0xb60c3800b000e) (w 0x9c04c84ef0151 0xbc04281c90396 0xa84038819b0196 0x18c2a6852d0602)) (q (w 0xb42a18417003a 0x5bc00782270726 0x111c2a880a706d6 0x151c2ab86430156) (w 0x2c0038009002a 0xc0158030801f 0x18c0838605000a 0x2ac005800f0a7e))) (q (q (w 0x155c05381230c86 0xffc00380150a8e 0x4dc32140038aa2 0x190c0318018800b) (w 0x141c9816f088e 0xc00483d900ae 0x572005c0070aa2 0x5c065854d081e)) (q (w 0x14b407f80d101d2 0x14fc03181ed0c0a 0xf8428b846d0016 0x15441c9844704b6) (w 0x15241ec8057000e 0x140b786430006 0x8c29f400b8012 0x153429680170106)))) (q (q (q (w 0x23414d80b50c0a 0x10bc069854307e2 0x2bc05980c30856 0xf642ab80050016) (w 0x1c00a85470012 0xffc32180030a92 0xe321811d0aa2 0x192c0014005850e)) (q (w 0x261d58002800f 0xa005c0f30005 0x1204001400f873e 0x5e2808002802b) (w 0xa00cc57f0005 0x28c001401d811e 0x9e02080028047 0xa015c0650005))) (q (q (w 0x21c001402d808a 0xc601f8002805f 0xa01dc09f0005 0x3040014025804a) (w 0x360068002807f 0xa020c10b0005 0x15400140458142 0x15605f800280a7)) (q (w 0xe08f80590005 0x15e05e802b0091 0x10b400b80090479 0x3c0194017801a) (w 0xac028400f805a 0xb52015c069005a 0x24c00c40338016 0x137c2a181b30c12))))) (q (q (q (q (w 0x153418085d10b5a 0x111c002854b0056 0x14b40cd80290aaa 0x31c29b853f090e) (w 0x72015c10504f6 0x11ac01a401d801a 0xb4c00e854d053e 0xa9c014855501ee)) (q (w 0x152c08284870a5a 0x7a00ec549000a 0x1c00e8015012a 0x18a400c401d820a) (w 0x150c2e1854d00d2 0xac2a4851b003a 0x31c29685370336 0xa42aa8447090e))) (q (q (w 0x142a5802d020a 0x7613d800d0a7e 0x46421580410c6d 0x152c03d801f801a) (w 0xa600e827b000a 0x10a4215810f0029 0x1bc006802d0232 0xd6162809c8057)) (q (w 0xb400b858f0031 0x1bc0228035001a 0xa413d802f003a 0xf42aa4017800a) (w 0x5c2a48003054a 0x1c06781b102d6 0x14dc015854706ae 0x7401482dd018e)))) (q (q (q (w 0xe002854b04f6 0xb402680b7009d 0xfc039401780de 0x5c016804d016e) (w 0x8c018801a802f 0x9c05b8017018a 0x240484017809a 0x33400a4009801a)) (q (w 0x15200dc03b0cba 0x7603a804901da 0x2ec06a80a50259 0x12c4037800d019a) (w 0x15c03e801c8047 0x3f2007c4b1001e 0x54214401d812a 0x2bc0068043004f))) (q (q (w 0xc082827b0053 0xadc01180268057 0x9ec01584b1001a 0xe406b40238006) (w 0x4b42b3807904da 0x1bc06680bb0256 0x12c4004800d002e 0x8f4063800e802f)) (q (w 0x42968023002e 0x24014801b0a8e 0x152c015827b0962 0x9ea000c0050006) (w 0x72000c00100a6 0x3e2001c23b0842 0xdc08183270bc2 0x32c22385750112)))))) (q (q (q (w 0x152004c00106ca 0x18dc0a1804b01c6 0x136c001801501ee 0x155403b80130a86) (w 0x372001c001004a 0xb7c1ee806b0722 0x4404081010bd2 0x122425084f70a1e)) (q (w 0xd940cd800902de 0xb7400380c70a6e 0xa9c29f80030196 0x111c1dc80050a96) (w 0x413d80250aaa 0x402f834e8007 0x15342b5809a800f 0x6406582dd000e))) (q (q (w 0xc06380330016 0x942aa83b9088e 0x4002854b04f6 0xb0c01085368007) (w 0x10400a853f018e 0x464214842b008e 0x942968003003e 0xa4000827b001a)) (w 0x62a3848704f6 0x121c000800501b5 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h60 h61 h89 h90 h92 h94 h122 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478605 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1727,(R u58 (R u57 Z2952 57) 58),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z569 u10 10),(R u74 Z2156 74),Z3390,(R Z569 u10 10)⟩,⟨Z919,Z2388,Z3763,Z919⟩,⟨Z1227,(R Z2699 u124 124),Z1227,Z1227⟩⟩,⟨⟨Z261,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3150 121),Z261⟩,⟨(R Z674 u10 10),Z2230,Z3508,(R Z674 u10 10)⟩,⟨(R Z966 u67 67),Z2456,Z3875,(R Z966 u67 67)⟩,⟨(R (R Z1470 u25 25) u61 61),Z2788,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 Z1906 37),Z3260,(R u7 Z341 7)⟩,⟨Z758,(R u37 Z2291 37),Z3615,Z758⟩,⟨Z1058,(R u82 Z2574 82),Z4053,Z1058⟩,⟨Z1562,Z2821,Z1562,Z1562⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z2033 u39 39),Z3321,(R u90 (R u74 Z478 74) 90)⟩,⟨Z807,Z2347,Z3674,Z807⟩,⟨(R u71 Z1172 71),Z2651,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1595,Z2885,Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1749,(R u121 Z3038 121),(R u1 Z39 1)⟩,⟨Z599,(R (R Z2193 u41 41) u59 59),Z3432,Z599⟩,⟨Z926,Z2401,Z3787,Z926⟩,⟨(R (R Z1363 u25 25) u59 59),(R u101 Z2736 101),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨Z267,Z1831,(R (R Z3206 u94 94) u122 122),Z267⟩,⟨(R Z702 u94 94),Z2238,Z3514,(R Z702 u94 94)⟩,⟨(R Z994 u18 18),Z2482,Z3886,(R Z994 u18 18)⟩,⟨(R (R Z1498 u89 89) u94 94),Z2794,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1932 101),Z3273,(R u71 Z370 71)⟩,⟨Z770,(R u101 Z2311 101),Z3619,Z770⟩,⟨Z1076,(R (R Z2616 u49 49) u59 59),(R (R Z4111 u60 60) u124 124),Z1076⟩,⟨Z1571,Z2834,Z1571,Z1571⟩⟩,⟨⟨Z493,Z2055,Z3332,Z493⟩,⟨(R u82 (R u65 Z840 65) 82),Z2365,Z3708,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1187,Z2659,Z1187,Z1187⟩,⟨Z1606,Z2907,Z1606,Z1606⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1760 u66 66) u97 97),(R u121 Z3132 121),Z155⟩,⟨(R Z621 u5 5),Z2218,Z3437,(R Z621 u5 5)⟩,⟨(R Z943 u3 3),Z2411,Z3828,(R Z943 u3 3)⟩,⟨(R (R Z1390 u89 89) u92 92),Z2757,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1866,Z3211,(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z723 7),Z2254,Z3540,(R u7 Z723 7)⟩,⟨Z1024,Z2487,Z3964,Z1024⟩,⟨Z1514,Z2802,Z1514,Z1514⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u101 Z1937 101),Z3293,(R u74 (R u65 Z415 65) 74)⟩,⟨Z775,Z2325,Z3645,Z775⟩,⟨(R Z1102 u18 18),Z2641,(R (R Z4155 u60 60) u124 124),(R Z1102 u18 18)⟩,⟨Z1585,Z2850,Z1585,Z1585⟩⟩,⟨⟨Z503,(R u121 Z2096 121),Z3352,Z503⟩,⟨(R u90 (R u82 Z895 82) 90),Z2371,Z3752,(R u90 (R u82 Z895 82) 90)⟩,⟨Z1197,Z2674,Z1197,Z1197⟩,⟨Z1630,(R u121 Z2935 121),Z1630,Z1630⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z3142 121),(R Z164 u3 3)⟩,⟨(R Z647 u69 69),Z2222,Z3452,(R Z647 u69 69)⟩,⟨Z952,(R Z2430 u103 103),Z3854,Z952⟩,⟨Z1400,Z2780,Z1400,Z1400⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z1891 101),(R (R Z3234 u59 59) u61 61),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z746 71),(R Z2272 u124 124),Z3589,(R u71 Z746 71)⟩,⟨Z1034,(R u121 Z2525 121),Z4001,Z1034⟩,⟨Z1557,Z2811,Z1557,Z1557⟩⟩,⟨⟨(R u65 Z431 65),Z2025,Z3305,(R u65 Z431 65)⟩,⟨Z788,Z2336,Z3661,Z788⟩,⟨(R u71 Z1161 71),Z2645,(R (R Z4166 u60 60) u124 124),(R u71 Z1161 71)⟩,⟨Z1590,Z2859,Z1590,Z1590⟩⟩,⟨⟨(R Z540 u67 67),(R u121 Z2109 121),Z3382,(R Z540 u67 67)⟩,⟨(R u90 (R u82 Z905 82) 90),Z2377,Z3759,(R u90 (R u82 Z905 82) 90)⟩,⟨Z1202,Z2683,Z1202,Z1202⟩,⟨(R (R Z1654 u92 92) u94 94),(R u121 Z2940 121),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1729,(R u58 (R u57 Z2954 57) 58),(R u65 Z31 65)⟩,⟨(R Z570 u10 10),(R Z2164 u122 122),Z3395,(R Z570 u10 10)⟩,⟨Z921,Z2389,Z3764,Z921⟩,⟨Z1230,Z2700,Z1230,Z1230⟩⟩,⟨⟨Z263,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3158,Z263⟩,⟨(R Z675 u10 10),Z2232,Z3509,(R Z675 u10 10)⟩,⟨Z970,Z2458,Z3880,Z970⟩,⟨(R Z1471 u61 61),Z2790,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z360,(R u37 Z1907 37),Z3263,Z360⟩,⟨Z759,(R u101 Z2304 101),Z3616,Z759⟩,⟨Z1064,(R Z2588 u122 122),(R (R Z4062 u60 60) u124 124),Z1064⟩,⟨Z1563,Z2824,Z1563,Z1563⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R Z2034 u39 39),Z3322,(R u90 (R u74 Z482 74) 90)⟩,⟨Z810,Z2356,Z3689,Z810⟩,⟨(R u71 Z1174 71),Z2653,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1597,Z2887,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1750,(R u121 Z3039 121),(R u1 Z42 1)⟩,⟨Z602,(R (R Z2194 u41 41) u59 59),Z3433,Z602⟩,⟨Z928,(R Z2404 u39 39),Z3822,Z928⟩,⟨(R (R Z1364 u25 25) u59 59),Z2748,(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R Z269 u5 5),Z1843,(R (R Z3207 u94 94) u122 122),(R Z269 u5 5)⟩,⟨(R u7 Z710 7),Z2241,Z3515,(R u7 Z710 7)⟩,⟨Z995,Z2483,Z3940,Z995⟩,⟨Z1502,Z2796,Z1502,Z1502⟩⟩,⟨⟨Z386,(R u101 Z1933 101),Z3274,Z386⟩,⟨Z771,(R u101 Z2313 101),Z3620,Z771⟩,⟨(R Z1097 u18 18),Z2627,(R (R Z4137 u60 60) u124 124),(R Z1097 u18 18)⟩,⟨Z1572,Z2837,Z1572,Z1572⟩⟩,⟨⟨Z496,(R Z2059 u103 103),Z3333,Z496⟩,⟨(R u82 (R u65 Z843 65) 82),Z2366,Z3716,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1193,Z2660,Z1193,Z1193⟩,⟨Z1627,Z2908,Z1627,Z1627⟩⟩⟩,⟨⟨⟨Z157,(R (R Z1761 u66 66) u97 97),(R u121 Z3136 121),Z157⟩,⟨Z631,Z2219,Z3439,Z631⟩,⟨Z945,Z2414,Z3829,Z945⟩,⟨(R (R Z1391 u89 89) u92 92),Z2766,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1867,Z3231,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z736 71),Z2260,Z3572,(R u71 Z736 71)⟩,⟨Z1025,(R u121 Z2516 121),Z3973,Z1025⟩,⟨Z1553,Z2806,Z1553,Z1553⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u101 Z1939 101),Z3294,(R u74 (R u65 Z418 65) 74)⟩,⟨Z776,Z2329,Z3651,Z776⟩,⟨(R u7 Z1145 7),Z2642,(R (R Z4159 u60 60) u124 124),(R u7 Z1145 7)⟩,⟨Z1586,(R Z2855 u103 103),Z1586,Z1586⟩⟩,⟨⟨Z512,(R u121 Z2100 121),Z3353,Z512⟩,⟨(R u90 (R u82 Z899 82) 90),Z2372,Z3753,(R u90 (R u82 Z899 82) 90)⟩,⟨Z1199,Z2676,Z1199,Z1199⟩,⟨Z1631,(R u121 Z2936 121),Z1631,Z1631⟩⟩⟩,⟨⟨⟨Z186,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z3143 121),Z186⟩,⟨(R Z651 u69 69),Z2223,Z3458,(R Z651 u69 69)⟩,⟨Z958,(R Z2432 u103 103),Z3861,Z958⟩,⟨Z1402,Z2781,Z1402,Z1402⟩⟩,⟨⟨Z334,(R u101 Z1901 101),(R Z3235 u61 61),Z334⟩,⟨(R u71 Z748 71),(R Z2273 u124 124),Z3591,(R u71 Z748 71)⟩,⟨Z1036,(R u121 Z2529 121),Z4005,Z1036⟩,⟨Z1558,Z2813,Z1558,Z1558⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z2028,Z3306,(R u90 (R u74 Z469 74) 90)⟩,⟨Z791,Z2340,Z3663,Z791⟩,⟨(R u71 Z1167 71),Z2646,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1591,Z2862,Z1591,Z1591⟩⟩,⟨⟨(R Z541 u67 67),(R Z2112 u97 97),Z3384,(R Z541 u67 67)⟩,⟨(R u90 (R u82 Z908 82) 90),Z2382,Z3760,(R u90 (R u82 Z908 82) 90)⟩,⟨Z1212,Z2685,Z1212,Z1212⟩,⟨(R (R Z1655 u92 92) u94 94),(R u121 Z2942 121),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1730,(R u121 Z3036 121),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z571,Z2170,Z3427,Z571⟩,⟨Z922,Z2392,Z3776,Z922⟩,⟨Z1234,(R u37 Z2716 37),Z1234,Z1234⟩⟩,⟨⟨Z264,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3186,Z264⟩,⟨(R Z678 u10 10),Z2234,Z3510,(R Z678 u10 10)⟩,⟨(R Z992 u18 18),Z2460,Z3881,(R Z992 u18 18)⟩,⟨(R (R Z1495 u89 89) u94 94),Z2791,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩⟩,⟨⟨(R u71 Z364 71),(R u37 Z1912 37),Z3264,(R u71 Z364 71)⟩,⟨Z768,(R u101 Z2307 101),Z3617,Z768⟩,⟨Z1067,Z2594,Z4063,Z1067⟩,⟨Z1566,(R Z2829 u39 39),Z1566,Z1566⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z2049,Z3328,(R u90 (R u74 Z485 74) 90)⟩,⟨(R u1 Z823 1),Z2358,Z3690,(R u1 Z823 1)⟩,⟨(R u71 Z1175 71),Z2654,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1598,Z2888,Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),Z1752,(R u121 Z3040 121),(R (R Z61 u10 10) u18 18)⟩,⟨Z605,(R Z2195 u59 59),Z3434,Z605⟩,⟨Z932,(R Z2408 u39 39),Z3823,Z932⟩,⟨(R (R Z1365 u25 25) u59 59),Z2753,(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨(R Z270 u5 5),Z1849,(R (R Z3209 u94 94) u122 122),(R Z270 u5 5)⟩,⟨(R u7 Z716 7),Z2250,Z3517,(R u7 Z716 7)⟩,⟨(R Z996 u18 18),Z2484,(R (R Z3957 u60 60) u124 124),(R Z996 u18 18)⟩,⟨Z1503,Z2797,Z1503,Z1503⟩⟩,⟨⟨Z387,(R u101 Z1934 101),Z3284,Z387⟩,⟨Z772,(R u101 Z2317 101),Z3632,Z772⟩,⟨(R Z1098 u18 18),Z2630,(R (R Z4144 u60 60) u124 124),(R Z1098 u18 18)⟩,⟨Z1581,Z2841,Z1581,Z1581⟩⟩,⟨⟨Z499,(R Z2060 u103 103),Z3339,Z499⟩,⟨(R u65 Z849 65),Z2367,Z3719,(R u65 Z849 65)⟩,⟨Z1194,Z2663,Z1194,Z1194⟩,⟨Z1628,Z2909,Z1628,Z1628⟩⟩⟩,⟨⟨⟨Z158,Z1765,(R u121 Z3137 121),Z158⟩,⟨Z635,Z2220,Z3443,Z635⟩,⟨Z947,Z2418,Z3830,Z947⟩,⟨(R Z1393 u89 89),Z2769,(R Z1393 u89 89),(R Z1393 u89 89)⟩⟩,⟨⟨(R u71 Z320 71),Z1870,(R (R Z3232 u59 59) u61 61),(R u71 Z320 71)⟩,⟨(R u71 Z742 71),Z2262,Z3575,(R u71 Z742 71)⟩,⟨Z1028,(R u121 Z2519 121),(R (R Z3977 u60 60) u124 124),Z1028⟩,⟨Z1554,Z2807,Z1554,Z1554⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1957,Z3298,(R u74 (R u65 Z422 65) 74)⟩,⟨Z777,Z2330,Z3652,Z777⟩,⟨(R u7 Z1148 7),Z2643,(R (R Z4162 u60 60) u124 124),(R u7 Z1148 7)⟩,⟨Z1588,(R Z2856 u103 103),Z1588,Z1588⟩⟩,⟨⟨(R Z519 u3 3),(R u121 Z2102 121),Z3372,(R Z519 u3 3)⟩,⟨(R u90 (R u82 Z901 82) 90),Z2374,Z3754,(R u90 (R u82 Z901 82) 90)⟩,⟨Z1200,Z2677,Z1200,Z1200⟩,⟨Z1632,(R u121 Z2937 121),Z1632,Z1632⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u121 Z3144 121),Z247⟩,⟨Z652,Z2227,Z3477,Z652⟩,⟨Z961,Z2435,Z3866,Z961⟩,⟨Z1411,Z2783,Z1411,Z1411⟩⟩,⟨⟨(R u7 Z335 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3258,(R u7 Z335 7)⟩,⟨(R u71 Z749 71),(R Z2275 u124 124),Z3613,(R u71 Z749 71)⟩,⟨(R Z1049 u5 5),(R u121 Z2532 121),(R (R Z4014 u60 60) u124 124),(R Z1049 u5 5)⟩,⟨Z1559,Z2815,Z1559,Z1559⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z2029,(R Z3315 u124 124),(R u90 (R u74 Z472 74) 90)⟩,⟨Z799,Z2342,Z3665,Z799⟩,⟨(R u71 Z1169 71),Z2647,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1592,Z2881,Z1592,Z1592⟩⟩,⟨⟨Z546,Z2117,Z3385,Z546⟩,⟨(R u82 (R Z913 u66 66) 82),Z2383,Z3761,(R u82 (R Z913 u66 66) 82)⟩,⟨Z1215,Z2689,Z1215,Z1215⟩,⟨Z1712,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1734 u33 33),(R u121 Z3037 121),(R u1 Z36 1)⟩,⟨(R Z572 u10 10),Z2188,Z3430,(R Z572 u10 10)⟩,⟨Z924,Z2394,Z3784,Z924⟩,⟨Z1341,(R u101 Z2729 101),Z1341,Z1341⟩⟩,⟨⟨Z266,Z1818,(R Z3205 u122 122),Z266⟩,⟨(R u74 Z685 74),Z2236,Z3512,(R u74 Z685 74)⟩,⟨(R Z993 u18 18),Z2461,Z3883,(R Z993 u18 18)⟩,⟨(R (R Z1496 u89 89) u94 94),Z2793,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩⟩,⟨⟨(R u71 Z368 71),Z1931,Z3272,(R u71 Z368 71)⟩,⟨Z769,(R u101 Z2310 101),Z3618,Z769⟩,⟨(R Z1072 u69 69),(R (R Z2615 u49 49) u59 59),(R (R Z4076 u60 60) u124 124),(R Z1072 u69 69)⟩,⟨Z1568,Z2833,Z1568,Z1568⟩⟩,⟨⟨(R u74 (R Z488 u66 66) 74),Z2054,Z3330,(R u74 (R Z488 u66 66) 74)⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),Z2361,Z3696,(R (R (R Z833 u18 18) u25 25) u49 49)⟩,⟨Z1182,Z2657,Z1182,Z1182⟩,⟨Z1600,Z2906,Z1600,Z1600⟩⟩⟩,⟨⟨⟨Z141,Z1755,(R u121 Z3041 121),Z141⟩,⟨Z609,Z2217,Z3436,Z609⟩,⟨Z935,Z2409,Z3826,Z935⟩,⟨(R (R Z1389 u89 89) u92 92),Z2754,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩⟩,⟨⟨Z288,Z1852,(R (R Z3210 u94 94) u122 122),Z288⟩,⟨(R u7 Z720 7),Z2251,Z3528,(R u7 Z720 7)⟩,⟨Z1023,Z2485,Z3961,Z1023⟩,⟨Z1508,Z2799,Z1508,Z1508⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1936 101),Z3292,(R u1 Z398 1)⟩,⟨Z774,(R u101 Z2320 101),Z3635,Z774⟩,⟨Z1100,Z2639,(R (R Z4150 u60 60) u124 124),Z1100⟩,⟨Z1584,Z2843,Z1584,Z1584⟩⟩,⟨⟨Z500,(R u121 Z2093 121),Z3351,Z500⟩,⟨(R u90 (R u82 Z892 82) 90),Z2369,Z3724,(R u90 (R u82 Z892 82) 90)⟩,⟨Z1195,Z2666,Z1195,Z1195⟩,⟨Z1629,Z2911,Z1629,Z1629⟩⟩⟩,⟨⟨⟨Z161,Z1773,(R u121 Z3138 121),Z161⟩,⟨Z644,Z2221,Z3446,Z644⟩,⟨Z948,Z2420,Z3832,Z948⟩,⟨Z1399,Z2772,Z1399,Z1399⟩⟩,⟨⟨(R u71 Z321 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3233 u59 59) u61 61),(R u71 Z321 71)⟩,⟨(R u71 Z745 71),Z2267,Z3579,(R u71 Z745 71)⟩,⟨Z1032,(R u121 Z2523 121),(R (R Z3996 u60 60) u124 124),Z1032⟩,⟨Z1555,Z2808,Z1555,Z1555⟩⟩,⟨⟨(R u65 Z424 65),Z2011,Z3304,(R u65 Z424 65)⟩,⟨Z778,Z2333,Z3656,Z778⟩,⟨Z1151,Z2644,(R (R Z4165 u60 60) u124 124),Z1151⟩,⟨Z1589,(R Z2857 u103 103),Z1589,Z1589⟩⟩,⟨⟨Z535,(R u121 Z2106 121),Z3375,Z535⟩,⟨(R u82 Z903 82),Z2375,Z3758,(R u82 Z903 82)⟩,⟨Z1201,Z2679,Z1201,Z1201⟩,⟨Z1642,(R u121 Z2939 121),Z1642,Z1642⟩⟩⟩,⟨⟨⟨Z259,Z1799,(R u121 Z3149 121),Z259⟩,⟨(R Z673 u10 10),Z2228,Z3501,(R Z673 u10 10)⟩,⟨(R Z964 u67 67),Z2444,Z3868,(R Z964 u67 67)⟩,⟨(R (R Z1469 u25 25) u61 61),Z2784,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z1905,Z3259,(R u7 Z338 7)⟩,⟨(R u71 Z751 71),Z2276,Z3614,(R u71 Z751 71)⟩,⟨Z1054,(R (R Z2564 u18 18) u49 49),(R (R Z4047 u60 60) u124 124),Z1054⟩,⟨Z1560,Z2817,Z1560,Z1560⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z2031,Z3319,(R u90 (R u74 Z476 74) 90)⟩,⟨Z802,Z2344,Z3670,Z802⟩,⟨(R u71 Z1171 71),Z2648,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1594,Z2884,Z1594,Z1594⟩⟩,⟨⟨(R Z568 u10 10),(R (R Z2139 u10 10) u41 41),Z3386,(R Z568 u10 10)⟩,⟨Z917,Z2385,Z3762,Z917⟩,⟨Z1224,(R Z2697 u124 124),Z1224,Z1224⟩,⟨Z1726,(R u58 (R u57 Z2951 57) 58),Z1726,Z1726⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
