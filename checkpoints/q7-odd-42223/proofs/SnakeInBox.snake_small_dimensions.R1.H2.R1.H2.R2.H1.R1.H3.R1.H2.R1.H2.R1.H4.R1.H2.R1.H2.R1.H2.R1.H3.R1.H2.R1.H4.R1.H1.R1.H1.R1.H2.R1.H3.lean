import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2446254 : Store4 := (node (node (node (node (node (lf 286727) (lf 876623) (lf 3227943) (lf 286727)) (node (lf 14966841503) (lf 6510338081) (lf 102264782405656) (lf 14966841503)) (node (lf 62125695688749) (lf 9224444023324234498218) (lf 109964048269376) (lf 62125695688749)) (node (lf 12685107357) (lf 1024117) (lf 12685107357) (lf 12685107357))) (node (node (lf 9961593105864873607174) (lf 62127843385361) (lf 3244369) (lf 9961593105864873607174)) (node (lf 123708011454623) (lf 15772475619) (lf 105563585773596) (lf 123708011454623)) (node (lf 864788446912544912) (lf 139104127639725) (lf 13893173320) (lf 864788446912544912)) (node (lf 69823350956063) (lf 16980599019) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 10671562903) (lf 794697) (lf 3457393) (lf 10671562903)) (node (lf 10847144907794593103878) (lf 1044962122311188646) (lf 647208) (lf 10847144907794593103878)) (node (lf 12349390998) (lf 132507192090799) (lf 16107823216) (lf 12349390998)) (node (lf 1581121) (lf 14093884496544902529118) (lf 1581121) (lf 1581121))) (node (node (lf 1286173) (lf 69825498701915) (lf 3539325) (lf 1286173)) (node (lf 103915728511141) (lf 7584161833) (lf 123156845821996) (lf 103915728511141)) (node (lf 1126003273486385306) (lf 141303419347153) (lf 126459138850916) (lf 1126003273486385306)) (node (lf 1876169) (lf 141304224686273) (lf 1876169) (lf 1876169)))) (node (node (node (lf 1122313) (lf 1925339) (lf 3359035) (lf 1122313)) (node (lf 53330676293663) (lf 17248821471) (lf 10201194520) (lf 53330676293663)) (node (lf 62126769446957) (lf 59930565189677) (lf 123158187999296) (lf 62126769446957)) (node (lf 12953559213) (lf 974951) (lf 12953559213) (lf 12953559213))) (node (node (lf 1433759) (lf 123709085524113) (lf 3391845) (lf 1433759)) (node (lf 106113677861009) (lf 107598678076773038304280612) (lf 13892812828) (lf 106113677861009)) (node (lf 12617973924) (lf 139104127590573) (lf 126457259802696) (lf 12617973924)) (node (lf 106115691405471) (lf 17114816731) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 14429708439) (lf 14967070875) (lf 3408249) (lf 14429708439)) (node (lf 89464347790445215167578120) (lf 62129454243941) (lf 15301640232) (lf 89464347790445215167578120)) (node (lf 4362543145) (lf 140203773485287) (lf 17047347326) (lf 4362543145)) (node (lf 11806208974138999439392) (lf 1153061709118554334) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 12684861595) (lf 69825364418591) (lf 3441023) (lf 12684861595)) (node (lf 8707709974640019669132) (lf 132506789404873) (lf 138550008840236) (lf 8707709974640019669132)) (node (lf 35738222026781) (lf 9445818464107209818288) (lf 131956831289446) (lf 35738222026781)) (node (lf 127008023060679) (lf 1157564759124213952) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 10201727113) (lf 647239) (lf 3440961) (lf 10201727113)) (node (lf 53330676293661) (lf 1153045214564843680) (lf 125354526933016) (lf 53330676293661)) (node (lf 62126769446929) (lf 68727060930605) (lf 138551351017536) (lf 62126769446929)) (node (lf 16980091053) (lf 1693418338862825528) (lf 16980091053) (lf 16980091053))) (node (node (lf 3288604689) (lf 14899929286) (lf 3359079) (lf 3288604689)) (node (lf 2617548835) (lf 15638241445) (lf 126454307012636) (lf 2617548835)) (node (lf 1540260) (lf 69826572574823) (lf 14362001487) (lf 1540260)) (node (lf 17114341567) (lf 2072701) (lf 17114341567) (lf 17114341567))) (node (node (lf 101165338640520) (lf 1794205) (lf 3539321) (lf 101165338640520)) (node (lf 102816082665643) (lf 62129454243881) (lf 17046683688) (lf 102816082665643)) (node (lf 1515673) (lf 1974385) (lf 131955757547606) (lf 1515673)) (node (lf 141300197744801) (lf 1148555359906676926) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 6375612447) (lf 140202833862871) (lf 14362001415) (lf 6375612447)) (node (lf 11879702695) (lf 7449976939) (lf 13893058618) (lf 11879702695)) (node (lf 68723570860061) (lf 1007733) (lf 139654083887216) (lf 68723570860061)) (node (lf 1646665) (lf 3547567) (lf 1646665) (lf 1646665)))) (node (node (node (lf 11543904397) (lf 1695943) (lf 3227975) (lf 11543904397)) (node (lf 87046200935750735069642768) (lf 6778806307) (lf 139648178307096) (lf 87046200935750735069642768)) (node (lf 106114751766673) (lf 139104396091627) (lf 15301640259) (lf 106114751766673)) (node (lf 35738356244527) (lf 8389615707) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 11879587985) (lf 122060220711062) (lf 3342703) (lf 11879587985)) (node (lf 15369347237) (lf 108203214782563847118569510) (lf 11543085096) (lf 15369347237)) (node (lf 12819161239) (lf 110621361578709332567638062) (lf 15301640271) (lf 12819161239)) (node (lf 140200551866543) (lf 1711436586065690684) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 10671595675) (lf 16980385949) (lf 3391869) (lf 10671595675)) (node (lf 128655344124075) (lf 62129454227497) (lf 109962706092076) (lf 128655344124075)) (node (lf 94905178124558541550665754) (lf 13577312605488510992432) (lf 126458870415456) (lf 94905178124558541550665754)) (node (lf 9445602264933595480224) (lf 141304358904033) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 12819112095) (lf 8265145767599913156766) (lf 17046683655) (lf 12819112095)) (node (lf 12819226795) (lf 16040943843) (lf 126456320278586) (lf 12819226795)) (node (lf 68723570745373) (lf 974947) (lf 68723570745373) (lf 68723570745373)) (node (lf 1044949476249747592) (lf 3244303) (lf 1044949476249747592) (lf 1044949476249747592))))) (node (node (node (node (lf 1409392645) (lf 12175328519692063703106) (lf 3326247) (lf 1409392645)) (node (lf 1318945) (lf 53332689952801) (lf 105563317338136) (lf 1318945)) (node (lf 35737416622121) (lf 1941613) (lf 12885549120) (lf 35737416622121)) (node (lf 16980091067) (lf 958565) (lf 16980091067) (lf 16980091067))) (node (node (lf 1302673) (lf 62128917192721) (lf 3244383) (lf 1302673)) (node (lf 88521223381137) (lf 128658297356515) (lf 10469531676) (lf 88521223381137)) (node (lf 1080961229026328720) (lf 139104396091621) (lf 117661166649416) (lf 1080961229026328720)) (node (lf 69823216705583) (lf 16980599003) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 14429659287) (lf 794649) (lf 3482023) (lf 14429659287)) (node (lf 15503581351) (lf 1071984270166769830) (lf 1695784) (lf 15503581351)) (node (lf 12752044182) (lf 140203907735783) (lf 16912449615) (lf 12752044182)) (node (lf 11806208975238779568176) (lf 14093884496544902529086) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 10478020867438799962132) (lf 69825498701911) (lf 3359103) (lf 10478020867438799962132)) (node (lf 8707709976289488486564) (lf 62129453998121) (lf 125355869110316) (lf 8707709976289488486564)) (node (lf 1126004372998013082) (lf 9445818464107210014928) (lf 131956697071716) (lf 1126004372998013082)) (node (lf 1867976) (lf 141304224555201) (lf 1867976) (lf 1867976)))) (node (node (node (lf 40134926016521) (lf 15705260238) (lf 3350935) (lf 40134926016521)) (node (lf 35736342732825) (lf 15101321377) (lf 13892780056) (lf 35736342732825)) (node (lf 62125695672337) (lf 68727060930661) (lf 125357211287616) (lf 62125695672337)) (node (lf 12953559197) (lf 974935) (lf 12953559197) (lf 12953559197))) (node (node (lf 1695903) (lf 132505178546321) (lf 3424613) (lf 1695903)) (node (lf 123705863905425) (lf 13134568226422340206628) (lf 117658213859356) (lf 123705863905425)) (node (lf 12617973924) (lf 1135037413930598572) (lf 131954818023496) (lf 12617973924)) (node (lf 140200686117051) (lf 17114816699) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1253401) (lf 16846119067) (lf 3424633) (lf 1253401)) (node (lf 89464347826474012186542088) (lf 7047274597) (lf 15435874344) (lf 89464347826474012186542088)) (node (lf 4362543129) (lf 140203773452463) (lf 123159664394326) (lf 4362543129)) (node (lf 106115691421873) (lf 1153061709118554302) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 846764701413228684) (lf 105784551419033653416149022) (lf 10200743943) (lf 846764701413228684)) (node (lf 7449485359) (lf 132506789388489) (lf 139649520484396) (lf 7449485359)) (node (lf 68723839311931) (lf 9445818464106941382832) (lf 138553901154406) (lf 68723839311931)) (node (lf 117661570236615) (lf 1157564758318907584) (lf 117661570236615) (lf 117661570236615)))) (node (node (node (lf 13422952585) (lf 778319) (lf 3473729) (lf 13422952585)) (node (lf 35736342700049) (lf 1859683) (lf 126454038577176) (lf 35736342700049)) (node (lf 106114751783085) (lf 68726792429645) (lf 139650862661696) (lf 106114751783085)) (node (lf 16980091037) (lf 2056315) (lf 16980091037) (lf 16980091037))) (node (node (lf 10805715081) (lf 14899929238) (lf 3408231) (lf 10805715081)) (node (lf 1351717) (lf 1062977070778040484) (lf 131951865233436) (lf 1351717)) (node (lf 12819308711) (lf 69826572574767) (lf 14362992726) (lf 12819308711)) (node (lf 140200686117039) (lf 1711436586065756268) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 828750302635278472) (lf 16980336797) (lf 3187075) (lf 828750302635278472)) (node (lf 129205167038635) (lf 7047274569) (lf 102266124582956) (lf 129205167038635)) (node (lf 12953526425) (lf 62129856946225) (lf 138552827412566) (lf 12953526425)) (node (lf 7121298999747529801888) (lf 141304359002353) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 4228112411) (lf 123710025162911) (lf 15033171975) (lf 4228112411)) (node (lf 12819243183) (lf 16040960235) (lf 117660227125306) (lf 12819243183)) (node (lf 35738221912093) (lf 958563) (lf 139654889193596) (lf 35738221912093)) (node (lf 5436416009) (lf 3326221) (lf 5436416009) (lf 5436416009)))) (node (node (node (lf 647185) (lf 1827023) (lf 3195211) (lf 647185)) (node (lf 88521357631641) (lf 6913024035) (lf 10469310492) (lf 88521357631641)) (node (lf 132504104607917) (lf 132507057873069) (lf 16107044931) (lf 132504104607917)) (node (lf 35738356244511) (lf 8389615675) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 1269911) (lf 794711) (lf 3375473) (lf 1269911)) (node (lf 15302230181) (lf 131407143526567) (lf 12482723880) (lf 15302230181)) (node (lf 104465954029718) (lf 110621361574202983892762670) (lf 15302516836) (lf 104465954029718)) (node (lf 140200551866527) (lf 1711436585663037500) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 12550643867) (lf 2072733) (lf 3416479) (lf 12550643867)) (node (lf 1417261) (lf 7047258185) (lf 11543371820) (lf 1417261)) (node (lf 855787295844155546) (lf 13577312605488242360368) (lf 131956428636256) (lf 855787295844155546)) (node (lf 9445602264933327044768) (lf 141304358904001) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 14966579355) (lf 9371954918371161129118) (lf 85772107743256) (lf 14966579355)) (node (lf 16040452267) (lf 16846282987) (lf 131953878499386) (lf 16040452267)) (node (lf 12953559227) (lf 1007715) (lf 12953559227) (lf 12953559227)) (node (lf 647245) (lf 3293455) (lf 647245) (lf 647245))))) (node (node (node (node (lf 319495) (lf 1794255) (lf 3424553) (lf 319495)) (node (lf 35736342749213) (lf 1585320401457250336) (lf 10201096216) (lf 35736342749213)) (node (lf 35737416605737) (lf 62129722712165) (lf 13893107776) (lf 35737416605737)) (node (lf 103916399599773) (lf 8389566565) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 1433745) (lf 101553310987325458780586000) (lf 3318163) (lf 1433745)) (node (lf 106113677893785) (lf 1876069) (lf 109961632350236) (lf 106113677893785)) (node (lf 1080969475564880016) (lf 132507057823917) (lf 123158724870216) (lf 1080969475564880016)) (node (lf 12953575611) (lf 16980598971) (lf 12953575611) (lf 12953575611))) (node (node (lf 1302679) (lf 598041) (lf 3252619) (lf 1302679)) (node (lf 15436464295) (lf 1071983720075411622) (lf 14362001448) (lf 15436464295)) (node (lf 1515577) (lf 132507192058031) (lf 16913129596) (lf 1515577)) (node (lf 11806208975238779568160) (lf 14093884496544902398014) (lf 11806208975238779568160) (lf 11806208975238779568160))) (node (node (lf 10478020867438799962124) (lf 69825498701855) (lf 3383707) (lf 10478020867438799962124)) (node (lf 8707655931444491223180) (lf 7047028777) (lf 126455380754476) (lf 8707655931444491223180)) (node (lf 1548349) (lf 9445818464107210014896) (lf 138553766936676) (lf 1548349)) (node (lf 1630279) (lf 141303419248833) (lf 1630279) (lf 1630279)))) (node (node (node (lf 40134926082057) (lf 7315529805) (lf 3375425) (lf 40134926082057)) (node (lf 53328528777241) (lf 17248821457) (lf 117657945423896) (lf 53328528777241)) (node (lf 35737416572945) (lf 62129722662989) (lf 126456722931776) (lf 35737416572945)) (node (lf 16980123837) (lf 8523800679) (lf 16980123837) (lf 16980123837))) (node (node (lf 1695919) (lf 132506252353681) (lf 3457381) (lf 1695919)) (node (lf 123708011454617) (lf 13134604255219359170596) (lf 123155772080156) (lf 123708011454617)) (node (lf 1540280) (lf 1957999) (lf 138551887888456) (lf 1540280)) (node (lf 12953575599) (lf 16846250171) (lf 12953575599) (lf 12953575599))) (node (node (lf 828750302635278472) (lf 1843419) (lf 3449251) (lf 828750302635278472)) (node (lf 89464347826477860678582280) (lf 57731273498665) (lf 16107044904) (lf 89464347826477860678582280)) (node (lf 3825541145) (lf 8855513644349823500462) (lf 125358687682646) (lf 3825541145)) (node (lf 141300197744829) (lf 1153061709118423230) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 1302559) (lf 123710025195735) (lf 10469212167) (lf 1302559)) (node (lf 4228243495) (lf 128108541542600) (lf 105565599039546) (lf 4228243495)) (node (lf 33539064438813) (lf 9445818463007429755056) (lf 139653412798566) (lf 33539064438813)) (node (lf 126457663258823) (lf 1157563658807279808) (lf 126457663258823) (lf 126457663258823)))) (node (node (node (lf 9887797121270329483268) (lf 909391) (lf 3522881) (lf 9887797121270329483268)) (node (lf 53330676293657) (lf 6913040483) (lf 131951596797976) (lf 53330676293657)) (node (lf 132503030849709) (lf 68726792429613) (lf 14362001475) (lf 132503030849709)) (node (lf 9298023808194401632412) (lf 8523849851) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 11879456905) (lf 14430027926) (lf 3424615) (lf 11879456905)) (node (lf 55528088969251) (lf 1892455) (lf 138548935098396) (lf 55528088969251)) (node (lf 12819308695) (lf 69826438291503) (lf 15033172047) (lf 12819308695)) (node (lf 140200686117023) (lf 14020088513050675347516) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 101165808427144) (lf 2072801) (lf 3219847) (lf 101165808427144)) (node (lf 102266259734699) (lf 7047274537) (lf 105564659515436) (lf 102266259734699)) (node (lf 12953526425) (lf 62129856913457) (lf 139652339056726) (lf 12953526425)) (node (lf 9445602264933595545776) (lf 141304359002337) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 6375858207) (lf 140202833862815) (lf 15301640199) (lf 6375858207)) (node (lf 16040468655) (lf 15906726115) (lf 123157785346106) (lf 16040468655)) (node (lf 68723839311917) (lf 958515) (lf 68723839311917) (lf 68723839311917)) (node (lf 14027399367) (lf 3162383) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 647199) (lf 1958095) (lf 3342667) (lf 647199)) (node (lf 106113677910169) (lf 15504023779) (lf 94568469331996) (lf 106113677910169)) (node (lf 132503030833297) (lf 139104127639781) (lf 17046683715) (lf 132503030833297)) (node (lf 69823350956091) (lf 8523833403) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1261718) (lf 712777) (lf 3408241) (lf 1261718)) (node (lf 1368103) (lf 1071984270166999238) (lf 12885426216) (lf 1368103)) (node (lf 12752191654) (lf 132507192090855) (lf 15436734566) (lf 12752191654)) (node (lf 17114325167) (lf 1153060609606910140) (lf 17114325167) (lf 17114325167))) (node (node (lf 14698373275) (lf 138553499271324) (lf 3441021) (lf 14698373275)) (node (lf 97318390292645) (lf 7047258153) (lf 13892943916) (lf 97318390292645)) (node (lf 1126004373065261226) (lf 13577312604388730732592) (lf 138553498501216) (lf 1126004373065261226)) (node (lf 9445602263833815416992) (lf 141304358772929) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 12819095703) (lf 9371950412022486253726) (lf 10200875032) (lf 12819095703)) (node (lf 12819226791) (lf 16040943787) (lf 138550948364346) (lf 12819226791)) (node (lf 106115557187757) (lf 2056419) (lf 106115557187757) (lf 106115557187757)) (node (lf 745549) (lf 3522845) (lf 745549) (lf 745549))))) (node (node (node (node (lf 581639) (lf 1925327) (lf 3522857) (lf 581639)) (node (lf 35736342749209) (lf 15101321425) (lf 109961363914776) (lf 35736342749209)) (node (lf 62125695672361) (lf 68726792478821) (lf 117660629778496) (lf 62125695672361)) (node (lf 139100906021037) (lf 1040503) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 1695889) (lf 132506252353737) (lf 3440993) (lf 1695889)) (node (lf 123708011454621) (lf 13134604257418583777378) (lf 10469629980) (lf 123708011454621)) (node (lf 12685090981) (lf 139104396091565) (lf 125357748158536) (lf 12685090981)) (node (lf 106115691405487) (lf 17114816747) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 1761431) (lf 1827035) (lf 3375481) (lf 1761431)) (node (lf 89464347826477860678582308) (lf 1908841) (lf 15033172008) (lf 89464347826477860678582308)) (node (lf 35737953443865) (lf 140203907735727) (lf 17046683727) (lf 35737953443865)) (node (lf 11806208975238511067168) (lf 140203773386943) (lf 11806208975238511067168) (lf 11806208975238511067168))) (node (node (lf 10537361549) (lf 69825364451415) (lf 3408255) (lf 10537361549)) (node (lf 8707709976289488486540) (lf 132506789404901) (lf 131952938975276) (lf 8707709976289488486540)) (node (lf 35738222026797) (lf 8892402629997261095088) (lf 139653278580836) (lf 35738222026797)) (node (lf 98530627489893313900199942) (lf 1157564759124345056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)))) (node (node (node (lf 110511187435657) (lf 663631) (lf 3408193) (lf 110511187435657)) (node (lf 35736342732817) (lf 17248821409) (lf 123155503644696) (lf 35736342732817)) (node (lf 62126769446953) (lf 62129722662957) (lf 131954281152576) (lf 62126769446953)) (node (lf 12684992669) (lf 8523800663) (lf 12684992669) (lf 12684992669))) (node (node (lf 113261375897744) (lf 1080978823360086160) (lf 3539301) (lf 113261375897744)) (node (lf 123708011454609) (lf 13134604257418583777316) (lf 125354795368476) (lf 123708011454609)) (node (lf 1507492) (lf 69826572574827) (lf 139651399532616) (lf 1507492)) (node (lf 12953575583) (lf 16846119099) (lf 12953575583) (lf 12953575583))) (node (node (lf 101165808427158) (lf 2072795) (lf 3473785) (lf 101165808427158)) (node (lf 89464347826477860678565896) (lf 7584161895) (lf 16912449576) (lf 89464347826477860678565896)) (node (lf 1581241) (lf 9372026984762365821102) (lf 126458199326806) (lf 1581241)) (node (lf 106115691389089) (lf 1153061708313116862) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 4228128799) (lf 140202833862875) (lf 11543085063) (lf 4228128799)) (node (lf 7449468967) (lf 1925227) (lf 109963645616186) (lf 7449468967)) (node (lf 68723570860077) (lf 974965) (lf 138554572243056) (lf 68723570860077)) (node (lf 126458200178887) (lf 3482023) (lf 126458200178887) (lf 126458200178887)))) (node (node (node (lf 10470162573) (lf 1712335) (lf 3547567) (lf 10470162573)) (node (lf 53330676293649) (lf 7181475939) (lf 138548666662936) (lf 53330676293649)) (node (lf 132504104607919) (lf 132507057873125) (lf 15033172035) (lf 132504104607919)) (node (lf 1564735) (lf 8389615723) (lf 1564735) (lf 1564735))) (node (node (lf 14026940553) (lf 122060220711062) (lf 3309935) (lf 14026940553)) (node (lf 55528357437477) (lf 108203214782563847118798918) (lf 139648446742556) (lf 55528357437477)) (node (lf 12416508055) (lf 110620845065368920025317422) (lf 15034081376) (lf 12416508055)) (node (lf 17114325179) (lf 1711436586065756220) (lf 17114325179) (lf 17114325179))) (node (node (lf 1269787) (lf 1843357) (lf 3375485) (lf 1269787)) (node (lf 128654538801323) (lf 7584161893) (lf 11543273516) (lf 128654538801323)) (node (lf 1531963) (lf 13577312605488510992464) (lf 125359358771296) (lf 1531963)) (node (lf 9445602264933595545760) (lf 141304359002305) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 10805829783) (lf 140202699612375) (lf 16107044871) (lf 10805829783)) (node (lf 11745452199) (lf 16846266603) (lf 125356808634426) (lf 11745452199)) (node (lf 68723839311901) (lf 1007735) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638012041) (lf 3211535) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 647215) (lf 62128917192781) (lf 3178833) (lf 647215)) (node (lf 123705863954585) (lf 15772459235) (lf 102265050841116) (lf 123705863954585)) (node (lf 132504104607889) (lf 130307900350637) (lf 13422420040) (lf 132504104607889)) (node (lf 69823350956079) (lf 17114833147) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1253527) (lf 712729) (lf 3441009) (lf 1253527)) (node (lf 10846892702916925472774) (lf 1071984270166999206) (lf 13422362664) (lf 10846892702916925472774)) (node (lf 12752191638) (lf 140203907735787) (lf 16107044943) (lf 12752191638)) (node (lf 17114325151) (lf 2089087) (lf 17114325151) (lf 17114325151))) (node (node (lf 981886983952629915) (lf 1826911) (lf 3473789) (lf 981886983952629915)) (node (lf 95119232770189) (lf 7584161865) (lf 117659287601196) (lf 95119232770189)) (node (lf 1126004373065261210) (lf 141303419347177) (lf 139653010145376) (lf 1126004373065261210)) (node (lf 581699) (lf 141304224686305) (lf 581699) (lf 581699))) (node (node (lf 14966579351) (lf 1843297) (lf 94568200896536) (lf 14966579351)) (node (lf 1450033) (lf 15772442795) (lf 139650460008506) (lf 1450033)) (node (lf 12685107373) (lf 2048226) (lf 12685107373) (lf 12685107373)) (node (lf 745551) (lf 3178785) (lf 745551) (lf 745551))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d611d82430919 0x152c2bbc23d0a49 0x8ec12085228af3 0x116c22445798af2) (w 0xe442bec4590af7 0x5941da457f876a 0x160e1cd83b48b03 0x14a629482d5097d)) (q (w 0x10522c2c24f0415 0x110c216458787e2 0x112c22684108b13 0x10c22c6c1c50b17) (w 0x116c22c458f88ca 0x7142c8c40f08b3 0xc9405c82b28b27 0x165e1f884508b2b))) (q (q (w 0x7222ccc23f0a45 0x1134225459b8116 0x167e1d2837e8b3b 0x71a2d0c44d08d1) (w 0x119423145a3828e 0x169601f813e88c7 0x113421a45a7832e 0x16a6231843a886b)) (q (w 0x7222d5c4590879 0xe7c1de45918b22 0xef419085848b5b 0x826104825c8b0b) (w 0x80c1fb84550835 0x119421d45af8042 0x4fc07e80c48877 0x55425e45b18282)))) (q (q (q (w 0x10ae226842a8b67 0xe422dac2cf0721 0x4aa2dbc3830596 0x165c1c845b98312) (w 0x6ac0af4415882a 0x116e22d84288b2f 0x15ec21445bb887a 0xfc61f883fc8853)) (q (w 0xff610b821903f1 0x3cc2bdc079005d 0x6a60d4802e81e7 0x7740e981b107cd) (w 0x16f60d883ca83a7 0x16fe14a82cb0559 0x16122e0c44308bd 0xe6c1db4585873e))) (q (q (w 0x171620a81c88b87 0xe542e3c3150769 0x172e0f482348b93 0x10b41c883ef089d) (w 0x17361a183ca87df 0x13122e7c1bf027d 0xe241c584cb03d2 0x2e419482b28ba3)) (q (w 0x174e0d2813e8653 0xba218c43b0861 0x115a21dc1b3036a 0xfbc2df45d588c6) (w 0x12741ea85848baf 0x161625684b5096e 0x17661d083a30415 0xf122edc1b7027d))))) (q (q (q (q (w 0x69c0d4426384c6 0x6e40dd802e834f 0x15740ba84e08353 0x17760bf815e8377) (w 0x4b220dc41b0405 0x92413d45df82a2 0x8741b3424980f6 0xe541da45e1842e)) (q (w 0xe0c14a82a88bc7 0x179e02185ca8bcb 0x90425884ab094a 0x17a61c883890716) (w 0x17a42f5c24308f5 0xe407a802e8bd3 0x17b61c3839081eb 0x12942f7c1e90461))) (q (q (w 0x10c11945f1848a 0x9c42f8847b0be7 0xe241c584b10956 0xf2a2f8c5ed096e) (w 0x45c01745f58366 0x17c41c845f7823e 0x17361cf85cc8be3 0x17a62f885e90959)) (q (w 0x78425782dd0935 0x17a4172849a8be3 0x17e42f884a48bf3 0x10401745e98bd2) (w 0xcf415082bc8be3 0x17ee0f084a48bf3 0x95425685fd8482 0xe041c184b5095e)))) (q (q (q (w 0x15f41da45e98bd2 0x17261c285c88bff 0x1806154837b0769 0x15b2301c1670385) (w 0x10c09f46058712 0x182608781c88c0f 0x712305c0bd018d 0x183e0b4860d8116)) (q (w 0xaca308c0470281 0x2e4098461385ce 0x101622684048c2b 0x4f2226c14f0255) (w 0x185e0638197017a 0xada30cc1970c0d 0xfdc010461b852a 0xe7c2a485d887ef))) (q (q (w 0x187618583b48bb3 0x1704216461f870a 0x464089802e885b 0xed42d5835c8227) (w 0x18860b585828b83 0x50409f80fd0af5 0x15ee0bf81308283 0x4a101c41d0405)) (q (w 0xd0c15e441d8066 0x18960db83ca8c47 0x35a313c3950789 0xa74311462985fa) (w 0x18b614e82bc8c57 0x158a317c2e10721 0xdaa318c3150622 0x14a319c21d042e)))))) (q (q (q (q (q (w 0x6fc01746358086 0xb4c2654637837a 0xba294c52905ca 0x181231cc1af035a) (w 0x91c1184605870e 0xdb4179820a8c77 0xc6c1b442f386d6 0xd0c1b5463d867e)) (q (w 0x6ac0ec463f85d2 0xe541db464182fa 0x86c10b82908c87 0x191e1a483ca8c8b) (w 0x841fa845307fd 0x9a413385ae87ff 0x9a61f381d684cf 0x17b41f3c57d0765))) (q (q (w 0xf2a325c3950c93 0x34c0ae464d867e 0xb842f6464f875a 0x8de02182368ca3) (w 0x111a329c34706d1 0x195e313865588c6 0x45608e8115005d 0x3ca32cc047027d)) (q (w 0x119420440f38072 0xb7417085628813 0x112c2d083c288cb 0x16861d583d08897) (w 0x14ca32dc1e90579 0x86c124465d8472 0x18a607d86288493 0x9f213cc21b04f1)))) (q (q (q (w 0x8741a7427d8436 0x9ee10d827a869f 0x8ba1a6c21d0699 0x87407a422f842e) (w 0x16860db85a081eb 0x79a112c20f0449 0x84c1354007800e 0x9ae10a833a83cf)) (q (w 0xce219bc215066d 0x1405f4339842a 0x1600280c0817f 0x1792060c3830b7d) (w 0xe242db433b8596 0x16fe1c0862e8b6f 0xbca2f2c3810c95 0xfe401042f38c66))) (q (q (w 0xfd61fa802087f3 0x1102010c3fb0041 0x105c20343fb8886 0xfd622983f4880f) (w 0x106220bc4550835 0x11142004419888a 0x8621280208803 0x100a1f9c40b07e5)) (q (w 0x77c00344038816 0x8640f640078422 0x7ae10c81ea83bf 0x16120f6c21903dd) (w 0xeac2cb41ef8952 0x106e1d5815c8817 0xa7c1bf4425836e 0x11061208486853f))))) (q (q (q (q (w 0x91429244438486 0x114e221848f088b 0x115611e82450919 0x115622a8599090d) (w 0x161624c82450a5d 0x15522cbc23b0a65 0x123a2ccc55f0476 0x192e2ba854b047e)) (q (w 0x148432fc2410a6d 0x198e2cb85368cc3 0x199629b82430915 0xc02333c64f0415) (w 0x131a334c3490542 0x18a335c55705ba 0xd2415e40638122 0x48e01181228cdb))) (q (q (w 0x19be0b4817309a5 0x19bc24e8167093d 0x180e08286028cdf 0xcde0108437066d) (w 0x82a338c5050415 0x9942d7467389ba 0xcc41e1467584c2 0xe3c1314677871a)) (q (w 0xcbe197841684c7 0x4b21c7c2b50189 0xe74131441782ca 0x19ee2dd83588cf3) (w 0x19f604a808b0959 0x98a33fc0b70551 0x82a340c39d033a 0x1a1619386838a82)))) (q (q (q (w 0xafa307c19d0c1d 0xaa40638293017a 0x53c05d812a8d0f 0xcc41c683c08d13) (w 0x1a360d785f68d17 0xf0a347c4c30415 0x68e1ce81a30666 0xd741ac821f065d)) (q (w 0x85410983c0843f 0x1bc03883c4865f 0x43404981c680df 0x40c0cc81c280e3) (w 0x21c0cd81c48333 0x1a460a7812c8667 0x1a4e0c881930939 0x1a56107821506b5))) (q (q (w 0x1a5e1ea83d30ab5 0x1a5c2b883df0abd 0x6340c984a08d2f 0x1a6e0ce86028d33) (w 0x1a7627080b90aad 0x1a7e0b480910389 0xd7410f822307ed 0x88e0c68690843f)) (q (w 0x135205ac0b50551 0x82a1fbc107021e 0xc8c34146a18a76 0xe42350c6a10647) (w 0x151410546a386f2 0x1a9e0d8813e8d4b 0x1aa60a781b10279 0x332355c0050199))))))) (q (q (q (q (q (q (w 0xfe2058c0cf0162 0x53c0eb40cd8126 0x1a340eb46ad8362 0xf3a346c14f03ba) (w 0x42425c46af8362 0x162e2c581c28d63 0x14e428c84750b5d 0x2d614c80b488eb)) (q (w 0xa660c581890939 0x158c2ab83d90acd 0x12b40c784e08a33 0x43404981c88d67) (w 0x11cc28b85ae8127 0x145e023848c88e7 0x7222dcc0b90b71 0x1ade08286b5812a))) (q (q (w 0x1ae623684a30b5d 0x1aee19f83a70791 0x31a35ec297054d 0x10ea077c0ef01d6) (w 0x1afe0eb81dd0232 0x165214bc2970cfd 0x7a42a546c1853a 0x14d423946c38a4a)) (q (w 0x14d6087859a88e7 0x1a422cdc0470b95 0x62435f46c58532 0xc4408385c08d7f) (w 0x1b1e18a867e8b83 0x1b2608d818903b9 0x1b2e1da85ab06ad 0xc542c4845f0769)))) (q (q (q (w 0xd62367c6c70d9b 0xd5a2d5c5e30b56 0x127a2d4c3c10b52 0x10c11a46d18316) (w 0xa5e18482968da7 0x4f409f80c30be1 0x312184c1530c72 0x2240e245f1835a)) (q (w 0x90412a84f48113 0xe0427e81e109de 0xada36ac38309ee 0x2542d144318862) (w 0x168e0c884d2812b 0xdfa36bc30f06b1 0x16ec15346d98542 0x1b6e0ba81c28b77))) (q (q (w 0x16aa36ec1890899 0x11c11a46df8662 0x65c2318626846b 0x67c0d085ae8dc3) (w 0x1b8e03b813e8343 0x722372c37b054d 0xeda04bc10d012e 0x63c09843998732)) (q (w 0x1ba619f85bc8dcf 0x1bae1c482d50721 0x18aa372c6e50769 0xa8432d462b85ce) (w 0xb9c360465b867a 0x17361e985cc8d83 0x178a1a5c34b0be9 0xc1c1da45f58afa))))) (q (q (q (q (w 0x55409646ed872e 0x86410d82388ddf 0x1bce1d4837e8de3 0x1bd627f8171096d) (w 0x1bde1d283af0d49 0x14a254c4a90415 0x11409f40138026 0x87410d83c88df3)) (q (w 0xa5416482a88df7 0x1bfe0d281d48dfb 0x1722380c18b0d21 0x604096470382ea) (w 0x67c19a83c28e0b 0xc442f1419f871a 0xeec1b883b8866b 0xee617c837e86e3))) (q (q (w 0x1282383c0b3025d 0x10b41b8470982e2 0xd5a386c2a70e17 0xeac31244318862) (w 0x1c3e22c83708c4b 0x14d2388c1a50279 0x15241054535828e 0x58606981608e27)) (q (w 0x82a37bc3ad0ded 0xa84336471589e2 0x19a61d386688cdb 0x1a1218ec31d0645) (w 0xba432d43238642 0x184e14e86128cb7 0x18a342c3850dd9 0x51c049406382ee)))) (q (q (q (w 0x1c60a380708127 0x170a363c3850d8d 0x129c35c46ed82e2 0x19d610986748d73) (w 0x99a367c3850d9d 0xe1437242678426 0x1c361c2870c8dcb 0x1c5e10c821d0585)) (q (w 0xeac1d383a90e29 0xc6c19e83008e33 0xc6c352471b81a6 0x2661ff80988e3b) (w 0xdc21ffc153027d 0xc641de471f8626 0x19361d3864c8e43 0x1b9a391c021086d))) (q (q (w 0xcc433d47258172 0x106e0d5841a8cf7 0x167415483790b7d 0xed2393c2e10856) (w 0xaba394c36f06ee 0xb24265472b8616 0x15a2164c4c9099a 0x158a396c2cd05b2)) (q (w 0xb24396856105a2 0xb4605982a88593 0x17922fac5f50bd9 0x19ec37e472d8616) (w 0x1bf623284cc8cf7 0x17fe0a485ff0dd5 0x81c0bb86e70951 0x1982397c5ff040a)))))) (q (q (q (q (q (w 0xf4c37d473183c2 0xf3c2a44733873e 0x11640e185e3032e 0x87422884490b0e) (w 0xfbc19d47358436 0x151239bc3830596 0x81c1c083830d42 0x18ac29e46a1840a)) (q (w 0x8641c383890a92 0x1cee11885328e73 0x1522095c5810255 0xe5438a85818b42) (w 0x81c10d821d0736 0x441fe45a1840a 0x1cf60b286908023 0x198a322c0ad0c89))) (q (q (w 0x5342458645046e 0x86c16a873d0afe 0x122a11bc3950432 0x18b429e473f8c8a) (w 0x86410e82370c5b 0x1b4c33242378e72 0x199629b823b0a66 0x8de10c823707ca)) (q (w 0x8dc2a483db0d5d 0x17fa11bc21b043a 0x864315853d0b42 0x17fc316462b82ea) (w 0x5d43158549072a 0x13742a282370a0a 0x81410e8325063a 0x130c18185410432)))) (q (q (q (w 0x101c30542378d42 0xe4429e84510e2e 0xf4c2a483870e6e 0x48405b81050c66) (w 0x9c10384dd0656 0x14ec16e8303005a 0x1922305c5050292 0x14ec16e85050292)) (q (w 0x182c191871d072a 0x81426186a1046e 0x1cba315c3030a82 0xe2439b80b30b42) (w 0x15fa316c5050292 0x8e420b85330716 0xf4409981390b42 0x14f4311871706fa))) (q (q (w 0x1c7431585490c5a 0x86c10e860b0646 0xc0c2a08219040a 0x8dc29d82dd0d42) (w 0x4ce26185050292 0x46c195818d0d11 0x81c10b821d06d6 0xf9411886628473)) (q (w 0x86c11b81330472 0xf9a099c5410432 0x53439f42378b42 0x8de11b83910473) (w 0x87435743e78cc2 0xe1c1f3460b8436 0x8da1f3c60b0a92 0x8de3058549070e))))) (q (q (q (q (w 0xf9e16382e907cd 0xcec059814f0255 0x4ae2d0845b08b2 0x1baa19dc2190cc9) (w 0x4ac22442398472 0xf9c29e833b0472 0x1a8426183030a8a 0x14ec2a0813306be)) (q (w 0x1ccc2a4412b8446 0xa4c1624239870e 0x116c063867f017a 0x1144224853d080e) (w 0xcac11c83910e6e 0x81c10e80db020a 0x14ec16383030432 0x4e4162432b8292))) (q (q (w 0xf3c37d86f106fa 0xe2c2a4853d0a66 0x86c10e83870712 0x5ac2bf41398432) (w 0x4e437d83930e32 0x15241ca83b2858b 0xe442248459058a 0xc8c38e82c70272)) (q (w 0xd7c3508303040a 0x14140a485410266 0xcaa162c4c30256 0x141416284dd016e) (w 0x130c2a0853b0256 0xe42095c1330d42 0x52408281750e6a 0x8dc39842c58272)))) (q (q (q (w 0x13742a282c50a0a 0xd7c0958325063a 0x130c3508133058e 0x4ae2a082050606) (w 0x4ce29b86d30b2d 0x4ca11bc18d0ddd 0xf9432241338432 0x1cea162c5410266)) (q (w 0x122c10c821b047e 0x1414162c2c5063b 0xc960a484c28647 0x1cea195c27f0675) (w 0x904290435f8716 0x14f60cb81c287cf 0x165e2248459076d 0x5242d082c70722))) (q (q (w 0x4e41ec85488b43 0x16842614139870e 0x16862a085370272 0x37c1b4828f00d5) (w 0x150410b821d01ba 0x4d401e40dd8256 0x4b402d80dd02b6 0x137438a84a90262)) (q (w 0x5940ba816b02ee 0xc8c10282070b42 0x15ea06ec32b0a6e 0x60c09640df8172) (w 0x5a412c84a8851f 0x814103819d0386 0xe940c183bc84b3 0x11442c382590e2a)))))))) (q (q (q (q (q (q (q (w 0x81c39985490722 0x3fc11c82c7040a 0x8742a083df06d2 0xcec19282170256) (w 0x37619180dd0a8a 0x2cc11cc151025d 0x114420380cf04b3 0x2429d82dd0722)) (q (w 0x8f429083fd03c2 0x86c0a482310a66 0x4e41b380ff0432 0x15041b183e50a0a) (w 0x130c10e82170256 0x1482099c0dd0266 0x37401382450022 0x197a008c1330916))) (q (q (w 0x14841c0854504aa 0xe0c29d854105d6 0xca409040dd8022 0x85c10e80dd06ce) (w 0x4ac2a0802d004e 0xe0c29d83810a8a 0x3761be82c50022 0x4842f082eb07cd)) (q (w 0x14dc09880b90267 0x9c06e83bd07be 0x15140958541005a 0x441c1853b0702) (w 0x9c09940dd858a 0x15140c882c5005a 0x14ec2a080dd0702 0x14dc09580110706)))) (q (q (q (w 0x15041c0854507be 0x4841b441338022 0x87406e81910266 0x15040168027042e) (w 0x441c085450256 0x5d43674011858a 0x4860c486ee81bb 0x4ae2a282550675)) (q (w 0x1412099c151027d 0x5dc29a41398dde 0xb1618883b4842f 0xc8e0b7861509b9) (w 0xc96188818f09b9 0x86410d838b0cb9 0xb84192857e8653 0x4ac1cd80110702))) (q (q (w 0x294027432582ca 0xcae0a281490a0a 0x29419dc155009d 0x70c0cb8132814b) (w 0x294282810f02d6 0xcac2df84510b0e 0x55c02f803b0652 0x4409582050056)) (q (w 0xe1c2c0402b863a 0x1c52052c21b043a 0x81c102802b00b6 0xcae1c086428653) (w 0x116437243e78256 0xb84095830b08b6 0x5dc09c43fd8022 0xc742df844907fa))))) (q (q (q (q (w 0x12a40158715014a 0x441948205040e 0x174c28241398256 0xdc218ec1450292) (w 0x13741fec31102f2 0x112429d84590c2a 0xec18e85bf0272 0x4409583290952)) (q (w 0x8140158715014a 0xf9c2c04139840e 0x112422c821b043a 0xac38a80a50b7e) (w 0x4e40b28207040a 0x8760a480110256 0x4e410e817b0a09 0x814103802b0e2a))) (q (q (w 0x58c2c3853c8057 0x15fc2df839308a2 0x35c28283110292 0x5fc0bd84dd07ee) (w 0xb840168207014a 0xac008812b0702 0xd7c19240a582ca 0xec410c821b032a)) (q (w 0x14140a484f10256 0x86410d835e8273 0x39405c853a82c7 0x5c2bf83030616) (w 0x4940a48139031e 0xb841a880270a0a 0x5940b180110702 0xe6c103802d01b2)))) (q (q (q (w 0x39609580a509e2 0x122c092c03f0079 0x1374188857f029a 0x13c41cd80e50312) (w 0x4ac1c082e1014a 0x5940b1802b0022 0x141408781c2814b 0x1c540af840b032e)) (q (w 0x17d41c9839b0a92 0xb8410282070afe 0x161c052802b0702 0x440b185bf08a2) (w 0xe4c1db40e58256 0x14ec05286148273 0x39418884dd0616 0x1412072c12b0022))) (q (q (w 0x5d40ad806b039e 0x4b426e80d70032 0x81c19186150e2a 0x4ac102802d004e) (w 0x4c200cc0a50056 0xc2c1d9837b05a2 0xe0417080190a76 0x112422c845b014a)) (q (w 0x4ac00881630b7e 0x1cb42a4401981ca 0x137406f840b0a76 0x5dc0bc87150a0a) (w 0x81c00c84a902e2 0x4ac00882e1040a 0x4607280a50056 0x53428286ef0915)))))) (q (q (q (q (q (w 0x4605280110292 0x130a00cc18f0bbd 0x64c2ef40118022 0x96c12784a8804f) (w 0x12d412886a48057 0xc3c16c867e805b 0x29616c82a880d7 0x1ae1bc836f00d5)) (q (w 0x35e15083ad0e35 0x8ca072c30b0d95 0x44017412b8492 0x56e00881a6805f) (w 0x5020afc0110bed 0x4408a41418022 0x58e008843a822b 0x18da0d3c0110351))) (q (q (w 0x4407941a98022 0x73e008863881e7 0x199a089c0110225 0x4410542058022) (w 0x82e008868c840f 0x1afa10cc0110611 0xdbc1db40118022 0xe9c103421b86ee)) (q (w 0xddc1b7861c843b 0xb94170852a8493 0xc261d5837e85a3 0xd8a18ec2e90c45) (w 0x16f2191c34305d2 0x149a192c3db0686 0x1c4a194c2e505ba 0x944103435f849e)))) (q (q (q (w 0xb6015802c86df 0x153a1f3c3a7053d 0x81a1fbc3890716 0x9dc1e6440b849a) (w 0x122e007802e8877 0x4fc0618041005d 0x81a261c1a9027a 0x9c411944dd853e)) (q (w 0xc8410344f18086 0x61c1de450589c2 0x14860698668830f 0xf22051c0a3005d) (w 0xba299c3a904ee 0x191a29bc0a9013a 0xea421d453b874e 0x14f602d803c8877))) (q (q (w 0xf22a0c3a10db1 0x4a095c0470256 0x134a2a2c02300f2 0x13f22a4c4df0d02) (w 0x127a2c0c5530d02 0x13d22d0c4ab0d02 0x4140e445bd8d36 0x16f427045e18292)) (q (w 0x16f62ef81910306 0x50c0ae80f70189 0x3de1d28186818b 0x16820c3c253040d) (w 0x177a129c5e90caa 0x168601382530306 0x5442d8c03f0b61 0x26e04d80a28beb))))) (q (q (q (q (w 0x28e1c083830ac9 0x2442fbc1730bc1 0x13c01981408c17 0x1876021803380a2) (w 0x16c60a882b50b61 0x1782311c32b0aa5 0x1b1a315c4610b0e 0x1322316c295059a)) (q (w 0xfc02740c18182 0x18de0a8861c8c67 0x12aa31cc1e10a99 0x187411d81510e0a) (w 0x5dc311464582a2 0x5fc27446478aa6 0x191411d86468cbb 0x1874147844908b2))) (q (q (w 0x18ac26f464582a2 0x78429646238c46 0x8ec311462b8146 0x5940bf85e90122) (w 0x1874322812d0e0a 0x188e0a48151051e 0x64404885e10a91 0x9c096825302ca)) (q (w 0x190a129c1510292 0xe042248459082e 0x111c23185810a93 0x161c0a8861d04a6) (w 0x188c223845108c6 0x148c16e863884a7 0x9040a4823b0722 0x1a0431c85228b03)))) (q (q (q (w 0x67434f840d08c6 0x16842c083830daa 0x18aa2d0c2410292 0x18742d085810702) (w 0x188c129824102a2 0x160622c864284a7 0x54430e823b0989 0x8ec283425384a6)) (q (w 0x94e12985a18c6e 0x15e4311c1e10cd5 0x131c0a4862b8722 0x56402b81248c73) (w 0xe740ce863906ea 0x104427a84090b3a 0x5242de828f081a 0x5440968165098e))) (q (q (w 0x5662c0844880af 0x15741c085490c55 0x5240a8863700ae 0x15e12984c70a12) (w 0x13fa129c59d0b6d 0x18742cc43758dda 0xab202bc05702a2 0x167c09882930166)) (q (w 0x152608286da8813 0x81a2ccc24f040d 0xe420b0c05b02c2 0x5dc0e2459f85ba) (w 0xdcc15745bd8122 0x5cc0e242ab8556 0xb2c30d42af8122 0x16062c0846686e7))))))) (q (q (q (q (q (q (w 0x2c067461b8702 0x18ae0a4847c8017 0x18e600682e5019d 0x8ca2eac5d50765) (w 0x60424d4645808e 0x19760c1865c8c8f 0x168e32e85a309f9 0x197614a82cd0cfd)) (q (w 0x19ea323c6470975 0x1b7a32fc0b7061e 0x5d419a46618622 0x11402c803c866b) (w 0x16614a80dc808b 0x3760b083ad040d 0x1aaa0b0c3530385 0x21c06640b18162))) (q (q (w 0xe841d184a8810f 0xd4e1d18206819b 0x17721d1c1510c31 0x198e06286198076) (w 0x13122d2c1510b49 0x5842bf46658c6e 0x112c1c884510b0e 0x70a0b0c3950722)) (q (w 0x118c2c383c306aa 0x7221aac45708c2 0x834112408f811e 0x11f2106c35906b6) (w 0x5dc10d444b85c2 0x3760c280dc8437 0x1caa0c2c3810721 0xe2439b4667870a)))) (q (q (q (w 0x17fe1c085fe8cd3 0x180203ec07d0a89 0xe043934545870a 0x15fe1c0857e8c03) (w 0x180232fc2cd0cbd 0x41c32f46018616 0x10260c184088cbf 0x14f233dc0b903c5)) (q (w 0xbfc151453d808e 0x14d435881c88cff 0x100c21c46898116 0x16616680588807) (w 0x5d424080df08fd 0x94406e443982d6 0x23e086808e81bb 0x8ba0d0c3130341))) (q (q (w 0xebc1034037806e 0x1a360c08130845f 0x127234dc3ad053d 0x11ca34fc18102fe) (w 0x54430346a18626 0xe1c16b81608d57 0x10e424b41618706 0x1abe08a80e68873)) (q (w 0x150a1a9c3a106a5 0x16ba197c32f072a 0x1ada238c51508e2 0x63c05d4147828e) (w 0xe9c1d482068a2b 0x1ade08a83688d63 0x81a238c53108e1 0x2dc06346bf867e))))) (q (q (q (q (w 0xb742b246c785b2 0x3ec1a646d5899e 0x6dc09e40fb85fa 0xf2c1a1866285fb) (w 0x127a331c1b707b2 0x109a36dc17702d6 0xe242da425384a6 0x8543918338884f)) (q (w 0x1b960a7813c8673 0x1bc6055853700ad 0xe9c1bf82f907a1 0x1bee01e8207026a) (w 0x132a36cc3a70db1 0xe6c36740c18182 0x18ae0a5862a8e2b 0x18ac25e814d0905))) (q (q (w 0x96c35f83ec8e2f 0x1aba35fc3d1079a 0x4c437d80bb00ce 0xdfc17f82f5025a) (w 0x1abe1288207074e 0x1afe12882570d7d 0xdfc1f682f90791 0x95c12d87010d5e)) (q (w 0x95c13c8251040e 0x944103829f04a2 0x1c6e128821c8d5f 0x1afc03d807f0079) (w 0x1c0438d86af037e 0x30437585608d5f 0x104422d859d055a 0x90c24040c1881e)))) (q (q (q (w 0x90c24b46bf89ea 0x70a38ec55d0e37 0x306051816b0182 0x30428482430905) (w 0xf2c0cb86bf0e3a 0x3fc08a83ed0592 0xbd417c82ff01ce 0xdfc05d80670526)) (q (w 0xe9c36c829f007a 0x14f40228207008e 0x4b405981450d5e 0x96c38085df0262) (w 0x1454033c25104ae 0x1bec02382788183 0x94412b8045007a 0x4ba022c06700d2))) (q (q (w 0x81a022c0450182 0x116128804507ce 0x154a033c23f0989 0x2dc25e4069847e) (w 0x1512060c50b09aa 0x4ac32542c9862a 0xe640d0857e8257 0x161c1ca8177011e)) (q (w 0xe44224845908a2 0x1b1a0d0c2dd070e 0x1ca41c842ff820e 0x1674035839087db) (w 0xe42035c2d90856 0xb2c2eb451585ae 0xb5c333453d8706 0x4ae12a812a8baf)))))) (q (q (q (q (q (w 0x9ea357c18d0899 0x172c118807f048e 0xefc35fc64b03d2 0x95424b46c788a6) (w 0x21419b46fb8702 0x70c0e280eb0062 0x11841aa82ef0b0e 0x11ac12683b7040e)) (q (w 0x5641c883950912 0x1bec1c382b502ee 0x16041e140318d8e 0x1b1c37d83870062) (w 0xdfa018c177072a 0x93410382a1075a 0x1b1c018819d0902 0xc412b847a8063))) (q (q (w 0x1b1c12a84970d8e 0x562018c1c10e2e 0xdaa075c38102d6 0x3ec1e542ef8456) (w 0xeca07dc3ab02ba 0x15a19bc397060e 0x3021aac513071a 0x8ba060c0b30af6)) (q (w 0x604250422f875a 0x9c41ec86ba86d7 0xe5e1a18624871b 0x120a07cc0f90601) (w 0x13922c0c507047e 0x124a312c4e30a7a 0x1b3431640318062 0xfc1ff46c7870a)))) (q (q (q (w 0x1bee0d886aa8d9b 0x179c286804506a9 0x90424185070a02 0xd5613f82430476) (w 0xfda2bec57d06e1 0xb22278c60509e2 0x17dc207845b08b2 0x1c760bb82dd016e)) (q (w 0x15b427c817f0cc5 0xedc32183930736 0x1c7427281770706 0x102a331c4930116) (w 0xe4430283f7071a 0xe0c331845d0b3a 0xe362b4856105ba 0x7140bf81970409))) (q (q (w 0x11441cd858709f2 0x13c41268391076e 0x158416e8383071a 0x17122b4c14902ee) (w 0xb741c1810f0492 0x5fc2ef46638292 0x13e412184930e47 0xe0c2b485590dda)) (q (w 0x15a62b081770cc6 0xedc1cd872309f1 0x124c2b081770706 0x124a2b4c5690116) (w 0x70c04581970d56 0x13c42ac46638392 0x13c604580910926 0x124c121838d0ab1))))) (q (q (q (q (w 0x13c40e281970d56 0xe441fb8663021e 0x118422e85870b3a 0x5242b082dd0706) (w 0xfbc2a2438d82ee 0x139418a80b70e52 0xe0c0bb838d0ad2 0xe360a4856105ba)) (q (w 0x116422d80b70591 0x1164188837087df 0x16921fbc3910892 0xe342b544f1836e) (w 0xe361c684ca8ac3 0x90c2b4c5f50925 0x9542b084b08beb 0x17d42ac84cb04ae))) (q (q (w 0x9542ac44cb8a1a 0x5d432145618bea 0x116427c80df09ca 0xe04286844901d6) (w 0x78429444e58ad6 0x15ac1c084e50722 0x15a40a584cb0ac2 0x132e286856d0c0a)) (q (w 0x17d42ac83e70815 0xe342b543e78996 0x11425883e70ac2 0x176a1c6c4cb0a1a) (w 0xc542bf43e7807e 0x19642f886108817 0x18ca258c38d029e 0x8fc2ac8493015a)))) (q (q (q (w 0x153c1c6814f0476 0x5bc162438d8962 0x77408f815a858b 0xf5c1e6449383ae) (w 0xb12258c39f0362 0x18a40ae42c58736 0x15fa265c3ab0796 0x100c13544e58616)) (q (w 0x13e612f86568807 0xe3218bc31706c5 0xad40ef42e785ce 0x7b615a81ec83bf) (w 0xe3214ec29d0719 0xad415142a18542 0xaee15d838c8547 0xe321a1c3430719))) (q (q (w 0xb041c642bd857a 0xafe15f838c8583 0xd32161c2c30719 0xba41c6434d856a) (w 0xbb615a82ec85d3 0xe3219ec33d0719 0xd141c643498692 0x7a60f4838c868b)) (q (w 0xe32061c0c30719 0x18fc1c6450d8b96 0x14a615a85288a9f 0xe322acc66d0719) (w 0x1b0c1c645618d0e 0x15ae2cd838c8ad3 0xe3210cc2190719 0x184c1c6456d8b9a))))))))) (q (q (q (q (q (q (q (q (w 0x172e32d838c8b37 0xe322e6c6c10719 0x179c1c6434b8696 0x35e06b838c8bb7) (w 0xe32192c3250719 0xc8c1c6431d863a 0x14ee29d838c8647 0xe322f3c2b50c09)) (q (w 0x130c1c645218a42 0x15062a0838c8987 0xe32062c2b50189 0x17e41c645ef8bde) (w 0x17d615a86248be3 0x3ea2fcc6d90719 0x1afc1c640fb856a 0xe361cb838c8c0b))) (q (q (w 0xf3a15ac2b50cfd 0x6121cbc3470366 0x5140964611870e 0x1dc01c802e8c27) (w 0x4ea01cc1d701e2 0x58c1e640778082 0x77408f81ce8c4b 0x14da314c15303ae)) (q (w 0x18fe31481d5035a 0xc22317c62f0ab5 0x71215ac425056a 0x1042042c19b010a) (w 0xd0c1e4430980d6 0x12b433e85f6884b 0x11442c3825b0caf 0xe1c02b8391091e)))) (q (q (q (w 0x5240e0855d0abe 0x196e26382dd0706 0x198e37585f90b31 0x52432b84110b3a) (w 0x1142ae84c70706 0x185c30146578cb6 0xe442288587080e 0xe2c301c1050292)) (q (w 0xa3c27a861d0a96 0x131c05b82dd0706 0x195c24781510aba 0xa7e14f8598851f) (w 0x155a30bc29d06fd 0x15741cf828f053e 0x155c0f08444853f 0x70402b848f051e))) (q (q (w 0xa3e14f855f070e 0x155a14fc1e108a5 0xe441c1844583c2 0x188c2638149070e) (w 0x155c1c186628caf 0x52432b855f03c2 0x177a32bc55d098e 0x102232dc55d0322)) (q (w 0x13842bd869d0706 0x195c224845b051e 0x1a5a204c55d0c46 0xef40b4860f0a6a) (w 0x93c25685050742 0x13840c8825b0b32 0x131c0a4848f0aba 0x195c2288587051e))))) (q (q (q (q (w 0x138432d840909ea 0x19ec09843a1851e 0x157414784e10322 0x88c284428f8742) (w 0x57a147c55d051e 0x4a1d0c63f013a 0xd0c1e540138082 0x141637982068813)) (q (w 0x4cc0d68537009d 0xfbc224413382a2 0x4ce01f8132835b 0xe6c02b83e709e9) (w 0x4cc0a8828f06ee 0x152c1d1854887cf 0x15fc230838b0b0e 0x13840ba8381076a))) (q (q (w 0x14240a483e7051e 0x10442a443e78266 0x31c09f8405032e 0xb9c15980b3007e) (w 0xc542ad8557053a 0xa3c1f383030622 0x1384082814902a2 0x132159c1330a12)) (q (w 0x4b401f81950136 0xacc1728525001e 0xa3c1d884c30186 0x13c405e813302a2) (w 0x1c1c301404d898e 0x131c026838905aa 0x14240a8838109c2 0x13c427a828f0266)))) (q (q (q (w 0x1140ca812c809b 0x4cc0a8804d05fa 0x15a026c28f0762 0x4cc026855f070e) (w 0x112422e83ec809b 0xe040a683ef00d6 0xa9a04dc2d70622 0x15fc224837b08b6)) (q (w 0x4ce16b83810722 0x914292809b0889 0xa3c026848f09c2 0x1c04284409b8ab6) (w 0x26c0bc81bb095a 0x138414783b1098e 0x81c12386448137 0x1341d8864b0412))) (q (q (w 0x15fa0ddc28f00c2 0x1c042564209872a 0x53c09741bb8376 0xa7e026829e8567) (w 0x82416d86050a49 0x52c0ba83bf070e 0x13424781bb0a12 0x82614784e1062a)) (q (w 0x17bc2e58277040d 0x114c04d804d0c96 0xa7c2ab82090abe 0xa54386409b809a) (w 0x13840ba83150596 0x6ec284809b051e 0x1360268453088a 0x26e069831f01d1)))))) (q (q (q (q (q (w 0x3ea06ec0dd0099 0x74402740e9836e 0x62431f85a5007e 0x169207dc509009a) (w 0x3ec0e980a9039e 0x1340c4828f0762 0x173c13440a98a12 0x46c04e8041035e)) (q (w 0x14240c480a90226 0xec40a68149091e 0x514263804d051e 0x85c06e84ac813b) (w 0x157c1c38057091e 0x15e14781c1098e 0x12b410b8723091d 0x1341478057008a))) (q (q (w 0x15ac2294057898e 0xe2c0db854b0d56 0x194431786eb0abe 0xe0402b84110b3a) (w 0xd4404e84c7051e 0xc2c1c5857e80af 0x4bc30e869d0a96 0x27402680db02a2)) (q (w 0x15c27a816b0736 0x2a626382e1051e 0x1164229861f0889 0x2a42478217081e) (w 0x5ac1cd84c7095a 0x2a6147805709ea 0x157c2ab819d02c1 0x27402680450e4a)))) (q (q (q (w 0x13d4054828f02d6 0x624348405780ae 0x13402b85090153 0x21435085fe80af) (w 0x11442c3808f0736 0x5dc34283850732 0xb340c2844908b2 0xa3c04e8389098e)) (q (w 0xeac30c80c481f7 0x65c07d84f502fe 0x5dc0e481c50206 0x13402284ad0cfa) (w 0xa3c0c284510b0e 0x2741c484c7059a 0x11641c28642818b 0xb3414781850892))) (q (q (w 0x3ee04e8389098e 0x5ac25680dd09e9 0x157c07d80dd82ee 0xa3c284848f018a) (w 0x142406e828e818b 0x16c405480c481bb 0x15da062c557009a 0x114a07dc0c503c2)) (q (w 0x152c0f081df0da6 0x132062c0c501f6 0x31402b855b0b9a 0x586054804c81f7) (w 0x66404286a10769 0x23c0bf84f50736 0x274263804d0732 0x1a142288587070a))))) (q (q (q (q (w 0x3ec2ab844908b2 0x36c3598165051e 0x18dc2bc41bb809a 0x14cc10341d188a6) (w 0x152c104c5cb03a7 0x157c1a181850716 0x156c04e828f0c22 0x3ec33580c500ae)) (q (w 0x1b6c2e1426983a2 0xe141c6804509ea 0x15c2ad80fb0aae 0xa3c2248459018a) (w 0x56214fc2690a12 0xe1414f855f01ba 0x9a414780fb0aae 0x3f406c40dd82c2))) (q (q (w 0x5c1e880e7034e 0xd0c026836f048e 0x81c06280570ab6 0xc742ac82c306fa) (w 0xd0c1b0822b03ea 0x156c06e80c505d2 0x240fc40d980ae 0xaa421784070196)) (q (w 0xa4c05e81310166 0xba41a1831d0586 0x11240bb870e8197 0xe2c1b78391095a) (w 0xc0c18d80cb0ad2 0x131c02680d906ce 0xa3c2ab8385013a 0xba41a180fb0cd6)))) (q (q (q (w 0xf6c28481f1018a 0x32e02b855b01ba 0x23c0e180ed08e5 0xdbc25681770732) (w 0x31c2b085f90626 0x116419b81310166 0x11242c3840708b6 0x15a41c5839108a2)) (q (w 0x155c1c2809d098e 0xd0c07d866b051e 0x14240f880c505d2 0x1b407f80dd07b6) (w 0x156c02680cb022a 0x1ec01e406d80ae 0xdf40d4813707a2 0x454036831d0586))) (q (q (w 0xba41a180cb023a 0x15c2ad812d018a 0x9dc12e406d809a 0xe2c2a585690462) (w 0x1b40dd818f0722 0x27402683b103e2 0x19ac1478557070a 0xf6c28480c501f6)) (q (w 0x74402b855b01ba 0x15c05483e880af 0x13414783b101ba 0x15e190835e809b) (w 0xada036c3210a41 0x10c203dc211042a 0x118c197409d852a 0xe542d440c58a8e))))))) (q (q (q (q (q (q (w 0x32e1098215041e 0x13206cc3e30099 0xf7402640a7814e 0x39e1ea804c81bb) (w 0x132076c3df0099 0xf9402640fb84aa 0x47612b804c81fb 0x13209bc3d90099)) (q (w 0x9c402641598512 0x69e137804c82c3 0x1320d4c2750099 0xa1c02641bb84e6) (w 0x7d6145804c83a3 0x1320fcc2270099 0x8b402642278452 0x8ae146804c8453))) (q (q (w 0x132056c0ad0099 0x9b4026422d849a 0x286050804c849b 0x13204fc09f0099) (w 0x2ac02640af815e 0x136148804c8157 0x9ea12ac27f04f1 0x9fc1f5425784fe)) (q (w 0x9a601286f084bb 0xcda136c3db072d 0x1e4371426f870a 0x51e0ba814680f3) (w 0xe82042c1690109 0xe54205427182a6 0x4ce185813284e7 0x122213ac2e10981)))) (q (q (q (w 0xf2213bc243046e 0xb74260427982c2 0x9fe11d80fa84f7 0x81a143c1490981) (w 0x1302127c24f0a82 0x90407d4289821e 0xa360e781d48517 0x82c05080af02be)) (q (w 0xe42148c145051f 0x584238429f850e 0xb0e11e85308553 0x1222166c23d0a3d) (w 0x8ec29842fd847e 0x9de13b8502863b 0x78414282530a71 0x147c12d86b90122))) (q (q (w 0x130413b81490482 0x7400d8213041e 0x8040ff81fb003e 0x1aea129c0fb049e) (w 0x474253427782c2 0x1ac41e642858116 0x16342da4337832e 0x1ae41a481770712)) (q (w 0xf24116811d040e 0x7400d83370d62 0x8040ff81fb003e 0xa1c12985430702) (w 0x7a428f4285850a 0x122219bc2cf05be 0xa1611982850086 0xa1c2f683370461))))) (q (q (q (q (w 0xe1c1e084690b3a 0x8541428547072a 0x94c2a183810426 0x13401b8054850b) (w 0x9142448155015a 0xa1428181e90a3e 0xc2c04e40378a7e 0x150c10a8211041e)) (q (w 0x78423a409d84a6 0xdc0ef8389013a 0x7400d8231066e 0x8040ff81fb003e) (w 0xb8c26040378a7e 0x1ae2142c1e10a3e 0x4426d811d07fa 0xa1c2448503015a))) (q (q (w 0x16741c8823f028a 0x151c21e843f08b2 0x83c1c580cb06ae 0x7c00e801b042a) (w 0x14c410081ff03f6 0x14fc1858275006e 0x14e41298543070a 0x14c40f082cc85c7)) (q (w 0x1a5201bc03705c6 0x59414842898512 0xa1c22c85030c86 0x151c197861108ce) (w 0x150c11682070d76 0x312171c03704a6 0xb8c10384470d76 0x94c2a18385045a)))) (q (q (q (w 0x147c29c803705b6 0x1aec1a181d2818b 0xe1c1c5854708e2 0x7c00e801b018a) (w 0xdc10081ff03f6 0xe542ea832e818b 0xf3c1c583030a8e 0xcf4079853106c6)) (q (w 0x8b410382f30b96 0x31417481f9009a 0x150c29c8385006e 0x18b426040c584a6) (w 0xf3c079863d09b6 0x1341168207067e 0x116c01b854303f2 0x11a419785470866))) (q (q (w 0xb2c14a807b086a 0x94c06283890a72 0x77c1188470806f 0x6c01b851f047a) (w 0x7fc0fd801f003a 0x147a01bc0c50402 0x81a062c2e503c2 0x78401b41d3845a)) (q (w 0x11c42f98488806f 0x7400d823d048a 0x8040ff81fb003e 0x151a01bc0370a3e) (w 0x6c1c3838b0552 0x7fc0fd801f003a 0x195430842a98402 0xb8e1298543065e)))))) (q (q (q (q (q (w 0xb8c2a381610585 0x2b431942c38552 0x5141438503066f 0xb9412284890586) (w 0x78428f80370982 0xd2c16287188587 0x154008848b09b6 0x147c2448503015a)) (q (w 0x8f411f8145050e 0x11642ce85310722 0x10f421f81610352 0x32c1ab809d0a8e) (w 0xe1410a820f0616 0x94c2a182c30a72 0xbca008c0370552 0x13c03f822d02be))) (q (q (w 0xbf40fc8155015a 0x4429f803705d2 0x76c007816285fb 0x12240aa80ad00aa) (w 0x151c0d4815f047e 0xadc21a8469065e 0x85410882fd052a 0xaa412982c30a72)) (q (w 0x846008853f006e 0x158203dc29500f5 0xc0c26084db016e 0xc8c1a180ff022a) (w 0x6a403d82e90a9e 0x151c2c7840708b6 0xb8c22384510892 0x8442818287030a)))) (q (q (q (w 0xb0c29c838503f2 0xdc15482530a86 0x14c416680110a7e 0x6242e484da822b) (w 0x1164281829102ca 0xcbc1718467050e 0x14fc08a81610a8e 0x14e412985430022)) (q (w 0x4601b82a90586 0xde12685cb040d 0xb0c29c827b0021 0x150c1c0829e8023) (w 0xe1c19784690b3a 0x31423a411584a6 0x7400d84c105ba 0x8040ff81fb003e))) (q (q (w 0xd5a062c503022a 0x854107830b05ae 0xa2208ac2530a86 0xfec08a8475050a) (w 0x7c00e801b089e 0x140c10081ff03f6 0x3142a381370a7e 0x150c1c083910022)) (q (w 0x9d4281828704a6 0x3142a381370a7e 0xa7428242118022 0x39429c424d8bf2) (w 0x11435c824d02ee 0x9d410883770712 0x3142a381370a7e 0x6c10a820f0a06))))) (q (q (q (q (w 0x7fc0fd801f003a 0x150c00883810402 0x16e423a40c584a6 0xc44185814509b6) (w 0xe1c13a85a905c6 0x3f42a3853f072a 0x83c00880c501ba 0x7400d8213042a)) (q (w 0x8040ff81fb003e 0x147a008c2530a86 0x440f080c58482 0x1ee165807a81cb) (w 0x7a42e5863b040d 0x2cc0a2812e841f 0x116c22382ad0722 0x1ee03d84330b1e))) (q (q (w 0xe0416e820f052a 0x39429c82530a86 0x8ec23882410a3e 0x740fd81ff0022) (w 0x1304100801b003e 0x1bcc2fc82068423 0xb5c065809d0a8e 0x150c108853f0616)) (q (w 0x276072853904a6 0xe0418585bb0229 0x83a065c2530a86 0xb74065853f00f6) (w 0x94c2a183810982 0x27414980e50a72 0x440628011063a 0x9042b5851e80f7)))) (q (q (q (w 0x1ec1c4838b08e2 0x7ec00f801d0036 0x46008820103fe 0x13200dc1490309) (w 0x44a00ec227015e 0x7e0eb81dd035e 0x48a03dc2710c51 0x441fc409d8052)) (q (w 0x32e00883f4818b 0x80a010c0110041 0x442d740e58022 0x48e008821e822b) (w 0x21a04cc0110131 0x440d040878022 0xe0c35182ac8023 0x10442ce840f08b6))) (q (q (w 0x116439483f68343 0x7ee0ba83110892 0x90c12081e1090d 0x2bc08f81d883ff) (w 0x80619e831683b3 0x2cc27586dd0a25 0x161c300806b042e 0xecc25b846108ba)) (q (w 0xc2c0a68381023a 0x7a411880370ae2 0xe1c2c285550ace 0x8fc121804b06ee) (w 0x7a401b82308407 0x16142aa8571006f 0xca401b854c841f 0x83c30882dd08ca)))))))) (q (q (q (q (q (q (q (w 0x16fc11f82430096 0xe04375814d0406 0x8b43894211829a 0x5341c086ea8427) (w 0x87e0f08584842b 0x191407e81d10401 0x1a6c277860f0a02 0x190c2308587040e)) (q (w 0x47411685e902f2 0x184416382430702 0x173426c804b08aa 0x19440f0852b048a) (w 0x12c1c08215043e 0x8061088245029a 0x29e0c580a70415 0xe2c108c6370aa9))) (q (q (w 0x1bac0a2861c842b 0x8ec29785550bb6 0x80424c83810482 0x14bc11e8210844f) (w 0x862108c2010932 0x54c0568055001e 0x15541c5801b0a26 0x89c10084990bb6)) (q (w 0x1c5427f42118422 0x6240bd816509d6 0x54c2b382dd025a 0x179c14a801b0a26) (w 0xb7410084990422 0x73c30342118ace 0x54c0568053001e 0x8c00940538086)))) (q (q (q (w 0x9360a983368027 0x144c11382010932 0x80424c82150036 0x89e0f0852e842b) (w 0x846108821505ca 0x5240bb86850021 0x5841e640118706 0x94e1c08514842b)) (q (w 0xdec12984290149 0x180422e83b306ee 0x2bc01742538616 0x163400d42718142) (w 0x5dc306427582ee 0x460a5801104f7 0x16b2142c1e90c75 0x58411842878322))) (q (q (w 0xa460b883988513 0x17da044c19b0111 0xa4e1c181490612 0x116c18780b70555) (w 0xe0c2f6829f8892 0xa7c1c842a985ae 0x160a14fc2d70706 0x6ec02642ad82de)) (q (w 0xe1c13942c38142 0xb360d3842484e7 0x82c37f807902bd 0x3a203cc14f02f6) (w 0x7ec0c240e982f6 0xc34091420b8702 0x48e13282610cea 0x502130c5890555))))) (q (q (q (q (w 0x99631a804304d2 0x12da134c0fd0d91 0xc541b842e3823a 0xc2612e80fa85fb) (w 0x15e2ec80570779 0x26c0718119002d 0x5e069817d063e 0xdfa04dc53700a9)) (q (w 0xcc4257829d045e 0x38e1ae835b0616 0x4660c28145082d 0x1b6c071843f0b3a) (w 0x884088828b096a 0x12841c384b305be 0x2cc005849a81c7 0x43424d400b8af6))) (q (q (w 0x46422884070016 0x127409681450db6 0x12ba005c16502ea 0x2c16982db0b9a) (w 0x12d2005c175093a 0xe1c071800b0516 0x2b40ed400b8942 0x16cc23e40e381fa)) (q (w 0x46636884ec8223 0x46608c817b06d5 0x11ea110c3550941 0xd8a145c4810e0a) (w 0x27c01742d383f2 0x2b402a409f8156 0x1de0d780768157 0x712186c22d00bd)))) (q (q (q (w 0x8c0a041c5882a 0x5060a88041009e 0xfc019c1510065 0x2f401f813a862f) (w 0x159a09dc151018e 0x89e16e82e5044e 0x4142a481970275 0x114420385870292)) (q (w 0xc4c08a413b8422 0x23c0cc8085063b 0x13fc34285450522 0x640bf8567096e) (w 0x116409d84eb0172 0x1144224858708b6 0x147423c83810422 0x6605981650292))) (q (q (w 0x89c00c827f0ae5 0x4b430e812f0aaa 0x12d200cc15109a2 0x9c40ed413b8d26) (w 0x89a13fc0fd044f 0x8442b9422781ba 0x8ec08e42918ca2 0x1fc12b811c863f)) (q (w 0x137c0f4850d0462 0xc7e1288045063e 0x2cc0f083890be9 0x78c18f8705028a) (w 0x94411784dc863f 0x4dc204422f863e 0x4bc0f080ba84a3 0x4dc10a431f82a2)))))) (q (q (q (q (q (w 0x116400884eb0756 0x112427381970b0e 0x1bac099827508a2 0xe0426b846f0712) (w 0xb74045814b0486 0x4cc0b082028023 0xdc0f484e70462 0x52c12184e30022)) (q (w 0x8b434d86728023 0x4611f84df0022 0x11fc0308243032a 0x12e427484d5063e) (w 0x3ac100420382ca 0x1a7c02284d309d6 0xc7c23f8203093a 0x80e25c84d509d2))) (q (q (w 0x13ac26a80eb09a5 0x8bc075c4e90402 0xc7c23f80450262 0x12e2101c2030972) (w 0x4612181770022 0x8c40f485970dd5 0x13540bb838102c2 0x8fc26f422f8736)) (q (w 0x4426980eb045e 0x12e4101849d0486 0x13a418f847f0296 0x90c07d401189aa) (w 0xc7c008847f01d7 0x80e18b847e8023 0x80c008824509b1 0x80e1d582508023)))) (q (q (q (w 0x8be1ed83a70dd1 0x6342748381076d 0xe74224845902ca 0x9d6348801084a3) (w 0x8f4055800f09b1 0x11fc30e84df0476 0x134c128814f0402 0x73c0d884eb034a)) (q (w 0x4413a818d09d2 0x1be40af42518972 0x8ec19b847e84eb 0x53c32c84df047e) (w 0x57a008c2510022 0xe40ea42518142 0x75c12881d48073 0xa54135425181fa))) (q (q (w 0xc72153c2a70d7a 0x23c1b886850732 0x1144224858708b2 0xc761c082dd030a) (w 0x9da079c0f30099 0x3c04d4277826e 0xbac179409b82aa 0x58a175c1f9045a)) (q (w 0x58e0b08215003a 0x13e027841d00a1 0x312028c01d0c49 0x3dc00840c58832) (w 0x541f980e481ef 0x3960be8010802b 0x45208dc11b0021 0x3c0e7417d8d0a))))) (q (q (q (q (w 0x54c1ff86a704ca 0x27c026400f8086 0x9960d4804c813f 0x4218fc1070cc1) (w 0x69c02843238b2a 0x27a028c0dd0752 0xe241b9409f83f2 0x6460c880108653)) (q (w 0x11641c084390c85 0xb541c3801b0892 0xcbe24b803108fa 0x11ea1aac1770655) (w 0x14f405983550dce 0x6c22484590c56 0x16400882d5070e 0xcbc23e83950922))) (q (q (w 0x42018c4970062 0xefc09540598af6 0x11424c40318062 0x61a095c47b0062) (w 0x12320c3c3d30e42 0x11041c4838b0ad6 0x12341c3849902c2 0xe2c28b432f8716)) (q (w 0xe2c246832f0466 0x2e605c8010865f 0x8261a183d30411 0x3ce0b080f30429) (w 0xa321aac0310905 0x7c05080af0226 0x7e357814f0176 0xb542ba8209090d)))) (q (q (q (w 0x126407d85c505ca 0x64c0c342098062 0x7842484187873e 0x5cc104428d8706) (w 0x4141208487051a 0xa1a104c0fb0122 0x11ec1048011064e 0xc424c83d3030e)) (q (w 0xa4c0ff8490830f 0x2441978187092a 0x193c2cc420981f6 0x60c0db82090022) (w 0x18ac01884990902 0x121a104c12b08fa 0x5a412085c5051a 0x43c09580910412))) (q (q (w 0x11f40c384950896 0x4ae31580fb065e 0x4ae09582230905 0x19c20c3c1070dad) (w 0x141c2878277045a 0x9de35881628413 0xa1e14481e108a9 0xa1c0ef827703d9)) (q (w 0x9a400841ed8412 0x9a605681550413 0x100400380bf0571 0x34400840bf8832) (w 0x174c0bd803881a3 0x420d2c1a50e22 0x63c00841898312 0x3860708010831f))))))) (q (q (q (q (q (q (w 0x420bfc17f0021 0xc6c0084277864e 0x65606d8194850f 0x2ea06ac0db01a9) (w 0xc8400840bb81b6 0x34e0698010851b 0x42149c64f0021 0x36c33742b98c82)) (q (w 0x44e089801085ab 0x42102c2050021 0x1774008431b8b72 0xc9e30a80108643) (w 0x1a2206fc0df0021 0x1c94008435781b6 0xd8606d84ca86b7 0x4206bc0d70021))) (q (q (w 0x1b400840a98152 0x27606d809c80db 0x4202bc0570021 0x1adc0084017802e) (w 0x46090801081b7 0x1c22090c0bb025d 0xfc027436382d6 0xdae0958496809f)) (q (w 0xdbe0bf818909d9 0x124a1b8c0bb0565 0x1782057c15b015e 0x11e418e415b82ea) (w 0x84a18ec1770a3a 0xccc27f817f0526 0x7842f38567063a 0xd4411f8585041e)))) (q (q (q (w 0x40c13d81970096 0x47425b81770392 0x53410084510b0e 0x83e054851309a2) (w 0x83e10780fb0ae5 0x159a109c04b043d 0xe041cd82130b8e 0x83c08e84b702f2)) (q (w 0x15cc100844908b2 0x13fa10fc4d101f6 0x144c07e821f00f2 0x83c228858702b6) (w 0x134407d85730402 0x83e059813082b7 0x3ea0adc24302b5 0x56c12d84b7011a))) (q (q (w 0x87e04582e2811b 0xfba053c0fd014d 0x53c03c82090dea 0x20c05380fd05ba) (w 0x144c10084490ace 0x15cc10984d1043e 0x236121815b011a 0x9dc0c883530779)) (q (w 0x187c21680a4814f 0xfba052c3850616 0x2ec357415b82ea 0x87e161815e8427) (w 0x11ea13bc1490935 0x9fa161c1650bbe 0xcb41a283c3032e 0x44a171c387072a))))) (q (q (q (q (w 0x3741b041138352 0xd4e25b831d8356 0x9c41e681130571 0x44e0d583ab01ba) (w 0x5241c082e103f5 0x101c38380c683f7 0x12ba063c5e908a2 0x31c16e82e50bf6)) (q (w 0x65c09e80c7817a 0x161c0c184b50a92 0x4140a485e908a2 0x52406342b9825a) (w 0x31e250849b020a 0x4140a4858b0bd1 0x65c063813c86c3 0x128415c82d506c2))) (q (q (w 0x25c08a40c78936 0x11642e1413d8732 0x5242f483810892 0xb562e1849e8573) (w 0x4ec0bf81650702 0x112422c80c7025a 0x128424d81490bd2 0xbc41c182a6818f)) (q (w 0x8340f0826b095e 0x107c058800d094a 0x840658401086e 0x11ec35a8093010e) (w 0x6640ce819b02a2 0x161c23686090386 0x112422d8451080e 0x5142f4844f07f6)))) (q (q (q (w 0x17aa006c10f05c2 0x6740f78021862e 0x254161408782ca 0xd8c0b2809583de) (w 0x11442c3849f001a 0x43c06381450bd2 0x98c07d40b18942 0xf1412f85ef0956)) (q (w 0x91404c40cb870e 0x32c252800b0246 0xe1c1ce83c500de 0x118c251846d0162) (w 0xb8422783fb088e 0x127c0068363096a 0x17a42288587038e 0x128408780c7028a))) (q (q (w 0xe1c0d1400b860a 0x161c2238463012a 0x128408785e908a2 0x1be24f836302ca) (w 0xe741e2828301f5 0x2c1ae80b1070e 0x118c04381c700de 0xfec2288587088e)) (q (w 0xb840a285e9089e 0x341b184b5021e 0x12bc24f84a1018e 0x127c0068165064e) (w 0x3da005c4a1018e 0xac146806d04ba 0x12cc00584b501f6 0x1b617086668057)))))) (q (q (q (q (w 0x2cc01580df095e 0x112422d800b00b2 0x12cc06381450bd2 0x3424d400b8936) (w 0x7ec24d400d82ce 0x185c05d402b8bd2 0x12d40c183a50262 0x2c006849f0056)) (q (w 0x31c0a284a10966 0xc0c2cd84ae8017 0x80c25b85e30e06 0x12d40ca8381028e) (w 0x112422c84510b0e 0x65c09381450bd2 0x5941b0815108f6 0x3606384a10016))) (q (q (w 0x15b424f819d096d 0xd840cb800d0306 0x3600584a102ca 0xae0a880eb08f5) (w 0x78425782dd0591 0x11ec0598639094a 0x12d40ba81510262 0x126c082800d0056)) (q (w 0x116422d8451080e 0x31c0a285e90892 0x174254400d8942 0xc82015c135007a) (w 0xac25483af00ba 0x1b6c15c402b81ae 0x31c250802b093e 0x126c25a800d0016)))) (q (q (q (w 0xec406b802c8057 0x32c12084a480df 0xf4c25b819d073a 0x111c23184a1093e) (w 0x3b406381450bd2 0xac006806f014e 0x8f4252400b8016 0xcaa006c4ab03c2)) (q (w 0x128407d84b502ea 0x4e2015c44908b2 0xb3c105406f8702 0x3cc17540878712) (w 0x3414481df03f2 0x116425b806f026e 0x12cc015800d8892 0x5d400585e9010e))) (q (q (w 0x9dc25080fb096a 0x16c42f5402b8942 0x170a015c00b0056 0x17a4224845902ca) (w 0x4c409d83810292 0x126c25080df093e 0x1292015c02b0172 0x8e423d81e1048a)) (q (w 0x5fc15a40958172 0xedc25b839b093e 0x17a422484590c86 0xac25783830016) (w 0x4cc4a104ee 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1324114368627269666),(3,179226167279687),(5,105563586084892),(6,62644757929102331311975728604403695644),(7,968384433756512374),(8,12953264172),(9,900821091282575513),(10,262470491963644308404633182212),(11,71032841380442766415462444),(12,139648245416001),(13,13872514558261170020393),(14,9445732875370438467680),(15,9445872501802294280288),(16,10469777436),(19,16979828889),(21,125906967560220),(22,15704490012),(23,11678236816),(24,83571407069208),(25,1253526),(27,1085485721185992800),(28,77378373754336014710923415),(34,2089117),(38,1153043564357484640),(39,13423280281),(40,1148538314993180768),(41,968384433756512352),(43,9445877019145480945708),(44,12550701100),(49,85838345315541998721253396),(51,14361624601),(52,138552827412505),(53,127243722668027108242333737),(54,13134644792563807363108),(55,208924054626364),(56,11806208975237504245777),(59,869295894293635225),(60,140753663172795),(61,1153054008711544985),(62,900824941183885465),(66,11806208973589243486237),(67,4612194981814492135469),(68,96717644530287598717304863),(70,139654150995993),(71,96716463916146682937712657),(73,11806208974137992618001),(74,125904550723612),(75,96717644530287598515855377),(76,7084252354569841246236),(77,905329639651745937),(78,131953274904621),(79,77380144785889425058111584),(80,106113677910112),(81,16913301621),(82,309521886228262393015429308452),(84,1581100),(85,869295893421031520),(86,106113677860960),(87,633898145016049985503486214240),(90,107598678076773038303813667),(92,15369281580),(93,15302172717),(95,540427884016858366440562942262545094082594),(96,1026926280706621477),(97,11745419366),(98,1472702368930988038),(102,139105066516508),(104,102816082649132),(105,129205167022124),(106,102266259726381),(107,1085496715362746412),(108,141304224292960),(109,77380144857966262831267884),(110,141304358510688),(112,103915728445484),(113,72844901930778955745534048),(114,106115557187628),(115,141304359002208),(116,9445881515598618779751),(117,2072601),(119,89464606297072073175277604),(122,131403519107230),(124,75566645439072129009574063),(125,2072672),(126,141303418986592),(136,101709120864280),(137,9408708775135968755756),(138,262470491963644309505084358662),(140,103908144267292),(141,132504104607788),(142,1286240),(144,15302328365),(146,1261721),(149,16979787800),(153,4612217505312603078712),(155,141304358903904),(157,851266099801849884),(158,2329632685963686489003841803153317245567043471129526386694),(160,1302681),(172,17248804960),(173,126035128849273409797201961),(175,132504104607902),(176,140202699579488),(177,77380661420831976885592160),(190,517249968956006825922759419686711187341318),(191,12685107244),(194,1693422187287740472),(195,111225344864159682825396265),(196,12953559084),(199,12684861484),(200,16980090924),(202,9298023808194401501229),(204,96716463916148333211934761),(207,14093884496543895527471),(208,1445712661769027620),(210,140750441898168),(211,140202699612256),(212,140202699120736),(214,113945870653127117714595881),(221,122609976205408),(226,292188911957334104518513066016),(231,12953575568),(232,14966988896),(233,1917024),(236,77380144655278989489872992),(239,13423403111),(243,12913153249393756520478),(244,118210990497894),(245,14362935495),(246,5192928277171474660066412395675712),(250,14966595680),(252,132505178546272),(253,13909408043657192644649),(255,15369175137),(256,1693493106256977945),(258,981889184989405228),(259,1917146),(260,8892199939421894344748),(261,37783285803522494023794733),(263,1540133),(264,1693493106324774953),(265,139103523315757),(266,9445881521097653338208),(267,96718677764131256136867865),(268,106113140916326),(269,1711436585864011805),(270,17114816730),(271,77380144754368077232480352),(272,105559626350620),(273,2072769),(274,12396644407632368042000),(275,77076142299430157857177696),(276,132505178087520),(277,17248690272),(278,1794144),(279,140203907702977),(282,1761478),(283,16980123801),(284,1343641),(292,14020088511401206521916),(294,12953264224),(295,2072678),(296,8892199942722308997216),(297,37783212016544549314043940),(298,1004422578033639521),(299,1144036915529629793),(300,1253413),(304,1914089222240509988),(306,9445881498004217913440),(307,2576128491667288936085706539925510),(308,1085473623336812588),(310,1148550411030372527),(311,208915598762085),(312,106114550341728),(313,38388006927212794295549997),(314,1085473625820561585),(315,85766269509660),(316,9445881521099197046880),(317,96718677547956825762275353),(318,1144036915530088606),(319,72844901930778955745706080),(322,120410953293926),(323,132507057872940),(324,140202162569312),(325,828745898212425752),(327,9445818439364976771168),(328,113648399124735472230137897),(329,1058450378654703660),(331,107598678072269438676475945),(332,106115556016156),(334,15369789542),(335,4353940563682442715177),(336,15772442726),(337,128658163130471),(340,4685981957009214644265),(341,1603340847951945764),(342,14020088509751603191853),(343,96717644530288698027515933),(345,1581220),(346,1148543261923041383),(349,131406874599526),(350,1071984269831225446),(351,1071984269830963302),(352,1044959371652808806),(354,14020088509751938736173),(358,77380661420846271743967328),(360,131954817966121),(361,77380144857966264442232928),(362,114854815754815460681941020),(369,63475525451237889222131658162317344864),(371,132506789388390),(372,132506789159014),(374,128108407095399),(375,77380144857964063338397841),(377,9445818460807466975408),(382,1711436584656011309),(383,89464680070537568997154854),(388,1157564759191453888),(390,837756402579759200),(395,153),(397,125907034898476),(398,9408708775686596984877),(399,2576175539736601690325920241786921),(400,1126004372997881900),(401,1085495068914892844),(402,1148555360107765862),(403,15369469996),(404,1612349146651205702),(405,208915733127228),(407,10201522200),(409,96716463916148333211803673),(410,114852638899398226502754349),(411,106115221364832),(412,311994743918519630106273644550),(413,106113610752150),(414,132507192090726),(417,140203907735654),(418,132507191599206),(420,140203773485158),(421,9445881521096176820326),(422,1080995317913337959),(423,1144046262788374702),(425,477901681577463588067190611996),(426,105563317854232),(427,792315779695394465558854606873),(429,15369216044),(431,139654957187198),(433,864776898751209531),(437,10201563160),(439,103908144267308),(440,15302402093),(442,114857324647118024362328093),(455,11678310503),(460,1711436585662898236),(465,14429659199),(476,16779174123),(504,3547421),(509,3481969),(510,1711436585461194781),(511,106115624018070),(513,10884146518071693852718),(515,3547433),(525,1148524020469555370),(531,1693417239149862968),(533,3449189),(541,1153061707037991102),(545,13423018081),(550,12953551012),(554,14362935448),(556,3416445),(557,3416421),(561,3383679),(562,131956697014313),(596,128657491460124),(600,140204712902849),(626,309521886412783880249339772984),(636,13909849404121283477566),(646,118210990096486),(652,9482653343878499565664),(660,13422633063),(666,96718234826097956214775833),(667,106114550341785),(669,1153061708111528038),(670,531481387657003044),(672,16980467814),(693,14430052454),(702,207266331328572),(703,37783433399995283477594168),(704,117660630319168),(707,3547457),(711,3383655),(712,14056711751131564736544),(713,14056711752231344865312),(715,1697925787183644732),(718,3449209),(719,13872483031964065398825),(720,105563384717376),(721,103912170799148),(723,12349284415),(725,2576175539736601717350269737992240),(729,101715093749800),(731,206715099062328),(734,96718677692073663508447261),(736,2535603292889062637183731960750121),(737,1711436585662644283),(738,292188911957334103418732937248),(740,14020097521898190503981),(744,110514274230312),(747,1603350194404761636),(748,16980598910),(749,118210990121062),(751,1540249),(753,14020097521899197530172),(754,572025879401398328),(756,206718655463452),(757,85772108308508),(759,122060220735590),(760,1085496718383431782),(763,11806208965891655467037),(766,125904551157788),(768,127244054709420435014230052),(773,11806353092075116109853),(775,96718751334931471333040153),(776,1693423287269130296),(777,1540153),(779,16779092070),(781,210565000568892),(782,14429913241),(783,14020088513050473963580),(784,14020088509751603241019),(787,14093884498194169839678),(790,13134644787066249257001),(792,1080989263283986477),(795,1761433),(801,1711437685778710588),(802,1818839),(803,103907741466652),(804,38388007008285837147045944),(806,1153061708514549950),(809,77380661380311125580972207),(812,14429962424),(814,107598678076772488548032553),(815,38387674926352966432956457),(818,10268360744),(819,13134644792564009181220),(820,486445391383298084),(824,128657491755072),(827,14093884496544566927422),(828,14093884482798926413883),(832,14093884482798926438459),(833,131957100593264),(834,1711436585059000380),(837,14093884496544566927454),(838,12550701213),(839,15705260072),(840,1581244),(844,139100905013276),(850,138554170359932),(852,17114341542),(853,14429962393),(854,1153061705292939424),(866,12952371228),(867,37783433332437437823426601),(869,2535603292889062664220725840838716),(870,12953567385),(871,309521885896220999688657412137),(873,14430027929),(874,138553766936681),(877,837755300987019325),(879,2576175539736601708340871392886832),(880,15237870862240295338078),(882,12953567398),(885,1693417238478389289),(886,1711436585662636061),(887,12953551001),(891,16845856892),(893,140202162528409),(894,131956697071721),(896,1581213),(901,196271215050812),(907,12886147129),(909,138548666663009),(910,37782658398018768581427229),(911,1711436584656150588),(926,1581117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2446254,get4 s2446254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2446254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17aa02cc059093d 0x26604c81650bbe 0x2642f5813b0bbd 0x162053c0fb0133) (w 0x2c33486210166 0x116401584af0706 0x12d413b85e90892 0x12aa02cc4a1014e)) (q (w 0xca40f28289047e 0x24c19981990672 0x126c15a849f0db6 0x111c2c7800b08da) (w 0x9dc2f484510b0e 0xc1c18584a10132 0x12d401584af00b2 0x190a049c4b7014e))) (q (q (w 0x112422c838306c6 0x11ec049802b095e 0x29c25a82770bd2 0x12aa058c5df0942) (w 0xf1412f82670c8a 0xe24251846d00e2 0xc4c18384510b0e 0x67c01584af00b2)) (q (w 0x11ec049800b072a 0x9dc2f4844708c6 0x126c25080a7096a 0x8b4254400b8bbe) (w 0x127c00581970526 0xb52005c0990162 0x12d4005816502fe 0x17a42248459014e)))) (q (q (q (w 0x12bc1c184a104ee 0x9dc2f4400b8056 0x5d417e40598942 0x1c407d84b480e3) (w 0x128402c844908b2 0x84005802b095e 0x86012809a8017 0x11ea012c2990259)) (q (w 0x126c005814d049a 0x187411d84aa8057 0x126c0a6847b028a 0x1cf4005402b8056) (w 0xb1419284b280b3 0x70414c811900de 0xac2f4844908b2 0x24e0b2800b0702))) (q (q (w 0xc741d5834b0225 0x9c4356409981ba 0x112422c806f0696 0x24c06e802b0bd2) (w 0x1b12037c5fd0016 0x26424f806f02de 0x1be2fe800b0126 0x190a049c6910015)) (q (w 0x1bc25b809302ca 0xac2f4844908b2 0x170c08c406f8702 0x116400581c102ca) (w 0xe0401585e90892 0x1164321800c8127 0xe0401585e90892 0x3602c806f0bfa))))) (q (q (q (q (w 0x26607e80af04a1 0x26e188800d0965 0x41c1ac833106a5 0x3425982cf0936) (w 0x2c04d82ad093e 0x113c1fd844908b2 0x17f41c0802b0bd2 0x3604a809300de)) (q (w 0x3425a82230015 0x12d43168342801b 0x126c0d484b1079e 0x112422d811b02be) (w 0x34257802b0bd2 0x1be00581b107b6 0x6c4136814f044d 0x12a2037c06f0016))) (q (q (w 0x2c117806f034e 0x193421d84a880df 0x2c0d8800b07b6 0x12ac11d806e812b) (w 0x1724362406f812a 0x1bc25b800b00b2 0x112422c800d095e 0x12d202cc02b0bd2)) (q (w 0xc64016406f819a 0x12d41f0806f077a 0x16425a86990016 0x1132016c00b0382) (w 0x166006800b0176 0x5940c685e30969 0x1164005830f00b2 0xe0c01585e90892)))) (q (q (q (w 0xb4259800d095e 0x9202cc00b0d8a 0x53c35480bd05fe 0x17a422884070016) (w 0x12cc00684af0056 0x126c02c84b7005a 0x2d420180048017 0x116c17f80ef052e)) (q (w 0x2dc2288449080e 0x15041af4005861e 0x10fc1ac80050522 0xc3c083806b0cd2) (w 0x1605b82dd0706 0x15a006c7010015 0x2340e081910612 0x1b2012c0190932))) (q (q (w 0x2c27f868d0166 0x116c22c82170c42 0xc2c22884490b0e 0xe0c01285730522) (w 0x2342b884d10292 0x15c400280190932 0x52400c8499011a 0x144a012c56709a2)) (q (w 0x142b8402b8152 0xb63808512800b 0x1bbc2894057804a 0x2340024059804a) (w 0x63402c8499029a 0x94015851309a2 0x5e40d640058ace 0x2c00285730422)))))) (q (q (q (q (q (w 0xb74012802b00ae 0x1262002c4d10ace 0xae11b802581d6 0x9401580190a25) (w 0x641218498804b 0x5ec1ba80928057 0x112422c83810316 0x942b984d10422)) (q (w 0x53c096802b0a26 0xd6a015c02b0a26 0x15c4380851303f6 0x8440028499011a) (w 0x2c26880250ae6 0x2c00c802c800b 0xac1264005800a 0x13fc0bd812c8057))) (q (q (w 0xe040a780a9058a 0x1344108844908b2 0xac24c808d0ae2 0x15c2015c0250ae6) (w 0x6424c808d042e 0x161c002802b0a26 0x942b9821108a2 0x474005400589a2)) (q (w 0x9605980c88033 0x11f2015c2cd0009 0x131411f802d862e 0x133416d84bf006e) (w 0x15202bc2cb05ae 0xc5c38b4059806a 0x38a036c1c100d7 0x114005406f82be)))) (q (q (q (w 0xedc1408592808b 0x67430d83c5023a 0x5940228005070e 0x64c267839b0702) (w 0x62c25e806d0c8e 0xc3401e40458016 0x8fc23e8141007e 0x2360ab804500c2)) (q (w 0x4cc16580370999 0x1322049c1e10992 0xb6c15084cd0646 0x24c25f852905be) (w 0x11742ce8391058e 0x59411686ed0d1e 0x2342628381008a 0x1841d8819500da))) (q (q (w 0x2360ab81c1008a 0x90c11d866508f9 0x10c122847c8127 0x5842e88233097e) (w 0xe2c00284c50512 0x236049808d070e 0x23404ac0fb099d 0xe8c262408d8126)) (q (w 0x26e0f084c88127 0x91425f40a780ae 0x11f40a8804e815f 0xa2426240af815e) (w 0x8fc058c0050ba2 0x2d60368611030a 0x78426483150775 0x29c05a844908b2))))) (q (q (q (q (w 0x5fc0b2847d0486 0x12ec0c184cf0702 0x1c205ac0af011a 0x26e04d807188b2) (w 0x13141c581850892 0x60c267817f00da 0x1122063c08d0976 0x18dc063407180e2)) (q (w 0x2bc05380b5015e 0xabc11d8092814f 0x29c04d806d081e 0x5fc02280af016a) (w 0x23425d8183099e 0x236121847c808b 0x11425e83710311 0x862022c0af03c2))) (q (q (w 0x11409640218042 0xbc13882648127 0x29e08b86528137 0x482057c34101f1) (w 0xd141b240b582a2 0x3260728204818f 0x58a065c2d709c9 0xd4407440cd81ba)) (q (w 0x131206fc24301ba 0x19a2071c23f029a 0xc9c2a6830b041e 0x112422c82c50312) (w 0x37c27980e3084e 0x87206fc23f0702 0x77c028c0cd00a2 0x33612180df0512)))) (q (q (q (w 0x1d411281fd03cd 0x1a2c33b84210846 0x115c2c78463017e 0x1b2c1da810b0202) (w 0x2a418881790dbe 0x1c040058331072a 0x1c03a80c4817f 0x118c15b868b0cee)) (q (w 0x115c000829b0b1e 0xed405f810b0202 0x624188831f0dbe 0xe54198869102ca) (w 0x616783890702 0x90c00080cd0009 0x34a000c23f048a 0x78411682070176))) (q (q (w 0x11540bd841b0262 0x3740e081ec800f 0xeac10a800680eb 0x90c06e804b0356) (w 0x29c3638286800f 0x7640fc854d0136 0x14ec000855100ea 0x474005820702e2)) (q (w 0x1c279839b045a 0x3ec2a981b1098a 0x90c06e804b08aa 0x1b1c262409b847e) (w 0xe6c00080750a9a 0x154c0b281890a76 0x8b407d809b040e 0x13cc025824301ba))))))) (q (q (q (q (q (q (w 0x1e0d8823f000e 0x9e2028c24300a2 0x77c0e983a70692 0x37400380510512) (w 0xeb427740078486 0xe0415086ed06fe 0x1d610084be80a3 0x1d204dc45d0b3a)) (q (w 0x190c22e859d077e 0x47400581770702 0x1d612180eb0a5a 0xe9c0ef82a106fd) (w 0x115403a80050512 0x90c11682070096 0x76c370845680eb 0x57c277816d0b92))) (q (q (w 0x53c29581a50412 0x6ec0fa81590002 0x11540ef823104be 0x90c08e800b0096) (w 0x14040038005070e 0x149c075852d00ea 0x404d80508003 0x8b410380eb0a5a)) (q (w 0x1c121811d0016 0x5a000c0750a02 0x190c27781790172 0x26c00583810dda) (w 0x1408e80eb0a5a 0x403a8501000e 0x6121822d040e 0x149a003c17b0131)))) (q (q (q (w 0x5dc00540178ad6 0xf2028c11d0c86 0x5540904047808e 0x53c07e828e80eb) (w 0x72c114836c8133 0x534264409b839e 0x1437d854c814f 0x1205cc3870716)) (q (w 0x4dc00240bf82c2 0x3360db8004818b 0x171420784590491 0x22409e40d38a6a) (w 0x5ac18983070332 0x1c7c00a40898c42 0x61200ac3990d0a 0x37e22884610436))) (q (q (w 0x2a013c0270015 0x60400540e38326 0x1b9401c813e81cb 0x39c0024039829e) (w 0xcd4084859081cf 0x1240dd823281d3 0x3b60d380048093 0x1da000c2450001)) (q (w 0x53c0d2407782a6 0x3ce1c4853c81df 0x61a07bc3950785 0xb7402b40f985b2) (w 0x26e0e6809a80af 0x12080c17306ad 0xe9c00241098756 0x44e1d480048217))))) (q (q (q (q (w 0x1208cc3d70009 0xf1c002411d87b6 0x48e1a180048243 0x12093c33f0009) (w 0x6c40024135868e 0x4e60df8004826f 0x1209dc1bd0009 0x6d4002413d8366)) (q (w 0x5660dc8004828f 0x1206ec0dd0009 0xf3c00241618352 0x59e1e5800482c7) (w 0x120b5c3cd0009 0xefc13e40058792 0x6061df834e82db 0x2a0c3c3bf04ad))) (q (q (w 0x62c005405b80b6 0x64e12d800a8317 0x17a005c18f0015 0x1840ca405f80c2) (w 0x36e14380da80c3 0x59a0c3c07f030d 0xba4169418f819a 0x67e05f8232832b)) (q (w 0xbba0d1c0fb0a21 0x61c2f741a585d2 0x45c06341878a1a 0x44c0858206818f) (w 0x20404f807c834f 0x534022809880fb 0xbd417b837e8103 0x6a60c58098813f)))) (q (q (q (w 0x1c5a0b5c13702d5 0x1f40af40818102 0x62c12881dd022e 0x18740b6407d815a) (w 0x6bc114804d048e 0x3f40568137039e 0x13403f833a822f 0x4d40b1407f815a)) (q (w 0x12440a5850a8357 0x6b606280048297 0x51e0a3813d005d 0x192204fc09f03a5) (w 0x125a0d7c3950146 0x7dc05541b18002 0x1fc123815f05e6 0x554056807f809a))) (q (q (w 0x9c20d9c1f901fa 0x6ae07e81f50356 0x8c2002c0bf0009 0x4f40d541b5817e) (w 0x1c40c2413d84e2 0x1c626784c9097a 0xd520d5c57d0721 0x8ac1b341b7862e)) (q (w 0x1520dcc09f06ca 0x125c067800902a2 0x1144041808b080e 0x2dc08283910b8a) (w 0x641c184cf00ae 0x78a004c0fb070e 0x144407e8195054a 0x8b4352833d0012)))))) (q (q (q (q (q (w 0x1442004c0fb013e 0x240b281730132 0xda2004c0fb0032 0x63c06a4055843e) (w 0x42c0b38301015e 0xcf41508009018a 0x27c07d822d0d4a 0x20e07d80688013)) (q (w 0x14b404181b3092d 0x15404140af81f6 0x125c07e809f03f2 0x3ec0d8405581f6) (w 0x1a9417d83b88107 0x3ec041822d00aa 0x7c402980ae80ab 0x4c037405380aa))) (q (q (w 0xbb403d81530136 0xa9404f800900a6 0x14e02a80ad01fa 0x2b4009811700dd) (w 0x4e02a8053028a 0x51400981f900fd 0x3f402a80ad00a6 0x91c0b681208027)) (q (w 0x14e04f804d06d2 0xcf400480e106cd 0x7e405980f305d2 0x4b40f181d3013e) (w 0x2603682a5025e 0x242b281e1009d 0x182c072400981f6 0x154c34084fd0b46)))) (q (q (q (w 0x78a027c5df0c3a 0x174103405583e2 0x1bdc0bf83210526 0x1fe11f849680df) (w 0x71c27e819700dd 0x43c00c808b0c1e 0x2cc07940838552 0x17dc2d180af8262)) (q (w 0xdc00c808b0c1e 0x20c2b7807f0aa6 0x133c2b284970486 0x1b41c884510b0e) (w 0x14b41c386d50146 0x544004407f80aa 0x70c08780098ade 0x177a041c19d02d2))) (q (q (w 0x20e00c80830b46 0xe1c041829f0011 0x240a8804e8013 0x1144231858700fe) (w 0x133c0368391088e 0xe1c2b280a30daa 0x13e0c885de8013 0x153203fc3830b3d)) (q (w 0x54430e819d0cf2 0x118c2ce807f09ee 0x2442fb840d0822 0x177c0c180e3008a) (w 0x20e1c3804f01f6 0xc2067c285030d 0x3ec00480830486 0x1312004c06d0012))))) (q (q (q (q (w 0x16dc03f823b0bb6 0x20e068815c8063 0x59a068c1370d99 0x154a06ac123023a) (w 0x54c071c61d0476 0x47c08e81da81cb 0x51c0d380d481e7 0x45e027856481ab)) (q (w 0x159408b80eb0921 0x4240ac808281d7 0x35c01582068107 0x8b2015c0c50212) (w 0xfc01e805f0476 0x1874005817f0a9a 0xf60a881410bbe 0x90c116805f008d))) (q (q (w 0x9143758016808f 0x55c02340178702 0xf4248823f0a9a 0x6d40f48000808f) (w 0x4861c38389022f 0x8fc2a68049008d 0x11e01e84910486 0xe541bf82a30055)) (q (w 0x65c14983b70726 0x116429a827b0ac6 0x5c22884490b0e 0x5dc264806d0702) (w 0xf424880eb0486 0xae02384f702fe 0x1244015823f0a99 0x12441218019007a)))) (q (q (q (w 0x2ec094402b807a 0x12441218018807b 0x8ec2a64047862e 0x90c24881510c3a) (w 0xeb41dc836681d7 0xe4427b80ff058e 0x161c2ce860f0392 0x118422e856303f2)) (q (w 0xe1c19580e90002 0x1594015809f02e6 0x8b410380fb0146 0x22c0e0814b01d6) (w 0x12023c0470922 0xdfc04382f90a32 0x8fc2a680bf0bde 0x52c02381a70002))) (q (q (w 0x159401581c10922 0x3ac116820701f6 0x49c151402b862e 0xe2023c37f02ce) (w 0x13e400b4039826e 0x4dc0e78387003a 0x534015850b032e 0x153412180010cb2)) (q (w 0x132200bc4c9047e 0x29c1c8401d88ca 0x178c22e859d070e 0x59407e81890c62) (w 0x90c06e8381025a 0x74015850b002e 0x142c00b824301fa 0xac285814f0056)))))))) (q (q (q (q (q (q (q (w 0x76007854c802f 0x142c00b824d0921 0x8ec00e40878056 0x124405c82410a4e) (w 0x21c015850b002e 0x63408c8038802f 0x3640c6801e803b 0x1594075802b0a16)) (q (w 0x7a40da4017802e 0xae021819e803f 0x3da021c09f0329 0x69406a4087832e) (w 0x4240c740a3823a 0x2e6197801a814f 0x13b206cc0fb092d 0xc2c06081ab02e2))) (q (q (w 0x5c16e838304a6 0x7440fa80528183 0x59c030804101c2 0xcc11c81ad014e) (w 0x30428781270bbe 0xe2c1d881d30216 0xce00c802b0a0e 0x5c1c1825904a5)) (q (w 0xce01980c50a1e 0xe241c581170a0d 0x6401984830182 0x69c0d640538a1e) (w 0x30606d820680c3 0x12019c0330b01 0x160e9810b024e 0x14a019c0530066)))) (q (q (q (w 0x1ac0d18033018a 0xe1418981aa8067 0x29c023812280a7 0x182023c109019a) (w 0xbc11480c101da 0x34a030c13b0272 0xb740bb83850116 0xcbc099406b821e)) (q (w 0x5c0bb814900d6 0x6641cc817c80d7 0x161c22c808f010a 0x14c24084510892) (w 0x12541978047030a 0x5dc1c2848508d6 0x50a023c01705ba 0xdfc01d834d0576))) (q (q (w 0x5fc19082930106 0xee08480cd014e 0x20e11f81210aa1 0xb740bb83850b8a) (w 0x452042c08b002e 0x66c18384590732 0x14c0e2857f0892 0xe6c0bb8385030a)) (q (w 0x40c086808300a7 0x11dc01d84fb010a 0x22c00b82dd0a36 0x23e0d38166810b) (w 0x23c053c12703a5 0x22c04281c5032e 0x5dc16e806b008e 0x52400b83850032))))) (q (q (q (q (w 0x23a060c033062e 0xe24091806180c2 0x1ac02380850182 0x6401983170292) (w 0x22c22480b8808f 0xb74023871d02b6 0x640198317002e 0xc8402e8682808f)) (q (w 0x13ec084817f0526 0x40c086819700a6 0x5dc1c285c5038a 0x1c7423b851b05ba) (w 0x31424a80830116 0x6400b806b008e 0x11e01983170292 0x2dc0e482610825))) (q (q (w 0x14e18782d9020a 0x17607380c50add 0x41c4801f0aa5 0x13f40b485c5047e) (w 0xec00fc10f0116 0x15ba035c0fb06a2 0xe0c16e806b00c2 0xc5c07d814901b2)) (q (w 0x11c00c8033002e 0x3ec035856f014e 0x36401981490032 0xb741c18317008e) (w 0x3340374061802e 0x39c062856f003e 0xcc0a4801900c2 0xe0c18b804701b2)))) (q (q (q (w 0x1a200fc01705ba 0x18606c856f000a 0x182035c23f0aa1 0x22c0b9805301f6) (w 0x17400b814901b2 0x22c00f817300a6 0xc5c0a4804701b2 0x7e00c80170066)) (q (w 0x7c019c0450bbd 0xe2c0588000808f 0x12ec1cd80cb00a7 0xee03683510076) (w 0xec266800500cd 0x5dc023847d002e 0xee00f84bd0032 0x1334029806d0265))) (q (q (w 0x5c0bb803b018a 0x12f4023847d0032 0xee00f8095003e 0xac2c3810108f9) (w 0xe2c12484c508c2 0x15c03681730416 0x13141c580708057 0x15c01584cd000a)) (q (w 0x7c25e801900da 0x1600b803b0762 0x14062802b0999 0x7c25e8019002e) (w 0x1600f80950076 0x10a00fc5b30251 0x62c01c402b8246 0x11e0c480388077)))))) (q (q (q (q (q (w 0x1da029c00501ba 0xde4052405d871e 0x4dc00240618196 0xbc01a80aa80df) (w 0x1b941ff80f10082 0x374037815303b6 0x117a01ac005015a 0x1204162804184c2)) (q (w 0xc541c180dd01de 0x48a037c0b705ba 0x57c0b081630d8e 0xe6c09e80dd03b6) (w 0xe407781650902 0x4dc0378495029e 0x37400b803508fa 0xba01ac053000a))) (q (q (w 0x27437280f100b2 0x54c05681db06a2 0x15ba02cc0dd026e 0xd406c80590026) (w 0xd6002801700a6 0xe202cc1f90d05 0x59c1c9806102ca 0x10fc07c832d026e)) (q (w 0x53405b80dd0c02 0x1406e807880c3 0x1b1c06e802a80df 0x4279816f0736) (w 0x2fc035806f047e 0x14c00b800500c2 0x184341402b806a 0x3740b5810b0226)))) (q (q (q (w 0x402c804c80d7 0x42c035813504e2 0xac0b1816b0226 0x1406e8061026e) (w 0xae00b8053006a 0x37401580450071 0x2fc034402b800a 0x1a9201ac0350056)) (q (w 0xd40b581130216 0xae00280dd0056 0x75c0ea80a101e9 0x5c16b86fc806b) (w 0x14e0a780048073 0x176406e803502cd 0x14c0158005026e 0x160158005031a))) (q (q (w 0xae00285a10905 0x18c03280030029 0x1c7c081811500e6 0xe6413781c9012e) (w 0xe1404881770b7a 0x161c2d385bc8007 0x177c0a8800b01be 0x1b416e80bb0017)) (q (w 0xac00280170472 0x33402d8320802b 0x22424040358212 0x11640ad8003006a) (w 0x1144224858707e2 0x1b416e832f0722 0xe1400a848508d6 0xe0158005002e))))) (q (q (q (q (w 0xc24b815101c5 0x12001c02d000a 0x4aa001c0030486 0x4aa00ac003009e) (w 0x17da001c003004e 0x24403682dd0342 0xac00a80b70006 0x141218005002e)) (q (w 0xe0028243005a 0x14dc079805d005d 0x4d400ac153026e 0xc0c586ee8057) (w 0x11408e807a805f 0x95201ac003099a 0x59c0b180290226 0x4dc00780150056))) (q (q (w 0x18b200ac389023a 0xa618a81790e16 0xd400e80150ade 0xc0028017005e) (w 0xae00e8002802b 0xc0e080bb003d 0x3c2a9401f808a 0x117400e800d07fa)) (q (w 0x7c32e842b0476 0x5418783830712 0x3e0018005002e 0x77c11d86d30a45) (w 0x3e002800f0482 0x23200ac11d0075 0xa2a00ec005001e 0x51422e8495058a)))) (q (q (q (w 0x18b4334842b0486 0xe0c00a871b062a 0xa438d4015816e 0x3c015801d002a) (w 0x3e0018005002e 0xa00ac1370d55 0x76002808d00ea 0x48c051811f01a9)) (q (w 0x90400a8522803f 0xc007801f0476 0xc00f8443000a 0xa00ac005001e) (w 0x1252007c00f0042 0x54002800f0486 0x3c120852a801f 0xf2007c005002a))) (q (q (w 0x1c6a00ac18b02aa 0x14001802b01a2 0x2dc02083fc803f 0x7c00682d9061e) (w 0xc00b801d001e 0x760c4812c801f 0x3c00181c10222 0xae08e80468053)) (q (w 0x6241c2820f04a5 0x184c008802b092a 0x5c00f80290312 0x141218003001e) (w 0x1601884be8007 0x24288802706a9 0x90c1b580150006 0x88416e801a801f))))))) (q (q (q (q (q (q (w 0x172422e859d008a 0xc1c3801702ca 0x90c1aa40118bbe 0x3400780030022) (w 0x242d08354801f 0x63407140118006 0x441b586ef02aa 0xb7415540118486)) (q (w 0xc54121802d016e 0xc321845d0856 0x4400b838302f2 0x5d4139400f801e) (w 0x46001801700da 0x240d18013002d 0x15ba009c00f0006 0x4e007801301f6))) (q (q (w 0x6e200ac1b70005 0x1b1c022401b85c6 0x65c19682510086 0x13412f86270782) (w 0x2b41c3839503f2 0x5e42e4845708c6 0x5407e815500fa 0x5c0098003001e)) (q (w 0x6a400a401f83c6 0x1042e44015801e 0x2dc16e801502f2 0x5c18a801f08fa) (w 0x6200ac0030026 0x204139401f801e 0x3c00f817900ae 0xc00a804b002e)))) (q (q (q (w 0xdc033400f8026 0x5340108494802b 0x5e43678273052a 0x13341ca8017003e) (w 0xe4008850f0006 0x3e0f1800f0026 0x84c00180090979 0x33c2834013899e)) (q (w 0xc32f80090a02 0x8ec00b8383001e 0x33c2a940278026 0x8ec01382130a5a) (w 0x5c1c180130cbe 0xa7a013c00f0006 0xe1c00b80b50e2e 0xa60098003001e))) (q (q (w 0x197c10980210a59 0xe0c00780030026 0xa7a010c029002e 0x4c01080d9029a) (w 0xc1c38017004e 0x12f2009c055001e 0x3c1a880390022 0x199a008c3710026)) (q (w 0x5e430f845d0856 0xe541a88039003e 0xc0098011016e 0x2a4007c017001e) (w 0x4e000847c8023 0x133400782690979 0x116402840138026 0x4c03681850892))))) (q (q (q (q (w 0x2541c284bf05b6 0x4e0018387002e 0x1bb425d80870191 0x111c224846308b2) (w 0xe1c00b8385001e 0xb1c308401f8006 0xdb41b4832d003e 0x3f400c809f045a)) (q (w 0x254001800f0236 0x7e266801303f2 0x5c1c285970c21 0x52010c003072a) (w 0x640bb80210596 0x11f4040801f097a 0x4c04a8017099a 0xb5c0d740138066))) (q (q (w 0x2403683b10616 0x5c0098011097a 0x240d140138006 0x175a00ac0110006) (w 0x117421582390166 0x442f283b30e2e 0xe5400982dd0706 0x5400b830b0006)) (q (w 0xdbc05780d6803f 0x1bb4338850f09da 0x112422c822d00a2 0x4c007871700fe) (w 0xe1c00b83830022 0xc5c00f8003002a 0x5612180138032 0x7e00180090a21)))) (q (q (q (w 0x8600882210025 0x9e019808d0025 0x52400a800b06a9 0x4c007802705ba) (w 0x4400f80170006 0xd52005c1930042 0x3e0088003002a 0x3c00885a10025)) (q (w 0x1b403f8004801f 0x190c120845d0b3a 0x24121817706aa 0x5c1c1800b0382) (w 0x3c0098003070e 0xc440bc85e28007 0xc0f08000800b 0xa740d3837e8013))) (q (q (w 0x784001400b8006 0x463768018801f 0xa009c14f0125 0x9d413f401583fe) (w 0x178c18180c70136 0x3f4173844908b2 0xb9424340178006 0x261c380090722)) (q (w 0x4422b84630035 0x120422a804902be 0x1c00b8009029a 0x4c00a81e10132) (w 0x53c18d800d02f2 0xa003c00305ce 0xb9c00140098562 0x5614e80028023)))))) (q (q (q (w 0x1a001c6170005 0x9415940078702 0x4c00a82bf017a 0x5c00482b2802f) (w 0x1184196840703e6 0x41c00285c10b56 0x424a84870622 0x4c1c0800f05a2)) (q (w 0x53c00e800d02f2 0xbec0c04005872a 0x5416082bd0186 0x1600380048027) (w 0x492003c24b0249 0x8c001800700be 0x14377821902f6 0x196422a4005801a))) (q (q (w 0x3c01f8137029e 0x53c0028137027e 0x6c40728336800b 0x16002814f001e) (w 0x6007800106a9 0x1c0f585f1040d 0xc00781510c3a 0x4a003c0110002)) (q (w 0x8e40f580030012 0x3c00081510c3a 0x93c002800b000e 0x77c11a84548003) (w 0x18b8001001e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h44 h60 h64 h73 h84 h90 h91 h106 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u106 (R u90 (R u73 Z476 73) 90) 106)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u105 := (R u121 (R u106 (R u73 Z2100 73) 106) 121)
  have u110 := (R (R (R u106 (R (R Z2166 u74 74) u105 105) 106) u108 108) u122 122)
  have u98 := (R (R (R u106 (R (R Z2167 u74 74) u105 105) 106) u108 108) u122 122)
  have u46 := (R u110 Z2329 110)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u110 (R u101 (R u98 Z1936 98) 101) 110)
  have good : Claims4 f s2446254 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u37 Z1880 37),Z3501,(R u1 Z10 1)⟩,⟨(R u71 Z751 71),(R u44 Z2442 44),Z3944,(R u71 Z751 71)⟩,⟨Z1186,Z2748,Z4067,Z1186⟩,⟨(R u90 Z1532 90),(R u60 (R u57 Z2947 57) 60),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2030,Z3691,(R u7 (R Z317 u5 5) 7)⟩,⟨Z794,(R u121 Z2525 121),Z3965,Z794⟩,⟨(R Z1229 u84 84),Z2788,Z4104,(R Z1229 u84 84)⟩,⟨Z1563,(R u121 Z3136 121),Z1563,Z1563⟩⟩,⟨⟨(R u91 Z525 91),(R u60 (R u44 Z2240 44) 60),Z3829,(R u91 Z525 91)⟩,⟨(R Z943 u27 27),(R Z2644 u123 123),(R Z3988 u84 84),(R Z943 u27 27)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2836,Z4125,(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨Z1606,(R Z3232 u64 64),Z1606,Z1606⟩⟩,⟨⟨Z652,Z2385,Z3879,Z652⟩,⟨Z1113,(R u60 Z2665 60),Z4010,Z1113⟩,⟨(R Z1498 u89 89),Z2899,Z4153,(R Z1498 u89 89)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z3305,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z1901 101),Z3589,Z141⟩,⟨Z768,(R u110 Z2464 110),Z3949,Z768⟩,⟨Z1197,Z2760,Z4072,Z1197⟩,⟨(R u90 Z1537 90),(R u60 (R u57 Z3001 57) 60),(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩,⟨⟨(R u71 Z330 71),Z2055,Z3776,(R u71 Z330 71)⟩,⟨Z801,Z2563,Z3970,Z801⟩,⟨(R u90 (R (R Z1335 u74 74) u89 89) 90),Z2797,Z4109,(R u90 (R (R Z1335 u74 74) u89 89) 90)⟩,⟨Z1582,(R u121 Z3143 121),Z1582,Z1582⟩⟩,⟨⟨(R u91 Z538 91),(R u101 Z2317 101),Z3859,(R u91 Z538 91)⟩,⟨Z993,Z2648,(R Z3993 u84 84),Z993⟩,⟨(R u60 Z1412 60),Z2843,Z4131,(R u60 Z1412 60)⟩,⟨(R Z1632 u64 64),(R Z3258 u123 123),(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨(R u110 Z688 110),Z2401,Z3883,(R u110 Z688 110)⟩,⟨Z1127,Z2679,Z4015,Z1127⟩,⟨Z1503,Z2909,Z4158,Z1503⟩,⟨Z1799,(R Z3313 u124 124),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R u37 (R u7 Z1971 7) 37),Z3616,(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨Z774,(R Z2486 u108 108),Z3954,Z774⟩,⟨Z1202,Z2768,Z4077,Z1202⟩,⟨(R u90 Z1544 90),(R (R u60 Z3074 60) u64 64),(R u90 Z1544 90),(R u90 Z1544 90)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3784,(R u7 Z342 7)⟩,⟨(R u1 Z814 1),(R u98 Z2583 98),Z3975,(R u1 Z814 1)⟩,⟨(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),Z2811,Z4116,(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122)⟩,⟨(R u91 Z1586 91),Z3158,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R u110 (R u106 Z2362 106) 110),Z3864,(R (R Z596 u74 74) u108 108)⟩,⟨Z1051,Z2654,(R Z3998 u84 84),Z1051⟩,⟨(R u91 (R u90 Z1423 90) 91),Z2859,Z4143,(R u91 (R u90 Z1423 90) 91)⟩,⟨Z1642,(R Z3263 u123 123),Z1642,Z1642⟩⟩,⟨⟨(R u7 Z714 7),Z2414,Z3923,(R u7 Z714 7)⟩,⟨(R u71 Z1161 71),(R u37 Z2703 37),Z4055,(R u71 Z1161 71)⟩,⟨Z1510,(R u57 Z2915 57),Z4164,Z1510⟩,⟨Z1818,Z3339,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R u101 (R u71 Z1997 71) 101),Z3645,(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z780,(R u57 Z2497 57),Z3959,Z780⟩,⟨Z1222,Z2781,Z4091,Z1222⟩,⟨Z1555,(R u57 Z3111 57),Z1555,Z1555⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2222 u105 105) u123 123),Z3825,(R u71 Z368 71)⟩,⟨(R u90 Z908 90),Z2619,(R Z3980 u84 84),(R u90 Z908 90)⟩,⟨(R u91 Z1384 91),Z2830,Z4120,(R u91 Z1384 91)⟩,⟨Z1594,(R (R Z3182 u46 46) u64 64),Z1594,Z1594⟩⟩,⟨⟨(R u73 Z626 73),(R u110 Z2371 110),Z3874,(R u73 Z626 73)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2660,Z4005,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1470,(R Z2881 u64 64),Z4148,Z1470⟩,⟨Z1656,Z3298,Z1656,Z1656⟩⟩,⟨⟨(R u71 Z739 71),Z2430,Z3937,(R u71 Z739 71)⟩,⟨(R u71 Z1169 71),(R u101 Z2738 101),Z4060,(R u71 Z1169 71)⟩,⟨Z1520,(R u57 Z2920 57),Z1520,Z1520⟩,⟨(R Z1869 u108 108),Z3385,(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u37 (R Z1888 u5 5) 37),Z3506,(R u1 Z40 1)⟩,⟨Z758,Z2444,Z3945,Z758⟩,⟨Z1187,Z2753,Z4068,Z1187⟩,⟨(R u90 Z1533 90),(R u60 (R u57 Z2948 57) 60),(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R u71 Z320 71),Z2031,Z3753,(R u71 Z320 71)⟩,⟨Z795,(R (R Z2537 u81 81) u97 97),Z3966,Z795⟩,⟨(R Z1231 u84 84),Z2790,Z4106,(R Z1231 u84 84)⟩,⟨Z1568,(R u121 Z3137 121),Z1568,Z1568⟩⟩,⟨⟨(R u91 Z529 91),(R u60 (R u44 Z2242 44) 60),Z3830,(R u91 Z529 91)⟩,⟨(R u91 Z961 91),(R Z2645 u123 123),(R Z3989 u84 84),(R u91 Z961 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2837,Z4128,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z1628 u64 64),(R Z3233 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),Z2388,Z3880,(R Z675 u46 46)⟩,⟨Z1124,Z2666,Z4011,Z1124⟩,⟨(R Z1499 u89 89),Z2906,Z4154,(R Z1499 u89 89)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z3306,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩⟩⟩,⟨⟨⟨Z160,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3613,Z160⟩,⟨Z770,(R u110 Z2465 110),Z3950,Z770⟩,⟨Z1198,Z2764,Z4073,Z1198⟩,⟨(R u90 Z1538 90),(R u60 (R u57 Z3002 57) 60),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨(R u71 Z331 71),Z2056,Z3778,(R u71 Z331 71)⟩,⟨Z802,(R Z2564 u34 34),Z3972,Z802⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z2804 u102 102),Z4110,(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z1583,(R u121 Z3144 121),Z1583,Z1583⟩⟩,⟨⟨Z546,(R u101 Z2322 101),Z3860,Z546⟩,⟨Z994,(R u60 Z2649 60),(R Z3994 u84 84),Z994⟩,⟨(R u60 Z1413 60),Z2850,Z4140,(R u60 Z1413 60)⟩,⟨Z1634,(R Z3259 u123 123),Z1634,Z1634⟩⟩,⟨⟨(R Z699 u74 74),Z2404,Z3895,(R Z699 u74 74)⟩,⟨(R u7 Z1139 7),Z2685,Z4016,(R u7 Z1139 7)⟩,⟨Z1504,Z2910,Z4160,Z1504⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z3315 u124 124),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u37 (R u7 Z1973 7) 37),Z3617,(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z775,Z2488,Z3955,Z775⟩,⟨Z1210,Z2770,Z4078,Z1210⟩,⟨(R u90 Z1545 90),Z3105,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3786,(R u71 Z365 71)⟩,⟨Z864,(R Z2589 u122 122),Z3976,Z864⟩,⟨(R u91 Z1372 91),Z2815,Z4117,(R u91 Z1372 91)⟩,⟨Z1588,(R (R Z3179 u46 46) u64 64),Z1588,Z1588⟩⟩,⟨⟨(R Z597 u108 108),(R u110 Z2365 110),Z3866,(R Z597 u108 108)⟩,⟨Z1058,(R u60 Z2655 60),Z4001,Z1058⟩,⟨(R u91 Z1426 91),Z2863,Z4145,(R u91 Z1426 91)⟩,⟨Z1653,Z3292,Z1653,Z1653⟩⟩,⟨⟨(R u7 Z719 7),Z2415,Z3925,(R u7 Z719 7)⟩,⟨(R u71 Z1163 71),(R u101 Z2729 101),Z4057,(R u71 Z1163 71)⟩,⟨Z1514,(R u57 Z2916 57),Z4167,Z1514⟩,⟨(R u44 Z1836 44),Z3380,(R u44 Z1836 44),(R u44 Z1836 44)⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R u101 (R u71 Z1999 71) 101),Z3663,(R u7 Z306 7)⟩,⟨Z785,(R u57 Z2503 57),(R Z3960 u84 84),Z785⟩,⟨Z1223,Z2783,Z4095,Z1223⟩,⟨Z1556,(R u57 Z3112 57),Z1556,Z1556⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u60 (R u44 Z2229 44) 60),Z3826,(R u73 (R u65 Z424 65) 73)⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z2633,(R Z3983 u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2832,Z4121,(R u91 (R Z1388 u89 89) 91)⟩,⟨Z1595,(R (R Z3184 u46 46) u64 64),Z1595,Z1595⟩⟩,⟨⟨(R u73 Z631 73),(R u110 (R u106 Z2374 106) 110),Z3875,(R u73 Z631 73)⟩,⟨Z1076,(R u60 Z2661 60),Z4006,Z1076⟩,⟨(R Z1494 u89 89),(R Z2884 u64 64),Z4149,(R Z1494 u89 89)⟩,⟨Z1657,Z3299,Z1657,Z1657⟩⟩,⟨⟨(R u71 Z746 71),Z2432,Z3939,(R u71 Z746 71)⟩,⟨(R u71 Z1171 71),(R u101 Z2740 101),Z4061,(R u71 Z1171 71)⟩,⟨(R u90 Z1527 90),(R u57 Z2923 57),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u37 Z1873 37),Z3388,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1895 101),Z3510,(R u7 (R u1 Z100 1) 7)⟩,⟨Z761,(R (R Z2459 u46 46) u64 64),Z3946,Z761⟩,⟨Z1193,Z2754,Z4069,Z1193⟩,⟨Z1534,(R u57 Z2951 57),Z1534,Z1534⟩⟩,⟨⟨(R u71 Z321 71),Z2033,Z3756,(R u71 Z321 71)⟩,⟨Z796,Z2541,Z3968,Z796⟩,⟨(R Z1233 u84 84),Z2792,Z4107,(R Z1233 u84 84)⟩,⟨(R u91 Z1580 91),(R u121 Z3138 121),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R u91 (R u73 Z531 73) 91),(R u60 (R u44 Z2243 44) 60),Z3854,(R u91 (R u73 Z531 73) 91)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z2646 u123 123),(R Z3991 u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1394,Z2839,Z4129,Z1394⟩,⟨(R Z1629 u64 64),(R Z3234 u64 64),(R Z1629 u64 64),(R Z1629 u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z2392,Z3881,(R Z676 u46 46)⟩,⟨Z1125,(R u60 Z2667 60),Z4012,Z1125⟩,⟨Z1500,Z2907,Z4156,Z1500⟩,⟨Z1765,Z3310,Z1765,Z1765⟩⟩⟩,⟨⟨⟨Z161,(R u37 Z1908 37),Z3614,Z161⟩,⟨Z771,(R u110 Z2475 110),Z3952,Z771⟩,⟨Z1199,Z2765,Z4074,Z1199⟩,⟨(R u90 Z1539 90),(R u57 Z3010 57),(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u71 Z332 71),Z2057,Z3780,(R u71 Z332 71)⟩,⟨Z803,(R Z2565 u34 34),Z3973,Z803⟩,⟨(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),Z2806,Z4112,(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122)⟩,⟨(R u91 Z1584 91),(R u121 Z3149 121),(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨(R Z593 u74 74),(R u110 (R u106 Z2356 106) 110),Z3861,(R Z593 u74 74)⟩,⟨Z995,Z2651,(R Z3995 u84 84),Z995⟩,⟨(R u60 Z1414 60),Z2855,Z4141,(R u60 Z1414 60)⟩,⟨Z1636,(R Z3260 u123 123),Z1636,Z1636⟩⟩,⟨⟨Z705,Z2409,Z3897,Z705⟩,⟨(R u7 Z1146 7),(R (R Z2697 u84 84) u124 124),Z4050,(R u7 Z1146 7)⟩,⟨Z1508,Z2911,Z4161,Z1508⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z3316 u124 124),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u37 (R u7 Z1974 7) 37),Z3619,(R Z270 u5 5)⟩,⟨Z777,(R u57 Z2490 57),Z3956,Z777⟩,⟨Z1212,Z2771,Z4087,Z1212⟩,⟨Z1550,(R u57 Z3106 57),Z1550,Z1550⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3787,(R u71 Z366 71)⟩,⟨Z868,Z2594,Z3978,Z868⟩,⟨(R u91 Z1373 91),Z2824,Z4118,(R u91 Z1373 91)⟩,⟨Z1589,(R Z3180 u64 64),Z1589,Z1589⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R u110 (R u106 Z2367 106) 110),Z3868,(R (R Z598 u74 74) u108 108)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u60 Z2656 60),Z4002,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u90 Z1432 90),Z2866,Z4146,(R u90 Z1432 90)⟩,⟨Z1654,Z3293,Z1654,Z1654⟩⟩,⟨⟨(R u7 Z725 7),Z2418,Z3927,(R u7 Z725 7)⟩,⟨(R u71 Z1165 71),(R u101 Z2732 101),Z4058,(R u71 Z1165 71)⟩,⟨Z1515,(R u57 Z2918 57),Z1515,Z1515⟩,⟨(R u98 Z1845 98),Z3382,(R u98 Z1845 98),(R u98 Z1845 98)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R u101 (R u71 Z2000 71) 101),Z3670,(R u7 Z315 7)⟩,⟨Z790,(R u121 Z2516 121),Z3961,Z790⟩,⟨Z1224,Z2784,Z4101,Z1224⟩,⟨Z1557,(R u57 Z3118 57),Z1557,Z1557⟩⟩,⟨⟨(R (R (R (R u73 Z436 73) u74 74) u89 89) u105 105),(R u60 (R u44 Z2231 44) 60),Z3827,(R (R (R (R u73 Z436 73) u74 74) u89 89) u105 105)⟩,⟨Z917,(R Z2641 u123 123),(R Z3984 u84 84),Z917⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2833,Z4123,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R u91 Z1597 91),(R Z3206 u122 122),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u73 Z644 73),(R u110 (R Z2379 u102 102) 110),Z3876,(R u73 Z644 73)⟩,⟨Z1103,(R u60 Z2662 60),Z4007,Z1103⟩,⟨(R Z1495 u89 89),(R Z2885 u64 64),Z4151,(R Z1495 u89 89)⟩,⟨Z1658,Z3300,Z1658,Z1658⟩⟩,⟨⟨(R u71 Z748 71),Z2434,(R Z3940 u84 84),(R u71 Z748 71)⟩,⟨(R u71 Z1172 71),(R u101 Z2742 101),Z4063,(R u71 Z1172 71)⟩,⟨Z1528,(R u121 Z2939 121),Z1528,Z1528⟩,⟨(R u37 Z1875 37),Z3458,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 Z1896 101),Z3515,(R u7 (R u1 Z101 1) 7)⟩,⟨Z764,(R u110 Z2463 110),Z3948,Z764⟩,⟨Z1195,Z2758,Z4071,Z1195⟩,⟨Z1535,(R u60 (R u57 Z3000 57) 60),Z1535,Z1535⟩⟩,⟨⟨(R u71 Z322 71),Z2054,Z3760,(R u71 Z322 71)⟩,⟨Z800,(R Z2562 u34 34),Z3969,Z800⟩,⟨(R u90 Z1325 90),Z2794,Z4108,(R u90 Z1325 90)⟩,⟨Z1581,(R u121 Z3142 121),Z1581,Z1581⟩⟩,⟨⟨(R u91 (R u73 Z535 73) 91),(R u110 (R u101 Z2304 101) 110),Z3858,(R u91 (R u73 Z535 73) 91)⟩,⟨Z992,Z2647,(R Z3992 u84 84),Z992⟩,⟨Z1411,Z2841,Z4130,Z1411⟩,⟨(R Z1631 u64 64),Z3257,(R Z1631 u64 64),(R Z1631 u64 64)⟩⟩,⟨⟨(R u110 Z687 110),Z2394,Z3882,(R u110 Z687 110)⟩,⟨Z1126,Z2674,Z4013,Z1126⟩,⟨Z1502,Z2908,Z4157,Z1502⟩,⟨Z1787,(R Z3311 u124 124),Z1787,Z1787⟩⟩⟩,⟨⟨⟨Z185,(R u37 (R u7 Z1962 7) 37),Z3615,Z185⟩,⟨Z772,(R u110 Z2477 110),Z3953,Z772⟩,⟨Z1200,Z2766,Z4075,Z1200⟩,⟨(R u90 Z1543 90),(R u57 Z3011 57),(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z2060 u102 102),Z3783,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z804,(R Z2567 u34 34),Z3974,Z804⟩,⟨(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),Z2808,Z4113,(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122)⟩,⟨(R u91 Z1585 91),(R u121 Z3150 121),(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R u110 (R u106 Z2361 106) 110),Z3862,(R (R Z595 u74 74) u108 108)⟩,⟨Z996,(R u60 Z2652 60),(R Z3997 u84 84),Z996⟩,⟨(R u91 (R u90 Z1421 90) 91),Z2856,Z4142,(R u91 (R u90 Z1421 90) 91)⟩,⟨Z1638,(R Z3262 u123 123),Z1638,Z1638⟩⟩,⟨⟨(R u7 Z713 7),Z2411,Z3901,(R u7 Z713 7)⟩,⟨(R u7 Z1148 7),Z2700,Z4053,(R u7 Z1148 7)⟩,⟨Z1509,(R u57 Z2914 57),Z4163,Z1509⟩,⟨(R (R Z1817 u67 67) u97 97),Z3335,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R u101 (R u71 Z1988 71) 101),Z3620,(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z778,(R u57 Z2493 57),Z3958,Z778⟩,⟨Z1217,Z2780,Z4089,Z1217⟩,⟨Z1553,(R u57 Z3110 57),Z1553,Z1553⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2221 u108 108) u123 123),Z3824,(R u71 Z367 71)⟩,⟨Z877,Z2615,Z3979,Z877⟩,⟨(R u91 Z1375 91),Z2829,Z4119,(R u91 Z1375 91)⟩,⟨(R u91 Z1592 91),(R (R Z3181 u46 46) u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨Z599,(R u110 (R u106 Z2368 106) 110),Z3873,Z599⟩,⟨(R (R Z1072 u69 69) u81 81),(R u60 Z2658 60),Z4003,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1447,(R Z2880 u64 64),Z4147,Z1447⟩,⟨Z1655,Z3294,Z1655,Z1655⟩⟩,⟨⟨(R u71 Z736 71),Z2420,Z3931,(R u71 Z736 71)⟩,⟨(R u71 Z1167 71),(R u101 Z2734 101),Z4059,(R u71 Z1167 71)⟩,⟨Z1516,(R u57 Z2919 57),Z1516,Z1516⟩,⟨(R u98 Z1860 98),Z3384,(R u98 Z1860 98),(R u98 Z1860 98)⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z2025,Z3689,(R u7 Z316 7)⟩,⟨Z791,(R u121 Z2519 121),Z3964,Z791⟩,⟨Z1228,Z2786,Z4103,Z1228⟩,⟨Z1562,(R u121 Z3132 121),Z1562,Z1562⟩⟩,⟨⟨(R u91 (R u73 Z522 73) 91),(R u60 (R u44 Z2233 44) 60),Z3828,(R u91 (R u73 Z522 73) 91)⟩,⟨(R Z938 u27 27),(R Z2642 u123 123),(R Z3987 u84 84),(R Z938 u27 27)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2834,Z4124,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u91 Z1598 91),Z3211,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R Z649 u69 69),Z2382,Z3877,(R Z649 u69 69)⟩,⟨Z1108,(R u60 Z2664 60),Z4009,Z1108⟩,⟨(R Z1496 u89 89),Z2896,Z4152,(R Z1496 u89 89)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3304,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z749 71),Z2435,Z3941,(R u71 Z749 71)⟩,⟨Z1182,(R u101 Z2745 101),Z4064,Z1182⟩,⟨(R u90 Z1531 90),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u37 Z1879 37),Z3469,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
