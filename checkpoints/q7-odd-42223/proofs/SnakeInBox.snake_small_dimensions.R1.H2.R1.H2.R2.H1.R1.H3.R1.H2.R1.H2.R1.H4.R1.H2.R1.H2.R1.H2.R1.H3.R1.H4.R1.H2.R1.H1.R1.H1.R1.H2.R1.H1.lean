import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2446302 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 56627600613411) (lf 7969930299079227113608) (lf 2023639)) (node (lf 11879587985) (lf 8707709976289488486540) (lf 8191327264458147414166) (lf 3522857)) (node (lf 118208171548823) (lf 30239992635415) (lf 122060556402848) (lf 3375481)) (node (lf 14966579355) (lf 1432179320012783646) (lf 7449960547) (lf 14966579355))) (node (node (lf 11074183301) (lf 1384489) (lf 14027432077) (lf 761917)) (node (lf 15944596496403) (lf 16040452267) (lf 119311441764553) (lf 3359035)) (node (lf 88520954929301) (lf 12416639157) (lf 1876069) (lf 92369177608216)) (node (lf 10805780625) (lf 12819341489) (lf 130307497500845) (lf 10805780625))) (node (node (lf 92919001391241) (lf 97318121808009) (lf 5704933395) (lf 3326211)) (node (lf 99516071190675) (lf 3959857203) (lf 14967070875) (lf 3195219)) (node (lf 102815008792731) (lf 105015911211163) (lf 56631493189671) (lf 1376296)) (node (lf 55528088969251) (lf 11953940565911115702276) (lf 811091) (lf 55528088969251))) (node (node (lf 1302673) (lf 129204361715875) (lf 119311307415701) (lf 3358995)) (node (lf 7822122132367603810436) (lf 33538661720085) (lf 1826911) (lf 3391845)) (node (lf 6936696433977169445004) (lf 4094074925) (lf 7047274597) (lf 116561655005256)) (node (lf 125905692565667) (lf 14362935495) (lf 1859795) (lf 125905692565667)))) (node (node (node (lf 10872832132) (lf 30239724199971) (lf 8560262142083443753096) (lf 16577650871)) (node (lf 1204243) (lf 7449485359) (lf 9076798001593970114710) (lf 3309873)) (node (lf 118209782210711) (lf 11437512784544503578646) (lf 1859683) (lf 3473785)) (node (lf 1318945) (lf 1564859) (lf 15906726059) (lf 1318945))) (node (node (lf 22541666164741) (lf 57727112224777) (lf 15906611405) (lf 16846151871)) (node (lf 46731190509587) (lf 26941189365801) (lf 119311441666201) (lf 3277119)) (node (lf 88520954912905) (lf 101717107875993) (lf 13134568226422340206660) (lf 109961363914776)) (node (lf 1335331) (lf 12685025441) (lf 1957999) (lf 1335331))) (node (node (lf 756688309946753156) (lf 8560081976655523119240) (lf 14295916691) (lf 3449251)) (node (lf 117110136283283) (lf 3691405347) (lf 6241869909) (lf 3490133)) (node (lf 837756402579759250) (lf 9224227824150620029082) (lf 108203214782563847118569510) (lf 109963242962996)) (node (lf 24741763391493) (lf 117111478853765) (lf 2023669) (lf 24741763391493))) (node (node (lf 1187857) (lf 1417261) (lf 9003002018649834406036) (lf 3375385)) (node (lf 30238247673875) (lf 11363464594523139899412) (lf 1826975) (lf 3539301)) (node (lf 8117414157133615890572) (lf 12685107373) (lf 57731273269289) (lf 126458065109076)) (node (lf 99517145063557) (lf 57729259986953) (lf 16443547861) (lf 99517145063557)))) (node (node (node (lf 4630585349) (lf 127005338443943) (lf 1925339) (lf 2056427)) (node (lf 10134659219) (lf 7449600047) (lf 5973401673) (lf 3473717)) (node (lf 963870386419859607) (lf 105015642841255) (lf 7181492323) (lf 3219847)) (node (lf 10805829789) (lf 1564847) (lf 1941613) (lf 10805829789))) (node (node (lf 40134926016521) (lf 10920940892388331913224) (lf 1712209) (lf 137455464071358)) (node (lf 29138736029701) (lf 11879702701) (lf 14564270233) (lf 3342661)) (node (lf 7969822190145161576596) (lf 12416524441) (lf 9003074085041039229124) (lf 1245208)) (node (lf 87650737709102135901454371) (lf 104466222547104) (lf 16040911023) (lf 87650737709102135901454371))) (node (node (lf 24740957888517) (lf 1400875) (lf 51133264076869) (lf 3178761)) (node (lf 99516071190661) (lf 12148170915) (lf 6241820701) (lf 3473751)) (node (lf 1286173) (lf 1548349) (lf 131407143297191) (lf 102266795671606)) (node (lf 55528088969221) (lf 125908377182341) (lf 2007219) (lf 55528088969221))) (node (node (lf 5436088337) (lf 130304007577771) (lf 48934106587207) (lf 3522845)) (node (lf 47832446984211) (lf 103915996881045) (lf 14967087321) (lf 3539303)) (node (lf 2080595991) (lf 12685058221) (lf 7047028777) (lf 1867876)) (node (lf 125906229502117) (lf 119310502125765) (lf 2023543) (lf 125906229502117)))) (node (node (node (lf 11074084997) (lf 819750800968704162) (lf 7315497029) (lf 16846119099)) (node (lf 12013723795) (lf 12819243183) (lf 48933972287513) (lf 3408183)) (node (lf 10330573015638421454868) (lf 9076653869361651925142) (lf 15369789603) (lf 3441021)) (node (lf 10805813401) (lf 12819325103) (lf 7315693645) (lf 10805813401))) (node (node (lf 92918464454789) (lf 97318121824393) (lf 114912656949392) (lf 3195139)) (node (lf 46731190509573) (lf 11879653521) (lf 104576584825608357357961242) (lf 3490121)) (node (lf 1269787) (lf 94905178124558541550665754) (lf 9003074083391570215076) (lf 1277980)) (node (lf 8338730055520019054755) (lf 55531042054213) (lf 974899) (lf 8338730055520019054755))) (node (node (lf 112711552966797) (lf 10994736874783114616866) (lf 12544200349672429617172) (lf 3244303)) (node (lf 117108525670533) (lf 12282388627) (lf 14832804045) (lf 3162463)) (node (lf 103914386186389) (lf 33539064438813) (lf 9076843046387410583718) (lf 126456051843126)) (node (lf 88255274414894044026257412) (lf 56630687899719) (lf 2023603) (lf 88255274414894044026257412))) (node (node (lf 14026940557) (lf 130304812884133) (lf 103367511432038939215151126) (lf 3522851)) (node (lf 87421443301523) (lf 9002839869819446395028) (lf 14832836817) (lf 3359091)) (node (lf 12819112095) (lf 851282596235411612) (lf 128108474212521) (lf 12819112095)) (node (lf 8412490009117514285188) (lf 128106595131529) (lf 7986798679) (lf 8412490009117514285188))))) (node (node (node (node (lf 1204357) (lf 30239724216359) (lf 8560226109437932765320) (lf 2023607)) (node (lf 14027071633) (lf 8707709976289488437388) (lf 9076798002144061571222) (lf 3309867)) (node (lf 118209782161559) (lf 34638307581975) (lf 122060556337312) (lf 3408249)) (node (lf 12819095703) (lf 12819325111) (lf 8255299691) (lf 12819095703))) (node (node (lf 13221666949) (lf 22542605918217) (lf 14832738501) (lf 7315628093)) (node (lf 29138736029715) (lf 12819226791) (lf 119311441764505) (lf 3391803)) (node (lf 119307280507029) (lf 101717107974297) (lf 57731139264549) (lf 98966247473176)) (node (lf 10805780625) (lf 12819341473) (lf 130307833233580) (lf 10805780625))) (node (node (lf 110511187435657) (lf 128104984289417) (lf 12470404365078758055954) (lf 3350935)) (node (lf 117108257235091) (lf 3557187619) (lf 14698569883) (lf 3375445)) (node (lf 102814874558611) (lf 102816351084699) (lf 108203214782563847118798918) (lf 1409068)) (node (lf 29140078338083) (lf 117111747322053) (lf 811059) (lf 29140078338083))) (node (node (lf 1433745) (lf 837765199746654370) (lf 121510330671253) (lf 3178773)) (node (lf 7822230218758660702340) (lf 1387141674136125476) (lf 192420910940190) (lf 3424613)) (node (lf 8117288054694580748428) (lf 4094074909) (lf 57731273498665) (lf 117661166649416)) (node (lf 125906229436579) (lf 15436677319) (lf 1859763) (lf 125906229436579)))) (node (node (node (lf 1089541) (lf 96218610196643) (lf 876635) (lf 206716105719896)) (node (lf 1812111379) (lf 7449468971) (lf 1777753) (lf 3375413)) (node (lf 819742003801809042) (lf 11437512780695877238806) (lf 6913040483) (lf 3506553)) (node (lf 18144022470681) (lf 12819292335) (lf 16846282987) (lf 18144022470681))) (node (node (lf 40134925950981) (lf 10920940892388331929636) (lf 14832738445) (lf 16577716415)) (node (lf 15944596496389) (lf 26941055115281) (lf 14564368585) (lf 3350935)) (node (lf 119309428007061) (lf 12416622761) (lf 13134568226422340206628) (lf 116558433779736)) (node (lf 2617548835) (lf 855787295642878112) (lf 201218077835310) (lf 2617548835))) (node (node (lf 900803498022609028) (lf 8560118005452542083208) (lf 14698569875) (lf 3482023)) (node (lf 86321931657349) (lf 3691405331) (lf 51133398294557) (lf 3539285)) (node (lf 981871590655615122) (lf 9224227824150619963546) (lf 131407277777063) (lf 116560312827956)) (node (lf 55528357437477) (lf 125907571875973) (lf 2056437) (lf 55528357437477))) (node (node (lf 2214731785) (lf 59926672416811) (lf 9002984002601856041108) (lf 3408153)) (node (lf 30238650343447) (lf 1387141674136010772) (lf 14967070935) (lf 3359079)) (node (lf 2214846487) (lf 12685107357) (lf 7047258185) (lf 1736788)) (node (lf 125906229469349) (lf 57729259970569) (lf 16443547829) (lf 125906229469349)))) (node (node (node (lf 2483200005) (lf 127005875314855) (lf 15705260236) (lf 2056411)) (node (lf 10403094675) (lf 91277957943850287122169894) (lf 48934106505241) (lf 3506485)) (node (lf 963870386419851410) (lf 105015642742935) (lf 6913024035) (lf 3375485)) (node (lf 10805829785) (lf 1564831) (lf 7315742821) (lf 10805829785))) (node (node (lf 40134926082057) (lf 97318121824421) (lf 14027432137) (lf 137454927200446)) (node (lf 46730922074117) (lf 11879702697) (lf 977398781112287384) (lf 3211591)) (node (lf 7969822186296669536392) (lf 833265998702641304) (lf 9003074085041039229092) (lf 94568469331996)) (node (lf 11208532131) (lf 104465954111648) (lf 131407344877742) (lf 11208532131))) (node (node (lf 95118293082253) (lf 32438747504683) (lf 12544200349672429731908) (lf 3227913)) (node (lf 117108257235077) (lf 12148170899) (lf 14832853205) (lf 3490135)) (node (lf 85837127663781805736280084) (lf 33539064504365) (lf 9076870068535266394310) (lf 109963377180726)) (node (lf 29140078338053) (lf 954875284611965060) (lf 2056439) (lf 29140078338053))) (node (node (lf 5436219409) (lf 103915460059277) (lf 48934106587159) (lf 3178785)) (node (lf 47832447049751) (lf 6936804533563976614036) (lf 14967087313) (lf 3285391)) (node (lf 4228112407) (lf 12685058205) (lf 128108608659657) (lf 1884262)) (node (lf 125905692565637) (lf 128107668906183) (lf 974951) (lf 125905692565637)))) (node (node (node (lf 13221568645) (lf 1035923583082487970) (lf 14027432133) (lf 1007709)) (node (lf 12013756563) (lf 16040468655) (lf 5973385241) (lf 3473719)) (node (lf 10330573011789929414664) (lf 9076626847213796245654) (lf 15772475619) (lf 3473789)) (node (lf 10805813393) (lf 12819292335) (lf 7315693613) (lf 10805813393))) (node (node (lf 92919001325701) (lf 128104984289447) (lf 1728595) (lf 3227907)) (node (lf 46732801187861) (lf 797232803100295312) (lf 14967087323) (lf 3195211)) (node (lf 32437673631771) (lf 94905178115550791936065562) (lf 9003074085041038983332) (lf 100066832859176)) (node (lf 1351717) (lf 46734143692805) (lf 1007715) (lf 1351717))) (node (node (lf 774704907479523460) (lf 102816082665643) (lf 121510330785941) (lf 3260687)) (node (lf 117110136348821) (lf 12550824099) (lf 14832803997) (lf 3318163)) (node (lf 121508719730843) (lf 4094124077) (lf 9076870068535266164902) (lf 1490998)) (node (lf 99517145063587) (lf 179226167279687) (lf 2056419) (lf 99517145063587))) (node (node (lf 10805715081) (lf 130304812884109) (lf 103367511405016791359471638) (lf 3178789)) (node (lf 100615582834835) (lf 9002857884217955877012) (lf 14832771233) (lf 3424627)) (node (lf 14966595743) (lf 1564735) (lf 128108541542600) (lf 14966595743)) (node (lf 8412526040113556504708) (lf 128107668971721) (lf 7986798647) (lf 8412526040113556504708))))) (node (node (node (node (lf 1335429) (lf 56628003282983) (lf 8560262138234951729288) (lf 16577781975)) (node (lf 14027202705) (lf 1433647) (lf 9076770979996205891734) (lf 3359023)) (node (lf 100615985488019) (lf 11437260579116744491030) (lf 122060287901856) (lf 3424633)) (node (lf 14966579351) (lf 12819325103) (lf 7449960491) (lf 14966579351))) (node (node (lf 13221798021) (lf 57727112241189) (lf 15906480325) (lf 1711434935858593852)) (node (lf 46730922074131) (lf 16040452263) (lf 14564384969) (lf 3522875)) (node (lf 88520954929289) (lf 12416639145) (lf 59930430971973) (lf 100065759117336)) (node (lf 1319065) (lf 12819308721) (lf 130307833036972) (lf 1319065))) (node (node (lf 110512261177481) (lf 6789194545579406164104) (lf 14430150867) (lf 3391749)) (node (lf 99516339626131) (lf 3557187603) (lf 9224371956933029675162) (lf 3391829)) (node (lf 120407060603027) (lf 7010609527555859234970) (lf 108203214782563847118798886) (lf 100067638165556)) (node (lf 55528357404707) (lf 125907840344261) (lf 679987) (lf 55528357404707))) (node (node (lf 1433759) (lf 1053937981860438178) (lf 9003002018649834406084) (lf 3227927)) (node (lf 7822230220957683957892) (lf 1387141674136125460) (lf 1827035) (lf 3457381)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 7047274569) (lf 126457259802696)) (node (lf 99517413531813) (lf 15436792007) (lf 1728691) (lf 99517413531813)))) (node (node (node (lf 1409359877) (lf 127004935774371) (lf 181426532859980) (lf 1007675)) (node (lf 5570224147) (lf 4228243495) (lf 5973401685) (lf 3391797)) (node (lf 963857191877664914) (lf 11437512784544503480342) (lf 7181475939) (lf 3539321)) (node (lf 18143888220177) (lf 12819292319) (lf 16040943787) (lf 18143888220177))) (node (node (lf 22541666230281) (lf 10920940888539839889416) (lf 15906480269) (lf 137455464202462)) (node (lf 29139004497941) (lf 1369121227842879504) (lf 14564368537) (lf 3547567)) (node (lf 6789122479188201341064) (lf 12416622745) (lf 13134550210374361710628) (lf 117657945423896)) (node (lf 6644080675) (lf 104466222612656) (lf 16040943847) (lf 6644080675))) (node (node (lf 900812294115631236) (lf 8560118009301034123400) (lf 981902380739747986) (lf 3514795)) (node (lf 99516339658901) (lf 12282405043) (lf 6241820749) (lf 3359063)) (node (lf 981886983818403986) (lf 9224218816401005428890) (lf 128108608413863) (lf 117659824472116)) (node (lf 29139809902597) (lf 125908377247941) (lf 2007267) (lf 29139809902597))) (node (node (lf 3288473609) (lf 59926403964965) (lf 9003002017000365523092) (lf 3490073)) (node (lf 47830836387863) (lf 103915996995749) (lf 14967070879) (lf 3408231)) (node (lf 4228128799) (lf 103916399665325) (lf 7047258153) (lf 126458199326806)) (node (lf 125905424130181) (lf 99135754527527676485877768) (lf 16443416757) (lf 125905424130181)))) (node (node (node (lf 78582687194285503361908741) (lf 127005875298467) (lf 1679437) (lf 2056379)) (node (lf 14161191059) (lf 11879702699) (lf 5973401625) (lf 3522869)) (node (lf 1253401) (lf 7010591510958326464662) (lf 15504023779) (lf 3391869)) (node (lf 1319071) (lf 105015911309487) (lf 59930565189677) (lf 1319071))) (node (node (lf 9740205143287027277828) (lf 101716168335525) (lf 14027432081) (lf 135255903944894)) (node (lf 46732801155093) (lf 11879686313) (lf 6376104027) (lf 3227975)) (node (lf 7969822190145161576584) (lf 1531963) (lf 8707908163813707907236) (lf 102265050841116)) (node (lf 11476967587) (lf 103366442483872) (lf 974947) (lf 11476967587))) (node (node (lf 112710479126669) (lf 32438613270563) (lf 12544200349672429731860) (lf 3162383)) (node (lf 117110136316053) (lf 12550856883) (lf 14832853149) (lf 3539287)) (node (lf 85837127663781805736230924) (lf 33539064504349) (lf 9076870068535266394278) (lf 116560447045686)) (node (lf 55528894341157) (lf 1026932878649892996) (lf 2023651) (lf 55528894341157))) (node (node (lf 9731940489) (lf 130304007577765) (lf 48934106488855) (lf 3326241)) (node (lf 10256777031044749778962) (lf 9002857885867424759972) (lf 14967087265) (lf 3309935)) (node (lf 6375858207) (lf 12684992669) (lf 128108608659625) (lf 6375858207)) (node (lf 125906229436549) (lf 128107132035269) (lf 974935) (lf 125906229436549)))) (node (node (node (lf 11074117765) (lf 1035927981531660455) (lf 14832771277) (lf 1007677)) (node (lf 14161240211) (lf 11745452199) (lf 5973286937) (lf 3506487)) (node (lf 10330573015638421454856) (lf 9076653869361651826838) (lf 15504007331) (lf 3539325)) (node (lf 10805813393) (lf 12819292319) (lf 7315497005) (lf 10805813393))) (node (node (lf 110511187370117) (lf 128104447402121) (lf 5839167571) (lf 3252619)) (node (lf 83418980732527781374738436) (lf 1466419) (lf 16846135515) (lf 3244363)) (node (lf 32437539397651) (lf 105016045559979) (lf 1892455) (lf 109962437656616)) (node (lf 24741763391523) (lf 55531042021381) (lf 1007699) (lf 24741763391523))) (node (node (lf 918828891648401540) (lf 102815948431523) (lf 121510599237829) (lf 3293455)) (node (lf 117110136283269) (lf 12550824083) (lf 14832738461) (lf 3514795)) (node (lf 121508719730837) (lf 4094124061) (lf 9076870067985174806694) (lf 126456320278586)) (node (lf 125905424130211) (lf 179227241021511) (lf 2056403) (lf 125905424130211))) (node (node (lf 11879456905) (lf 6936768500368374268044) (lf 103367511432038939215052822) (lf 3408169)) (node (lf 118207768879251) (lf 9002857885867424645268) (lf 122060556402896) (lf 3506547)) (node (lf 10671579287) (lf 34638576148527) (lf 128108541313192) (lf 10671579287)) (node (lf 1368103) (lf 128107132035209) (lf 7986667575) (lf 1368103))))) (node (node (node (node (lf 1335443) (lf 56628540153895) (lf 8560262142083443769480) (lf 16577781943)) (node (lf 7674638256168252833928) (lf 4228259887) (lf 9076798002144061472918) (lf 3211569)) (node (lf 118209782145171) (lf 11437512784544503578662) (lf 120960776274080) (lf 3449251)) (node (lf 8191210140627843104918) (lf 12819325087) (lf 16040960235) (lf 8191210140627843104918))) (node (node (lf 1122313) (lf 57727112241161) (lf 13758931085) (lf 16846282975)) (node (lf 29139004465171) (lf 1450033) (lf 14564384921) (lf 3211583)) (node (lf 119307817394327) (lf 12416639129) (lf 59930162274341) (lf 102264782405656)) (node (lf 1319057) (lf 12685090977) (lf 130307430383788) (lf 1319057))) (node (node (lf 110512261243017) (lf 8560118009301034123428) (lf 14698586323) (lf 3416479)) (node (lf 117108525670547) (lf 3959873587) (lf 1810525) (lf 3424597)) (node (lf 120409073885339) (lf 9224227824150620029098) (lf 108203214755541699262988326) (lf 102266661453876)) (node (lf 29140078370853) (lf 125908377215173) (lf 13651140118577370775602) (lf 29140078370853))) (node (node (lf 11678236816) (lf 1053944579064430763) (lf 8117540287063797563540) (lf 3326231)) (node (lf 1237015) (lf 1387137825643986964) (lf 1827031) (lf 3506533)) (node (lf 8117414157133615939724) (lf 12685107381) (lf 7047274537) (lf 1638472)) (node (lf 125905692598437) (lf 1646665) (lf 9224480056518695862450) (lf 125905692598437)))) (node (node (node (lf 2483101701) (lf 100617059377319) (lf 1925325) (lf 8255135803)) (node (lf 82814444134824463330082835) (lf 7449468967) (lf 48934106603545) (lf 3424565)) (node (lf 963870386017198226) (lf 93696104730988573316399126) (lf 6778806307) (lf 3187075)) (node (lf 1297054836638056464) (lf 1564855) (lf 9224444023324234498218) (lf 1297054836638056464))) (node (node (lf 40133852274697) (lf 10920940892388331929608) (lf 8707854109071898083468) (lf 137455464202430)) (node (lf 46731190542357) (lf 97318524526761) (lf 119311307448473) (lf 3227973)) (node (lf 7969714099905612644488) (lf 101716973658265) (lf 13134568226422339960868) (lf 126454038577176)) (node (lf 2886000675) (lf 104466222612640) (lf 16040943791) (lf 2886000675))) (node (node (lf 24740957921293) (lf 8560118009301034107016) (lf 1744981) (lf 3547567)) (node (lf 117108525703317) (lf 12550840499) (lf 51132995575837) (lf 3408215)) (node (lf 981886983952621714) (lf 9224227823600260169882) (lf 131407143526567) (lf 1474612)) (node (lf 55528894308389) (lf 125907840311429) (lf 2007251) (lf 55528894308389))) (node (node (lf 3288604689) (lf 97318390292621) (lf 9003002018649834291348) (lf 3522841)) (node (lf 47832447000599) (lf 103915996995733) (lf 14967038111) (lf 3457383)) (node (lf 6375612447) (lf 103916399599773) (lf 57731139051561) (lf 1753174)) (node (lf 99517413499013) (lf 99135754527527676485861384) (lf 134705476960436) (lf 99517413499013)))) (node (node (node (lf 10000343173) (lf 127005875364007) (lf 6241755205) (lf 16846250171)) (node (lf 10403111059) (lf 11879702695) (lf 5973385289) (lf 3359031)) (node (lf 48929945346057) (lf 9076653869361651925158) (lf 15772459235) (lf 3416479)) (node (lf 10805813401) (lf 12819325111) (lf 7315742765) (lf 10805813401))) (node (node (lf 9740205152083120300036) (lf 92919941079177) (lf 14027399313) (lf 3162371)) (node (lf 29139004465157) (lf 11879686289) (lf 6241869851) (lf 3342663)) (node (lf 7969822190145161560200) (lf 94905178124558541550665770) (lf 9003056068993060733092) (lf 126454307012636)) (node (lf 11476983971) (lf 1613893) (lf 974931) (lf 11476983971))) (node (node (lf 95118293049477) (lf 58827831877675) (lf 12544182333624451366932) (lf 3211535)) (node (lf 99516339626117) (lf 12282388643) (lf 121510733455517) (lf 3359067)) (node (lf 88521223397525) (lf 4094124085) (lf 8781695141208057757862) (lf 117659958689846)) (node (lf 55528357404677) (lf 1630279) (lf 2023635) (lf 55528357404677))) (node (node (lf 11879456909) (lf 130304812916909) (lf 103367511432038939215151174) (lf 3359011)) (node (lf 10256777044239291965458) (lf 9002857885867424759956) (lf 14967054497) (lf 3482023)) (node (lf 10805829783) (lf 103915996946589) (lf 128108608430249) (lf 10805829783)) (node (lf 6641602578041397330052) (lf 114912455598217) (lf 974903) (lf 6641602578041397330052)))) (node (node (node (lf 13221601413) (lf 1035927981531652258) (lf 15906513101) (lf 8255283293)) (node (lf 1220629) (lf 12819226795) (lf 14564384981) (lf 3522871)) (node (lf 10330573015638421438472) (lf 9076653868811560468630) (lf 15772442787) (lf 3383707)) (node (lf 1319069) (lf 12819341497) (lf 130307900350637) (lf 1319069))) (node (node (lf 110512261111941) (lf 101716705222821) (lf 6107603027) (lf 3293443)) (node (lf 86321931657363) (lf 3691421747) (lf 14832853147) (lf 3342667)) (node (lf 50031738724379) (lf 103916399583387) (lf 57731273252903) (lf 126455112319016)) (node (lf 29139809902627) (lf 11953940561512800755716) (lf 1007667) (lf 29139809902627))) (node (node (lf 148437157003280) (lf 129205167038635) (lf 121510599237781) (lf 3326223)) (node (lf 6641530511650192507012) (lf 1482805) (lf 995415378645057692) (lf 3375461)) (node (lf 121508719730829) (lf 33538661785629) (lf 1908841) (lf 1523770)) (node (lf 99517413499043) (lf 127008023060679) (lf 2056371) (lf 99517413499043))) (node (node (lf 14026940553) (lf 8707709976289488486564) (lf 9076798002144061571270) (lf 3457321)) (node (lf 100615985504407) (lf 1499191) (lf 999920078052524192) (lf 3252619)) (node (lf 12819095707) (lf 34638576148511) (lf 128108407095464) (lf 12819095707)) (node (lf 30239321546787) (lf 8560262142083443769540) (lf 2023655) (lf 30239321546787))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd63b885610ee5 0xc1a3bbc3c708c9 0x1de610385450b86 0xdd43bdc19f0761) (w 0x184430984128efb 0x1e0638b868c8eff 0x1c5c38147838e06 0x432186408f0b)) (q (w 0x1e1e324868e8c83 0x182a208c41109bd 0x191e32387898e06 0x103431d86ff0d79) (w 0x1c5c362478b8002 0x1e3e15f82e48f1b 0x1a443c8c6f70dc9 0x431e863a8f27))) (q (q (w 0x18e438886568c7b 0x7e23cac00100be 0x1a5a0fcc003000e 0x1c7c37547978e3e) (w 0x14ac2a286df0f33 0x17ec28581cb040e 0x1e6e22585e68dbf 0x1c523cec7970e01)) (q (w 0xb0417247158e2e 0x193632686c88f3f 0x115a3d0c7870e31 0x193c38647a3876e) (w 0x19a3d2c6950c16 0xb8a3d3c195034e 0x71c17147a983aa 0x17c321865e8f57)))) (q (q (q (w 0xc2a32fc6b70c87 0x1eb62fd85450b86 0x19423d7c0db05f5 0x17c01b86550e1e) (w 0x10f42688454806f 0x1be42e34651891a 0x1ece2b387648f63 0x1ed6061844908d1)) (q (w 0x19aa3dbc64d0d25 0x46c3dcc68d0e2e 0x1ef632786948f77 0x104a3b1c4950ec5) (w 0x15123dfc4dd09aa 0x111424147c1840e 0x1f163cc87008f87 0x1a7a382c7070e09))) (q (q (w 0x32417b469f8c9e 0x111424247c785a6 0x195c38886ba8f93 0x19a23e5c05f081a) (w 0x52a334c6970e3e 0x178c29b47cd8302 0xcbc0f5824a8f9f 0x69409a47d18af2)) (q (w 0x1c1c37147d38962 0x1f5606180088dc7 0x1d0a3ebc78d0e05 0x30417b47d9856a) (w 0x15623eec2d30fb7 0x180424147df87be 0x123421e84568fc3 0x14643ea846a8fc7))))) (q (q (q (q (w 0x11a23eac5e90bc2 0xb4417a47e5888e 0x1fa61c483488fcf 0x1b823f5c1db05e9) (w 0xacc03347ed8e2e 0x1b863c286e08fdf 0x1a42338c64f0ce1 0x83c12647858c96)) (q (w 0xe2c18a47f18566 0x1fd62ec831c8fe7 0x83c1c5c7f30716 0xe1e1c380668fe7) (w 0x1fde2fb82bf060d 0x1fe61c786030c5d 0x9123fdc2bf05cd 0x1ef417347fd8416))) (q (q (w 0x17a41e385368fff 0x1c6e37b871a9003 0x11aa401c5d30691 0x18541a748058892) (w 0x20263258708900f 0xc62405c5ff0c61 0xbea406c603073a 0x1454298480f83be)) (q (w 0x204e16d80089023 0x115a13fc25d04fd 0x83c03348158f6e 0x20661c18318902f) (w 0x206e12681b3049d 0x20761c8839300cd 0xd2c1a381431025 0xe66033825b0732)))) (q (q (q (w 0x4ba1c3c385070d 0x1774241481f8332 0x208e0a080669043 0x209627386010c61) (w 0xc62413c141030d 0x13a431848298c06 0xe561ca83469057 0x14ca35dc6bb0819)) (q (w 0xf1c298482d8a32 0xe5612d8394905f 0x1b1a40fc4b1103d 0x20c638c86c78e0e) (w 0x115a3c9c79305c5 0x2d424c82e50b8a 0x20d621e84789067 0x20de1f2857707c1))) (q (q (w 0x19a41cc50b0a55 0x11aa41dc0810536 0x145c298483d81a6 0x210607f8066907f) (w 0x17a40f683d10a6d 0xf1c2b985369087 0x1c3c33148458a2a 0x2f600080bd0c6e)) (q (w 0x1aa2331c1ed0495 0x18ca32dc65b0de6 0xd2412f81810b66 0x18542ec85ff068e) (w 0xae419883b28d53 0x12fc0a546f38342 0xd8417148478126 0xb541c183489093)))))) (q (q (q (q (q (w 0x213638f86cc9097 0xb8a427c0b505d5 0x81c11548518f06 0x174417e48538ac6) (w 0x81c18342f385e6 0x15cc2ac42fd8bf6 0x215628a860507be 0x14dc212801b07a5)) (q (w 0x7b442bc24b0a66 0xb043d548599086 0x16ec295485b86a6 0x1c64372885d8c4a) (w 0x1a3c34886490c96 0x217e1e585368c93 0x1192336c6dd0cd9 0x17742e583c30942))) (q (q (w 0x80c1be830690c3 0x21960e4823090c7 0x182a433c1250489 0x17cc24b88698aca) (w 0x21b605a845690d7 0x47a437c5750a65 0x40c18c48718066 0x14b42e0845690e7)) (q (w 0x21de35e840c90eb 0xbea083c1070635 0xcac17a487983e2 0x1f5c22a487b83d6) (w 0x1f5e2fa843d0c16 0x19fa43ec213062d 0x202433f464b8c96 0x21fe0c0814e9013)))) (q (q (q (w 0x172c283841b08c9 0x1e9417248818bba 0x2146428860a8f4b 0x19ba32bc65700bd) (w 0xdc417a464f8c9e 0x1b9638d86e48cdf 0x1c6e15b82b100cd 0x220e07785fd0611)) (q (w 0x1152442c1fd045d 0x19fa418c6251062 0x171422a467f8f0a 0x1e7a443c2e70f0b) (w 0x73c3fd479f86ae 0x3ac07487949113 0x223615f88489117 0x115243dc5eb10f5))) (q (q (w 0x1b94295488f8b7a 0x1b962df85c30c4a 0xfe600d83f90095 0x119e23385cf08dd) (w 0xbca237c0b5023d 0x179423545cf86e6 0xa0a448c5ed05f2 0x179417d48938b3e)) (q (w 0xbe244ac5ed08d6 0xc5418c82370b92 0x22662eb8464912f 0xb9244dc2bf0615) (w 0x103244ec11f0f72 0xcac17946bf8d7e 0xb943db8454913f 0x5c094804a8f6f))))) (q (q (q (q (w 0xc943f9412980f6 0x17fc28e85e68fe7 0x194e37f86529143 0x46a451c0e90235) (w 0x24408948a581de 0x2453c135026e 0xba231bc70f0c6e 0x932454c2c106ae)) (q (w 0x163413248ab808a 0x9c1db8408915b 0x19ac364846f08b2 0x1a3434987170dba) (w 0x11be2828189016a 0x139c07388350edd 0xc94318831909c2 0x1d041c186150c06))) (q (q (w 0x1c7c366875f0eb6 0xafc0e384550d86 0x1e7c15e85b90b8a 0xd8426382e505d6) (w 0x22c6273876e915f 0x182c2af84a508dd 0x1b7436484550b6e 0x1c0c24d80b50d26)) (q (w 0xcda237c68d0e2e 0xe24183875f035e 0x3dc2e5863106f6 0x46c28a816b0a62) (w 0xfac3b98001113a 0x126c1db85650776 0x1dbc300855f016a 0x46c073848281ef)))) (q (q (q (w 0xefc3b38011094a 0x18ec33286af01ee 0x103430086bd0dfe 0x126c45887710ede) (w 0x166c2ce8597016a 0x10fc30586250b22 0x16dc2de843d0882 0x116422a843b0b8a)) (q (w 0x19ac38187190d92 0x1c1c36e86970d42 0x1a3c349871f0e2e 0x131c457868b0d1a) (w 0x3de05a849b06c2 0x5ae2dc85b70f6d 0x8b201fc03f0cc5 0x16c42aa43eb804e))) (q (q (w 0x166c3b8440d8422 0x198e21e847a8c77 0x14ee29d85cd0a69 0xeca208c40f0821) (w 0x1af619886af903a 0x18543bf84dd06f1 0x18d42e98632913b 0x1af402080868c67)) (q (w 0xed41c4837902be 0xb7c0d283310766 0x1414274806682bf 0x16ca457c48b0c6b) (w 0xde420886151016 0x16b4209480b8c66 0x213438048b38c66 0xf64435847b116b))))))) (q (q (q (q (q (q (w 0x1d9c3b78773087a 0x22dc0738186916f 0x16cc2c586310be2 0x137426a815b1166) (w 0x19c1d786331016 0x9a422782df103a 0x18d425884f1094e 0x57c15c82b3115e)) (q (w 0x1cc413481a50662 0x2074318415b81ee 0x1f4c080806682bf 0x1af421c82b3008e) (w 0x1f4e198841d09f6 0x4dc1c4815d06f1 0xae402086f3076a 0x13e427d83310fa6))) (q (q (w 0x4dc0ae880a8fa7 0x20741598047075e 0xcc420e86bd0872 0x18402088a68d7b) (w 0x9a416f83310d7a 0x13ec13482df0fa6 0x56c39884f309f2 0x4d20adc0f7089e)) (q (w 0xe7403346bd8206 0x84c2d947d38736 0x18c42ef858b062e 0x1fba2c5c6030c66) (w 0x13a41d9880b8572 0x1e9c1d748a789ea 0xc5c26e820f06f2 0x18c42ef86150efe)))) (q (q (q (w 0x180c1c78325114e 0x56e13482df02b6 0x992453c0f70e61 0x39416a834f000a) (w 0x2441bc8411108e 0x1f409b813502ba 0x13c4274829b0c6a 0x180c318862f09e6)) (q (w 0xc9c0d283af0766 0xb7c44e44f1871e 0xe3c1d784f104d2 0x113c16f81a5064e) (w 0x1cf2278c8a704d2 0x159439f473d8f66 0x1eaa39ec73d0ae2 0x1924171473f857e))) (q (q (w 0xaa432f47b38dca 0x8b41ed817300da 0xbf42a4830b0456 0x17dc305848d040e) (w 0x157c1db83fe8cbf 0x11dc428845307ae 0x1384273876f091a 0x159c32f48478a0a)) (q (w 0x18c42d485ff0ee6 0x12c442384f30c66 0x71c2fb84c707ce 0x1c7c37586cd0d2e) (w 0x1c5c381867d0d16 0x1a4c36e86c90d1a 0x214232fc2bf0f56 0x57a33ec571092e))))) (q (q (q (q (w 0x141420e84370efe 0x197a375c60109ce 0x107421b877f103a 0x1bac3b7843d108e) (w 0x69433e87670962 0x1b7436686c90e62 0x1eac34586930e3e 0x17dc1b084c7038e)) (q (w 0x13c43ad8741057e 0x1fba07bc0f702b6 0x56e1d783b50306 0x392278c18300cd) (w 0x3fc40b40e58042 0x115232fc319062e 0x145429a47ef887a 0x19fc115453583ce))) (q (q (w 0x1b142b386468cff 0xedc0f384530e82 0xc2a323c5310a66 0x1c7c40f869701ce) (w 0x1c0410387390e62 0x1d0404f80bb016a 0x15e41fe87d70c16 0x17fc3b986470abe)) (q (w 0x10f424685d50b92 0x1dfc40e876f0c62 0x13cc20e84370dd6 0x17dc26384fb09f2) (w 0x20843184647857e 0x1cc40d286ea902f 0x122c246849b0ede 0x11bc1b182e4903f)))) (q (q (q (w 0x67c3988739016a 0x139c25286eb034a 0x101a237c2bf098e 0x11ec08d83d7004e) (w 0x1c7c38b86cd0cd6 0x11542af86c30d8a 0x17dc05a80ef0fae 0x10c1cc4821887a)) (q (w 0x101c39c86150796 0xd441b1875f07fe 0x11dc172879f07ae 0x1c7c36e86cd0d26) (w 0x11542af86c30d92 0x10f415f85f70fae 0xec21ccc8210e62 0xf2e40e80670562))) (q (q (w 0x10c02982b7010d 0x2ec39c83750796 0x141427084e90732 0x131c4108731034a) (w 0xe66237876f103e 0x3c111806b006d 0x46c173828d02ea 0x220c18588350232)) (q (w 0x1a5c366866b0d26 0x1b2438f87170dba 0x3bc22a86c30d8a 0xe642588731016a) (w 0x131c237876f087a 0x207c15f85f707ce 0x88e306875e806f 0xd8c05d834f1062)))))) (q (q (q (q (q (w 0x13542d987390542 0x10f42ec85ff097e 0x1dbc31886330826 0x1dfc40e85910b3e) (w 0x107421b86470dd6 0xdc27d84f909e6 0x171a01bc4c7103e 0xb9c17285230c3a)) (q (w 0x1c7c36e86f90d26 0x1f5c22a86c30d92 0xe6621e82bf0bee 0xd2c15882b71045) (w 0xdd41c4825f0efa 0x15b40e7885084bf 0xed2203c2bf0bee 0x1d043ec84f38662))) (q (q (w 0x97c3af8357080e 0xdd40cf877f0826 0x1ce439884dd09aa 0x97e07b80bb016a) (w 0x129437584fb08dd 0x207c12f83990ede 0xde01b84c70ee2 0x11642de85250c49)) (q (w 0x1c64364860b08aa 0x1c5c38386dd0e06 0xb94346868f0d26 0x1baa12fc2bf0bee) (w 0x2ec12f4399894a 0xdc3a1446f86c6 0xec201bc75b01ee 0x1d5a27cc3690712)))) (q (q (q (w 0xd2227dc5f50bee 0xbf2291c4bd097e 0x177c1a245bd857e 0x196c02f43458696) (w 0xf7c243434b8702 0x175c243461d8c0a 0x1aa441544818902 0x16b431744878c2a)) (q (w 0x195438786728c8f 0x121c1e5465580be 0x196e1c48369090f 0x196a34bc3890ef9) (w 0x67c34b82b1056e 0x1b361ab84068d53 0x14c0dd88930ee1 0x1efc40e867d080e))) (q (q (w 0xdd43af874106ae 0xafc2fb84970d52 0x79c14146eb8efa 0x97c02987710b3e) (w 0xd5c3df80b5103a 0x1bac198875f0e62 0x1df424b86a9098e 0x97e1ba819f076a)) (q (w 0x17fc2c3857d0a65 0x6ec3b885d50b92 0x19f420386310c66 0x1efc40e861109d2) (w 0x1d7c3a083cb06ae 0xafc12f82b5056e 0x1aa41ba819f0bee 0x97e3ad8767092e))))) (q (q (q (q (w 0x96c141c5d9068d 0xec427a87a70c62 0xf2e1b483890c2a 0xac415b87a70cb5) (w 0xd5c39a43cb8796 0x14d43a0465b86c6 0x157c2b88591076e 0x182c31284590ee6)) (q (w 0x1c0c38c86c910d6 0x1a4c38b87070dba 0xb943b8868d0d1e 0x183424b80bb08de) (w 0x196c3af87670e72 0x131c2fb82bf0796 0xde01b825f0eb6 0x1d0a12fc56b0c15))) (q (q (w 0x18ba01bc0f7006e 0x185c2c385890506 0xf2e0e787708507 0x1df2237c047026d) (w 0x1dfc415467d871e 0x1374346c0670c06 0x19f415882b7071e 0xe3c1d9467d806e)) (q (w 0x1aa60d283270d1f 0x83c375c5df062d 0xa0237cc58b0c62 0x137c12d84290856) (w 0xb541d885230f4e 0x1e14172452386d2 0x1c5c34a86c50e6b 0x1a5638687030d5a)))) (q (q (q (w 0x12ee25e84bb0c61 0x1cb225ec6950c15 0x123424d850509ce 0x10f43b746c58916) (w 0x1b243b384550732 0x1a4c30586dd0ae2 0x2d4172816b0d2a 0x1d7c39887410582)) (q (w 0x12ec26f841d0d8a 0x131c1d983250c06 0x1aa41c785230cb6 0xe9c1404399889e) (w 0x1e9c15282a1062e 0x177c26f84290856 0x180c31986310976 0x113c1c7839909ea))) (q (q (w 0xe662ef86308503 0x3fc30184e9101a 0xadc1c7832700ce 0x121a26fc2810562) (w 0xa0415882b7071e 0x42418c448786d2 0x126c39645238c12 0x65403346a9891a)) (q (w 0xa0415882b7090e 0x172c2988770890f 0x18c42af856d0bb6 0x5ac34a84e90c16) (w 0x2d403384230852 0x1d04301868d0936 0xe3c243865b0e62 0xad415882b709be)))))))) (q (q (q (q (q (q (q (w 0xdc263867d0502 0xd1a01bc0f70e86 0x9741a340f78c2e 0xa0638f87b082d7) (w 0x6e2243c5710c15 0x1c7c35044df8a32 0x19f635686a48cb7 0x1a3638487910a5d)) (q (w 0x8b2350c56d0ee1 0xe412246a5840e 0x18e631c80008d8b 0x11e2364c13902cd) (w 0x1402384c43d01de 0x142c2a2477d89ce 0x1ec615088ac8f0b 0x21123dfc5ed0f8d))) (q (q (w 0x11c3e847c78bd2 0x1fc619287f08fa3 0x20e21cac2d50729 0x15d429a45618ac2) (w 0x10362ff840c8a6b 0x1c22406c4d91101 0x158c36f4709891e 0x1f5e24687d68dbf)) (q (w 0x232fc3290cbd 0x191400a40018c7e 0x18fe32c805e802b 0x23a02fc65d00bd) (w 0x19dc0d8408f8cc2 0x6c633c81b08c8b 0x110a149c6850525 0x1b5c25c44438d82)))) (q (q (q (w 0x196637d85c68973 0x23a2e3c6fd0b8d 0x1c7c322408f8e3e 0xa4e38f82928c8b) (w 0x1bba25cc71f0971 0x1b7435c465d8dee 0x19de36e86d28cc3 0x5233cc7170d45)) (q (w 0x1c1c32c40158e2e 0x1a0635686808cb3 0x1b620d8c6ad0361 0x1c4431c46858e1e) (w 0x1a8e38886ba8c73 0x1ad2221c7110885 0x1bfc33246ad8dfe 0x636d80008ccb))) (q (q (w 0x199a02fc6db00bd 0x1aac33a46678d56 0x1aae2fe87088ceb 0x155e2ab85d50ab5) (w 0x11b22adc2bf0611 0xd1235ac5d10bca 0x1ae61c380670282 0x200a35dc5e90a71)) (q (w 0xadc35c46c18bb2 0x1fa235cc3690562 0xe404346d38c2a 0x1b6630a83468daf) (w 0x11b236dc2d5072e 0x18f236ec429084a 0x1dda161c2c3058a 0xb7440946ef8bd2))))) (q (q (q (q (w 0xb541cb88068def 0x17a428b85e68df7 0x120c30283e28dfb 0x127439646ff8902) (w 0x1d8c39447078922 0x1e0434c47078e0e 0xafc2ad82e50e13 0x24c2e583488e1f)) (q (w 0x112416e846708ca 0xd1c12e821a8e23 0xc5418c85d30c0e 0xcc41d545d385aa) (w 0x3fc2e94717856a 0x1c5c1d582b10e36 0x174e1c18369064e 0x1c5e2d6851b0b1d))) (q (q (w 0x1c7e2e585dd08d1 0x1d8e0be80970225 0x1dde2ff85ad0aa5 0xf4a3f4c0610575) (w 0xf4e29b8533084a 0x200e0ff81bd0459 0x222c10182a9045d 0x204e1dd8458900f)) (q (w 0x18c240fc1ff1115 0x220c355837b09c2 0x207a411c84d1043 0x72400a481f8406) (w 0x2e402883bb0056 0x1460248400802b 0x1614000868304b1 0xb4c06282f68003)))) (q (q (q (w 0xb440ef82f48173 0x20ae05a82e48b0b 0x23a41cc44108a9 0xb9a047c44101d2) (w 0x142c2a348458e12 0x211e2fd82070ac6 0x220631f86ad07b9 0x63c27186850ce5)) (q (w 0x1aac25a802d02de 0x19dc22a811b0232 0x1a6434e878d0cda 0x5be077843d091e) (w 0x38214dc29b0b65 0x86a002c007000a 0x24408644e38546 0x19de2c385b28ce7))) (q (q (w 0x14aa342c0e70235 0x1714436469d8396 0x1b9c3de864d05ce 0x11e2373c52d0dd2) (w 0x15cc298486d89c2 0x24c0714893878a 0x22760f782f281c7 0x115232ac655031d)) (q (w 0x8aa25ac43f096a 0x12d425c48a7854e 0x12d621f813f0996 0x12e622a841708ad) (w 0xbda456c41908b1 0x151a457c2cd0642 0x3c11748b38a26 0xc8417a400f8456)))))) (q (q (q (q (q (w 0x70429548b7859a 0x22ee160882a9173 0x22f623c80e70631 0x47a45fc5f51069) (w 0x14e2460c02d031a 0xe3c18b48c3876e 0x180c462c2cd0642 0x23261bf8308918f)) (q (w 0x8ba465c28d0615 0x8c20d5c2310356 0x14e2466c02903a2 0x139c28148cf8a32) (w 0xe3c19083ae91a3 0x235633d81d891a7 0x235e183881f0611 0x23660de81ff0455))) (q (q (w 0x236431e802910c9 0x2366252850090cb 0x14ca3d1c09f0f45 0x22e246dc5150ae6) (w 0xdc439948b98a1e 0xe3c414473386e6 0x1d8624e87609053 0x47a46ec43f08a5)) (q (w 0xb4400448df80de 0xab2470c2fb05a6 0xb1c17e46898d12 0xef40e8887491c7) (w 0x19ba43ac7ed0f1a 0x2362337c5eb03e2 0x143c31e48d989ce 0x18dc46a48e590ee)))) (q (q (q (w 0x239e2e0854691ab 0x232616380eb1191 0x1dca431c2c710c5 0x21563b3876f10aa) (w 0x8aa474c50d0a51 0xefa147c28f0512 0x31400443bf8d62 0xa408d40d781ae)) (q (w 0xed415b881c91d7 0x143434e48ed875e 0x316062816891df 0x11623f1c09f0fc5) (w 0x179a478c7190d8e 0x54a479c44b05a6 0xa0209dc13b0316 0x123c3f741538b02))) (q (q (w 0x1fbe1b888ec8b03 0x23b629485c108a5 0x1a7247ac2a50431 0x177423f469d8b36) (w 0x17342f0846a91ef 0x17362f483c70a6e 0x23e616482cb0c71 0x23ee16b82d90011)) (q (w 0x23f616683230635 0x21022cac59511dd 0x1f4c18b8319042e 0xd541724841864e) (w 0x2ac08f48ef815a 0x139428048ff8052 0x8c1ea490189a6 0x197434d490388d2))))) (q (q (q (q (w 0x241e0bb810a920b 0xb9a373c1cf0dcd 0x1b9c2e185c1102a 0xb5440c42e7839e) (w 0x1e043c688328dcf 0x20660db8264902b 0x20ce16e81430691 0x20620b5c2db02d5)) (q (w 0x1acc1ed4819853a 0x11042a389098c72 0x18ba485c5b7087a 0x1c62151c2a3054a) (w 0xf4400446598cb2 0x243e0f5889e921b 0x1562488c5e508d1 0xb4448649138a2a))) (q (q (w 0x243617c889105a6 0x24560f081f30011 0xc2a173c0b505cd 0x19a408d47098e12) (w 0xae41da46698616 0x16dc46b49178336 0x1e642a149198b8a 0x24761e4883c9237)) (q (w 0x150a48fc51b0bcd 0x111423245438b82 0x248e21e84769243 0xbea492c71b0759) (w 0xe6418c49278376 0x22de1b888b68733 0xb9a494c3b708d9 0x1f4c49242e78772)))) (q (q (q (w 0xe62492c19b0322 0xc7a1ccc17702f6 0x2cc31c492b821a 0x24be08d892d814a) (w 0x24c62c981c10f15 0xc2c499c5c508f5 0xc2c2e18546926b 0x1b54368869f0cba)) (q (w 0x24142a346d18bf6 0x11ec2e285c10616 0x3bc24983d90da2 0x61408549058bf6) (w 0x24a626389288217 0x1e5610181ff0f29 0xafc05a87bb1055 0x1e223ddc48f01de))) (q (q (w 0x1f142a447898fda 0x24e6380886a926f 0x158249dc0af0fad 0x20ba3c4c1cb0f12) (w 0xe6441d482f8bd2 0xe3c30183af075a 0x13ce0cb84f28733 0x5940b0842b00b9)) (q (w 0x66c0c880668857 0x24fe0e7852e927b 0x4ca4a0c1d510a1 0x4d2099c13702ee) (w 0x18ba4a1c32901fe 0x14aa4a2c5b10722 0x181c420452b8dc2 0x8ac404860a8dc3))))))) (q (q (q (q (q (q (w 0x21062ff89449013 0x1f4c03380ff0639 0xc7619882b90566 0x912286c50d11c9) (w 0xd7c4a048e583fa 0x182a4a0c5f7057e 0x14ae2dc85c30a56 0x251622b85c10a51)) (q (w 0x1f5a4a3c37105f5 0x17dc42849498176 0x24c262494b857e 0xd6419c444b8896) (w 0xb4c19687da86b3 0x17ac0f187e68fb7 0xc563fa83148fcf 0x1fd60f681dd0011))) (q (q (w 0x1caa083c2d9020d 0x92a4a6c0bb015a 0xb9a4a7c24700fa 0x1602173c4990ade) (w 0x15341f1458189a2 0x4c400b81348a9b 0x254e026813492a3 0x255627286130c61)) (q (w 0x255e06784af08cd 0x93a0bec17d0219 0x41418c4959808a 0xddc179410580ce) (w 0xb643e9810492b7 0x25761c183ac820b 0x257e23480c90011 0x93a3f5c2d10fd5)))) (q (q (q (w 0x1143e9496183da 0x5f2022c317049a 0x1644298417d812e 0x2596473847a92c7) (w 0x259e224809108d9 0x25a6107839b062d 0x11ac234842307a9 0x76c0f480088847)) (q (w 0x25ac2f282f892d7 0x1b8c476496d8892 0x23b631287190d8e 0x20c24b7c2d90219) (w 0x25c621e84d1015e 0xed41d683911279 0x9dc2c385a492e7 0xebc159893c84ef))) (q (q (w 0xe41274975875a 0x12c12540398572 0x148c0334977929e 0x25e62f185238fa6) (w 0x20fa489c5751225 0x14c241fc3c70af2 0x15dc022497b8af2 0x1162f185d50426)) (q (w 0x1f7a01fc579007d 0x1161098577008a 0xfce24483f30905 0x156415c82b312f1) (w 0x181c10983df008a 0xb5418b40458aee 0xae436247df8706 0x256615c89588d8b))))) (q (q (q (q (w 0x25e610986071225 0x25f62ea85c90a65 0x21343cc854308f5 0x13f40ce84108a87) (w 0x16cc1f184370a0a 0x25fe20d8438833b 0x104a482c5691209 0x260e269898189b2)) (q (w 0x239a482c2071209 0x1b4434d847b0cba 0xf1c23546d18616 0x3440f482f891cf) (w 0x2d4422830a83d3 0x146c3bb4845857e 0x1c5e30887168eef 0x22fa083c609020d))) (q (q (w 0x145444948bf891a 0x25a630189689127 0x23a41fc5e9107d 0xb04477408f8596) (w 0xfe01f885891df 0x257a42cc5e91219 0xc94022490d8bda 0x150e2fc8542808b)) (q (w 0x1de225ac60f0969 0xdd4492460f8bf6 0x1b462fe86d08ef3 0x169a485c5c11215) (w 0x23a2d1c5a3081e 0x18c0ce408f814a 0xcc4020812c833b 0x185c2c4834e8b4f)))) (q (q (q (w 0x24962d085388c2f 0x139c4afc4a70a01 0x261e1938318930b 0x14743fc88410431) (w 0x17fc2ab85530bb6 0xa6403e84f08aaf 0x3da14cc3b5075e 0x1e8431240f78b12)) (q (w 0x166c0ea860d1152 0x1e3444344f186c2 0x166c1dc88ec8f43 0x22a62ed8630910f) (w 0x47237ac05f0de9 0x78c17d4989805a 0x1ffe3ff870c9317 0x25161dc84971289))) (q (q (w 0xd124c6c7910ac1 0xe2436c4385870a 0x20e605288388db3 0x11524c7c0b310e9) (w 0x16842094991816a 0x265615f88829327 0x1b624c9c59f1325 0x265e16d825d06de)) (q (w 0xf2e3a083cb0e9d 0x16d62e185b5060d 0x123c21e80ef08f5 0x1ee63dc81189333) (w 0xc1618685b90609 0x25d2186c9050ecd 0x24161b58917070e 0x245e16580e90615)))))) (q (q (q (q (q (w 0x8b24c6c98d0d21 0x1a34305499b839e 0x227a346c4970772 0x81c182489f83ca) (w 0x267e0dd8808933b 0xd601a86530c7d 0xbaa304c60910e5 0x6dc10c4653838e)) (q (w 0x268606685ce90e7 0x7d44d1c4490011 0x17b43d749a583c6 0x21e62f588788f5f) (w 0x11da4d3c4b10099 0x190435b49a987b2 0x26b61e384669357 0x258a173c2e70ed5))) (q (q (w 0x1ec0244963876e 0x1dc41738766935f 0x26c625086ee85cf 0x26ce03f80850499) (w 0x14543fa803f12ed 0x119401184688feb 0x1fd62ba87f4936b 0x53a4dbc01b07a9)) (q (w 0x5860b08169097e 0x11fa25fc4451361 0x6743e9410b8216 0x67627388250c5a) (w 0x26c628a81e70a6d 0x1fe24dcc1730239 0x15c43b343998732 0x229e0fe88a69377)))) (q (q (q (w 0x104a4dec09101bd 0x17d43b743cd879a 0x13441b187b6937f 0x4242a5831e9383) (w 0x107c20d80671022 0x127c40649c3886a 0x16dc2dc89c0901b 0x13f421983e28b6f)) (q (w 0x1a1424449c188fe 0x20944df46858066 0x271e1c7875a938b 0x24824e2c5f7138a) (w 0x140a4e4c49f079a 0x104c2d889c30f4e 0x139c31987690eaa 0x270c20949c99392))) (q (q (w 0x18cc2d887a711a2 0x19b434249c389ce 0x236434983e30eca 0x1cdc3ae819f0f3e) (w 0x270c3ad468589ce 0x2d424d85b70d0a 0x17dc2f985f11392 0x18542ee85cb0bbe)) (q (w 0x26fc4e286130c22 0x1d764c0876a8e6f 0x184c3088737006e 0xdc2814737938a) (w 0x1e9c40684350eaa 0xe4427d841300ce 0x1cdc314838f0726 0x17dc4e286110c26))))) (q (q (q (q (w 0x27042d887a68e6f 0x1774273849f101a 0x209431986110826 0x17c44aa89bf09ce) (w 0xb9c3d388d88ecb 0x26fc27386330b62 0x1a12173c7370eca 0xb9c3b4849b0b6e)) (q (w 0x209430a85dd0be2 0x16de2f98765137e 0x16dc05a82e70ed1 0x1d6a173c5f30eca) (w 0xb9e173838f0bee 0x26fc41286110eb9 0x16de01b85f112aa 0x260430885ad0c59))) (q (q (w 0x1d5427384d30d0b 0x16dc1c784fb0eb2 0xb9c2f985f7006e 0xc7a173c7410be2) (w 0x1d9a2dbc39705aa 0x179a39bc7710ad6 0x15d428a884311f6 0x17cc2fa876c8ebb)) (q (w 0x16b428d855c8ecb 0x157441b85548ed3 0x1d8624d87608edb 0xe3c19286eb0c61) (w 0x13a44b746eb8426 0xc943758315062e 0x14c2406c213071e 0xae43474837883e)))) (q (q (q (w 0x148e4b485230f4e 0x20362f8880d09f5 0x203427386eb0eb5 0x17dc2f882e7022a) (w 0x18c42ef85228dd7 0x1d64273838f064a 0x17cc2fb86eb0eca 0xfa173c5f105ce)) (q (w 0x10c033403f8aea 0x1bae27086328a47 0xf32406c37b0b52 0x1f4c32f46fd8dfa) (w 0x11142ee819c8cbf 0x129c27384810906 0x16c43b6419d8206 0xc6431484828903))) (q (q (w 0x108a241c5df0bba 0x64c03346298036 0x7cc35d476d8342 0x185441948d987a2) (w 0x25be277806692ab 0x20f2323c6110c8d 0x84c18a483d87a2 0x85c1c549818652)) (q (w 0x1aea1c5c3270eda 0x17a441e49bf8b3e 0x20942538482907b 0x240434244838206) (w 0x6943be80370eaa 0x13ec39284e7094e 0x1a162fb82e70be2 0x1cc419384830edd))))))))) (q (q (q (q (q (q (q (q (w 0xb9c2f88685071e 0xfc47d44838bea 0xfe2e885e30426 0x1d62342c96f0c61) (w 0x1cbc3b285f7033a 0x120c2f985f105ce 0x32406e8008833b 0x120e00c804c85cf)) (q (w 0x5e60308179025a 0xc7c1a3829d0435 0xc7c0db83468be3 0x1e3439a41b78be2) (w 0x138c47e45f18f02 0x1c96107824489c7 0x239a0dbc2d5036d 0x158c34e472f8bd2))) (q (q (w 0x130c22647358a16 0x94612881b8889b 0x1012261c09f0fad 0x1d6602383c70af2) (w 0x108e211802508d5 0x239e0fa81e30011 0x23d247ec3bd0a59 0x23d62ac85530366)) (q (w 0xf524b7c9ab07b9 0x2ec3c749ab803e 0x7460e888fc9383 0x1e1213fc1df04fd) (w 0xb743cd4785840e 0x2276068889c8f37 0x3d20bfc17f0295 0xd3207ac43d0882)))) (q (q (q (w 0x1f8a0bfc34702fe 0x240c49047e3876e 0x240e2f6896c91fb 0x25b616980c105f1) (w 0x1e524e1c6b307b9 0x270c33140318062 0x271606987d49387 0x22544e4c9a508d5)) (q (w 0x27243e34895878e 0x7d417949cb878e 0x3344ad49cd81a2 0x1e863c087a092b7) (w 0xa024e7c5170a65 0xa408f49d18882 0x2756146854493a7 0x275e01985710461))) (q (q (w 0x20b24e9c0b313a5 0x181c43e482d83c6 0x10f4246845490fb 0x276e049834e93b3) (w 0x4da0f2c1e512b5 0xcc117495b8082 0x277e15f882a93bb 0x7924f0c48d0edd)) (q (w 0x39c33141e5865e 0x279647c830893c7 0xb92084c10900cd 0xa7443942c5858a) (w 0x26ae21389aa90e7 0x227a4d0c32d1341 0x17fc3b4489f86e2 0x191e2ff86468ed3))))) (q (q (q (q (w 0x16da4f3c6030dcd 0x17ac41645b78c06 0x156e0ce855a905b 0x26c22d3c1a10b4d) (w 0xcbc0f449b18aea 0x9fe1b6827e83d3 0x21121b6c4af1239 0x158c3c24845833a)) (q (w 0x21460ce88508f0b 0x1d72387c19d0e1d 0x60c0bc475d8c0e 0x60e2f489ca82f3) (w 0x197a2b1c5630f11 0x17ec3c2465f8c06 0x1d762f4875c8bf7 0x1a322b1c5f30ac5))) (q (q (w 0x274226468d8ad6 0x1e162cc8528889b 0x1e2606881f505f1 0xc2069c0d30011) (w 0x94004402b8056 0x20044e285cc804b 0x2432018c3c70af2 0x24cc441491d936a)) (q (w 0x2716056870e9267 0x3bc3cb884d1265 0x16742cb86be9267 0x27a60dd82ea9397) (w 0x12400c80170b99 0xf1c20283ff00fe 0x1261e184128033 0x18221e1c91b0e01)))) (q (q (q (w 0x22202c2cd0646 0x132446e45cd8196 0xb0c0e1884891bb 0x24c429442c38c7a) (w 0x143646e850d0a5a 0x2062296c6151049 0x1ec431748dd8b1a 0x24c62f583d29237)) (q (w 0x1ee23e6c4c10f99 0x277c24789eb81de 0x10fc22a49df816a 0x19160de864493db) (w 0x16362c682a10b65 0x230a4f7c52b10a1 0xe5c18b48c38a32 0x27ce308841293e3))) (q (q (w 0x10e2499c5fd1265 0x94c14949f5883e 0xafc16087508527 0x12241f983e28ea3) (w 0x1606057858087e7 0x1c0a3e2c7c50c15 0x15ac1dc860b102a 0x220a40ac19d0936)) (q (w 0x1e3a4fbc60b0f3a 0x94c19b49eb93d6 0x27e621485a484a7 0x276a3dcc7b90f1d) (w 0x167c4e749db85ba 0x185448d86fa939f 0x1bd42d5491b8c06 0x5b60b689b88b57)))))) (q (q (q (q (q (w 0xc5a37ac1cf0461 0x151a4dcc2cd0642 0x27ee2fa83d90aca 0x53e2248447029d) (w 0x43248fc611123d 0x239c3e349fd82ee 0x1206108848093ff 0x15ac500c49d10a1)) (q (w 0x11dc078896e9407 0x3c6246843d117e 0x3e40fd80c10259 0x97a07cc003000e) (w 0xa7c13141fb893a 0x1c5c32381b5067a 0x24f412d838484bf 0x7f4128426386de))) (q (q (w 0x19f434f8307066e 0x19fc4244251858e 0xa7e0e382bf040e 0x2219ec60313e1) (w 0x11a423384490792 0x99e13381b8870b 0x203a23bc6590c49 0x203423e465985a2)) (q (w 0x3bc42689330a86 0x19f62b489dc8a87 0x182a059c0b31025 0x24bc359467f8ada) (w 0x5d444083dd005a 0x220c0ff82070406 0x1c3432787970616 0x1c04426847b0d56)))) (q (q (q (w 0xd2a101c0ef087a 0xa0238bc7971196 0xf64368480d8c1a 0x203e2c384128da3) (w 0xb8a409c0ef1389 0x24448348818ea2 0x172444c48bf8242 0x232e24a860a9133)) (q (w 0x241e3b789eb0e61 0x241e48383630e71 0xe1a497c95112a5 0x24ce1da83ad0342) (w 0x254e1c780fb130d 0xe2202c38f0809 0x130443f403983da 0x6f40e4878a90ff))) (q (q (w 0x21be28a886e92df 0x92e02385770495 0x247a051c0a30589 0x24a429742c58bfe) (w 0x1fb438a885c923f 0x15941ec854290bb 0x264c46745438be6 0x201e40188069253)) (q (w 0x98e1b7826302cd 0x1c07d84e30631 0x202a271c323059a 0x27161da83af071a) (w 0xeb24eec6010c5d 0x175445449f18566 0x22a6113811a8bab 0x462296c3890a59))))) (q (q (q (q (w 0x2622502c0eb0316 0x4f40474989831a 0x281e16786d8811f 0x11a2184c37b0611) (w 0x2582251c4450946 0x14ac50149618076 0x20743424a038ad6 0x19243d546858c02)) (q (w 0xd5c17146498dca 0x10942d246e58582 0xebc15b83869413 0x12a435e4a0b876a) (w 0x1af625787588953 0x49e3b681270fe5 0x117622e8463026d 0x1db23acc76d0ba5))) (q (q (w 0x11c08184a90fe6 0xd8c26885f08953 0xb6c3e683488be3 0x166c3244a0d800e) (w 0x283e24b84868c93 0x21fa508c4971295 0xc343ad4a138126 0xc3639887410ede)) (q (w 0x26fe0f88517137d 0x8b2352c0330d49 0x10e2404c80900da 0x13244f644218842) (w 0xebc15a8332942b 0x159c4a54a178762 0x150c49c4a19838e 0x7544c649398936)))) (q (q (q (w 0x1b4a3d4c2bf0f52 0x2772369c2cf06ce 0x15f24c6c3890c2a 0x14f41f1457d8a7a) (w 0x15ee29e857a87c7 0x1dca1f2c53d07c9 0x146c3b945158a2a 0x153e2a787728a37)) (q (w 0x1dca3bac53d0ee9 0x15643b945538aa6 0x15562aa87728ab3 0x87a2aec55d0ee5) (w 0x14f42d9421f8a7a 0x86e29e821a8b67 0x1dca10ec53d0439 0x181c3b945738ae6))) (q (q (w 0x15de2bb87728c0f 0x1dca2bac5750ee5 0x17fc3b946058c0a 0x84e10987728bff) (w 0x1dca28ec51d0ee5 0x16c43b945ad8b5a 0x152e2a587728b63 0x1dca1efc3df0ee5)) (q (w 0x8343b94215842a 0x15462a88772841b 0x1dca108c2110ee5 0x1f1c3b94217842e) (w 0x228645087728f8f 0x1dca29ac5350ee5 0x14f439e440d881a 0x1dde3bb87728e7b))))))) (q (q (q (q (q (q (w 0x1dca46dc8db0ee5 0x1b843b948939126 0x210642087728dc3 0x1dca489c9130ee5) (w 0x1143b945578aae 0x1fd63fa8772808b 0x1dca30ec61d0ee5 0x1d743b949b19362)) (q (w 0x1da63b487728ebb 0x1dca408c8110ee5 0xe2c3b946478c8e 0x26064c087728717) (w 0x1d9201fc03f0ee5 0x23d43b947658a7a 0x6de29e81b691eb 0x1dca0c1c1830ee5))) (q (q (w 0x21f43b9497992f2 0xfce29e83f290fb 0x1dca33bc53d0ced 0x27fc3b9425f84be) (w 0x92e125877293bb 0x1dca162c2c50ee5 0x12043b9486f90de 0x163629e858c8903)) (q (w 0xa6a271c53d09c5 0x1714418429b8a7a 0x223c312453d8b7e 0x1e1c32687190b7f) (w 0xd8c29e82e90d26 0x1212174c4d10176 0xd8c3c7410b8216 0x15c45004485815a)))) (q (q (q (w 0xd4c16081c70ee7 0xcc403811a911f 0x201e340864f1182 0x22ca1afc35f0ca5) (w 0x126c305465387b6 0x1d3c166875a9167 0x25424ffc19d0bee 0x254647d8103064e)) (q (w 0x1d62346c1cb0d19 0x3dc36d8819053a 0xa7616a8327067a 0x20642db852d02f9) (w 0x212c36d82d501ee 0x13e214ec29d0c2a 0x18541ca833d8f4e 0xa7636d829d04e2))) (q (q (w 0x14b43b586a905d1 0x19dc2a785e70bd2 0x1d0431782a3038e 0x25c2db89e7064a) (w 0x18542c8809d12a6 0x1d3c3a1860305aa 0x1ce41b485a306ce 0x1f3431842a386d6)) (q (w 0xdac30186150546 0x1c296810c8547 0xc9c318891b030a 0x1bec40c87df0b6e) (w 0xda430186150546 0x4341518616821b 0x1c5a086c2d5053a 0x241c345818d0316))))) (q (q (q (q (w 0x204c07784950f1e 0xafc0ce8115015a 0x192c1f5812e830b 0x286410386910916) (w 0x1d040e387ab0ace 0x1dbc0c287310662 0xe241d3898d0c8e 0x1ce41b4874306a2)) (q (w 0x1d3c3ad82bf06d6 0x269a14ec75f06ce 0x4b4098880b00fa 0x61439881a50766) (w 0x1d6c1c486010ede 0x1ce41b3874f06a2 0xa74317875f06d6 0x1f3400189db012e))) (q (q (w 0xdac1c486150302 0x161c319875f067e 0xa763af8389021a 0x185a151c49110d1) (w 0x12b437789f9053a 0x175c2ec83690b46 0x18043b781850e62 0xd9c1b5874f0e72)) (q (w 0xe24086875b06a2 0x10f43db429d8ebe 0xba605d84d1091a 0xacc36e84390c69) (w 0x1bcc3c783b3013e 0x1c343a087bd0662 0x1d9c24882a31432 0xba43b584ad053a)))) (q (q (q (w 0x1dbc0c28731034a 0x17242eb85ff0c02 0x1ce41b4874306a2 0x1d6c15f819d06d6) (w 0xd9c3a78389021a 0x107c283429d8ebe 0x69425689f90b4a 0x614398862f0b0e)) (q (w 0xda41a886150ede 0x1d6c14e836b0e72 0xd9c3a78389021a 0x6163af852d0ebe) (w 0xa76174852d0edd 0x1ce415f81850ed6 0xd441b3836b0e9e 0x1d7c1c4810d0eb6))) (q (q (w 0xd8c15f829c830b 0xa761c4810d0eb6 0x4ac19fc80b0665 0x5a428385030302) (w 0x1694216841f02ce 0x67c14183af0762 0x1a5a1cac2df0712 0x15c13181410e36)) (q (w 0xdc1ca816b0012 0x185414e873912aa 0x5ae3b58389021a 0x96e138825b0679) (w 0x1cc430588b50d55 0x228419684e10ace 0x1e9c13283af0a06 0x142138c48d0bee)))))) (q (q (q (q (q (w 0x1f3427b830d0006 0x18cc1f2832d033e 0xa8442083ad0762 0x1d041388063052a) (w 0x17ac43d841f084a 0x96c2d189f90b4a 0x1854296876f089a 0x281c369876b0eb6)) (q (w 0x1d3c1c482cf01ee 0x1461c4810d02d6 0x18bc16d825b0f61 0xe2430a86c10692) (w 0x6d43d78a0c82d7 0xa5440582650666 0x12b427b83af0762 0xd0c141861504b6))) (q (q (w 0x434028816b0302 0xcfc1d841b58712 0x36c0ab80cf075e 0x6d438884670f9a) (w 0x6042098429084a 0x1440b582830982 0x17fa086c389021a 0x18cc31881578b1a)) (q (w 0x4361c48615021a 0x130406c86dd0825 0xb7431880090f9a 0x17442ec85e505b6) (w 0xa0c08686d9068a 0x61402883890c2a 0x265c0bf40518ebe 0x1c6a086c00704ba)))) (q (q (q (w 0x5ae50589330326 0xf5c1ef89990edd 0xa1c036803482ff 0x16f40b988531336) (w 0x81c15f819d0616 0x1b60408066806b 0x2061d7829702ee 0x25920c2c38312ba)) (q (w 0x25ca0dac84d0f32 0x96e3a187d906ea 0xeca132c0ff0629 0x6ec42842718fa6) (w 0x934122848b0abe 0x20743b68041026a 0xc1c07381fd0722 0xcc40ce837b0e1e))) (q (q (w 0xb041aa82e28507 0x46c0c6888a853b 0x1db409a42a1823e 0xc8c166878885bb) (w 0x27740648182867b 0xcfe26888868307 0xd0e31986110535 0x98a1cac0ff125d)) (q (w 0x1ae438d826f0282 0x1d603a824e84c7 0xe9e1b0859b0f51 0x11aa1f5c5190011) (w 0xf9400484450186 0xc435e81dd03da 0x4b2018c3c70bd2 0x169c3b687d3112e))))) (q (q (q (q (w 0xc8e16683230fe6 0x20320d0c1a112b5 0x15e442f444d858e 0x76c19582f88983) (w 0x854462452d85a2 0xc8417c454f8bfe 0xb431f45b7859a 0x16fa2ebc865045e)) (q (w 0x1c543c6836509a2 0x9540e281b08c2f 0x1bb41de871d1216 0x221c41886250a7a) (w 0x1834268861711da 0x6c6285859b06b6 0x1db410788670fe5 0x19de3e983ac8c6b))) (q (q (w 0x1f5234bc32d1139 0x5aa354c3c7095e 0x12444d4416b86d2 0x1b0624e88688d73) (w 0x1ae635c88b50545 0x1562369c19d0c15 0x2712302c60507be 0xc9c25446d9864a)) (q (w 0x68619881a08953 0xc2151c5f90545 0xcc431a4031895e 0xba61b182e88c6b) (w 0x1ae22b4c5690d49 0x124c2a146a58bf2 0x19260e386488a87 0x141a078c5fd01e1)))) (q (q (q (w 0xe6235cc4b1034a 0x20c27e43998642 0x145441740838a02 0x12ac0c146db8ae6) (w 0x1b7622288fc8307 0x25b237dc1a50261 0x12941ff471183d6 0x13a431943ff87be)) (q (w 0x10dc0d385048e2f 0x2bc2e787388e3b 0xd0c3424759813e 0xae440582b309de) (w 0x118c230850689df 0x14b428c853707a6 0x93c10f807b00fe 0xe3c1958039129e))) (q (q (w 0x17ac40e82b90722 0x944386403983d6 0x1644461407b8c16 0x13443c6861708b2) (w 0x11ec2a0830a84a3 0x126c21e80ef0502 0x118e42687970bee 0x39c03788850635)) (q (w 0x193c016811b023e 0xe3438d431b8d02 0x1de423dc3af076a 0x1de621b84008a83) (w 0xc062e183010a8d 0x1fa23c4c15101bd 0x41c1f047af80ca 0x25ea083c9790426)))))))) (q (q (q (q (q (q (q (w 0x1c0fb47b1878a 0x6cc10d40038006 0x2d43ff88b2800f 0x86e46087ca83ef) (w 0xdf43e6c06b0ca9 0x232444189df0f76 0xb04172868b0f2e 0xdcc05c47bb833a)) (q (w 0x111c26986ee8173 0x1f7e10b89b88fab 0x108c09b86291121 0x18a606a85ed065a) (w 0x1fa606a832d0261 0x254402187d30c11 0x40c19381a5026a 0xe5603083948c13))) (q (q (w 0x1ffe1e384db12ad 0x1dea406c4290a05 0xaac445477b86d6 0x19f440181c90552) (w 0x206610380330ad2 0x17ac2ba87d110ad 0x18ca3e8c51503d6 0x1854318834702ae)) (q (w 0x1e5c3cc87ac82af 0x1254077860b0e02 0xddc1908540868f 0xe661b8839886ef) (w 0x11fa2a0c19f11a1 0xf842a9485389ce 0xe3c3ef893c90af 0x65440547df91a6)))) (q (q (q (w 0x219619583ad075e 0x4fe09e813f0f15 0x207440581a70769 0x239418741a78726) (w 0x4d409b80e705e2 0xe8e1bd83a30742 0x219e1b3838910c9 0x22434c199026d)) (q (w 0x1f9c2f587dd139a 0x4cc14b806c8fbb 0xcbc4b087d1026e 0x7ac29b801b0046) (w 0x6e2f585150aea 0x1b614d87171015 0x159415183d90785 0xf0e0ea894a8267))) (q (q (w 0xcbe2f5832f0e21 0xc8e06080fb0645 0x108e1f384ad0845 0x190426584cf0d7d) (w 0x143c00980a908a6 0x251429788e90b82 0x125c2b583b90a52 0x132e06688688153)) (q (w 0x22ca267c5791001 0x674268849b0d2a 0x42a287c0ad06c6 0x226a085c5e505a6) (w 0x1db409b4695833a 0x3a40ff86388e23 0x1c5e47c89e5060e 0x28408e818b0f29))))) (q (q (q (q (w 0x2860ff82a1103e 0x18fc44586ad0ca5 0x1fea150c0ef01d6 0xd2a058c1cd0162) (w 0x281408d87b900d6 0x2b43c786930cda 0x280a035c303051a 0x46a0eac1d50b36)) (q (w 0xeca146c1190f9a 0x15d43a04303834a 0x1ab628a85328ca7 0x1d7a260c1ed0981) (w 0x98e39c874304c6 0x1dd2237c4b108dd 0x30c06947cd8062 0x7f4073869481a7))) (q (q (w 0x11aa302c6050c3a 0x12c421c461d81a6 0x21423f3c5030a02 0x141a3fdc1c70ae2) (w 0x10dc0334801886e 0x11143008852903f 0xc9c0894869893e 0x4dc09787b50946)) (q (w 0xf54030807f0bd2 0xf56233841b12fe 0x19a251c04104e1 0x260407f81030902) (w 0x181c37087d30bc6 0xeca081c38f0de6 0x1043e983290c6a 0x221411c831c910b)))) (q (q (q (w 0x1dd40d842398bb2 0x1f643b587390ee2 0x34c04f848b0ebe 0x8c47d40d38b9a) (w 0x8c29b80d28047 0x7f411d8943025a 0x202c18e819301fe 0x17442f181030652)) (q (w 0xb5c16a82d90bb2 0xc441d940d38472 0x8e406982450c6a 0x194439c40d38652) (w 0x6c64a1880a8327 0x34c32f838f0de5 0xca40d883b281a7 0x11c25881348363))) (q (q (w 0x1043e983148473 0x8de0698329046e 0xca43f9876d0259 0xb763f982dc8623) (w 0xc760d284ad026d 0x15ea2e6c1ed0af5 0x34c081800903ba 0xb6407d88288c6b)) (q (w 0x18d23f9c3290cbf 0x34c08187f30b9a 0x69422e85068b9b 0xfd625783f50652) (w 0x6c216ec32905b9 0x10040d284370fa6 0x40c25483e5095e 0xfd62e6876b07ea)))))) (q (q (q (q (q (w 0x19c12683130de5 0xe3413243139016 0x6cc40d880b04cb 0xc4a0d9c0d30652) (w 0xca4010831101fe 0xc4e1fa87f101a6 0x117611983290765 0x6cc189865f0011)) (q (w 0x11720d9c32907ea 0xe3c069820f0eda 0x7600e86d6841f 0x7b400e83fb0af5) (w 0x40c069800904e2 0xca4132880b049a 0x15ea00ec127041e 0x202c12681030962))) (q (q (w 0x774107832904ca 0xde436c41ed81a6 0xe0c258857b03ce 0x3ec1888315017e) (w 0x49c0f6801d0646 0x202c126810301a6 0x76107832904ca 0x8416e80fb0011)) (q (w 0x7419481a5026e 0x574400412781a6 0x4dc0d886d90fa6 0x76c0728329034a) (w 0x3ec0d9844f024e 0x740d2813705ba 0x7742bd832901a6 0x9340698103024e)))) (q (q (q (w 0x83c19482651016 0x8dc09284a2803b 0x34c00e82410652 0x34e1578724803b) (w 0x4d4072c3d713c5 0x19c29181a30ef2 0x14743b482668207 0x1f4c40588aa824b)) (q (w 0x25c2093c325071a 0xde20d1c48f0b36 0x6c61d983ad033e 0x6ce4da89bd08d1) (w 0xeca0edc49f0f91 0x105c31241ed8f4e 0x12b426d8500841f 0x12b437d42378332))) (q (q (w 0x1b7420d8506849b 0x9960cf84db1242 0x2482133c519099d 0x122c3d24271893e) (w 0x6742368465013e 0xb7640581ec855f 0x49e1098577024d 0xc64040c0810759)) (q (w 0xc4e27485028623 0x10c08187a3026d 0xc8e21e84b100c6 0x2742194c4cd1159) (w 0x159c3e043838596 0x159c3e2838d8bee 0xa9c11743f58bee 0x43c274882687f7))))) (q (q (q (q (w 0x20cc412810f9016 0x113e30a83890762 0x3e6405824101f1 0x74430f83830a19) (w 0x746266850b0a52 0x3600680130459 0x170422087850a19 0x76e30081da8027)) (q (w 0x141a1c1c4e10d49 0x1744488445d87aa 0x12a62a187008947 0x14a628c82db0bcd) (w 0x282132c49f04c9 0x218c18586550156 0x1c043cb82c71192 0x1c34327811d0236))) (q (q (w 0x54e2c181528143 0x11a22bbc4ab0fa9 0x207a2bdc445093e 0x1e9c280850709d2) (w 0xf2406e846a8b07 0x10c38845cd8bda 0xa8230fc32d01aa 0xa440e0830b1012)) (q (w 0x1acc38b863911f2 0x17ec423891707b6 0x7062b685f7040e 0x18d625881a5026d) (w 0x139c412871d1039 0x10cc2094655894a 0x1a9616087fa8cbf 0x283a0eec1dd04cd)))) (q (q (q (w 0xa444ea46d7833a 0x110421f878a8db3 0x1c408e444188a6 0x1c34327802f07da) (w 0x202a017c70b0cc2 0x1c61d783b50726 0x1c43b6839113e1 0x1c740af43ed8662)) (q (w 0x1b7639a874282bf 0x18bc0c0858d069d 0x202a0c0c3870c62 0xda43a1458d89d2) (w 0x1bee471874686d3 0x1854388c3890c5d 0x10c621885028e2f 0x114a16ec4e905b9))) (q (q (w 0x1e343f6898f0026 0x4e2b784990772 0x41e08382130fe9 0x184c20984d910c1) (w 0x1d3424cc6550c22 0x1d2424d874b092a 0xfc43e456f893a 0x7b42c686308e4b)) (q (w 0x1d2e19883028e8f 0x220f3c1e70e85 0x14543b8451d8a3a 0x1a823a6c5ff0ab2) (w 0x57a2b8c57110aa 0x148a0afc61309ca 0x1d0a3b4c50509d2 0x1da4204478583c2))))))) (q (q (q (q (q (q (w 0x12c43b683c50866 0x67c1b980c48813 0x3bc247811a818b 0x1d6405c88e68ed3) (w 0x2e605787710e72 0x15c610381fd0ae1 0x1e8e077892d1385 0x9a44fc84ab0b05)) (q (w 0x16842bb84128f4b 0x16b42d887a50e86 0x145441785ff0aaa 0x1d3c05a87688b43) (w 0x102432785eb0e62 0x248c20986d51126 0xe2431884e109ca 0x17fc3af80510c2a))) (q (q (w 0x9447984128f4b 0x20b435688111126 0x14da3e0c5eb0a2a 0x57c47983f111ce) (w 0x31439c43f18bd6 0x14dc39888e70b02 0x10a4212842d0812 0x14543e083f10826)) (q (w 0x2032062c5eb0bfe 0x189c3bf8893083e 0x1b943a785eb018a 0x1b5436787bd0f1a) (w 0x3162d887a70b5a 0x1024258815f0825 0x1e94062817f0e62 0x16c42d683d70bfe)))) (q (q (q (w 0x89c2ff85590aaa 0x1dac24685150bee 0x157c11289bb0b42 0x3162b881fd040e) (w 0x111431442258d42 0x1c72113c4a7034a 0x11b21f8c4a509ce 0x1fda049c09d0126)) (q (w 0x1d0a04ec37d0412 0x12ac3774209937e 0x7d42b9885e8813 0x10d621a8506885b) (w 0x1d1a2b8c1270e49 0x69c43245a192d2 0x189e168898a834f 0x18a633e800f1211))) (q (q (w 0x1d9a377c50b0ee1 0x125424e876f0932 0xfd4392c49b0ed6 0x1dfc32a46ef8dde) (w 0x1bbc39847a589b2 0x1a2602f86888ddf 0xb841e08419041d 0x1ac433d81d9016a)) (q (w 0xfbc00686410c6e 0xcc037807310e2 0x159c2b488190d12 0x3ac340864f040e) (w 0x3446f41d9850e 0x1adc31c86430052 0x193c0ec83db0d66 0x1a04314828701d6))))) (q (q (q (q (w 0x1daa0ecc567040e 0x26fc209420f8936 0x1c1a170c3c70aee 0x249417041db83b6) (w 0x17ac10781db078e 0x2c40e4856f0e86 0x8b435981bb0c72 0x76424e811707b6)) (q (w 0x14242dd851307ae 0xe342a4860f01ce 0x1c5433089170f5a 0x1e5c3cc87bd0d02) (w 0x1c0438687030e16 0x148410385670bee 0x1dba058c7310dde 0x13643bf411790d2))) (q (q (w 0xf943d284be83b3 0x22cc3b5811707c6 0x1cc42b385f70162 0x17dc1a340b18dde) (w 0x1cc405882070ace 0x202414386888163 0x239c44841178456 0x1d0a0edc32d01aa)) (q (w 0x3401a420f9252 0xf6449b82a2801b 0x1a040068888806b 0x73c37887bd0d3e) (w 0x2862006c2070bf6 0xac42c1428786c2 0xdd42de837b0762 0xa1c38087430f2e)))) (q (q (q (w 0x123401b87390c16 0xafc2b385f705d2 0x6ec4c986ba85c3 0xa1c4a585090e86) (w 0x1872143c56707ea 0x1aec46c81e11346 0xdb435441e18bd2 0x7821a3c5e90bc2)) (q (w 0x11d42a441e19326 0x1a2c3cb87990d2a 0xd1c0f087430f56 0x1ffc39c8363050e) (w 0x12c415f83c70aee 0xd400687710ece 0x2c408a85f7040e 0xb843b5400d8ace))) (q (q (w 0x1d9c25881a5001a 0x159c10380350162 0x1b72006c76f0bee 0x17ec37687ed0fde) (w 0x343a78771065a 0x1cba143c0b1034a 0xb8606a8859134a 0x4c404f80cd0325)) (q (w 0x1e5c3c6830b01ce 0xfd438087030b86 0xb843b5848d0c16 0x1d9c3a784b1065a) (w 0x17dc2b38207006a 0x3414380b1034a 0xcb43f7400d8ede 0xe4c3d781ec806b)))))) (q (q (q (q (q (w 0x24409b406580ca 0x1b5c3b54193826a 0x11fc2ee86550ece 0x1c042a483d710d2) (w 0x159c34d87970cba 0x205a143c4e70c02 0xc2c17e80e706f6 0x17dc30084e7050e)) (q (w 0xafc00684a7040e 0x12ec4f942878162 0x1bea170c601104a 0x1074170837b0712) (w 0x129c27385010a0a 0xa1c05881a5001a 0x125c32a874885c3 0x21a423f876b0bba))) (q (q (w 0x182c1eb860109ce 0x1e5c32e87010a92 0x159c2fb82e10d36 0x2c400684a7040e) (w 0xe243af4287850e 0x140420e877f104a 0x2c425381a50a0a 0x8aa170c00d09ce)) (q (w 0xcdc312826d04d6 0x1a6c33c87150c96 0xb1c10382fd0d32 0xc0a1b6c35b0c1a) (w 0xdb41bd88250686 0x1fbc2808743098e 0x139c25381a5065a 0x2c42b382e10687)))) (q (q (q (w 0x1afa006c00d050e 0x2c621f80f50cce 0x16aa143c2ab0b55 0xcb43ee42e182a6) (w 0x9f613e874286db 0x6e21c6c0c1113d 0x98628f820b04c2 0x25aa1e0c96b05e5)) (q (w 0xdcc179842b012e 0xec098874f03ca 0x25e0cc81370082 0x11bc2f784db08b9) (w 0x66409b803b0a42 0x1dba1fac09705be 0x125c248876b04ca 0xd441ba87430786))) (q (q (w 0x9963b385210e6e 0x743ad83f502b6 0x4c409b8041012e 0x56a04bc19908de) (w 0x17541e9415b832e 0x90411bc4e9046e 0xdec181880b0486 0x743ad803b0ab6)) (q (w 0x90c11b43c3808e 0xec1bd83031016 0x133443b4237808e 0x189405e82c30992) (w 0xce412b826d0116 0x74c172860d066e 0x6ec11b82e30386 0x1e0433c871505c6))))) (q (q (q (q (w 0x1d0c3af83c30d32 0x56c1a8837506d6 0xafc073811502a2 0xc0a045c01d0eb6) (w 0xdc280881d0b1a 0x4dc04585e90ed6 0x1dc40cb81a10262 0xec265408b812e)) (q (w 0x17ac17c82d10012 0x22c3a7832f03d6 0x13ca045c0970ee2 0x2684487896b01f2) (w 0x25e0cb81e506e6 0x8cc183837b0361 0x14542ff855903fa 0x157c39b85650f2e))) (q (q (w 0x6ec17188510d16 0x15d205ec2bf0bee 0x39c0fe855f0da2 0x1042d38245049e) (w 0x14ea07cc3a1103a 0x103c20f85b30ca6 0x140c319843912fe 0xc0c40582b309d2)) (q (w 0xafc11080f90de6 0x11bc3b3801d0eb6 0x17bc13240f987da 0xfb405e80f90ee2) (w 0x1d9c1f08037120a 0x129c237876b0ede 0x65c045848b095a 0xd84134801d0eb6)))) (q (q (q (w 0x13ca045c0970e9e 0x22c3a187d906ea 0x1a2c3cb82828117 0xfb41a883a105ca) (w 0x743ad82bf013e 0x25e04580cd0e9e 0x40407cc4e9030d 0x17fc2ac806707c2)) (q (w 0x8342af840d0de6 0x125c435860b0a3a 0x1c0c0ce800907ce 0x1d6c15f82e50f02) (w 0xacc181415b803a 0x56c3b384b10b06 0x27c1a8815d02b2 0x33c3b580cb017e))) (q (q (w 0x22c066874f032e 0xcc404b8975012e 0x25e40e83b08117 0x136c0cf816900a6) (w 0x1df20acc2b506ea 0x1e402e415b893e 0x119c283801f084e 0x1084189880a803f)) (q (w 0x26c37e405d812e 0x11b431584e510fe 0x53c3bf83b10a06 0x18415c807900aa) (w 0x7543b885e900ba 0x125400f84ab0ece 0x5a40b2815b0ede 0x1d3c1ab808b0e62)))))))))) (q (q (q (w 0x1d7c0ac87430656 0xa8a00fc19f09b6 0x282429b40558952 0x15d4489823510de) (w 0x15428a85ff0c8e 0xf840ea87710bd2 0x1dbc24a87430ece 0x1dc431d87a880bb)) (q (w 0x160c38f89ad1082 0x1d3c0ad805d0956 0x1d0c192875b0656 0x136c0cf801f073e) (w 0x1d3c1ab808b0e62 0x7e3af81590656 0x1254441837d0519 0x67c0ad876f01de))) (q (q (w 0x1e5c33688c909b6 0x27c172868b0d26 0x1cc40a88357003e 0x1d6c15f819d0116) (w 0x1d7c195874f064a 0x56c087877a803f 0x136c0cf838912aa 0xc94045801f06d6)) (w 0x3f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,33549388792942766262992900),(1,810742502202318995),(2,954852741670437013),(3,783718705347731559),(6,60480052191273),(7,10920940892388331929605),(9,126034243351505880654094361),(10,126033652970105136648265733),(12,574473397201542202150809305240),(13,567041827809198087583638265958),(14,12282306713),(15,117110404882589),(17,108314177724565),(18,108312969625746),(21,22064925534484117701410825),(23,933438224939442465862746030097),(24,8449568162991865798759),(26,99517413458073),(27,14831755317),(28,70126147047259192090239079),(31,8449437548707738624102),(34,968384433085554790),(36,1053962173867958469),(40,1941562),(42,463918595274367001),(47,222654191878160),(50,101166613856415),(53,1785008043702324319481102512398361),(54,1053946778288988263),(56,103366442426528),(58,70124486732194071404748941),(61,2520226515731688371628729438967441230571986999),(64,855787295642804375),(65,122060556402833),(69,11342684313),(71,124824727087445609443172371),(73,9003002016999425663123),(75,103365905481872),(78,11437247068318063779875),(80,62642262843592672007094687092080508936),(81,1387141674135920659),(84,107606942218116409842016285),(88,32039670540120756280557591),(89,102762089264516543759458309),(92,73751264213518018611978261),(94,18270978493611597893577973440908573169490969681973),(98,1031382042719625255),(105,55617339998828973620756616),(107,99516675235989),(113,7822230220408129495172),(114,103370500061300551664197717),(120,6936836652629852379824204865093636),(122,10256772556582583205911),(123,8744815141316982169778),(124,855771900802187414),(129,3813721466314585450027895774428357360328826965),(130,9076626847213527654544),(131,604183957553964904102937952358),(132,968374536876777616),(133,609131789255658049714836103320),(134,75565907353110007013286051),(139,49183829425893245058429440240432480286),(146,4016377669021264119902873807249510),(147,905328540744228966),(148,109961968525449),(153,4353927053985891147849),(157,703177749821822150881258446868),(159,32039338390617948640468996),(169,15237542090670196015154),(171,999903583498887346),(173,120960709206176),(175,135254628827337),(176,465521675725584822268471689356),(181,102816686645401),(182,10330573032681254363144),(183,770025001708277362223801901076),(188,495233748711197223085636001940),(190,117658147291287),(191,846811742735971365320258936857),(192,75566940366269586043175015),(193,1031441426146566246),(194,6936818046012461736087),(201,7969822190145161552008),(206,974901),(208,972870438513442961),(209,302087898172694364244205084697),(211,103366442524841),(213,10920940892388331905032),(216,7010600518707471319212),(217,4949452702198146668784348896100503),(218,8376927351593282970459234346778646),(219,5071211524843159262822410688315495),(224,3992255389855488688351139051654407361409523716),(232,37728981009052897262091590878331332572301733847081),(234,30528623901022121246433305),(236,16846135509),(237,69218973125751847695622290),(238,1031441426146468003),(240,567044850345265703220189438105),(243,125905424130092),(244,9002826357370692771973),(246,104465954111662),(251,35667148984234000980934681),(252,1026915284316102803),(253,1693418337855938585),(257,62642262843601135594776262001878704153),(260,8671001156069300281388),(262,92919941062758),(263,73752924587170620545196076),(264,96218610196582),(265,100616656707686),(266,100616522457190),(267,100617059360870),(269,381133865048029993961147958647578914136084),(270,819750800968704103),(271,819750800901554279),(273,1523835),(274,57728051781671),(275,8412683688642851807385),(284,7416419872882147139734),(293,60755311598653848641806438),(294,959367885968556180),(296,69290958755258140848037683375175344148),(297,777463219196383572383054028845),(301,101166412439596),(303,8707921652618733330534),(304,8670771451595771379875),(305,990889228693241884),(307,8449568162991865888931),(312,1098999269787607236),(315,1076490616761196721),(318,6936768498718703976492),(319,8707705475438841536675),(320,15237560108916392214578),(321,51511459212705764133380005130874011668),(323,33551602424751259551866910),(327,10920972448372451778596),(329,1022571720197425513278413840422),(332,846777895754064009),(333,131407344443495),(334,1387141124380196893),(335,31435871586986662495100969),(336,3991994021096221436962720837807988903877148676),(337,206715098947657),(343,4949452701291341560516752089456690),(354,1099007515788984422),(366,1004407182857715881),(368,1022574139856949245651173228560),(371,117110136389781),(372,391859900382593053),(377,846777897163456660),(382,11437445230550093021225),(384,886400735277397584968231051287),(385,104465954111641),(386,1396149973036613654),(388,11437841578103627202582),(390,7896107283539995852903),(392,74355948515825601171832999),(394,855785096552431766),(397,589409937000352311808978711283472214949905),(398,959367885968539784),(401,3813890246368334787164572014708374904375009365),(404,12544276910866094989332),(407,1031423831812808851),(414,9003042532902390931589),(415,2474711493702299105891207744954397),(417,532368926431223197721956900905),(418,855787295844155546),(419,1031449123533430937),(421,283758665448800272),(428,777463219196379063835288641562),(431,11363433064927097757716),(436,12685107244),(438,125906699329689),(443,100617462063261),(449,1004359347591594057),(450,73752592536779442850381972),(451,12819325072),(453,824247252763721830),(454,815246651652513939),(458,534850550051491080441796223129),(460,137451235877037),(465,3456909541476418508167069905255962240407232562),(467,463926290647785517),(479,15052993565896005427204),(480,6936804533563372503186),(485,125356406538277),(486,1053968221517553861),(489,604184865318429938479321612420),(490,4462664967283350311856862523457668),(495,118210990497894),(497,13423403111),(498,14362927207),(501,125909316288644),(502,12617851033),(504,14430052497),(505,74357535088955371765809255),(508,1049447025274388617),(509,10921269685947455553544),(511,8560257638483816382566),(514,118209782390937),(515,3726638652645578285097),(516,1031445275242807497),(518,1044959370109329510),(520,129207449059484),(528,114912388055181),(529,604183655802242430055725826121),(534,73752924623202167483834470),(536,122060555944017),(538,990910679035936913),(544,6896281736338437305701542282936324),(545,14499546213186808733714),(549,9224371956933029175443),(550,15237542083521692524599),(551,56826413423919190236176536),(558,544758907139040294227990970500),(561,1022575348487643492341189591065),(563,990910679573102740),(567,7416419872882147139732),(571,302093036882249541903823896626),(573,846777897297748128),(576,9076816015440374734950),(577,900812295524974729),(578,1387138925356883993),(579,1693418336983523369),(588,14430150857),(593,990910679572963476),(602,1022641234502095135462077472788),(604,12544182333624451440660),(606,292185284737256998297772924948),(608,9003042556543233237125),(609,671093525257576533),(615,8449626716386238996644),(623,8449410519962276364451),(625,74355690229874573739974759),(631,968378385368948839),(632,3726656666494197669908),(636,102816149774496),(637,14362787959),(646,484618584794857920163657544014273899020292),(647,468421094047719449),(650,15369789542),(653,15772442726),(654,124804368728166),(657,905319193217540233),(660,75566940623002805772705955),(661,3984965149813752881188),(662,1098977826223448212),(666,8707894634869326946406),(669,1062977070777794724),(670,32644391726868050754297876),(672,120960709165213),(673,15237474523479364001817),(677,131407277252710),(678,128106528039079),(679,100617461981286),(680,131404995551334),(681,9076870068534930620518),(682,9076870068534930358374),(683,1071984267951931494),(684,9076843043636752203878),(685,1396149973036736534),(686,9076870065234516426854),(688,1603340847884836900),(689,3984960646214125461545),(692,89464311009554755215458329),(696,8449514110451428171878),(697,128108474212454),(698,128108473950310),(699,125908779966665),(701,1098999269787607188),(702,128106527785063),(704,1531271707766267929),(705,120960776216750),(706,9002857885867424719011),(709,8191210153823593414825),(710,14966726825),(714,13134563722822712401961),(720,75566940379783685071061161),(721,15906668716),(725,499957835841650704),(726,16040943718),(728,16040452198),(729,131407344418919),(730,1396170314471628838),(731,1098978926540390548),(734,11437445230550093045801),(735,940937192536467351874382037012),(739,15790962431127678763058),(742,7969952822025367494789),(743,828761848245624980),(745,842273747243368601),(746,15235530942),(747,402911603513987728995903871717833168855058),(760,15384980920973775839252),(767,2023526),(770,51512290915309538372503199791937151029),(771,16577388646),(772,972895730502394009),(779,126034501587908512199188500),(783,65289853477488418285101201),(787,9003042535651170082964),(788,402911604487637480970066794024068431683602),(793,15973728446),(794,905324690440093832),(796,216056316706820),(797,15301713965),(798,218255339962372),(799,217706389553168),(800,224852409729028),(801,224853215133712),(802,1022568092977181757928139702307),(803,15772139622),(804,31435797966647402495844393),(805,3481897),(806,3514709),(807,3547417),(808,1531271707766267924),(809,128108473401384),(810,16778977481),(811,215507366297616),(812,9002857884217620324500),(813,3383611),(815,128657491894473),(816,3514697),(817,103367511405016791560798230),(818,3252503),(820,2393542227302386202213211216969736),(822,3514649),(823,1031425481885761709),(824,3547421),(825,963857191877664917),(826,3350817),(827,846777897297772688),(828,3416379),(830,89464311009550906924777497),(831,1693418337856061481),(832,3547433),(834,137453383303312),(836,220701673461628944),(838,35667296630261778424897577),(839,101167352119456),(842,1396146124611698710),(843,846776247359053957),(846,13134550210374361522217),(847,3547447),(848,15301681193),(849,216061149134924),(850,26599061526405020230459433),(853,12617996332616766644249),(854,9003074085041038721126),(855,101166882226320),(858,990909029164671124),(860,120960239345817),(861,8707894651364685938852),(862,8449568162993812086937),(864,1693418337990156313),(866,6789163018732612755589),(867,3449173),(868,8117414157133615824923),(870,3726638652095822471209),(873,206715166064693),(875,1693400194034868265),(876,108203214755541699262930991),(877,1062975420436652134),(879,33249445000048514215288873),(880,824256598612508774),(881,3449189),(882,169328750534692),(883,1107988325019869334),(885,15973466207),(889,104464947290257),(890,89464348029142593159110664),(891,12550824068),(892,9076797987848329814185),(894,619044377030187124733630783666),(895,8191327264458147430550),(898,3449209),(899,117661167190105),(900,11400619292548458135574),(903,2287666511357753344020),(904,137455464202427),(906,3416445),(907,16510730427),(909,11879686302),(910,122060287844497),(911,1130524467246309524),(914,729113),(919,8449581680390569533588),(921,103915995889692),(922,1603338098971090985),(923,15302459497),(926,109962437927015),(927,11363464595622852927529),(931,9224480026829063045289),(933,104465417183385),(934,1044943976342012004),(936,102266795630643),(940,6789217060823326990357),(942,75566313294082264026914918),(944,116561655046169),(945,117659959255191),(946,14362271847),(948,84628017489329074265554952),(950,11678261401),(953,22065110055974098377670681),(954,15301681255),(955,129208187142246),(956,7969898772232433442952),(959,2056396),(960,3416373),(961,3088693),(962,125905155678252),(963,3449141),(964,6641512495602214141981),(965,3911115109376611991556),(966,3416405),(967,1387141674270367764),(968,3481957),(969,1607818055877279780),(970,16624242828372074685399044),(971,3383607),(972,3383655),(973,75566940623001157109244051),(974,3088695),(975,169328750534676),(976,126033911292098154030465044),(977,465525886129805328843679251691927121371157),(979,1425569),(980,32644797613770723289374765),(981,11363464594523139973161),(983,97318323159199),(984,73753182891143743806185641),(985,32644834507276463230066724),(986,9003002018649833939091),(987,227807566732857313112256561172),(988,217895582830901704302031716372),(989,1764780103460438099277397503451156),(990,3547445),(991,959370087072440467),(993,9076798002144061595798),(995,1031441426146426982),(997,3911115109377417396240),(998,7859218291844371521639),(999,9003056068991047327908),(1000,567040617850360804827601248358),(1003,468424944620576788),(1004,11879653420),(1005,1098981675319369875),(1007,9076644861612506980454),(1008,999917878962176150),(1009,1531332185201238101),(1010,9003002020299303198868),(1011,8191345272805987131536),(1012,7969952806079697199254),(1013,9002857885867424686243),(1014,3416421),(1019,1396149973036736550),(1020,16779165879),(1021,26599061526401721494249513),(1022,55617081744409742328225928),(1025,89464347821972611783745544),(1026,9002984002600916123795),(1027,589386341256043423616385643722413902561284),(1028,732896170405942860942269513745),(1029,11879653534),(1031,131407546106060),(1032,9003074085041038983270),(1033,26296424243129542303260697),(1034,3726625148993857298457),(1036,6003850765341599132019749510389783),(1038,1564816),(1040,6937351682840168136618886432178201),(1041,8377402764699436736719141273485337),(1042,16778977470),(1044,101167352135830),(1045,11363577188362316300313),(1046,1062977070777671843),(1048,302090013977359655127617077268),(1050,103367511432038939215175702),(1051,73753035317191154398240964),(1052,12544200349672429264915),(1053,131403519107230),(1054,8449581680390569140357),(1055,8707921674611717644457),(1056,16778649702),(1057,8560320698775009304709),(1058,25691703047370651400871958),(1059,13208332683067693391913),(1060,1387137825644060708),(1061,1126003273486491802),(1062,3383639),(1063,11363577188362316185625),(1064,3837319117087701352484),(1065,1108004270019068102),(1067,74357719601438152717828198),(1068,69218973125745250625945748),(1069,1387141124380270633),(1070,126034501659974905484509220),(1073,11437512782895236112425),(1075,12550840489),(1076,14430150854),(1077,206715098931273),(1078,103371385356380809277882390),(1079,9003074083387744747622),(1080,84628054328766330044620820),(1081,100067035119783),(1082,1032473428561955796012945801221),(1084,8449455562006669402260),(1085,1031427680909017257),(1087,122608030015634),(1088,11364032118995359801380),(1089,11437373172956055093273),(1091,2474711493702446693361194245783597),(1093,16624427273292065200537604),(1094,1387138925357015076),(1095,2693490376279687766041),(1097,9003074083390160969830),(1098,604183958144391328747717304468),(1100,1112510068736827588),(1103,99517413531796),(1104,9224471030624521838694),(1105,84628054247692739853574152),(1106,84628054391824420939399176),(1107,10921269720586299711524),(1108,693278159549389463959103520788),(1111,1098981675453816980),(1112,1826902),(1113,1693418338057363481),(1115,1098978926540464292),(1116,13134568226422339739683),(1117,11363577188362718978073),(1118,465547155562827646124186475260867481624658),(1119,100066363891861),(1120,84628054184644544429195281),(1123,12282405030),(1124,11437512782895235981337),(1125,1693418338057379865),(1126,89464348029139843910148101),(1127,9003074083389556687011),(1129,103366375415968),(1130,30225064149928122012286980),(1131,6287839149721668752245907385352196),(1132,8707894651364685750405),(1133,9003074083389892231270),(1134,131403183644839),(1136,9002857884217016221828),(1139,125906229436562),(1140,13134568228071808999492),(1141,84628054184642345204613125),(1142,2474721398129787400523740674031676),(1143,1387141124380139545),(1144,14056833363716612849684),(1146,609136625364764877852272533606),(1147,9261373532570816012486),(1148,216057726263300),(1151,84628054184646193965113349),(1152,120411020501152),(1153,7859263336088862007444),(1154,102816686612637),(1157,7261360160768445546277880891457540),(1158,66498890031626628634001540),(1159,1031427680908943508),(1162,125905692565650),(1163,11437512780695071825939),(1164,767547911855336759653988171780),(1166,73752592536779443454517410),(1167,59155595247797978153627314209654808612),(1169,103367511432038939215175750),(1171,9002857884217955745829),(1173,4990002658265853808806547877462162),(1174,1769961385082691605),(1176,574473397570472579474476269700),(1178,6937351642939786918200585111257110),(1180,3800421139085892444185),(1181,3837337146331765121049),(1183,107598382910851808959569961),(1184,31435797948630255207292957),(1187,9002826357370961297556),(1188,3837337146331765317661),(1189,3837319117087835594788),(1190,954846687443263509),(1193,1107986125593714835),(1194,855787295844049043),(1196,8560194574892745916561),(1199,999920077985022105),(1200,70126146975193350909665413),(1201,9003056068993060020293),(1203,9003002016999425630355),(1204,828762948696924329),(1205,99517145063570),(1206,9002839869818506780819),(1207,32039854976019254292553746),(1208,302090013829781198936836644889),(1211,574464631308560197744541761668),(1214,1112518865903722660),(1215,114912388489360),(1217,15705284821),(1218,120960708771993),(1219,9076653868811560362134),(1220,84628054184644544429211665),(1223,1032473428561955796012945842181),(1224,102762089264516544363667481),(1225,130307497607341),(1226,11437373172956055117849),(1230,11437445230550092947478),(1231,49872543959127591890526246),(1233,117112149655684),(1234,1031441426817654949),(1237,125357748953229),(1238,8449599696438547783828),(1239,756693258285949060),(1240,9003042540048679772262),(1241,8560230603689764896913),(1243,1026932878649893001),(1244,1107989974220185766),(1245,13422633001),(1248,11363577188362450542621),(1251,1564726),(1252,604183958144391325998468341908),(1253,224307687669805),(1255,9003069581441411424420),(1257,84628054382809525573066757),(1259,10920801280799883427865),(1260,1531274456680013844),(1264,14362026069),(1266,118788399289921860918231044),(1268,1387199398966370324),(1269,217903743264660562530653118484),(1270,12544200351321898524692),(1271,32644834507274264206811172),(1274,130306155282576),(1275,292185284589678529463749853209),(1276,130307833176236),(1277,13208332681419566948390),(1278,963858841145106578),(1279,1466487),(1282,84628054247696038992486420),(1285,846779546632298656),(1288,31435207585268651004436516),(1289,122608030015637),(1290,1531273906991308820),(1291,57430913227220700429025432),(1292,31133086752279891898900521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446302,get4 s2446302 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446302 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c1b5819f089d 0x1b2419c405d864a 0xec404b837b00f2 0x107c29d40978c1a) (w 0xae411f843912fe 0x107c20d8810821f 0xe7c41285cb0efe 0x1cdc360810f012e)) (q (w 0x14042af84a50ece 0x1c0c2a084e71166 0x1e040cf876f0cb6 0xd5c3cf87bb0d16) (w 0xafc0ce8151006e 0x1dac05a83250eb6 0x1d3c0458731003e 0x7e02e875f0656))) (q (q (w 0x7c038405d84b6 0x16340d84097833e 0x43e1c786030df2 0x75405e86bb0ee1) (w 0x25fc3b383e1083e 0x140428184ab0872 0x202c15c84e90baa 0x1dbc24a835b0362)) (q (w 0x1d6c26d819f02b6 0x22c398874f021e 0x174134809706e6 0x58a05ec01f066a) (w 0x6ec09c855f00ea 0x1c0437283390c16 0x1e5c04f87810cf2 0x20744ca870f0d32)))) (q (q (q (w 0x3bc05e837b0742 0x1dbc24a810f0eb6 0x67416084db02b6 0xd6c04b83730e9e) (w 0xcd4306805d04d2 0x67c00f808b0e62 0x174482875e80bb 0xdcc038405d803e)) (q (w 0x20da038c01f033e 0xae42e5877f12fe 0x26ca03ac1b10e8e 0xdec40e830703fa) (w 0x21ac28a840d00ea 0x140425287670e6e 0x1dbc30084e70a82 0x182c3ad855f0f76))) (q (q (w 0xdc3cb8703021e 0xb0445d868b0f02 0x96c3af826906a6 0x1d3c0ce80b5120a) (w 0x1743b5849b00e2 0x22c3988151033e 0x127c3f0401f803e 0x1efc17383c080bb)) (q (w 0xd7439c40718fd6 0x1e0c4594075803e 0x168204bc8ef0117 0x17242e88325071e) (w 0xb742c540bd8b96 0x43e192838f12d2 0x1d6a09cc5650ecd 0x130409c414f821e))))) (q (q (q (q (w 0xfc3a78009012e 0xb3416b82d913fe 0x7c39c814f0bc6 0x7439883250ebe) (w 0xfe3b5875b017a 0xc542ac80e50edd 0x21341098127008a 0x1a2c3b3855f0eea)) (q (w 0xd544778815012e 0x176416689ff0e9e 0x1d7c00f87390bc6 0x74398849b064a) (w 0x67404b40458ee2 0xfc022810e812f 0x242a01fc76b0eb6 0x2a42b081c503ae))) (q (q (w 0x1e6414086c70dc6 0x166c31287130e32 0x7b2022c4d10a16 0x139c2778633054a) (w 0x14cc28485c68153 0x2764418864d0b22 0x2a43b7848d087a 0x13442bc8959103a)) (q (w 0x20b205ec01f0e72 0x7a418180090476 0x20c43988591065e 0x2a43b7843d1272) (w 0x27c00f873909a2 0xcac0f585eb05f2 0x94c2d540a9892e 0x1b0c2a485110cb6)))) (q (q (q (w 0x27641ec89fb01e6 0xc3c1d184a70ede 0x1412886990dda 0xe4034821f047a) (w 0x2a41bd881d0722 0x27c05e8767092e 0x1dc42f581eb05f2 0x17dc17f81fd008a)) (q (w 0x18341ae803f058e 0x7c39c84d10ebe 0x69c1b887430ed6 0x130c17c40458656) (w 0x11da054c5eb03d6 0x2a43b8863b0a16 0x1ce426885f7087a 0xfca054c32b003e))) (q (q (w 0x1040708091012a 0xe417c86c5048a 0xcfc3b885eb03d6 0x139c1f88767092e) (w 0xe84054876f0c02 0x1dac00f8739103a 0xcac0d383710e86 0x165c02787ca8073)) (q (w 0x185c4648155096a 0x1c0c3cb86710f1a 0x2bc45987010e1a 0xa140c484150936) (w 0x7b41d9877f0e62 0x17dc27788250606 0x13443af835d007e 0x13e3b5801f0e72)))))) (q (q (q (q (q (w 0x13a420784110fcd 0xc0c379880b00da 0x1dbc49d8731034a 0x1d0c0228039009e) (w 0xb1c19581a706e2 0x1d7c306835d007e 0x1dac00f873909a2 0x1dbc0d289848073)) (q (w 0x25c01b82e90e62 0x7c39c80390e9e 0x1d7c01f82c70ed6 0x10cc21484fc8073) (w 0x176c2e5877f0f62 0x11627384a50caa 0x13e2c084630d85 0x1d2c280841100d9))) (q (q (w 0x2560d2871d103a 0x64c04a84e90225 0xcc402382390962 0x1dbc0278731034a) (w 0x1dd42b28767008a 0x7c39c860d0072 0xfc16382ff0ed6 0x21ac3b340398ebe)) (q (w 0x1e043b787030caa 0x7c39c89c105d2 0xe4410f86c4808f 0x1d2c3984095903a) (w 0x1d1c3b782b3009e 0x25ac0048095104a 0x1d3c19582d305a2 0x177c1ae860d008e)))) (q (q (q (w 0x7c39c80390bb2 0xfc16382ff0ed6 0x1d43af40398ebe 0x1dc439b833e809f) (w 0x1d9c24b801f0e72 0x129c13b885680eb 0x176400d8961079e 0x243c17c83d30a6e)) (q (w 0x7ac43786530a2a 0x11bc3a180750bd6 0xcac3b58221113e 0xdc40d3401b834a) (w 0x1f4412580750e86 0x3444b58009041a 0x1d7c306801b0182 0x13c19580390ed6))) (q (q (w 0x1e3426884588037 0x126c0fd83b90e06 0x1d600f8739015e 0x2561ef84a510a5) (w 0x68c418876f0876 0x69c1b887430c76 0x1d9c30684d10bfe 0x17dc3af877100ea)) (q (w 0x126c027832b0072 0x7c39c876b015e 0x1d601f801b0e62 0x183426888f10c49) (w 0x145429b8591076e 0x17ac0f5886f0ca6 0x1cc424d80af00ea 0x1ce4110804f0036))))) (q (q (q (q (w 0xe43b5875f003e 0x1e2c04e86428037 0x2cc2cb89cb00d2 0x172c3b387430d0a) (w 0x20440228535081a 0xedc29287710a2a 0x12d422c83290abe 0x126c04b808f1192)) (q (w 0x193434587970072 0xba43b785f70d26 0x183426886250b22 0xd5417287870e32) (w 0xb1c00f87390176 0x1d3c3b5875f007e 0x6944af40398036 0x1dbc27380390e62))) (q (q (w 0xb1c3b582e9006e 0x1d3c3af801f0e72 0x6ca00dc03f0036 0x1742e5877f09b2) (w 0x1dbc22284e70caa 0x122c24e84950ece 0xe608a801b003e 0x62441281d902b5)) (q (w 0x39c38787b906f6 0xfe22284e700ba 0x1b043ba883f0ecd 0x189420985910b5a) (w 0x1c6426384d309b2 0x1763c087030f0e 0xf842b2856b0e99 0x17428084ab0ece)))) (q (q (q (w 0xf7202ec55f0c66 0x138423e83e90a7e 0x1d7c35b860d00ba 0x182c345884d0036) (w 0x7f43b787810e06 0x1741be864280bb 0xc2c08d8189031a 0x220c07789eb06f6)) (q (w 0x232401c803f0ede 0x1e5c16f85f70036 0xb94349866d0d16 0xb1c00f873906aa) (w 0xad41bc40398ebe 0xa0c3a5403f87da 0x1a2c3cb82df007e 0xb1c01c873105ca))) (q (q (w 0x1d7c00f873906aa 0xde415a86ae8073 0x12b40d082df0532 0x694198831d049a) (w 0x7c39c80ad0e62 0xe600d8039013e 0x1aea01fc1eb10b1 0x117c230850313ea)) (q (w 0x141426c843880bb 0xae4274805d0a02 0x1ff202ec3b31016 0x1d61d487a70252) (w 0x157c2b2820d12ed 0x1d402e837b00f6 0x14643988767093a 0xb9c06a82ef04ce))))))) (q (q (q (q (q (q (w 0x1c402785f701ba 0xcac00d860d0bda 0xe43a781eb0ebe 0x210c02a857480bb) (w 0x1cc43b3876f0012 0x12ac24f85e305a6 0x14b401f82f9095a 0x6c2f681eb00ba)) (q (w 0xfe01c874f0656 0x1d1a01dc03b0639 0x150c441884106f6 0x1894263857b0ede) (w 0x1c0438187970e2a 0xb1c2fb876703f6 0x1dc43af860d009e 0xdc43a1803f0c76))) (q (q (w 0x1cc42ef85d900e2 0x14b416980090076 0xe43a7832b0bda 0x12ac2e6405d8036) (w 0x240c169800900ba 0x6c2f6852d0656 0xb1202ec0390e9e 0x189438c86e30ac2)) (q (w 0x11ac26384d30092 0x183402784ab123a 0xfc31d87710ebe 0x240c03883710e86) (w 0x17417c81bb0a5a 0xe43a785ed0656 0x247c42e407b8036 0x1cc40fd87030fda)))) (q (q (q (w 0x1ec3b387370846 0x240c02e82f90376 0x18ec3b8804f0bee 0x1c41b88743007e) (w 0x1d3c195801b0bda 0x1204092405d8072 0x15428e820d0bfe 0x131c0ad876f07c2)) (q (w 0x7ec38187150c4a 0x18342fb876700ea 0xb9c06480dd0c76 0x35439882f105de) (w 0x1d0c01f877100ba 0x6c2f6807106e2 0xe43a7804f0656 0x139420940558ebe))) (q (q (w 0xfe427e842f00eb 0x16c122824707fa 0x18c159820b04c2 0x1dba02dc01f0b06) (w 0x195438287751196 0x18943bf87191142 0x16c26384d908b6 0xbc439880550956)) (q (w 0x37417380d505de 0xfc31d85a300ba 0x1c41b8860d0e86 0x1d3c195804f0bda) (w 0x6c3af85f70072 0x7b201fc14f0073 0x1d0c3ec80d3071e 0x5c263877109e2))))) (q (q (q (q (w 0x37c23280210982 0xb3416c80230e9e 0xfc2f185d10bca 0x6c3af801f0956) (w 0xe43ad801d064a 0x1d743b84023813e 0x1e0438181fb0d82 0xb344ff874f11de)) (q (w 0x7c39c85df0bca 0x74398801b0ebe 0x8c3b3810f009f 0x11aa011c0390eb6) (w 0x243b383c90956 0x179416b82d9009e 0x1d6c011803f0ba2 0x4e200dc01b0072))) (q (q (w 0x1e5c34a40238f9a 0x204c077806b0d16 0x6c19a875b0f1e 0x125400f8739015a) (w 0xe416a810e8073 0x20943a7876f06c6 0x1ce430a88670712 0x60201cc01b003e)) (q (w 0x104405824312fa 0xec18e83030dee 0x185401c87310662 0xc0c120801b0712) (w 0x27c05d876b063a 0xcc42c8801f0e72 0x6c1c480390e62 0x1af43b3403b8ee2)))) (q (q (q (w 0x1dbc1f2876b0922 0x1c0c41280470c16 0x1dc401d878f0f02 0x7c39c83630be6) (w 0x1cc400e875b057e 0x6c1c486150072 0x166c3ec83028077 0xcc400d83890076)) (q (w 0x1dba01dc0390e62 0x1d9c3b582e9008a 0xec3ba85650046 0x1ce400e875b057e) (w 0x8e01c8731003e 0xe3434b827f0011 0x21ec31d87430fb2 0x6c167859106ce))) (q (q (w 0xe439880230e9e 0xee433801a8047 0xcc400d816b0e85 0x141201fc0390e62) (w 0x13a420784ad0872 0x202c036876b0d7a 0x6943a5804707ca 0x18541c488250de6)) (q (w 0x1ea43b882bf0036 0x7c39c8363007e 0x1d3c00e875b0046 0x7e01c87310076) (w 0xe242ff88410e8d 0x7c00d83310c2a 0x6c01c87308037 0x7e1c481568037)))))) (q (q (q (q (q (w 0xd441ae875f059e 0x1d9c00a88068047 0x7c42af85730e86 0x16fc2c885390a62) (w 0x1dbc1db84e70046 0x1e3438a865108b2 0x1d0424d870d0e06 0x145426880af0036)) (q (w 0x251c2d240398bd6 0x864212800505a2 0x23d415286ad0a6e 0x5fc2ab87770ab2) (w 0x121c45987670abe 0x45428a85eb0072 0xbfc00d87410936 0x1dac2ff81510bee))) (q (q (w 0x149c31d8116800b 0x116448c87950b7e 0x281446084551072 0x1e3438a88750046) (w 0x1c0c273864f0d02 0x24ec459876f0e1a 0x213400287710d42 0x6c3a0849b0f2e)) (q (w 0x1dac26880af0bee 0x10ec04a8766800b 0x194422a84870ede 0x17fc00286c30e02) (w 0x1dac24d80af09a2 0x162fb801b0e82 0x12941ef88f70ca9 0x2382011c5ff09ce)))) (q (q (q (w 0xe62f585370fc6 0xb1c1bd89550ebd 0x1b5434f830b060a 0x6c47a88e702fe) (w 0x14542ff837305fe 0x1dfc0b788228077 0x109404f86c3058e 0x14dc470803900a2)) (q (w 0x1dbc077803b0d5a 0x14542f5842d0046 0x1d9c2af86a1018a 0x1d0424d84871166) (w 0x1ce41b985f70036 0xa431c40398bfe 0xf743d186b30ed2 0x80c33182c90596))) (q (q (w 0x193c380884d01de 0x8c3b7403b8e1a 0x1d0424d83e70076 0x1d7a01dc5f70036) (w 0x7e15e82c7003e 0x5b41d8879507f5 0x143201fc8d706f6 0x6ac13488d50772)) (q (w 0xa9c15d841513ae 0x20941d885b10efe 0xfc034881d0c66 0x1d0401985f70936) (w 0xfe273801f0036 0x10c2022c0a51145 0xeec05983ef098e 0xb7c0cf84e7007e))))) (q (q (q (q (w 0x1a04380879706e6 0x198438187ed0f1a 0xcc02289bb0e16 0x193c39c803b0ece) (w 0x1d0400280390e1a 0xfe3b5849b0036 0x140441084dd0efd 0x62435584e1003e)) (q (w 0x1dbc25980ef023a 0xec3b38033007e 0x1c343cb884d0c9e 0x4542ff80390e02) (w 0xdcc00d87410936 0x163b580050e72 0x1d043b8863b0d19 0x18fa00fc5f70036))) (q (q (w 0xaac154863d02da 0x19f440181c9133a 0x81c01985691032 0x1aac0ba83808073) (w 0x170c163854707b6 0xee14886a70d66 0x3ac44582ab0bad 0x18e4148803b0616)) (q (w 0x6f410389170392 0x151c07783da807f 0x1acc01f85b5060a 0x245c0e481bd0c72) (w 0x23e401d403f840e 0xa4150899d0616 0xfc1168809051e 0x2134006849b0072)))) (q (q (q (w 0x1c34340864f0f32 0x22cc3808797122e 0xa62fb82070ace 0xec49688eb0c71) (w 0x81c48b830b0592 0x3c03786888073 0x1294085400f93a6 0x47c04f88790bb2)) (q (w 0x151c11783d700de 0xa843b881ad005a 0x45c00781c111aa 0xe407780eb0ede) (w 0x126c08a82df0522 0x1e64426800d05fe 0x245c38686810c9e 0x159c45987010f2e))) (q (q (w 0x1d0c1b885f7040e 0x1d9c00d87410052 0xa240078638805b 0x3ac1ed86290d66) (w 0xc14164854701de 0x126c01682fd0b6a 0x1a043278799001a 0x1c043cb89170e1a)) (q (w 0x17dc10385671166 0x3e00d87410052 0x1e3400983b903a1 0x1f3c43c40138fda) (w 0x21c41f7809f076e 0x17ac019806f00e6 0x3ac0b6899c805b 0x4c3b8802d0d12)))))))) (q (q (q (q (q (q (q (w 0x19f42be81bb0512 0x3c1f380330ad2 0x1984014874306e2 0x1c2c3cb864f0d02) (w 0x22cc380870d0e06 0x142b38207001a 0x6c3a0849b0bee 0xddc39c40058ed6)) (q (w 0x1d6c3b584d1001f 0x172c1cc4013800a 0x143ad81bb116e 0x1e2c00988388053) (w 0x1d6c1908759142a 0x1dac3c6849b000a 0x8ac14782ac8027 0x4c1008545005b))) (q (q (w 0x285418d86a30d0e 0x1e6445b87590b92 0x1e3438686810e02 0x164c24d898f0a16) (w 0x1fb401485610b32 0x17cc2b388b30e06 0x19bc3b8801b0e82 0x1d6c19082cd0e86)) (q (w 0xb2009c76b000a 0x1a1c10085451012 0x17cc2b386a30f16 0x27b4057800e805b) (w 0x24044802d0992 0x166400981df03de 0x263c01485610b26 0x1d0c33787710a16)))) (q (q (q (w 0x1d6c16683210936 0x1a043808799000a 0x1c0c3f6878d0e1a 0x1dac2f985671166) (w 0x20a2007c01b0e82 0xbd417b88e70122 0x4e2f582cd0642 0xaa410286d90525)) (q (w 0x170410d8799051e 0x11542cb859d12de 0x134430b813b1072 0xdcc1b387390ebe) (w 0x2e450a801306a2 0x3c39a87710bd6 0x19c4340878d0fda 0x1c0438687030c9e))) (q (q (w 0x126c2b385f31166 0x1d6c190801b0e82 0x1f7a007c76b000a 0x18ca009c60706e6) (w 0x231c2f588110a96 0x18ec1db838f09ce 0x185c22c876f0b22 0x4c39c84d10b02)) (q (w 0x612009c78d0936 0xb34190882906ce 0x7e40b04029918e 0xaec03b87af0bd6) (w 0x35c1d588af0b9e 0xb6190801b06e6 0x18c42f588930efd 0x25c427086a10b22))))) (q (q (q (q (w 0x17d421e84790fae 0x1ce426880230ede 0xcc0c48767005a 0x1b3c335811b0232) (w 0x1d7c306835b0026 0x153c07382170052 0x126c1c78829118e 0xb34190801b0e82)) (q (w 0x234a009c2690c0e 0x2bc39c8373033e 0x20446340138026 0x1d0c1b8838f1052) (w 0xc84166800f0026 0x163b580050eb6 0x1f6c34b85850011 0x40a007c371065a))) (q (q (w 0x1d9c1db86cf0962 0x72c44388ed10ba 0x1d043b886a10c76 0x21b2009c5f50036) (w 0x48c12885050d9e 0x239c00485b7013e 0x183400985eb067a 0x21439c875f09a2)) (q (w 0xd9c2fa843d0576 0xa5c073835106e6 0x234c4a9876f0606 0x10141c788c71052) (w 0x1943a182cd0c06 0xcb400d81a5006a 0x2414b84de8027 0xbc41778523052a)))) (q (q (q (w 0x4c409a83030182 0xc2c18380e706f6 0xb1c25881a5065a 0xa61b683670ebe) (w 0x1c5422989630c49 0x183401486990f1a 0x1ce43af843d09a2 0xd441b983670ede)) (q (w 0x17ac1b68023085a 0x1a844dd80c50a2a 0x17dc305855f0ace 0xd403280130eb6) (w 0x6c3a0832d034a 0x26ec0628028805b 0xcb42f5800f00ca 0xe62fb801b0e82))) (q (q (w 0x224c0af825f0825 0xa410385ff11b6 0x1941b687410962 0xcb42f5800f0036) (w 0x8c4044802a8053 0xdfc136826b11ce 0xedc1ac833b0a72 0x7fc28a8441027e)) (q (w 0x17ac00d8741040e 0x14e2015c2c70b22 0xedc28482a7133e 0xdec22982810606) (w 0xc2c18381730162 0xa43b380150056 0x1e3432d87970072 0x3c3a18351065a)))))) (q (q (q (q (q (w 0x16441b987390bd6 0xb1c2fb801b0e82 0x1cc41b683670ebe 0x7fc12a8644802b) (w 0xedc22984410b82 0x7d417c85e30a72 0xb1c00a800b01a2 0x165c2ce80130eb6)) (q (w 0x134430686250b22 0xd9c3a187390ebe 0xdb4007835106e6 0x1e3400d87410bd6) (w 0x2e398832d0e2a 0x3c440e85b10dd5 0xef43b783230206 0x14bc01184b1076e))) (q (q (w 0x72c39a87671172 0x1d0c2fb801f0c76 0x4c01a80650eb6 0x1a843b881a5065a) (w 0x2134005801b0e82 0x1e3438686810e02 0x1cc401687030fda 0x1c5c1a1875e8017)) (q (w 0x16a400d87410c02 0x6c3a08567001a 0x1dbc304875b0046 0x122c24b848d0ece) (w 0x1dac00287310016 0x2e1b88742800b 0x1d0a007c36f0e85 0xadc3a1401386ea)))) (q (q (q (w 0x7e0f98742802b 0x1d0a011c1ef0e85 0x9a41bc402984f2 0xb602c87428057) (w 0x1d0a01ac2690575 0x15c3a1403984ba 0xfe2cf87428077 0x1d0a022c2750e85)) (q (w 0xac43a1404784f6 0x1561378742809f 0x1d0a02bc2730e85 0x13e43a1405380a6) (w 0x16e2e9874280b3 0x1d0a02ec71b0e85 0x24543a140658cde 0x1b613488dc80d7))) (q (q (w 0x1d0a037c9cf0e85 0x264c3a140718cb2 0x1de13481f880e7 0x1d0a03dc26913f1) (w 0x285c3a140819416 0x2264d88742810b 0x1d0a001c2690005 0x4343a1408f88f6)) (q (w 0x25613487ae8123 0x1d0a04bc8d90e85 0x1dc4b6409d83c2 0xbec01189a2814b) (w 0x1ad4236802380e2 0x2a62fb89f680e3 0x1d6a057c01b0e81 0x1e1410740b1857e))))) (q (q (q (q (w 0x166c1b2885c8167 0x18844c840b98396 0x164274805c817b 0x18c30f40598c62) (w 0x17a44e485b680c7 0x35440281da8183 0x3161e385e9095e 0x3463af81cf0539)) (q (w 0x4c2069c19f0e71 0x35e25886350532 0x1ce206fc5eb0c4d 0x4c39c40e189b6) (w 0x1ce2072c9c10027 0x66439c40cf819e 0x3c60ce867e81d7 0x40e1e385770165))) (q (q (w 0x1daa06dc0db0e71 0x42e002874f006e 0x123c21e853d0f6d 0x125c3fd410d816a) (w 0x1d543a9873b0ea2 0x15ec088410f8e8a 0x213a088c177117e 0x12543b7408b8116)) (q (w 0x46e10b8554822f 0x1ce2091c3610e7d 0xcb442c412589ae 0x163a093c0d5095a) (w 0xd9c07b412990e6 0x17b419680a481ef 0x21141148668814b 0x89405a80ef091e)))) (q (q (q (w 0x5a439c4131857e 0x12b42698468826b 0x128c0114139888e 0x392011c5ed08d2) (w 0x214438681c70f7a 0xd4415f85f70c16 0x4ee056835e81cb 0x26e2007c00f0e71)) (q (w 0x4fe19082cd0622 0x1082000c28b0001 0x6c1e5407980f2 0x5562f5833c829f) (w 0x2020abc9a31219 0xb6c048408186d2 0x56619285708123 0x1e6a081c5e90205))) (q (q (w 0x17b444a415b8c32 0x57e00d830c82bb 0x21c20b0c0bb0be1 0x16e41804163893a) (w 0x1c62f6807082d3 0x1a32098c5fd0261 0xd84324416b8bee 0x4ce2fc813282db)) (q (w 0x41a0b7c5f90369 0xa241434107803a 0x2a624a80a882eb 0x1ce20bbc4a10f85) (w 0x51439c41438286 0x5060a08738828b 0x1ce20a3c1470e71 0x33439c402d805a))))))) (q (q (q (q (q (q (w 0x31e0638738819b 0x1ce205fc0bf0e71 0xdac39c417f86e6 0x6160cd87388303) (w 0x1ce206cc0d90e71 0xec39c40cb8196 0x14e02987388077 0x1ce20c6c1910e71)) (q (w 0x137439c419189aa 0x5960b287388327 0x5320b3c1670e71 0x5440a4414d82a2) (w 0x52e0a8814a8293 0x4d2015c1510055 0x634033415180f2 0x18c20cbc5010106))) (q (q (w 0x6662e585c9073a 0x18b42ae84e707c1 0x4da0cdc51b0b5a 0x18ca01ec03d0196) (w 0x213449a419f8b52 0x2e407041a18f2e 0x124c45240b9898e 0x2440a3834c8347)) (q (w 0x119a007c00f0072 0x18ba01cc0cf01c2 0x4943f24091872e 0x69e26987e4828f) (w 0x6ae0e78793127d 0x252206cc0d91345 0x1541a241ad89a2 0x12e41df405582ce)))) (q (q (q (w 0x7342e2864108ae 0x28c05a884f1056 0x59e02981668147 0x180427381770dfd) (w 0x1c9a0bbc445093e 0x6c6390872310b6 0x6ce301838f0c61 0x4dc09684a70225)) (q (w 0x34c0bf83b4825b 0x12b406a8858826f 0x6f62ff862e836b 0x7063b084970e51) (w 0x3da0e1c2c70151 0x24207bc2cf0712 0xe6c31740918c06 0x26ac09a41c58c06))) (q (q (w 0x1ccc07080228393 0x72401c41d181b6 0xec065813483a7 0xecc2d880348197) (w 0x4a42ae41d58c5e 0x75e2ff85ad0c22 0x19da036c06d062d 0x23c0c6818500ba)) (q (w 0xe3c301813e811f 0x182c3ce830a827f 0x7662fb849501de 0xb626c802d0269) (w 0x38403884ab0391 0x18a038c0db03a2 0x69406b4063895e 0x72603e848281af))))) (q (q (q (q (w 0x18c20e8c4e50365 0x67404541db8712 0x129427386048117 0x3e16d800e83bf) (w 0x38425680cf03a5 0x1560a0805483a7 0xebc0a0c39300b9 0x6041d741e1876a)) (q (w 0x121a0f2c0d30712 0x121439287810e06 0x139c3b141e9833a 0x242097c501025e) (w 0x18440cd40918c2a 0x16b42c7419b8bfe 0x188c3d041ed8a36 0x22cc0fb87030a56))) (q (q (w 0x67405a849b0116 0x7162d781c483df 0x2441cb806d069d 0x12f2036c6030c2a) (w 0x7c60ce856b092e 0x6620f9c59311d1 0xc9c047419989d2 0x5941fb812e811f)) (q (w 0x33c0e980390a0e 0x4be07080d3095a 0xccc04281410769 0x34c0098071025e) (w 0x5e40e4812c80e3 0x4dc06b83af00ee 0x34c066832d05e6 0x16c4317407782fe)))) (q (q (q (w 0xfdc4db408580ce 0xe4283831d0836 0x34c25680cf064e 0x18540ed40d781c2) (w 0x5dc0888500825b 0x4fa088c49f09ce 0x260c38f412f8016 0x4de06a84ad0c22)) (q (w 0x4fe2ff881d03a9 0x18403182270225 0x1860d284ad0fd2 0x1b40e880fb0295) (w 0x25430a82d50dce 0xecc1d786030056 0xae0d28327071e 0x13a427284490295))) (q (q (w 0xb3c31885e70692 0x18e2f683670c2a 0x65a036c4e9033d 0x59c05f812b10fe) (w 0x42c05fc053026a 0xe4402e83b50666 0xbfc1c48393103a 0x1b320a0c01301a6)) (q (w 0x42c28082630916 0xec402e84e90e9e 0x2bc00980d30282 0x1417f80710ee2) (w 0x1ae2038c2ff00e2 0x7c43b38141886e 0x134405d8363006e 0x1d3c3b587710e62)))))) (q (q (q (q (q (w 0x22c428040bb903a 0x6b401b80e50916 0xec43b5874f0ada 0x52e0d2873081cb) (w 0x14041b1848b080d 0x174274874f0216 0x1dc405d814b01ca 0x7ca05dc0af00e2)) (q (w 0x1a0c37a82590022 0x6bc02f87950d12 0x156c431813d02e2 0x1e4419c83370fee) (w 0x18343cb865b0c96 0x3443af868b0d22 0x1a43a78363057e 0x17dc1bd8389103a))) (q (q (w 0x18440f640118ada 0x136402b80470826 0x10dc02186b9010e 0x12426c82ae8087) (w 0x172c2ee86110826 0x17fc0218084808f 0x11c422640438762 0x11c021850b108e)) (q (w 0x13943b784910ece 0xafc2b685f709ce 0x1e641d88351080e 0x342d684128087) (w 0x14042d484d909a6 0x13a402140498c66 0x1d7c34584ad0092 0xccc1d8836901a2)))) (q (q (q (w 0xbfc008874f0766 0x1dc403880bb0296 0x65427480488087 0x101c245804300ba) (w 0x1dc4008874f06c6 0x4605780bb00e2 0x2c0d2832d03c1 0x1f2a008c0110e62)) (q (w 0x156c2ca8171096e 0x1e4419c841710c6 0x1d7c0d587970cb6 0xd8434586910c36) (w 0x166c15f888d02da 0x11443b540438396 0x5b41b084070356 0x1d3c2b6859b057e))) (q (q (w 0x48c3a740578ee2 0xedc29786e90f7a 0x1dc02b84ad0072 0x72c2b6859b05fe) (w 0x17e00887310ee2 0x1d9c21b810b0d71 0x20742cd876b02d6 0x1d3c052806080e3)) (q (w 0x1a402182ff00e2 0x15b41bd8389103a 0x4439887710bee 0x15e002805680c3) (w 0x104c24884330ecd 0x140427384e50ede 0x250432384c70a0e 0x6942b683a702da))))) (q (q (q (q (w 0x139c0894071895a 0x12405287e909d2 0x12b40d282ff0e9e 0x1cc43b8805700e2) (w 0x2bc008805f00c2 0x15e193875a8023 0x1b8427485df0365 0x17402b83b280bf)) (q (w 0x1b8202bc1a509d2 0x184400a804f0b66 0xc9c0d9868f0bbe 0x69402b86330eb6) (w 0x4c1d84057938e 0x15c398406181a6 0x444e340578022 0x1de03b874480e3))) (q (q (w 0x1d6c06b89e10ed5 0x131c245850109ce 0x166c1b087b313de 0x1dc40e5856d034a) (w 0xebc0bf874e810b 0x440428077064e 0x1de0388057034a 0x1f400280d50639)) (q (w 0x261c14b80ff00ce 0xac1d982cd1372 0x1dc3ad8603064e 0x69402b801100e2) (w 0x2142008c731015e 0x143a740578e4a 0x1a2446688d680e3 0x1d7c16388c910c6)))) (q (q (q (w 0x1c0438687970d02 0x15b42fb87250c16 0x2074034838906f6 0x15a03bc7710eb6) (w 0x15b40e78363057e 0x2c199405780c2 0x18f203ec3b30762 0x55c074863f0352)) (q (w 0x3744608119140a 0x23fc0028023013e 0x1c94305870d0c9e 0x15b402b874f0016) (w 0x62403084e709f6 0x1e9c14284f709ea 0x454274805d00fa 0x343ad400b8eb6))) (q (q (w 0x122011c5a90b62 0x22c203876b0916 0x1d7c2b681cf06ae 0x342ff86310c2a) (w 0x76202bc6330b52 0xf843b7855903fa 0x124255849f0afe 0xb1c02b874f000a)) (q (w 0x18c42ed86150ebe 0x1d6c00680578bfe 0x18cc2d480230f4e 0x1dc42b680770016) (w 0x1c0c08b80f08017 0xd8c05682eb0f02 0x17403084e7039e 0x44005838f09d2))))))))) (q (q (q (q (q (q (q (q (w 0x2c097874f0ee2 0x11c3b340778022 0xd5c160876b0ee6 0x1d3c0a7875f03de) (w 0x1dc0d986150c26 0x1dc42b6800b025e 0x1dba005c0af0022 0x1c043cb875b1106)) (q (w 0x166c392860b0a56 0x13ec1bd81cb0ada 0x20a023c38f09ce 0x1c0c002849f0172) (w 0x2a4305874f0ede 0x1a43ad85f70086 0x72c2b6859b0a56 0xe3c40e80470e4a))) (q (q (w 0x1a72021c37b0712 0x21343f684790b82 0x3bc30587010e06 0x15b43ad876f092a) (w 0x1dc427084e709f6 0x1d6c36f8056808f 0x1e9c2d4856d0b36 0x10c02386330046)) (q (w 0xc8445e40238ee2 0x1a743a785c1059a 0x21343de87ed1092 0x182c380870d0e06) (w 0x1dbc24a85f50a56 0x139c0e5856d0b36 0x180c3b8804309c2 0x11e008800b0046)))) (q (q (q (w 0x26e434088a70765 0x1d3c38687a70642 0x158c4f7860b0b62 0x72c2b684950bea) (w 0x154443440578c06 0x27bc3a780051372 0x15c3b787250ac6 0x15b42cd875f06b6)) (q (w 0x10c31986030396 0x8c02381b30c2a 0x2bc3b8800b0022 0x112c0a484c48017) (w 0x184c2698447034e 0x59c50981348023 0x6c005402380a6 0x59c07181348017))) (q (q (w 0x11e2d881bc8087 0xebc1d6817b1075 0xe240c087110c62 0x279432b40578c2a) (w 0x61440e40778696 0xeba03ec3ad076a 0x23a041c81d031a 0x16b42aa40858026)) (q (w 0x172043c5ff0a36 0x4c03e80150106 0x184c275863080fb 0x50c00440838c02) (w 0x3c09a81650076 0x3ec126400f8e3e 0x3741c2403b8186 0x172047c5ed02ae))))) (q (q (q (q (w 0x34c030801300aa 0xd04010827c80ab 0x14c0b38043026a 0x4c02a83a5070e) (w 0x2a021c0d30102 0xe2403140538a42 0x2ac0c5807680c7 0x68c4c480a1023a)) (q (w 0x193c380879701de 0x179a03bc0330e1a 0xb3c30a82fb134a 0xf32040c00b0bd2) (w 0x21fc1bd80930c8e 0x140c3af81c309ca 0x2044dd80790ede 0x60c28a875b0bfe))) (q (q (w 0x59409a85e90af6 0x38406d817f01a6 0xbc05040798016 0x21a40bb83d701ce) (w 0x1e5c43180770ede 0x17dc24380330e02 0x1d6c4dd87670ebe 0x1c9428a85ff00c6)) (q (w 0x1d3c03c800b0306 0xf5427f402f815e 0x32c3da800f10fe 0x33c00980e102ca) (w 0x2c0d284ad0bd2 0x75c2a6819a801f 0x17a429c86ad079a 0x179a019c00b0a2a)))) (q (q (q (w 0x78c1b689a305da 0xcb40da813703ea 0x14542f485ff0e62 0xbe005874f005e) (w 0x2c0ac8325020d 0x1de30981d080c7 0x2a03cc39500b9 0xf1c00540818bd2)) (q (w 0x2861e2800a8127 0x2a052c5eb0015 0x145c00540a983d6 0x2e629d800a8157) (w 0x2a05dc5390015 0xf4400540cb8a62 0x35e0f1800a81a3 0x2a071c1f50015))) (q (q (w 0xfc00540e58a6e 0x3a6421800a807f 0x2a078c6bb0015 0x20f400540fb879a) (w 0x44e0ae800a820f 0x2a08bc8e70015 0x1bc00540198032 0x466467800a80df)) (q (w 0x2a08ec6fd0015 0x2cc005407380e6 0x4be4d6800a8167 0x2a09ac7c70015) (w 0x1454005413d8ae6 0x5262ba800a8287 0x2a0a5c1550015 0x133c00540318062)))))) (q (q (q (q (q (w 0x5562bb800a829f 0x2a0abc6db0015 0x14a4005415983ba 0x226044800a82bb) (w 0x2a0b3c72f0015 0x1024005406580ca 0x5b6104800a82d7 0x2a0b8c7850015)) (q (w 0x25c005409d813a 0x1ae035800a812f 0x2a0bcc36d0015 0x79c005417b868e) (w 0x7e00f800a8307 0x2a081c1030015 0x30400540c5818a 0x37e06f800a8183))) (q (q (w 0x28a093c1270015 0x24c4005405380a6 0x2e1f5800a8147 0x16dc26c8967022d) (w 0x3ec04082e70826 0xb3418c80770c8e 0xe3c4dc82150642 0xbe017874f0c0e)) (q (w 0x12c03382110491 0x5140b2818d030a 0x50c0748013024a 0x52403780fb0fb2) (w 0x12e06380810112 0x1d6c3b381e90e61 0x18640ae4089815e 0x39403780fa818f)))) (q (q (q (w 0x26ec05740e58102 0x384097800e824b 0x104a007c4ad019e 0x179a0a2c0f1007e) (w 0x5963af86f70c2a 0x18442d68129010d 0x20403980cb01f6 0x220c2c1830286)) (q (w 0x3a40258559041a 0x44419983e10292 0x50c04080e100fa 0xb7c04481350bfe) (w 0x2ba025c02f026a 0x444383894b038e 0x4941b0808101c2 0x4d401781118112))) (q (q (w 0x612025c75b0096 0x1f20c5c13d02aa 0xb7c19980898112 0x12c01781830316) (w 0x177421b813e8317 0x384069816b0a0e 0x22a44a5413f8956 0x2b424a80ef0342)) (q (w 0x67405787310ede 0x77c47a83d7027e 0x1e5c2ff8143027a 0x6c349866d0d16) (w 0x4441b081bb111a 0x1d6c16f801b0666 0x12e017818b0096 0x25c4d186e502c9))))) (q (q (q (q (w 0x20405d81bb0166 0x182c38687bd01f6 0x50c0ab8725024a 0x1cc017819d0c0e) (w 0x12c1c780770c8e 0x13a42a5892a812f 0x11b42ee81b30ff2 0x9c43de82eb013e)) (q (w 0x214426c870d057a 0x6ec00184130c16 0x32c05d8725024a 0xb7c303814302ae) (w 0x3ec0408063033a 0x12c03b838f0c8e 0x1e2406985068167 0x1ec097841f0042))) (q (q (w 0x4d425580030826 0x1d9c44780508007 0xd840598003015e 0x18c03b838f0c8e) (w 0xbc04082df0096 0x74001c731012e 0x26427681868097 0x19c3b680090136)) (q (w 0x84410685e7103a 0x91c22386130082 0x60c3ec80e5049e 0x50c198814901d2) (w 0x1062ff80030102 0x111c00480c302cd 0x4d40c28171003e 0x14600184af027a)))) (q (q (q (w 0x16630a838900b1 0x6ec04f81390065 0xc040829d05ca 0x44035803280c7) (w 0x5dc273810101fa 0x1c0c30584910ede 0x67404080630f02 0x1d4400184ad024a)) (q (w 0x1cc3af80510ece 0x3c1b180591202 0xc02084ad034a 0x41c004400f8bfe) (w 0x204223815b018e 0x3e007802e8023 0xce3ad873f015d 0x1060ce87091119))) (q (q (w 0x104c03384d90869 0x191c318804709d2 0x4430a81a50712 0x50c00185ff095a) (w 0x13a402380668023 0x50428085dd103a 0xc0d284ad02d6 0x1461118624808f)) (q (w 0x1e1c38c8047098e 0x4d42c881bb1102 0xc24024404782ae 0x1dbc0bb84e701ce) (w 0x1fec34584910f2e 0x67405787670066 0x12b41b080470eb6 0x11e00181a50ea2))))))) (q (q (q (q (q (q (w 0x1260cd813d010d 0x440178047001d 0x59c090838a801f 0x11401489a30756) (w 0x55c09a8171003e 0x1e40018327095e 0x4600183270096 0x4401580d50181)) (q (w 0x191c1d980fb0072 0xe3c2568077034a 0x3c0258003064e 0x122007c76b0007) (w 0x207403040118252 0x34c274802300ba 0x4ac0a8401f8026 0xa600180708047))) (q (q (w 0xbe069801f0a01 0x16b4308803f0021 0x64c20940118286 0x12c4011403f8322) (w 0xfc00f802f0a06 0x4c03e83330022 0x4606985ff00b2 0x191c280843300e9)) (q (w 0x1cc41bd84b10d72 0x214411281310fee 0x1e5c0ef876f091a 0x2c43ad80330d16) (w 0x1dac01b80af038e 0x34c001814306c2 0x28443b34023827a 0x1dac05781c70eb6)))) (q (q (q (w 0x44011812506c2 0x46014801b0006 0x1b5c3b3813d03bd 0x1c0c0a180af0ede) (w 0xba434587810f2e 0x3c1b182bf1382 0x1400880290eb6 0x64428040118006)) (q (w 0x197c281402389ca 0x1160698059003e 0x19c08f8069031d 0x1adc2d880270cea) (w 0xf7407685530806 0x19b4491883507ae 0x1dbc27084e9109a 0xffc281868b0d26))) (q (q (w 0x2d40508433109e 0x1cc420981c70936 0xdc0228361015e 0x34c323874f033a) (w 0xf9c09e800f00ee 0x441c786070286 0xc7c2a88488804f 0x18cc08485df0bba)) (q (w 0xbc00f84b30366 0x18402c804f002a 0x441c786070006 0x71c045404781a6) (w 0xd843b580af0e62 0x494323803f008e 0xe3c00180270052 0x27a405c40278022))))) (q (q (q (q (w 0x43436585910f7a 0x10cc1ff876f0ca2 0x134439884130142 0x25341b1813d001e) (w 0xe3c32380770006 0x3c2878730808f 0x9c0148047024a 0x16c408d400f8022)) (q (w 0x502013c6070286 0x2143238035007e 0x3ac193801d0d1e 0x4409e8027071e) (w 0x125c3524027801e 0x1dac05787670ebe 0xebc1a8874f0053 0x9c1c781e5010a))) (q (q (w 0x3c193800301d6 0x17c02e40278022 0xc9c0d2868f002a 0x44013801d0056) (w 0xe0018005001e 0x3e057885b0ebd 0x460a680ff01f1 0x604425817d036d)) (q (w 0x512013c6150006 0xb40a3844900d6 0x12bc067817b02ce 0x3ac00980810126) (w 0x119c06c8464805b 0x24c25580e10206 0xfe3b580358102 0x1e3448580bd00a5)))) (q (q (q (w 0x7340df87990f7a 0x7dc380870d0e06 0x2c4103849b1166 0x159c2f9875b0e62) (w 0x184402240478006 0x7c30180770366 0xfc01b8043008e 0x7e1f380350e9e)) (q (w 0x12543c087030da5 0x9c404f876f05d6 0x24c25580e1025e 0x1cc4045876b0102) (w 0x7c3a78361038e 0x7e00180af0ace 0x12ac07080db025d 0x15200fc01f000a))) (q (q (w 0x12c4085802f0712 0x4ba016c01f005a 0x1dac25880cf01c2 0x71450c875a805f) (w 0x1dbc0338611091a 0x10cc27384e90826 0xdc35c81410a02 0xbc011874f06c2)) (q (w 0x12c406980af005a 0x22011c003003e 0xcb43ed80df007a 0x8c052817f019a) (w 0x26069801f0962 0xbe200fc0a9029d 0x56400f85e305ce 0x76200fc0a9014a)))))) (q (q (q (q (q (w 0x203c3174023858e 0x1004078881d0866 0x1e2400b80210ef2 0x4bc2f085dd0892) (w 0x24c004816b1132 0x3c200bc4ab02aa 0x4ec17580730376 0x2ac305870d0f7a)) (q (w 0x1dbc2098495015a 0xd8c00187650e62 0x157c00b84d90e9e 0x2405782210032) (w 0xf9425581550126 0x7a00bc0030932 0xe4410e401f8656 0x161c0dc87f90c5e))) (q (q (w 0x141a010c0030b12 0x8432f8401135e 0x112408b80dd0232 0x23c2f085e50bba) (w 0x2040b58899025e 0x7c25581550126 0x81c011875e8043 0x304089875b06ce)) (q (w 0x142011c0030126 0x45c078859101ee 0x1c0c38a80230192 0x2ac0b6860b06ca) (w 0x1cc43b78413092a 0x642af87650126 0x136400183e5003e 0x5c0578021098e)))) (q (q (q (w 0x554255849907ca 0x13f200bc0030012 0x184420984330216 0x1c7440e8083104a) (w 0x143a00cc4a509ce 0x1c439880af0ace 0xc00b80090ed6 0x3cc23982e0802f)) (q (w 0x1a2c02082ab0512 0xafc14f8a19040e 0x71c3ad8033001a 0x1dbc1b185670056) (w 0x17cc3a780af013a 0x5540bd84990006 0x2425880930062 0x159c4a4401f8006))) (q (q (w 0x1d3c057876f09a2 0xc00480190ed6 0x4140084009803e 0x16c027801500ba) (w 0xac30180770d1e 0x69400e8327071e 0x2600480168023 0x5c00480c50009)) (q (w 0x1c940e0872a8013 0xc1f1870710d2 0x180c1c78026802b 0x660048088802f) (w 0x641b080b10f55 0x1c343de83330e9e 0x2bc11085670c16 0xc00480150be6))))) (q (q (q (q (w 0x18cc037829a8033 0x275c27481990376 0xe3c03082a700ba 0x209400b401f8006) (w 0x15f400f800f0c2a 0x1a043de87670e62 0x8842b3860b0e1a 0x2400a85f3015e)) (q (w 0xc3a78019071e 0x1ef4477875e801f 0x17cc2b3860b0e1a 0x4cc39640178006) (w 0x170c04888690b52 0x1eac39481b10e56 0x1ef411083e30276 0x17cc2b3860b0e1a))) (q (q (w 0x16200fc003002a 0x2b400b81630312 0x58400f87670e62 0x180c3a7800f06c6) (w 0x1c34381864f0032 0x17cc05785670c16 0x3e0018009002a 0xdec2e083830c65)) (q (w 0x1e640b4830713f6 0x1244380816f0f2e 0x15942f982a307b2 0x1b400640178006) (w 0xc03080af00ba 0xdc070876a8033 0xe2440e8391017e 0x1f4009875b0032)))) (q (q (q (w 0x5c3b74013834a 0x16a431984e70ece 0x5e0018207001a 0x6600480af0eb6) (w 0x29c05b81bf0001 0x19e43cf8881066e 0x1d7c34c860d0f02 0xd8c057800d0b7a)) (q (w 0xe243a8837b0026 0x63ad80030032 0x11cc04680f50885 0x18fc20581530cca) (w 0x16f40b981750cae 0xa2415580410f2e 0x340e38a190d16 0x17cc091829f040e))) (q (q (w 0x2bc00182bf06c2 0x4004873d022a 0x36001874f0036 0x139c300812d021d) (w 0xc00483e310d2 0x124405887fa8027 0x1d4c39d80130eae 0x6c0008361001a)) (q (w 0x6007874f0012 0x33c07080d108b9 0x1d3c01484ad0072 0x180c008808500ae) (w 0xc9c1d783510012 0x3c000838f034a 0x57417389268003 0x15a416783670c2a)))))))) (q (q (q (q (w 0x1cc43af8601088a 0x294004815f000a 0x1d9a006c0030002 0xdec00b400f8012) (w 0x3c00682c705fa 0x1c0438687970d02 0x2bc2b380150c16 0x1d6c00185f30012)) (q (w 0x11ac315811c801b 0x268c17683b30a0a 0x5e40e4804d00fe 0xc7409c80d701c6) (w 0x4dc06a8127095a 0x419680a50012 0x14000400f834a 0x340578221001e))) (q (q (w 0x13d427b8468801b 0xa5c152868f0c66 0x35c07180071346 0xe3c18b80a50b6e) (w 0x3419082cd0c06 0x1a3a007c0030002 0x32433989fd012a 0xe3c18c8065001e)) (q (w 0x180c00082cd0642 0x241f18869001a 0x4002801b0006 0x30406b8024800b) (w 0x35409384ad0076 0x3e000800d0642 0x15f400580070145 0x1a3c18b84e3052e)))) (w 0x694007838f0c06 0x24002814b003a 0x400682cd0642 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have u96 := (R (R (R Z4075 u32 32) u56 56) u120 120)
  have u112 := (R (R (R Z4149 u48 48) u56 56) u120 120)
  have u127 := (R (R (R Z4164 u56 56) u63 63) u120 120)
  have good : Claims4 f s2446302 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z921,Z1866,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u71 Z368 71),Z1126,Z2218,Z3515⟩,⟨Z526,Z1355,(R (R u112 Z2484 112) u128 128),Z3858⟩,⟨(R u71 Z746 71),(R (R Z1577 u32 32) u63 63),(R u37 Z2712 37),(R u71 Z746 71)⟩⟩,⟨⟨(R u65 Z69 65),Z970,(R u101 Z1935 101),(R u64 (R u62 Z3174 62) 64)⟩,⟨Z441,(R u71 Z1171 71),Z2251,Z3589⟩,⟨Z573,(R u96 Z1421 96),Z2541,Z3940⟩,⟨(R u96 Z801 96),(R u96 Z1634 96),Z2798,(R u96 Z801 96)⟩⟩,⟨⟨Z184,Z1008,(R u57 Z2074 57),Z3327⟩,⟨Z469,(R u57 Z1242 57),(R u101 Z2317 101),Z3699⟩,⟨Z628,Z1487,Z2610,(R (R Z3995 u56 56) u120 120)⟩,⟨Z868,(R Z1737 u33 33),(R u57 Z2926 57),Z868⟩⟩,⟨⟨(R u71 Z320 71),Z1062,Z2158,Z3401⟩,⟨Z488,Z1305,Z2382,Z3776⟩,⟨Z699,(R u62 Z1518 62),(R u60 Z2649 60),Z4105⟩,⟨Z897,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2942 121),Z897⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z928,Z1870,(R u121 Z3041 121)⟩,⟨Z387,(R u7 Z1139 7),Z2222,Z3550⟩,⟨Z538,(R Z1364 u28 28),Z2488,Z3862⟩,⟨Z758,(R u127 (R u96 Z1583 96) 127),(R u101 Z2736 101),Z758⟩⟩,⟨⟨Z155,Z986,(R u101 Z1939 101),(R u127 Z3253 127)⟩,⟨Z447,Z1183,Z2258,Z3610⟩,⟨Z583,Z1428,(R Z2562 u58 58),Z3948⟩,⟨Z811,(R u96 Z1646 96),Z2806,Z811⟩⟩,⟨⟨(R Z188 u67 67),Z1019,(R u121 Z2100 121),Z3333⟩,⟨Z476,(R u57 Z1250 57),(R u62 Z2335 62),Z3713⟩,⟨(R Z646 u69 69),Z1496,Z2619,Z4022⟩,⟨Z876,Z1753,(R u121 Z2930 121),Z876⟩⟩,⟨⟨Z334,Z1076,Z2166,Z3432⟩,⟨Z496,(R Z1313 u58 58),(R u127 (R u112 Z2418 112) 127),Z3783⟩,⟨Z704,(R u96 Z1528 96),Z2657,Z4135⟩,⟨Z904,Z1828,(R u121 Z2980 121),Z904⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z950,(R u101 Z1901 101),(R u127 (R u121 Z3142 121) 127)⟩,⟨(R u65 Z415 65),(R u7 Z1149 7),(R u60 Z2231 60),Z3568⟩,⟨(R Z544 u67 67),Z1378,(R u57 Z2499 57),Z3868⟩,⟨(R u96 Z787 96),(R u127 (R u96 Z1588 96) 127),Z2753,(R u96 Z787 96)⟩⟩,⟨⟨Z160,(R Z996 u28 28),Z2011,(R (R u127 Z3260 127) u128 128)⟩,⟨Z454,(R u96 Z1210 96),(R u112 Z2267 112),Z3641⟩,⟨Z595,(R u96 Z1437 96),Z2588,(R (R Z3956 u56 56) u120 120)⟩,⟨Z833,(R (R u96 Z1656 96) u128 128),(R u127 Z2850 127),Z833⟩⟩,⟨⟨Z264,Z1023,Z2128,Z3351⟩,⟨Z480,(R u121 Z1270 121),(R u62 Z2348 62),Z3721⟩,⟨Z652,Z1500,Z2639,Z4034⟩,⟨Z880,Z1758,(R u121 Z2934 121),Z880⟩⟩,⟨⟨(R u7 Z343 7),Z1106,Z2172,Z3458⟩,⟨Z509,Z1331,(R u112 Z2462 112),Z3792⟩,⟨(R u7 Z716 7),(R u96 Z1537 96),(R u60 Z2667 60),(R (R Z4154 u56 56) u120 120)⟩,⟨Z908,Z1846,Z2999,Z908⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z964 u67 67),(R u37 Z1911 37),(R u121 Z3150 121)⟩,⟨(R u65 Z427 65),(R u71 Z1163 71),Z2238,Z3574⟩,⟨(R Z569 u28 28),Z1390,(R u121 Z2523 121),Z3876⟩,⟨(R u112 Z797 112),(R u127 Z1594 127),(R u62 Z2770 62),(R u112 Z797 112)⟩⟩,⟨⟨Z179,Z1002,(R (R Z2060 u103 103) u120 120),Z3319⟩,⟨Z458,(R u96 Z1225 96),Z2299,Z3658⟩,⟨Z599,Z1470,Z2592,(R (R Z3976 u56 56) u120 120)⟩,⟨Z859,Z1726,(R u57 Z2922 57),Z859⟩⟩,⟨⟨Z293,(R Z1046 u5 5),(R Z2143 u58 58),Z3385⟩,⟨Z484,(R u121 Z1277 121),(R u112 Z2366 112),Z3750⟩,⟨Z684,Z1508,Z2644,Z4045⟩,⟨Z889,Z1773,(R u121 Z2938 121),Z889⟩⟩,⟨⟨(R u71 Z364 71),Z1120,Z2193,Z3486⟩,⟨Z520,Z1338,(R u112 Z2472 112),Z3833⟩,⟨(R u71 Z739 71),(R Z1551 u126 126),Z2689,(R u71 Z739 71)⟩,⟨Z913,Z1860,(R u57 Z3013 57),Z913⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z922,Z1867,(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u71 Z369 71),Z1128,Z2219,Z3524⟩,⟨Z529,Z1358,(R (R u112 Z2485 112) u128 128),Z3859⟩,⟨(R u71 Z748 71),(R u96 Z1580 96),(R u37 Z2714 37),(R u71 Z748 71)⟩⟩,⟨⟨(R u65 Z70 65),Z973,(R u101 Z1936 101),(R u62 Z3178 62)⟩,⟨Z443,(R u71 Z1172 71),Z2253,Z3591⟩,⟨Z576,Z1423,Z2545,Z3942⟩,⟨(R u112 Z802 112),(R u96 Z1635 96),(R (R Z2801 u120 120) u126 126),(R u112 Z802 112)⟩⟩,⟨⟨Z185,Z1015,(R Z2086 u33 33),Z3328⟩,⟨Z470,(R u57 Z1244 57),(R u101 Z2320 101),Z3707⟩,⟨Z631,Z1490,Z2615,(R (R Z4013 u56 56) u120 120)⟩,⟨Z869,Z1749,(R u57 Z2927 57),Z869⟩⟩,⟨⟨(R u71 Z321 71),(R Z1070 u69 69),Z2161,Z3412⟩,⟨Z490,(R (R Z1310 u28 28) u58 58),(R (R (R Z2406 u39 39) u48 48) u63 63),Z3778⟩,⟨Z700,(R u62 Z1519 62),Z2651,Z4106⟩,⟨Z899,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2943 121),Z899⟩⟩⟩,⟨⟨⟨Z35,Z944,(R u37 Z1885 37),(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨(R u1 Z392 1),(R u7 Z1145 7),Z2223,Z3563⟩,⟨(R Z540 u67 67),(R Z1365 u28 28),(R u57 Z2490 57),Z3863⟩,⟨Z759,(R u96 Z1584 96),(R u101 Z2740 101),Z759⟩⟩,⟨⟨Z157,(R Z992 u28 28),(R u101 Z1940 101),(R u127 Z3256 127)⟩,⟨Z451,Z1194,(R u112 Z2260 112),Z3613⟩,⟨Z588,(R u96 Z1431 96),(R Z2563 u58 58),Z3951⟩,⟨(R u1 Z814 1),(R u96 Z1653 96),(R (R (R Z2830 u39 39) u56 56) u63 63),(R u1 Z814 1)⟩⟩,⟨⟨(R Z189 u67 67),Z1020,(R u121 Z2109 121),Z3335⟩,⟨Z477,(R u57 Z1251 57),Z2336,Z3715⟩,⟨(R Z647 u69 69),Z1497,Z2627,Z4025⟩,⟨Z877,Z1754,(R u121 Z2931 121),Z877⟩⟩,⟨⟨(R u7 Z339 7),Z1080,Z2167,Z3433⟩,⟨Z499,(R (R Z1314 u28 28) u58 58),(R u127 Z2420 127),Z3784⟩,⟨(R u7 Z710 7),(R u96 Z1529 96),(R u60 Z2661 60),(R (R Z4136 u56 56) u120 120)⟩,⟨Z905,Z1834,(R u121 Z2981 121),Z905⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z952,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u65 Z418 65),Z1151,Z2232,Z3569⟩,⟨(R Z545 u67 67),Z1384,(R u57 Z2503 57),Z3873⟩,⟨(R u96 Z790 96),(R u127 (R u96 Z1589 96) 127),(R u62 Z2758 62),(R u96 Z790 96)⟩⟩,⟨⟨Z161,Z997,(R u112 Z2048 112),(R (R u127 Z3261 127) u128 128)⟩,⟨Z455,(R u96 Z1213 96),(R Z2273 u124 124),Z3644⟩,⟨Z596,(R Z1444 u124 124),Z2589,Z3961⟩,⟨(R u65 Z840 65),(R (R u96 Z1657 96) u128 128),(R (R Z2855 u103 103) u120 120),(R u65 Z840 65)⟩⟩,⟨⟨Z287,Z1025,(R Z2138 u58 58),Z3353⟩,⟨Z481,(R u121 Z1271 121),(R u112 Z2356 112),Z3722⟩,⟨Z675,Z1505,Z2641,Z4038⟩,⟨Z881,(R Z1760 u97 97),(R u121 Z2935 121),Z881⟩⟩,⟨⟨(R u7 Z344 7),Z1110,Z2174,Z3469⟩,⟨Z512,Z1335,(R u112 Z2463 112),Z3823⟩,⟨(R u7 Z722 7),(R u96 Z1538 96),Z2676,(R (R Z4158 u56 56) u120 120)⟩,⟨Z909,Z1852,(R u60 (R u57 Z3001 57) 60),Z909⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z966 u67 67),(R u101 Z1932 101),(R u64 (R u62 Z3161 62) 64)⟩,⟨(R u65 Z430 65),(R u71 Z1165 71),(R u60 Z2239 60),Z3577⟩,⟨(R Z570 u28 28),Z1391,(R u121 Z2525 121),Z3877⟩,⟨(R u96 Z798 96),(R u127 Z1597 127),(R u62 Z2771 62),(R u96 Z798 96)⟩⟩,⟨⟨Z181,Z1003,Z2064,Z3321⟩,⟨Z459,(R Z1231 u120 120),(R u101 Z2304 101),Z3663⟩,⟨Z602,Z1472,Z2593,Z3982⟩,⟨Z864,Z1727,(R u57 Z2923 57),Z864⟩⟩,⟨⟨(R Z294 u69 69),Z1051,Z2150,Z3386⟩,⟨Z485,(R u121 Z1279 121),(R u112 Z2368 112),Z3756⟩,⟨Z688,(R u62 Z1509 62),Z2645,(R (R Z4046 u56 56) u120 120)⟩,⟨Z892,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2939 121),Z892⟩⟩,⟨⟨(R u71 Z365 71),Z1122,Z2194,Z3488⟩,⟨Z522,Z1339,(R u112 Z2476 112),Z3837⟩,⟨(R u71 Z740 71),Z1553,(R (R Z2694 u120 120) u124 124),(R u71 Z740 71)⟩,⟨Z915,Z1861,(R u57 Z3014 57),Z915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z924,Z1868,(R u121 Z3039 121)⟩,⟨(R u71 Z370 71),Z1129,Z2220,Z3536⟩,⟨Z531,(R Z1362 u28 28),(R (R u112 Z2486 112) u128 128),Z3860⟩,⟨(R u71 Z749 71),(R u96 Z1581 96),(R u37 Z2716 37),(R u71 Z749 71)⟩⟩,⟨⟨(R u65 Z71 65),Z974,(R u101 Z1937 101),(R u62 (R Z3183 u58 58) 62)⟩,⟨Z444,(R u71 Z1174 71),(R u112 Z2254 112),Z3596⟩,⟨Z577,(R u96 Z1425 96),Z2553,Z3943⟩,⟨(R u112 (R u96 Z803 96) 112),(R u96 Z1637 96),(R (R Z2803 u120 120) u126 126),(R u112 (R u96 Z803 96) 112)⟩⟩,⟨⟨Z186,Z1017,(R u121 Z2093 121),Z3330⟩,⟨Z472,(R u57 Z1245 57),Z2325,Z3708⟩,⟨Z632,Z1494,Z2616,Z4017⟩,⟨Z871,Z1750,(R u57 Z2928 57),Z871⟩⟩,⟨⟨(R u71 Z330 71),(R Z1072 u69 69),Z2164,Z3425⟩,⟨Z491,(R (R Z1311 u28 28) u58 58),(R u127 (R u112 Z2411 112) 127),Z3780⟩,⟨Z701,(R u62 Z1520 62),(R u60 Z2655 60),Z4109⟩,⟨Z901,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2944 121),Z901⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z947,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u1 Z402 1),(R u7 Z1146 7),(R u60 Z2226 60),Z3564⟩,⟨(R Z541 u67 67),(R Z1366 u28 28),(R u57 Z2493 57),Z3864⟩,⟨Z769,(R u96 Z1585 96),(R u101 Z2742 101),Z769⟩⟩,⟨⟨Z158,(R Z994 u28 28),(R u101 Z1941 101),(R (R u127 Z3258 127) u128 128)⟩,⟨Z452,(R (R Z1206 u32 32) u56 56),(R u112 Z2262 112),Z3620⟩,⟨Z593,(R u96 Z1432 96),(R Z2565 u58 58),Z3952⟩,⟨(R u1 Z821 1),(R (R u96 Z1654 96) u128 128),(R u127 Z2843 127),(R u1 Z821 1)⟩⟩,⟨⟨(R Z190 u67 67),Z1021,(R Z2112 u97 97),Z3337⟩,⟨Z478,(R u121 Z1265 121),(R u62 Z2346 62),Z3716⟩,⟨(R Z650 u69 69),Z1498,Z2630,Z4026⟩,⟨Z878,Z1755,(R u121 Z2932 121),Z878⟩⟩,⟨⟨(R u7 Z340 7),Z1083,Z2168,Z3437⟩,⟨Z500,Z1319,(R u127 Z2424 127),Z3786⟩,⟨(R u7 Z713 7),Z1531,(R u60 Z2662 60),Z4142⟩,⟨Z906,Z1843,(R u121 Z2982 121),Z906⟩⟩⟩,⟨⟨⟨Z61,Z958,Z1905,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u65 Z422 65),(R u71 Z1158 71),(R u60 Z2233 60),Z3570⟩,⟨Z546,Z1388,(R u121 Z2516 121),Z3874⟩,⟨(R u112 (R u96 Z794 96) 112),Z1590,Z2760,(R u112 (R u96 Z794 96) 112)⟩⟩,⟨⟨(R Z163 u3 3),Z998,(R u112 Z2052 112),(R (R u127 Z3262 127) u128 128)⟩,⟨Z456,(R u96 Z1219 96),(R u37 Z2278 37),Z3645⟩,⟨Z597,Z1447,Z2590,Z3964⟩,⟨(R u65 Z843 65),(R (R u96 Z1658 96) u128 128),(R u57 Z2920 57),(R u65 Z843 65)⟩⟩,⟨⟨Z288,Z1028,(R Z2140 u58 58),Z3382⟩,⟨Z482,(R u121 Z1274 121),(R u112 Z2359 112),Z3724⟩,⟨Z678,Z1506,Z2642,Z4041⟩,⟨Z882,(R Z1761 u97 97),(R u121 Z2936 121),Z882⟩⟩,⟨⟨(R u71 Z361 71),Z1115,Z2179,Z3475⟩,⟨(R Z515 u3 3),Z1336,(R u112 Z2465 112),Z3824⟩,⟨(R u7 Z725 7),(R u96 Z1540 96),Z2677,(R u7 Z725 7)⟩,⟨Z910,Z1856,(R u60 (R u57 Z3002 57) 60),Z910⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z968 u67 67),(R u101 Z1933 101),(R u64 (R u62 Z3162 62) 64)⟩,⟨(R u65 Z431 65),(R u71 Z1167 71),(R u60 Z2243 60),Z3578⟩,⟨(R Z571 u28 28),Z1392,(R u121 Z2529 121),Z3879⟩,⟨(R u112 Z799 112),(R u127 Z1598 127),(R u62 Z2773 62),(R u112 Z799 112)⟩⟩,⟨⟨Z182,Z1006,(R u57 Z2067 57),Z3322⟩,⟨Z462,Z1235,(R u101 Z2310 101),Z3665⟩,⟨Z605,Z1475,Z2594,Z3987⟩,⟨Z865,Z1732,(R u57 Z2924 57),Z865⟩⟩,⟨⟨(R Z296 u69 69),Z1054,Z2154,Z3388⟩,⟨Z486,(R u121 Z1280 121),(R u112 Z2370 112),Z3763⟩,⟨Z697,(R u62 Z1510 62),Z2646,Z4060⟩,⟨Z894,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z2940 121),Z894⟩⟩,⟨⟨(R u71 Z366 71),Z1123,Z2195,Z3509⟩,⟨Z523,Z1340,(R (R u112 Z2482 112) u128 128),Z3840⟩,⟨(R u71 Z742 71),Z1564,(R (R Z2698 u120 120) u124 124),(R u71 Z742 71)⟩,⟨Z917,Z1863,(R u57 Z3015 57),Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z926,Z1869,(R u121 Z3040 121)⟩,⟨Z386,(R u7 Z1137 7),Z2221,Z3546⟩,⟨Z535,(R Z1363 u28 28),(R (R u112 Z2487 112) u128 128),Z3861⟩,⟨Z754,(R u96 Z1582 96),(R u101 Z2729 101),Z754⟩⟩,⟨⟨Z141,Z980,(R u101 Z1938 101),(R u127 Z3251 127)⟩,⟨Z446,Z1182,(R u112 Z2256 112),Z3608⟩,⟨Z579,(R u96 Z1426 96),Z2560,Z3944⟩,⟨(R u112 (R u96 Z804 96) 112),(R u96 Z1644 96),(R (R Z2805 u120 120) u126 126),(R u112 (R u96 Z804 96) 112)⟩⟩,⟨⟨Z187,Z1018,(R u121 Z2096 121),Z3331⟩,⟨Z473,(R u57 Z1248 57),Z2329,Z3710⟩,⟨Z635,Z1495,Z2618,Z4018⟩,⟨Z875,Z1752,(R (R u57 Z2929 57) u58 58),Z875⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1073 u69 69),Z2165,Z3430⟩,⟨Z493,(R (R Z1312 u28 28) u58 58),(R u127 (R u112 Z2414 112) 127),Z3782⟩,⟨Z702,(R u96 Z1527 96),(R u60 Z2656 60),(R (R Z4110 u56 56) u120 120)⟩,⟨Z903,Z1818,(R u121 Z2945 121),Z903⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z948,(R u101 Z1892 101),(R u57 Z3124 57)⟩,⟨Z410,(R u7 Z1148 7),Z2227,Z3566⟩,⟨(R Z543 u67 67),Z1367,(R u57 Z2497 57),Z3866⟩,⟨(R (R Z782 u32 32) u48 48),(R u127 (R u96 Z1586 96) 127),Z2748,(R (R Z782 u32 32) u48 48)⟩⟩,⟨⟨Z159,(R Z995 u28 28),Z1957,(R (R u127 Z3259 127) u128 128)⟩,⟨Z453,Z1209,Z2264,Z3635⟩,⟨Z594,Z1434,(R Z2567 u58 58),Z3955⟩,⟨(R u1 Z823 1),(R (R u96 Z1655 96) u128 128),(R u127 Z2847 127),(R u1 Z823 1)⟩⟩,⟨⟨Z261,Z1022,Z2117,Z3339⟩,⟨Z479,(R u121 Z1268 121),Z2347,Z3718⟩,⟨(R Z651 u69 69),Z1499,Z2633,(R (R Z4030 u56 56) u120 120)⟩,⟨Z879,Z1757,(R u121 Z2933 121),Z879⟩⟩,⟨⟨(R u7 Z342 7),Z1105,Z2169,Z3439⟩,⟨Z503,Z1320,(R u127 Z2427 127),Z3789⟩,⟨(R u7 Z714 7),Z1534,Z2663,(R (R Z4143 u56 56) u120 120)⟩,⟨Z907,Z1844,(R (R Z2998 u124 124) u126 126),Z907⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z961,(R u37 Z1910 37),(R u121 Z3149 121)⟩,⟨(R u65 Z424 65),(R u71 Z1161 71),(R u60 Z2237 60),Z3572⟩,⟨Z555,Z1389,(R u121 Z2519 121),Z3875⟩,⟨(R u96 Z796 96),(R u127 Z1592 127),(R u62 Z2762 62),(R u96 Z796 96)⟩⟩,⟨⟨(R Z164 u3 3),Z999,(R u112 Z2055 112),Z3317⟩,⟨Z457,(R u96 Z1222 96),(R u37 Z2285 37),Z3651⟩,⟨Z598,Z1469,Z2591,Z3975⟩,⟨(R u65 Z849 65),Z1712,(R u57 Z2921 57),(R u65 Z849 65)⟩⟩,⟨⟨Z290,Z1032,(R Z2141 u58 58),Z3384⟩,⟨Z483,(R u121 Z1276 121),Z2362,Z3733⟩,⟨Z679,(R u62 Z1507 62),Z2643,Z4042⟩,⟨Z883,Z1765,(R u121 Z2937 121),Z883⟩⟩,⟨⟨(R u71 Z363 71),Z1117,Z2191,Z3477⟩,⟨(R Z519 u3 3),Z1337,(R u112 Z2468 112),Z3830⟩,⟨(R u71 Z736 71),Z1543,Z2683,(R u71 Z736 71)⟩,⟨Z911,Z1857,(R u60 (R u57 Z3003 57) 60),Z911⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z969 u67 67),(R u101 Z1934 101),(R u62 Z3166 62)⟩,⟨Z440,(R u71 Z1169 71),(R u112 Z2250 112),Z3579⟩,⟨(R Z572 u28 28),Z1393,(R u121 Z2532 121),Z3881⟩,⟨(R u112 (R u96 Z800 96) 112),(R u96 Z1633 96),Z2786,(R u112 (R u96 Z800 96) 112)⟩⟩,⟨⟨Z183,Z1007,(R u57 Z2070 57),Z3325⟩,⟨Z467,(R u57 Z1239 57),(R u101 Z2311 101),Z3670⟩,⟨Z609,Z1481,Z2604,Z3994⟩,⟨Z866,(R Z1735 u33 33),(R u57 Z2925 57),Z866⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1058,Z2156,Z3390⟩,⟨Z487,Z1288,(R Z2380 u126 126),Z3775⟩,⟨Z698,Z1517,Z2647,(R (R Z4061 u56 56) u120 120)⟩,⟨Z895,Z1799,(R u121 Z2941 121),Z895⟩⟩,⟨⟨(R u71 Z367 71),Z1124,Z2217,Z3512⟩,⟨Z525,Z1341,(R u112 Z2483 112),Z3854⟩,⟨(R u71 Z745 71),Z1565,(R (R Z2699 u120 120) u124 124),(R u71 Z745 71)⟩,⟨Z919,Z1865,(R u127 (R u121 Z3036 121) 127),Z919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
