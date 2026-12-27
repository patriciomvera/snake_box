import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2276674 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659287601196) (lf 155653) (lf 155653)) (lf 1062946280693907596) (lf 52232641372183) (lf 3162371)) (node (node (lf 1695903) (lf 1695868) (lf 1695903) (lf 1695903)) (lf 30239992635415) (lf 123710025212113) (lf 3359031)) (node (lf 120409073885339) (lf 106115691372719) (lf 7449960491) (lf 3391851)) (node (lf 30239321546787) (lf 1044949476249747592) (lf 132507192107185) (lf 1106040))) (node (node (node (lf 2483134469) (lf 12482936890) (lf 2483134469) (lf 2483134469)) (lf 11745452199) (lf 8120868937) (lf 3178765)) (node (node (lf 14027071633) (lf 131956428636256) (lf 14027071633) (lf 14027071633)) (lf 35737953558569) (lf 7181459491) (lf 3408193)) (node (lf 6375596059) (lf 1581121) (lf 68727060930605) (lf 3424627)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 1007667) (lf 117657945423896))) (node (node (node (lf 22541666164741) (lf 139650862661696) (lf 22541666164741) (lf 22541666164741)) (lf 62125695672337) (lf 68725987057755) (lf 3408153)) (node (node (lf 1237015) (lf 17046683768) (lf 1237015) (lf 1237015)) (lf 12752216234) (lf 127558852591782) (lf 3293515)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 69826438324327) (lf 3506557)) (node (lf 127555161366664) (lf 647239) (lf 8389615723) (lf 1278031))) (node (node (node (lf 112711552868493) (lf 1597564) (lf 112711552868493) (lf 112711552868493)) (lf 106114751766673) (lf 105784551419033653416149022) (lf 3375401)) (node (lf 1253401) (lf 35738356211743) (lf 66527500738601) (lf 3318163)) (node (lf 1335331) (lf 112713432342661) (lf 1974385) (lf 12214919222)) (node (lf 1053944579064422562) (lf 123709085556881) (lf 14093884494345342271550) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 102266795671606) (lf 1335429) (lf 1335429)) (lf 3288719403) (lf 14899929238) (lf 3252619)) (node (node (lf 5435957261) (lf 15435874388) (lf 5435957261) (lf 5435957261)) (lf 93696104730989123407855654) (lf 141302345490593) (lf 3522871)) (node (lf 10805813403) (lf 140200686117023) (lf 16040943787) (lf 3211631)) (node (lf 56628540153895) (lf 876623) (lf 132507057660081) (lf 10470227992))) (node (node (node (lf 13221568645) (lf 12483231802) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 8120967193) (lf 3211535)) (node (node (lf 1812127763) (lf 16107044964) (lf 1812127763) (lf 1812127763)) (lf 66524279136297) (lf 13134550210374361710628) (lf 3547567)) (node (lf 10805829787) (lf 35738356162593) (lf 68726792233005) (lf 3408249)) (node (lf 26940786663461) (lf 5167947789) (lf 8121147495) (lf 131951596797976))) (node (node (node (lf 79791760605864921497911300) (lf 14362001475) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446929) (lf 68725718556749) (lf 3277083)) (node (lf 47832446984211) (lf 35738222026797) (lf 62129454243941) (lf 3211601)) (node (lf 106113677910169) (lf 680003) (lf 110621361578709332567638062) (lf 3408255)) (node (lf 10994520702001000833058) (lf 1695943) (lf 8523833403) (lf 15033663584))) (node (node (node (lf 253969) (lf 117661166649416) (lf 253969) (lf 253969)) (lf 132504104607913) (lf 140202833862871) (lf 3522857)) (node (lf 2214797321) (lf 34638576148527) (lf 108807751488355205353373736) (lf 3391845)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 62129856716849) (lf 688135)) (node (lf 59926403964965) (lf 132505178546321) (lf 140754603065534) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 12214501430) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 5839167561) (lf 3350935)) (node (node (lf 3288604689) (lf 17046683732) (lf 3288604689) (lf 3288604689)) (lf 93696104730988573316399126) (lf 9445746397716005126304) (lf 3522875)) (node (lf 14832345229) (lf 140200551866543) (lf 68727060930667) (lf 3342703)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 9445818464107209818288) (lf 102264782405656))) (node (node (node (lf 188423) (lf 13893107776) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 6241869851) (lf 3326223)) (node (node (lf 1269907) (lf 131956831289446) (lf 1269907) (lf 1269907)) (lf 66524816023577) (lf 108203214782563847118798918) (lf 3293509)) (node (lf 12819095707) (lf 11806208975238779502624) (lf 131957302051020) (lf 3539321)) (node (lf 89464347826474012186542088) (lf 14832771277) (lf 8523800663) (lf 11275567144))) (node (node (node (lf 110512261177481) (lf 819267) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783085) (lf 123709890863261) (lf 3293473)) (node (lf 100615985504407) (lf 1423172670715281452) (lf 66528037642343) (lf 3391829)) (node (lf 123705863938201) (lf 1613893) (lf 140203907735787) (lf 10200743943)) (node (lf 102816082665643) (lf 62128917192781) (lf 14020088513050138345532) (lf 1278072))) (node (node (node (lf 647199) (lf 688207) (lf 647199) (lf 647199)) (lf 8855301943827497287824) (lf 140202699612319) (lf 3326251)) (node (lf 88520954929289) (lf 69823216705567) (lf 132506789159081) (lf 3359079)) (node (lf 55528357404707) (lf 8486466157489704943750) (lf 13577312605488510992432) (lf 15033491552)) (node (lf 90673421238059478307651620) (lf 6107603027) (lf 141304358904033) (lf 11275272232)))) (node (node (node (node (lf 1089541) (lf 12214796342) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 8120885321) (lf 3178761)) (node (node (lf 10805715085) (lf 14362280022) (lf 10805715085) (lf 10805715085)) (lf 12752183446) (lf 7181475939) (lf 3277119)) (node (lf 2214846487) (lf 7084410014100092207262) (lf 68727060930661) (lf 3457393)) (node (lf 100617059377319) (lf 1794243) (lf 974947) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 126456722931776) (lf 1237127) (lf 1237127)) (lf 26941055115281) (lf 14832853147) (lf 3211543)) (node (node (lf 1286297) (lf 16107110512) (lf 1286297) (lf 1286297)) (lf 94905178124558541550665770) (lf 108203214782563297027211302) (lf 3162443)) (node (lf 14966841503) (lf 106115624206496) (lf 62129856929839) (lf 3391869)) (node (lf 96768366002312) (lf 15906611405) (lf 7986667575) (lf 12886179904))) (node (node (node (lf 1207006482650996740) (lf 16107044931) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 132504104607919) (lf 69825498701911) (lf 3227943)) (node (lf 118209782210711) (lf 35738356244527) (lf 57731273269289) (lf 3244381)) (node (lf 106113677861009) (lf 55531042086981) (lf 140203773485287) (lf 11274616839)) (node (lf 102816082649251) (lf 101553901350691461298454544) (lf 14093884496544902529118) (lf 100066832859176))) (node (node (node (lf 1302673) (lf 16107044943) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 1843297) (lf 3178801)) (node (lf 1270064574955216914) (lf 106115691405495) (lf 7449976939) (lf 3539303)) (node (lf 55528357404677) (lf 44535120437257) (lf 13577312604388730732592) (lf 15436144742)) (node (lf 130304007577771) (lf 6241820741) (lf 141304291786976) (lf 105564659515436))))) (node (node (node (node (node (lf 286725) (lf 11543543852) (lf 286725) (lf 286725)) (lf 129753983303820) (lf 122609976533143) (lf 3187075)) (node (node (lf 927837191354318982) (lf 14362001492) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638307581975) (lf 141302345490653) (lf 3408183)) (node (lf 120409073868947) (lf 106115691372703) (lf 109412288176133265261609002) (lf 3441003)) (node (lf 56627600613411) (lf 1044949476249731208) (lf 141303419347177) (lf 1015815))) (node (node (node (lf 4630618117) (lf 117660227125306) (lf 4630618117) (lf 4630618117)) (lf 12819226795) (lf 5704851481) (lf 3195149)) (node (node (lf 14027202705) (lf 15033368672) (lf 14027202705) (lf 14027202705)) (lf 35737953558553) (lf 59930430972003) (lf 3440961)) (node (lf 4228112407) (lf 35738356260921) (lf 68726792429645) (lf 3539315)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 811059) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 13423370312) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 68725718605909) (lf 3522841)) (node (node (lf 30238247673875) (lf 17046683772) (lf 30238247673875) (lf 30238247673875)) (lf 12752216218) (lf 1071984270166769830) (lf 3342667)) (node (lf 10625756950164884619280) (lf 140750441808032) (lf 69826438324271) (lf 3539325)) (node (lf 1400875) (lf 778319) (lf 8389615707) (lf 1695900))) (node (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607917) (lf 105785658228184424395685918) (lf 3408169)) (node (lf 18143619768329) (lf 69823350956087) (lf 66528037642281) (lf 3342687)) (node (lf 2617548835) (lf 112163408068740) (lf 62129856946281) (lf 12483354682)) (node (lf 1417261) (lf 132505178579089) (lf 141304358756543) (lf 11274936360)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 14430027926) (lf 3285391)) (node (node (lf 2214731785) (lf 16107044948) (lf 2214731785) (lf 2214731785)) (lf 93696104730989123407855638) (lf 1153045214564942032) (lf 3359035)) (node (lf 10537361549) (lf 105015911309487) (lf 130857723322538) (lf 3244399)) (node (lf 56628540203047) (lf 876635) (lf 9445818464107210014928) (lf 92369177608216))) (node (node (node (lf 1155205) (lf 12483264570) (lf 1155205) (lf 1155205)) (lf 1450033) (lf 8120770585) (lf 3244303)) (node (node (lf 5570224147) (lf 983140) (lf 5570224147) (lf 5570224147)) (lf 66524279136281) (lf 13134568224772871192612) (lf 3178821)) (node (lf 10805829783) (lf 35738222010417) (lf 110016382146554406048989228) (lf 3424633)) (node (lf 57727649128487) (lf 7315628109) (lf 8121147479) (lf 10201530392))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 91880723694654925561987088) (lf 12839366271999406669900) (lf 3326235)) (node (lf 84023517438318590189256710) (lf 68723839311931) (lf 66527500755045) (lf 3244369)) (node (lf 123705863954585) (lf 811075) (lf 110621361578709332299202606) (lf 3441023)) (node (lf 10994736874783114616866) (lf 1827023) (lf 1711436586065690716) (lf 1278052))) (node (node (node (lf 385041) (lf 123158724870216) (lf 385041) (lf 385041)) (lf 132503030800529) (lf 123710025162911) (lf 3195179)) (node (lf 3825475609) (lf 34638576148511) (lf 132506789404873) (lf 3424613)) (node (lf 11409866915) (lf 127008023060679) (lf 62129722695729) (lf 1106004)) (node (lf 33538393350181) (lf 132506252353681) (lf 140754602934462) (lf 11275108392)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 8120885333) (lf 3482023)) (node (node (lf 5436088337) (lf 14362116182) (lf 5436088337) (lf 5436088337)) (lf 105015642742935) (lf 1153045214564843680) (lf 3244349)) (node (lf 990879889489084556) (lf 140200551866527) (lf 68726792478821) (lf 3375473)) (node (lf 96218610196643) (lf 1925325) (lf 9445818464106941382832) (lf 105563317338136))) (node (node (node (lf 319495) (lf 12885590080) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 6376087579) (lf 3358995)) (node (node (lf 10403111059) (lf 15436021862) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 14966579355) (lf 11806208975238511067168) (lf 130307833036972) (lf 3187075)) (node (lf 89464347826477860678582280) (lf 15906513101) (lf 8523800631) (lf 11544002604))) (node (node (node (lf 110512261243017) (lf 1597540) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849709) (lf 121510666272924) (lf 3227941)) (node (lf 118208171548823) (lf 1423205656064114732) (lf 62129454243881) (lf 3424597)) (node (lf 106113677893777) (lf 55530505183301) (lf 140203907735783) (lf 10201653272)) (node (lf 102815948431523) (lf 62128917192777) (lf 1711436585126035516) (lf 1278076))) (node (node (node (lf 647215) (lf 1695828) (lf 647215) (lf 647215)) (lf 3959873587) (lf 140202699579551) (lf 3391789)) (node (lf 87971199107208) (lf 69823216672815) (lf 131957033582792) (lf 3408231)) (node (lf 24741763391493) (lf 1646665) (lf 111225344864161882050265136) (lf 819207)) (node (lf 90673421238059478307651596) (lf 5704933395) (lf 141304358904001) (lf 11275305000)))) (node (node (node (node (lf 872488965) (lf 12214829110) (lf 872488965) (lf 872488965)) (lf 11879702695) (lf 8120885273) (lf 3211529)) (node (node (lf 10805715081) (lf 14362312790) (lf 10805715081) (lf 10805715081)) (lf 12282282134) (lf 6778806307) (lf 3326271)) (node (lf 4228128799) (lf 9371810785588751483038) (lf 62129722662989) (lf 3482023)) (node (lf 127005875314855) (lf 1925339) (lf 974899) (lf 10201194520))) (node (node (node (lf 1368199) (lf 131954281152576) (lf 1368199) (lf 1368199)) (lf 62125695672361) (lf 14967070875) (lf 3227927)) (node (node (lf 1253509) (lf 16107143280) (lf 1253509) (lf 1253509)) (lf 94905178124558541550665754) (lf 130857454854342) (lf 3195211)) (node (lf 1318945) (lf 140750441922736) (lf 69826572574823) (lf 3416479)) (node (lf 127555161366694) (lf 14832738445) (lf 8121147449) (lf 1278019))) (node (node (node (lf 95117487743109) (lf 983107) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766697) (lf 69825498701855) (lf 3260711)) (node (lf 6715326495144419672198) (lf 35738356244511) (lf 66528037642341) (lf 3277149)) (node (lf 123705863905425) (lf 46734412128261) (lf 8855513644349823500462) (lf 11275395112)) (node (lf 129205167022243) (lf 132505178579145) (lf 14093884496544902529086) (lf 102265856147496))) (node (node (node (lf 1433745) (lf 983119) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 6510338141) (lf 3244337)) (node (lf 102815008792731) (lf 106115691405487) (lf 7315742819) (lf 3211625)) (node (lf 10773096719422698307588) (lf 1044949476249747652) (lf 132507192107241) (lf 16107044871)) (node (lf 96768634470540) (lf 1531274456545771588) (lf 141304291786944) (lf 13087637548))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455380754476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129754184654988) (lf 14899929286) (lf 3195139)) (node (node (lf 1187857) (lf 15033172052) (lf 1187857) (lf 1187857)) (lf 65425170161687) (lf 123710025212065) (lf 3424567)) (node (lf 981871590655615122) (lf 140200686117047) (lf 16040960235) (lf 3457387)) (node (lf 30239724216359) (lf 647245) (lf 132507057856721) (lf 1106044))) (node (node (node (lf 4630814725) (lf 12483067962) (lf 4630814725) (lf 4630814725)) (lf 16040452267) (lf 8120868889) (lf 3326221)) (node (node (lf 7674638256168252833928) (lf 139653010145376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524816023607) (lf 13134568226422340206660) (lf 3473729)) (node (lf 6375596055) (lf 35738356260913) (lf 68726792429613) (lf 3252619)) (node (lf 8486322024707362447494) (lf 5436448781) (lf 13651140118577370775602) (lf 10201366552))) (node (node (node (lf 40134926082057) (lf 688195) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 68725987057749) (lf 3162395)) (node (lf 30238650343447) (lf 104466155389082) (lf 130857387475110) (lf 3490125)) (node (lf 106113677910173) (lf 565315) (lf 69826438291503) (lf 3359103)) (node (lf 32438613270563) (lf 909391) (lf 8389615675) (lf 1278036))) (node (node (node (lf 918820095555379332) (lf 17047249022) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030833297) (lf 123710025195735) (lf 3424553)) (node (lf 2214797335) (lf 69823350956079) (lf 66527500509225) (lf 3514795)) (node (lf 2885984291) (lf 1630279) (lf 62129856946225) (lf 12886007872)) (node (lf 26941055131685) (lf 132506252353737) (lf 140203773386943) (lf 13892911144)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 122060220711062) (lf 3293443)) (node (node (lf 3288473609) (lf 983124) (lf 3288473609) (lf 3288473609)) (lf 93696104703966975552176150) (lf 1013431976714698912) (lf 3391803)) (node (lf 14832345243) (lf 105015911309471) (lf 1941613) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 94568200896536))) (node (node (node (lf 1613957) (lf 13087801408) (lf 1613957) (lf 1613957)) (lf 26941189365801) (lf 1794139) (lf 3260687)) (node (node (lf 10109185075051814371347) (lf 1015908) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 35737953443865) (lf 13134568226422339960868) (lf 3195205)) (node (lf 12819112095) (lf 11806208975238779568176) (lf 132507057873069) (lf 3449251)) (node (lf 31339370061861) (lf 100344827939109294114897932) (lf 8121147447) (lf 10201563160))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 91882494582086001678942224) (lf 12839492372788973043788) (lf 3178785)) (node (lf 100615582834835) (lf 68723570860077) (lf 57731273498697) (lf 3260753)) (node (lf 123708011454623) (lf 1614019) (lf 110621361574202983892762670) (lf 3473791)) (node (lf 10994736881380318601250) (lf 1958095) (lf 1711436586065690684) (lf 15436316774))) (node (node (node (lf 647185) (lf 13422592072) (lf 647185) (lf 647185)) (lf 132504104607889) (lf 140202833862815) (lf 3260715)) (node (lf 10330428900450345598984) (lf 69823216705591) (lf 132506789404841) (lf 3457381)) (node (lf 24741763391523) (lf 7896134315035445444742) (lf 62129722499121) (lf 14362402902)) (node (lf 59927477755949) (lf 8855378520966094717072) (lf 1153061708313116862) (lf 126455112319016)))) (node (node (node (node (lf 1597603) (lf 12214632502) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 5839167513) (lf 3547567)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (lf 104465886920854) (lf 1153045214430625952) (lf 3277117)) (node (lf 1302559) (lf 140200551833775) (lf 59930565189677) (lf 3408241)) (node (lf 100616656707747) (lf 1794255) (lf 9445818463007429755056) (lf 10201096216))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 104576584825608357357961242) (lf 3391763)) (node (node (lf 1253523) (lf 15436054630) (lf 1253523) (lf 1253523)) (lf 1531963) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 12819095703) (lf 11806208974138999439392) (lf 1957999) (lf 3219847)) (node (lf 89464347826477860678565896) (lf 14832738501) (lf 7986798679) (lf 12215091254))) (node (node (node (lf 7379382255801213173892) (lf 15435874371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 1826911) (lf 3309861)) (node (lf 118209782161559) (lf 1564735) (lf 66527500755017) (lf 3490139)) (node (lf 123705863938193) (lf 55531042054213) (lf 132507192058031) (lf 1277959)) (node (lf 129204227498147) (lf 62128917192721) (lf 2089087) (lf 17046929534))) (node (node (node (lf 9961593105864873607174) (lf 15033172047) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405347) (lf 8265145767599913156766) (lf 3457325)) (node (lf 1269787) (lf 69823216672799) (lf 128108541313192) (lf 3424615)) (node (lf 55528357437477) (lf 4899528773) (lf 13577312605488510795824) (lf 1106020)) (node (lf 90673421238057828838834188) (lf 6241820755) (lf 141304358772929) (lf 139649252048936)))) (node (node (node (node (lf 2483101701) (lf 139650191573046) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 8120967253) (lf 3227913)) (node (node (lf 11879456905) (lf 15033204832) (lf 11879456905) (lf 11879456905)) (lf 104465886920854) (lf 7181492323) (lf 3350935)) (node (lf 6375612447) (lf 9371810785588483047582) (lf 62129722662957) (lf 3359091)) (node (lf 127005875298467) (lf 1053962173398220994) (lf 1007715) (lf 13892780056))) (node (node (node (lf 1630343) (lf 12885884992) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 122060556427418) (lf 3277079)) (node (node (lf 1286277) (lf 139654083887216) (lf 1286277) (lf 1286277)) (lf 94905178124558541550600218) (lf 130857454854310) (lf 3244363)) (node (lf 35736342749209) (lf 140750441922720) (lf 62129856897071) (lf 3441021)) (node (lf 127554691580040) (lf 8707854109071898083468) (lf 1693419988264484920) (lf 1597596))) (node (node (node (lf 95118293082253) (lf 1597560) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 69825364451415) (lf 3309863)) (node (lf 7895918115861830975622) (lf 69823350956091) (lf 62129454227497) (lf 3211615)) (node (lf 123708011454617) (lf 55531042021381) (lf 9372026984762365821102) (lf 11543830572)) (node (lf 1053937981860438178) (lf 114912724066449) (lf 14093884496544902398014) (lf 105564391079976))) (node (node (node (lf 1302663) (lf 1695864) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 6510321697) (lf 3260721)) (node (lf 120407194837147) (lf 106115691405471) (lf 7315742763) (lf 3342697)) (node (lf 10773348923200854310916) (lf 936859236700815496) (lf 141303419363565) (lf 16107233392)) (node (lf 129754184655018) (lf 1761367) (lf 141304291655872) (lf 13892943916))))) (node (node (node (node (node (lf 1106053) (lf 11543707692) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 122060220711062) (lf 3227907)) (node (node (lf 1140957193) (lf 819284) (lf 1140957193) (lf 1140957193)) (lf 93694038668630720082395158) (lf 123710025113761) (lf 3473719)) (node (lf 981886983952621714) (lf 140200686117039) (lf 15906726059) (lf 3309933)) (node (lf 56628003282983) (lf 745551) (lf 132507057856689) (lf 17046757502))) (node (node (node (lf 1122437) (lf 126456320278586) (lf 1122437) (lf 1122437)) (lf 12819226791) (lf 8120967241) (lf 3162383)) (node (node (lf 1204243) (lf 15435874404) (lf 1204243) (lf 1204243)) (lf 31339772715033) (lf 13134568226422340206628) (lf 3522881)) (node (lf 6375858207) (lf 35738356228145) (lf 59930162339885) (lf 3375481)) (node (lf 1384489) (lf 6241755205) (lf 8523817079) (lf 126454038577176))) (node (node (node (lf 79791760533807327459983364) (lf 1597524) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695639569) (lf 68725987057741) (lf 3244315)) (node (lf 47832447000599) (lf 12550750362) (lf 1908841) (lf 3178833)) (node (lf 123705863954589) (lf 581699) (lf 110620845065368920025317422) (lf 3383707)) (node (lf 58827831877675) (lf 1712335) (lf 8523833435) (lf 14362574934))) (node (node (node (lf 918828892453707908) (lf 13422461000) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751733905) (lf 140202833862875) (lf 3457321)) (node (lf 1677910025) (lf 69823350956063) (lf 108807751488355205487591464) (lf 3375461)) (node (lf 2886000675) (lf 56630687899719) (lf 62129856913457) (lf 13422878792)) (node (lf 59926672416811) (lf 123709085524113) (lf 140754603065566) (lf 11274977320)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 6510272597) (lf 3326211)) (node (node (lf 5435957257) (lf 1015892) (lf 5435957257) (lf 5435957257)) (lf 93696104730989123407757334) (lf 1153045214564941984) (lf 3440955)) (node (lf 10805813389) (lf 140200551866551) (lf 62129722712165) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 8892402629997261095088) (lf 100065759117336))) (node (node (node (lf 73735) (lf 109964048269376) (lf 73735) (lf 73735)) (lf 35737416622125) (lf 6376104027) (lf 3293455)) (node (node (lf 1237139) (lf 17046683748) (lf 1237139) (lf 1237139)) (lf 66524816023593) (lf 1892455) (lf 3227973)) (node (lf 10671579287) (lf 11806208975238779568160) (lf 132507057627309) (lf 3473785)) (node (lf 89464347826477860678582308) (lf 14027432133) (lf 8523800679) (lf 139648178307096))) (node (node (node (lf 110511187435657) (lf 15033983072) (lf 110511187435657) (lf 110511187435657)) (lf 97318524526761) (lf 123709890977949) (lf 3277089)) (node (lf 118207768879251) (lf 68723839311917) (lf 57731273498665) (lf 3342673)) (node (lf 106113677893785) (lf 1630403) (lf 132507192090855) (lf 3539327)) (node (lf 96218878664867) (lf 1712209) (lf 1711436586065559612) (lf 16107405424))) (node (node (node (lf 385055) (lf 13422755912) (lf 385055) (lf 385055)) (lf 8855234388183685070992) (lf 140202699612375) (lf 3309867)) (node (lf 10268893321) (lf 69823216705583) (lf 128108608430249) (lf 3539301)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 13577312605488510992464) (lf 15033171975)) (node (lf 59927477723173) (lf 5839167571) (lf 140203706269886) (lf 131952670539816)))) (node (node (node (node (lf 873787397950718084) (lf 131953610063926) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 8120967255) (lf 3383707)) (node (node (lf 9731940489) (lf 131955757547606) (lf 9731940489) (lf 9731940489)) (lf 12752183462) (lf 6913040483) (lf 3326269)) (node (lf 2214846491) (lf 140200551833759) (lf 68726792478765) (lf 3441009)) (node (lf 127004935774371) (lf 1925327) (lf 1007735) (lf 13087473688))) (node (node (node (lf 1122439) (lf 12885721152) (lf 1122439) (lf 1122439)) (lf 35737416605737) (lf 14967087323) (lf 3162391)) (node (node (lf 1286291) (lf 139653412798566) (lf 1286291) (lf 1286291)) (lf 34638710399019) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 14966579351) (lf 141300197744817) (lf 69826572574827) (lf 3375485)) (node (lf 97318121824393) (lf 15906480325) (lf 7986798647) (lf 12483526714))) (node (node (node (lf 42334217674757) (lf 15436636262) (lf 42334217674757) (lf 42334217674757)) (lf 132503030849705) (lf 69825498701915) (lf 3211559)) (node (lf 118209782145171) (lf 35738356244535) (lf 66527500754985) (lf 3178845)) (node (lf 123708011454621) (lf 55530236715013) (lf 140203907735727) (lf 1278087)) (node (lf 129205167038635) (lf 101553310987325458780586000) (lf 69827243663455) (lf 94569274638376))) (node (node (node (lf 1187975) (lf 819279) (lf 1187975) (lf 1187975)) (lf 3691405331) (lf 9371950412022486253726) (lf 3522861)) (node (lf 32437673615379) (lf 96114251522628260181950494) (lf 1925227) (lf 3457383)) (node (lf 55528088969221) (lf 44535120453641) (lf 13577312605488242360368) (lf 15435874311)) (node (lf 90673421238059478307602444) (lf 5704933445) (lf 141303419248833) (lf 100067101294636)))) (node (node (node (node (lf 4630585349) (lf 13087752250) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 6510256153) (lf 3326217)) (node (node (lf 11879587985) (lf 126458870415456) (lf 11879587985) (lf 11879587985)) (lf 104465886920854) (lf 6913024035) (lf 3375425)) (node (lf 2080595991) (lf 9371806279240076607646) (lf 68727060930637) (lf 3391859)) (node (lf 127005875364007) (lf 5436448837) (lf 1007699) (lf 10201235480))) (node (node (node (lf 1122313) (lf 12885917760) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 1810525) (lf 3375385)) (node (node (lf 85772108710020) (lf 1015928) (lf 85772108710020) (lf 85772108710020)) (lf 94905178124557991190806554) (lf 1071984270166769830) (lf 3260747)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 69826572574767) (lf 3473789)) (node (lf 1044931881915957384) (lf 663631) (lf 8523849851) (lf 13423050824))) (node (node (node (lf 112710479126669) (lf 1015875) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833321) (lf 69825364418591) (lf 3326247)) (node (lf 7896026205551422750854) (lf 35738356211759) (lf 66527500738633) (lf 3277151)) (node (lf 123708011454609) (lf 97926090784102505085681668) (lf 9372022478413690945710) (lf 12214255623)) (node (lf 1053944579064430763) (lf 132506252353741) (lf 14093884496544365527102) (lf 13087604776))) (node (node (node (lf 1433759) (lf 1015887) (lf 1433759) (lf 1433759)) (lf 34638307680279) (lf 53332555735073) (lf 3309873)) (node (lf 102814874558611) (lf 140200686117051) (lf 7449960547) (lf 3359083)) (node (lf 1368103) (lf 1044945627757707400) (lf 132507192107217) (lf 983047)) (node (lf 1062946280693907596) (lf 5839052823) (lf 141303352131776) (lf 11543412780))))))
set_option maxRecDepth 524288 in
private def p2276674 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c34327406793da0eec0158066945b104c21287a09457036414c4a29807200ec14f4a2788d217ba512c0d5080d288e27186b89443075c1604a1f8aa217a250ec5bf0d72234c2e54a1787620ee42c84a09942e282250dc1050585286622f845d1249285e17f899b01f60b0a50ac5f30aa61632509c0750c4e1ccc3264a1180f601e418f492d807200dc4964a0f8b7e173a316c70d0c59283620084b4903b169c40e4a0b883a10943d149fd8a5e16424f9c9f313f90d8e1a6836294130bfc19f4a0789d6154c2c94a058aa214b42c84a0386d61012500c2d50581033e067840893ff05fc0dd496985320a5c068896893fb164c2ca83b90a0a0e724fdc437080922de2d388b693f3014c07949f7876a0ec41bd49f586060c0404149f3869a0d3c1bd494184ce25024f8c315062e020a4f7c3e7092527b602680a493d70f341e3859293d3149429088a893cf138c2de49e58a1207724f1c1d303f527860e9816a837f01440df49cb8b7e1772300c7330c020012357c7250d5d1876392861c8d871b0c1c649ad892e133c4d689cb094d250e14d8299044e250a4efc2cb11ad238606280c311c127261aa89c893bb060c25a49db8b9a276648e857893af065449049d5818e16e4145467984c20944041424b849619e403a494f894a1bb64a786ec8c8714642e646158c2a190a314c62900e9199e09981068c27184c33346c780ea1b1c399862687b70f6c2ca49d383360a5a4e8c227063d273e21287ae914b107445246658e5a199240ec5ad10391af635e838c939b02e43ea49cb927a198a4e4c4970949271e06a840a916f16a445b49c581aa0a624e1c2d504560ce2078c0f10371270606a8956937f065414b46db82e606d235fc6db0c170e3430586be937b05fc25a406380c60812174c18505d20a224ddc5d10b3a129a481c14b120526e606a829a936f16dc0c48288936b08fc29089b492e325c42e649b58b8a0b5c2e689b391e20cb24d8c03100660a324d7c4a70b3a17324d6c4cf031206ba4d5c141123e173221cc0b10872041234cc07505ee18b43868698933b234c2e64999933226743df84df0f9526764cc89930f92131c4ce89a30f8e0dac4d387cf07ca0e043e287cb084a13843c480530f6126a62328404934f136c3e549a581a2020a4d1c4130f89268609d832e933f0b8c1964905920a1a2a4cec7cd09961f2a12bc257010526664cc89930f9126664cc85bc8807100c1be499b84da096404149998d721f542d585ad0f8e1ed423489950f120354204499788421efa4cac4250f891ae62d385bc843f027c10f80828c07180c35c838c932710743e24991892e129a4c7c37109de0db2464c5bf0b9917862d982e30a76134c46444ff89f213fc25245df8bc2165c2ef498d8b920ae24c5c59b0b421772369c72d0da526262d982ed051525f64be8083130f03ec18682c292fb07444be498581721ec24c1c3f108860fea4c0c36b081925fe35d838c92fb0c2c160497b86220c4c041497988d217aa4bbc2ed1081258e0e982c692930bec4a4412982520b0c163812d12c525d612780828e8b0c3c14c46178c2e1d142ee49738f6202e43c549718bba25be48c873692db0c1c184808292d70be414c49698332020a4b3c1d303f925960a880f292c7088c04149618a1a163a4afc25f0381257618b829892b716a42d587a706d61e824acc6ed0b7a184c397495786d6102a4aac5bf0a4a1732473c8e70969254e353833492a317142e7467583ee19d42e6494f8e361cfa4a6c1950535252e18285e886ff0d341a7837e92930bf404148d1833223424a3c1950529251610e8943825a020a468c301052919d639f871b0ce91ba646886e892830954041493f8e2a24f639d86e892770bfc16143af87020dfc1d7836291f3136c2de88e306651a9e35388f90b7924e61b584c08ce71cec339493784b606e2335c7350cd524d626585bc908f211c00b493387ca0e02498c4d10b7924be3b588730105207e1f284948dd71cb43754763903e1d8c00b466d8e1a19b2496c15d01e524ae13485928cb71c3432d46378e6618da494c1330209249e17685dc924b01d41c6862912471cd435d4921852e0a6c09a80dc923f23c419a491d8e721c5248dc9190e25242648487448deb1cb437a46898c2a1a2248cc7470e89245e37a89158e5a1d2a489c72d0e55244609780b301b5243e3a586858e5a1a12486c19b0981242e0c484b292131d1c34f4907883621a238ec5a50b9e1c74482c7470e6d240e0ad808292031c742d2461980ea012431387330c3123fe2db84b30b460a3247ec43f0b9523ee02e82048c631adc308c0750c2218c247cc6150e6123de15c85cd03ce0cb2479c14111e523d6478832e91e70cbc2e788f18d421ce639d873891df02e43df48ed87d61242475c6810e4d23a62db849702ea062425384b311cf1b9c378c7470de11a063a3868091cb0cbc471c72b0e5a1a8a470c00500ea181439a86288c130014303c6090c0d237e38d86ec91bb185435346d18e761b4246dc005071a181c39286bc91b3104c43348d78b8a1732307c0050c22183a46ac5cd0b7a234e39c88d18e761ca2467c075049a19e631387330cf123360aa81470105232e276819b037d23260c482a10966168c144418b831614f425948c7918e229c26888a8918f136c26588b0918b1d843b282a50f01) (ReplayFast.packedGroup 6 0x221a471c8e306592a2e3f38a63884a1e2a47dc8fb13e91b6e1a18a63067901060b6860900821b6a0b6c16d030206ba3fdc2890ff60a2a544c13f0c192a1e020817703692a1645f87ad084a223a541c043032206ca29cc5390ae11f96175828a8a37143c3f2851b0d59220618282968e3f09ec304400b9102005400580130e3d207e2148867103e2212391c8730e452a0621488849247282c4918a2c87bf0f7c2484a7f84560cfa53ec2f505e618a20b7c16f094d29ee212879094f3018c00a4a77835e00740d94a7582c229ce05b80bd0e35203630286090c5214e435e4349869209cc4064a71877e0f142bb4a6f827a0b6c19742d984620b641964a598b92049452c4a6d823604742ee4a6b878a0f0c2ec434986920d2c4804a678b920bbc29f85da8fcb143c25683590d59196e3f28a668abb02f42ae46498b9216cc16b8273065e1a7c340868b12321534144898d057629942ee85db0186031410b8167086603e40c7865b0c9129a616e85dc94cf002c00a80130ab9299616e89f294c70c0c4cd4a6185aa0ce252fc6590321297629d85af0bb1143e2878499094d296e29b850f0ae1296617885dc877b0d441de4a578b62226252ac07f00f209c2529c91b0ae12946211886e949f105444c4a4d90ca1f42391c00b0e4520c629a85e88e0b20c4382484b8016212a525c2e505ce1832524c175094d291e282855a948b0a5c14d8135015e037249fc93f0ae128264498175100127ce2e489e49213172416e832d121227924f5c3cf092127962d7853b0bb526d62db8189099e264624b84b4901f002c407466f80ea18b43378649039603e415f498f88ae116c492497f87e6030c05643c980160f22382c0150026002c3824907883e228a432c0bd016e1c62430c0b70e0521761e8892490af0d94203485388461efa1e4c013002a0f22427c9190bb5212e00a80130dc91c8e00a8722908f24642e488438bb614d426247fb830a1fea416c6df08c1203e00a80130e311fee0c086ba8fbf08ec2bc47bd830205b40d847978b660a223bcc12f0166037a3bac3eb0be212523aec2350a2224923adc5bf0e4e1cc4394891911ba1ce44e5832f065a173c08e842f08c2024430886e28eaf12542f1848c8e8f0be419c867901a20a6239dc25b06711cd639a89070f311cd620c842b0f41100e201848c8e67013c1f480a48d3b169c45b819d0d390b1607d830d05891cb618782c08e4b09441308949010603ec162410382060e62391c0130e051c8629680150dc102062f98a0880fb01f404040178ee2005a38fc7850e451c6e3a987208e331e0438f470d8ec21c6a382c7650e311c0e3b588468e031db438646ff8ef21c12372c7570e051b863ba87008d3b1e1c37f455d8eb61b921e4c75d0dc10f063b3869c873b0f242ae434f807a0d3a1b8c3c906e10db61e4836c86df0f241b7436987820d1c1b44015802a0e72005c00b0739004e009839c802f213c00b472390c2005a390c797002d1c7e42e80168e37203c00b4719905a005a386c84b002d1c1642b80168e071ef400b470190a6005a37fc865002d1b963ef80168dc31fec00b469d9086005a1ccc399002d0d3e1a78016869b0d3400b469b8d3a1a6a34bc69d0d2d19c634e86708cbf1a7432f464b8d3a192a312c69d0c49187e34e861e871b1b841c640758dc201d2002c6e100091ac637086b08ca31b8432846cd8e1a1b3232cc7250cb1194e39286528c771c9431d46b58e4a1ad2356c73512fd181639a86048d531cd435646238e6a188a313c7330c4d191639986448cd31aa433446778d5219da362c72d0d891b0639d86c08c5f1cec317462b8e7618aa346c73b0d1910d63728434875b1b941d646338e3618ca37bc71b0e311b5638d86f68c6b1d1c31a40ad8e8e02b22d2c7230b491b1639085a48d831c7c2d245038e06140a31ac6ff0a0518ce38285028c5f1c0428144358daa10d21d6c6c507590e36360838c815b18cc056462b8c6a02b203ac62f00e9189e31380748c1b18ac03a40058c1a0012470c9eb13e51aee01888e0875f0f1435d4129859e26d2040c08102510dfe1bf83ae91d3133c4744619805e186249ac5a91269062e2db818a9313132c4c8455d869e263a2a6c2731311152e1e2854a832300cc0c8418d806606320c7c033031d15261e285488a8f0f142a34463878a1532230c3c308c10d7e1a2835e809300bc0244047805e011a1b4c03506d10f5e1df83d687b30efc1ec43ed8786118a065c03101950f3618785ee843f0f3410f4055806e01521e3c3c707d9037601c80dc81bf00e406f40db8072036a0d2c03b0349068e01d81a28ab70f342ad41a18076068223bc3cd0ab90f2e1e5847688eb0f2c23a4371869e0dc21b6c34f06d9157e1e6855e86df0d3c1b74439844a2792086c10d0871244601c8910948714ec520c497096528fe2fa892388d2123a25dc36b097518b63168074922b11841c689230db9181630280048097012c0dc472b8e5624542ed4a3d831206c251dc4e109c622a251cc56f0af214dc1238924946f07540fe46918d521a4251ac8eb05111a2e3a3868a928b027c4a24a3381ae0a6230bc4550c2d28c623483e5091524063a3890084a709941298082945f14240f0464783a60b02303c0f9000a181c32346bb871a151c35d87350e1127b61f2848c8cfb246439343bb8cfa)) (q (ReplayFast.packedGroup 6 0x2bee12f858c95f305fc0de4af78b82145c2e64af589922bb2579c6ed1191036e09b80da921f176c487828e94a7294c2ed4af18e9224f425246318a3218c2577c44312492bb64f2853b14a5110622085c30b9d2b7e29d8ade95d716742524ae982560a6256bc153028a27d456b49d993b2174a573c4a50b3a172a572c2e505ce2492288c51115c91d7611a875d124a2b962e085cc95c714fc29b892495c31ce44644adf93ca245c25b4a438992290a56ec8c905c623d256dc2a50b792b66167832c95af19e419d4ad5876a0d8a313c6270c420162569c1b3007e03ca568c16f03912b3e3c88acd81721eda565c0c1080d171e2e385d890bb0f5442e4ac98a3a15c2563c15304ce0d0a562c23f0a420cc447885cc958718143598368958308840b481dc84af09ac12b4631927e12920c3c4b30962061c3188368957f0f941c14abd8b42176a4d2c9f5052e0a640cf89a492b714544ad4abb83b605aa55cc175047614744d649fd84ea09dc302426584ca0f8c4fe491f923e174a55bc8c9156b24742b84ab3831206ca558c5bf05c616cc2ee4aaf84c60cfa556caa50a4a237e46f873f0b992aae2e6891d0add2aa61318342954b14945244a95857602a4325c2b9057613f407c864b0d852a16290823b13b516ee3e680bd0b7529a606b8956947f0a9c156880a91e7111447941ad835a138444381ad09c221d621287a48edf0b542f646ff90ea1dba2ddc7cd016e1bfa0d6c1ad0b75256e24c8a48924711544e5481f867a0d0c130896c835b2a142e281ad103e1d4c3cf879d147e10845058a2d1246125424787990f5e115423583e70106256c3c789f5052e086c1a0495b8b4e0aa4176895b0cfa177251fc79f0b8a1e4c15782cb12b61c9c39489190e72173c22287a31246123c3d784550b4e29a24d5c2db152a0cba40fc1ad150a10944d5881f0566171421584290836219c4428883092a123c51f83e708aa11ac448892f0b4e1ae439389190bb2272c29a853b05da2224408836b033e13124d5c425035a2a1441989ab103f222c215881e90c302f443049ab85960acc2e28245110e14644d589db110a0f3c24a4aa184f60fcc3604a9f842e083c0d74a95822e0aea547c20f075d29d624c84a485d309cc17447e584e603143f24539846614e2423c5510bcd19c635e849b0c11183e3aa87bb124906b60d685bb8f221094410440384620b9419642b78cd618a20d6ca85151e1e7c54a85c5056e183c3d481ad153e256c154878f0b9a1cfc37b87371232183c3d4895b0f3a1d4c2108a0b0b7628b43cc85f50f5e211c19c8299052e1afc115821b01ae276c2b8826f079e14ec04e87a708060674016834c835b183c3d487a50a320adc4ad82a90f1e0b343c687890ea61e7453987a50b8a158433887af0bf2169c2108a2d0f3206b43a486bf108f0b544fa85dd07ce115424641ad88421e6451685a705521e3c2e2893d0e7228e42e58497035a1e9c389836b033a0a5c16a8846947324f439c84a507f2172a338c5f514150ade2e287290e720adc2e685cf088a1e8c2fb8a9f0f510ade15b82a90f1e1e743a982cd0f1a1e243d286710a1a14643d4826311f723ec19c46718f4a1e2439786f70e521ce449e85c50b9611143d185f70f5206b6154878f084228b41fc8799094a12b424b81ad0f4e15c41b58a730a6a067426242b7856e1ea4307c5f714150ade39487390b8a2a9454f82b70f120b342e287290e72172c22287a30bea1ebc53a879b0f2a171439487391362172c22186c30e4e24642d38a670d5a11143d1878d0d021e743a887530ce2183c51c811505e2296433c85dd0a9a108422a878f0f3212341f38aa094731cbc37b87310cd21e6c3a88795147218a404a808f036a05dc3d246718b8a1ca439c89b10b96110c36186710e4e24642d38a6703961ab436e865f088a1cbc37b87310cd21a2c5548413147218a42308095011e272c2ec81b305da14ec0c84aa984f60bc407b82be856f1ca439c87271232171428885cb088a1e8c2fa87af0b4e0adc3d24a958f260abc54a895b8b7a10845058a2d0b4e1e643d7895b154f11a42024a958f260b2c157879b0ea21e542e287270e621ca448c88dd0e720b642e685cf088a0eac22187a3154e1ea42f887af0b4e0b7454a832f065a13e4536824312492a9e3c982cb0b8a1ca439c8aa58b9a2a7e28c87a4951f2a14547842511162a7c2fb8a80954709cc4db4aa193ea0ce254fc2b3153e1ca439c873111ba1c9c48c8871108a1da42e2883305960b645378a9b0b9a173c30883ab15421b0c220842f110a17c444885a705ba272a550c8330596171454f87290e721734393891909f22a5444885f115012a7e2de84290b4e22142f88890953b0bb42ed470785da0afa295c52b071a1c1a3b7c76f109a249254dc243153304fc19a4a958b4e0b742ed4a8f950a2a3c2128833152a17141598a990e521ce454685cc95331ae421488910bea221254bc42b10cd2a5616687ff10660acc2e28429110a17d444885a70d721c9c48c842b0836219c4418a950bba27cc22a8a0311112a563b5887305aa0bb440886bf867228ac33c462f8d7e112a15bc4990a6e18bc15b85da95270c1414c4a91823e0aea4d8c4490a3e172a3afc9b10ebd05be24d816e951f15842e28321048a0b2c2ff85fb084a106c4418469091a0f3c4ed8a8d8a32) (q (ReplayFast.packedGroup 6 0x1a764be81d3058e03ec4ba869d0e431f9c05c878b0dff10943f8469d8e42258c00a897d03a60b1c07d89750c8e0b4c2968b6b048a0c8428681d3058e03ec16a81fb02d609c458e809f014602140d2872d0bf6043434e88ab11822c7c459469d848a002400882af0d3a16f439387310e5e246446e86f7066615e42b8849509ee1d5c2df8a1d0bba14fc53683a108fe10bc37f4757914a2242390c6470c030b5403dc2d30e4215845b789e103a625f40fd827114aa027c051807b10260b0416386010eae2032071c333050e038c0d9480d911a228c05c859b883e1eaa147c4dd02ee0d745b44287851e166c14346018542021428c824509ba05842d68adb11f21c9c39887290e5e1a04334893d0e721bdc2bc857102d62dc40bf8177146a1e0c14781b30b4209dc25280310232172c1a2839f06f220343004813801e074c160897b06260b1c4be8b73102207ec04f80a3103210744098757821a1d5a03dcb6f13c225f40e9807b04e307ec0b5821b04e101ee5b98b6f00f601e45bac31d0c8d1c865b98b6f13c20b4c004896303a625f4008881503f6080c0b58721043609c404288a903a605ac0bf82030a1a07ec11582a1110e1dcc428816105820b545ba859b0b4209dc4558a3b13ce1c9c39887290e5e1a0446e86690e721bdc147833314ee172c4d8857102322036221880c96eb074c16082d502d605fc4558a35854228ec2d68a3515b52dce0e9819d02d52d860ce829694bf1f9c43fc88709c22232169c2d3117d217e1dc81128f07168c2cc828885a7258c1698783001622ea3c1c1d312fa080a169c8ad10fe074c160897d062625d416a872d16c2136c41f87f310360abc12285ad15b61c9c398868111ba19a4196885f0f06074c0f182b502c22dc40bb82d30d26182413b8a5f05112dc60d78a5f82fe05aa43fc1d312fa21fc0fd48b594be292a43fc22b16e2074c4be82030a1a22b4461887f0fe625d407d82c690ff169c26d885f10fe1e0c15785bd0e4e1cc439786810cd21bdc2bc85710a7e14ec45a816b02fe06740d98a771036023c1718289051e23e44fe81190c512dc641f8b6f801e074c4be872503f52db6063846092fb25f432349e1832e278258bcb170d7125d600789e304ba25d23fac8ab1172146445f47ed8fd61fbc3fa8af50fd925f60e9800f00ba25244bd82c7026225f458e831c96d72dac5b688a709a622a25b6c4cf09ba22c25b5c7eb0fde13243f64b698a3212b25b3c5970b992d9646088a30be222e23cbc2ed0f2d258e080896296c7138c3758913094e16644f34b6185fe0b0249fc53b127d2d7e08781fa8ceb14940ba867496bb01d43874b4386860cf4136896c965b02e4408878f084a2062588c1010585284e45782e31029262e5a4829702d6088c18d454f9426050a285c98b136d002e297852d0015075e0eb852d0a9e142a324c2a30c912b161678ac48f83003c3e0475d84921d72097c3bf025d01061538040901b0f1440647fb854e1fea1a9c34506a52bf62668b4295c70f145714a198b6e2bf24ebc3c31431263e1e1898e8c030d1430047c18022275a307c7c10c1d1c862978720928700ec4a142bf84f20afa56dc5ad15b52c2e2978b0a95370ab454d497f84ee25fa025c25d0095272626689c8852316cc148481d8be62cb234ec69d103901f603c807c94e713ac58847fd817229ca1e4c7fd0791203e43e880e873b00f41ce4371807a0dc21b7c03d06dd0afe2e281c5057d068e0b481a28b4b275434485a496b7074416040af815e03ca2b6c669035d04be2b6812e96b3024c048857496af099c2b44b5585f20a5a49cc19b09de24e25a9c7390b952d465a58ac713e91bd637a874b13e5248601d892086db00f41b64b4f93ea28ac0414b4d83320c2c14b4b4b86760cf412a8b0892df25bc4f94991832e12f21abc4cd13210d4e1a9835711b52d2614d8135052d1b863e580bd0dc12d1e18785e8968b0d0c19d830716112d0e22289c90dda174a01dc03900760a6a5a0c199062a0a5a46fc51911be2ca259fc19b0535037629088c8816702cc06e4b1f8b5e14ec28c84c915ea15c416a8713052e1bc40bf8b1e967b16bc17285450bb52bd62df851915e92cee2648b398a322ada370c6e1016e1f2a59bca730f112cd616789548ed71f143b580b713ae2182599c833047e1ffa579c51915e62ca2598c2f906752cbe1828297068206645844b2d860e2cae2ab85e8965314645924b278b6629f4314845b0bb92c9624b84c9094d2c8628c85bf16412c8e2d78a429643172c2d7853b0e6e1bc458f429184e60bb41484b1f892e1324259485d8c9623222b4c051038104be42e85690c69037609780dc909f067414d484b804e03ca193c5bf0b5e14ec4648ab70e6e0c9c427436380520d8a04ec1bb013a06f23e1c7c31095130e277836b09852c76111822702d5004e0098015069e2a9c3804a378a5a28da58dc5f3060a0cea58cc5c10a261732338c4990ce11aae133825513ea020c14ec0d10539180630086ab06bd2c5e46988c8962b1ba42534b138cb21832584c15316112c462a784ba961f09a40dd4b0d8a9e12f2585c25f00c52c260a28082811b02340478578960f053c1a1421f860a0cf419d8ae9043d2c1657585cc960711a42f885e69603154c2f381390bd12bfe2d484d70b7903f607e843c95fb26dc0c485a30965) (ReplayFast.packedGroup 6 0xe524c9cabd05111c3605a80bb0e1912a605c89930fa105de0bb84a890872464340884297af29dc023484386d62604060884297ab04ec121833297a7085c1444843850e0a2c0bf85a110852f4605c87b4806300c40198286962b167458a4bcf846e038a5e6cbcd10160aa441e4bcd85420abc40c4bcb8b7e26c45714a0d846e2b62049c0930a9d18e637886810312135c28583970f0628322a2c6f10d020b8c0c489b70a160e5c50c827504ee04942a280cb0c7218f45e5860489530d74254450b8d022464285480985c60b744044bcb8c5a090c53b4bc9882e103c4464bc78de22464259859d14b92f0e2788bc2978b115416a85dc97870fa41c04bc1848a2c7a484c24512112efe05a80bb069d2ef60e1816a909f03544278a949777125c2678aa49773105c4414bb78e1215225dac1b9049e09740414bb381721f325d8c0b501761c0a5d7c0b501761c022ebc59d0bae12ca5d6c0b90f711f2605c87c8975702e43e24ba981721f4a5d3c0b90f8d068e16082970442068a5d2c32d065e090c2a74ba38116153a5c0c03717012e8620987c6973f0abc11b8334973b02d415bc0bb0dc9072e15b81ca973702e43e84a95816a02ec38c4a9195222a525ccc19b131516c644885b111052486008892094af295c4604b8f916e00545c74b97889e11445bb495d81a22572355c19b0d552e560ac814901052bee2768afa9727201c297852d101d2e4623785e6971f21f438d4b8d85be08d41964013916e004a5c5c25711952e2612e81b88b17162c051858c970f06742604b85810627c45154969807627c44b4494f929e252a5c1c03b13e20a5c14c819f01a2020a5c0c04f01052ad655a85cc929f0d544a74b7f89f22a3a519ca330e312a5e2128a96873b13141ce84bc96fb13b42a984be8ab315642624b7b85aa17ba14fc30f053d2de61b58aa696ef22dc43e80150e012dd62a98b02924306744904b718aa613ac2c54b6f802a0f025b4c039007a102a239c9f10bd617a42398b518aae020a4a5c5970c85087e10f894a871f154c25e40db81b61012169c38f05a509c61c7827080f70e3c03d42c5871e0b124a0c38f12812d161c78b4496870e3c5a148fb871e23ea355c38f0d55004e1c78012969f0e3c5a74b4b871e2d42597c38f165d2b5e1c78ad696130e3c584481f871e207a4d2c38f1349095e1c7825694f30e3c53c46bf871e1afa36dc38f0db519e61c78678802b0e3c00a4747871e1d1a4fac38f13e925161c7894493e30e3c4f8497b871e25ea4b6c38f12d902061c7808092d30e3c4b44253871e094a4a1c38f1285266e1c7899a92070e3c4814949871e2522041c38f010523361c788cc8097012c0b5871894ab08ac0e04a3f8b3228fa525c4dd094d28fe28e84dd149128d627583e506f5278e11f899d859225f615282d7065925d632c8a4a92c71ad41b44655811e15da002c0050caa05ea4acc56b065924fe34588dd0e720aec19689ab0b9e10c43ae48f989b62b6a478c23f0a422ada475c5a911a9239e28f85d2916f02f43e148b1848a0cb2064c0c90c09229629085cc90fb02dc3e141a182d206823cec2cf15591e5e48985bc8e4b033414d439783120a1a1c7c38f10f90e561398796871f1e741ca8397071e1c92450c1e30a65227e4788ad886cf125c1b388e7139121ce12f81ba90bf08f44924841899625644c4483985620cb23cec873084a1e72409c99f11e223223f6c27701860a32392c0b90f851c8613987970d3b23ac2de4601855e267457f42d3958e25245a5427196922d340414201859e111448f40e3859e2b64478895480f70b145b98b6f13c201ec07187dd0fb20a943f840e380f60b145b98b6f04e225f40e98a3f040602e429782c10f5218043c9407b858a2dcc5b789e1001e074c4be82710fda0b0416a831304021a74390807b102e20ec0fd816b045605fc07182d280f7074c16289e116de0b0439082d500f6204a34ec00f03a625f413882c10626080416289e10e4a1a743f584db0fe11a7600781d312fa0b144f0827105820c4c100872505aa01ec34e47ed858a2dcc5b789e104e2074c4be81fb040605ac297821b14aa2dd2392c7ef147622e2169c0b90f510b1600781d312fa09c439282c504020b4c16a86468e5b10943d44617927e2c92100c2530a5e0802169c97d03a61c9416289750e5a09c4169800f16d62dbc0fd820304561fb428683b9076617ec41c88410c2e222c45888bd117216bc2de841d0e62228446e849502760cca420c841115e224446082af116e23e409d84950172282a420c5bf15da229c44488b3055e22dc47c841d0276125444f4839906e20e44208af510751c96138800f03a625f432389e3128a1c944ba820301f6217a3f6c22b04a61fb2392c1d312fa07ec0b5821b034909c60e9897d040625f40e9800f03f61c9413888139066203605c883d0eaf10943c9469d89ba2dbc41b427192c60054296897d03a60b1c07d89750d3a1fbc1388617855e22e2138c00f12c6191c0e9897d03f6251400a82c701f625d4190852d04e2028c0b5869d05a61fbc44582d50eae1cb40ce88bd0bf622c445c85bf0b4e043420e8aff11421c9c30b84908eaf074c4be8963002a0b1c07d89750a5a05ac0bf864703f608ac34e88a90fde0b5440b80b90f52038c27088b881c722e456d87270e621a0446e866901c5)))) (q (q (ReplayFast.packedGroup 6 0x59c0c7407594a60ccc29f813d027e01d45e584430b9519963e586e11005197612284dd0d4a1bdc2bc86a1127a05bc35186650b7e294c29f80750b96110c4d8853701d6282c23c84230d861ab435e865f0d922b9454183d680eb137412280eb0e861cf446e86690dd60ccc0b7813d027e03a40d9803300ea19740c88a87068b0d141a584a495cb137434f86a10d0224f4147816f0c12030c13b828a950f1cdc3a1868111ba19a41998a87027a04fc5f48628916b146412285bf0b9a1d0c46e833515361cf4375866905ca0b8c26e816f01d206cc01988b495c716fc39b8743123223742ed89cb065a0cbc29f811d0492153a568cbd10f1d29c617282e70c5219ac16e824515ca2b8c52d84990e261c5431a893d15a1245602281b28dab0f5c2ba450b8b7e26c4171899f171a0cbc2e78511049204f457744fb83120b8c2df80eb141611e448a8403065e2a6c09e86110d6e1b8c538850b0e6e23242e78449124a13e427d85db0e9e1d3434486d5072e286425c80c709b20da2285c6810a162db41cb4a718886173c39b868101ca0e5a48ac5bf0d3e1a8434089190a161ce41cb85db0b9e031c06285410892110c48a491b94d6246c53844d389a6206a522c9470f5116ee201832f023a2e92162c2c50b75286e24b879c91e30b3c478497592ea0632191c78b0f5a1ea43d38bc10f4903ae09882b1064622e41518819055a1fc43c080eb064f13b40cd8a1a81d704c415888ab064e03aa519c4f104ae15a40cc81ba8ad313c412b8569010503ae09882b1064622e415687f110de13c4151881901d6097c0dd8331832a2932075c13101c22ff41588807059e04c4158832311720ab43f8886f09e203845fe85bf054620645058807166a1cdc3a1891911ba03ac20a870d11320cac16a85dd066211541158bf50e3206540dd432b937e28ca193c131056222cc4558323117203845fe82ad0fe23024403825f02620ac44558c0917e204c415882a3103222ac15687f11812201c2df85d50642301428681fd064e06540e9898a864f04c41588a4c864704c41588c0710de15840708bfd0546206415687f111561fd419188b3033624e4522432389920cac191832698170b3c5f64c07884604c25cdcb9b0f552f362aa80828bc30c845e641318262301c2f08bd098132cd4292873d0dd62722603c13118071e3c15287aa979b2f3460182a50fb1300e5e687f0930b08fc564490d920603ca1cec06b028504c64868a0b0baa0c840988965180e2efc6018bb3033600ec14b8b49073a08a44818083009a2e2c23b839b079617ec4f7898498072efc459819b00760a5c5a4839d0452020c43784ef013925962108b9a826324340988964930b104c4344965973626144b28bbf81aa271c4a68bbe92cb104c44d4131921a04c46018c07181212bc50588ef00a602d44a3893306e203544a68965056d225e1b88897126713c44994c0988422e6c4864c07930a24324dec0d5144a0a6c1b289bc980b173439e86eb139210844554c0395da0cae264851906552bb605c87ca81bb0b3c06e498597360abc4c2432b8b7e0c9c1958aec97cb11243564b3b868e0d2c258494781721f3a486c7ad0f562fec3c589470f4e10843cc84ef121a0dac51649478f562fec3c589470f522afe01d84210f3213c450d8195166d286e5a482570375251e2df813113ca1d2439c87a515ea146419588c89057110c2e748098a762cea3b1c39b143504c61718131103604c416e82d50f5a0e64415461782ea147430b413197ca04c41718bd082630b5416e8be5026220241cc80b90ec61f6a404c2d505ba0abc1cc88288fef125c2678a488ec70b5451480bb016a1b940ca894701a203bc0dc81bd04ae131c19182d50dca1f3c5b08521064e1f32386c027005a2afa098c2e305ba0b542ea832117ca1d8c40487f702621c323b1c0b5073202ec4148763052e0abc0ca87da873302d451480b901760a6414b82c3058203440b4839902092f9616a82e30f1e2fec3c589bf166d282e5f284a91415300609f862897ff0ab439b8bff0d0206041ca4a918d3e1a043458a910a992ffe13982cb0b7e0ab439b87430d021a2c48c88dd0a9a0ba43f2898d0576272c2ed8a9b015219be28084330cdd282e50588a297cb107c2548be497fb1eb415888be97f70ab415787aa97f31f5c3c84bf7859e2fc61658bf0921f082c107890e8dc301ec3704bf581ae10224b0c5bf0d3e1a8448c87390bb6172c29a896097db2fb44034bf3832a262a5f6cbed0fa115762ae87da97e31f444038bed10512fbe3fe878897db01ec4324beb8f220b3c3fec78d0faf01ec3fe455d8f621f5c03d80b70ab92fa64fe87fa97cf006c3134be58f4610743d54be3842a12ca5f0c61f0d9d217e57b885e87e70fcc4804bdf8852282c3cf48e58a4a2b7218ec7d1054a23944cc413183a6191c1638b1d02620c725eec0b90f652f6e05d8bc781721b9231cc41d0fa117861528b9a8bbf02d437243c3878a0f0c2ef44d385420b8c26985e0895312a43e4454585420b8c26b8aff0e4e1cc431c86690a89175e16085d7058d245e29d8bc68baf04c408244d38bae134c2d089b689a714ec26989e50bae245c50c45d78d0a1d2c34386d50312134c2eb89e48bc30b8c29d85df0e9e1d3434486d50bc12b2e0c484d7096e23fc1b28aca97b306245204abd8312) (ReplayFast.packedGroup 6 0xcc4de80b90f76275c3e34815902a205e2df8ba8902b169c0758aff0e4e246426b8a0b08f229ac40a88170ee6209416e8092902f1c9c48c8a6b0de2125c019809305ba2b3240acaed0b4e03ac57f8727123229ac37884d7141611e424b8033102e024a019c035006612d23fecb9b0b4e059c3d687fd157e1e2a3fec5a701d62bfc3c487fd10070b2c5f547fd8b7e1ca43c4893d0f361d44505847901d6024c3d282dd0f222eec3fe421784e61a043458919072a26342ed82170a02200c2a385638cbe1c42261c44f101d0c6e2b080750b4e16cc40c856100ea169c2d78599109e175419088bf14ae22cc2b187f103360a5c5a4881510520c6c1658229043a130c0dd88ab0fea21bc263894e902b066c138809d09de29422b1c56100ea169c45f884f048a0ab42b1882905ba0b2c19686a10e721fd45b345638ac201d42d3884f117e0ab42b1884f055a158403a85a7117e16bc40a88aa909f240c42f85a70b6616bc2ea884e9207217c2d387aa909f295c459884f103116ee4e282970b761fa2478c8b50a9d22ee2108798916b046453685a10515200e13985c910060e5244ac9190d0214fc0c28992886b0fc421a477787861ddc41385c9023a177242fc56100e90476197832d01220472390c22f10bd185e2db872086ff014c1bf45b58476185a043c51916c500be017808686cf16d41b348798b6e21e242fc2cf10bd210e2d988428e430aa456545a58b72169230bc4cf0c2d1afe2d987208ce328a435f44cd8b5e245a043c08717cd0d2e1a5867084e300ec1384367899a0d9a0d6c1a7035921e62678bd89083003c5da475b8b522102396c5f3168519be0288bc2844311e45ef41a18442068232ec04d0371192627181b28ad715c42bb83a307ad142e1f080a4853727f4145407580ea195c0b3c0750645058e2df87271232176c39888dd01d6282c23c8413065a083c3ad407580ea22e43968075128d0376127808280eb0a6c21280eb0536058c06e8075034e1754190885b0efe21ec3e8856b10520b2c32e881904e6192409e813f0a161a04345866f072a059c4c6450b8d3e1cdc285466f84e616fc340868b1232153415d898d1396176c53380c30cdd19765f988648ad703ac0b1856381ba2fb21dfc9e5092e2bc20b1c29b00ea109417182dd05aa069c414881913a622cc5f682cf02c622aa14dc5bf00ea175419085fb01d615ac5cd8563077e1bfc32e88790b9a0a6c4ac48798e6e1d0c48c88dd0bb6159c196465d8b7e16f432e872a8dff0b2c56643bf97360efc26d8aec81bb0b3c11f89b301b90efe07585bf14162e6c2de87271232176c29f89cb08aa1ca439c89b101ba2794535893d0e62237434081a715da14641a28a1d087e110c37f8ad1077e0d544778053091e02e409d87cd066613bc52a46ff856a282c37f8b4d007625941868903010627bc477465d8b7a1cc446e8a5311a9158e505847901d615ac5cd85bf0ea21e543cd865d0f220b2c5718a0f1362158c2e6465d973619743cbc4db0f4919763c480eb173616f4394873901ba1ff22b5c07505aa0b74171856b0f2e134426d865d15a11e5e07585bd0e521ce406e8ad10dff2b3c1cc8bee8cbb104c3d289c5052e16ee0cd88948ad70b8c16e82d50f5620a41cc88188ac7110c14d832d065e1d742b5879714d90a6e34f86a31232244c2ed85630b7901d603a88bf084a0c8c03ac0751172109452240938e4e1cc448c88dd0b76177203ac0930dfe024c14d8425048a16fc075885b0efe21ec45587f509ba205432e8074902b21ec16e88b5181620a2049c09312e5134e05c8996858b0b1441342e7805e2e8a049c29b01d6024c51d82e7059616fc07589e70e521ce44d880dd0e5e1bdc49e87310cd223743938919048a28ec48d85d5064217ec50588150bba0ccc22a813b10f214642694879943a15e421f89ea902b0b2c12285d510f2296c40a48798f4a2094509881785aa0e6240ac2e505c609142df8519143a0d140b7857908861b0c32f8191036600bc0478a7085cf16fc46a851916dd024e0758a0b08f222ac3fa8bf709ba21ec3bf82450b7e2ce446489db0a7e1d0c46e832d066a0b9c049477b95362bbc507466585962422191cba90f590a6e14d83230caf109445f43238646109445c43658892148c2e54323895e2dac29d88f106460b2c26983650dfd134e332882486cb146424b853b0b7e09142b88a390e290c8e32b842511550a6e14d83230fe6134c45d4323895e2dac075832306ca1fbc3bd887910b222e42a2881686cb16fc29d865706ca0c9412285db0fe21e5e3cb874a86cb146429d8af50ae20b8c38b879710310c8e45587eb0ee6214443b854510290a6e2578b6b01d60a6c45f88ad11761eb42de87270de2290c0bf84131372226a14dc975148a16fc2578b6b064603544e3829b05320d940bf82d515bd25d6522897515e62c7c20988aa95e7091420987f092eb2e9c3d046578a762ce41228162877f129453a849b0f061ab432b818e849304f46004163899214ec28c85bf11922bcc4048aab0e6e092411a83bf0de2246452185db0066058c171897496df2bb43d24b6d808e2f841eb4ae590fa22dc5b74a89827a2492162c7cd058a201208ec11d0a9d2a1e09e8a8881d303a40da4a8384e616fc340868b12320ba415d85db139610cc1d74a538aca0cb2401c2b90dc3)) (q (ReplayFast.packedGroup 6 0x137c0a880310d3e1a8448c87391396283c22a843f13da23ba018c1830b4e04c408e84130b7a132c2df831b065a0cbc048803103461d3c3a486890e72283c46483f509461b0413a8277049a01bc4878143019618dc326424d8122093433d867f0cb219440c7814302320a1a0d1c0910bb629b410781a28063060c196832f0122169c4aa822f0e6e1a0448c8031078623c208ec5bf0306169c39387310d02246446e80310786272c2ed811d065905de118803317a2024a0b1c093061a060c2d3816717a22ea40c185a7026213842de87270de224641e1868100620d1c4e58455061623bc0b188551086104c424416388f2060c2d3813109c216f4393868112321cc446e81630de20f0c0188347179e0b2c18588ef0b7e176c4e584550e521ce41b28361058a210c0bb87c7104605440eb8b9713d905de23c81830b4e04c427085bd0e4e1a0448c873111ba1bc41e18031068e0c2c47789cb08aa16fc2ed87290e720d9449e83ef08be0ccc28984990a86172c0bb86c1087e27f44f68bd50c510d8622a8727026211e43d9880502a2210c4f68801089e114419984f707910cce393891907861cc446e81310636117422f860b151e0ebc327839d06650d1e0c185a70a8a0d1c4da41638062060c1e185a708060cbc45a8ba481270c343c780930f5a060c2d387510f361e243c583611006058a1b0c31b0f52060c2d381310b7a131c26584df145a1e9c3cc8a7306d60f9433789a9146a24cc5c7803708a20edc1c583610d3e2464491884287170b3c585878c86c30cbc196813b045612342c7846b1799024e0c185a7026213842de879b0ea20c3423c87ad0b7e2f3c049878d0f120b2c5fc430b8842060a138c4f10b250476107811c834709341dd81428067068c019830b0306169c0b3827117650c362548a0b0f3d0c2e0c18033061508c618682e305ba0b54118882107322042118c2e304622f42193c05312bd0c363cf82e30f1e068e0c1803303450afe5d5879e8463060c16a8033138a104c16e82d50462060c3d0889b061a16ea118c791138a208a0e5c1950e31061e224852a83072234505888d063622e43fe83e5115622fc41383fd064e060c40c87d1030e1fc40e5880717da20a4585823111660dac53989a9101d08c613982cb0fe20c6c45c880704be1ff42788b9b054616cc2df887b10b6125c118869f0d422584340868b0e722a8422184490fca2172118c27305962e6c15185bf10f61dfc4cf832f14de04fc40a88cf0e9e082434882b8839716cc5cd82a3063616fc43d877f10b60b3c3bb895501c608bc09e813f04921cdc3a1873d0c22246446e86d30e22176c40b838b08860fc42a384970e3a072c4fe41879736206415185b3063616fc43d877f10b62f3c5f6882905962ffc27d8365141e2c6426984430462090c544881283070c9c3fe83fd111a0c6c45c83e511560d8445985af092e1f440c187f109e2061c41482bf100e097c0dd819510c90afe16580eb0b7e21ec3bf885b17362554071822f0e6e1d0c39e868b1232237436989cb065e205c124844307e210cc38e82bf04f618140e5c35d1305061e3f88781130e28ca0c1c5af01d6125c23c85bf10f61dfc42d87fd06e62f3c2678bed10520b2c0c1869f0d421bc449e8739154205dc1b28a0f1632110c35e86b50c120da44ee41838596133c2d780eb092e2e6c54d8403065a29bc0c1873716321dea0c1c7fd06e61dfc43d86110d6e0da437182cb0b5e16fc34586f11232061c25a89cb0a82060c23081cb08660af2193c7fd111a0c6c45c83e511561e0416a82dd05c620a440c836111660c9c3f88a2b14650d861b58a6909d62e1c1bd83810e320d841b147c18fe21f04526477b8b7e21ec3bf885b17360d943bd4827913210545cd47ef847e1fba21ec5bf0c850efe26483be881b1034488843c902f16fc479832f065a04f409f822f0c5a184436f851708c225c2217c8c9141e0eac2178b7e902b279459e88ce8a2f14a428b86c2902709cc16582dd0b7e2b74197852315211ff64378b9b0fc7108c44643278b7e0c9c5f647d78dfe1ffa3e6c6e5033a1f323bbc2cf11c91c3641086ff8f8a139603d8860839708dc12181ca89a716cc19688130d3e148c2898a8286ff0eac3254327899e286a138c3210baa02e405a80bb0f621b94276819b17320274138430b83462ea42d381a30b7e282c23c80eb061a0c9c43b8773104a0b74165809306150c9e2d385d5064213842de8327017202d405d86e5033a262a193c73111ba1c9c48c882705ba0b2c16c8776861b0c34576430b8b7a1394209830a861b169c07584e10b7a1ca439c8b35176602e405a80bb0f662dcc372430b914e224c4e0886c8347169c0b387a70f5a00ec0d183270f15068e2d38a0b01d61e943c485bf0f361d4423c85a709c216f43948739166a1e343eb879105ba0b2c04940338ffa2ea45cd87fd034600cc2d38a0b02ce12bc1868bbf06e20c2c269430d8b4e03ac3f187590fb61fac16e82cb0996058c2de41a397361ff4019831b141612bc0d1430b89e21c341bf41a3882610840d180d5177e271401d87e106160c345c0890c83471fa44348053112d00ce40a88170b4e135c0758aff0e4e246439487390de2069c01986ff175100ce5d48b3d095e169c01d81a305aa0c2c18685db0bba020c2a0808515da11542d3849706ca) (q (ReplayFast.packedGroup 6 0x1fc401d803f0be22d0444c84690491045621281148493211c1244115822a293a11ac08312f62caa08ac65701ea10942348115031b22cc5018a50822b04543bf887b10b622e40c687f51156000c24b84c9164a12941ae83f90ba61d0c46e832f065a22c411f82350fa22a1c329817b02c221920c6c0030dde1bac46e873d0319045607a8425022a17c4581855708d2211c3c0847304931f443c088cd00b2130c476411581ea195c2348115140608c62128a50822b1094118846900061dfc43d885b11561fd440c88b3117213242db849708120304126832f065a2e3409e8249022a1cdc39e86810dd60a6c1ae84a4849b1a7c35086810e720a2c2d08642846303d40018b751606155c118836f154d08c60fa8b690276233418e87b4807f27c401f421188de1032100c12d063107fe2f88a3083eb17c41f284690925061e0c9859d092e12742e781870b9907ce187829683b7125c2d240f984f603e20e2c8f50b990636197832d027a04520a0c45107bd004e46688ed089e01642a88012822b068c0c9875c8217201c11f8b6482131c5c4c240f5884a241a076c509044a156a059c4dd02ea06ba02dc05b03fd000e00186568037170c2e0801a815b133c5dd81750ada1bba02bc05711650166466845111d9000e2128002807f17c42f585e908da2d4200dc9250eba2a62001c00302622302001c00310520b5c16a87d1120e206441485c50596293c23c813107fa25e401f801b0be209143fa85cd123a0162034c9d311661324455405987fa012429a8571007e13744554057833a293201fc7f1017a0caa001c003084a21ea010c43b1251007621287d08007000c16782788007109400140198892015a001cbed00060ca40a0813f027a04c401f80e105aa006429082b50efe216c34c821100d2064c57b81a30d5a180c3648621004219cc38a801c804307cc0f8802100b101a610882190a421d0c39f86770dee07cc0f8857500420e9402c86230d920076211801c807f000c19482d505be10540988141027e04f43bf8a8704921dfc308862d0dbe0fb43bf885b05860b0452680f50386058401f8517032609343a0403f807e064c57b8be50ba500fe39b874312fe19dc30481f3004207c2001c2d500060ac401f802e80bf1424560403f85820a5c0b48a4c805f0ac41518818803b01ac10c86d4800709e42128003066a1a8439c819315ee00fc00e85210402105409883350d4219cc16a82c1038607cc0f88021056a017c42d86c30c4a1a6c017805880bf0cd4350867305aa0b040e181f303e200843bf86a50dee0b7c1708627011215d429a88c10093228c5138898803b105400e403f889214a448f402f80d601a417b401d883e109416a81311146230400dcb6512f2226200cc8c1114600645b2897880071054001401985860b0405988c1149a05a414f8818800700bc13c8237041a08f411f822b084a04c4001841f056a0b54070877f11460b0c1608699022a048c08680b1149a002400781d903b602fc04181010216042400a83e1014a00fc07686410da21ce42e785d30b3e14341de83fa8007083411581e3056a0b54070843f088a110c224877f1182071416182c10d32045409180b100362bdc35687090a92228c21183f907ea000c1628439044a00240078083017e05543ba88b880072bdc35686b306d2228c37d86c30cbe02c407a80e116ce17342d0859d003a006400180bf031a2c440858109009203b431f86410de224f425c84e7094a22aa024c03f149a003c0ec81db002a142c041401d8d86187c02480ed0c7e02b411888da80370b0c0f188c101620b0407087430e7e185433b80ed084600fc00d82c5087208942848009001e020c05f8b11021604240fa801480370b040e1805f0036007202fc03f058602c416081c3038a2304024861b0d5a13dc2e082850c6614d42f78a4d0876003c0ec8015020a020c02f810903eb02941ee83e110d500be13c8237041a08f411f842502620b840fa827f082a107c017427f83260c2c02bc5290ba500be3a082d50efe071430882c305821b8c36780f507da093428b842307b200bc193835b00ae0eb2017c6110d6e108c1b482d5038a1b8c1f6874101ea093428b873712fe070c38886fd0e8619dc30a873f0d86170414286330a960c3401785b70e7a1bac39b86f1050609fc25a871d09d20fdc0bc84aa861b0c3431443278e6e0b5416180f512fe1dfc31481c5061b1814118c161149907d61708279046e083411e823f084a04c4221844906161cdc3a1873d0e7e185433b841505aa1dfc0fa82c301ea25fa0fac6110e221124221844505aa071416086c30a2e070c2e0842307ea08c414286330a9616dc362827f005f03b4017801d803a07d2142c499115508c631482310c0a186425080ed050a1b12185c85b0efe1c82162c52513d222742f885e8838b21344318849038a216213cc42517d909d60c98b19124a112429185d2849b170c22184348463216c4fe41c58be225e20d1c44911cd064e2e1882a82ef09e40e2898c82cf073c5af4163832605aa098c4250305047605c879e806300c415f40938306169c26d823f11c616f2019c4f1064d00c65b78177046200cc0b18093061a2ea401882cb059e060c2d38167061623bc2ae806f80a613c405c895f0f6500c60c185a702ce2ea40c185a7026211e408e85bd1332) (ReplayFast.packedGroup 6 0x131653483c4898728541e244c1940e0f1225fc9570789067e0cf83c4832f065c1e2419d833a0f121b5c36b078912f62aa83c48337066c1e244b989da0f12255c4ef078912a625784f4894713ac1e241a5895e0692250c4af0ab511fe26283c488e712fc1e24471897a0f12237c4c10789101e25788c686e3154c1e2436f895e0dc201ec4af0abd00ee25784f2807312bc1b7403791960f1200bc69505a1003e0228a3c801b1d6c01284a4800f005c3c2803b0b5a00f40078007007200343818413083a1094237876d0ee21d4c2de84070e4e115423489190f0e272c171892d0ec9005e01d827d006e003c0038039001a0aac462875301e60574381841d002d11be263803d006e00e4209841d08421db43b887670702255c1f283c509a21df201dc03b0ec110ee001803083c300540f0439981620e6221ac4d111d510ce3768642885f158c23140fd8a322352010c5e90bd603f4008802105850f762e283dc881b08a42af440387aa0fee123857884b311144a8415387e2054c584894904b10fc619e834304da25221f6c2d505150f8629087de85e70bcc44a43df8b92249a1eec2cd1149085e2d685c505da0f0c27082170e6e25521e2c3c51165096612c833a87b316b415588d4879b02e40d643c986860cf41818940878b2ecc3d3842511110f0e29288d4877b0b3c2928b048777065432e896886ff171416582d704e60a942d687270e621ca4340868b11ba06ac39c828b057626ac46a85cf015210c41bf43b78b8a0b2c15285ad0b7a06ac3a185cd0b9e0eac16b82730516046434f868b0576047c05484310c95046616b8273054a16b4144828b0b8a0b2c2e7897d065e082c04880e5023211f42a741ab85ae09cc15285ad11ba1a24348897d065e0a2415c89ab041602440d58b130dc10b9e15d89050b99042e2de872f0dee1ca439c85210a2223542e985790b8611fc08542158cd2237419681af036a046c10a82e6875b1ce449e817504990ea649e873913750e8646985d2873b014c27781bc873310ec333438f8466091c316438b860a27121b0c343067605644a4435b851a0a2409180ca83ef149c0fb83a909590d1e12381b28667172454e432b8aa62d1a194c4d912290c9e4bd82350bd60c7609982c2861b091c11989248617170428985ca85ef1abc36540ed858203b42f442f185ba0b2c17741df83be05aa177c5bf0306169c39387310e52246446e87391396176c19688c90aca10ba162c2730d221a2414482b902fe2ef2151c2fb16b5048617882bb0242177214fc4db0b79084e17782b90426176a14dc4ed071d0a1626e86eb122628fc2de428387220e6c29940b3847602ca13fc6f112322c8c4f2827b82fe09e616a829684d70654420424d8a4a26ba117c2d71545084658a88d483ff08dc3f741f583ea1f74159879283eb0ac4157878a82830b2c2e285bd0e4e1cc449f87288253171439387310e521a2c46e8739057226ac19681290b9904c62e285bd11aa1c9c398868b11ba0ae44d5832d025308240f388ce80930f145ae854880370b7c1178ad88027035c001888f00262a04001801b1022035c2f880770006035c23487ff111614841908b33059e01242e685c510420c3c1e689bf01fb10e416040498e861cf446e891315b20b544e988890b5224c200dc0d700061ffc1908429110a17c44458b330836220c0018521059e11a400d85ef05aa2b6454b86a312262b6c26384d10976222200dc003108a1da4438853500921cc4394872f11ba1ce437b8b8d066a17342e98575027a0e8400d4049800623e4443401381ae000c03b801301ae000c01d8a810006223c02c88210b8a1ffc167832108d2012444585eb1666148416a889f0b99016618785e9052e017c1604049800603843b58b4108d22e14423826b00b22fd405f802712f206e4149804880b3055402c813111d9004e06b8003111e1ffc1678321102210a44428013166604a441080fd027601dc001846912f200fc189892f13de2a5a07ec00310220cd4351841b152e244c4418b7915b61344444401380062214408888f0ffe0b3c070888b002620842e2827305ae03f44ea888308d22dd442381ff065e1f1409d814103ea1c8c1b7844f042107fe35087390b9e10fc0ff8a968027000c4458885002601de20d888280270ff4001846912f22c0c1888313125e01dc00987c4844b031c44d418d818e1f1a098c44f0e45037604e80dd037504560cd8b7c82170e8431740fd8b8a0b3c34186810d1a1ce434f88f681af000c4464069840a0174041405b88e203f2001c4250005012e16587b6809311a4204403f86220b0411285ee8007000c5fb88be8007109409888c101ea045415880e1055a000c1fe87c1005d000e23c8115056200fc45c88bf0fea00bc15687f1168221ec3bf88ab0076000c0988899170a11a4042804b00920c3c41485c50c86108c39e873f10de1bac37b893900a210244598293092e13245c484a5100e042c1ac8ac5130a15e41eb813d0a7a1b1a024c89911722d0402489d3065614d4034855b148e142416088290b8a2ad4115805b0215012e2348115005e0ab415887f1168200ec5c2803f117222fc45589790bce0c3c41485c50c861cfc37b818d0a6a22e43f884af0992156c20489850a12035c149804b100d00fe08a803f01e909262928afc807f00bc15682b1082a))))) (q (q (q (ReplayFast.packedGroup 6 0xe044fb8362897b17dc0af814d09791aae21282b3034e1a964488a5f0d711a6e0af826d067d1a661af86af050119fe2f8822b04a60cb4236876e8cfb091419a4119884e219a036c06d023101060368040835701b40d5421580da08521dbc06d076d0dfe036837e821701b4085438f80da0e3a186c06d061904c60368130825301b4094414180da05020c3c06d030d19ee03688da84eb01b413a467980da233a1a5c06d0695092e036824a86a701b41a9464b80da2c9a313c06d0c4d18be036864a8c5301b43fd461180da29f2306c06d1249182e036862e8a3701b428d438d80da0e32301c06d0c15167e03686ac8a9f01b436142c580da1842144c06d0c510a0603686bc84f301b4306426b80da1aea12cc15f0ab9082e21187aa8407219c0f0c42b0f3d05260a4856483ab168c14084b482cf0f9c1be407b8aea09440b3406980f6180c19c83030aba01740fd81d50a620e441dc8068838b167c0e1c33d06860c0c2b14069820e044a031ca3714f1016e40680b90cf2000c3d6805b0a1a02e400180bd016e1c6c03d87910ea20b2c2e280690f16018c3d58bfb0c0206740b581c304f201b416585c50b9a1d0c46e82d90e6e1a2c00181c5057a045c20e8ba480d301b42e282cb000600c43d787510f56173439b87430d021a2c46e80690f1e16b415282d704e6199c20e8289038a26ac048820b0a9d01a63d58195137e2d242ac826b084201443cc405b8172000c05e80b70e3601ec3c880310f5e016c11587ad05961714034824f04be1ea43d587a50c861d0c46e86670f1e0c5c4df4069800602e405e80b70e361eb403d879100c6000c05c87ab0f162fec02d822b017a02dc38d807b0f220b2c034832d066a0b5409d81ad0222080c0b4829680d3000c03d87910b8a0b2c35086a30e72244c2e7825915fe10fc0ce81ad02d6027c0a381cf0105018e3c58bfb0f561e3c2d682d70f5a1e9416585c509c20b143988ada80b702e400180bd016e1c6c03d80310f5e07f41028063039e075408881e100b601a233cc78d00061fe2339c553099613542638b5710d9183e0a680828bff034c30c45bb8b7615740cc82968bf30f9c0af80f488e706544df8b490aba186402881b887130abc2de438788d2122a1bdc36b06f501b643d8871084a01b21c2c593036e11ca0dec1970379028624780a1091501ce234884680e30f942ca406d8f360e241c3838500e601c403680b90c1d12f6041854b097a164a098c2cb02610b9e2e282e6878716fc1e142138b92084a090c5c90241136608d88b4801f136400742f38b660bca040c2ff010117ce0968ae8866716cc19943df8b660f7a257c5f3095d01d6206807481d71034075447988f217e22fec4790bf9124e23c85fe88eb11e423a40f5892603d2246c48d01e9124624880f4891f123c07a448b891603d224ac49501e9056e0ad80f482bf057c07a4147828e03d20a5c14b01e905360a680f488cb119407a444f889e03d20aec15d01e90fae1f580f4890f121c07a43e787ce03d21f2c3e501e9121624280f48903120407a446b88d603d2244c48901e911b623680f488cf119c07a446988d203d2241c48301e9114622880f48be317c407a415182a203d20aac15501e917de2fb80f48beb17d407a415782ae03d2237c36b08dd19be599888a8ccb0b2c16e866503060bbc5114667859625f232fc4d703121afa32ec2630c4b17cc312424f84ba093c04140f18c3e066407888d0806f0cdc01b465784b60cea0b3c1670ae903b618780ec8ca303343a2464d809a25a2320c5bf0b52132c1e1463f82fe2c3a020c0410366010c30640818be6207404080208c6f065c319c4b9161d0a6e0cb829a8c5b067444042f7873e0d7c17b83d681eb1f243d180f5110902fe0048011017d1896304833b02b2154a285c1150a16014c1b640818aea02022c5c3710bd10c061538abc82930c040a4854a86330dc42f3421d8bd2179c2c6858b0272155410e85590631188e2a482c28603159419d83010c3d0cde295804d0ab907be0f781eb0ae10a7619b829d0c31175e33e893083b30cf410d812b013e020a0b1c1d902c50f2600881d300f6175a003c0070791054e003815287e3001c1f84327800e0c9a1b0c00706c108d6003823480d3001c03440dd800e03722b4c0070ad118860038a328a53001c294461f800e2e52285c0070a15087e003821e85a7001c1694619800e250230ac00716891826003872c8c07001c47d45bb800e2d3a2d7c007169516960038b2e8b3f001c56b4575800e2c222b6c007103d134e00384d284af001c12b4565800e1b6a081c0070205158e0038678869b001c1a6455f800e1d1a2aec00713e9156e00389448ab3001c4f84555800e25ea2a9c00712d90206003808084a7001c129454b800e266a2a4c0071291020e00380828a8b2a344454543965a1ed2205c71b00061c0a06dc0db081512be2ab83070bd9001e0038780881b169c0c143c5895e1032195c32b078903b625780ec873b0e741e2429b85360f1208ac115078914f64c883c48a672cfc1e2452b93a60f12294c6ab0789149e49083c48a472e0c1e2451795f60f12285cb8b078914265b883c489f715641e244f596c20f12279c9390789075e0eb83c489df26041e244ed93c20f1225dc4bb078913ae53983c489d32c341e244e796020f12269c9a50789) (ReplayFast.packedGroup 6 0x18644680330a1a0aa4030402b908a1da437f88210066223403d88330b5a00cc2a2802b111a1bfc41085c500661434131809909462a5c3cf86d1155102662c684c30a6a224439586b880572234019850d098e06044458145005501ee2d682730b8a0a9416582d706fe16f41db81ab0d061a043a1868d0d3e173c15c82bb065e0eac21884fd08fa182a019c033111901863f3865704b601941a140338dfe208444785c5013220cc16585cd0e6e1cf448c89130066222c0c08adb1022018421a80dd01561f9a030c88b03022b6c40886ff10420abc15887e70f3e0374532889112d209741dd8bb080670264419811d0fce01ec08b82b1054a1e7c408803310ce0184018889080c3097c4b4842702b6018203dc11d0fce1bfc410888f0b8a026441982cb0b9a1d0c46e87370d0201ec0f18223112204b40e085a911d6204426a827305ae219c145832f006603943cf422390660b2c16e85408383097c09688eb098e13540e08867044201c2096c3710a2d047637f8821111e171404c88330596173439e8913034e180415785671122297c1b888d50bce16ac08e8882821f098c19f869b090d02661c3888b04c6088a032c20503fa0264096402b84c60814554802b0132043c032438780f61f141c387e70cae096c56381fd025a0d0a1c3c6ff1042223c2e283870e521ce43e285cb087e0e441a18157029e16c21c8c2510aea0f321c3c1810446096c3f3829b102207160e287c4853716b415485bc84470d0c3e28157029e08820fcc5ad05522352096c12d044503760cd8b4901ba12ac4338419152e220c4dc879e8303136c4434145910e137c52f886704be0f6a03dc07b111d02ae2e282cb0b9a1d0c46e8845055e199412288b111222ad416a883080f722343e2807b030220cc2b68615028a158a03dc8870156222c26d818110661bfc41088910f8a071440880b90f3e0aac35f817f10c205ac03d81f90685061644882ab0d56106c54b88110fce220c13f84f2830302ac44588870dfe20842e282cb030222440c1840d0062136c15888d483031bfc41082cb0b8a02ac2e6873d1226221c0c0839307720ecc0c280d7057d061644584db11f220440c28883053608841c3429b9372271411380b501761c0c08e819d0942179a0c2c5ab0836105c1c4879f092a1f9c0ad896883031bfc41082cb0b8a02ac44585cd0e7a244c07c88870e46141444684db11f220442f385e90272156408e888308ea16ac20d841911aa1e7c433811702b60f9c2298494823b182423440f987220e6c29840ab911a02ac408852f085a221c37f88210b8a03e4448821f10660b2c3e28117023a1f9c430829b099623aa08ec4e10c0223541b885ab1722220a07cc6ff1042078c3e281c510660b2c01882b105ba03e2055c52f085a158444386ff104217143b48845023a1f9c44682a90b5a1384098883308f62244352865f0d7e1c9c394818503021a0448c893d0e721f142a683330b96296421f80ab075e111c0ab83cc81571a2c13984990a0213fc48084a70e0e0094055860688f721143b486ff10421584154813110661974110852f08ce199c1f586c6823b2234443811d112211ec1108033023111ee29785610dfe20843b4884508ce0c6426586c117561e7c15581310d8e20ca098c2cb02610476304811d0f3e00c4419815d1551047629786090b5a221c155847b0b7a106c54b811d0996220c2c2c36b13f511ee37f882105da14bc39387290d02246439c839508f623240bf86b7161e1f142c286c28c131f1405c85b188521e7a2b3c833081a060c43f838889f310344e5447b88aa119c23288910b62272a225c2530b210af60a6815f0105083e28c80870e7a172c2cb859d053e1ba4525411d88362a5c214888307ca119424541178562047207cc5bf0b4e20cc42285411192173c1d580f90d3e24644e585db09f211ec30540f9875616fc2d38769108a0cbc196809101f2176c53684f9041e183207cc3ab0e9e1a4423e844b0c161b5c27e8645057a0ae408b80f88a8316fc2d388330ed21cdc3a1873d1232237448985db065e0cb42de8a6d0122083c43f85670cf1139627287ff059e223a272c4e510420b2c44742118b5a0a941088ada837b16b42a082a905561f9c3cf84ab00a602ec05a81bd0e05150614f888b04d2297c2de44a9960e1f121a9c5530aba152444888111042190410b426b8a4a1d6a116c3e5070105ce44682a9034e223c11681730d4908b64438497111a069c25488670552062426b85a90ed21c9c39486810de224f443c8aa50a6a1ffc131858d0a1a14bc0b784a5085a2e4444885bf0a820d4c13b890101560a320b9c867111a109c54b879f02ba1822022c6d10681003e0c48045001e0ca43de8173045a08e413546d1829e1f12367c157067d1b1e3e286c382ae113c24846678bee154c2438aae8a5f14bc2968722890f098c2fb814d0106155c2578467090e28142c8852f0e4501861f580f5092a11a4233888308a6106c20c80610f3e1ccc433413184e616b42de82d70e4e1cc41bf868111ba26dc333832f012204c2111c22301051b062f8857f0bcd01c627880708d7b11a42f541c18c9a070235dc46d0bca095c2c9431d849e0c4c18e85ee8d6f20cc165870c8baf16fc2eb89e48d6703540ae80f3009e15744e2456582ae1592356c3e509460dac25e837b092a)) (q (ReplayFast.packedGroup 6 0xde4478059110e2234030802b0ffe011401b879f010222442d380dd0786137c43384290d5a01da06ec02b0ffe0184099888e810300dc022888f00b22234030802b0ffe0dc40408821059a03742a583090bda088423640dd86e21e7c2b088870ffe088403b84691722211c2f6872306a60f8c50b815f0921032e0bf847e806f01144478059110e2234030856100561ffc09980dd04d200dc1b088111042085c06540dd80561ffc030888f026601144438525111a1f9c52f8121102216b41e18891010203744104133859a1f140a9882082430524030404580b2223403081330f3e01143f382a902922042022c02b0ffe221c030888d00b2223c099879f034e12e4134803706c2204441080450197189444840458b8a0b3413985ad0a4a1584176895505ce1cdc340868b1232084c0bb82b907be0ccc09081c70a6a151c2c9870b0c7619640c782910152032c20c8459008904ce15582b310221f9c0cd8632823b0abc15882a50fce1e7c01888111122043e4ae853301aa142a076c3e508d203d4245813b087e223c29282cf123d01665d5879f111a0164159802b0ffe221c0ba826b111d03660a6846b01e901ee1f284690bf212bc30780f480b32eac3cf888d0fce01ec07680d91066016415588110b4a1f1202cc0d9106603b4030805910ce1f9c278888d110e132c24b85a90b7a1c9c378810f0b2614d431f84b2821f036441980ed00f60164433806107d2154c19d40d980f62eac3cf802b0fce036444640ed80f61f9c5d5879f111a0184015826910660366158801280f71f9c030889100f609a406c883280f72eac3cf888d0fce10a4030805910ce224427883e501b201c42c988330a0a0f1403d40d997561e7c4468887099616a401587ff056203b42de409f89e209a4470405980c20dcc04f888300b2204406c883302e61f9c08782690951043e0f0888c81c70b3446b40d9813e220c1b98039111a10ac2138031112202ae234840480b3027c4418887111a00ac3ff80ab1066223c167852501b22cd42e688910b8a016441040d98996125c2d487370e7a1bc43758913094a16f41ba82b106ae1e7c0bf89b88157027c441806101562244447809f11060dcc01c888d110e16a401587ff0b7e03643a4842b0f3e27145e28a2481b324f45dd87e70b5e1f12055ca9301b2152c58d409f88322232030c0611119008e48c868b059a16fc28e8175047613745428aad0cea28fc0fb84ad0b46022453380230242189a030c88700561ffc44580611042027c40880ab0fce043c448811d106619bc17182a501c6223a08ec2d30f8901f619d833d00fa1862087c88b102202ac3f384db00561ffc28e810f106624ec17f85eb067604cc30c410f9116204401587ff047e2b6c398872f11ba1bdc2b8883110220a9416a832d09ca1f12055c02b0ffe1da4049c09305522ae411d81750b5a136c28e829b050a018c39887290e2e19a449e85790ae206d454f895b095a0f4c1e8801f08c60d7c358870e81270aa411d817509b6147404986b9050a1c9c39887290e2e1d2c1798669127a15e40da8a49095a0f4c1e883d5003e16741af86a90c95027e0308821005602ac17c8b31067a17cc04f861904de086c14b40ab80c22084445888709b600ac3ff851d106619bc05587e7055e0a1438b85710a6a2d1c44880310852024a055c88b106600ac0308821110e136c3ff80ab112200c415886b901db1ca439c8b35111d02ae18780ed0a5500ce1108bc90065018644588870c120184055810f0fce047418485530c3205160af8342823b222c05587e700561ffc08e888e825b15740af8006823b222c44885a70b920b5415a84db0a3a0b341ee8b170e6e1cf448c891313e617740c284550f3e05740038343091e03d44088a11076206f41e3410f910e222c3048061021e045e15982be821f00ac3ff80ab09b614740498891060a2044072888e80c7136c03185bc81cb0b3406ec5c503f102ae01587ff00f61f9c0ba80ab111e0f74043873c81570acc19e815d0f3d024e26d86b900c70a1439887290e2e19a449e806280f70cec19e814d0c31018e28e8175047606d42568579011a007c1bc82f680c3221c445802b0ffe20cc33782c917561e7c158806113c620e440882d500c61cf41ee888e80c7136c48982850b7a1f9c2d4852a80c300ac3ff82b100c22244351828500261f9a030c2c905ba024a019c9c5110500ae447802b038a00cc286883300c200ac2a286ff10422234032807b00c60dc4251821c81330ed4229407b8fce0abc422889105e21a92032c19b097221ca030c88d00c2018e3e280b9040501863e286ff104222342d480610fce135c01982cb0b8a0e2439487390b9e0eac032843f0e62237428688870a26218441082af05b21da442280b90f3e06b45378a9b0276183419a842d0456018a032c8210596171426b85a907121ca439c85cf087e1cc446e82af111619f409d83cd0f89018601580330a1a1bfc2a2825f09e218840fe858d037601fc0b48a2e808b0f94433402b902200cc2a2802b111a01142658886808b158444686ff10421da4422804510660a94098404580ca098c030802b111a1bfc4108657008a1f9c055865f1121019613180330a1a0194554402b911a00cc37f88210ed2211403d883300c200ac16a82ed01322242055c221021d0266019858b0a89) (q (ReplayFast.packedGroup 6 0x19a439c87ed1676071443c8a1911fe12dc2ce849f093a1dcc06380c50b9e07e4173820d05de061c00782390405061e0c3888685df0eac3b9830d0326221a173c32914ee2b0a03dc42b083621b403d889285cb1e94170c4d710f2089e378822685b308ec56442d38a3a1f7a104c0310f2502a61f284a3097901b613982d7054a0b2c2e280a9065e25f4048806d057226ac104867880db1a3c34586850e6e01b20cdc2cb026102760cd84ab013904562d485a70f5e04543d483710b561e843cf821311750996132809a859317c423485ec8427128c25d4009833a002438d41158f3e22ec08a800980122cda08ac5a90b4e1ebc2d587a104261e2c1b58115098a1c6c316819d08fe1e4c29a82450f4a0b4c2b882c90e290b4e28c87ac859304542d485a70f5e16ac3d082130f16131438d862d0f2607d41b5819d08fe14d43d28109013605ac0e987910e721eb4165894a82130a140844213833612ac04e8212822b04543cb87a8822b16ac3d085a9022a0dac3cc84df0f4904562d387af0b5204543d284e10f150aee39389190b7e2cf417282ee853b0fa4027838284930f9412440a188d20282144c43b14bd0a06209802a84ef107c44642758e7209d2137c7a10006220a135c5210ae1098e0ae85f50681092e1f285f1091509260a580f4845b08fc29082cf0e621ca439788dd0e721bdc00d8ad9066a2bdc0d1819305aa0b842f7860d0a6a2d62113c727053507ae3a4874d127a1bdc0f58570843b15542f7421b87ce123210cc4450b95025e2368096842f098c04d417b8e961cf42d982ed1396172c22a843f091d05960b2817a8427156414b420392c609e2100c6050c21034e3e880d304061ed2069c2010f8a0ad420e899702ba09f402989f90426034c4d187c6842718641a181b9067217d44e8406985da01a2101c007040326543c440e38a4a038a0f6c4570b8d07ae0f681eb131107de10c8be280b3051c02c41f3809a20620f0c3e700a20e0204dc8070ffe109404d41df853e146426d872911aa24f457541d9892a178c24641778be211a40bb40738be201ca0bbc6bd02ee15520a0c2df17a5047e5eb864881530a942d682d704e61a7c340828b0d421ce434585c505960aec2e685cf023e02a421883ab0c5d04c62e282d704e60a942d6813111aa147c0a041c789c20aa42d681c70b79072e2e085c30501071e3938681055208bc1bf41818ae206042b741c58b5a135c48541c184ee0fca0dfc5d90bb60bd4230414d8bee0cf40a6833a837b16fc16a855d0bba176c042845d08be2f2a0d5c1d9067504ae0958082829b05342a5419580f201520c0c0950495025e30c809682e705fc520819a824b17c426040d7895605ca05fc5f10b15026e5ee878c80470b3421e87370e861cf433b86eb004501363f883310099025e2fa82bd068101a64b783dc809b293406b87f1032a06040268009037222fc0dd847316aa0154414809b012e01a440382cd10de22fc05f8ac7115600ec2fb8249111901a60088125158e08142c18068832b1fc406b861906622d2206bc04d01ad0606026818101af1eac06b883c83031fc40c2818110dd06160cd84ab052e0c0c2ae8619037d060602687e30f5503be0cd81ba809b1fc402688b901de21bc003883d030623044ae862081df1fc406a84111119028e27880ee809b06043f88007107a060c46080d507fa06145a081bd009a066c1ce872506da06ac38c404d915603541fe836f100e001c41e81bd10520b244468183118225a40268195152a0eec051837d06a2033445f41bd800e20f40c188c10ca2072c0f941ab89f6077a0cac86f0ac222ac01d851d15f20d9a0c2c009152906063f88a95000e20f40c188c10c9a06545c4896881e30a4c1138083170203c20b4c0e1006225744e641118d4e0cba033c15b009a02940338111092903be029822c81ab02d45d380d5129a2f6a01cc0ef174e03544dc8199033605a44a1808313f204e401c8a2482d30134078c15b01e503be4e28ba6819b132424b85190b8a10cc252406780ce1252003c0cd000e05a407840cd8356065454a81bd083206ac0cc818501a2020c07780cd037a06540c080bb07fa0dbc1a683c106fa105c1f341858356066430f884b032a06120dec1ab0332187c0ca81bd01e6212c05a804d0b761c020dec1ab032a03545d741ab853a06e4026855d01de0a520c7c5f71171061605a8bc68303066c29483370371052e0ad814b0105028635e85e70142123c2ac8555045208020bbc15b07ce03d20b9c19708dd05b63dc83f10f6d05a612a861e82a7090c559412d84d204b42fb833a825b17dc0964133884a1e22092c0bf032a253407780d11081048615a81ac823b16fc4e585db051614dc09286031059042e0cd8b5481db118c2b9404380860d1a06ec3e502a21252064c5250ba5022e2fb8aa8810312e40cd84e880c3167c5db4045859e011202cc155010501160858952806f0b3c15285b7046e135c0c48aff12a61c9c39887290d021bc446e86690e72283400d81b314ee05b457b82e10116012414480c911fd00ae01587ff110e01844468059111e00dc419811d008a22445d5879f00261f9c11b822108362a5c0768882808b223416788870b4e00c459a85bf07861cdc2638a5f09be2464433842907ca106c441836b06f60e041c283630a6a27dc2ec84550915) (ReplayFast.packedGroup 6 0x73e09987d0831b14343e987d10f96149405d8217016a1b940c681cf0c3e107404540678fa21f5420e85f500ce087c3da40c587162e82033c7d102661f4403387cf09a217d43e9815d0406148406287b101ca1edc17f833c818b17d406280d30f6d019e2fa87d30fa2053417f83090aa60c143db854b07d6057c3da85c50116003c16687b10ce61f2c29283d900ce1e22131c2cf0759098617c84f484bf0b3c5cf425d8a92057c1f8425b8f5a000c44742538f32000c43341e3802a078a016c02d15a9019626584db00ca016a128c80b1022000c3c741e390fa22dc205406783c6019a04dc31d0135093e225809a80cb019404d42478cfe026a009c1e3002508e61e4809a8467093c04d41c38386026a117c4ed0135075e0eb809a8043078c01042258546026a106c1e30505017e0f1805e8017002c04d42058c8e026a101c56d013507f6338809a83f7078c50441f98e76026a0f4c5630135079e2af809a83bb078c21c41d584a6026a0e9ca210135074649b809a80bb017404d41cf839e026a0e2c251013506e60e9809a8367096c04d41b183c607720c6c1fd0135061e102809a82fb14b404d416784ba026a091c25f0135047e130809a81971cc4334872712320dac0ae811f067208ac06581ae823f057416a82fb0a920bf42ee8b8107ce115405c8099091904364db83970182215c0ea409986d6161404c816680b7016c5224105861e14aa062c36100fa099c2a4409792ce026a03dc5f5060a2d0404b85ea80c31f3c45c80b90f52016e212888a80a71bd4591404983a2026a01dc1b90376014c01d404383f6026a020c53b000100de3bc80df00f2188a007c4d7055205f40078037083a2eaa01bc221001f09cc15487270d0226dc16a85ad03120a341ca822f000214d40078041118600dc2f68469044a1eb2020c00f03120aa43938681072a230c15487270d0208bc007883f04e60aa43938681136e0b540c485ad051a0304398866909ae0574131822b15a500de2fa883e801f0aa43938681031208bc0078041006e2eb42fa802a8083003c2d6872705521a040c483950002135c448827d0b8a1c9c1a4818904e61a0414689b705d60b543af839505d208bc39487390e6219a429a804300b61fb4419806101360b3457b80410472012202dc7930f5217d42f6846d0a961b3c3c440438a6a0f7404d80611065003e2d6827d0b8a1c9c1a4827305521a044db82d503120a341ca82e9045e1ca439c80010a6a010c00783dd0136273c030801980b61ee2007c73905aa006404d807b001e1f5445e8157041901ee29a806100f620ea030c5f50bda11a423685630d9e06343c44019859a006457b819300c1010e39487390e4e09cc1548681136e0b540008535008603140ae85f5017217b42b6826308da026c2a583dd0f9d031615487270d0208bc5d6407b8a6a0b24209883480871c9c1548681031200de1ca89cc8003000422a804305c2135c2d6829b0e4e1bc448c81c50b3a17644574001818a000426b82a90b5a00da021c0c500f6000426b82a90b5a11a401bc0430c2d00d616685c504e606244db86830d0e1a3439c8613057217440f481e7035d003e16b89768003135c15485ad0b7a01ec00082e1006e048c26b8189055200d40d98245113608ac0c382d5018a003c2d687270de212dc47f8401099a104c0868832806b048c01b807b001e03840c484d7055216b408281b10e4e1cbc37886f7096e00d42bb8377023e2f842b541b189ae0a6a0bec5ad0b79048e26b82a90b5a184c39785bc820b000401b8245107e003c03d815d045629840c34001806e0414000818703120aa426b85ad13ce1c9c378872f0dee12dc00780e100f61cc43348123045605745304123806a15c42bb851f06ee0f5c5f0811e806b091c32a4001801e135c0c480e1006e061c2d682a913ce1cc433487270de212dc06288ff024600d40e2849f0b460b840d881b30476091c1c7823304f218f432981f906b600040be41f98b5a135c0c480370552279c39386f1096e0314172410d84c622ba082c4d70312003c0708037030e16b415489e70e6219a439786f70e4e1bc425b80c511fe048c08283ff1069041601a82a905be09142bb81b3011e0ddc082811e806f01ec00784d704fa07e4140841904060b9c0c382e105aa21b44288773106e0f940cd8a1305c620942f8803701360b0c16081d10296092424a846d0219080e03d828104060b9e17088a885cb0ffc47f428185c2224a113c15d0117022c04d420d8bee2aba101c5f7050107e644d8413111d061e06284d70552089c50c41058c3a09e2062c4d7055216b434e407b8552135c2d6807b00871bc4021407b883a21e4443400f89ae0aa42d6800f00871c9c2de400f801e1bc443c88ac801f0b940c484d7055216b400789e70e4e1cc434086f10cd21fb459d81c510f223fc25b8043093e1dcc06380c505ce08cc13c86b508560da2007c2e5001e062426b82a90b5a0b84428877300f61c9c39886810de219a43f681c5143223fc25b849f018e0b9c1928429106e16b4154807b0e4e1a0426b86f11432062439886690fda21440e2849f0ee623fc06384b705ce08ac16a88a90bee0cfc0ab87ca80f722a426b86ab08520e242f8807a8207040c08240e781ce06c203dc8a900f620da007c18909ae0aa42d685bd0e4e1cc439486810de2)))) (q (q (ReplayFast.packedGroup 6 0x1bc00d807380061f9a037c2cf0a4a16b434f86a10d461a0439c89130b9a16f42d0806f0515006e3f982cf0b5a1d6400d832f15b204ec048822b047e07fc03987370e7a1a0448c89130b7a131c26f84cb0fc20f9403a803f0b7e176c27c84d90a6a1154162858f091a1c441dc854709ee228203ac3e5024901ce56c81ff059e1e2c190800f12aa10fc01f85f1014200143f480dd08321f82037c0c109be1f8426584bf0fd2104c52f404f82a20012025c1e508b604ba020c1f7024e060201fc0371122273c460403b82ae001201cc565000900de05c8004804314740ba87310e5219a449e80b3153e256c0b7842f0321001600287c4803b17dc12e814c801f0b3c064400d874e0d7c34c86af0db211341678af6800b1f44002800f004200343db801d0f720c6c15782a50faa1ec408287b4803b00743c4800d0f6e008400287d1006e1ed415487b100720e744cb4039801a1edc00e87890fa2008400280370f6a0aa43d88197016a007415b8788806f0be45aa896b09a602d40cf819d01a20b040ac87630362079a006c63900421f4400687b5054a0aa401b87b8801b00343ea80210fa200e43c4800305661ee403d87b0807300343ea80210fa200ec3dc82af0f62104c01c403b818a1f42006c00f0ac201d43dc80210fa200343da82a9006f034c3d8400d804200143e880370f620acc3c4800d0f8e26e405a80bb0f9900de007856100ea034c3dc40218fa61f440078561000a1eec3aa89990e4e1ca448c8739004200ec03a85a70f7218e401b87b508421efc0e7815d09a6047c3598339037a1f1a01bc7d30fa2003c4cc87290e7200ec2df87cb0a32172c22180370f6e18e44d885a70e4e246434087bb134609cc176811c806f00840078561007601d43e889990e5e1bdc3948739127a1f4c3dd82b5006e1f2c2df89b10a3210f420e85cb05a2110c34a86cd0c0629d429b8a5b06aa15bc04a83d680771f4420e87d5004200ec3dc80030f1201043db80d90fa2266400280bb0f9600fc3d8822f0bbd00fe00187890fa2003c3e9851908421efc26d87b5000a1cbc37b82450ae215e429a83cf009600fc2f7821d02960c4c02781d901e602bc04c80de80971f4c3e881031741010601d87b90fa2266439487390fa6003c2e282cb0c861f2a01dc0210fa218e409985f502ba080a01bc00f134e1f42010c7d1084a1f444cc872f0dee1ca439c873111ba003c3e980050f761e2401b87d5007600843dc403b8a420b3c11f81930346144456c8335083a180c1c6811b0c9e1c3c0a1806b08c62d62010c7d30fa2003c39c83dd0f6e0bfc010841d0be900de3e987d1001e2664394873907ba1edc290872f0dee24f42b0875500ea16fc46487b9136210742e584430f96136c21087bf006e12b4253835d0696029c00787bb0fa2136c4cc8729127a146c36e856100ea1ee42d387d30b7e1c9c48c800501761b9413087b5134606fc3e3853501ae032c3d840378fa2003c3e584db02ba00140ba81ef0f6214d405a810b095627e425d8036801f00ec3dc80030f1200143e7800f0f6212e43e987d10f761d5421d87d5021e18e43da85f1054a26641bf87b70632139c2c5823507d61aea01dc7cf000a003c3d88637003a2e743c4400f8f9e1f4400782af05660aa43dc87890f6a052420e85f6801f1f2c00787cf000a18e40a6804102ba00ea020c7d30fa2266439485f7008217dc1a140418fa2138419082170ab60eb4166816c807702a44298788801f1f3c3dc87cb0fa61f444cc8729000a10ec3ea84e104c6003c025841d03ae0dc42f88319064e119c13287c2801f1f4c3e889990e521f3c3e584e104c6001421d87d506e21cc446e841d0be2091c20987c7172201cc0078a170f85003e2f882c908d20b544d0848e801b104c3e840058fa61f4420e87d117421f444cb80410f72000c3c4800f0fa216a43dd875501e21ed415289990e4e1ca449e873913be1edc01d82cf0136040c06787b115da01bc05a84070176125c3ad800d0dca07040b0800482071f4415289990e4e246422a846915621f52067c7d1000214d426b82a513321c9c37886810b52043416a82e30bde1f5204dc7d113321c9c37886810b5216842df87d508d200fc067814b01361ec430b89b70a6a2dea04dc7d113321c9c34080bb13f21b9406083ed040900ee3e880410f72003c001878907fa03c43da82a513321ca439c89df0f6e1c9c37883730b521eec3aa843b0ba617343ea843f089216740e5846904961ad43e7836909a208b425a84b102fe062429a87b1013600ea007c7d100821ee400187890f761d5420e841308421f1c3df817702061edc07887b5054a04c416b800f04e6266426881290e6201b411e88dd133903c60b489c501e226e2081c0410f721f4420987c7083a108408187be82ef1f4421087bf08261f1c20e80410f72012c081c7cb00061e2428c843b0f9e05dc3ea40d9861e0b0c05a820501762574081406785a21a5c2a740418f961f4c033818d0fa2107402081cf082610843e387bf02ba1f4406c87cf0b6a07ac3d882d513f217fc19c40d98bee0f941a180d90a9507ae26585bf0a7627943a481eb15c101060e7818d0fa6019c2df87d10f9610740ae808b0f9e104c21087c70f7e1acc3da80410f6207e40d9803b05aa05fc1df83f9164106363e9818d0f9e14643e5418d831a) (ReplayFast.packedGroup 6 0x2e06980c500160074078c10b0212152a073c0d307ca0314073859301e209b42a580810212042a086c3a10b79039e07380f1806a104c01440e78b0e007606980c50016007419f40d3806a034c062804f015a236443440d3806a031454b841908421e7c441802902ba02fc07a857f07d6020408540ad817e0462017c3b91142141401a80c50a1a10fc08c810d017e0b540fd889307521a84075802f106900d601a803d911a00dc0784035824622fc2fb8007009e03ac005803d0fe222ac01c8819031202d45c980ad007629fa00ec5f7090a034c15e400b809e00f40758039001602843f884cf1155002e21f850d000e013c01e80e705aa17dc00582170131002e00e85f70056013c01e80eb000e083401b80350015039e2fb813701e602042a58144806b10fc0968543006a29ea005c50d0f5a22b4005881b02ea1fdc0c486e70dde1a0433480e7050d04de3f98a1d0fe104b609e8818824700dc09140eb8bee03ac2c38098824717dc01580ef826204ca075c5f7009e03ac2c984bd0a96053409c80f481d717dc2c48098809f0ee42be85050b02013c05a809901d5013e2be802b01de0ee4282857f0b0215f42bd804f084203d421b88e115c903c63d58003107903be1dc8505016a203a003c007029600dc01080d58bee09a404cc03b0685020607980f1010500f627883e50bee24aa010c02118061e4a003c14b0772001c04080ef1142048a003c14b034e01342d48137000e04b41dc850d029e132c06a88a1024600a40a885350af615f40dd819902e600f4379893d021e272406f8621013105460148151001a1d5a06ac1a7009a14140a880d5005105460628118829f1e941588836826f001c096814b034e01341dc8483086e120407580810a0a05442c98257027204dc235829506de06dc1c0814e82a3052c0d3804d000e04b4278814f8e6a2a5c10480be825b04b40a540ef897203ba069c0d3021503ae0f1870481ab03ac3ab40078296001c01480d5034e104c026414b806e051c3d5814303ea052601c8542828f052403987f10286051a0a4c2ad05660a9c41e80391031051e15980390fb1050e15482ab0f1504fe5168899082a1eaa09ec8bf105200d43f84133841621ba098c421084a1e62002c05d0009030622a80c109dd04060dc823902020b1a01fc0cb007d014602883e700ba0292089c25704e100160898004825f051c002412b82aa0012094c4510009017602e8004824f053c00241018202001207dc0fb000903fe07f8004824b175423c411f8baa0c7a01ec5d5007904762ea8476823717541e5403f8bde00fa08cc5e7007d043e2f5803e821b17a401f410b8bda00fa084c46d007d04162fa803e82070c4401f40fd862600fa079c309007d03c6183803e81cb0c5401f40df862e00fa06ec2ff007d0366182803e81a7155c01f40d18aa200fa067c371007d03362f2803e81970c3c01f40bd8b8a05ea055c4e301c9028e15081528037138400d409589ba0b4a022c4dd05b100ce16580cc806316fc2ed402f855e2832010c02f0041003621d800c80530034419402190160aac41e401388ce00fa007c29703560a62006c88d0062221c014803f0042016c00687e714be0abc0ba888f059e149405e821105aa00ac40880330be100364438031108a003c40882a50026132c0228427126a003439440138042016c014803f06e200ac2f8809504260462007c0310042004c02d400d911e1ce449e82cf0a4a0ef44d7800f0882009400640458042016c014803f0be200aa009c029007e004c06a8045021d004e014803f0f3e0ac4009404587fa106c20b841906de028c3cf4021910e00c401087e709b6011415882be808b223c11f8029007e211400980450f3e16ac2d680d51021008601888870a3a136c0148769055e024c08481750eb600844f385970b321e744474065806e0882018c2bf111a223c1588029007e0c84015803100b6151424987d7104217141658435152e01dc1b580aa806300ac014803f085217c2014c0650642223c0c185d50062221c01585fb0bfa0ac42d382cf166a0f0c3208737098e297c26f891910ce0f9403b837b06d6035c1c080290e061314202881108aa2ac2032c88f03061f5c03240a38146219a064c39f074612b2032c82105ba17242d383210596032411185cf087e00c4070888700ca13840d6813b022101960188321005617542fd856110420b2c16e85a7108a1da43f3806d102201942de81110e620aec09f813d11ba19e441c40c9856200c2062c5f1007d02fe234803e812f025c11740bd846e098c3508ad8812f02f411c81b301f2025a05ec1b9044a06940b540bb8b7209cc36240b98bee1ab202bc05716a902de23280f4807317dc01c40b5889e0012059c4db01f902be12d883e80ef109403b40a9852e0a640cf812a814f20dc21d88868143132c26b87ea8137126428a84a6802b005445b887d03c6196c1a780a280b30164002409984a620ba04acbb9111902460c1883c80e701cc3ee407b817a001203ac0b7000901be190802d806e07d200dc321098e136c26f84cb00c21f841f2801b0fe60a2401f85f10656142403a87db0456038c3a188dd00de07d4291815b053a00b424a406f8be21fcc167833515b204ec16a8a1f11420ee424a401b89b6018426587d900360b5417180bf007d006e3f985e10fb2)) (q (ReplayFast.packedGroup 6 0x9f445f877f0016000404f800f004620a426e823b0b6a00dc3d582a7003a0dac06d847f002203fc0ee82c6803b069c0bf81a1140200b2007c001030620f4007803b117e002c2b087f103e600dc3d5801d095600fc4148a4d032e14f40b18abb023900fe00085b3001616fc1ee82ed0e6e1a0448c85db0a6a11c425d817f1132031c148401d8002060c41e800b0b7e01a441480151232279400dc2d514c2033c1614015813e002c26480010a76147437387130e6e2ca40f788c8801f002c2b088bf000204943bf885b0b7e027c0c1883d0a3a223410c87370e7a1cfc48c86eb0dee003c0ba84dd07c228fc201804501360f4429f898f13960b542cd81270679003e000809f0016147445f85bf111a08643bf885b0fe207cc007840f00362262007c0010b661cfc37b873d0dd61cdc48c86f1001616fc04f851d0a76125c2648b2914ba062c2b8856f03da012a005c061003a002c54b888d003a08c4005c00b002a011c2fb800f0039002e4468015008e007407080390076206406a87f1028e002c05c813e8017027c0ba801507ca011c2fb803f0a4a23a44d68535045616440058494808f00a400e8001084a024200ecb9b006e00743cc804388420afa00ec015003a17dc0158015003a010c05c8b9b006e28b2021c09f008600dc3c58175007e2e6c00e8525002a1d6c15481488087005406a801c807f223c45f803d884a0c8a01ac4e10535005603280148067107400a402192321a041ef80c10a99007600080370411006e06b8a4c800300040328001002b00dc13b87aa8027027c26d806080070e6400240018002000c082804e80030004001810501e6186404c4001802600040018105001f109401540018002000c0828037001e1e3a000c32312e6027c00a80130006006c01b8795007605d415485250b5a04143cf8421067e08ac4d6801d0f520004078401d82ea138429289e7041e021c398872908861c5c334893d0a3606d44ad828f0039006e001803b013e149408280dd01e6020401b879101561ea400083eb0a96029c05f801a802b000c082805f020a03cc0f480988027000c082802b006e1eac5288a4f017e04142fc8081021d001e08380f9030d000e01a8029002a027c009803701ca10841298043017e001c01e80490106188404283e7013a018411f84970996000c08a87ad08420b3c29287510f2a016401f848d0f2210fc07185c50066276439e88df06b20d741fb83d702e21b1438f86ca800f000c3d682cf0a4a1e3c010804700c203141f2800701ea122c115813b087e247a023c5ad059e01ac1fc81de808701bc01a4013806a00a400a809f00de00dc038801300860184024803d0ad210841294043806e00d40148003013e005403780130ac2012401e82330106016402e8187008601ec03a80f90a0e1c6c5c781010252041c00240138052000c3d680710ea21e540d3878f00a2018403680c50f22011c0d3812b002604c2028c0030f1e1d443ca87ad09b6066c09880510f2101c60728028800f0f94003807080df00dc137802908260392028c0e70256059c028406b89b61464086404981be28aa023c0bf015a0364087403d83320122016c175035e19843318681127a1e0c552401d8c361c24023806b011e03b200ac015003a1f7403787f0803b0054016883d002a00dc5fd4015806e0054039878a802b00d401b809f003a00f400a87ad000600a200ac23709c205d400a82630d42198c074825e806b00dc01e8793004f1094014401d813e00dc01e80eb0052138400187950ea202bc05187a9016a009c09d812f0256020c103801d0f22071c1658251022a16f408889530e520b6c1218274804f06b4080803501ce075402e83eb000a02940588027081502d600180a30f52031405a812903c60344056813e8147000c057851901f61ca439c89df0f22039c09580a302020014058807b0815028e00180af0a3203ec394873913be1e4439786f7127a1cc433487270d02138421f80b50252078c09883730b96165c06580a304a103ee270838911f2045412840eb803200a2033c73900ce174a072c0030f5500561678175046e039437787430499004e06283e501ea125408480130252002c00a80d1049d028e12285190af215c41a28ae70616172c1ac85a10b8605042cf86c90e120f5c231808d0145039e00e80350105019e39c893d15ce172c18583590b86171403340e591ba085419a40d9845203f404140d385f207e45a682bc800f001c24540cf81f61862065c0cb03a503360e1825900bd006e00d8494813f027c5b740a78922001c2c840018a6a000406740a18c4603ec041409f9156038443a888680ff047c255819480bf0cec19e81c50579013e01d833c8093039414b403f819600fc160805f052d00d607e802e803b040c00e402f81f60b0a007c0d9001d007602482c08037002c07a8591086e046c066400b800e0c8c003888f084a00d2003c007001600d4286843f0b7e172c39e89130d7202d41dc801b0bee00741f2809f014203aa00ec3b9006a002c05a80070a1a10fc2df85cb0e7a244c35c8123003700a4210841300360034417401b801a029c3828835099613aa005c04f018a02b405a80d307ca031401a83b90a1a10fc073889b16ee224c0be800b106a0b3c2e9873d0dd6007408987e900361fdc017401d818a01fc084824904dd) (q (ReplayFast.packedGroup 6 0x12ac44c849713e60fbc05d874a8007001400380370f560a9c40c800917da002c0014007806e0014003800917d9001e0028007103207cc007801100070014414885b0f5600042df800d107a00ec004809f007222e43fa80cd09ba172c033873d0e2a1bac009842310de000c241841511320dac2024011800a001c40c81f3001e002e21f800510521eac000800d107a00ec004803911721fd400586e70e260044009c09f09ba000429d8b290ae208ac0d4833905aa014a005c00900020034002883d007222e421f88290f56002c008c00314a1002e48c86f10002027c4f9827b1645000e00185271499000e01d80150aba000c10d4007800a00245f68005105209cc0078001001a20f400885f70fea063c3bf885b0f5616fc04f800b09ba108c43784151132001c373873702de0a3c2e589b108860fe41fa8a750c0619ec36f80c30a9a1a0c342862b0e9603dc23083de80170014414827300020bb4006883d0022063c13e87ab001e16fc01d8009013e1fc40d9807b149a0ce458e8023023e07440dd8079026a04e402a84090956002c44c4011800a00245f680050f560004006883d00760024414801300222e4c07783e5016e293a008c00510520044000800d107a002404f821701de0f9400d85950df2128c3448abc8027004400287ab0002003c2df87f50026105444c8007002e1cdc47e4017801e01840098011013e137400080050fea09cc17685b310b61eac006883d0076001c3738713092a02f414783cf0d0a0fec3144013800a04ca008c001001a001441e803b00121fc40d98342801f001445f400b87de076a003c681000a2e6c0008301004100160038005022e00dc00380090fae027c00284e1000e00a401d8001111e06b421f802b143a17dc2a24005800e0afc00380290fce0014155881100ea01ec3818473152d001601b80070fce001400480070052034c06a807500f600743814005800e1f9c007888f005200240d9803b0ed2000400680d51116004c03a807b0672004450e8703032e10fc0058b1d0376001403f400f800e223c01485450bee00aa003c00700320002003c007001200ec00b82a90a8600dc00782f9067200bc0f4400f800e005c00482a90a8603342fb805b013e0acc1918519000216fc01d84e10b4e00340d68795087e120c2e580670e6e1d240988a2d04fe13bc0fe836b05260b54007847e802f002401d80170116016a00bc03d000216fc04f800709c21ae4394873906ca1cbc37b893d122600ec2d3800d0a3202cc50e834502de10fc2218017006e048200bc009002e0024000809f0cda180c24c85370a0614e40e440078002001c00cc009001a0062003c009000e018411380d514c5001e01b801f00760094212878b00ea01ec38d84731175001600481b303f201d42ae830300ba001c00240258ac2002400085430556050c0d9833900ea01ec38d801d163a047c09a8139081228b2011c001013e05fc0298196803f00dc000800d007a007c21084250f161d443cc80110309007e000800d007a027c26d8519143a00042df85a7013e02cc00484db0a321ae4393844308921ca449e802305a20ad400f85428047027c1a2800900021a4c34a86530c0612642878a750a6e18d40128164803f027c26d800100121084212878b0ea21e443cc81b300221afc25589fe803b002404b401b87ca16442ca853510f2128a00ac1fd02be02a2008c09f0002169c14f872f0dee1c9c48c86f109b614642df8009092e14ec2eb804114b9003e29a80308017065c0e840098022002c2b0800f0002169c04f8047006e01143cf8a2d084200040058561013e003c01a8047004e00dc00a82cd002216d43cc87510f22007c3c784c500122d5200ac00b002208ec04f8175000200d42df800f0ac2004c28e8b170c8619d45428aad156e0acc3a183a50112126424d853f0ea219dc1eb802303e21b2433581cc8023003c008842b0085004601b8027001e2a2c000800b0ac2027c28e800f002600d402385bf0022219c3cf8015030a20441ec82ab059a1ae44108727123200ec25585a700ee006c0164015802200040058561001e00d402385bf002a00fc48c82cd13ca00ec00d8820802300040058561001e011c0988035001e0044166803b003a12ac01d8425145a1e441b58049067207842a4404984ce0954050401d800200d42df800b001e1584009809f0a3a14ec24b80151232279416a8339045609ac318871507f22d4a008c001006a16fc005800f0b4e027c3218737084a28b448c8011095606141b5802d0f1e0b54176879100fa00742448404803b12ac00e80488023003c00080350b7e027c00584250ea21e543218737002209fc3c74049813e000401a85bf0016003c32187371232158400985a71672270c0184047883a04940154027806e00041048027001d0116159842500c500d6447803d001d007e005823b013e05d400785610026147404982a9006a109414287310e521c5c334893d012a06d425680c9011a007c5b6400f801e1ff201fc0010b7e002c04f86430e7a1bac28e853b092e132446f8809155612940bc824105ed00b62df85db003b14d425d4011800216cc2df800b013e190c39b8919092e237c40489e5038205c40bc82410401003e3bf8001030620f445f800b013e003c2da80231052004402b85428023223401b87ab149e) (ReplayFast.packedGroup 2 0x6001407082210001000e001888c800b0afc001c033000300144468005117e001400187f1001200dc0268001001a20f40d981f30b7e027c01d8bed013201ec5268a61067220a40c78023163a07440dd811f00f204d409c80550812))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2276674 : (runProg 6 (evenMask 217) (s2276674,get4 s2276674 0) p2276674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h64 h74 h90 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u122 (R u90 (R u74 Z1330 74) 90) 122)
  have u94 := (R u122 (R u90 (R u74 Z1333 74) 90) 122)
  have u82 := (R u122 (R u90 (R u74 Z1334 74) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2276674 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1126 u94 94),Z2188,Z3317⟩,⟨⟨(R u71 Z331 71),(R Z4129 u126 126),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1355,Z2463,Z3572⟩,⟨Z635,Z1584,(R u37 Z2716 37),Z3803⟩,⟨Z919,(R Z1869 u108 108),Z2889,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4056 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1167 71),(R u44 Z2237 44),Z3372⟩,⟨⟨(R u71 Z369 71),Z4149,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1399,(R u57 Z2506 57),Z3615⟩,⟨(R u7 Z720 7),Z1606,Z2768,Z3837⟩,⟨Z964,(R u37 Z1907 37),(R u57 Z2925 57),Z3952⟩⟩,⟨⟨⟨Z155,Z4078,Z155,Z155⟩,Z1198,Z2332,Z3433⟩,⟨⟨Z493,(R Z4166 u124 124),Z493,Z493⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2644 u113 113) u123 123),Z3668⟩,⟨Z777,(R Z1657 u92 92),Z2817,Z3878⟩,⟨(R (R Z1022 u82 82) u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z289,(R Z4100 u126 126),Z289,Z289⟩,Z1222,Z2404,Z3508⟩,⟨Z546,Z1559,Z2662,Z3756⟩,⟨Z811,Z1751,Z2859,Z3906⟩,⟨(R Z1075 u69 69),Z2052,(R Z3236 u64 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1132 7),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3322⟩,⟨⟨(R u7 Z338 7),(R Z4135 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1363,Z2471,Z3579⟩,⟨(R u74 Z679 74),Z1589,(R u101 Z2742 101),Z3820⟩,⟨Z926,(R u37 Z1880 37),Z2901,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4062 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1175 71),(R u44 Z2242 44),Z3384⟩,⟨⟨(R u1 Z398 1),(R Z4154 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1403,(R Z2565 u58 58),Z3620⟩,⟨(R u71 Z733 71),Z1614,Z2773,Z3859⟩,⟨Z971,(R u37 Z1912 37),(R u57 Z3001 57),Z3956⟩⟩,⟨⟨⟨Z164,Z4087,Z164,Z164⟩,Z1202,Z2346,Z3446⟩,⟨Z509,Z1502,Z2648,Z3690⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),Z2830,Z3882⟩,⟨(R Z1044 u5 5),(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4106,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1226,Z2414,Z3515⟩,⟨(R u44 Z564 44),Z1564,Z2673,Z3776⟩,⟨(R u65 Z849 65),Z1787,Z2869,(R Z3921 u106 106)⟩,⟨Z1083,Z2056,(R (R Z3259 u123 123) u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4041 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1143 7),(R u44 Z2225 44),Z3328⟩,⟨⟨(R u7 Z342 7),(R Z4139 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1367,Z2485,Z3596⟩,⟨(R u74 Z696 74),Z1594,Z2755,Z3825⟩,⟨Z943,(R u101 Z1891 101),Z2909,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1187,(R u37 Z2285 37),Z3390⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4158,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1413,Z2615,Z3639⟩,⟨(R u71 Z745 71),(R Z1630 u64 64),(R (R Z2800 u114 114) u126 126),Z3864⟩,⟨Z994,(R u101 Z1933 101),(R u57 Z3011 57),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z186,(R Z4091 u114 114),Z186,Z186⟩,Z1210,Z2370,Z3473⟩,⟨Z525,(R (R Z1521 u14 14) u26 26),Z2652,Z3708⟩,⟨Z797,Z1712,Z2834,Z3895⟩,⟨Z1051,Z2025,(R Z3183 u58 58),(R (R Z3977 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4114 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1233,Z2424,Z3525⟩,⟨Z577,Z1569,Z2692,Z3784⟩,⟨Z871,Z1817,(R Z2881 u64 64),Z3926⟩,⟨Z1098,(R u57 Z2070 57),Z3298,(R Z3996 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4047 u124 124),Z35,Z35⟩,(R u7 Z1149 7),(R u44 Z2231 44),Z3351⟩,⟨⟨(R u71 Z362 71),(R Z4144 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z2493 57),Z3610⟩,⟨(R u7 Z710 7),Z1600,Z2764,Z3829⟩,⟨Z948,(R u101 Z1898 101),(R u57 Z2920 57),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4074,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1194,(R u101 Z2311 101),Z3424⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4162 u124 124),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1469,Z2620,Z3661⟩,⟨(R u71 Z751 71),(R (R Z1653 u92 92) u94 94),Z2810,Z3874⟩,⟨(R (R Z1017 u82 82) u92 92),(R u101 Z1939 101),(R u57 Z3015 57),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4095,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1217,Z2388,Z3501⟩,⟨Z538,Z1555,Z2657,Z3745⟩,⟨Z801,Z1729,Z2843,Z3899⟩,⟨Z1060,Z2036,(R Z3232 u64 64),Z3982⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4124,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),Z2435,Z3545⟩,⟨(R (R Z621 u5 5) u14 14),Z1580,(R u37 Z2703 37),Z3792⟩,⟨Z883,Z1831,(R Z2885 u64 64),Z3930⟩,⟨Z1106,(R u44 Z2128 44),(R (R Z3311 u124 124) u126 126),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4011 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1127 u82 82) u94 94),Z2214,Z3318⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4132 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1358,Z2464,Z3574⟩,⟨Z644,Z1585,Z2722,Z3805⟩,⟨Z921,(R Z1870 u108 108),Z2896,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4057,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1169 71),(R u44 Z2238 44),Z3373⟩,⟨⟨(R u71 Z370 71),(R Z4150 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1400,Z2542,Z3616⟩,⟨(R u7 Z722 7),Z1607,Z2770,Z3841⟩,⟨Z966,(R u37 Z1908 37),(R u57 Z2927 57),Z3953⟩⟩,⟨⟨⟨Z158,Z4080,Z158,Z158⟩,Z1199,Z2335,Z3439⟩,⟨⟨Z496,(R Z4167 u126 126),Z496,Z496⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2645 u123 123),Z3670⟩,⟨(R Z780 u14 14),(R (R Z1658 u92 92) u94 94),Z2821,Z3879⟩,⟨Z1023,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z293,Z4101,Z293,Z293⟩,Z1223,Z2407,Z3509⟩,⟨Z551,Z1560,Z2665,Z3757⟩,⟨(R u1 Z814 1),(R (R Z1763 u106 106) u114 114),Z2860,Z3908⟩,⟨Z1076,Z2053,Z3247,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4035,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3324⟩,⟨⟨(R u7 Z339 7),(R Z4136 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1364,(R Z2482 u108 108),Z3589⟩,⟨(R u74 Z683 74),Z1590,(R (R Z2748 u113 113) u125 125),Z3821⟩,⟨Z935,(R u37 Z1885 37),Z2906,Z3940⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4063 u126 126),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1182,(R u44 Z2243 44),Z3385⟩,⟨⟨(R u1 Z402 1),(R (R Z4155 u114 114) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1404,(R Z2566 u58 58),Z3632⟩,⟨(R u71 Z736 71),Z1617,Z2776,Z3860⟩,⟨Z977,(R u37 Z1913 37),(R u57 Z3002 57),(R Z3957 u124 124)⟩⟩,⟨⟨⟨Z179,Z4088,Z179,Z179⟩,Z1203,(R Z2351 u14 14),Z3449⟩,⟨Z515,Z1504,Z2649,Z3691⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z2831,Z3883⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R (R Z3179 u58 58) u64 64),(R (R Z3974 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4107,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1227,Z2415,Z3519⟩,⟨(R u44 Z565 44),Z1565,Z2679,Z3778⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z1799,Z2872,(R Z3922 u106 106)⟩,⟨Z1087,Z2057,(R (R Z3260 u123 123) u125 125),(R Z3993 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1145 7),(R u44 Z2226 44),Z3335⟩,⟨⟨(R u7 Z343 7),(R Z4141 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1384,(R Z2486 u108 108),Z3601⟩,⟨(R Z702 u94 94),Z1595,Z2758,Z3826⟩,⟨Z944,(R u101 Z1892 101),Z2910,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4070 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1189,(R u37 Z2291 37),Z3401⟩,⟨⟨(R u65 Z424 65),(R Z4159 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1414,Z2616,Z3644⟩,⟨(R u71 Z746 71),(R Z1631 u64 64),(R (R Z2804 u114 114) u126 126),Z3866⟩,⟨Z995,(R u101 Z1934 101),(R u57 Z3012 57),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z187,(R Z4092 u114 114),Z187,Z187⟩,Z1212,(R (R Z2380 u106 106) u126 126),Z3491⟩,⟨Z526,(R (R Z1525 u14 14) u26 26),Z2654,Z3710⟩,⟨Z798,Z1724,Z2837,Z3896⟩,⟨Z1054,Z2028,(R (R Z3184 u58 58) u64 64),(R (R Z3978 u14 14) u126 126)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4115 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1248 57),Z2427,Z3528⟩,⟨(R (R Z597 u92 92) u108 108),Z1571,(R (R Z2694 u114 114) u124 124),Z3786⟩,⟨Z876,Z1818,Z2882,(R Z3927 u114 114)⟩,⟨Z1100,(R u57 Z2074 57),Z3299,(R Z3997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4048 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1161 71),(R u44 Z2233 44),Z3352⟩,⟨⟨(R u71 Z365 71),(R Z4145 u126 126),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z2497 57),Z3612⟩,⟨(R u7 Z713 7),Z1603,Z2765,Z3830⟩,⟨Z952,(R u101 Z1901 101),(R u57 Z2922 57),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4075,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1195,(R u101 Z2317 101),Z3425⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R Z4163 u126 126),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1470,(R (R Z2641 u113 113) u123 123),Z3663⟩,⟨Z758,(R (R Z1654 u92 92) u94 94),Z2811,Z3875⟩,⟨(R (R Z1018 u82 82) u92 92),(R u101 Z1940 101),(R u44 Z3062 44),(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z285,(R Z4097 u124 124),Z285,Z285⟩,Z1219,Z2392,Z3503⟩,⟨Z540,Z1556,Z2658,Z3746⟩,⟨Z802,Z1730,Z2855,Z3900⟩,⟨Z1067,Z2049,(R Z3233 u64 64),Z3983⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4126 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1254 57),(R u44 Z2436 44),Z3547⟩,⟨Z628,Z1581,(R u37 Z2706 37),Z3794⟩,⟨(R Z885 u26 26),(R Z1865 u108 108),Z2886,Z3931⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z2142 u10 10) u58 58),(R (R Z3312 u124 124) u126 126),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1128 u82 82) u94 94),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3319⟩,⟨⟨Z334,(R Z4133 u106 106),Z334,Z334⟩,Z1360,Z2465,Z3575⟩,⟨(R Z647 u69 69),Z1586,(R u101 Z2729 101),Z3806⟩,⟨Z922,(R u37 Z1873 37),Z2897,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4059 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1171 71),(R u44 Z2239 44),Z3380⟩,⟨⟨Z386,Z4152,Z386,Z386⟩,Z1401,(R Z2562 u58 58),Z3617⟩,⟨(R u7 Z723 7),Z1608,Z2771,Z3854⟩,⟨Z968,(R u37 Z1909 37),(R (R u57 Z2929 57) u58 58),(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z161,(R Z4085 u106 106),Z161,Z161⟩,Z1200,Z2341,Z3441⟩,⟨Z499,(R (R Z1497 u94 94) u125 125),(R (R Z2646 u113 113) u123 123),Z3677⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),Z2824,Z3880⟩,⟨Z1028,(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57),(R (R Z3971 u14 14) u106 106)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4102,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1224,Z2409,Z3510⟩,⟨(R u44 Z553 44),Z1562,Z2667,Z3763⟩,⟨(R u1 Z817 1),Z1765,Z2863,Z3910⟩,⟨Z1077,Z2054,Z3257,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),Z3325⟩,⟨⟨(R u7 Z340 7),(R (R Z4137 u106 106) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1365,(R Z2483 u108 108),Z3591⟩,⟨(R u74 Z685 74),Z1591,Z2753,Z3823⟩,⟨Z938,(R u37 (R Z1888 u5 5) 37),Z2907,Z3941⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4066,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1183,Z2276,Z3386⟩,⟨⟨(R Z410 u10 10),(R (R Z4156 u114 114) u126 126),(R Z410 u10 10),(R Z410 u10 10)⟩,Z1411,(R Z2567 u58 58),Z3633⟩,⟨(R u71 Z739 71),(R Z1628 u64 64),Z2783,Z3861⟩,⟨Z981,Z1931,(R u57 Z3003 57),(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z184,Z4089,Z184,Z184⟩,Z1205,(R Z2354 u14 14),Z3469⟩,⟨Z522,Z1509,Z2650,Z3692⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),Z2832,Z3884⟩,⟨(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),(R (R Z3180 u58 58) u64 64),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4108 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1228,Z2418,Z3522⟩,⟨(R Z567 u10 10),Z1566,Z2680,Z3780⟩,⟨Z865,Z1813,Z2875,Z3924⟩,⟨Z1091,Z2060,(R Z3262 u123 123),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4044 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),(R u44 Z2227 44),Z3339⟩,⟨⟨(R u7 Z344 7),Z4142,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1388 u89 89) u92 92),(R Z2487 u108 108),Z3602⟩,⟨Z705,Z1597,Z2760,Z3827⟩,⟨Z945,(R u101 Z1895 101),Z2911,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2299,Z3403⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4160 u126 126),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1447,Z2618,Z3645⟩,⟨(R u71 Z748 71),(R Z1632 u64 64),Z2806,Z3868⟩,⟨Z996,(R u101 Z1936 101),(R u57 Z3013 57),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z189,Z4093,Z189,Z189⟩,Z1213,Z2382,Z3495⟩,⟨Z529,Z1553,Z2655,Z3739⟩,⟨Z799,Z1726,Z2839,(R Z3897 u14 14)⟩,⟨Z1056,Z2031,Z3211,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4118,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1250 57),Z2430,Z3531⟩,⟨Z599,Z1572,(R (R Z2697 u114 114) u124 124),Z3787⟩,⟨Z877,(R u44 Z1820 44),(R Z2883 u64 64),(R Z3928 u114 114)⟩,⟨Z1101,(R u44 Z2118 44),Z3300,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),(R u44 Z2235 44),Z3353⟩,⟨⟨(R u71 Z366 71),(R Z4147 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1392 u92 92) u123 123),(R u57 Z2499 57),Z3613⟩,⟨(R u7 Z714 7),Z1604,Z2766,Z3833⟩,⟨Z958,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4076 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,(R (R Z2325 u105 105) u125 125),Z3427⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4164,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1471,(R (R Z2642 u113 113) u123 123),Z3665⟩,⟨Z764,(R (R Z1655 u92 92) u94 94),Z2813,Z3876⟩,⟨(R (R Z1020 u82 82) u92 92),Z1957,(R (R Z3074 u58 58) u64 64),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z287,(R Z4098 u124 124),Z287,Z287⟩,Z1220,Z2394,Z3505⟩,⟨Z541,Z1557,Z2660,Z3752⟩,⟨Z803,Z1732,Z2856,Z3902⟩,⟨(R Z1072 u69 69),Z2050,(R Z3234 u64 64),Z3984⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4127 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1341,(R u44 Z2448 44),Z3548⟩,⟨Z629,Z1582,(R u37 Z2710 37),Z3800⟩,⟨(R Z889 u26 26),(R Z1866 u108 108),Z2887,Z3932⟩,⟨(R (R Z1124 u82 82) u94 94),Z2170,(R (R Z3313 u124 124) u126 126),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4014 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R (R Z2218 u105 105) u108 108),Z3321⟩,⟨⟨(R u7 Z335 7),(R (R Z4134 u106 106) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1362,Z2470,Z3577⟩,⟨(R Z651 u69 69),Z1588,(R u101 Z2736 101),Z3816⟩,⟨Z924,(R u37 Z1879 37),Z2898,Z3938⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4060,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u71 Z1172 71),(R u44 Z2240 44),Z3382⟩,⟨⟨Z387,(R Z4153 u114 114),Z387,Z387⟩,Z1402,(R Z2563 u58 58),Z3619⟩,⟨(R u7 Z725 7),Z1611,Z2772,Z3858⟩,⟨Z970,(R u37 Z1910 37),(R u57 Z3000 57),Z3955⟩⟩,⟨⟨⟨Z163,(R Z4086 u106 106),Z163,Z163⟩,Z1201,Z2343,Z3445⟩,⟨Z503,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2647,Z3689⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),Z2829,Z3881⟩,⟨Z1032,(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4105 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1225,Z2411,Z3512⟩,⟨(R u44 Z555 44),Z1563,Z2672,Z3775⟩,⟨(R u1 Z823 1),Z1773,Z2866,Z3916⟩,⟨Z1080,Z2055,(R (R Z3258 u123 123) u125 125),(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1139 7),(R u44 Z2224 44),Z3327⟩,⟨⟨(R u7 Z341 7),(R (R Z4138 u106 106) u126 126),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1366,(R Z2484 u108 108),Z3593⟩,⟨(R u74 Z689 74),Z1592,Z2754,Z3824⟩,⟨Z940,(R u101 Z1889 101),Z2908,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1184,(R u37 Z2278 37),Z3388⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4157 u114 114),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1412,Z2594,Z3635⟩,⟨(R u71 Z742 71),(R Z1629 u64 64),Z2795,Z3862⟩,⟨Z992,(R u101 Z1932 101),(R u57 Z3010 57),Z3959⟩⟩,⟨⟨⟨Z185,Z4090,Z185,Z185⟩,Z1209,Z2359,Z3472⟩,⟨Z523,Z1515,Z2651,Z3696⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),Z2833,Z3886⟩,⟨Z1050,Z2011,(R (R Z3181 u58 58) u64 64),(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4111 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1231,Z2420,Z3524⟩,⟨(R u74 Z574 74),Z1568,Z2683,Z3783⟩,⟨Z868,Z1814,(R Z2880 u64 64),Z3925⟩,⟨Z1094,(R u57 Z2067 57),(R (R Z3263 u123 123) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4046,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1148 7),(R u44 Z2229 44),Z3341⟩,⟨⟨(R u71 Z361 71),Z4143,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z2490 57),Z3604⟩,⟨(R u7 Z707 7),Z1598,Z2762,Z3828⟩,⟨Z947,(R u101 Z1896 101),(R u57 Z2919 57),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4073 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,(R u101 Z2304 101),Z3422⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4161,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1449,Z2619,Z3651⟩,⟨(R u71 Z749 71),Z1641,Z2808,Z3873⟩,⟨Z1002,(R u101 Z1937 101),(R u57 Z3014 57),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z266,Z4094,Z266,Z266⟩,Z1215,Z2385,Z3500⟩,⟨Z535,Z1554,Z2656,Z3742⟩,⟨Z800,Z1728,Z2841,(R Z3898 u14 14)⟩,⟨Z1058,Z2033,Z3225,Z3980⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4120 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1251 57),Z2434,Z3534⟩,⟨Z611,Z1579,Z2700,Z3789⟩,⟨Z880,Z1825,(R Z2884 u64 64),Z3929⟩,⟨Z1102,(R u44 Z2119 44),Z3310,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),(R u44 Z2236 44),Z3359⟩,⟨⟨(R u71 Z368 71),Z4148,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1393 u89 89) u123 123),(R u57 Z2503 57),Z3614⟩,⟨(R u7 Z716 7),Z1605,Z2767,Z3835⟩,⟨Z961,(R u37 Z1906 37),(R u57 Z2924 57),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4077 u126 126),Z141,Z141⟩,Z1197,Z2329,Z3432⟩,⟨⟨(R (R u74 Z488 74) u106 106),(R (R Z4165 u124 124) u126 126),(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,Z1473,(R Z2643 u113 113),Z3666⟩,⟨Z775,(R Z1656 u94 94),Z2815,Z3877⟩,⟨(R Z1021 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z3106 57),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z288,(R Z4099 u126 126),Z288,Z288⟩,Z1221,Z2401,Z3506⟩,⟨Z545,Z1558,Z2661,Z3754⟩,⟨Z804,Z1734,Z2858,Z3905⟩,⟨(R Z1073 u69 69),Z2051,(R Z3235 u64 64),Z3986⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4128 u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1353,Z2450,Z3550⟩,⟨Z631,Z1583,(R u37 Z2712 37),Z3801⟩,⟨Z917,(R Z1868 u108 108),Z2888,(R Z3933 u124 124)⟩,⟨(R Z1125 u82 82),(R u44 Z2179 44),(R (R Z3316 u124 124) u126 126),(R Z4008 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2276674 ok2276674)
