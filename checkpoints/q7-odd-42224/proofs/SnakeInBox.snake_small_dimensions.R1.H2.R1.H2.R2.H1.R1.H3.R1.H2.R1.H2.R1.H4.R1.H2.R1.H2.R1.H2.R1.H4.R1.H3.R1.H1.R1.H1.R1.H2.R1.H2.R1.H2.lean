import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 131954281152576) (lf 141841429446662) (lf 141841429446662)) (lf 132503030833297) (lf 16846151899) (lf 2089087)) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (lf 9224227824150619963546) (lf 9003074085041039229092) (lf 3424565)) (node (lf 8338730055520019054755) (lf 811075) (lf 68726792233005) (lf 3416479)) (node (lf 8560118009301034107016) (lf 15906480269) (lf 2007267) (lf 11274936360))) (node (node (node (lf 13221798021) (lf 16107044931) (lf 13221798021) (lf 13221798021)) (lf 12550824099) (lf 53332690034775) (lf 8523849793)) (node (lf 7896026205551422750854) (lf 8389107757) (lf 9076870067985174806694) (lf 3342661)) (node (lf 125905692565637) (lf 125907840311429) (lf 139104127393965) (lf 12885426183)) (node (lf 59926403964965) (lf 123709085556881) (lf 16443547861) (lf 11543371820))) (node (node (node (lf 110512261111941) (lf 1736911) (lf 110512261111941) (lf 110512261111941)) (lf 7010591510958326464662) (lf 9371950412022486253726) (lf 3227907)) (node (lf 4228112407) (lf 106115691405495) (lf 7584161833) (lf 3375461)) (node (lf 127004935774371) (lf 114912455614661) (lf 140203773452463) (lf 15301927012)) (node (lf 3154468903) (lf 14832804051) (lf 16577781943) (lf 13893025846))) (node (node (node (lf 1695903) (lf 15302557796) (lf 1695903) (lf 1695903)) (lf 106115288719529) (lf 15504023779) (lf 3293455)) (node (lf 123705863905425) (lf 1581121) (lf 7449976939) (lf 3375473)) (node (lf 128104447402149) (lf 1794243) (lf 1085498367919587504) (lf 1245263)) (node (lf 26941189365801) (lf 14430150809) (lf 17114816699) (lf 123157785346106)))) (node (node (node (node (lf 1597573) (lf 647235) (lf 1597573) (lf 1597573)) (lf 132504104607889) (lf 9224371956933029675162) (lf 140204578824415)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 4362575931) (lf 9003074085041038983332) (lf 3408183)) (node (lf 6778298403) (lf 1859779) (lf 139104127639781) (lf 3383707)) (node (lf 58827831877675) (lf 909391) (lf 2023651) (lf 123156577386536))) (node (node (node (lf 319495) (lf 17046683715) (lf 319495) (lf 319495)) (lf 1387141674337452068) (lf 69825498701855) (lf 8523751521)) (node (lf 10805780617) (lf 139101174472891) (lf 57731273498697) (lf 3490121)) (node (lf 1026915284114751620) (lf 8412670172895966150788) (lf 1957999) (lf 13422878792)) (node (lf 130304007577771) (lf 132505178546321) (lf 974951) (lf 123156845821996))) (node (node (node (lf 7379382255801213173892) (lf 15034081376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 9076653869361651826838) (lf 123710025212065) (lf 3326211)) (node (lf 12819112095) (lf 106115691372719) (lf 128108608659625) (lf 3506533)) (node (lf 127005875298467) (lf 15638012041) (lf 1974385) (lf 16912449543)) (node (lf 11879702699) (lf 16443482325) (lf 8389615723) (lf 125356540198966))) (node (node (node (lf 2214731785) (lf 17047388286) (lf 2214731785) (lf 2214731785)) (lf 101717040758936) (lf 15504007331) (lf 3178789)) (node (lf 1008894837821472912) (lf 106115691421857) (lf 16846266603) (lf 3506547)) (node (lf 128105521160359) (lf 1679437) (lf 1085497268139327664) (lf 15033630816)) (node (lf 91882494649641645491191824) (lf 15101239449) (lf 14020088513050138345532) (lf 138550948364346)))) (node (node (node (node (lf 1597587) (lf 1736899) (lf 1597587) (lf 1597587)) (lf 450611) (lf 139103053766869) (lf 140203773386943)) (node (node (lf 87421443301523) (lf 139654083887216) (lf 87421443301523) (lf 87421443301523)) (lf 4094124077) (lf 108203214755541699262988326) (lf 3391803)) (node (lf 6778363941) (lf 1459221259950268482) (lf 132507057823949) (lf 1245319)) (node (lf 102815948431523) (lf 1958095) (lf 2056403) (lf 138549740404776))) (node (node (node (lf 1368199) (lf 14228717640) (lf 1368199) (lf 1368199)) (lf 93694038668630720082395158) (lf 123710025195679) (lf 925793)) (node (lf 6107389979) (lf 138551150198956) (lf 7047274569) (lf 3178833)) (node (lf 56627600613411) (lf 7896134315035445444742) (lf 132507192090855) (lf 1695879)) (node (lf 130304812884109) (lf 1728595) (lf 8523800631) (lf 138550008840236))) (node (node (node (lf 112161729912964) (lf 16107044943) (lf 112161729912964) (lf 112161729912964)) (lf 3825655849) (lf 15101305041) (lf 3547567)) (node (lf 14966579355) (lf 140200686117023) (lf 132506789388489) (lf 3424615)) (node (lf 8486322024707295297670) (lf 876621) (lf 132507192107241) (lf 11275534376)) (node (lf 11745452199) (lf 12618104422856248672278) (lf 8255266875) (lf 139650191573046))) (node (node (node (lf 14026940557) (lf 131955757547606) (lf 14026940557) (lf 14026940557)) (lf 94905178124558541550665754) (lf 13134568226422340206628) (lf 3457321)) (node (lf 11208532131) (lf 869299194305118384) (lf 9224444023324234498218) (lf 3424633)) (node (lf 128104447385737) (lf 14832771277) (lf 1007699) (lf 16912679036)) (node (lf 106114751783081) (lf 117661972889752) (lf 139104664527037) (lf 109964048269376)))) (node (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 3959840803) (lf 139103053717709) (lf 1148555359906676926)) (node (lf 100615985488019) (lf 532541) (lf 9076870068535266394278) (lf 3277119)) (node (lf 125905692565667) (lf 117111478853765) (lf 132507057627309) (lf 11543830572)) (node (lf 1053937981860438178) (lf 53331750363153) (lf 1728691) (lf 105564659515436))) (node (node (node (lf 1188972292932182022) (lf 131954818023496) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 93696104730989123407757334) (lf 140202699612319) (lf 14167666970339222224960)) (node (lf 221197) (lf 34638576148511) (lf 62129454227497) (lf 3211615)) (node (lf 56628540203047) (lf 40136939708425) (lf 132507192058031) (lf 14362402902)) (node (lf 8707709976289488486540) (lf 14295916691) (lf 17114783975) (lf 12214362166))) (node (node (node (lf 1695889) (lf 17046683727) (lf 1695889) (lf 1695889)) (lf 4362543145) (lf 6913040483) (lf 3162383)) (node (lf 106113677910169) (lf 140200551866527) (lf 1080992019110461640) (lf 3244399)) (node (lf 89464347826474012186542088) (lf 1794253) (lf 132507191877809) (lf 12886147136)) (node (lf 16040452263) (lf 14967038103) (lf 16980599003) (lf 12482895930))) (node (node (node (lf 11879587985) (lf 126458870415456) (lf 11879587985) (lf 11879587985)) (lf 105016045559963) (lf 130307766132933) (lf 3522861)) (node (lf 12013854883) (lf 869298094524989600) (lf 68726792478765) (lf 3539321)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 679987) (lf 102265856147496)) (node (lf 97318390276241) (lf 14967087323) (lf 1139548161054572732) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 106114751733905) (lf 14967070875) (lf 8523735135)) (node (node (lf 12013756563) (lf 131956697071716) (lf 12013756563) (lf 12013756563)) (lf 9224218816401005428890) (lf 8707908163813707907236) (lf 3473717)) (node (lf 1351717) (lf 1614019) (lf 132507057873125) (lf 3441021)) (node (lf 1400875) (lf 663631) (lf 2007251) (lf 13892911144))) (node (node (node (lf 882795696314450053) (lf 16107724912) (lf 882795696314450053) (lf 882795696314450053)) (lf 12550824083) (lf 69825498701915) (lf 1040497)) (node (lf 88520954929289) (lf 1024061) (lf 1908841) (lf 3375433)) (node (lf 774711505958748292) (lf 125908377182341) (lf 8855504637150434525356) (lf 12886007872)) (node (lf 90673421238059478307651620) (lf 132505178579089) (lf 138554908639444) (lf 13892943916))) (node (node (node (lf 92919001391241) (lf 14362001487) (lf 92919001391241) (lf 92919001391241)) (lf 9076653869361651925158) (lf 1843297) (lf 3252619)) (node (lf 6375596055) (lf 106115691405487) (lf 7047028777) (lf 3391845)) (node (lf 100617059377319) (lf 13490512069) (lf 8855513644349823500462) (lf 15436144742)) (node (lf 7449468971) (lf 14295916741) (lf 16577650871) (lf 14228570166))) (node (node (node (lf 1695919) (lf 15436775526) (lf 1695919) (lf 1695919)) (lf 106115288719513) (lf 15772459235) (lf 3326223)) (node (lf 123708011454617) (lf 96716463925156082222497824) (lf 7449960547) (lf 3482023)) (node (lf 101716705222823) (lf 1925315) (lf 8892402629997261095088) (lf 1695896)) (node (lf 35737416605737) (lf 15101255833) (lf 16846250171) (lf 125356808634426)))) (node (node (node (node (lf 1204359) (lf 1695811) (lf 1204359) (lf 1204359)) (lf 7084346957107568115856) (lf 1810525) (lf 140204578824383)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 4094124077) (lf 1892455) (lf 3473719)) (node (lf 3020234789) (lf 1613893) (lf 130307900350637) (lf 3441023)) (node (lf 10994736874783114616866) (lf 1712335) (lf 2023635) (lf 125355600674856))) (node (node (node (lf 581639) (lf 17047249022) (lf 581639) (lf 581639)) (lf 1499191) (lf 105785658228184424664121374) (lf 1024113)) (node (lf 828750302635278472) (lf 139100906021037) (lf 57731273498665) (lf 3195211)) (node (lf 1026915284316102788) (lf 1630279) (lf 62129856929895) (lf 647175)) (node (lf 103915460059301) (lf 132506252353681) (lf 974935) (lf 125355869110316))) (node (node (node (lf 3020038157) (lf 15301640271) (lf 3020038157) (lf 3020038157)) (lf 9076653868811560468630) (lf 15101321425) (lf 3350935)) (node (lf 14966595743) (lf 106115691372703) (lf 132506789404873) (lf 3539301)) (node (lf 127005875364007) (lf 8560226109437932765320) (lf 7584211025) (lf 16912539772)) (node (lf 11879702695) (lf 1098999269653364932) (lf 8389615707) (lf 126456051843126))) (node (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 1531963) (lf 15772442787) (lf 3211559)) (node (lf 1335331) (lf 106115557171361) (lf 15906726059) (lf 3252619)) (node (lf 97318121808009) (lf 5436448837) (lf 974947) (lf 15302066276)) (node (lf 97318524526761) (lf 14295834777) (lf 139105067180253) (lf 139650460008506)))) (node (node (node (node (lf 1597603) (lf 14362001475) (lf 1597603) (lf 1597603)) (lf 483379) (lf 123709890928845) (lf 1148555360443678942)) (node (node (lf 100615582834835) (lf 139654889193596) (lf 100615582834835) (lf 100615582834835)) (lf 68723570860077) (lf 108203214782563847118569510) (lf 3440955)) (node (lf 10773348923201055662114) (lf 117111747322053) (lf 132507057823917) (lf 11274616839)) (node (lf 129204227498147) (lf 1712209) (lf 2056371) (lf 139649252048936))) (node (node (node (lf 1630343) (lf 123158724870216) (lf 1630343) (lf 1630343)) (lf 93696104730989123407855654) (lf 140202833862871) (lf 925761)) (node (lf 102815008776339) (lf 1564735) (lf 7047274537) (lf 3359063)) (node (lf 56628003282983) (lf 8486430125394151096454) (lf 140203907735787) (lf 1736711)) (node (lf 6936768500368374268044) (lf 6107619411) (lf 7986798679) (lf 139649520484396))) (node (node (node (lf 9961593105864873607174) (lf 16107823216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 466999) (lf 15101206689) (lf 3383707)) (node (lf 12819095703) (lf 105015911309487) (lf 132506789388457) (lf 3457383)) (node (lf 1384489) (lf 12175328519692063703106) (lf 132507192107217) (lf 11543969836)) (node (lf 12819226795) (lf 12618104419007622332438) (lf 8255135803) (lf 105565599039546))) (node (node (node (lf 10805715081) (lf 138552827412566) (lf 10805715081) (lf 10805715081)) (lf 94905178124558541550600218) (lf 13134550210374361710628) (lf 3522857)) (node (lf 11476967587) (lf 869299194305118368) (lf 1941613) (lf 3449251)) (node (lf 128104984289417) (lf 15906513101) (lf 1007667) (lf 17046896766)) (node (lf 132503030849705) (lf 123159665246360) (lf 139104127525053) (lf 12885549120)))) (node (node (node (node (lf 13221568645) (lf 15301640259) (lf 13221568645) (lf 13221568645)) (lf 12550856883) (lf 1008927827197329612) (lf 1148553160883421374)) (node (lf 118209782145171) (lf 8389140541) (lf 8781695141208057757862) (lf 3522881)) (node (lf 95119098552453) (lf 125907571875973) (lf 139104127590605) (lf 12214255623)) (node (lf 1053944579064430763) (lf 101553901350691461298487312) (lf 9224480056518695862450) (lf 11543273516))) (node (node (node (lf 1188989885118226438) (lf 138551887888456) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 105015642841239) (lf 140202699579551) (lf 3162371)) (node (lf 761883) (lf 69823216705591) (lf 7047258185) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 12101532530700077023300) (lf 140203907735727) (lf 15033171975)) (node (lf 8707709976289488437388) (lf 14698602707) (lf 17114783959) (lf 13087719478))) (node (node (node (lf 1302663) (lf 17047347326) (lf 1302663) (lf 1302663)) (lf 532537) (lf 7181475939) (lf 3211535)) (node (lf 123705863954585) (lf 140200551833775) (lf 1049465172316979368) (lf 3285391)) (node (lf 89464347826477860678565896) (lf 1925325) (lf 132507057856721) (lf 1245251)) (node (lf 16040583343) (lf 122609976631495) (lf 16980598971) (lf 13893058618))) (node (node (node (lf 14027071633) (lf 131956428636256) (lf 14027071633) (lf 14027071633)) (lf 7010609527555859234970) (lf 130307766132901) (lf 3309873)) (node (lf 15235080355) (lf 1597507) (lf 62129722662957) (lf 3187075)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 13651140118577370775602) (lf 105564391079976)) (node (lf 132503030833321) (lf 14832853203) (lf 1139548160517701820) (lf 123158187999296))))) (node (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 132504104607913) (lf 14698569883) (lf 8523735103)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 9224227823600260169882) (lf 9003056068993060733092) (lf 3522869)) (node (lf 2751766563) (lf 1630403) (lf 139104396091627) (lf 3473789)) (node (lf 32438747504683) (lf 647239) (lf 2007219) (lf 14228455464))) (node (node (node (lf 73735) (lf 16912449603) (lf 73735) (lf 73735)) (lf 837769598262853778) (lf 53332690034719) (lf 1040481)) (node (lf 10805780631) (lf 8389107757) (lf 62129454243941) (lf 3408201)) (node (lf 1026915284316102818) (lf 7822338331541218279556) (lf 9298240007368015970476) (lf 1105987)) (node (lf 90673421238057828838834188) (lf 132506252353737) (lf 2023543) (lf 14228488236))) (node (node (node (lf 110512261177481) (lf 14362992726) (lf 110512261177481) (lf 110512261177481)) (lf 9076653869361651925142) (lf 15101321437) (lf 3260675)) (node (lf 10805829787) (lf 106115691405471) (lf 132506789404901) (lf 3424613)) (node (lf 127005338443943) (lf 15638012103) (lf 9372026984762365821102) (lf 16107044871)) (node (lf 7449468967) (lf 121510330785989) (lf 206716105719864) (lf 117659958689846))) (node (node (node (lf 927837191354318982) (lf 16107864176) (lf 927837191354318982) (lf 927837191354318982)) (lf 101717107875993) (lf 15369789603) (lf 3211543)) (node (lf 123708011454609) (lf 106115691421881) (lf 7449960491) (lf 3359091)) (node (lf 97318121824393) (lf 1925339) (lf 1085498367919390896) (lf 1736856)) (node (lf 26941055115281) (lf 14430052505) (lf 16846119099) (lf 126456320278586)))) (node (node (node (node (lf 1335431) (lf 1597519) (lf 1335431) (lf 1335431)) (lf 8855234388183685070992) (lf 123709890978005) (lf 140204578693311)) (node (node (lf 1252030385236402182) (lf 139653412798566) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 499771) (lf 108203214782563847118798918) (lf 3522871)) (node (lf 55528357437477) (lf 55530505183301) (lf 139104127639725) (lf 3342721)) (node (lf 102816082665643) (lf 1695943) (lf 2023603) (lf 126455112319016))) (node (node (node (lf 1122439) (lf 13422420040) (lf 1122439) (lf 1122439)) (lf 30239992635415) (lf 123710025195735) (lf 1024097)) (node (lf 1269787) (lf 139101174472877) (lf 7584161895) (lf 3244363)) (node (lf 1368103) (lf 56630687899719) (lf 110620845065368920025317422) (lf 1695751)) (node (lf 130304812884139) (lf 8855446076609906966728) (lf 974903) (lf 126455380754476))) (node (node (node (lf 112711552868493) (lf 15302516836) (lf 112711552868493) (lf 112711552868493)) (lf 1515577) (lf 15101321377) (lf 3449251)) (node (lf 10671579287) (lf 140200686117047) (lf 132506789404841) (lf 3359079)) (node (lf 6715398561535624495238) (lf 647245) (lf 7584194609) (lf 17046683655)) (node (lf 12819243183) (lf 1761367) (lf 8389615675) (lf 131953610063926))) (node (node (node (lf 5435957257) (lf 125358687682646) (lf 5435957257) (lf 5435957257)) (lf 94902964506261946789871642) (lf 1876069) (lf 3227943)) (node (lf 2617548835) (lf 106115557105825) (lf 16846282987) (lf 3375481)) (node (lf 128104984289445) (lf 7315497029) (lf 974899) (lf 15436284006)) (node (lf 106114751783085) (lf 15101141145) (lf 139105067180221) (lf 12885450816)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 417827) (lf 139103322218709) (lf 1148555360443678910)) (node (lf 100615985504407) (lf 8389107771) (lf 128108608413863) (lf 3473723)) (node (lf 95119098552483) (lf 125907840344261) (lf 139104396091597) (lf 11275395112)) (node (lf 129205167038635) (lf 53331750395977) (lf 1859795) (lf 100067101294636))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (lf 93696104730989123407855638) (lf 140202833862815) (lf 794689)) (node (lf 102265185853586) (lf 35738356244535) (lf 57731273269289) (lf 3424599)) (node (lf 56628540153895) (lf 8486466157489704943750) (lf 132507192090799) (lf 1736839)) (node (lf 8707709976289488486564) (lf 14430150867) (lf 7986798647) (lf 102266795671606))) (node (node (node (lf 1302673) (lf 16912449615) (lf 1302673) (lf 1302673)) (lf 4362543159) (lf 1013431976714698912) (lf 3211529)) (node (lf 14966579351) (lf 140200551866551) (lf 128108474212521) (lf 3539303)) (node (lf 22542605918217) (lf 1695949) (lf 132507192107185) (lf 12215058486)) (node (lf 16040452267) (lf 12618104422856248573974) (lf 17114833147) (lf 13087752250))) (node (node (node (lf 11879456905) (lf 139652339056726) (lf 11879456905) (lf 11879456905)) (lf 94905178115550791936065562) (lf 13134568226422339960868) (lf 3309867)) (node (lf 12013838499) (lf 869299194305052832) (lf 68726792478821) (lf 3473785)) (node (lf 128105521160329) (lf 14027432077) (lf 811091) (lf 94569274638376)) (node (lf 132504104607919) (lf 1794139) (lf 1139548161054703836) (lf 13893107776)))) (node (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (lf 12282388643) (lf 1135028616763703500) (lf 9408965512754617893054)) (node (lf 118209782210711) (lf 4362575917) (lf 9076843046387410583718) (lf 3547567)) (node (lf 125905692598437) (lf 125908377247941) (lf 139104127590573) (lf 12214919222)) (node (lf 1053944579064422562) (lf 132505178579145) (lf 16980549861) (lf 13087637548))) (node (node (node (lf 92918464454789) (lf 139651399532616) (lf 92918464454789) (lf 92918464454789)) (lf 105015642742935) (lf 8265145767599913156766) (lf 3195139)) (node (lf 2080595991) (lf 96114251527134608856825886) (lf 7047258153) (lf 3342687)) (node (lf 88859811084653856798556166) (lf 12101532526851584983048) (lf 140203773485287) (lf 15033491552)) (node (lf 4228259887) (lf 14698569875) (lf 17114783927) (lf 109963377180726))) (node (node (node (lf 1433735) (lf 14363033686) (lf 1433735) (lf 1433735)) (lf 466985) (lf 7181492323) (lf 3244303)) (node (lf 123708011454623) (lf 140200551833759) (lf 1080992019110232232) (lf 3309935)) (node (lf 97318121824421) (lf 1794255) (lf 132507057856689) (lf 1597592)) (node (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 17114816747) (lf 14228602938))) (node (node (node (lf 14027202705) (lf 138553498501216) (lf 14027202705) (lf 14027202705)) (lf 9224227824150620029098) (lf 128108474179749) (lf 3375413)) (node (lf 12013887651) (lf 565315) (lf 68726792429613) (lf 3219847)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 2023669) (lf 13087604776)) (node (lf 106114751766673) (lf 16846135515) (lf 9335178535360133824700) (lf 125357211287616))))) (node (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (lf 132503030800529) (lf 16846119067) (lf 115457101795695841518534718)) (node (node (lf 945853788618670227) (lf 139653278580836) (lf 945853788618670227) (lf 945853788618670227)) (lf 1548349) (lf 9003074083391570215076) (lf 3359031)) (node (lf 3020202019) (lf 1728707) (lf 132507057873069) (lf 3359103)) (node (lf 32438613270563) (lf 778319) (lf 2056439) (lf 117659019165736))) (node (node (node (lf 188423) (lf 16913031292) (lf 188423) (lf 188423)) (lf 499749) (lf 53332690001951) (lf 1040449)) (node (lf 10268893321) (lf 106115557187757) (lf 7047274597) (lf 3457353)) (node (lf 1026913085091496068) (lf 8412634141899923931268) (lf 9298226494919463764140) (lf 1597575)) (node (lf 103915728511147) (lf 123709085524113) (lf 1040503) (lf 117659287601196))) (node (node (node (lf 110512261243017) (lf 15033172047) (lf 110512261243017) (lf 110512261243017)) (lf 9076626847213796245654) (lf 123710025212113) (lf 3293443)) (node (lf 10805829783) (lf 140200686117051) (lf 128108608659657) (lf 3457381)) (node (lf 127005875314855) (lf 13490512009) (lf 9372022478413690945710) (lf 16107233392)) (node (lf 7449600047) (lf 14832804037) (lf 2056315) (lf 123157516910646))) (node (node (node (lf 1187857) (lf 16913170556) (lf 1187857) (lf 1187857)) (lf 106115288604825) (lf 15772475619) (lf 3277079)) (node (lf 864779649745617040) (lf 106115691421873) (lf 16040960235) (lf 3473779)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 1085498367650955440) (lf 14362542166)) (node (lf 62125695672361) (lf 15101239497) (lf 2072701) (lf 131953878499386)))) (node (node (node (node (lf 1335443) (lf 1736771) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 139103322218715) (lf 140204310388927)) (node (node (lf 1252047977422446598) (lf 138554572243056) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 8389107771) (lf 108203214782563847118798886) (lf 3359035)) (node (lf 6778331173) (lf 1459208065542299714) (lf 139104396091621) (lf 1245191)) (node (lf 129204361732267) (lf 1827023) (lf 2056419) (lf 131952670539816))) (node (node (node (lf 1237127) (lf 13893173320) (lf 1237127) (lf 1237127)) (lf 34638307581975) (lf 140202833862875) (lf 1024065)) (node (lf 3959676955) (lf 105565801365676) (lf 62129454243913) (lf 3342667)) (node (lf 30239321546787) (lf 127008023060679) (lf 110621361578709332567638062) (lf 1105999)) (node (lf 103915460010125) (lf 8265082710607389065360) (lf 8523800679) (lf 131952938975276))) (node (node (node (lf 112159850864772) (lf 15436734566) (lf 112159850864772) (lf 112159850864772)) (lf 4362543159) (lf 123710025113761) (lf 3482023)) (node (lf 12819095707) (lf 140200686117039) (lf 128108608430249) (lf 3408231)) (node (lf 8486285992611741450374) (lf 745549) (lf 111225344864161882050265136) (lf 17046757502)) (node (lf 16040468655) (lf 12618104422856248672326) (lf 8523833403) (lf 138550679928886))) (node (node (node (lf 10805715085) (lf 126458199326806) (lf 10805715085) (lf 10805715085)) (lf 94905178124558541550665770) (lf 13134568226422340206660) (lf 3408169)) (node (lf 2886000675) (lf 7121298999747529801888) (lf 16040943787) (lf 3408249)) (node (lf 128105521160357) (lf 14027432133) (lf 1007715) (lf 16107372656)) (node (lf 132503030849709) (lf 123159665344712) (lf 139105067049149) (lf 13087801408)))) (node (node (node (node (lf 9463472261) (lf 15033172035) (lf 9463472261) (lf 9463472261)) (lf 3959873587) (lf 139103322218701) (lf 1148555360443547838)) (node (lf 118209782161559) (lf 4362575917) (lf 9076870068535266394310) (lf 3244351)) (node (lf 125905424130211) (lf 125908377215173) (lf 139104396091565) (lf 11543085063)) (node (lf 837765199746654370) (lf 62127843418185) (lf 1859763) (lf 102266124582956))) (node (node (node (lf 40134926016521) (lf 126457259802696) (lf 40134926016521) (lf 40134926016521)) (lf 93696104703966975552176150) (lf 140202699612375) (lf 7584096321)) (node (lf 119857371898002) (lf 34638576148527) (lf 7584161893) (lf 3490135)) (node (lf 56628540137507) (lf 1646665) (lf 140203907735783) (lf 14362001415)) (node (lf 8707655931444491223180) (lf 14698586323) (lf 7986667575) (lf 105565330604086))) (node (node (node (lf 1433745) (lf 16913129596) (lf 1433745) (lf 1433745)) (lf 3825655849) (lf 1859683) (lf 3227913)) (node (lf 14966841503) (lf 140200551866543) (lf 132506789159081) (lf 3211631)) (node (lf 89464347826477860678582308) (lf 1679555) (lf 132507192074417) (lf 12483493946)) (node (lf 12819226791) (lf 14967038151) (lf 16980599019) (lf 109963645616186))) (node (node (node (lf 14026940553) (lf 125359358771296) (lf 14026940553) (lf 14026940553)) (lf 105016045559979) (lf 130307497681093) (lf 3440941)) (node (lf 11476983971) (lf 869299194036617376) (lf 59930565189677) (lf 3506553)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 811059) (lf 100066832859176)) (node (lf 106114751766697) (lf 8255168603) (lf 1139548161054703804) (lf 14228652096)))) (node (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 12282388627) (lf 1826911) (lf 1040509)) (node (lf 7895918115861830975622) (lf 499757) (lf 9076870068535266164902) (lf 3178821)) (node (lf 125905424130181) (lf 117111747289221) (lf 130307497500845) (lf 12483354682)) (node (lf 1417261) (lf 132506252353741) (lf 16980549845) (lf 109962706092076))) (node (node (node (lf 92919001325701) (lf 1736783) (lf 92919001325701) (lf 92919001325701)) (lf 135802505322647) (lf 9371954918371161129118) (lf 3219847)) (node (lf 4228112411) (lf 96114251527134608588390430) (lf 7584161865) (lf 3514795)) (node (lf 100616656707747) (lf 12101532530700077023240) (lf 140203773485231) (lf 15301640199)) (node (lf 7449485359) (lf 8043744303020015894674) (lf 16577781975) (lf 12214460470))) (node (node (node (lf 1433759) (lf 15034122336) (lf 1433759) (lf 1433759)) (lf 4362543145) (lf 6913024035) (lf 3260687)) (node (lf 106113677861009) (lf 7084410014100092207262) (lf 1925227) (lf 3342703)) (node (lf 92919941079177) (lf 1925327) (lf 1085498367919587536) (lf 13423018056)) (node (lf 1450033) (lf 15101255893) (lf 17114816731) (lf 117660227125306))) (node (node (node (lf 7674638256168252833928) (lf 139653010145376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9224227824150620029082) (lf 9003074085041039229124) (lf 3391797)) (node (lf 15235113123) (lf 581699) (lf 59930162339885) (lf 3391869)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 2056437) (lf 109962437656616)) (node (lf 132504104607917) (lf 14967070931) (lf 1139544861982818492) (lf 126456722931776))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80c47549cb8b7a186430b83910b2613b412181470a85272616d82dd00c9271e35986ec8c37010c03f46198c36161c30c49c58afa184a244c3910716159a241c4890b02120a4b3c4d108fd01060208966938711844d64899840a0bda3eac5e10faa22624e0c4ef033126fe2be8581028a14e424c49bd840e26ee022817e88430ecc21083ce861f0c3c4dcc69f136f1bec31d8000936b15d41e749b38c2e0acc11949b184a61eda4d7c04702fd195e3758656935b16e429b8496935316e4234859a934f161c2be89a18a2a17d247ac26111e91abe0fb82f086a71abc1a9498f88b212ac4b7898f08e1267e1088236930f18d44024985882210221ccc399067d24a62c382428d8f15cc2bb85e90d8e11c2471c45d08be228244ec21112d119c644e867091630cb4248470583fa07b403246c78e0a1b1a329c5d50ca61dca366c36f0ad1194e2ea885b0bae20ac43488b1125216442bf89ad0baa15fc415885b125221a44d4880511c61ecc4d3883d0bae22c41f4887f1342176c3f5828d042604444d7825d130e1e4c43a85ab133e0c2c1bc836f130a1b0432986cd0c62224410285650ad214a4266888d065a116424648e38a42238a4d7c67f0b560f8443a49ab8baa216c2eb882b10d222c449485910afe26aa4d6c88713570c741e549a98baa21a431a83e910fd269e2ea83eb10d1269612e85c493470acc17b498588ea23ec27d888d112213344c2467f8cfe17124d0c5d510d220ac42d89290976268418e888693431754415885b1252163c2bf84a3097e12ec44888870a2a11fa4cfc5910afe0f2a4cec217056a1be432889729207240c338464f8c9e19c24cdc147048526661bd8486932f131424049958136091a4c9c5ad0fa11ab63568352932318cc448498f91d219ba4c6c0970489262e2648480931312c42e249878baa216c3a7882b0bb2164c2c88587049a0974129825b0f261f443b98805012e091c122814705960f8c1f2843f06660f724c2c2050ad1260e05181769303135c2b4497f827e090a4bec31d090d1a060e880f703390c6e18d84848c9b1a04341864d0c9e1c0c363897b8bd215bc23849798516084c465497792be047c0be8481090a0de400d832492eb025c12349738b6a04d411949718b5a229a4b7c4ab026a055a4b6c135096a0562493c9270bee0ddc494467f8cfe08a24b5c41112c51ace38486b28257086c160827e824b0494003812a92d30a84114469981be080c13382f68cbf197c36d869892cf047c0be496580f201924b1c3b7079525862308317098e12124afc5a1023e0c8c242495d8b3a1754230853d0a12126430a84f1090205040a282c7023a065a4adc53312b314142af49578a62119c24b4955812a01920f9c1f300c9254e281895188c611fa4a7c537028e12624a6c2cd0c2924162ea8904929708240fa806492930ea4032494780f2073c032494584260a24114494388b211c209bc137046518f637e863c92830cd42678330924f17ec2fc85050a2a249a036c33d00da0cea49fc5cf04dd24f645b8228927716c415d82348bff038c17c45fb8bf615fc2ff493983ae05fa49bc31708fd1aae3558352926b16f4122493385ae0b6403249318ffa143c40042c5886616ec30b42c385860b1248cc0c504fe0a0c0648918925f15f42fc492d85aa0912495c14305a60902494c5d7124f17641b349258c6a18cc43d4923859e0b44032492182fe03c40c0491f8582091248ec14300c9246e14b829b0f6124660e9806491c70ab4471491788c211fa48ac51d0901244e2878480922307ec28b8568921f16f416e8244921b0de41bb85f49217051c0be49098a760192483c5d50be9241629b86149207193c37a49018bc20a1247fc58704fd1c16371870491fb168418b848491f71164253847291f30b342de861491ef06cc0da8381009d0b16162806491eb050c477c8ef059223ce2c6824891e30734064806491df0b2412048ed83e2050c0bf489d8c9e1a0a361c89d0d8523ae0f8806491d31c0436148e7830205fc078812891cb145c2fb48e38bee17fc2eb88b091c323840fb81fb100123863cc82050f5d204637785c48de7167428e85f68d8b204400a46778cee1bcc36248df8faa1c7c00a48dd840a159a46dc0d1016d196e02983530cb61bf435548d98486091c069809e91af16541e184848da317542fb468d8de61b42328c6510d191c1e38487068de31bcc37848d588c2132424c48d38d0e1bb235ac6f30d6923460678408919f04d424746858ca21a12452c2cd11491b96372857a919b081406c82f68cc716d42478577046d192e029864b0cc5232e085822891930a84463c1110451231607b8150914b099c168820500ca010c45248c38a261202460c207008605fa45fc211046522f60878228917706ec0dc80f303391bfe38086fe91731b04343c7090d99190e38486868c8300043218640916f1a0c45ac6e30d8d22ce1dd83dc8d37194434d48b1882210641b348af859a0b5415748ad80aa015c16f48ab882a17d2454c26701be010c05548a784a61712452c17f030203c40a848a38756081c2b348a186a61abc324c0010c96192244fc6ff113b1c04377467f8dde04e6380867e826f04e409b889b80a6196c31fc63f0c7a000244cc5dd0bbe0d9a44bc4cd028e05fa1b1c36300290f461e885790469225638e82550e45) (q (ReplayFast.packedGroup 6 0x13dc22d4a63843a087c1814a61821a079c27d898e93df08041d189ee94bf14fc30a4a5d83b2053215cc2b9056e191a52dc5110a06196a52cc58308fd116e22d8a2894af15d42484a558a6617743094a53899629462e0846902921262527c1050c7d29360c784f08cf7085c4b941e98cf607a249ac2cd1269292e1dd859a94931194243470190ae004c00480110e011df6420877c92bb17642eb876300122572523c59d0a1e17d2522c5d70bb21d724a0ca3f1281290e3ae85151001290628b8521002928fe287851b002b214c0098009002200524a0c883109a14540098009128128e628b8a38947b04b42474a3b8f5e143c3d546758cea1e624aec7630bae17644ae4a398a3a220a51bc3070612166a369c7830012004c00886d294630ab45184967862a259a51ac315098e11fa519c5d70a1217f23bec0090ef928c617c82f305961c123aec7f50eb928be250884e93eb042c4fa4a2d8d4e1a0a515c459095611c2352c8e90d4928a60868470944f139c2a146fb8f82004c00480110df52896436810d0f4d288e24b849d03b21512510c1cf0a85287e2da81350956237e22c84908cb7002446f4429855a145c2fd4423884610a432d4a1d8f461ebc28a8985801226124a0c0110dc51d76009801100121baa33ac5f90bb217ec290850d0fea2874009875c89cb1f6c50e8940831713940008675031528762fc85fb0bae17642908008930b004400986be92bb004c00886fc928317e42fd85d70bb2148446fc0130022237a3bec0130ef924ae0c2889a9233015410645b18b6208ca480c877097a1e2247fc53d08ce13c2048c093012202ac495804300c9064616082a704c623fc17781ed0e0a02540c848ff83ee099c17741918436090412285870b8209f40c8814e918b15fc13f48a582721a22415c5a108c6166a413c21b05aa2402411c22304420d8240fc2150c8120761be881986f20f2a40ac21b05aa20362f0827c900f00f403f47ef8b1a23fa059c5a1090d024611183b9012202cc04347bb81560f84050479d8b0a16641e5449f842208d224dc49b0b12127a3bec0110d891d7600886ea8e730b3c45247358992257202dc05b123100563a380148e631cf43ae47018e961c0237ec7110df91bee38e86fa8dd71c8c37546c58e6a1b12374c7390dd11b9e3a186e68dc71d0437146db8e9e1b6a369c7150da51afe38c86be8d771ca435d472f8bb22612392c38d12810d9e39883668d571cbc355430580660c1217dc72505f51c9e01888c4866b0e3419a4331871a0cc2199c38d06650d9e39383668027004c1b3400980120d9a008c01106cd005641180148ebb206400a4701904e005237ec75d00291bee3dd80148dd71fbc00a46e9902a0052373c81f00291b8e40e80148db720ac00a46d38efa005235fc79d00291aee40380148d57203400a436186c20052182c30500290bee17d8014860f0c1c00a435786ae0052181c30300290c26184801480a71aec02940018d760002322c6db0c8919b6375866c8d3b1bf435546598df61962339c69d0ce519e634e86788d231c0434846b78d7e1ada354c6bf0d511a9e37186d28cc31b8c353457b8dce15ea32ec6e90af5014e33080528cb3196402946478cba014a000c647000119163228000826f16cc09b491d84ca24724bbc00912ed25762dc895c91c70c0447149278606249a48cc0611231282e16e8a0a919b099c46649bd89ae26f24c2c3b71309250e253894292830c144a0493b84b62512495c21b125523b610b893a8a5f0984476413b805204ea046c027011904f6014813c8a5b0e24297442b871214b2188c387085500ee17e8310804b009401d4039804a00e21cdc3830735023e013808e937f13344df4a1585aa28524a3c391128d25862d0896092d7167c4b5432586060c92024c02d00910ebe1c583ae875b0e2c1d6409f805e027a050c02f014123160e888c4829f00c40a745438722150a0a6c031029905460188150887f0e3c21f43bf860e0efa193c303064d15161c8854488830e3c220443d871e10f219ac30506690cc618283308a8f0e442a34333860a0cca4e0c1d51381286e22c848e94330b3417b4a178b7e0cbc24b463d800218f43324a158b7a178430e4a138b1215f424348f1897a130444147098a52123a347c7090d1d01e603c88f08cd3163c24c463b8aee11c2089c001022618ec37d86689423130c2e246e58e121b92507c20103de0192506c5e304f9064e0c98100813b170c04e8244941716f421a890f1413164c30b41b986fa0dfc0dc49cb9396185c0a18a078b26090a502c5930489280e315861f1121280629d856493ff09743a849fd86e20df42b244838a26120a07dc0fb13f703e42cd489f8b8a227c2f449f9858e18624fbc5370ac1197e29e8614857b04b41194281857a197c029427b8502164c13d49938b4e264a4fac10f0f5527ce108897293e316ac2d687c493df14642b249ed84a61d52194c303065127ae15982f493d3132c29b856693cf14cc283856493cb099c17c49e38422094c2d684bd021e19fa4f0c67102ad24761228243012a24724efc25d119527760a1824293b70b2c164806493b3094c12e877693af0e441c787c10f06213c30c82b312e52756363864d0451274e088810b0f15274610888ca939f164430949cd939a130c258878c939b1dfc259883691d7) (ReplayFast.packedGroup 6 0x2abe12987d492a316844a84aa78b7a2b6a534c5bb154d265e230899685370a6c53449138b3a244a51ac4611469259e2888966943b28fc50e405b80aa016a4cac5c3132929062878aae946716745194a3f8a1a290251dc509147d28e651c8a3a91ff177447f49858f46261232dc7db0cb512560188494868f00cc1a3472580661c9219ac03306690cce019833295f7216c0048afa95ff03dc0a74afd8a1a17da527ca4f04512bee42d801300221b6a333c459095211c2066c285019a199a257c4af065a2a2e359868715160f4a57cc5890afa120257bc1470b8229ba57ac20315712bce160821b04850d161a283dc808313540204951862e13544a84a6f899229ba578c5090bed2bbe297814303e22bbc00c817891b32b7446c433180660cc2577c057009214ba04ec9db013a01920beca87009205f2169c21b02860b4c12144a5822213ec25246af855a1aba576c203007a060246fc4a911bd2bae19383ca916312a422c88b095d3091c069824295cf15842b3837300f60eba572c8b909191ade2f082d50c2919761e986b70cb92b4e1ad8ad295c7006c0bb4ae1865a1d9a56fc6150c26035c21e4add805e00c41234adb82860b6c1214ad982f200640bf4ad7823606024bfc21d12fd295e52b83d295ab047c0c04ad386ca106a568c37906512b3e16082f0959b0b3c565c53b0c29129622c84a508e12b261c8838f0c252b1e032892305ee032c30b4abf89ce151a55dc04703012ae60228180924f167428789270bee163c2434ab7885e177c30b4aa188ce14c42504495892a0cca54fc21d0609049e002800f024d2a1e0bc807502f929d615182991005265610f89949497118408f8117060a12721a3c347066123ce09c86ff045215cc2f4424191e609024e7c63112cb188c43f40c5818a25924ccc51d0da125362ef85bb149524261c6838f072216ec4e783dc8fbf0e044cc47d7852209c238fc0130e3d1f5610885ad0cfd1c7e008800906ce089451b46c38ada15dc36185c489cb2adc3e987df15421fa454f87e10c4a194c31887e70fd61c7c3ea87e50b52129c2e286ef09ca1f7238fc2050fb61c7c12682530f6a1d5c16685bd1432253406f890889cb2a843f48ab70fa62a7c3f086310fce167c53a82ad0f2e044455f86250fd6194c09c88e909ca250c3da84f30b7a2a1c4a644e58422094c55087e9156e1f4c11481110f2e1f7415684e48fab2adc3e987df153e1f8431887e7040a18943f58aa10fd2194c3ed871f099a16e43ea853713ee1f5c4a6851709761ed43cb8ab18b5a094c108829f15610926133820303e2276c032809504912a5e1028261028e170444b89bd008e276c17b8249018e03a2484c8cd12112a0e1298a968fab27dc4f4853706e60ea43ea4a6b8b722aea51ec267055a07dc2ff47df8eae1de43ee810f04ba12f455b87d3147a1f9454187eb0fbe1ed455087e9157e278a3efc5b9059a1f7c2c9894d0a6e1f9c3188a6a8fbf098c3ed871f12aa090c12280df025a025c17b87df03be16ac549c1571207240c2e24a8395061f724aac5c112a928f63bc87dd147a1fac541c62514d70fa43f04a3d94d611642d487d7021e097425e8ab70fa628f43f08ab90dda1be437786870ce623a41f188fb0fbe2a4c19687b5091a124413185bd0a5204b41668a07129928f630084590b5229ac3eb810f04ba12f455b87d30c5a17143f486ed0df21bbc32986870ce623a447d8a930fba1ed455f82630b7a28f4107867e94d7097425e8ab70fa61f6c38f83ed0fc218c4312862d0fce1fac3f485d5120a1f942d485c50dde23a43ee859f157e2a0c4f18a6b0f6a2b1629988f89587190c560c6ed0b8924162ea8aa50b7224144a582cf12912afe143829f09ca1e5a361c6c308e12aee2a082cf0c292ade55b87dc921709944854ab7956e0b84317862715761fa4157859f082a194c2fc4abd95421fa255dc62f0c66189c3f487e70fd6175428b88ab8b3e22aa55cc5a90b892ade31a87e0956b16e44824ab3845215dc2394ab1822219fa557c4c5155b1184555c59d08fd1f562dc87d512461852539c59d14e525264f48aa512912aa62ce85f889cb167c2724a09859a16f417982f11412251a4e1c4c513852a9e2198612926f168449b4aa58a6e16e430980d70c292a8e52b83ce891f25cc09a8577091d2a7e54f87dc95431f7431687e1153f0fa43ab4a5b8fb6296a54ec94315371b0c2e24a9991a6124a54bc21104512a560fd85608d731ae418846a588de1a9419d4a938b6a04d44b6833909212a4606a80a08c7718ec1144a09818e032c5044a3d859a2534121852914792a3e3428228941328241224a8d88ca1214240851b06492a06540847e806b00d419f4a8b8aea1232544c4670b352a1e2998a6b0be92a16343848c9507291c2fa87e309e628ae0878a2a950300841924a7f865a123245ec211117929f62ec8a7b882217e253ac7db14ea141428a8a6b14ee196a53cc20305f1139653a84e50a1a29aa53bc5d90bf129d62fb85fb0bae29ae3ed841114d529ce28785f7124e163c23f4a71823204841b14a6f88c21272536c653148d29ae20c865a9227134c4894667816e0a12322c237046619140608667011d29a614a87d283af075c0ec861494cf09643694a6583a203dc0cc41f3840e07ca48fc21b123d255613189db048609140a5895488b7))) (q (ReplayFast.packedGroup 6 0x16b42d5885b109e1f044228619127624242c7823d09411226310845b8c6a212200bc84d10a60164251800709e60d741af8017143a16bc0d9885b0bfe213c265825d10821224086882f0b4e21042e0880b0e5a0e341c888490b8a1bb437c86ef0d6619cc474845b145211d422b8575061a1284096815702b207840f2833908461d8c1e783e1108917fe0d9885b04ba169c58845af909a04340a987c104ae17fc2d7885a8c43122442045af908212242d745ff93f216e4427820b161a250a00bc0590946001c42b857b0f82095c2d685c509e6001c42b857b0f8216b412b838d071e0e443768643002e187c42d8b350c3216e43ed82b31592085c119858f025a1282244c3e90ec5005e42686ef11d2005a105c7c1166a275c10b87da83670e3c1c8819a80b3001c42981b300b2213425e84f307160e442b381df03fe1e8c086820b109e16a44a188e90dde2692105c84d097a054c1c68391162a2b1c42d812d0b4e018e12e8a9280b3001c0a9885306ba018c02c838b07221fd4317856710ae28fc10541b3800e214c1ae8a3b10ae2cdc2448153071a0e3c1c8861f10b6270c59a884f0c321f6c25982cd0f82095c10b8ac313ad058e087825102b1018612889f2802f28ac427400790a60184289884d06ba28fc5848783000e13cc0b18b3d109e15ec3e085ff0366094c00b810312861b2c1088a8e8367129c2d4838b071e0e44317861f0c5a1fd442d8849054e18643ed82e904a6173422a840b113d005e3c18b3703f606cc02c88f7002e2ccc0bb45ff90a601841ae8a3f05462c220b1c85300c20d7451f8b090f06058c2bdc38f072218bc30f87f510b6066e166861882c707ec1c8838b0ace128c0b1819b025a0d741af838f06aa1f041298211158622fc159861910b618842d887f50cb60a9c178419b8b5216b40cd406180c21e0a244c38d0b4e16a442d89c3109d066e42781470f8101862ff812d0f4613cc429838d06be0e2c1c78355072201843fa82051672159c42685270946133426b884f105e11640cd85a90fb60444109828b12861b0436588b50d0e1a142488229065a094c42287c10ec6025c2e1890907ba216c1d885cf0af50186429835d06be018442689410c5e2c4a030c2e10f460d7c1aa846d0a4e189c030416382d2058c244406180c601841c7839110b6194c4fc8619127616e416f819b109d17fe3d188530bfe0d7c1aa852710ae2ce459b45ff90a62cf442784f306ba0d7c4a0819b0fb617fc33b87f493f31754564493b8b7a2b2233bc4590222129c23886cb0d0a24ea2ffc7db167a213c22c84f307160e4446e8205094617fc14385ed0426044423886cb0d0a08a412987630f82210447c885b0c4a0fa442445ff8fb6116433b86530426044414584710d961a14114824d0ec617fc2d746778fb611641c8821302220a2c23886cb0d0a08a412682530f821d8c47c85ff10b616be3128848833713cc33b85db071e0e440cd87f513f2216c31288490b5e167c420419b88b2044425384710d961a1414b824f03361f0233bc4f3050e0aa43fa811103361f0412781a3964a1a0a0cdc38f07222854533400789e6214c1ae806306be060c0038a3f143a25040cd819914ca003c07f81a30f062cf4427838f072219dc15482770fea1864533c62710b519de2ed86770fea189c31a885b10922b242be85ae8cef003c2ed835d00c204444a186cb0d0a02dc14f812b15061f020d1c5db071a0e440d1884f094215f42dc885b0c4a189c42487f5055216be59f85f8834704340a9806300b2068c2d787f50416078c5338676967f10544204677871e0e44313885b131e28543e045af8956176c1ae8061071e0e444fc885b0b5e02dc09587c104ae2c420d1c28705521fd4515867703452cf62668ac6800f214c42b8007167a2cda0d1c1e30216068a59ecb3516612cee15089d184a2274259cc4d3040a122259bc62f0fe92cd61c7839113f1299e3c18a6704a21f02533c24d06ba0d7c1aa8acf14ce1fd2597c5b91591001e42b838d00c60d7c1c887db033a066c00380f301ee03fc0d481ad0c5e1fd4597884f094216e4598c61f10b52cbe2898857109a13cc109828f166224f43c18b2f1667099c3b14b31849a2cbc12e8782965f01640bb817909ae012405482f895d3043c51588b7128924f6087893d1455093e108824f04510b4e57482d300c908e6478878e846308e42b68230965b1e1425e88608c7b15dc2b58232839f073c2a2408d8c7a02324bec1190a3e25f21ccc5f706fa17e201bc037073116c615d85b09657104420c86fa901b0b1c4064b298b262b32593c3230f390dce2b383730ac12c9645a89429647140c2998564964314142fd4b1f80a61b7258ec2f905e608244914a0d8a061202275c4eb14192c6e28286fa963314142fb4b17820a190258ac5b90936125c2c7846911f229ac0a64b138a22140c3804b1188b22a6c5144b0f84c60912586c6510d952c2e29d8560961314642838700832b0654283853109e12c1e2f184eb050929662ca8a58960b194c581c59f082217d2048c00b012125de2ce8976917b094445e4b018bc217742ef865a95df00c4019849a958f0e341c8849a951b2b2456343d18b6e0f42247c5b5091d0246132809088470e1c2114a8b8b662a2a187c2fd061d25de0038a8c808301044bb4a4b8992292a56dc26115dd) (q (ReplayFast.packedGroup 6 0x2a5a451c265028e14dc26687251146165c53449f18b5618cc3fc408380ea020c2d5875107c61e1a499c33d00da00e2487cb150c2d122620c8ac6810728c42d58a2f00ea020c24482cd1266098c071802f05ee243c1f188730c5621c2499c7670ee210cc3158b390c31122603a85ad0589020e03a85ad01060b164f883e30ea9020e517807514621754041825d0b5615b41668923058a21c43b3886d04c6038c59f810f005e1ce4143822909121e9a03ac5ad126601d43e38b498c5a1f3a03ac5ab12662d2c5a48a2f146216941668263005e025c587824111de164c0a58074969721ac316887296931da45a2c62d0ee124ce5178a310b5a17545a48933168a0f843e14a178b3a285a499c5ab126618c44354b498eaa1da44918b478c621dba379c2ad0de52d165188a2f0baa29ac2d282cd012e098c0178afb00eb01d40554b3f859a098c017889c9663167c3b24ac78012004c5634a2f96622cfc1f18a2e967f2cc459f875916870f843fb4b418c5e18d443e4b3f966218d43b48b3d87c2217a59cc5370edd2cc62d5876716620fa442e4b318b562cc43fc4b378c5e18cc4474b358c5e219a599c62d1005285e2878a16966318d44354b2f8c5e1dc2477c26315f6052c4774a318b4e1dcc2d58b2f10e90eee1328147146229bc1dd8246965f0f844344b2584ca051c12049e9875227a221dc2f70b6210ec30c490f924616c42c98095121d2c760a382488cbf177432f4489916e122203ac2f70c2e01d458ac43b00c92c360a3824902fd2c06191812101652bee06f80d900c92b6604b891e952b133454a4ac98bbe10dc3094a1788c213145208a170abe1584486807d80fa0eba48ac59d023a2452563c0110df92ade004801100261b8a36ec2ab0bed000600086dc953f07cc44b4a97828e099453480650b2e2a3e2a087249507157c47bc07d0ac10d064e1850f14820cc41a088f694e7052424e4a6995ba19dc3104a67905624b2521c41f0c3126e64dc803a8c6f18dc3b74a31807e09940a38241048e27e403c80aa945f0f7c3b24a07828e0b341308a070c2d19a629b84cd0cd11c962508725093128562668537093519a63348a68941f14f423384a085370a6c5078802913b175444e4a0f85121fa2504c509090d21be2d485ab10dd27e62cb8147093a2b641dd49f38a521ada1a1c3430795263e264846112be263c2cd49db883225224e4c9c9110612ec41c49d785aa086c12549c9897e12dc41a498f828e0eec537498d828601924aac92d0909253620c890988222bea1ddc21f153d020e2d685a90b4a1674484895508660b1430982cd05a20b1c3e584610a7a1bec20783bb129a102404180b492ab16ac2d485a513e221bc16688f9156e14f44a549098b3a105c484494b8012004400986e89293004400480130e6124ee26184bd1069048e0048122926716ac4f8892310e124b6191831d06ce249e00880130605248e29b88f8923b004400980090dcd246e2d084191213146c4834905843624b247bc5370996157a461c5e1118523ae00986ba9187086c2cd48b390021414521489f8986130441c489d941223e2017c02f0062090242dc4371165215e041840890a703c40a6484f8a6e1262426c7c30b6a218a424c4190eb921164e989f50ee921062ca83c5090d0b4e08e84611185001e00382d2905f001c475480b800e2c72062c0070189092600382488feb001c493471f800e1c7a04ec00701391f6e0038a968f83001c4a447a3800e24123c1c00714e51d8e003895483e7001c0f94739800e28c2004c0070011004600380108123001c0484705800e1c12009c0070025064600381908e5b001c4ed4079800e01e233bc0071391196e00389328c8f001c4914621800e24722ffc007141d16c6003894a8587001c16145af800e1ce2032c00700c915ee2308513126d05f648d880305421e6200dc01b064d01062648461149601040be456b80ee01f40bf44b98802166a0cac4670bc60652244c56b09f612e4514445b94721ec4289888e84170aac2fe40078ec6082c4248631000d0f3e13d827d044602da1c8c25311390e3e19683ce871b2c5c40f822887170a7c465435f842e08ca1aac0f7029902ee05d85e884170fa442040178126091a003c3910716001c42980170abd06ce2e1898c802f005c0d988570416189c00386530911082e22d8016804b009432b8646836718bc00bc00710a60e2c1c887f5002e1e0c02cc2050ac9005e3fa800710a60e2c1c8825d002e0d7c42485650366215c59f805883671f042d684a3071e0d541c8820b071a187c42d861916020acc10b81b304650e362c3858f071a0e440968135145d082e0ff87a303be1f04105884d09fa04344c7884f165e2cc2105c1530946131430f885b041606ce32186ed03651226455884086bf1fd4316885706be189442d435f8716001c1c888530aca0e3c30c89f905ce15f4368435d842e16c2176c10b02ad005e3fa80170ec506ce2d785c480b30e2c1c785fb05da115200bc25d094616bc0d985c510b61be434280170c3e215a00bc8530716001c1c8856503fe1e8c0ef85af04c60d741af8355021625e4549865b025a176c1548af30afa17da003c85306ba001c0a980590946005c51d84c510ae18bc3fa825d0b5e187c2bd885b1586082a00bc01709121fd22d7c38d071e0e442d285a70b52) (ReplayFast.packedGroup 6 0x2ca6312888c910309841028a190b7a1a6457d8b2914d120de1548ace8dcf18d43ff888116b620dc126874304a609743e5878d0eda08142698bb917161b9c56ac03f15a92e2e09f8b8a9773081404988f515f60bdc454872c96b718d43ff82a31116143c2ce85a5051a1f9248ec21304e920de440876d10c624741f58836923b18945ad878d09a618b4445850f0c6a1ffc10285610ad22234536853306e22474582886296b7218c19b86350ffe01d42d08b5b0b8a1be43428bb90cfe232c08187ad0fea2eee316888a8feb0ab43fa4bb98c6a1ffc109862d0fca222c28785a4976f134449b4bb58822141448e4aa38b7618524f9c2f905e60b2c417497b8b76141c28c891d086e185a44dc5030a22002231ec8e90dfe25ea213c4c30b5604d41968aa31722124c213845f0c7a071c44d498b8b7a27ca194c4611315007e00f837b06512bb608f8aec976713344fc899a913700dc44d4a5f859a024c587492b85f20bc406f82c2924f173c138893f015e24aa45cc0df05f1199e45888b90ccd023e11b82330182023a18ccb7f04510c4e18c8313124d04962ee8a5e81e304940788724976312dc5b74baf8a3e142c3ae4bad8c2a074c2784bab8b9a1b925d4c5370d6d2e9e1eb833096cb12f42e249638616258a565c65b1596185c068827e95cb01d422c84ab15ca28aa2f1c5e316c92e961d4856696af086c5ab4b758b7a2dd25d1c751050e0ab43a98213021627fc33f45a585521692244c41109112d8e08587508a5714ac5b14ba1842604441458228973f09dc0e98196973b1334427c5b9109d2e6e28f850b00212e662ed85f88507178c14148bb89a622ea5cbc5bd0c2a164c1258243011209341ea89c70b89253e2de84cd129d2e5600280a1115126b626689ac951f1ff43cc810d0ef519ee0a28a8e856b0ad433d46e38dce129c3714b93818e027a12fc75904be1d425c8c5ab065a12c42484b8f8b52234c4584b1f87122c7c29640ff801e03fc46d8284971b14442b44a3f85561b742fc8411147d2d665438b5902f12d9e4968b66942b051c50a4b8b822e05e2127c111049d2e262ea8a46970f03d411242bd8c860af25c2c1110ccd287651f8a1d0a0a1eba200c40108812b2e032865b1595234e46985c493030ea44c04b8381120ec41ee434587ba0d141994b818a0a23fa5bfc21104261ed25bec9490a0a21ea51dca3b128214144414b7b81920b7a5bcc04506952dde21c861696eb0b541214b738a2213442af4b71921a146c5564b6f82221b0e361867e96db1f8415a87c696d713bc0ea8542946f0d9c0088a3696d3209c542c0d1080610f24a2c1f31289236e20188da950313bc53242198432061c49f4945808a01fa40fca8109011906320881f020e25a2358c00b00061bf232cca850dd91406087894489f3175c4ed43538a0213e41a9439b8cb21ac41cd4b678a2211fa2f2c5e50b352d962f2892c96c711742464a0d88c628325b0c643117d082e2ed820a96bf1184262899708fe020c181c02106052c6e28a8b1a962322f44528060961b17e428a895c95bb12c4253883486db00ac0148490810b02141b64a378012004c51b4915899224524bac1470b8209942c7859312ea1c9256cc5c11619286e2d48adc931f16844c743bb8b820eea003c21b000d16d62da8a1a94d316f453449998b862b624bec5a112f908c62ce8998826f08c409b4aa38b662a8a586c26116192b762558b10931f17044c743bb89920eea003cadd000d2ba612c8ae8895f16cc257467f80ea19fa5a5c2591695286e2558a1a8cd316743344a6984ca29a258ec5c1163927e62c689f8945f167451748b18b6622c25aec5d50bf1235e2d088d695b3098c56c48418b062102169c4c505a5230e2de88c28af713142bd497d88ca25f24ccc2ad1331127e03a849e917f01d445f4b5b82a627324edc41513b528262ce8a08959316ec56449d78b7a275a482c5bd1209197e2dc865e941f16e450740838b82020a22dc46d08b52c2628b8b089627143c589435583a20d5248ac46112292d660f5806496af17041214b558b8625d2475c5170db90c06008800911d503be077813c85fb0bf4180846e96a7159c2b485050a8d2ae626b81f313fa050c0bc49fd89ae07cc55c806485ff0bfc180848c933717044cd48bb8a2615a20dcc1b906fe27f40ea88ba9147291c4518a4096a314145634a0988c628225a7c11d15f12d2e14b88ca954712d41968aa2850709f45a5828280fb01f42b04b4d882224b25a5c0cf016d2ce6282877c943704d450d4b15826a0d7254bc625152d276e20889da8463009c01482308deb127424b80f114b9198633086f49217051c2e084c91496242a57fc46309e12126208884886db10141df430f842a0db41874a978c4e1fea544c3eb10bd29ce31f866b02752636017898d04811b762ed86dc9463074457f4a2f8a1e13442404a0793e2201431287fa93e318d4313887e91470ddc334486f8b3e104420c83c1058a166c1b3800900260044184443f887e0f72334ca410a1e0c9401089968b4b176c2fb42c58bae2a22041c46914e5006600c8021069501d603a85a910c616a403a876d07c221ba03ac5ad00ea0b1403a88a307c6169451880750106228c2198a07028e19a43b786330eb1228e0418075146216ac2d2876704ca228c43889f1059a2c9434c802f012a)))) (q (q (ReplayFast.packedGroup 6 0x200416385e10352203413d858d044620520d4c801058e17840d486190c2e290429b41a98006200416381d110ca06a406881d507d2113417982f5105e09a20eac80110ca06a454283e10edd06a600182c70bc21fbc13f8615044207544e081a905ea2bec3b748db90ca20043f382a9111e18b4413c76f07d221ea3ffc76f0c5a21ec1f4886483a3200410d81d1104e1ffc5834827854e16f43ff882714ca2bcc131876e8fff16f42f087ff102b236c30b47ff8b7a086c52f876e83a320043b780030436098c5ba84eb102a29940e887fe85230a444934a5391062194185803b12d628241b48014887f170c04b83e3087d294626b83a916f1290e5218b96911714ec16786188917122c4454a4b89162afa510c48b144129062458b6a80b72d5c02d4a359752016a4d6c9ad00b519ee33d805a81e303c402d43298652016a518cbb300b5253e4a7805a944f2e7402d484f909e016a511c48b144d0d162458344942f2e0402d4a15942a016a507cb7100b5255e4ab805a93f3122c5a949f796be016a4bac97500b5266e4cd805a93d32bdc02d4915922a016a451c8a300b521be437805a9217242c02d46f58dea016a334c66900b50b16162805a939b2c7402d48d591aa016a4e1ca1700b52136245884c937f27e402d49a993d2016a4cbca9500b50b4e169805a931f2a7c02d4961964a016a477c8ef00b5197e32f805a922f245c02d4923941e016a47fc98f00b50d061a0805a91cb248c02d40838106016a44bcad900b50eee1dd805a8e4b1c9402d4895891628c22bdc57b00b50106020805a832b065402d488d94de016a3edcaa100b51f06525805a8f4729ac02d47638fb6016a3a7c7c100b51d2e511805a8e8f2ab402d4743932e016a3a0cab500b51cf6520805a8e6b2a9402d47298f46016a393c9c300b51c8e3b1805a8e3328d402d471593ee016a388ca5300b51b8e528805a8b8323fc02d45bf937e016a2dcc48b139916be4d4805a8a8f258402d45438e6a016a0a5c14b00b505160a2805a8283050402d41498292016a197c32f00b514e629c805a8a83150402d453d8a7a016a298c53100b511a6234805a828f051c02d45378b72016a26ec5bf00b5136e24585ae899b133402d44c98992016a267c4cf00b5136624584da8997170402d44c7898e016a262c4cb00b512862458726829f122c0a7449d8916150a0a8c48b02a1126e250805a8933126c02d44978932016a233c49d00b5118624b805a866b14dc02d433388ce016a127c46100b5068e245833480bb122c2a3403389161362018c48b066500be44b805a805b131402d400d89161372001c0030e9618b4127400b8422094c46381110345000e001800b001a00bc0198031005a084412986e30e8e188c36d8a0f00b6017428685090e321d0414f86b1918e22dc252405d80ba00b42eb86b08dc7017401685d70a0a1ac635885f480bb000c005800d00ba1cf420a86c480bb00b42eb802f00ba0034001800b088618d4318862515a61c8c3a386db0b3e141429987e50da2169438c8287032e13c423187410dc60d9e0888aae805b00340058003005a0d9c36246e3801a000c00584a30dc50d9e2088366805b00b43a78625049d1ac6001800b001a2392016c02d0e8e18c4127c88d0e7900b6001800b001a00b437586350e7a00bc115889517121d042ea824f0d7e145c45586c4849f0a6431a873d005e16b412781390dde1c441f6872909761712016cb890006003421481290e861c5401686b08e8700bc129821117121d0421487190006002c006829f118e1a0c45a8111097a1d0c279890711cb167c3624743805e08440198031127a11c43a184570b722392371c6e30a6e2bba594c10b0cfd00b6018802d040a099c0bb4b0b840a134c2b44afd821612cc5574acb85ea0bcc0fb826892f72a4c035815891cb14dc250471d8b0e15f4472436788320d9a017c00d0006002c362871d001a000c0058acb0e6218d431287230db60b344bd802e95970fa4388497b84c61ac2446c00d111a0fa4358488d801a000c00586c4833b004c0ce487984ba19fa431c16504811b1e13382a912560bcc10182c28c9b13f432686c711951db62f086150c2e1db44e0827d04f6088c46d476d801e088446d827e80b7218c02d887907d21db20f7c1ef1615222e0ed8546911316f42ea82cd0c2d1ffe57d81908fcb0ab457e40a595f6029447a405b80b618c444447ad808e099c0c0478d855216745cc46e785f20bcc0fe82c280df084c147822880b71b9c3d6878d021e016c3f28213051a01bc0ccc4bd0cfd01be3d6825d0f19016e31a87ff00b60aa45dd405b8c6a1ffc3a1805b041218944468acb1115016e59487ad0dce11b431a87ff0886222c16382f50bc21d0c2c2857d1596203413f805b159a185430b806f09de100c46d843d001e049c0cc897b0375222e2f088630c5a222c2fc8399176a17da565c5e10b0a15f45654b5b84ce24aa487c41114391eb63d6876c8f9716ec323890e8f5b189444686350ffe08143a182670f5a0bc417c80df0c8d1eb6316888b16b61f2c12986e70c6a1ffc15482ad0fca1eb45d081390dde2ef42518970977b18d43ff820504ce189444684430e8616bc17b8afb0a762b9c1f5886296b72d6c3b64abf8752015c26b8567157e26025adc6350ffe2d6c1668b2896b718d43ff87431102) (q (ReplayFast.packedGroup 6 0x218a02cc211032a1ea4085825d00fa1fec43e885f0b3e01d439d8847096604d402c82ed02ae07940f0838b0cfa190c3438973046e0304325870d0c720d7430287e10b6a28ec2d2405984ba19bc09c838a80471ea43fd859f00ea008c185823f129224b41898379063e0dec1b78877022201643e38253052221ec10285690b4a13343f088fb116e078a02cc83309760c2c3f783c308b223ec1f086c10d9221ac34386a9065a123419d85290a96016443d43c3924e1c8c06f861a847f008c3fd82670f52167c2eb823f066613e43e38927028e132c1e186b7058a087c3f7830315c513e63fd86b510f60c2c14888770a862592148c21104a6044425b84fb08ea1b2c3428a6e847f008c3d482910f8e0a7c11f4291878e175c1ad87fb0b3e270c14884e711f22592148c5d70b3e17d211fc5d70f52167c36e85f5078e008e3d487fb09f2008c4ed829f047e0a443e348638cbe273a35ac4cd0d691b762798509001621da35ac2050a0a14c42b0429187d61b7441984bf097612c443d873d10ed08fe13380a5047e0bdc40a809510c602aa11fc3e110d60fac41983c1053e167c03a873b102e211c15982cd0582196c43f87e100ce22a41098089047e08ec437859b09620cb422b82190d261ad434683d50c06123210cc219052122be32d85b080471fec3d484f90b3e008c4a489c3115e1f1c1f5859f07960ed42a483ad0772162c05289e104ce00fc4ad49e184ce014439882030cb625fa4e1cb7d0be922be45784bf07d620ca457c29f0dbb01d412985c50df21a141088aaf118e040c504887680471fec3d484f90b3e268443d88af0b2a162c1dc83b5053e1b741ab803f07d620cc25f89c30f8e2abc081811100461f7c43b49c390f6099c052895b8156025421e8889139d1b7643d82670dba21dc25b83670f8e25fc1668964924b13ec5d848af8b3e0f2a36ec51b022e292227cc59f0b22175c4ed83ca832b01f43fd887d10be13e40ca46d188d21ade265821d0b3513e6156859f0a2e10a427c85f6832b0ab42cf887b032a1b444e741e384260a3411441958b3e143429089db14ee252203ec85f10fa01f4492825b032a13cc28b850f0f5221dc4808845052e1b0a0cac78905c2167c0f18195115e21fc2ea8741120e17dc4ed82af04ee285a0cac78903c6096c14c81950fc2084c457887f0baa14dc19a8abf160a2b7c4e188770417043c33f41958b3e082c0ca89da83c7189c2cf887f0baa241c58289db0a66078c2de8ad915bd078e2cf81e30dba12cc12d8075158629c20f1c4b304b60b842cf87a9052e078c08588af10fe175448385f713b60abc29986b70f8e274409a89e08d6f16f435b48af85c22a5a03ec85f10fa249456789e705c2167c03e82af13e22d742ea8b1913b501f64f387a9052e096c170859f140e180403e88770222129c45789db120e254627986c2915f0b84503860100fa21dc25389e70f5204442ed82970b3e141429985f712b622bc4a8495b8c2a16f44a8caaf0f8d01f643f850f09a62e2448d89db12b614cc4a8807c93cf15242cf89e70bb628fa4f3c1fb0a2e0b842cf89f10c0217544838b0513b610644f385330ac2135c1d7805700aa2b4c56cc3e10ed12b4e56f843d0b7a0b7c30c4acf90fa0b84492885f159e145c4f88a838baa2a0a567cacf0b3e2b4c48389f095a72b3c17089db0bae27c4541c53715052b3e2a4859f09e6143c282851516fa21dc4ed89f10f5204442ec829704b60b843a0873516ba07cc1578621135220cc25d86c295070cd426681cd8c2a184c2b08a8301ae18840e6864705bd2afe0a984b312022ae619a89c306812ad625184a70e290726130820f04261f842ed82a9058209f40958003159e07240624aad840a196c021826702fe08f44544aa5950a0bc416488ee95430aa452f4a9f8cb60bda440c2cd11012a561318a18951b13cc2d24a8584c60bcc17c82090cb529964b38948922b167457842ed83ce0bb2177c0950481057648a859d04ce04b40a381450f8e23bc1ae88bf0fc20acc2ed82a905de09f40ae8a650a120ca24cdc265133529c63e38b6d00c1295e359868714ad009609a8251042201d411b8061018225bc0b181bd00d60092495c6e71256036433b42038406186a535c3eb001906a63f381a914d529be14f88c689bb0ed426e859a94d7236c44886250b3e21ec20a8b9894c7167c5cc49f38832104400a48db9406223a0d4c7e711b606a2001c00313e51b1e00186c6814b000c05246e780061b9a52fc00316b51f2e00187ca9103000c44049fd80062ee2189c00306250c0e00183029257000c49549f780062d624a2c0031289273600189fc931f000c4fb494780062ae244ec0031139249e00189cc91df000c57d48978006263a417c00311dd10ee001843a9047000c44b43bb80060eea40ac003105d202e001880a818b000c06242498006092204ec003013920360018a8c8ec7000c3b1474f80061d3a394c0030e511fbe0018a628e73000c538472380061c8a0f9c00303e51cb600187388e0b000c411467780061c12184c00306110d86001836086c7000c1b1430780060c1a1abc00306ad064600181908cb7000c3964079800601e2323c0030ced1886001865a8bff000c32345b18006188226dc0030bfd0b0e001894684f7000c2d841d580060b0a0e8c00309b5019600180648353) (ReplayFast.packedGroup 6 0x8cc137812d03060772000c0010a591ea60968b8f10d51d8e049890486bf1f843e38b6d06bd1d3e0ec81508e97135c55d470d8c5e008a00bc21f002d1b761278bb68d93132c579464189a223f218dc4d5063518e610b8baa8a57128c25384bb096e20cc43d8047040a05fc4d481450bfe2334032443b88de115c22c89ac8723202c17880df0bfd0da61b4824f0e2a12040e5c1cb10a50dee021818086a3037c39140bb804602ec1e1423f899e011c41140bb8ed202ec3e380230f520a8411f83510722025421d878904ba042c315887b151220cc19884c30e4e0dec43b443b80460d441c58265142a225c0238330872308fc3b480bb0f8e008c315887b0b7a0e4431787fb059a281447243518046025c315887b072218bc19a87fb059a20bc21d423f8ed20d441f280230bce18e405d87c70ed2008c3d482a104c60b34315887b0a5622043c4810b096608fc2de821b0bc22dd430b889516d10d463b480bb0f8e0d441c8c0230bce098c31c435181761f1c3b487a907222cf429588330962008c15085e710d60cb41a8810b0f12220431c435180ea008c2e286f90d0a1bb4343867f00de083c2bb87e106a21242295c25d04b61e2444087fa872f164c5874351825a2dd20e4c14704c208144de865b146102ee3d480bb07220e5c0e4852b0ed21e2442f85a109a611b4129854900460a8403a88170e760f8443583eb10662624258832d0dda1be437b8aaf0d0e1a143548103020e190431f89b70db2195434f8933061600ec242835108ae187c24686b7838e14b2295c0bb05660e441cb87890a560722348c61f004514ae01183c309a60cd4011862f0432197c3fd85df040a14aa0e4c3970f121ea405d83910566008c2f3887709ba1334317861f0ff621fc10283350cbe07221cbc7a902a61a4448083968d231ea405d82b30722008c15089d102721bbc12980750d22093c50888330c3e21fc10c865f0afe177c5324691804619be1508afc872f094c03a80230542274409c88108723008c1c5c62b10f502ee12980230f52179c05d838b0722040c315887b072e18e65a087fa872f008c45f839709ba21dc096820509a605e42a5c2670ed10e4601187a900ea02ec45f838b072e137443b812d072204e4377862f0ff618ac43d820509a61714258883308561da2295c373129113e6566806489bb0a8427e800a8857099c4d74397804618ac096802310f60e5c1e1c61f10fd0e5e10880230a6e0da4513887708ae163c27e811111921a0c45a84710c5e12ec3fd8833040a2b343a7438b817622fc096821100461ea41508789021625cc315887b0c3e21fc1b4887712020dee27e86c286d300b4127884e8177008c05d87fb0bce2d0205dc0bb0fc2084401187a905421a2409c88cb0f1225a408188c710ee068443d84d30ed2081413387ad02f2060402181d505ee2b9c0ec88ee8523168418b88d70795086629b83350c29068631580228177008c3d482a104221a2409c89690dfe1a442e6826f04e2068405d41c98e2a0dcc2934195849e166a0aecaa501df036413d40c58baa2ae203ec50f0e85016619a8612804721f442f859f00fa1fec0ca802306b20d942ec8411076e0314126825304ba1f1c3b4878901de21dc02c85490a4617d202cc7a9022210442ec859f0e76205c423887b040a22042fc85f50392016443f828709e61f840ae89430d821a3c05282f70566196c033821882bb0814095c4cd155a28c2077c0ef148e21ea077c8ff0b3e15241e583230fde188c3fd887f11f22a9c51185f4818b10442ec859f0bea1ea414f87fb02560d943c487a901de0d642a48523052203141b48769075a20cc1fa80750e76205c42385c50cfe1bb437b8103020e190c34386a912d60f84185832308ee11e4435833102ba0cb4295833b072e22820aec5d906ca0d643fd815d10fe14dc3d1805111de080c0e7c5ff16ee01920aec2670c021d2c2c6815d02f2073c24c43798fde166a1b4c7fb042207243e34291897e031441940ef8f1210442ec859f00ea21ec2fc85f5148e0a1c15484f310ee1f840888213174219f434186430d1e1c1c45a89430d8612ec41987290ec621fc3e385cf05760d743eb893f015a06140c480ef0e5e19b420f86d90856181a095c4110bb21ea42cf8153021604ac43d85f90bea291c14384f310ee2404361412b8f52042c20885d906ca0d643fd859f098204ac2fc878d050e08fe3f081e1842619fa095c5490f52167c43b852309f617f41438bb0818b0c5c4b5402380461da202cc2610bb60aa441b82c102560bcc0f880c4804706543d4807d0ff621f442f807500461e2412e8059047e21ec0f081390dde0a4218fc28b04310a463c485c5142212cc4808833062e1cf211fc7fb00461e2412e87a9047e07862cf897907161f8410782a9058216945cc84eb13b504be04980b680b306543d4887d10be01f4011878904ba1f1c108838b10fa217c03e819500461e2411f887b00b214545be405990f6097433e864310fa217c03e87fb00b207843f081950f520a2c34782110e76205c423829106ba0aec2e7812f127e09c40c18189062625241b480b111410c4e2eb83330a6213c2148c59f10fe194c48385370f460cd44ed8adf0666170426e80fd032d08fe03a878904ba04e437784c10b8907862cf85db055216945cc839913b62df4311887f058e))) (q (q (ReplayFast.packedGroup 6 0x59c05d84591096056c0f7859d0a1e06843c081250fe616943ec81550df21a144bc87a10fea040c0f141a1817611640d0884a82b707bc12d87f304a61efc3b0825d0f02093405d84591096115c0ad81678c4621420adc91309a627f4287811706062aaa05dc07502b6212c25380bb0d0e1bb40b387f304b618d4011883f07ce2624416416782ce214403a815b1096129c05d868d0e160e1c1c481f9049a097412987810ec21efc102888110b207bc3128aa100461f6407185cf05ee0acc30341f982b6212c253807511a602ea0b3c07502b6212c25380bb0d9e23a436a867307120e1425287a10ec218ac31186330c62215442c87f300460ab451e8b3f0f0227643df810f15ca15344b7415b82b621440b386330fe5059e03a815b10a212b405d86870dc21b5434283890706059c3c0825d0c56188c42a88590b3a08c43d081e712f2153c54687d882cf056c4288075095a02ec34386ed0ec2080426a882d0c62008c0fc876100ea059c3df82531311059e07182670b7a28640b3824885b320fc1ef8842840301d40ad8851095a02ec34386ed0402229c3df420184ce080440a80950c4618c442c8a0b004508061338b8b15aa1aac049821f126a07e6311885882b7056c0d0878083df187c42a41d187da1d820ddc2050855068626987610342008c31a862d0c4a1fcc42a8859040a099c0e8850f05ee158429d88ee83431d841f4883e82b701d425980bb0d0e1bb40aac4b3026701d44d241258c66214431786350c4e215401188590baa143c455883e81770e141c4848c80e30e642fc850d121100ee12d87588047008c38687fa8047049401d890110ee07bc3c480bb00461da403881310fc20a540364131854e24aa038c03b10ee04943c4802304c61f1c037c2a313c501b608781e0807701b405d885f0b42068443d803b0a261d0c08c802d122e0c0c092821f0d220da443f406d90be02ec2d081a110f600ec2898743005a245c011810303de0a8c03885e30fc201bc09c86ef00d901c642f80bb0b42068443d803b0a261d0c08c802d122e0c0c1dc81030af620cc12781250f12166c26587c709862aba036c0bb10be068443d803b00ea15ec41981ef024a28443c4403b8ed2217c01d83e110d500ee0ad81ef024a1e2405d80230b6612cc0fc883313121bb437c86870d0a1da401d810302420464398806f0fc201b45c88577054619fa036c1250f12008c09681350f8e024c4eb83c2807716cc0f781250f1212cc0fc883313121bdc354832d026200ec185833b00da04ca01dc03b024a1e2409881350f8e04b42d981ef02b612cc0fc883313121bb4343832d10be02ec0d0887b0a26120c0598a1302aa115c2c78597091a14a42b2807103760a1c100824b8af219fa100c1250f1204d43e3812d0b6607bc0fc883313121bb4359832d071e0f4c20f80890c26092c123887f05ca2a5a099c1250f1204d43e38133025a056c2d984b303f220cc19680bb034221ec28981ef0046211c39d8393040214a42af81550ac908062d989890dda1a1c359832d091a2a2c2ba838f01860e6c325834f0d7a187c1884155834221ec05d81ff09b6155c50382dd148500ee09881250f12055401d41318b6607bc0ad81250f1212cc0fc883313121bdc35486ed0d0e1acc321832d0176068443d851310be2e4424984570aea14a4059838f0616107c19d83930aca07fc10084db0ff6281c30c82d90c8e0d7a01dc5b303de056c0928789096607e441989890dee1aa43768687065a02ec0d0887b0a2611b442f88170e760cfc19e836b061602cc01d84570d3e2e4409889b682b707e4419887708b204943c484ab034221ec42f81ef0b521364087838b0dda1be437786870ce623a451584f308e6056c0ef85610a5212341968ad910d511ce092878903de21dc0fc8833021e0e2c37686870df219cc255845900461bbc474847307221f1c342806f0fc216a419c848d131620421c8c96d0672287a1c5c5a9024a1e2425581ef0b8907e6544876880e301c434041ef824a09743c441eb83f207ac03241ad80862a7a092c02307861da40d68125004622041c541dd91de050c4c188f4824b049412d87fa835b049412987c6824b008c1c580231022202c3f0870d0ff6208c43b8125020601d403781390dde1da4133852b0b89049638687fb0a9606b409288110e1a1fec05d876903ee0e4406f8043036206042ad807e835b204405d81250a0e14644a485df104621dc38687fb03ee17fc10c84a70ed2099c1c8874b119a06b44198065111614ec21b87a903b905ee56687ca824b1c343fd854b01761c343fd881102f604942dd81f70ed217fc17b874b119a23bc445853b087a15941ac83ae824b04940bdc17b104621dc26684590b521c343fd80bb03ee204455a876904ce220434c80430f8e0acc0bb812d094222fc0db868b00e21a9c3848564824b05ec26b88110e1a1fec05d81f70bfe1da446680650a7604942b281ef0d030dd41d741ef90221c343fd85ff101602ec0fb81b70d021da413382f7015205da0bdc8110e1a1fec40580bb03ee07bc2b085690a6605ec2ff8065119a1da2411c8110e1a1fec40580bb03ee047428984d3090622ec0f7856115f20dbc2998949039e05ee0388077036e1a040bd41cf8bbe073a408c69110fd202e38687fb01760a9c0fb8a5f0ed11f5e3478643042e) (ReplayFast.packedGroup 6 0x1b543288153055a10a429a83ed088e1df42eb853309de1f9443481b50b0a2c5409382830fb914d63b2862510d214ec47789eb00c1127e1a7839f00ca1df429a85050ac10f7630f8866874b015c1d742e3873e0e9454f425594aa1df20e9c2a310cd04de28c85070ef901a60fd856109ae20c44cb80310aca0e4c2518103101e186415981d310ba0cb41ba87c304aa106c37686f90dee190c34d86a9067e0844317849f10ce022c2ea84b9026e0a1c035806905c50dd630c85bd0c8e184c52a89ef0bbe1df20e9c6190aca16ec564861314aa1df42c889ef06ea0f740db80d303a6019201ac32d0836105c37b812d0d5200d40bb444589ae11122f5c5bb06be185a2f1c3830c22169e0f985668ab70a9c37382f101ca07522abc31f0b3a228a2a7c3ed0ef9152e4c987d104ae152c508883c8a9b0ac417a454b8c5a0f0c3b9443581ca037421a452b8b4228344aa4433854a10ca280c5051299016629b805884930c5c124896b002112e64e285f6892b0d341f486fa88a3189c3fb431f817a114205dc0bb063d009605d8024884f02ec213435381760d4a241c0bb11410a0605d8280857302ec15c444f81761a7221fc0bb0c95014e05d805286bb02ec35643158176238a09bc0bb026d02f622785d90bae1df41ae843f0bae176405e848302a60ab409189ab0b4e0a1c05e8103089e176c12e831502721bbc24a825d142220c224ac9ab0c46113c2c7859d12ce219218ac3150451120e2278785090612541ae858f09a608143668aaa892b113c24a8864894b27a40a389950661125631189aa8907113c2ec85d70ef910fe223862513550dde25f877e86bb113c2ec85d70a361df21abc257162902f622785db017a040614687dc817b113c2ec85d70efa1144227858f0b3a146c3ef848706de02f412e83210eca04043c2432184a61f0a080c203020102f622785db017a0c5610987dc8203161c2c988ae817b16742c7851b090e0c8418a848108a2113c4d585d50bb2176c3b280bd0c4a038a05ec7dd09460ddc1b785a70b8e16442c9858f017a1f0c0808ac0817b0d5c04a809701790d5e13185870b22164c12282470596125421f80bd88020fbc011408d804e02f404641018d1e190c47682bb06ba0224138826f025a02b40c18101010e0d5a239c05f12311146228844f0fed114631389aa889f175c2ec892d0b22163c2ce844f08e62aaa227c44f09a6175c2ec892d135616442ce83cb0bae188c4f9444f8bae17644968451089e00b425185db090612e43c787e704ba129225cc6291355129614682130bae176449685910b1e167433f8103079617ac24344838bae176449685910b3a07bc1e544738bd60f2a22ac62310c9113e2eb85d9125a11444d58455089e18940f744558bae176449685910b3a17bc1e5445393b219fa228c5d90bae163c2ce8aab090a146c28e81238026048a227c5d90bae17ec28d850f0efa29ac4ae415d82ba2a12116c577045a1242203c3ff0971101620284070b3502ee05d883e889b037403241258706186205dc0bb10aa18b4092444b873e17fa224c4c7049e24da223c33d0bf511161c48568888725ac20781f8887b07bc2fc443580ca09ec29c85668867042c32641558b660552218c02914e510be1ac8b6683bb099c0ee412b84ce04aa216c2c70ed90576131815c871f16cc1c7441b8b66262220bc4a9171d105602a89448377135c0dd420381be080a001c26100050e761ce8b7284b3096428043ef88860fba074c44301d1104e221841a87e7110c1f943af88860eba1d6c4430759103e221843c8047115401140e181c2008a072c0e50045036e06d802281bb0374011440d885a008a1f6c40f00450fa6206802281c7038c01143e7889a008a1efc3df00450f8e1f1802287870fb401143ab8896008a1d3c45100450e96229802287430e84011439f8756008a1cdc44f00450e2e1d3802287130e9401143878892008a1c2c44700450e0e21a802286d710c40114369885e008a1afc43300450d3e1cf8022869b104c011433d882e008a188c445004507be20a8022818b14c44ac40bb818a20b405d883f03de0b661f380228493142449b42018b3a146c38c41ef8c6a1fcc312863110b21ca442841a18552081452f40c5907e0314092c02307d21d82062c62503de216422180bb024a12ec062884a824b04941858859070a0e0c10086610675031606281a0824b21640928781066e02ec41f82491096132412785a112be121448b81170d5618c44288727066a254c288833115920042124c1ef09762164092878104021be434280bb066a1334316863510aa1fcc2ea8741040a23e416387150f7e1f6428b825317421e82100c1250f0225c431a87bf0fe622043b0412589861d8441f812503f30fa4011412584ba01d42e286f90d0a074442c80bb07c218b442a86310c6a21443f983410e82212c163810f024907461f486250045059e45e8a2d0b6904960f187d8817720241a6872b070a0e0c03a80bb08b2117c0928167105a12c42e286f70d5226e419d4167907e059c01180bb08b2212c22b81d103df18c442841d1976e143c0d0c62d10a9059e0e880bb024a15d41c38075105a055416c415b8caa00e20aac38f138e2622092c12510b2093412e825304b61e043b087bf0fe622042de82cd10a2272c318802301c610d440a8a18824b)) (q (ReplayFast.packedGroup 6 0x189407182550cb60b8c30d40bf800605840b6809704ca1b1407a8115022e2d54019888110d2189407182550cb60e7c0ee8202814b024c0af4039847e000c0b0816d04ca0f84123803903a202941b086db059a090404a85bd059a220413289cb05ee103c07140a5812e0f8412380a50946000c0758115022e00cc2a488810e9a20a43d9888702ba0a1c08d80bf0fd5046e001816d04ca0b0411d40bf812e116419685a90006040c170822b02a6084c05f86c111f6250c18684f702e2120c04482e6817f084c22c832d0d1e1a1c458848d038a04ec33686970db214b42e8818904de247405f82be814b000c04b86e910ea045c4408032807308fc0b881f9012e0224001811f006622041f0862510ea029404b88810006047c4438459065a046c3d988290a9200740b684a30b5209940a9815d05ee0a1c159865b0582019c40387eb0726084c1738303007217440c484f704de2e1445a869480730cb41ae844f0cae1b5c01c833f0d46295c54581c50a590c0e18684ff0d490b9e2e983b30cb908fe0018831048e0b9c35d811f047d0b9e0018117047d091e0498170847f025c019888103a220f211dc0a505ed05c613288f511de02aa0afc8f511de0994055812b800609940af80430cb60902001c265025605c400180aa83bb01441bf84308007000c09582650086059454f41718006050c0b840038256000c1328647102a0b9c1774171812a08f434c8064825710b40ee40f187f2103a04bc265028e249c04b81770086196c0538960812f249c1328097008605c44df8722812f025c06f8057034e249c09581470996099411d899b16aa0b3411f811508d203c42a284e709da091c181820b0562000a181c4cb0b3e0b141e085f4848f249c095867a847f051c132823b16aa266c16684cb048e024c04b80df00ae249c095823f06060d8c00e811b100e0e842a2835b075a07e433dc8650c4621a21d0c1a7124e04ac0a384cb047e25d4392858106660e8429183ad074e17d446d86231406224a1d0c5950b020dc41d083cb07dd0d8e1b183090a8a1c9211dc09701be099411d8699012f132c391865b0b2e258404a809700ca19ec493812b04ca0bdc07186598c621894448464784ca05dc0ee81ac847708ec055462985b22724361429189aa0a4206dc0e101b60192183c3b9060d170e0cf82ae887b167c21e45838c6a13d6413886489c30cf41f68014893f042c261867e88630d641a7802301ae1102216c1f111dd104e40087fd126216743a143bb8b3e218218dc11f06350dd61278480868b1324016878e85bf0aa43b2876f0b4a2e642828488851f1584023828992421d3a12ac0e305ed08de13080030c52037440a82f0841709840a386c883a7084c4ef40718ca601c42fb416380ea267a067c0cf1321049e0e284308203135447e409d8b86196c4ee809c819f18d43178893019e18bc449863504b621a4329859f03de17e42fa828709e6145c3d981110d8612ec16c883c819f221c53681ef10d1022e2cf81ef0be901ae279886510d21f0c236808b10ce194c067816709c201aa067c7c302020a1c2fb857d05321fdc21682c703fe049c30a408b90d2179c06784f50fba17840e9806b8956043c3e18251026a0844434884d0e66059c45e8b110a5219f434182b3038e2a8c321864f0a5a217411b896f02c61b7c045806b087d033e14782130956043c43c40698fba01a4067868a834f0eec049890a819f18d459a825b0512084c067862710d1033e29b83350baa127c309878506be0d044308b2d041501a612d87dd0512084c34586350c5e189c433886900d21e9406785330d0229b443084a7022219fa067c255034e189c434862f10ce175431a868b019e184c1b483830a6a07cc2b2425580d2189c434862f10ce175431a868b0a920b8412a40cf80d21e9431388690c5e219c2ea86350d1615243ee828905c20e2441884b1019e09562be82af0825033e1cf88690baa184c30a83850c8e29b43e1836710c101a60d3862710d218bc43385d50c6a1a2c0fd851700d216f406785650c2a0e7c32340cf90d216f428b81fb088a20c42ea825b00ea14a429d85330d0229b448388610b0611640678911035621741af8345012e1d920d5c4b104a901a6345862f10ce145c0d3863503f6111441884b10c4e21a42ea825b05c201d403485290a7614cc3408a6d120e21842be858308b2033c0d5835f10ba095620d832d0cb106ae30b8b7b0045033e1a7839f0efa01941b48409019e185a034c68b0c5e219c28b81a70c6a07ec22288310962189c43485d50fba0a2417082130aca0d3c03489070b0215f4309861506d20e0c3be8a4d05bd01a60fd85170aca096c1c280690cfd069e31388690c5e219c2ea86350d16096c17087dd0f0a1a342878b890b3a095434085f710ba118c29982af09e2069c0d58b23145e0e144188375083626743e1468d8fba1e14259825b0512084c10588608d1718cc432436f88fe0dbc2af42558b760fb41af82548bc70da402c437b86f60192092c27b05ce049224fc4cd0baa1d0402c873506d2178c0f9849e84ab0cf412a468187da0cf43be4661840e292a326c33d0be9192e12b8135082d18a632d80e50005136e26d85648bdf037407280648a9f0c7c52345358a2a2ce2209c8650bee17e41cc85050a9d0a0e2098b20824f218412b85290b6a) (ReplayFast.packedGroup 6 0x12c45574315818a14c4177c8f7075d0b9e18f859f0bea212423187f101160a1c00382530422127c3bd89130c62200208dc4690292132c388811a8203045c08040ff8c4a1dca07bc213093d02462eb8914800f1e9407b87b101fe001c143828d0f2e176c21e8631000e0a1c53d8090822b184c30a82d1081d044e21686c681ff001c2cf83a881ef0a8c003c0070f4903461c58022812328742fb85fb0bae0c5201ac40301a2103a00bc317098e245a003c01701ee04543d981130baa005c07f87ab0742001c3ca8549006a2c140488533024e278c3ba41278a92238426b8560806b04543d9801701fe1eac08983a10f321ca422c83db0a92167c2ea82e7000e1e54129821109e628742f9893d076e1dd41e5830b08de1b2c3428229020600d2089c113002d03fe07f81138f6218b416c40ff824e03de3d7863105b100d61d087990f5e238426b87ad0ea5005e07f80170c5a1ec200bc79f022a1ecc003879504a608442d680170b8a19fc37686f70c861acc34386a90ea60d8c20881ef0832261426f80f70c6200d41f087a6806b040c1d08799000e1e542d6879b0e2e109c04b832d0eea03b421088e104ce044c2418395006903de2088419130a07bc2cf80f70c620bba00bc7b307421e6425d84c3097e12c43d587750f5e150c00b43db895a129c3d781270f550efe29984f104ee18521d0c3a10c6a0efc0f787a4877f1e941df82d90f3d0f062538a9b11f50efe3a9836386c61ebc1d8c63103f10d8e2a483630b3e0ec414382ef077d0ec61b1833707c20cc400387950b5a094c2a787ab0976278c2e287750dde23a41d883bf83a21eca1d8c59f0a92241c2798a1d12d60c2c21d43a985461ec21bcc41f02a90d8e3d882bf8c5a07e214cc5ad0966233a120c31f1551058618f8194818f031c032413f828e133c0b040078f4a001c08a87b2824f167c2a784d1062e10642088953130904560e8875281ff07e43a94007822a03fc3d287af027e049c2ee87af000e23e42738631011504fe3d785bd0c0226141db85df024e167c2088b050a460f2c23b832306f1049e31587b0822b03fc3d287af000e0b3412086310c560d343d885d50b3e2224486891b011610f42f583830f5613cc14383cb0b320ee40fc8629013e2114130893481ff16f400382cd0f4a04543d8812705320abc4c2862d06c604fc3d580ff057d0d8e1a6834f06ba164440c821886bb222c2f78022843318241c1827b0ac904fe00382cd048201d410c88f908b214a409f42bf8c2e2b341c185ef04f6153207fc5bd000e0b3430b841f0432144412080ff176e230c3cf83b1076a05543d340ff800e086c2de8acd059a086430b80ff057e1d4a157c5dd15890a6608a87b1000e0b3412080750afe168410c88f90f5614a422c862d027f08642f582d90f4e06ac3cf41278f4a04543d880070b7a0b342ef86170c5a0da208ac0070a920b34300824100ea17542cf88890e820b9c47c8287055214a42998797002e084c3d584a708b202445828437087213cc3d3893d03561dd4361879f04c20d8a048c59f143a261420c85f4800f1e64003862f0c4e18d406786330f621ebc2ea87a50122022c3cb84f31472287457485e2800f001c3a940918bb6189c31a80cf0c66022c2de82d506b9005e3d9850f12362c144c24007855e086c3ba8265024e1eac00b813f022a0ea400387b30ec629a435f820715a9001e14c8799022a1dd400b8143027e04b415781270f56001c00e825b0836189437680db0d0e2e4422b87a50122257c35f43a98f3218cc3d741158eea049c3d5879909a6045200bc775055e099410d83a90f31001e13284cb0992051c00b80070f822a1a187c22915660c3c31d4127824e0a663cf83eb0f49049e3cc829900ea1dd400e879904b608ac3cd83c10aee085409383be878301d43ba801d0f32096c25d85c50df21a14115879b045204241df8459024f105c09381aa877f1dd413282af04361e640a383a996ea189c3d942af8f4a1e6415783a18c5e1ec21b1c103128d0abe3cc86270c6a194c157843c86bb185c1b48a1c862b10644c242ef8baa0b9e5ae890f0bed04062328100848309741208774857f098c00188ef029e2a5401c827a832b16740ca4273826a058a136c0d701e1091e2db86b30d0e108418a84908483000c3a940f78be6175c1b285370cbe14f42e0861301ae2e7c07e800f0b5e03dc49183db01e207bc1df423f8a9e27e420c83ae847b198432d423b875210520f9c5990b160ee41da8b93048907760ee844d05ed03a617b80c7172603a405a840d0811077607282f68093098412082f7172603940638005001e04a40bb8947009106b615882f082e30084571416184c20b2c32d88151375006626b81f3139a019447383a90031057e0fd874a8277146c284801082570da41f68022823f213c19a84c502370cc424d41158c66160a075c44f0d7102fe528802113990296136857304e5007600e83e30c6a00740018b428147067c094401d80061fe400e863507c5007600e885c812f2e44458845f022500fe00187f1003a20c2019c03f15ad007631a81f88007099400e812b000605ac05181ac803b0074297826502e20254019403985960bba019c81500ca05fc11e8698803b00741f5801d09ae219431883c2803b000c0b6809704ca00e405280bf023e0074019888110d2))))) (q (q (q (ReplayFast.packedGroup 6 0x166a039c75f005e02943b7819b01fd01062cf80830eb200bc1308073063e02743af8041014a1dbc10284d30a9e05a456d823f00f6122457683c50fde20aa052c631005d0276017831709aa2d1c03dc59f0a9e254c2444073805e03fc0418759005e01cc3af8169168d01ce0418759005e2d1c13082cd12fe227415685d50b3e08141578acd09ae2864244880d15ea07cc03d8073025200841a1834a810718d4017cb31005e1dbc04182b7014a27b404e85f5015a1dac28d8509158e02ec1b48888815b00bc3b7846d056e02742fa8083014a08dc15689ed015a148c27388f90177188c3b940ad8106029411b82ad000e044415b809d0bea27fc4f6824d121a13cc3b283df103a0ecc3b3858b07720b6446c875f025a199c0a3409d805e02743b740a5856e00bc3b780a5013a17d2052c2b7010601d4017876f0e1e1d6c05d828705520ab42f68757000e084c074877303921dac28d8509027e2b1c37686f90dee0da406886430d0a1aa444481e303a61d5408181070eca1d441ef829112d61cbc31f87670ebe0c2c05686550cd624cc052832d0a6e04f44d941c9855a001c0ccc287124904fe15b80bb010603a43b985ed00ea00bc3b7851b0a122b1c2e280d186d212b425f87a30a6e1d7c2f780d1039d03a601786230edd02ee15b802f0ede17e404ec6230ca5020e3ac802f0c661dba01ec28b0d6100be12c87730c4e1d6415b851105521d5c10982870852001c2a7876b022200bc3a889ff033100be12c87730c4e1d6415b8429000e153c3b581110a220aa43ab8213050e01d40178ba10cfa1a0c38388b5007a1d7c024c4bb0cfd00f63138759040a173c1c484d7088a159c2798529128610d40e48023091a1d52017c2590ee6189c3ac8205056e153c12689ed007a0bdc017823d027d00f612c87730c4e1d64102851105520adc21480dd01ca0ba4024898d0b0a164c2cc821f0bea26840748b50805f1d7c12c87730c4e1d6415b84290a9e09344f682e3040a001c28882a90eae1c3c3ad802305ee0acc32d82cb00ce027405d8ba7005e051c2668083007a04a40bc40bb84b21dcc3138759056e10a4003854f0ed62e143b284f307be1004045409d84261b0434780ba8093081407282e90bde02740a1804885c708141714511856e17ec28a895d0a2108de4f6823713fd14be269881e84b30adc2ea82590a2310f43b2425984b214542828ac706d214bc1ae87590a9214443aa819b0ebe0b643b2452f8a2a141456383690baa15241cf85530c2618642de85ff0eaa14443ac42598baa0962288c6270ee61dbc31a85050a2a2b1c287876b0a2e001c27982870baa0da40058058843312243b2419b84321dc40b487590c6a066c3b58b89056f07bc3b2419b84321dc40b4875904b618d42ea819b09621d94045843d09e6145c14386c30222001a12cc08b0ec905a619b8889055e05a412c8ac7086e0fca12cc51509da1d920b4c169111108662de862f0c5a1d6416682af02d2185c2ef8ac7069e0d741a6876482d30abc166819b0b7a01d420f835f06d20e0c3b38ac704f60d3c0b4876b0a2208642b28acd04b207742ba824d02a905a619682cd09620cdc236845904b20dcc52184d902d2050c0ee42598a5214ec0d5824d03b9066e2de8335146a1d5c12c8771056e163c2bf85dd0bbe253c563875109860dbc3b5819b0c1a14bc2798519000e0a4c086862d04be16f41af8383023e09ec0a581dd049a1b0a297c5dd0bbe2b1c31787590c5a0d3c10c419b8336097a1b7c02d068314441b742b784b21dc4472825f8c5e1d6212cc5bd146a1d5c19a833700ea175447c8759056e0d04198876b142a12ec3a8825f04b2171215bc5d50c6a0ada12cc6f90d0a0962289c9ef000d0ade1af8058848309040488488806f0cb401b41c18a26001a052c2b70c861a3c45f81c1014913fe43687c513c61e1a277c59f05b207bc57544ed8b3e106448344cf89a62d3a0cac5370baa0652252c5d709ce13bc2fb858504f9124630f8884854f07fc15382f488431cf42ce854f169a1082246c41f0576181a23bc4350ad2008c1b5827a823304640034465802600240088304889f11a4184411d823a001a226c56706e610ee1d7856b00ae01dc216c92102a110961db8baf1081108e133825488430c7c45144158e5a001a020c4a5028e0102209c3a30ad110360ff800687ef10644d043db854e001a1d9c4190f390db6133836d11de0b3c0f882f087430ab4003436d85e60be4168881486c7000c3b943158d660ecc37283f7071d0b9e22c836d11be12340e284230a5a2c7c36b8425089d073639a8537066a158413d81cc802f0a1c1b180170fe20c5417382ab0742040c08e8aaf09861dea1d0c2530fa6084c424846303de16b42d084810946171437686f90dee190c35986870d0a1aa41d083cd0c621fb4390846d1002104c269877b026a0ea65278665011d0e863f887ed0e4211b43fc86311002104c26984270ef50c561b1831f0b4217d200bc363050e0c5c00b859514b20c540594017862e168400b880109a2254c42483ca802f0d8c2d08017062e0a1c25683cb109228240818aae86c711b4498863103f21d62173c31f050e167c2fa884908c60b9c2438aab062b040c2518aae85cf0c7c2cf85f5109210643f8808b050e0b9c081847d06c60c5440084bf155d0d8e08187f1050e) (q (ReplayFast.packedGroup 6 0xbfe00e87c480d71f0c108806b12790b8e3008b0509da2b1a012c4ab00490b7e2ea812101150b4e25a8a7e82ff10b40bf40bf80aa260452880bf15a10b2e387871b0e42000c38942bb802a1e3a155c4d3141906be0e78848809f013c0d741678bae0aaa003c167000d01c60388006817702ec00342b7899e001a153c2a7000d067e2128006806700cc0034019833e00620d6c19f0359057e0af8006837306e400342b589b6001a09bc137000d0ac62ad8006855f2c0400342ad833e11ca0f5c1eb000d048e0cf812285571f9400342998e3a001a148c57b000d0a06565800684af067c5cf42419736001a0c9c193000d08fe45d8006847b067c5474237947e001a118c9f7000d089e0cf8a8082fb067c0be422585a6001a106cb09000d07fe4be800683fb1abc00341fb8e72001a0fbc19f144907ce0cf89f483db19dc00341e98852001a0c8c191000d079e0cf89c083cb067c473418f831e001a0ebc1ed000d01460cf805083a7067c29241b18362001a0e7c50d000d07262858006838f067c29341bd833e148a0dbc1f7000d06d60cf820c832f067c0cb41af836e001a026c04d000d066e28f8006832b1484003417b836a001a0b4c19f056104ee28380068253146400341218a2e001a08ac51d000d03e6155800681eb06bc00340d98242001a069c1fb000d029e0fe8006802b1ffc447876f0b062004089818d02f613d400a80818c5a223a00ac01509ea1964432876f014e02044b840a787d6066a040c18d0ede0db4156800710ca094c3f3815310421d1437c86f70d0a1aa40f18ba10206041c324863f07d61a8432a883914a612c4499832d02c9005612984f50c5a1964447876f002a25c437c8685014d00560c685d510ca14dc27a8081076a0edc08a853d002a246c069408190ca02040ca80d387d62722053c7e703c6040c4328081031a054c1b682ad000e2e844418195068a235a040c76f01b2020407a818d09ea164c2c680a7102a035406986250c2e224207ac169170d029e05380d901020634133816902ee03e411240a7814e03660c6826709ea04a407c80f501b2010c09d8625038e224209dc18d09ea05a43e681bd107204a407c80f50fce0a3406c80430b2616342c2859710ca0b840f888e102e60f841a384670c4a12c444883670bfe18544418a23090103661338177102a0364055412982d208940c68865115204a409d816587c221c209dc07509ea06f441c81690f9a094c316888f031a099c2c9858d0b2e0f343128331112217fc30b86150a52071c0b981650276119c44184590355071e2ff80a981520bda09dc5850b2e20540b58173087204ec240412989ea18b44478005031a219445482670b26163405588ef01b20f840f8862511220db42ff81d7055a185c0bb817f088611f409441bd90ca0fac3b7416982d206320cdc4b11071064e2358192831b160c400417b8f9a05a6001876e82cf0c7c3794157831a001a089c1131541051e0e281c7117d04c60988006827f1edc00e877a81d300bc3b84071912621a4074859f00e101ce0f38072814b200c2ea88b3011501ce0f28b1e80a701cc02983e3014904f610883a8814b12cc12b85ad1582029439b8813026a095c2d686430d0e0a6422f82110c8903fe1c484d10ad10296039805303f2029205dc50b0a3e0052052c5ad04ae12cc09a80a500a601cc1e18830804b16d408786d50ca219cc01240ad81221382052c32d1532106a029c6350c4a0294376864304ae12cc343848f026a02b405d8157037a16b44bd80530cc6030401386f90d0a25e414040bb8216014e05d80a50dda1a1c32182570966123c09a86630182009c0568631026a12cc12b85ad044e055c4bd81bd00a502ee05d80a50dda1a1c14c845f0aee115c09a82570966190c33180270b5a0bfc37b86a90df21a1435988cb0452001c081863f0cca023c31284270c5a18c422d80ff027a223c1188800827b04f441d8bb710cd04f63fa8a2f0fe103fe44988050fea224205dc0a50dda1a1c2da80bb01a318b444240bb814a1bb434385b5017618d43fe40bb8176029437686870b6a190c12b84b3091e0acc2d6813509260cac14c85770cc6022401382ff0dee1aa437c86850d6602b403980e90c6204d42598257110603441f280ff05ea077c0ff89f502ad03fe2ea88ef01b2222c56680f10afa2d72074c287055a232c00340d19106175412b8153106a1364213886d0b762a8c42d817b0a6628ec1048413156d02ee05286ed0d0e16d4312888680a7014c0f440ad8966095c2d6890280e701cc05d876b015a059a05dc0730ee218ac3b784b304ae16b45608073017602b410881350966054c2d6822b0d0e0a64249845708a6040c3b2864107be2b843af40bb80e62d12056c2a30ee101ce25982570b5a2b0c017821104ae029437686f90d0e1a142da876b0b3a02b43ab80731696001c475863680e7095c05286f90d0a1bb434385b50ed602b43ab8759055201ca056c21112e625e415d82b5000e1dcc1188758814b16b412b84b30b8901ee1ca830280e709043b240418eca01cc020876b062e02943b784d100f50106020875101061d6401784bd015a02ec318859f05be1d5c5d185fa817701043a884bd01061d6405d82a917461d5a05dc0ad0b3e0294586876e815b020c3ac8489005e18c43b78625055e1dca04ec307043e) (ReplayFast.packedGroup 6 0x1b0a062c05907da01e42a7886080fb061c0c484828017002c03e8070817b090c122814b018d0166005807100b201f6228807983f200ba02cc059018a039c03c84b30f0901e602c80c501ce128c08d859d000e02f4507855700fa01e4091411b818a016459680e783de153c16c893b0efe12ec3c540db894e12cc3c540c580b2152406281ef0a9e036c25884a7147601a441a40db818a07bc2a7820500b2128c35a82d901b615a4045834f0b22002427740db8a92145406d8940818b14d406286b5040a016425180690ad2155c1a78ab701b712ec18040c5840a016425185490962129c51d80690ad220d41a780c5060101660178059023e0f8c073839f00f20cc41d386b50bae141406d85f50e4615f40c240e78d6a039c1d085050bae0d6c04580790cd214c418982a9050e15940fa819707c6046c5bf89d308a5049612e849e823f016407383a105520a1c28285d701160494001811f078604ae41887dd01ef097407b41258a0a175c04587c3001601c428285d70116039c14382a90742049428285d701161e1403480c51062104c43041258f861f744e888a506ad039e28280910bf6039c092812b005d0616282831306aa1f6a095c3a7078615942b484d90a61049628285d701160244092802f02ba1034430829f13c61f0a092c0e7023f14142eb808b0f09039e102802f01ab038c4f240c58a0a0d6c231859d0a5d01e61c484c5018901a6102844480b301e402c8069067a111c06d8287055200bc19e854f03d2269c1a7800b01c6008c1f184410862035458780e182a607cc5bf845281b716142c985f480f301a419e854f00b2111c154828703d20d3c03c877913a6084c33f89ff019307e43c24079801608142b48565099a122c211802e80d300bc0fc877c80b301a4017400b8a92049400580790a2a048402c838306d209ec4a0802f01c60f0c54a830108022c6a02cc0c900160d74225805881930494052c1ef0d0101e609285d5011601e434080a480f3175404581250d02002c03c82590baa291c1ae83c3070609ec03285650ad20cd4308869909b10296005839f0bfe175448380590afa0e0c27c407983ea2802031c4a70b522a72005c12500160da40318515158e01a60fc853480c709640058311120e15f42c085d5148e0eac1c1835f00d22a0c0e6811f066a128c0968565056a077c03c877b047a01d4031407980160d7c2ea8311148e241c0348a83039a128c2be8581023e04b41c183ab066a0ad42b281df00f21d041e185fb050e096c08880750cfe2a4c109818505aa1de203cc7fd0f1601d412d89d3152501a600583110baa022c523886100160d7c2ea831101160f0c2fd806901f22174143841f0fee20c412d84b10222092c0aa40698baa0c0a005c00b073e0e9c12c81f900b2188403440598baa185c30c857d0aa6241a005c1250016008c095833d03de1df2005c00b0c3214ec06d8258801717542f3854900161fdc16f80a504f2039a005c0c9024a002c0fc80e10d02008a005c0c9024a175400582e300d21a0416a8a47004617ec3e1886100f20a1c07c83a506cd002e2ea8059024a13cc287851502422b1c14e80e705aa09e43e1800b10c109e621e82790e5d039e2ea80690b8610f2064c62100d207bc0fc80230192039a092c5d50a66141404582970c26186425c85890afa13c44838277074e159409280688607022c034c0690fed0a5e188829680d701ac3c242978a66141414b85650706175413d82b51642241c2c0857d077e170a14bc3830a0a17541c2839f120e01942c0857d175909c605583d9152106163bb877f0f161dec14b8412816309ec12a40af8b9a1a4c381826f04e217a40c280b1015e0c0a1a5c5e300e108a603a825d16c9033e0db83a105f101c63b9886907521e4c1b180cf110e01c407fc29f13c5033e07f88930b3e033c14383b2819f0ea43c9836304a6084403883eb093e20f2038c41507521e4c1b184c300e204e4377897080e303fc1d48793019e20141b18253042201c207fc3a90f260d8c1298211045620a43a6854b05461bb437c86430d0e1a1445e89d10452221c0818a030c56033c31681c1100a103407f883d10d216841a58104882712ec1b3440189762ac21d4c40102a60d8c129862d11260ea444386310576153c20981390d12261c269850f04ce0814585856106e210941028267118210ac1d74425825a076445f88ef1345104e2698783050e153c2ce836304a60844114886902060aac4a643a990d218b44498659019e20141d483a1082612ec20ac3eb1079104e55883628753194c2cf85f70a0217e2027c4a1009d0d8e1b180cf10090d8e1d4879306c61f421d4c7d1075210043b943a98752033c316880511260b243b943a98ee61004209889104ba1dcc067880502ba0a7c085862d11260ea415481e10fd5104e3b985490cb210060fc886887a71bbc20d43b3863e17e4048894c875312cc25e84c3110e20f428786dd10d10e9625184a7096e12f415d839f066a159a1a9c5ef054d0d4626b8ba4842b03f412b40c381860f4a082c1c10e8503ae08282150cfd030e06180ea869716a458b8053026a018436c813d0d6e138c5c842c984c60e8420a88ef0592075c17843478b0a23120c8c19104360d42015c02b143e1cfa1a2c3a50ac50d0e1a78b8c86570814269826115b60772181c43f06a5))) (q (ReplayFast.packedGroup 6 0x13cc20581c709d2139c00088850f1620d4152827107be21b420d86ef0c5e1bfc3fe85e90ae217340aa8abd083e0b1c1b7400180160df40e384e709d2137c0a684f30816000415280ed076a2b7408889d481db002c1be81c709be13a42738001054a03b40e28271067a1dfc3bd8383059a104c3bb41c58b560a940a6840b15ba171427986ef022218f2061c5ab065a0c34061815480030534279800b0a920002076c00b06fa071c27384e909be053427985490c5e00063a4882510761e44138845907be21cc20b81ab00c603b40e28000876b09c419e878703de0ea213fc2e704fd09661c382590bdd0a0e1f488668477002c281837d0e02187c188836e83b71e4402987ce80bb076c02e817f00860d620a6c14d050608ec19043a384a61bea1c2c0d500160b1c1ac8169073e06c41014283829a27b41b2837d00160a0a1acc2d1059e019212dc25b13610b1626b838911b90a0e0fc841c84e3133419e83a907060e1406b85a68477094c24a418584a61f3a043c0a106960cf4043414d830a00ec0a6824d040a08ec16682f703ba0e1c12cc35d06dd08ee0c2800b03cb187c3b84185829a000c1bd418185ce0ea20a6c9ff04ba032207ec2e7059a0e92050c33d0b1e0cac18a808788ca118200dc01b080a0cd419e865307060b4413d82cf00ca021c20082cd058e0acc1d4802101420fe41b185f906621604230849b09461334096807513b21f0c2e28b610dd902862028335067a194c1c182d104f60b3c0328087059a028400484650022004c2278461093613340a640a18016101419e8653066a0e0c16882c7059a09ec1678065010e006c14180218b3e10842fb85050e3d006e2028335067a194c1c182d104f60b3c0328087059a0b1c1d4800b07420084266801b081e02842cf83b50e3e096407e82c48143021c3be83d70309021e28a83a30ac9006e01084cd0946101419e8653066a0e0c17482e5050e0b4413d82cf00ca10040e483a9083e0b34159835908060ffc1b18331003600140078327029a126c2cb896b09fe01d44ec87c30b8a1bb432186b307a20224043401b86b2002c05083ef07e625ac00d80aa817f1d4414e87568043101419e8653066a0e0c17482e507420b4413d82cf00ca10040e482cd058e0ea42b083730ace14142f880770e3e0ffc1b18331093210940a681e503020014010827112d61d9200fc0bf14a20bac00f823a884b11a44fd442385e20bd447782688843167c53e41c980160c7c210850f005a0adc29881c8882b000c3e444058c4a002a07ec0fd032d10062628ba4877309841028a30876309dc3ac430f8df21bbc34288e9061d0dee0fc81f284ef07cc1bd81f91666200412e800b03e6167c13b854f0ffa12f408783b112a217d21d8c6250ca509de0f9859f1002002c12e84190822212452288b304b214c419985f707621ff425e810f13c619fc3db821309961f4c13b862507050ec60168bb703910dee1d881f284ff0b541c1419f877207ec0cf4035806a0e92038c29305aa01c20d7c675035e17da042c59b010a09fa118c33306d60ea424d81ef066107ae0818111046207ac0a2837a87170e2c03f43f782760ad21ecc35d07050efe294833508b206aa1d9c35d00c90176300805c80e3187403843a98c2601c21d2c61700e10e0e30a807086df1864038436d870601c21b5c53d00e10da621c807086cf14fc03842d785ae01c2168c2d100e10b3e167807085b70b6c03842dd85ba01c21b1c43700e10d7e2a08070858f0b1c03842cd859a01c21aec53b00e10d5e2998070866b0cd403843558c1e01c21a8c61100e10d16305807085ab0b54038433d8a6e01c2195c5df00e10c562ee8070862716ec03842e78b7a01c2149c5e100e1081e25482e6815f0a4c057413d84a204f205fc207017d026e10f809a860716cc18a41b986b606e203cc25d00f106fe001832a80e706fc03942ef8b66295a0d5c5b303550b8e0018b94807b084c01e40bd899602f2169c5b305a503ae12e80ea85bf093c1b7422d8ada08b215bc59d141d08de2cf82368497096c12540ad801602b214ec25d12f10a662cf83f684e70944139423f840e0d42069c0d3047d09162eb8244818b118c062418788da061a14bc3a1053109e60e082b68177070405d403984c600e212cc505062508e600a823883e707cc3fb424b84ba094c09f42458a122bfa0e1c5f9087a17dc0e78680803b00744f483cd066104f603a86850ca204f20c5c1c30315058e1b48070805316841ad842e804f009c01481630e3507ce17081f30c6a18bc11ec00b10cd07ce319818c83df0d7c03841e983f2218206ac20501a9077e1b68070839b164c49441cb839618d400586331105072e3178884829718940a541c985de157a062c1c9055d026e04d83b5039502662d0891706460dd412785390a6224b41db83e908ee0e7c2ac806503f20f7c19880c509961fbc4c780990397101404340c58dea09a42c380c503b9063e0e5834510a506261aa84f0830f28ec589888e815b0aa4056878c8297002c24841238436179208fc00b1075046e0a5849681cf055c2f7828080f313045944059831e13c2005c02f00f2002c02c825304ba031e3c280030f8503161b588d080b301641f6800b078601e40f4854f053e031408880c709ca084c33f84bb1061031e088829f0552044c2fd84f3165a) (q (ReplayFast.packedGroup 6 0xc541b58382825f103417a82d1025e0d62037c1e9032a01bc03341e98f0a08ac4ec8067097a043c15187d4825f0e7c28983f70302058c56340b181c6098c16682f705e60b9c0588169055a0a4c10d891f02e60ec409741df867a0d640da41cf841607b41b68095072e03f20e6c1630749072e2d585ad027d06560fc875082e305c41bd862f01d105ce173829302ce0b540b9828481db0c541ab80ec82e30dec3ac415986ce05620b3c29304fd056e14982d707b1019e033815a82871314200837305f5027e166826100060b9c06e85ef028623d412181cd043e03f40f7809e80b70b5402d40b184c605740588169012a247a06dc26304a9034610284cd0645019e068806703961ff2033c15b0c4a1dac0ad80db00ce01d439f800304ce0f443e481df0be617c443081670a92006c102851514760edc1f5883515ba0f842e283cb10da1bb437b830b064e0cb43548171067604b41ca824682cf18c4441415b83d21daa0a5c2c70705036e3b5814b13a6056c3c5825d01b6059c15481e10fc5059e3c580db0296274c0ad8aaf0f92057444181670c62038a0b3c15d1106098c17986230599052e03383a10295056e14f828700ce052e0e7819507762ada033c075029621842cf85a502ce1f8c033878b04ba0a7409c86ef0b8a036e47880db0035019e3b588610b3e16943f182130296175c0b3829f01160f4413386311106006c102828f00ce0f84436406782a60d6c03a881b0e7e18942e2867f06ae1bdc08181070aca1aa43a58393106a0ebc19680670c7e056c19f428f8946036c56e82050006099c14781ba85130a242b0414b90c2167c1da8ab7083217d4329814b0c46220a0a5c8610b3e0ed455b84190bea052c32943d184ba094c20a878a878b176458143bb884221821dac5d9077617d420888608763058c07e437d84f622e21bac3510045060601181810ac90d2617a839b0ac90ce6294805306690c8e19a856706e60e7c17d424b81ca29e20b9c2270485055e14982d702ad00ee125803a82d7038c021835905ee081440a81f102e605ac1b6836f1446127457c831507490c3616682e707050c261e283230fde299a04ec46302320abc04e81fa85fb1d5c109887885f70cf419a8359050702841064271867a0dac18a818909350966127833d06ea074c1b58315047b118407683308477098c05e80df014e082a0ccc2cd017a037c1318199014e0bda0ccc2cd00061e4412e80bd01be098c0cc82f28323082417b40bd8e46064405e8867041e000c3c883eb024a20ea05ec86703f202f4118c631111d06d6106838305ee0d7c0da420d866a0e0a05ec4cb04c610343128335059a0e0c17b859301be02f2105c2cd05ed064653a829f051a06443f4415782ae09f20fbc4bf10761dc41f5886683ab084c10887e904161f3a0e3c0030ee107160fc8866829b002c3b840c3829a002c061837d05b210720a6c00b018606042a48187110a08340a684f3107612ec14f8b6e8303187c008415587621dea061c0110c3e0fa411e40af82d201440ea839f04050046000801107860fa43b24011815e139c00840af82aa0fa40f9800102aa0ff41fc836f03020e2400582c501860b441ac827b0786159c134834905f202bc0d8807e82ab00041c481550ace0714104827b06b20db41b741c580020b640f94155801605540e28b2f0eb107161e1800082b30b9c16d838282ab000426b855d002204ec274800b01860f0c057406b80d62182061c5ef059e0962057c0af059a0b1c134816905f102be17b838305ce09a2008c00106fa0f0c56340018002002c2a480c306fa0004281815902aa0704057889b0efa004c008830907be0a944a581c5005a021a0e2c1550002140c0a6837d09e6102c20d86ef0c5e1bfc3ae85e9047617341638a5a815f0df4000850302b205540e0814d08160fe41fe83e906960dbc0c080ed101e1ccc0f982b3058e0d6442e87dd16fe019c20d86f1015d0556000850306fa002c2a485290aa2155419a80c302aa056641883e90601055628181c1029a0df4279840b0542055444d877d00260044184852b07be040c4a588f307a505561fc83fd07d207cc07e87c300a61e143b28267070a0952061c283030d0006000886106fa030c2518add097624ec19a80a104e21dfa061c001018620c209bc32b062a0c02061c00b0002219c0a684f3081601d42e286ef11d21bfc17e8155061a1ccc06184710222042409b83f5054617a42e48482818713cc20580c282ab1bfc47484f3081611bc061c56f054617a2000c00b029a0df427983e9000224ec061883b0e02083444284e909ce043407688730b56286c2e2833d04621bb437c86ef075204b4359867311d2107c0ac8a2908ea0ce44da40ed83de0c4c1d440c3800224ec0a684f30816030c15280ed07be07dc4ea886c81db030c000893b029a102c219800b06fa030c0e384e709d2102c0a68001054a03b419e8383127618bc3fe82cd058e0382076c93b09e610cc41a841b0dde1bfc2f485730249030e000893b07d20df409d8ab7054605341be83e90012004c1ef80110dd216ac2e286ef09e6102c087863c80030fa40a6837d09e6102c000813b041a2adc004801300220c0436983df05f61ba425d85ab0b8a1bb437786b311d21bfc15185e90b8e15bc2b885c90b9611bc061833504e10006005814d06fa) (ReplayFast.packedGroup 6 0x136329830d00560fac432402b86ba00d2012c33713b2019c08685a9094e0a7c012871b01b5009603388bd004a19f4343802a8073006401882bb009a0b9c01c404d80ce129c55887768073057401a835d02b60c343298168806b098c16682e711de064401c8064804b044410888bd04a20094588867d0d0624f4321864f09ee09cc4b780c100e500c603380190006129c03383eb00990066008863100c61d6400880630c5a200c036801100c600643f88067097600c432981f3014e0a1c2e18111155e1edc173826507c2086c16a803502e501fe0d280b904e90066008863100c61d640318011166601b400a80310022194c00c833d066a0f94045823f0752027c06b806505ae16fc01dc5c30bf1006603680150ca6018c023803101ba093401d825b079a0b9c0d1807f074a0e0c1ae8357003201541b485b10eba161410d85c3073103760318067094e00c414f811100da054c0e583370e42036e18785c4818724e40bf407f806201b416e82db003100fe01f87bc8063004431a803100da004405b8759002a0484329815301861edc09f82e7079a07cc2cf807e8187005409088e10ca608ac0f9859f046e0f142fa841910920d5c0938565075e0154456838306de0c4c20740b78c620042036c06d00c61dea053c59f0bee1084459409f866a022c13683a881170cf4106406f85ce0102036c0630062019c3ac806f00d901fe2fa884906ae0e0c1d482dd01e101be329825d053e07cc2cf80ff0f6e01bc27984fb100217dc2fa85c310920d5c0b3406f943609da036c03100ce12f412e810f03e601b414380f903c21f4a036c6530b3e06ba018c03100c718d4008403196660046008802f03f20044005806702e200c4031802300d9007e1d38311003d01b601780e3019e000c0264063802200bc0fc806304ba1e12031c067002205c403182a909ca084c1d081110016008c143867e80c700c4008817100c6194c17981d706de0e0c1c3892e80c705c4008835901ca00c417c82cd0ca610f4008800b004605c40538067009b2ac43e14031802205c40188267005d00f640a836d074900c600881710062098c0174031802200bc008806302e2038c04f865300ce00f401883a4807b093400586530b1a15f419e804d050e0aa4272806d007a1f32036c24d001601b410b806f01160aec279893c809b10f42fc85f7014a13ac03f403183f21f0c033801102e2018c3298383009a0aa427282170016008c018404d82c60db40b880630022002c01180e3013e194c033843d009a12940618585068e09f405b800f03cd030e2d283990379027e008865302e20e8417a81ed06da0e942be81c2809b0134272407f8f8601b6126800b00da2194037c24d007901b63f38a610ef1018e0b880110016008c32982e5087a0b1c03384e50f86194c21e804d842e00c63c2810f051a114a011c067096e08e200fc0e50406008c171837f00a100460f4806d02e20044130809f0416081410e4011806201b40b880670c560054102804d0022077412a82f700be0d741b7839b035a08142b2836f02c60fdc00f401180ce05c4036862b002a0344018824d00c605c41338205002217bc175835d06de0d240b1813b003f04a4563401182e2019c02684e5052a1734133806902e208141268267003e0dbc061844507120044011401f82e203442d48067040a01bc12685c50dda099c14084e5083e007c1ae814f0d0e1acc3b387550ebe1f5c19688b1045e0f5200fc36d02e203440d18267049a0814032839f00fe030c16c801e8187019c3b383bf0ebd01fe15a8567036205d403f406987be1d92026c20501a201340348255018501360688267009a030e26e875480c713f4088806280d306dc158404d85260f6c073828104fa03742c681cd01b500c6033806d02e20b1c1688359102a0394097803109fa0a94315801501a201bc1cf85a90046102c55e85cd0bd21c0c37885c5049a05a41254031825e05c41ac80e500da0b4440a82cf059a0b1c159806704860344037839f030216a422c8023068a0d541ab80c300d215a4018816f01ea01341f189ed0f861714376864309ca085c31c8b83046901361258815009a0fc207ac3e907920d3438f404d81ca010c0fc861b0b46013407a871f02ee0fec07d815082df030c1598067049a0b94272816f0b8a06e42e6829502f61bb40c1819d0d1e09bc1f482170f85090e10e806c825f05c41ac806d058e04bc12581690485091e40a861b05c60e04028424380da0d440b18171043a0b4440a8359073e159428983f7070a2b1a10ec62b002904be0b8806d00ce0b9413382cd06a20d6407287550c56005406884dd025d075e17982f101ba0b0a0a7c35d0589036e14983db01ce0f3a037c4a3094e0c8a036c17100de01b406d80e901621f3a06dc06d00ce036c3a8810d097a13f44ff82a10d85036e036806f02e2036c058877681b701b403382a5021a12f427e80bd84ba1b0a036c06f02e2036c03680e90f9e038c17382cd04c60bdc05381ed03ae02f401cc0950072053c10e8b0e81b71ddc3a882e7059a098c07181ce80db01bc0b8806d0eaa0b34315876f01b617bc1ae83e706dd036e0338171059a043c315876f054612f415382fc80db05c4033806d0c5607e43e18865081a036a036c4bd058e0b343da89d9051a01b2037c06f03d307140744195867a)))) (q (q (ReplayFast.packedGroup 6 0x69c0a980d10c560aea00cc0190c5a04ec03180670311018e098802d00520cd403180a10695019e03380d8803318b409d81170542006405c81238c5e055205cc12301720f7c19840b982960cf4098806b0172118200cc1170c5a04ec00c81a780ae036200cc1230296034400c41898c56063208bc07d020a0366315876e80c7036408c811d067a04c403e86f5060a045c05b80ff062a0dac0c48062827707440f240df853e274205cc14b026201f409d80df09ce02e40e9416b913e05ac15d406780fa05d4033416b913e0dda008c16b002106961848010833f067c00841a38392004204ec09d002100a60148010818b031400840ad815a00420c3c187002106861228010833b2c9c008401d803a00420cdcb0b002106661558010820b04140084191868600420c7c1bf0021036606c8010823b0474008418383f6004208ac1150021001e0038010830309e4008417f855e00420bdc2df002102ee05d8010823304640084175844a0042080c101002105860b0801082e7112400840918122004200bc017002105c618f801082df0d040084169849200420b2c1a70021057e18d801082af2b54008414f840200420a5c4c9002104fe46a801082770ca40084131849e0042097c747002104b615b8010825322340084127898e0042091c547002104861488010805b00b4008411f9556004208bc2410021034e069801082232bb4008410f873a0042086c81f00210426504801081ff24b400840fb83fe004207cc977002103d6519801081e3153c00840ef94260042073c82b002102ce059801081cb257c00840e18a12004206fc4850021037623c801081b711ec00840d7822e0042067c4d1002103060cd8010817b146c00840b9863a004205bc47f002102a624080108147121c008409f88c6004204cc1c10021025e2698010811f143c008408b8b3a004203fc317002101f62d0801080f70cac1d84077802216841db812280e7004419e824f0b4200b40e08335020a00a40c78496804b0cf419a8025009a05a200cc011049e168400c406b80220cf4127802d00520cd44ab808680cf004416c802d0382103404c856080af0044127802d00520cf419a82fb0142125c23083a900ae0824200885306620d8c2954019890a0c7412c401180320042025c24d13b2033c0c240118022012c30f886700bf002c22a404b83f20044024c61f01d1010e08f8838807f0aa453140198c4a004600c862d002100ae1ed82c70526054c206833908460e0c2c68156804700d4015805f061a00fc1b7402186ba158200cc0210032004403380230096010c3b8810f04ba12f402487cf04c604c43f48213051a19fa024c10f097a054c11582110092114c14684e50c620a4c163808b111d01263b880490c960f8443940498ee20fac41d40438046012c00c87910086071c0c2404380320084011804b00ce00443b880490f221dc40db80430462099c19a84cd06e607ac02a82fa80871e443b882670212040c00187cf042201d44128749094e01ac41d89710dda190c343863f0cca010c0968097011d010e13381b702ee010c1ac80a880d7057c11840498046012c00c8067004200443c880030f9e099c09887e9051a078c09c86ef0c620aec02484a712e1018e19e833306d6125a025c59f004200641d084210ca617dc05b8a1c8047219c3b2806300320084011804b05920044035801b00e318c4432406b80221f0c02985290c620064010806710ca01ac14b828d009a1392031c01900421e14011c2670045012e164824d13b2008e06781fd01be0d62010c06700420cf400c80110222008c14f804b097a09743168631111e0cd402681e109c9012e011802100320044033806300e20aec316804b0ee101c6126833d066a01340b480250ea227b416683b880c70a7c0888631057618b4024c79100c607540244063866a1e4441d820502850136149814a809706640c24023853e008400c801b0046194c0338111067a004402581530c6221942cf80bd09e617d42d289f309ca0ccc0ca836b04260b3416883a9024a09c4078832f1071012e0088631057500fe2c9832b0366103a018c40f044e01c2010c02100222d140338021094e01bc5588754804b00c417880ef05e5008601280190022019c0108631007e04340a985a904ba18b441d822907821bb437c86870ce60e443e78063111d00fe01f862d0f2100fe00184a715622d22010c0110c62008403381530ca60064012845904ba00fc18680390a5220e443281ab02c900fe033825d094e0a7c0a9801900d6167c50d8a8d01c100e6329804c8043019c00c82bb094e194c5588021009a1dda010c0670022006401282bb094e2ac4329800304ce08143e1859f053200fc27983c50bee1bec1ab8565075e01dc02a80df0d3200e4010403f8032000c15d81a116fe019c0088025094e139401f8ab10f861ee417082cb053e04442d4845908e21b04365868f0d661a1c33c802106260bfc196830300f601f40d2807f009615c42e88207071d008600c8653053208140d082670006008403982d106b20b3c17480430f76001400780a302a205da039c653119a1a641d98382807f129c3bf8ab1007d01b60fa82f6809b00ac18640398b121eec278800f04ad00c6168837d06b100960088631002200640188039004a0134040806385ce00d40ae815b02d1) (q (ReplayFast.packedGroup 6 0x6c5bf802b0b722d8c229402b811e03c403382050ac20d5c10c40238c4a2d14015808100120b341318003004500ae5a2862500360204020802b053e18b441d87cf0f220844092402b801218945a2801b008216e44ec862d0e92209441d87cf0f2225c4108813500561bb437c86f70fd2190c34286a9051a25cc1c6813d006e0ae2022c009162e014c36c81470a590106004801b04ce019c1028041089a0d7447740418012006c1338067040a0bdc226835700b900b6133802c807700243598687071e15d4169402f80361d7a016c00900360054033808f01e208142b483710875008600484ad0f8608443c281350075006e01783c30c620024017801b000600b41f586250072219200dc02f003618c40108009005a001c14f87c315fa1e12010c0150012033c016808f04ce011c10282890375006e017802d0036001c318800900421f3415d84b300d500be016802f0eca2d1c00dc07f005a033c0b8808b011e0a6408f83c5003500ee176867113bd00d6071800304c60b3405882e7039d00b601a802d078500d63b282d9005b18b443383eb168900a600482cd04c6000c036803480430fac190401d84f60084032401b8b1200662c78597013e28da009c4e70219002600481f3003200a400480130076006c003822b053e04ac063401b8786007400381270036098c0b8808b099608ac0048131053e0104166802d01fa23bc1f281b500aa103c203820f007f00fc06340418036002422a403b82e2022c26580090262086c4cc82c10552021200ec01d008e0592016c4cb02620d7c08d40258b0a087c0c180a2803300240f98019002600b401d8007053e2dfc012800b00121e1401fc07910c900f60b8808b017a193201dc08b05522e6404880a4804b001c19e817101160024098814b004a04b42f7803d007e0b441ac8815008200ec08680e10e3e0fb40b185f905ca04441b083bd10ae0582020c15f00a201141c5403f867a05c404583a5032a058c38f403d82e20aa4163803d05e900ee06b80f8805b0064009800900bd00a600c802f00270064004801310ce00240f9802d005100c613382050322035412a8157015d00b60168031007615fc098833502de028201dc33d02620cd411e4019801207cc00c801b001201c2018c127066a050c087820905f500a63158864804b0cf41af804080330024316886680270f74004c01903f2002431280570062004c0148075004a05c400c826307c203f420780cb00aa077a014c4cb02e201f41db84110da2058410f819d06c1002600c81f90052016c19e803f002605c403e8083066200ec0398063083201dc38f8009009a28da03bc13101c209c2031c07300b6004c01f833d00fa018c2cc80770c6a005a03bc1710bfa03d405e8a3680c701cc041805b002600ec0148331067a05c403e8063079604c407f80dd04e101ce041805b002600ec01f802906620cf4012817100fa0edc2088161033a013403185c30bfa03744b540638262018a01dc03f00b6004c041802906620cf40b8807d0262052c072812908c205041b5830702c200ec07f812f017a013438f403b80b60cf40098131029603940148083066204a40a0830702c200fc012817100fa1044382803a809b088411186350dd500fe00c81f90026009400d805b067a00a4039803f02e201f409880830662013405e80e10e3e0edc20883cb01ba018e2338425010d013619e801302e201f409885f5160a018c1388419146d00fe170817100fa09ac15482c70b4a013401f84a5035210841cc8b2b0da60844068407380260cf400d802502e2006403e813107d6052c0728113066204b4233805108c20eb40ec820306d60d64032871f06d20e92031c33d004a004c0b8807d026217d458285f708321c7c1b58195042a13c202dc1d100310096009811502e6006401281a303f200c6318818c804b001c009c13b004a00c4009807502fa055402b8b3680530f8400c40138062009403a813b002600a414d8b3702a900a619e807d02620cd40168029013204143718461014205fc04e80630609004e19e807d0262086c03b82930b36004c062817f01820022018c01903f204ec01282cd00b601d403980310c5a223c3c881f70fd209740858213051619fa02dc33d02620cd40168029050500c6166801907c2098c19e8131043601dc149805b123e024c04a8031019901ce012813b003218b411d4041828a04fa012c0250081015e00c83eb00ad0096012862d0c6a200a02bc33d003204c419a802d08c20f84198402580e604ec31682310032015c133802480e700640fc8097027608c403e8175024201ca04bc2bf0031021e098846714ba1182041c3eb003101d600c83eb003901060fc8019803201040378041003201f43b8825f09960b34315876f066a00b4106817b0141004e1db830701f6052408c81930025010600c84cb00820792031c4cb00fa04c40b980b70662026c07f4019810e00bc00c875500ea27b410880b90ea2025c0d1816b0b8a1be43428063000e020c3ac409782e6025c08a80d1853e01e205cc0b903462d1a05cc131029603940a7810102d21bf204bc07f02e625ac0c3408780321dc2035c2bb053e08445944063853e277a00bc0170f6d00662f3813b003218b40314067812e0052031c2a100c6048c0a582d9043a04c4014833500d6021c076833080c7) (ReplayFast.packedGroup 5 0x102400780b48003006c021800113b200c401987cf00161f32019c009026a014c294802707c621cc005887080630aec0058790802b008c00e802b0c560052016c1f9018d0056017800113b20054064866f001100560178009005a0acc00d80010b72005403086430dda04ca016c01b002a00b4017c1f90f8500b6004813500a614a41b7816303de0db405d802d1072009c438402d856a0e7c1a78065005a009c4a5809f062a0162016c1370602027c02c401581920006071806704ce00540008898804f002425885a908360cb437682ef0c861a1c116823317220acc2ba837906dd007601180e90c56006c011802b003a054c4ff8027054600bc016876e805f00242d484b30b8a1be4342815313be1d7c05f87650aee059c1ef852903561d9a016c0090966006c15180eb0b52171403d822b0df21a1437686b30d1e1d6c05d802d0ebe1c3c3b2875707be084c2e681e30ece040c196802f083e00ec1ea818b011a09d2017c2cd06de03f41ab858f01fe02ca016c2e7059a00b2013c009004600ac2d4801d02a627fc25985c50df21a14134802716761d52013c009003616a425985c50dda190c01386f90d0a1a1c3ad82a30ede103415883190eca1d7c3aa804507be04d422e8b910ecd00763a882bb0056008c01789ed003900be00d82cd031d007615d82050046019c0c8801d005e01a400485a9096217143768643004e1d5400485a90962171437b86a905422abc08181070eb61d943b3807d065a18fc0cc8655158e24cc1f489628003081400d8359073e066c2b3800106e9007615d8023005600743a8402d82b60d4a00ec09900ce034c0c0811d073e0d6400e836d074a163c2bf80a88057008c01580370c3e188c00d8043005a00c444780ad053e03dc3f3403180120974005803107c60574439828708361bb409286b30d0e15dc2bc82d30c060e3a018c00902a6076c3e7860500c21a2409c80de805b001c0e2402b804600ac31180310c46001c15d802d0012103404c806701a6000c133811d006606441cf804f02f100de01180488057188c01540318576002c016800b00ce00c2016c61f0f2100ae011861f029a0aea011c6310012008c312800702e2006c015802d0006098c1668039061a0aec41c8529053e0974092820f0aee06cc0d58870805b00240118007005a0aec3e6829f15f900b6011802b005a189400381710116006c04785a50bee0a1c5bf80370f7a04943bb40378012022c04785a516fe05c42fb828701e2006c2dc8007006e0494229878502062c1414c86d3078e042201bc00915fa1dfa015c0230c4a01bc004802302e2189404580070ede023c2fb82870b4a))) (q (q (ReplayFast.packedGroup 3 0x7e4010400b801220ec0ed879110e614a409a8026800b0024011802b003a0054000854901c6099c0088005058e0b441ac82cf102a030c00781850096022c0b8803d07c6007c2fa80e1048e288c06d83a30756002a007c00904ce00141ac824b050e0b4440a82c716fe0acc0088153000212b4016800904ce16a433f85c502061bb415e8176800b0024133801100021524071801b05ee0bcc0db881503e20a1c1b683e306de14a45208a21144607e404f835b06ca0c541d2858d0afa04340b680ef064a00140558089019a2dfc0078253007d003e00484ad0b52006c2e286ed00122174257883080170ea40bb858b02a2) (ReplayFast.packedGroup 2 0xc07883c505ce21240d2809f033e00940734003800205c42a48017014d00060048023003600ac00e80e30002000c014800d006a00240718263041600a403d82e70036022c0b8803d03f20c3400c801314410006011801d00560054000800513b2002c1f180068017008c017801c800f006c0058007053e)) (q (ReplayFast.packedGroup 1 0xa003c0070c5e03a431a800780021d62002c001100205c404780a701e20f1400b884905ce06941ab81590212059c0d080f3032d000e000809902e2) (ReplayFast.packedGroup 0 0x3000207ca001c00703f218c431a8001031a18b44018625000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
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
  intro h10 h14 h26 h60 h64 h108
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u26 Z2950 26) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4075,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1224,(R u101 Z2316 101),Z3211⟩,⟨⟨(R u65 Z427 65),Z4153,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1497,Z2589,Z3566⟩,⟨Z859,(R u37 (R u1 Z1678 1) 37),Z2773,Z3875⟩,⟨Z1022,(R u101 Z1941 101),(R u121 Z2932 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4095,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1279 121),Z2383,(R u64 Z3268 64)⟩,⟨Z545,(R u26 Z1518 26),Z2646,Z3641⟩,⟨Z909,Z1757,Z2799,Z3909⟩,⟨Z1083,Z2052,(R u121 Z2980 121),Z4006⟩⟩,⟨⟨⟨Z183,(R Z4115 u42 42),Z183,Z183⟩,Z1388,Z2434,Z3321⟩,⟨(R u7 Z722 7),Z1580,(R u60 Z2665 60),Z3775⟩,⟨Z947,Z1845,Z2850,Z3928⟩,⟨(R u7 Z1141 7),(R u108 Z2144 108),(R u121 Z3040 121),Z4040⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4134 u42 42),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1425,(R u121 Z2516 121),Z3388⟩,⟨Z802,Z1606,(R u37 Z2703 37),Z3826⟩,⟨Z1000,(R u101 Z1898 101),(R Z2907 u128 128),(R Z3949 u12 12)⟩,⟨Z1183,(R u108 Z2253 108),(R u121 Z3144 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4081,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1228,Z2325,Z3251⟩,⟨⟨Z493,Z4158,Z493,Z493⟩,(R u26 Z1501 26),Z2593,Z3574⟩,⟨(R u26 Z873 26),(R u101 (R u65 Z1704 65) 101),Z2784,Z3881⟩,⟨Z1032,(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4101,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u26 Z1310 26) u58 58),Z2392,(R u64 Z3272 64)⟩,⟨(R u108 Z590 108),Z1530,Z2650,Z3658⟩,⟨(R Z915 u90 90),Z1763,Z2806,Z3916⟩,⟨Z1106,Z2056,(R u60 (R u57 Z3001 57) 60),Z4010⟩⟩,⟨⟨⟨Z189,Z4119,Z189,Z189⟩,Z1392,Z2465,Z3327⟩,⟨(R u71 Z739 71),Z1584,Z2677,Z3782⟩,⟨Z958,(R u108 Z1864 108),Z2859,Z3935⟩,⟨(R u71 Z1158 71),(R u108 Z2155 108),(R u57 Z3110 57),Z4044⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4139 u42 42),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1444 u90 90) u124 124),(R u121 Z2529 121),Z3488⟩,⟨(R Z806 u78 78),Z1635,(R u101 Z2734 101),Z3840⟩,⟨Z1005,Z1905,(R Z2911 u128 128),(R Z3953 u12 12)⟩,⟨Z1206,(R u108 Z2262 108),(R Z3183 u58 58),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4086 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2361,Z3257⟩,⟨⟨Z520,Z4164,Z520,Z520⟩,(R u14 Z1508 14),Z2618,Z3591⟩,⟨(R u26 Z882 26),(R (R Z1737 u2 2) u42 42),Z2791,(R Z3896 u12 12)⟩,⟨Z1054,(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4105 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1362,Z2412,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R u14 Z609 14),(R (R Z1551 u78 78) u90 90),(R u60 Z2655 60),Z3689⟩,⟨Z921,Z1813,Z2833,Z3920⟩,⟨Z1122,Z2064,(R u57 Z3012 57),Z4015⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4124,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u26 Z1396 26),(R u108 Z2472 108),Z3339⟩,⟨(R u71 Z746 71),Z1589,Z2685,Z3787⟩,⟨Z969,(R u37 Z1876 37),Z2886,(R Z3940 u12 12)⟩,⟨(R u71 Z1167 71),(R Z2193 u44 44),(R u57 Z3123 57),Z4049⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4143,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1470,(R Z2563 u58 58),Z3512⟩,⟨(R u65 Z840 65),(R Z1654 u128 128),Z2748,Z3860⟩,⟨Z1012,(R u101 Z1933 101),(R u57 Z2924 57),(R Z3958 u12 12)⟩,⟨Z1213,(R (R u108 Z2273 108) u124 124),Z3202,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1253 57),Z2372,(R Z3261 u128 128)⟩,⟨Z531,(R u26 (R u14 Z1512 14) 26),Z2642,Z3610⟩,⟨Z897,Z1753,Z2795,Z3902⟩,⟨(R Z1072 u69 69),Z2029,(R u121 Z2944 121),Z4002⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4110,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,Z1366,Z2424,(R u64 Z3288 64)⟩,⟨(R u14 (R u10 Z657 10) 14),Z1565,Z2660,Z3752⟩,⟨Z935,Z1822,Z2839,Z3924⟩,⟨Z1126,(R u121 Z2100 121),(R u121 Z3036 121),Z4036⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4130,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u26 Z1405 26),(R u57 Z2490 57),Z3382⟩,⟨Z790,Z1595,(R Z2694 u124 124),Z3821⟩,⟨Z994,(R u101 Z1891 101),Z2895,(R Z3945 u12 12)⟩,⟨(R u71 Z1174 71),(R u108 Z2203 108),(R u121 Z3137 121),Z4054⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4148,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1476,Z2579,Z3534⟩,⟨(R u65 Z851 65),(R Z1658 u128 128),Z2762,Z3864⟩,⟨Z1018,(R u101 Z1937 101),(R u57 Z2928 57),Z3983⟩,⟨Z1220,(R u101 Z2304 101),(R Z3207 u128 128),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1225,(R u101 Z2317 101),(R u64 Z3219 64)⟩,⟨⟨(R u65 Z430 65),Z4154,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1498,Z2590,Z3568⟩,⟨Z864,(R u101 (R u65 Z1692 65) 101),Z2780,Z3876⟩,⟨Z1023,(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121),Z3989⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4096,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u121 Z1280 121),Z2385,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z577,(R u26 (R u14 Z1519 14) 26),Z2647,Z3652⟩,⟨(R Z911 u90 90),Z1758,Z2802,Z3910⟩,⟨Z1098,Z2053,(R (R Z2998 u90 90) u124 124),Z4007⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,Z1389,Z2435,Z3322⟩,⟨(R u7 Z723 7),Z1581,(R u60 Z2667 60),Z3776⟩,⟨Z948,(R u108 Z1846 108),Z2855,Z3930⟩,⟨(R u7 Z1145 7),(R u108 Z2145 108),(R u121 Z3041 121),(R Z4041 u42 42)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4135 u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1426,(R u121 Z2519 121),Z3390⟩,⟨Z803,Z1627,(R u37 Z2712 37),Z3830⟩,⟨Z1001,(R u101 Z1899 101),Z2908,(R Z3950 u12 12)⟩,⟨Z1193,(R u108 Z2256 108),(R u121 Z3149 121),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1229,Z2329,Z3252⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,(R u26 Z1505 26),Z2594,Z3577⟩,⟨(R u26 Z875 26),Z1712,Z2786,Z3883⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1341,Z2406,(R u64 (R u60 Z3275 60) 64)⟩,⟨(R Z593 u74 74),Z1535,Z2651,Z3663⟩,⟨(R Z916 u90 90),Z1765,Z2807,Z3917⟩,⟨Z1107,Z2057,(R u60 (R u57 Z3002 57) 60),Z4011⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4120,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1393,(R u108 Z2466 108),Z3328⟩,⟨(R u71 Z740 71),Z1585,Z2679,Z3783⟩,⟨Z961,Z1867,(R u64 Z2867 64),Z3936⟩,⟨(R u71 Z1161 71),(R Z2168 u74 74),(R u57 Z3111 57),Z4045⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1447,(R u121 Z2532 121),Z3500⟩,⟨Z811,Z1644,(R u101 Z2736 101),Z3854⟩,⟨Z1008,(R u37 Z1906 37),(R u57 Z2920 57),(R Z3954 u12 12)⟩,⟨Z1209,(R u108 Z2264 108),Z3192,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4087,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 (R u26 Z1242 26) 57),Z2366,(R Z3258 u128 128)⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1509,Z2619,Z3593⟩,⟨(R Z887 u2 2),Z1749,Z2792,Z3899⟩,⟨Z1056,Z2011,(R u121 Z2941 121),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1363,Z2414,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z637,Z1553,(R u60 Z2656 60),Z3716⟩,⟨Z924,Z1814,Z2834,(R Z3921 u42 42)⟩,⟨Z1123,(R u57 Z2076 57),(R u57 Z3013 57),Z4016⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4125,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u60 (R u26 Z1398 26) 60),(R u108 Z2479 108),Z3341⟩,⟨(R u71 Z748 71),Z1590,Z2686,Z3789⟩,⟨Z970,(R u37 (R Z1888 u5 5) 37),Z2888,(R Z3941 u12 12)⟩,⟨(R u71 Z1169 71),(R Z2194 u44 44),(R u57 Z3124 57),Z4050⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4145,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1471,(R Z2565 u58 58),Z3515⟩,⟨(R u65 Z843 65),(R Z1655 u128 128),Z2753,Z3861⟩,⟨Z1015,(R u101 Z1934 101),(R u57 Z2925 57),(R Z3959 u12 12)⟩,⟨Z1215,(R (R u108 Z2274 108) u124 124),Z3204,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4091,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1274 121),(R Z2377 u78 78),(R Z3262 u128 128)⟩,⟨Z535,(R u26 Z1513 26),Z2643,Z3619⟩,⟨Z902,Z1754,Z2796,Z3905⟩,⟨(R Z1073 u69 69),Z2035,(R u121 Z2945 121),Z4003⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4112,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1379,Z2427,Z3317⟩,⟨(R u14 (R u10 Z659 10) 14),Z1566,(R u60 Z2661 60),Z3756⟩,⟨Z938,(R Z1839 u44 44),Z2841,Z3925⟩,⟨Z1128,(R u121 Z2102 121),(R u121 Z3037 121),Z4037⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4131,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u60 (R u26 Z1407 26) 60),(R u57 Z2493 57),Z3384⟩,⟨Z791,Z1597,(R Z2697 u124 124),Z3823⟩,⟨Z996,(R u101 Z1892 101),Z2897,(R Z3946 u12 12)⟩,⟨(R u71 Z1175 71),Z2207,(R u121 Z3138 121),Z4055⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4149,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1494,Z2580,Z3550⟩,⟨(R u65 Z853 65),Z1659,Z2766,Z3866⟩,⟨Z1019,(R u101 Z1938 101),(R (R u57 Z2929 57) u58 58),Z3984⟩,⟨Z1221,(R u101 Z2307 101),(R Z3208 u128 128),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1226,(R u101 Z2320 101),(R u64 Z3220 64)⟩,⟨⟨(R u65 Z431 65),Z4156,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1499,Z2591,Z3570⟩,⟨(R u26 Z866 26),(R u101 (R u65 Z1698 65) 101),Z2781,Z3877⟩,⟨Z1025,(R u37 (R u7 Z1971 7) 37),(R u121 Z2934 121),(R Z3990 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1282 u90 90),Z2386,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u108 Z579 108),(R u14 Z1520 14),Z2648,Z3653⟩,⟨(R Z912 u90 90),Z1760,Z2803,Z3913⟩,⟨Z1101,Z2054,Z2999,(R Z4008 u42 42)⟩⟩,⟨⟨⟨Z186,Z4117,Z186,Z186⟩,Z1390,(R u108 Z2462 108),Z3323⟩,⟨(R u71 Z733 71),Z1582,Z2674,Z3778⟩,⟨Z950,(R u108 Z1852 108),Z2856,Z3931⟩,⟨(R u7 Z1148 7),Z2148,(R u60 (R (R Z3076 u44 44) u58 58) 60),Z4042⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4136 u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1428,(R u121 Z2523 121),Z3424⟩,⟨Z804,Z1633,(R u37 Z2716 37),Z3833⟩,⟨Z1002,(R u101 Z1901 101),(R Z2909 u128 128),(R (R Z3951 u12 12) u42 42)⟩,⟨Z1194,(R u108 Z2258 108),(R u121 Z3150 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1231,Z2356,Z3253⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z4161,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,(R u26 (R u14 Z1506 14) 26),Z2615,Z3579⟩,⟨Z877,Z1724,Z2788,Z3892⟩,⟨Z1051,(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1355,Z2409,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z599,Z1541,(R u60 Z2652 60),Z3665⟩,⟨Z917,Z1773,Z2829,Z3918⟩,⟨Z1111,Z2058,(R u60 (R u57 Z3003 57) 60),Z4012⟩⟩,⟨⟨⟨Z289,Z4121,Z289,Z289⟩,Z1394,(R u108 Z2468 108),Z3333⟩,⟨(R u71 Z742 71),Z1586,Z2680,Z3784⟩,⟨Z964,(R u37 Z1873 37),(R u64 Z2874 64),Z3937⟩,⟨(R u71 Z1163 71),Z2170,(R u57 Z3112 57),Z4046⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4141,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1468,Z2541,Z3501⟩,⟨(R u1 Z814 1),Z1646,(R u101 Z2740 101),Z3858⟩,⟨Z1009,(R u37 Z1911 37),(R u57 Z2922 57),(R Z3955 u12 12)⟩,⟨Z1210,(R u108 Z2267 108),Z3193,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 (R u26 Z1244 26) 57),Z2367,(R Z3259 u128 128)⟩,⟨Z525,(R u14 Z1510 14),Z2630,Z3594⟩,⟨Z891,Z1750,Z2793,Z3900⟩,⟨Z1058,Z2022,(R u121 Z2942 121),Z4000⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,Z1364,Z2418,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R (R Z646 u69 69) u78 78),Z1554,Z2657,Z3719⟩,⟨Z926,Z1817,Z2836,(R Z3922 u42 42)⟩,⟨Z1124,(R u121 Z2093 121),(R u57 Z3014 57),Z4034⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4128,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u60 Z1401 60),(R Z2485 u128 128),Z3352⟩,⟨(R u71 Z749 71),Z1592,Z2689,Z3792⟩,⟨Z973,(R u101 Z1889 101),Z2889,(R Z3943 u12 12)⟩,⟨(R u71 Z1171 71),(R Z2195 u44 44),(R u121 Z3132 121),Z4052⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4146,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1472,(R Z2567 u58 58),Z3524⟩,⟨(R u65 Z845 65),(R Z1656 u128 128),Z2758,Z3862⟩,⟨Z1016,(R u101 Z1935 101),(R u57 Z2926 57),Z3980⟩,⟨Z1217,Z2276,(R Z3205 u128 128),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4092,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1276 121),(R Z2380 u78 78),Z3263⟩,⟨Z538,(R u14 Z1514 14),Z2644,Z3620⟩,⟨Z903,Z1755,Z2797,Z3906⟩,⟨(R Z1075 u69 69),Z2049,(R u121 Z2977 121),Z4004⟩⟩,⟨⟨⟨Z179,Z4113,Z179,Z179⟩,Z1384,Z2430,Z3319⟩,⟨(R u7 Z716 7),Z1577,(R u60 Z2662 60),Z3757⟩,⟨Z940,(R Z1842 u44 44),Z2843,Z3926⟩,⟨(R u7 Z1137 7),(R u121 Z2109 121),(R u121 Z3038 121),Z4038⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4132 u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u60 (R u26 Z1409 26) 60),(R u57 Z2499 57),Z3385⟩,⟨Z794,Z1598,(R Z2698 u124 124),Z3824⟩,⟨Z997,(R u101 Z1895 101),Z2898,(R Z3947 u12 12)⟩,⟨Z1177,Z2222,(R u121 Z3142 121),(R Z4056 u42 42)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4151,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1495,Z2583,Z3563⟩,⟨(R u65 Z854 65),(R u37 (R u1 Z1666 1) 37),Z2771,Z3868⟩,⟨Z1020,(R u101 Z1939 101),(R u121 Z2930 121),Z3986⟩,⟨Z1222,(R u101 Z2310 101),Z3209,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1227,(R u101 Z2322 101),Z3237⟩,⟨⟨(R Z436 u74 74),Z4157,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1500,Z2592,Z3572⟩,⟨(R u26 Z869 26),(R u101 (R u65 Z1703 65) 101),Z2783,Z3880⟩,⟨Z1028,(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u26 (R u10 Z1305 10) 26),Z2389,(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u108 Z581 108),Z1528,(R u60 Z2649 60),Z3656⟩,⟨(R Z914 u90 90),Z1761,Z2804,Z3914⟩,⟨Z1104,Z2055,(R u60 (R u57 Z3000 57) 60),Z4009⟩⟩,⟨⟨⟨Z187,Z4118,Z187,Z187⟩,Z1391,Z2463,Z3325⟩,⟨(R u71 Z736 71),Z1583,Z2676,Z3780⟩,⟨Z952,(R u108 Z1853 108),Z2858,Z3932⟩,⟨(R u7 Z1149 7),(R u108 Z2154 108),Z3105,Z4043⟩⟩,⟨⟨⟨Z334,(R Z4138 u42 42),Z334,Z334⟩,Z1437,(R u121 Z2525 121),Z3427⟩,⟨(R Z805 u78 78),Z1634,(R u101 Z2729 101),Z3839⟩,⟨Z1003,(R u101 (R Z1904 u69 69) 101),(R Z2910 u128 128),(R Z3952 u12 12)⟩,⟨Z1195,(R u108 Z2260 108),Z3158,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4085 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,Z2358,Z3255⟩,⟨⟨(R (R Z515 u9 9) u12 12),Z4163,(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,(R u26 Z1507 26),Z2616,Z3589⟩,⟨(R u26 Z879 26),(R (R Z1734 u2 2) u42 42),Z2790,(R Z3895 u12 12)⟩,⟨Z1053,(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121),Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1358,Z2411,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u14 Z602 14),(R (R Z1547 u78 78) u90 90),Z2653,Z3670⟩,⟨Z919,Z1799,Z2830,Z3919⟩,⟨Z1119,Z2059,(R u57 Z3010 57),Z4013⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4123,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u26 Z1395 26),Z2470,Z3335⟩,⟨(R u71 Z745 71),Z1588,Z2683,Z3786⟩,⟨Z966,(R u37 Z1875 37),Z2882,Z3938⟩,⟨(R u71 Z1165 71),(R Z2191 u44 44),(R u57 Z3118 57),Z4048⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4142,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1469,(R Z2562 u58 58),Z3509⟩,⟨(R u1 Z823 1),Z1653,(R u101 Z2742 101),Z3859⟩,⟨Z1011,(R u101 Z1932 101),(R u57 Z2923 57),(R Z3956 u12 12)⟩,⟨Z1212,(R (R u108 Z2270 108) u124 124),Z3194,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4089,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1248 57),Z2369,(R Z3260 u128 128)⟩,⟨Z529,(R u26 Z1511 26),Z2641,Z3609⟩,⟨Z894,Z1752,Z2794,Z3901⟩,⟨(R Z1070 u69 69),Z2023,(R u121 Z2943 121),Z4001⟩⟩,⟨⟨⟨Z160,Z4109,Z160,Z160⟩,Z1365,Z2420,(R u64 Z3284 64)⟩,⟨(R (R Z647 u69 69) u78 78),Z1564,(R u60 Z2658 60),Z3722⟩,⟨Z932,Z1818,Z2837,Z3923⟩,⟨Z1125,(R u121 Z2096 121),(R u57 Z3015 57),Z4035⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4129,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u60 Z1403 60),Z2488,Z3353⟩,⟨(R u71 Z751 71),Z1594,Z2692,Z3820⟩,⟨Z992,(R u101 Z1890 101),Z2892,(R Z3944 u12 12)⟩,⟨(R u71 Z1172 71),(R u108 Z2201 108),(R u121 Z3136 121),Z4053⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4147,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1475,Z2573,Z3530⟩,⟨(R u65 Z849 65),(R Z1657 u128 128),Z2760,Z3863⟩,⟨Z1017,(R u101 Z1936 101),(R u57 Z2927 57),Z3982⟩,⟨Z1219,(R u37 Z2290 37),(R Z3206 u128 128),(R Z4070 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1277 121),Z2382,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z541,(R u26 (R u14 Z1517 14) 26),Z2645,Z3632⟩,⟨Z906,Z1756,Z2798,Z3908⟩,⟨Z1076,Z2051,(R u121 Z2978 121),Z4005⟩⟩,⟨⟨⟨Z181,(R Z4114 u42 42),Z181,Z181⟩,Z1386,Z2432,Z3320⟩,⟨(R u7 Z719 7),Z1578,(R u60 Z2664 60),Z3763⟩,⟨Z945,(R Z1843 u44 44),Z2847,Z3927⟩,⟨(R u7 Z1139 7),Z2112,(R u121 Z3039 121),Z4039⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4133 u42 42),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u60 Z1412 60),(R u57 Z2503 57),Z3386⟩,⟨Z801,Z1600,Z2700,Z3825⟩,⟨Z999,(R u101 Z1896 101),(R Z2906 u128 128),(R Z3948 u12 12)⟩,⟨Z1182,(R u108 Z2250 108),(R u121 Z3143 121),Z4057⟩⟩,⟨⟨⟨Z386,Z4152,Z386,Z386⟩,Z1496,Z2588,Z3564⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1672 1) 37),Z2772,Z3874⟩,⟨Z1021,(R u101 Z1940 101),(R u121 Z2931 121),Z3987⟩,⟨Z1223,(R u101 Z2313 101),(R Z3210 u128 128),Z4074⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
