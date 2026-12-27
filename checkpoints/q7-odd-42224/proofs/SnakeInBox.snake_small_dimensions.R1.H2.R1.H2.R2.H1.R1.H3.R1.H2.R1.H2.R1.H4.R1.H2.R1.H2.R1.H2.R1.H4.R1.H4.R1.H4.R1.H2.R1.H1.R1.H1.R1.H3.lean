import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (lf 1351717) (lf 48933166964745) (lf 69826572574827)) (node (node (lf 112711552835717) (lf 1867956) (lf 112711552835717) (lf 112711552835717)) (lf 837765199746654370) (lf 132505178546321) (lf 8657969217)) (node (node (lf 30238247673875) (lf 2064579) (lf 30238247673875) (lf 30238247673875)) (lf 1499283) (lf 121510733455517) (lf 3408183)) (node (lf 990879889489035404) (lf 34638576148511) (lf 57731273252903) (lf 3424633))) (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 647245) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 126456051843126) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 1540282755513507910) (lf 3187075)) (node (node (lf 118209782210711) (lf 14362992726) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835849238) (lf 69825498701915) (lf 3178821)) (node (lf 10671579287) (lf 140200551833775) (lf 7047274569) (lf 10470088732))) (node (node (node (lf 581639) (lf 126455112319016) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 7315529805) (lf 9445818464107210014896)) (node (node (lf 14027202705) (lf 16912957498) (lf 14027202705) (lf 14027202705)) (lf 35737416605737) (lf 6510288969) (lf 3162383)) (node (node (lf 119307817394327) (lf 15436775526) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 9371950412022486253726) (lf 3424599)) (node (lf 53328528744465) (lf 1153027620231119008) (lf 1080992019110232232) (lf 1736839))) (node (node (node (lf 92919001391241) (lf 15302230060) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678565896) (lf 1695943) (lf 1720445434923434046)) (node (node (lf 99516071190675) (lf 13423370312) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 1008925627905540248) (lf 3522847)) (node (node (lf 32437539397651) (lf 16107995248) (lf 32437539397651) (lf 32437539397651)) (lf 35738222026797) (lf 9445746397716005191888) (lf 3424615)) (node (lf 123705863905425) (lf 125908377247941) (lf 139104127639781) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 102265050841116) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 99135754527527676485877768) (lf 69826572574767)) (node (node (lf 647185) (lf 17047126142) (lf 647185) (lf 647185)) (lf 26941055131685) (lf 8855378520966094717072) (lf 141304359002337)) (node (node (lf 47832447000599) (lf 13893173320) (lf 47832447000599) (lf 47832447000599)) (lf 12416622757) (lf 123709890928797) (lf 3522871)) (node (lf 4228128799) (lf 69823216672815) (lf 13208364209916567142438) (lf 3539321))) (node (node (node (lf 13221568645) (lf 12080971816) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 1695949) (lf 62129856946257)) (node (node (lf 5435957257) (lf 105565599039546) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 122060287959238) (lf 3285391)) (node (node (lf 1253401) (lf 1867983) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 69825498701855) (lf 3342663)) (node (lf 14966841503) (lf 9371806279240076607646) (lf 7584161833) (lf 1474695))) (node (node (node (lf 1630343) (lf 12081004588) (lf 1630343) (lf 1630343)) (lf 127005875364007) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 12691792317210438467608) (lf 3293455)) (node (node (lf 119307280490633) (lf 123159664394326) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703145) (lf 53332689952801) (lf 3178845)) (node (lf 87046200935750735069642768) (lf 565315) (lf 7449960491) (lf 15033491552))) (node (node (node (lf 6198790635083801870468) (lf 139649520484396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 53331750395977) (lf 140754603065534)) (node (node (lf 86321931657349) (lf 1736899) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607913) (lf 6376087579) (lf 3195173)) (node (node (lf 837756402579759250) (lf 16913317990) (lf 837756402579759250) (lf 837756402579759250)) (lf 1423172670715281436) (lf 9445746397715736690848) (lf 3441003)) (node (lf 8265006124671624773776) (lf 8412634141899923931268) (lf 132507057823949) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 109961632350236) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 110514274869385) (lf 110621361574202983892762670)) (node (node (lf 1187975) (lf 13087719478) (lf 1187975) (lf 1187975)) (lf 90673421238059478307651596) (lf 119311307415701) (lf 141304358772929)) (node (node (lf 84023517546408279781031942) (lf 15302459464) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 121510330736797) (lf 3350935)) (node (lf 4228112407) (lf 140200686117051) (lf 130857454854310) (lf 3359103))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 56627600613411) (lf 1794255) (lf 111225898279995991999184976)) (node (node (lf 10805715085) (lf 12482895930) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 122060220711062) (lf 3482023)) (node (node (lf 31338296188937) (lf 16107823216) (lf 31338296188937) (lf 31338296188937)) (lf 3825655849) (lf 140202833862875) (lf 3490121)) (node (lf 53328528793625) (lf 96718788228421268288241696) (lf 128108608659657) (lf 12886007872))) (node (node (node (lf 22541666230281) (lf 11543273516) (lf 22541666230281) (lf 22541666230281)) (lf 31339370061863) (lf 13758931085) (lf 141304224653533)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 62125695639569) (lf 123709622509769) (lf 3277079)) (node (node (lf 6789122479188201341064) (lf 16913186902) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864792845495992488) (lf 106390194929471084095471648) (lf 3318163)) (node (lf 106113677910169) (lf 1613893) (lf 16040943787) (lf 15436144742))) (node (node (node (lf 24740957921293) (lf 1474627) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034107016) (lf 62128917192777) (lf 2105473)) (node (node (lf 117108257235077) (lf 15033983072) (lf 117108257235077) (lf 117108257235077)) (lf 8855234388183685070992) (lf 122060556427418) (lf 3457321)) (node (node (lf 33537319477269) (lf 17047715966) (lf 33537319477269) (lf 33537319477269)) (lf 35738356244511) (lf 130307497435301) (lf 3342703)) (node (lf 2886000675) (lf 98531217785703672605851654) (lf 139104127590605) (lf 13892780056)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 8560226109437932765320) (lf 132507192058031)) (node (node (lf 1302663) (lf 14228570166) (lf 1302663) (lf 1302663)) (lf 1062944631225090188) (lf 120960574849172) (lf 141303419248833)) (node (node (lf 118208171548823) (lf 139651399532616) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 8265136760400524181660) (lf 3473729)) (node (lf 10805829787) (lf 140200686117039) (lf 1908841) (lf 3506559))) (node (node (node (lf 1105927) (lf 14228455464) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 1925339) (lf 132507192107241)) (node (node (lf 11879456905) (lf 123157785346106) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 53332287348761) (lf 3178761)) (node (node (lf 84628054252200188107194376) (lf 17047347326) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4362543129) (lf 140202699612319) (lf 3244363)) (node (lf 53328528777241) (lf 106115691389089) (lf 128108608430249) (lf 13422878792))) (node (node (node (lf 79791760605864921497911300) (lf 13892943916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786647049) (lf 647239) (lf 16980476124)) (node (node (lf 15944596496403) (lf 131954281152576) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 123709622493337) (lf 3522841)) (node (node (lf 7969822190145161576584) (lf 131956428636256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 141302345490653) (lf 3490145)) (node (lf 106113677893785) (lf 125907840344261) (lf 62129722466349) (lf 17046683655))) (node (node (node (lf 9887797121270329483268) (lf 1695924) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 70927023743073)) (node (node (lf 117110136348821) (lf 15436636262) (lf 117110136348821) (lf 117110136348821)) (lf 1482915) (lf 1567303803656044572) (lf 3309867)) (node (lf 85837127663781805736230924) (lf 69823350956087) (lf 129757741613220) (lf 3482023)) (node (lf 1351843) (lf 8486430125394151096454) (lf 8855504637150434525356) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568469331996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391523) (lf 48933703852041) (lf 62129856929839)) (node (node (lf 918820095555379332) (lf 15436513382) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053937981860438178) (lf 132506252353681) (lf 8657838145)) (node (node (lf 47830433718291) (lf 17046683715) (lf 47830433718291) (lf 47830433718291)) (lf 1532067) (lf 139103053766813) (lf 3424567)) (node (lf 1302559) (lf 69823216705591) (lf 1612349146718330950) (lf 3449251))) (node (node (node (lf 78582687194285503361908741) (lf 16912711708) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 745551) (lf 9372026984762365821102)) (node (node (lf 927837191354318982) (lf 131953610063926) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 1540282755513507862) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 15033172047) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819292327) (lf 53332690034719) (lf 3227973)) (node (lf 14966579355) (lf 140200551833759) (lf 7047274537) (lf 11275395112))) (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 7315628109) (lf 8892402629997261095088)) (node (node (lf 7674638256168252833928) (lf 139650460008506) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 53332287234073) (lf 3211535)) (node (node (lf 119307280507017) (lf 16107864176) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 1843297) (lf 3490135)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 1080992018976014504) (lf 14362001415))) (node (node (node (lf 110511187435657) (lf 126455380754476) (lf 110511187435657) (lf 110511187435657)) (lf 97318121824421) (lf 1827023) (lf 1720445434923302974)) (node (node (lf 117108257235091) (lf 1597519) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 1008925627771322520) (lf 3178785)) (node (node (lf 50031738724379) (lf 2064612) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026781) (lf 8302034753247350751392) (lf 3457383)) (node (lf 123708011454617) (lf 117111747289221) (lf 130307900350637) (lf 12080840728)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 99517145063587) (lf 99135754527527676485861384) (lf 69826438324327)) (node (node (lf 647199) (lf 102266795671606) (lf 647199) (lf 647199)) (lf 26941055131661) (lf 8855446076609906966672) (lf 141304359002305)) (node (node (lf 47832446984211) (lf 14228717640) (lf 47832446984211) (lf 47832446984211)) (lf 12416622741) (lf 139103322218701) (lf 3359035)) (node (lf 6375612447) (lf 69823216672799) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 10000375941) (lf 100066832859176) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 1679555) (lf 62129856716849)) (node (node (lf 5436088337) (lf 12482797626) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 999917878962077846) (lf 3350935)) (node (node (lf 13745439023113) (lf 15435874383) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558553) (lf 105784551419033653416149022) (lf 3408201)) (node (lf 1318945) (lf 1581121) (lf 62129453998121) (lf 12214255623))) (node (node (node (lf 1122313) (lf 100067101294636) (lf 1122313) (lf 1122313)) (lf 6715398561535624495238) (lf 14027432077) (lf 1056857)) (node (node (lf 10134659219) (lf 12885549120) (lf 10134659219) (lf 10134659219)) (lf 62125695672337) (lf 123709622509781) (lf 3326223)) (node (node (lf 119309428007061) (lf 15302574166) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703129) (lf 53332555735073) (lf 3195229)) (node (lf 87046201075363972919820304) (lf 581699) (lf 1630363545496281130) (lf 1867783))) (node (node (node (lf 7379382255801213173892) (lf 12215287862) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560081976655523119240) (lf 62127843418185) (lf 140754602934462)) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 14967087323) (lf 3211559)) (node (node (lf 981886983952621714) (lf 139653412798566) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 9445746396616225063072) (lf 3162479)) (node (lf 8265006124671624741008) (lf 1630279) (lf 132507057823917) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 10469629980) (lf 1597587) (lf 1597587)) (lf 125906229436579) (lf 128107668906121) (lf 132507192090855)) (node (node (lf 1302673) (lf 109963377180726) (lf 1302673) (lf 1302673)) (lf 792728653582860428) (lf 120960776315076) (lf 141304224686305)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930791) (lf 139103053717661) (lf 3375425)) (node (lf 6375596055) (lf 106115691372719) (lf 1071984270166769830) (lf 3383707))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 1925327) (lf 111225898279995991999184944)) (node (node (lf 11879456909) (lf 13893058618) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 1777753) (lf 3522821)) (node (node (lf 84628054252200188107210772) (lf 2064463) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825655833) (lf 140202833862871) (lf 3539273)) (node (lf 53330676293663) (lf 96718788228421268288176160) (lf 128108608659625) (lf 1597447))) (node (node (node (lf 40134926016521) (lf 13087637548) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 15906611405) (lf 140754468831452)) (node (node (lf 1237139) (lf 123158187999296) (lf 1237139) (lf 1237139)) (lf 62126769446929) (lf 123709622509721) (lf 3326231)) (node (node (lf 7969714099905612644488) (lf 139652339056726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864792845495992472) (lf 106390194929471083827036192) (lf 3342687)) (node (lf 123705863954585) (lf 42336097181701) (lf 130857723322538) (lf 16107233392))) (node (node (node (lf 42334217707533) (lf 1597620) (lf 42334217707533) (lf 42334217707533)) (lf 1400875) (lf 53331750363153) (lf 8658083953)) (node (node (lf 117110136316053) (lf 1867843) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497287824) (lf 1810525) (lf 3506473)) (node (lf 51131384569877) (lf 69823350956091) (lf 129757943210180) (lf 3375473)) (node (lf 1306066984232058915) (lf 98531217821735768159698950) (lf 139104127590573) (lf 14228324376)))) (node (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 8560262138234951729288) (lf 140203907735727)) (node (node (lf 1433735) (lf 117659958689846) (lf 1433735) (lf 1433735)) (lf 1062946280693858444) (lf 990910679573102740) (lf 1157564758318907584)) (node (node (lf 118209782161559) (lf 1736783) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973103861798) (lf 9298167940976811278492) (lf 3506497)) (node (lf 10805829783) (lf 140200686117023) (lf 7584161895) (lf 3539327))) (node (node (node (lf 73735) (lf 117659019165736) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 1053962173398220994) (lf 132507192107185)) (node (node (lf 14026940553) (lf 15302344762) (lf 14026940553) (lf 14026940553)) (lf 62125695688749) (lf 5973401673) (lf 3227913)) (node (node (lf 88520954929301) (lf 14363033686) (lf 88520954929301) (lf 88520954929301)) (lf 3825541145) (lf 8265145767599913156766) (lf 3260747)) (node (lf 35736342732817) (lf 141300197695649) (lf 132506789388489) (lf 1105999))) (node (node (node (lf 92919001325701) (lf 14228488236) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678582308) (lf 778319) (lf 140754468831452)) (node (node (lf 15944596496389) (lf 16913006656) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607919) (lf 119311307448473) (lf 3277083)) (node (node (lf 7969822190145161560200) (lf 16913268832) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414164371881812010) (lf 123710025212065) (lf 3514795)) (node (lf 123705863938201) (lf 125908377215173) (lf 132507057873125) (lf 17046757502))) (node (node (node (lf 86321394720901) (lf 1736884) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318601250) (lf 132505178579089) (lf 70927023743041)) (node (node (lf 117110136283269) (lf 16107044931) (lf 117110136283269) (lf 117110136283269)) (lf 1482899) (lf 123709890978005) (lf 3522861)) (node (lf 720662262378037388) (lf 69823350956079) (lf 1062977070777794724) (lf 3506545)) (node (lf 11476983971) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 131951596797976))))) (node (node (node (node (node (lf 1106053) (lf 12080873500) (lf 1106053) (lf 1106053)) (lf 24741763391493) (lf 99135754527527676485877828) (lf 69826572574823)) (node (node (lf 918828891648401540) (lf 16107602032) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053944579064422562) (lf 8855446076609906966728) (lf 70926084087873)) (node (node (lf 30238650343447) (lf 17047249022) (lf 30238650343447) (lf 30238650343447)) (lf 1532051) (lf 123709890928845) (lf 3473719)) (node (lf 2214846491) (lf 69823216705583) (lf 1612349146718330918) (lf 3473785))) (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 876623) (lf 9372022478413690945710)) (node (node (lf 1187857) (lf 16912924726) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 1540279456911376406) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 15034081376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552431766) (lf 69825498701911) (lf 3211591)) (node (lf 12819095703) (lf 7084410014100092207262) (lf 57731273269289) (lf 11543830572))) (node (node (node (lf 1237127) (lf 16912810024) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 6510288921) (lf 3244303)) (node (node (lf 88520954912905) (lf 2064596) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719513) (lf 53332690051153) (lf 3539287)) (node (lf 53330676293649) (lf 9445602264933327044768) (lf 1925227) (lf 14362402902))) (node (node (node (lf 110512261177481) (lf 131952938975276) (lf 110512261177481) (lf 110512261177481)) (lf 92919941079177) (lf 1958095) (lf 141304358887647)) (node (node (lf 99516339626131) (lf 1695939) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 1794139) (lf 3359011)) (node (node (lf 10404368998033204142098) (lf 17047519358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064438813) (lf 9445746397716005191840) (lf 3506535)) (node (lf 123708011454609) (lf 125908377182341) (lf 139104127639725) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 114912455614661) (lf 69826438291503)) (node (node (lf 647215) (lf 105565330604086) (lf 647215) (lf 647215)) (lf 59927477723173) (lf 121510599237829) (lf 141304358904033)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (lf 12148056213) (lf 139103322218653) (lf 3391803)) (node (lf 2080595991) (lf 106115691405487) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 11074117765) (lf 102265856147496) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 1794253) (lf 62129722499121)) (node (node (lf 5436219409) (lf 13087752250) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 122060287959190) (lf 3391749)) (node (node (lf 18143619768329) (lf 15436734566) (lf 18143619768329) (lf 18143619768329)) (lf 4362543159) (lf 105785658223678075989245982) (lf 3424585)) (node (lf 35736342749213) (lf 96716463925156082222497824) (lf 7047028777) (lf 12214919222))) (node (node (node (lf 22541666164741) (lf 102266124582956) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 14832738501) (lf 860217)) (node (node (lf 10403094675) (lf 13893107776) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 119311441764553) (lf 3490065)) (node (node (lf 119309428072601) (lf 126458199326806) (lf 119309428072601) (lf 119309428072601)) (lf 101716973658265) (lf 106390194929471084095537232) (lf 3244383)) (node (lf 88521357631641) (lf 1614019) (lf 16040960235) (lf 1867911))) (node (node (node (lf 7379454313395251101828) (lf 12483723322) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118005452542083208) (lf 62128917192781) (lf 1153061708313116862)) (node (node (lf 117108525703317) (lf 14362894422) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 14832853147) (lf 3375401)) (node (node (lf 1286173) (lf 16913399920) (lf 1286173) (lf 1286173)) (lf 35738356244535) (lf 130307766132933) (lf 3211631)) (node (lf 1335331) (lf 56630687899719) (lf 139104396091597) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 13892812828) (lf 1597603) (lf 1597603)) (lf 99517413531813) (lf 8560262142083443769540) (lf 140203907735787)) (node (node (lf 1433745) (lf 12214460470) (lf 1433745) (lf 1433745)) (lf 1062946280693907620) (lf 120960776315028) (lf 141304224686273)) (node (node (lf 118207768879251) (lf 131954818023496) (lf 118207768879251) (lf 118207768879251)) (lf 34638441930775) (lf 139103053652125) (lf 3408193)) (node (lf 6375858207) (lf 106115691372703) (lf 127558852591782) (lf 3441023))) (node (node (node (lf 13221798021) (lf 11274936360) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 1794243) (lf 111225898279995991730552880)) (node (node (lf 14026940557) (lf 14228602938) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 53332287348809) (lf 3547567)) (node (node (lf 84628054252196339615170568) (lf 2064591) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953443865) (lf 140202833862815) (lf 3162443)) (node (lf 18143888220177) (lf 96718788228421268019740704) (lf 132506789404873) (lf 1597575))) (node (node (node (lf 40134926082057) (lf 109962706092076) (lf 40134926082057) (lf 40134926082057)) (lf 57727649128487) (lf 15906480269) (lf 17181941996)) (node (node (lf 1269907) (lf 15302393920) (lf 1269907) (lf 1269907)) (lf 91882494649641645491191824) (lf 119311441666201) (lf 3424537)) (node (node (lf 7969822190145161576596) (lf 15302656096) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 833265998702641304) (lf 106390194929469984315408416) (lf 3375457)) (node (lf 123708011454623) (lf 1459208065340948484) (lf 1941613) (lf 2064391))) (node (node (node (lf 24740957888517) (lf 13423247432) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 62127843385361) (lf 8658083937)) (node (node (lf 99516339626117) (lf 1867971) (lf 99516339626117) (lf 99516339626117)) (lf 1499317) (lf 53332555816989) (lf 3522857)) (node (lf 85837127663781805736280084) (lf 35738356211759) (lf 129757943210148) (lf 3441009)) (node (lf 11208532131) (lf 127008023060679) (lf 130307497500845) (lf 117657945423896)))) (node (node (node (node (lf 2483101701) (lf 15302098972) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 8560262142083443769480) (lf 140203773485287)) (node (node (lf 1433759) (lf 123157516910646) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 1761367) (lf 1157563658807279808)) (node (node (lf 100615985488019) (lf 1736911) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973103861782) (lf 1826911) (lf 3522881)) (node (lf 12819112095) (lf 140200551866543) (lf 62129454243913) (lf 10201653272))) (node (node (node (lf 188423) (lf 123156577386536) (lf 188423) (lf 188423)) (lf 88859811084653856798556166) (lf 1679437) (lf 132507192074417)) (node (node (lf 11879587985) (lf 126456320278586) (lf 11879587985) (lf 11879587985)) (lf 35737416622121) (lf 48934106505241) (lf 3326217)) (node (node (lf 84122774184073) (lf 15034122336) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719541) (lf 9371954918371161129118) (lf 3342673)) (node (lf 53328528777233) (lf 869299194036617376) (lf 132506789388457) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 117659287601196) (lf 110511187370117) (lf 110511187370117)) (lf 89464347826474012186542088) (lf 909391) (lf 2089087)) (node (node (lf 1243006692703223812) (lf 139650862661696) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 106114751766697) (lf 123709622395033) (lf 3391773)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 1414164371881811994) (lf 141302345474257) (lf 3539297)) (node (lf 106113677893777) (lf 117111478853765) (lf 139104396091627) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 14362771542) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 132506252353737) (lf 70927023611969)) (node (node (lf 7822122132367603810436) (lf 16107724912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1532087) (lf 139103322218715) (lf 3309873)) (node (lf 990879889489084564) (lf 69823350956063) (lf 1892455) (lf 3252619)) (node (lf 1368227) (lf 1646665) (lf 1957999) (lf 16912678936))))) (node (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 1315075282931302404) (lf 99135754527523827993837576) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 2064564) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 8265082710607389065360) (lf 141304359002353)) (node (node (lf 47830836387863) (lf 13422420040) (lf 47830836387863) (lf 47830836387863)) (lf 837769598329962642) (lf 139103322218709) (lf 3506487)) (node (lf 2214846487) (lf 69823216705567) (lf 1612345848116068390) (lf 3506553))) (node (node (node (lf 11074084997) (lf 94569274638376) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 12175328519692063703106) (lf 1974385)) (node (node (lf 2214731785) (lf 139650191573046) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 12617996333166656798742) (lf 3252619)) (node (node (lf 7896026205551422750854) (lf 1867855) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1515577) (lf 53332690001951) (lf 3227975)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 7584161865) (lf 1474567))) (node (node (node (lf 1368199) (lf 139649252048936) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 14832771277) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 5973286937) (lf 3260687)) (node (node (lf 101715094446217) (lf 17047388286) (lf 101715094446217) (lf 101715094446217)) (lf 101717107875993) (lf 53332690018337) (lf 3277145)) (node (lf 87045020344130017658339344) (lf 1153027619828400288) (lf 7449976939) (lf 15033171975))) (node (node (node (lf 110512261243017) (lf 16912842796) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 1712209) (lf 140754603065566)) (node (node (lf 117110136283283) (lf 1736771) (lf 117110136283283) (lf 117110136283283)) (lf 106114751733905) (lf 6376104027) (lf 3178789)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 35738221912093) (lf 9445746397716005126304) (lf 3539303)) (node (lf 8264866511433774596240) (lf 7822338331541218279556) (lf 139104396091621) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 119310502125765) (lf 110620845065368920025317422)) (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307651620) (lf 121510599237781) (lf 141304358904001)) (node (node (lf 84023517438318590189256710) (lf 123158724870216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167217803412) (lf 139103053717709) (lf 3195197)) (node (lf 6375596059) (lf 106115691405471) (lf 130857454854342) (lf 3416479))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 30239321546787) (lf 1925325) (lf 70926083956785)) (node (node (lf 82209907429036952849055752) (lf 109963645616186) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226795) (lf 118761685827734) (lf 3449251)) (node (node (lf 48929945346057) (lf 16107044943) (lf 48929945346057) (lf 48929945346057)) (lf 31339772715033) (lf 123710025195735) (lf 3457353)) (node (lf 53328528793629) (lf 96718788228421268288241712) (lf 132506789404901) (lf 12483354682))) (node (node (node (lf 40133852209157) (lf 105564659515436) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 15906480325) (lf 1693423835615526968)) (node (node (lf 1220755) (lf 14228652096) (lf 1220755) (lf 1220755)) (lf 62126769446953) (lf 119311441764505) (lf 3178773)) (node (node (lf 119309428007049) (lf 131955757547606) (lf 119309428007049) (lf 119309428007049)) (lf 106115288604825) (lf 106390194929471084095537184) (lf 3277151)) (node (lf 106113677910173) (lf 1630403) (lf 15906726059) (lf 15435874311))) (node (node (node (lf 1155085) (lf 12886376512) (lf 1155085) (lf 1155085)) (lf 8560118009301034123400) (lf 53331750395921) (lf 140203706269886)) (node (node (lf 99516071190661) (lf 15033172035) (lf 99516071190661) (lf 99516071190661)) (lf 7084346957107568115856) (lf 14967070875) (lf 3424553)) (node (node (lf 18143888236565) (lf 139654083887216) (lf 18143888236565) (lf 18143888236565)) (lf 35738356244527) (lf 130307766132901) (lf 3285391)) (node (lf 2885984291) (lf 98530627489893313900199942) (lf 139104396091565) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 14228357148) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 7969930299079227113608) (lf 140203907735783)) (node (node (lf 1695889) (lf 13893025846) (lf 1695889) (lf 1695889)) (lf 1062946280693907596) (lf 118761551593620) (lf 141304224555201)) (node (node (lf 100615985504407) (lf 16913072200) (lf 100615985504407) (lf 100615985504407)) (lf 31339772698647) (lf 9298167940976811344076) (lf 3440961)) (node (lf 86441664369572614550798358) (lf 140200686117047) (lf 130857387475110) (lf 3473791))) (node (node (node (lf 7231862348606289805445) (lf 13892911144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 1925315) (lf 111225898279994892218925104)) (node (node (lf 10805715081) (lf 117660227125306) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 6510288983) (lf 3383707)) (node (node (lf 84628054252200188107210760) (lf 17046683727) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4362543145) (lf 140202699612375) (lf 3195211)) (node (lf 35736342732825) (lf 96718788228420168508112928) (lf 132506789404841) (lf 13422362631))) (node (node (node (lf 79791760533807327459983364) (lf 11543371820) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 57728185999399) (lf 663631) (lf 17181941980)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 123709622493385) (lf 3490073)) (node (node (lf 7969822186296669536392) (lf 126458870415456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845495894168) (lf 123710025212121) (lf 3440993)) (node (lf 88521223381137) (lf 117111747322053) (lf 62129722712109) (lf 2064519))) (node (node (node (lf 9887797112474236461060) (lf 1474639) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831877675) (lf 62128917192721) (lf 8658083905)) (node (node (lf 117108525670533) (lf 15435874371) (lf 117108525670533) (lf 117108525670533)) (lf 1532085) (lf 53332555702301) (lf 3195179)) (node (lf 85837127663781805736280076) (lf 35738356211743) (lf 127558718357668) (lf 3457393)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 139104127393965) (lf 15302066200)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 8560262142083443753096) (lf 140203773452463)) (node (node (lf 1695903) (lf 15302311990) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 52232775720983) (lf 3162371)) (node (node (lf 118209782145171) (lf 14362001487) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501730326) (lf 53332690034775) (lf 3547567)) (node (lf 14966595743) (lf 140200551866527) (lf 62129454243881) (lf 10469212167))) (node (node (node (lf 319495) (lf 15302197288) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 6241787981) (lf 9445818464107210014928)) (node (node (lf 14027071633) (lf 131953878499386) (lf 14027071633) (lf 14027071633)) (lf 62125695688745) (lf 5973401625) (lf 3195149)) (node (node (lf 88520954929289) (lf 1867988) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974313) (lf 9371954918370892693662) (lf 3359063)) (node (lf 53330676293661) (lf 1153027620231119024) (lf 128108474212521) (lf 1736711))) (node (node (node (lf 110512261111941) (lf 123156845821996) (lf 110512261111941) (lf 110512261111941)) (lf 89464347826477860678582280) (lf 1712335) (lf 1720445434923434078)) (node (node (lf 86321931657363) (lf 13422362691) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 1008925627905638600) (lf 3522845)) (node (node (lf 32437673631771) (lf 15436906598) (lf 32437673631771) (lf 32437673631771)) (lf 1414164371814563866) (lf 141302345441441) (lf 3359079)) (node (lf 106113677861009) (lf 125907571875973) (lf 132507057873069) (lf 92369177608216))) (node (node (node (lf 95118293049477) (lf 15033860192) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 123709085524113) (lf 8657969249)) (node (node (lf 1237015) (lf 2064451) (lf 1237015) (lf 1237015)) (lf 1499299) (lf 139103053766869) (lf 3359031)) (node (lf 990878240020267148) (lf 34638576148527) (lf 61029942616103) (lf 3375481)) (node (lf 1400995) (lf 44535120453641) (lf 62129856929895) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1882125c04704950936023824c8a7b118c29e43e9879a0fa2311c4650c45150623185408a77118c29d453f88c614fa1fdc3cf07f50fde1e783f687f3119431242b1879e0fe2141c2b1050505160218144935f01144d746c787ea163a351c6c7011d000e3518002957708dc12e4ab98b52258255bc6310c6e180416889cc93eb1474337470b8f261c2a39bc0bd13e9109e213860f0e6e1e343b64ab5938a1dfa3b7c4eb0cd51b8e28e854c8d831b0404741c7811e071c360c6c10f161b8a374c78d0dd11b1e3b786c6888f111c245435586aa0ef2559c5b50c2e191a558c0ff063d2abe08a84ac955b166c2d38912955713ac25449f187820f1c0d289f087270e541c980a295530dac5294aa7954e16b42d08840954f20cc2d18912954b1e8c2d687b895470b9c4f843a187420e8c05140c380c2030a550c4710c6d2a7e2dd8572953b017c5234a9b81fe12b22e8c0ff0a3a12b2141c5d105052a6610f8574952f147c250469f8f161a7c00147238efa1c8a3c0c10902691d063c087830ee91aee3be86ba8d5f1abc3a04a958bda194a4fcc34313f1051605b8025028a01aa549c51309312a461a4830e951f29d44cb83b0951b133424a4a8b89fe13c2544c47308112a1e16089c093db19fc238864f13da1e02541c04b15052a1608281010d4d2a0e116825e94eb042418e4a6f898629d236cc4c314dd1ad635a86d895030b2419c8a808d871b0c0474a01898a0ce41648a7e8347068c0b546f194021bc2358c6b10de12a0634089c094ff1a0c0df89c08ddf1e0c3774a7d88a215e253dc5af0ae929e61b6823714a629de4e9825e94eb11c42aa4a7386c629ca39cc739084d29ce0db83b094e3046c2574a6381a2298a537c1b914db015409c4a6b8b6615d2534c13f04cd299e10282608e770d841d746a9884e1aa439d437f84660dfc18d4a65855a07ec1424a63834205aa530c64f0266297e3c386d78eb61b5a36ac3df0aed05e60bc86d4947b16cc51e4a5d9482087c13685750aee113c01483e694b713043274a598b5611c42044a57898e193a52ac3f50b621652529c237063529462d98268949f00f401f831e949b08dc2d2825c94970de433d83ae949313fc24c473f8f261cfa523c21f04d929160cf80bd014526c633886569323205c40e8823100a205440789b107ca089c07d85790bc2264424c49b1900a203c3d089b094870f6c2d885769483087c1f28576947f177431f4a3d841a15d251dc2d9014528e62ed8572946f03c424b4a3580ba0f7420d42db85da0b6c0514a338902028a39ac0bd0556028a350c6a10e6a109a518c11b13fd28be16984770c6d28b6302859f131128ae22f84650c8528a620380a90809289e4a18693127928961c1831c94470f6c2b94a218c0a18c250fc68b0ca9287639b8426873f0d84460439d873a0e7c0514a1b91aa179c46c4a198706237250bc0ed071f144c24a438d871a0e3a50ac5250cc5284e1cc839b0145284613781f504e1283e106826c941b088c505c5f30ae91b763c786dc9413179c2ba4a07889e11343294a05848a09b2501c6170cd12806358878493ff0fd425749fd87b615da4fdc017079a0f3c20d438f871e028a4fcc24313ef0e4c19249f58552067405149f385ae090c13746df8d6a1b7a4f8c2d7014527be2f7865493db1554357c6af0ead264e4c983b493d70b7410a834904cd27a62f9865493cf136c07181568def1e3437b49e5842a2182474c8e9002d278e43a821d122127863e0891d014522b645687af002d277e34488d293bb03cc26d815693b70d2c1a6882e93b316fc1a6821d04d9267e4cf83ae93af197c4eac9c50ea9274e4ca86ec93a30e0c33149cf8c0e17fc4e6c08f084e1b0c3c6873693970ec44cb831c9393144c32b49c78a0e1252185c30b122d26ae2a7871b8e361d663ad8758935327143b9430b90ea24443dc88e11356242c43a830b0f72238418782fb05f226a24d5c2fb1355267e3308791933e1e423b0c7830ec11c2635a8708938b1e4c3c849c3866a0ed2185c30b122127064de83b6937f0ebc4dec9930c9d1bfe3c187808617238443a890b06161ee418489bc8d6f1c4c38b86b70d5e1bfc3c88781063619842bf864e937b15e41f289b0937716cc2c8430b9216238432888750f720c2a4dcc2370c0a26de32789b58b0a26ce3af877e86170c2c17d82f909320f9400b49b185f60be400b49af8342034409149ad836e0eda4d5c213044e005a4d4c0fb002d269e2898658934b1e54381c7830e05268e3ca89a18f061d024cfc7930e25267625f890c8c7b038c24a463b856e18f431d825b040215d235cc1ab009604da02cc08f00b21b043c586b88d971ca4355c08f0d561b2a4cdc1fb04990a5e2f582230ae907de14d829703ee0a124ccc9950efd1d7e3c9875e875b0ca41608237075a0c6c4cbc713132b1e4c37f49938f0205e63c1871682bf05e40ba807502c2057c353c003011e1a8c3c686c28d4b000c35386a48e3b1ad438e499189fe143c21d498f896203fc18e498d8006109c352877d0e71262e2f38654886f10dc00b4989846e16124c3c10d0a4e128a4c2c46d09ee15524c1c4f50a3e153a4c0c981096e13044864981929212ec487497f896e13143fa497d896612dc260890d127625ee1ed849292f3226c25b889c92ef257c4bac59b12c125ce3d6832d0f61) (q (ReplayFast.packedGroup 6 0x1a6c38987170e32271437f86cd0cc6193c31b851d0966119c2b147b5923a1ed2397c33b123624743df868b0d121a1c467893d12860b3c2628b4303862cdc327836106c6264c3c3878510b60dac1b787590d9a19642ea85f70bca28bc31b86330d8611b42fe872f0cde14742a784f909ca1ed25a9c5e70ca52b165a58ac496a30b0c1304b4f958217b446c41b580a206d409c4b4d8bde17dc5a44b4b8bce17c45a4c931002a002c0098016958b258449485ed002a002c5624b47910a179c4404b278bde2c9a5a2c8650bce21825a1c5a906760b3c5a0c1c313812cfe16282cf109d2cf61c583890d852cee0de855495af18dc56b84770d852ce61b181bf0761007612d801d04bd180e00186a50d86180c39c4b37866e0dc40d98992966b0dcc39d4b3380aa0972598c03d007604da291c5230a9d2cbe18782f506ad2cb6345869712b9277e4ef88dc96572cac4b7869312b92cae344868712b12ca622b845d0c692c9e2f98960932716a416789930c9d2c9622b845b0aa52c8e49b868b11951bae00186ea96431a5c34a895895cb16c45724b1f856e096a58ec9230d2624ba58dcb1b11ba1a1c46c4b1b8d161a544b74b1991121a2c4374b178be61962057c1c1015d062e0c4818b0cc5072e36081ca962b117422d865e815f01441688477015d2a7e2948a9e95af18dc319846d15ad2c4e1c286090cc12c2e41b8b0a962317f42c84b0f84420c3a586c3730cc52c2e005801500261d6a584c37315a12c1e302865e953f0e1c33143d987b22a7a582c3d90b6215ca581c09d01260bca580c60515a22bfe4d4863295fb178432c47b580161ed257dc37314e52b064668ac095f3165c49649ed801627b257bc37b06fa1aca57ac5f10bc22b0a579c37314292b0e43c8ac295e317343104aef81960492576c897002a002c009878c95d7089c36a4ae9942a226a573c58f0b2a0acc3114ae587ea29542c782b30c46092c2e681f50ae92b8e32f89a393461282570c2ab0c412b7e2ea8add8bfa18ca56dc373075e1e445684ad988e611a45674ad78c021cc256ac6c50d9a18dc31a85d50bfa15cc2c783d115a70fac2024ad18c0a198250ec6b30e4e0fc237cc72d0ee91b6e0058a1c82cb023c35186f90db609e40b2835e959f148429489cc959b01440e08138959701542d5826095930cbc09c813300a229720f9c27503e52b1e42c88650bda2af60058abc958b004c3b44ac3802a004c005878295830054009800b0f152afe23689cc957b004c00a8750950b175431b473b85821cea53cc383065e2894480831a943b005400988ac93db0054009876a933b01542618a588f6b00543da490184662402482c74f0a5524061178a5c91fb1c1c47cc6e5094923d652e82330572097a478c22f04060972472c4590d960fca404c8e510060d8440448ed8b9a188a474c5770aea113c1f348e586c60d9c42642f181260bc2135c07108e602ba0a3c26b028e09a2471c8ef12461f1c35348e1924a13143f8485390a62492463c90909822492448c78f097e1de2439c7a1098a1e3a429c4b7124120c644984c70fc9203e3ff84c712311fb6407899d0fd9203e25d84c70fe91fae26284c10fd91f6e182830308691f0622884988f77114c22784988f6b004c3be47b3879a12623d6c4c113d9005e3e980168f431f243d947938fae1e4a3c7c79d0f1d1e363d6878c8f171ec43c547838f521e0a3bec7c111d11de63e2877c8eef1f443bc476b8f421dda3b4c7cd0ed51d8e3ed87688eb71e8c3b147518f4a1d6a3a1c7b90ea110ee3de843a8e231eec3a1403980721c421e7c049079d1896023862487f711841fd43f788c20fda158c46105611d2e3de874a87e711641f943f188b20fc21f7c45907dd0fce1e583f287e30f2c1f843ef87960fba21dc7b50875005600a843a8017002c21d4013802610ea00bc8fd002d1ece47880168f27240400b478f8fd6005a3c6c891002d1e2e46380168f0721cc00b477d91da005a3bcc8f9002d1dde40780168ed723d400b4769920a005a3b1c831002d1d6e42980168ea3238400b474b91ca005a3a1c8e3002d1c463d98016886b10d400b43cf879e005a215c42b002d0f361e680168da71c4436946bd8e221af2047c751011d1c9e3be87268e631e3450e40038f1a000a397c78d0e951c3e3c6870e8d7f1e3435f471f8f161daa0cbc71f032d008e38f80228deb1c7c37a46fb8e3e1bea396c7830e591ab63c786ac8e1b1e3c38640af8eb602ba372c75b0e851b863ad87308d9b1de43bb46c98ef21d8a362c7790e5d07ce3c981f28b971da42e541f38dca07ca0cbc6e1032d02be36680ae811f1b2404746b38d8a023a011c6b300451ab6356802282bf0d940af49f1808a27c252ec03d150929160058a5c884f11742134a35865229e24f6c5a713d928061b38a0080b300ec02c4a2f8d0a28ba4f9c4db14690d0e1a189f293b3019c4ec423d807e08f2307c45d0c1d184622e86108a5b116c296452b88b614aa1eac3c907a9015e01d805687e701041f943f180820fc21f7c04107dd11e622b8478822300f4088410f807a043a223c45f088d1cd623287349337118c52243e7879a0f9a036c04300d901a6021806880d7010c035448988be1222243c45f090d122e22f848a890b117c2424125808a0492093c045024d048e02281228c4b0ab44cd462188ca) (ReplayFast.packedGroup 6 0x334068853f072a067c1928263077923b62878ac28e5b22041a1c3db026316fc2b9411f867221bc262833b1052313c094832710f629440dc8131100a0d0c08f85d5134e221a08fcc4d10fa1ea41fe857d056218142d384710cf228845cd87750a3a1cb408f840b07a20bfc443878301ee2a4a1a1c3fd0c4e19744418245110216cc630834311da1642528c4c518b22942630c2450b6628f45228c5f86021e0a528c883048a0ff409488810b66291418085b3183a29443c14c5d98a6220262cc5a708e20ff43d486790afa181462682b110fa22044438c590cbe147417f811f09621e0c090821f07ca316c57a84ff09e2292407b82fd02d1316e1f2857898b319e43cc87970eb21b342aa8a2118af13cc62ac5d50cb1314e2d9859498a3178432a43438686090c16b8c51004e09a21fbc04907ed314604a806b0685307e60f806b04d9313e199886a989b16743028bc8989700cc2bb411d84821642068c0d1023a14fc2784c498e7e128208fc11f096111ce23981c50aa9311e23985528b9711cc20540e5903a03d407242778bfe09dc2e54c458052099a5ddc497092a11341f444a597761292092c269004e09ba02fc05f07be1062068c0d10249310e1bd860d0cc1310602f8c3f843e09c261ec449091530ee105821b0ec503963b480e51039282610e8a089873233c164885a986f13cc4ea4c3587062b42619c4950926039c1e64c3191ba0cac4534c2f967a1b0c2948662985b269450a4c2b85f61d8a614c2fb0f15309e23284630ccd068633e8a14824b06840924c2581da136c24d49c78996271a611c155004a0562610c2ff079d307e13480b904d9307610f820d079e16524f6c81513d92f261f684b50a4a2f2256dc67b15b504e602a84c3027129f622a8a7c98370d941ae4c17802a305a066c0cd09e1306619d82371725305e009830694a316cc521824114a209b4173806a982b13d4290854e982711c42a64c11822e0c92607c11b181b133c2574a3389ea14842a64a0397f6280c16d839914652ece5d9884c940b0d1c5024c0b82b6066c0ab4c098b5e15ca14bc5af052d301e28a85ed0cb1301630986c698070ba41a482689803184c2c84bff84ca10625fec4cd09512ace52a8b950d8d28ce5598bfb14652f2e275876f1796199a00fc01f07a92fee30b8667035219a2053c0a9014e154a37cc6f90c6d1a9e119822f0d4d2fe60d3812297ef08042bb4b93821212f45c94bf585f20bec45649d58cc627542a74bf381ae04e257fcaff0cc1147e293851f13992fc60cf866a97df0dec1be89cc97db0f4424c4beb8c1218044e64be9804a00c41364be788e2167451045cf842e01fc14d82930b9e0a125d1c4f301ae2e8a357c6af09412f960798a3a97c7113432c4be188e2154a5efc0d7092d2f7625784a9034e032c0914bdb87b6107a5e8cbd10ae52f660e283b497af03c424b802902ad2f5627f849497a70f7451b4abf88ee2afa5e8c03507cd2f3e23885ab0c692f3627f86569387070c4e14bcb873218825e4c583178f1d9437284a0944319e45104bc585ce0f1a5d9c6550cae17945d94b5d90122d725e1c21313f91ebe3d788b510da039c07d82f911592ece45984ff17652f060dc81328f5f1ebc45a4bbf938a28525deca53132e0ed25ddc6e50ec92ee61088225086d2ede45985e10be21b6a5c9c3ed172528ee24b82fb05f228ea3d7c86d11761ebc4604bb1898229fa3d7cbb1061222cc3d78ba505f60be42f085f1115a1b6c1f28a48976b1a544c54bb38a1e1b6a5d8c30f05f607e411388ac975f08745484bad8a0e195a5d5c3db099a125a5d4c4990ae219625d3c5bd14112e9617d82f90af228ee1f283cc85d70bac51d4a2f8cfa28ba365c5850b0608d43654ba38dae1d6409985d10a9d1b2e36583ee974308dc5298589173f1b2438240db8926125401983e881a7034c093404d809a036c09c4b9d85fe0c041e64a4d865e29325cdc65f135218c25ccc23704bd2e5e292865e949b01542d28237149a23c418f825f040a0b0c52e4b958566092a5c9c8fd063d275e4eb854c97230c3c5c7c2fb05f2088c5c6c2270ea12dfe40f80f516fd2e2e40380f50f192e2608f89fe970f115c22c8b290df210225c2c2cf1359273e31b863308ee11b44e74b8387062e0652989a515a12dfe40f80e50eed0b8e1e083c705c6284a0c3c1870326153a295c10f0a561b4c3a9418586e206141d8476d8dee1db43074b7d81ea03943be4185830a0d725abc915129e29544b3480d820a2d5a373c2610d3e1b9a3cfc79f101a27325bdc6f70d852de61c1866086bf0e0c1af4b778dfa0b525bac2fb05f2005a5b9c2fb16e30be43be4b6f8362041409b4b6d898e242a5b5c6010cc12da622b845b0a992d9e17d878c8f57293c3d54b6588ae11743184b638b6215d25b0c92711e61f2c4e64b5f8e5e20e25aec1b715011cbe397894496b72d643528a67809a299a5acc203045e096a373c6e7040d0a461b08a80851f01fc01b4077851e0a44102807696af0e0418e4b55926a005400580130f251cbe3f9872f0cad2d0e28e86628e5f1cbc2d4893f12862cde2f38658945f070c1d8472f916a196439789470676246c47387bf0baa24fc57e85f30bce17c442d89430f6a0b142728a2f119e1a5c49e84c50c9e1dfc3c289c50d9a2c4c54f8ad6945f0b141d58373166a))) (q (q (ReplayFast.packedGroup 6 0x169c04180a194ae027e1998c9e81071e2438e877f132a05cc177845f08c6214c466868110f2020c17a8897065a0bdc459836d063608b41d98859042a027c15b80a1102a0d8c5398b3907621fc449281ab069a158c0a4830e814305cc05082fb0b9e0be43a5409f90f20bbc3c4871d10a6233404182f5112e0bdc459836d065a1a04218809f012e0ed41b181ab102a0bec0b5817d01f224721d9c681059207de1b08096810721e442987890e3a020c48e4097865a0db41d74083926a23342898507102a24940df846505ee20540b982ef0142025c219842911660d8c1d982b70592216410a81f7052a020c004828488cb24d42898815119a141c49282ef0d02194417b88b308ca24c459c446588c611941b5837319390ece177868111c20eca41bc2ef0b3624b441b8928997f070c5404cbd837e1eb249cc0a90c6923861b5837311c224e259dc47716752e961998a74882700d41f4414982e6025c1338269004a104c0a4806a95f308b407f832490a7214c45982f710f1214e57c88970efe265449a8853197a1fc41998ba4997b21e465dc173069e0be417d874b1973086c6584c9b82120c7a5ffc4d917c911860b9846108be16fc64d4b65899e2f9241bc1730b662d94230845f07b62ffc521417382e620da653c06b04cd32561f684a098d303d403f817e984f1a9c18f417390f210cc218842902e61b6e17b86da918f1494251456788c2118c2584173926a231c466817315f2225c19882ef0b52159c492867f0c9e1dfc4e2899510a6329c4908a15184e24e2429c46308ca0dac1c18c951271159e48e8935118e233434b817315f2225c19882ef0b52117c23185070ac226c426b864f12121e2435a856682e7117c23184b302e6249434b8c6882e7150c429417182e605c42a74cb783b20ef2463c8c7193f225c57cc2f510f1238623184650cdd231e17783ab126a189c43c8c9f12722be434d8379123a24941778431086610a44e489ed037e264c25988c711c224a465ac3db194b03cc24b4af986f20cdc1778681059e117c2318ca50f121c741da81ab123a141c2b184d909ae132c3f8890915f22482652c379066e0bbc34082cf0b52117c231864f09662474283856303560ed43898995138a0c746538663093e248264fc33705de1a0449a85a908be118c64f89950efe193c259891d10a61a246524c9f993e0cdc230846514a60c6c496822d0b2d32c6077830e95f3093c23080a108ca0bd417c88970496306457c4c9981d60c3a0fdc1fb04952e966538a75124128ae5df871285df21e465888cd05de24c619682f5112d0bbe65888cd10f224a449a891d193224c43de84310142025c21984290caa19643498513124a27b465a8837174a088c42c82ef05820d9c51585990b762ec44844ba58f7a2e9265ac21d174932ce10e8ba6996324d464c8931195f1a5432a485388c2118c25984a910a5327e2318465193d32b61b68b38995707143554ca9842e00ac14d4ca788c2118c4c74c698ac2141c48e45678a0e117c23185610ace132c26c84b30356248463487f0994b141c2b04ca3818e0c7a650c339075d327e1b5866e980716f410e8c02993b19b449c4c9b87b6105264cc43108662b1449a4c9782020c7a64ac68b0cd9309e3458c269927083410485f8992311c43184c8f905e3236196882a99172ae44214c898c0a2222643c86f065221aa642c3f31511320e19b886e99032214167882898fb189c63e883e98d304246344c7f910a2b444414ae995d2227263ec9610b56244263dc65508a6195a544c053151102160be817f0162021263cc38306352bb627f850f15d92d7e290865f0c521532565c67107762d7a378c5a914ae1bc45654c77956a28525c5c30f05f22e2a63ac3e50931112632384490c812d9e17c8b6698e70704028813698e30cec4154c6f8bb615d2636c5dd0ca91b4607c849882231a8c368811098d725941bc889e98d3015409b4c67866e296a360c5e90bb62d520e4c6c103912c461168b108bbf09fc2ef86130ba5319627f865298830d3c030815096bb0a1c5ae49938d02264a5b2c46108ca164a55bcb65156d2b5e33c8ad697d719e456849cf9652273a5adc32f16b5180e22e860296bb05b45ae4ad988b62b625e5c43917952ef622e8bea957f115c55f451f88b6147a353c03f0d4d2b3e1948bbc948b116c567405f843e017a2e7c0090b9d280e3438a0293270cdc4c9479f90261e7a135c1bd04d5098e1318a44983b13545184bf18b6630721d1c3a317e12ace2d88ab2981316fc62043d98bd20f62579c67d15e52c2633d8b0891cb01044724ac7968a2b1a602c33b10512df62da8c04969b179c6044b4b81f22df25a2c5e516992cb62f08b4a93bf2cb44ef4b27964e2d1255ec85915791b6e45986da97eb0bdc5fa43fb80920fea158c0490561294649c800b14a1318e2cf82cf04b515062758540816f2f5c605812680db02dc0364c61817601a262cc3db092d2f062f286548973042425c8bc08b3b11c42ce8404970b11c4202417982f204ca54ec12702b1294649c801500261d8a396c875189a21f219ac3351709017e2df83df00be30f42bd453f848a314a08fc4f30a99034619d8829189e0c9c19c886f023e21d4440887b0252034439642638b7e2a72068c88707b6150c32e8af509fe29244bd84cd0b7e27f4520820d0f06) (ReplayFast.packedGroup 6 0xac453882fd142e335c685479185ea21fc17a8790902b13fc40a47918f2221ba367ccfb0d9d1e46684879116e203cc41c4b7190521e46684879101c203bc0798b709a9b2bcc45a4791866e342433e8d4d05fa21ec07687af100a353c1b987909aa334041d84d4d9a12075c43d80f11a61345e33e8789100a1c7468b4d0985ea34223c8c7911671342641482f51a1133062d88cc09a6b19f445a893b10b62bcc3c88b349a13342469a888710f619f4677888310ea22041ed85b114922bd42b94d0985ea1e2438e82fd066e19f46848d4d1009353e4368af310f935364438d4b83ae285c43d4d498b522d1c5114d359a6a0bd443f4d359a6a351e17a886e9a8b236446a8a1b943634e269dc13b1306273269bc11b095e055c69d82b09a6b0bf469e81d71a6a03cc0788cff1a6234da6a1c36310d934d617e8d3d0afa075c69a82f519fe34de43e886d1052168c69b4d4186061e0a69fc3db0b76105269ec2f510f534ee02e8c209a7316ec5114d35823634d269bc67d096e2bcc55a864e9a6b12bc15884ad092a125c27584110a7a067c0a94d0186ce195c32c8d01109134161b38d049a6713cc6934d31984229c20ebc1d705ea222266dc72d110933660ce8cd9074d075e17a81d685d7082c10d87a083af075c43f405f87be336c02f82eb181134be105821b0ef934b6105821b0ef1311e3ac878683af0bd4623886e839b016c07481d702a2073405149a387da268a685cd0b0a4a21f2685cd2d1105311e6858c470a4a21ec267887c988f311c259888310f6133c17e8d2d90ea21b443e83ed13462bca0ebc06103ae054265dc90919760c92695c2c110b534a61e588eb0a4a1282693c6590cae179c34d4d258efe27140d04d2386ce0b0453f4d21807a010425340638086018a68fc5ed1585347632785a31281346e2f385bb0ae934662f985789a13342468bcb3910d9317662e884906ce201268ac0ff0945344e07080ef0f15344611087a09a1f1a0c25983370c9e25142d684db122d311e17a8c469a1b038407787929a0b0cdc16083b698bb0ebc1d882c1037e200a623cc47048a3174267887a98bb21ec26d83f718b92dee5bd8278988f341443741bd837a311a682c87f1a0a342e26d887a943b116450e4d0986e621b267dccfb162d2bde3598af71a0f0af41da4cfb99f611362268cf89a07340c32b4d0591121a0c67f84b305fa20a443a886d10f616b4267864f10fa1dfc4e28af29a071964680c5ef0d3533de0768cf699ff0cdc4144cfd90da0d844244cfb969a1b3e34d89e88d3f1a7c3674cf9969a179c1f3803514f5304e33c8c1299ef037c074877c99eb1c4c59c438f81f20e3a5ebc11b099e303c5eb83ce99c7002c00a8ce299e71a044b64cf18bc615e2662c34519ce09244fb4be9848a2fa46624cef8b5a319a676c347048a0c9251bc3e5146d145e226851699d70f94674c2250af1339e0ef81d101450a3e074828e941708645054ce5899e285a671c0130f1d33860aa815b023201840514cdf8016004c00a876899bb18fc507c0c10c8108fe11f8a0e99b7087c03d803699b302540f44cd7927612d4485406380c6028a667c2cf179d2fa602d8347048a0c946678be90ace054266ac05b1846055c2b3803104cd334e30e859699a317842bc4ccf848a16540928c20998f16cc5208cc6999b1a1c32b4c178a1e305a665c9611993169c4884cc7848a33166108c529987027c0504cc187b6288c52485e10be2307a65dc2430145327e5a78576993b143c27f8a5098430c046104c1f8016004c00a8778982f004c00580150f412ffe2d6891097f3002c1144b4f87ca0f84551c43b14fb004c00a83cc9427004c00a800b0eed280e28785f10ca527c61ed85b1169a288c4a78b2d09fe117a4f6c68b1391271e1fa86170b6a163a49ac4d10a0e25ea490c2cf124124c600a8742925b23642ee8b4e925316b42d48914924b1a1c5a949218b52270248ec045009212ba484c045008e0c92470c93d0a1a205a466c5030f6922ce10c8576912f0dac4fa487987a2102a42cc1f50495214e16481c30d0a0eda41bc6170b2120562878ac08fe32fe425447bd8aaa139c296408381062a8a3a5c083182d1cde0418a0285c7020c17142eb81060baa005c0830015004e0418012802b020c00a439381060e4a2b3c0830e6d0e8604183a0873b020c1ce45638106284a288c08313e10b6e04182da871b020c1c640a38106028a280c5eb144505ae0bd818109da05aa230c5b308c1119624980330929118e15b827088c32fc41318c1e84df02ec060826e88bf13344bd443f805e29f41f34433887213fc0504431964e219c2f5896c885301244fd42ef87b6126a0b9c85b162e24fa0a4c94b0be6217209dc54f087e154a050c945104614442808b54813f144c27f850f13d9020e48e809f0106242426b8428810724d404f850705de117c23185a7010612cc26384bb0ac61fc449085670276271a041c935013e05cc34b88cd0ce2020c3de864f067224a443c8bff0fe1027e17789250cfe02843f8809f0292242204fc09f0853118449440a1813e1ef44948be510f1027e17789250cfe020c259809f0fe2136c48485a70c9e21e465d89311199027e17789250cfe020c04f8921099a24242d380a0813f04a425982ef124a19fc041849d09c220dc04f864e82e72eb449a414985de)) (q (ReplayFast.packedGroup 6 0x684677894d1982243257bc3790cfa294c6168af698bb0de433e887d096e28543ca86ff19de193c43a85991a912fc62898d268f23094c1f8805f1056226c43589790f222bcc17b888a8f23227c19b867d0f361e5438e86ff05ee33bc327888b112616642d48b35164e288a129cbf1108a2fc41f8849d0296017c28b88a506f219f4443896301e6125424b84f307a20f6c48b84c10b5a33bc3c8877f0f121e1c4ca89c50e3a1b843ac831d04a60c6a5f8c3f10cfa052c02f8a1717e220ac414880106f20cb407981bf092a125c27984ff0a1e2c2c41f83db0bc220cc26087ad13aa210c28e8c5d108229ec5578b7098bb15f415884a897e30fc40a58a17093a19f402f85171a360de457b8d0b17e22204079849705ee0bec17c87af0ed22ce41ee871717fe296e48886ff14b52fc633e8a3718ba33bc68b80f3092a125c27f8b4f123a0bec17c843695ef0de433e82370b462fc45298cef13221c144ca8703037e1b2438987950b0e342458a866300820fbc294872715ed346e435889f146e2d9a68bc883091a21d262eca37037e285c33e87890e3a2ce41da8bf50f121c7433e88831a2e31746408b17169a177c687c4ff169d342e50b899099af1dfc4ca89c516872d0c54d42538466094a1d3c605074d279e5de8660934b03bc58746cf98f2269433145498cae31ec32a85030bba1ed21f8c3f1119d151e11b85a30b0913b611b8c7887e320e402f851709da279c1bc86750f7e246c49d8a15096e14941bc879b0f321e5438e87090dca1bfc68e8cef0c9e15f4250831b07e208cc12a872919560ed2276c83910f6279c4a28675093a017c28b84ed06f2152449f44ed92361efc1bc8941046e168c5f884ed19de0c6c38289950e061b2438987950b0e198c1f785290a8e1c9c1da82cd15ed152628b848d05ee242c36788b519de216c2a4878895372a6c18e4807803a015a112c213044e1dda02ec05d044912361fa85b115ca07d468d414b80be052c66b84db100e227441e881b121e16b44ad88d3065219dc259864f0f121c7443f837919b2217c2468954982f13fc60b448d9a4e17cc111848d0af1201e66b84cf09b612cc02f8675100e223441788d11192145c2d6864f0efe2efc1c188a910230bdc437480799ae19d426d84cf029612cc02f8807037e2044415883b108a0de42928c8f93aa34cc41f481180be052c66b84cf09b619d440384b31022342c64789509a17017c2598cd7099e136c0a58675100e20441bc8517037e342c486852513aa34cc4884d0b8966343c1bc86751a160de433a8cef0f121c7459c8d2585ee22da687c379037e19d443e8525034227543cd84f30e3a3542408c1bf0cea226c449852519de1e1c3ac854f09e62294693889e900f201c400881910220de4685cd2519dd335e66b893c9a130b340dd83b499f716c45064cd985820d9c1d74cd7919e335c41c4cab836632aa66bc14b13ce0de402f85170cfa12cc66b8817037e06843cd87950e3a1c2437f83b5063609543274cd7829624ec43d89e706f2017c28b867d096613544858817127e33bc0df84ed0f12264c38e8943076a0a5c6954c67807a00fc19049e780be22620a5c14b13ce256a0a5cc6711b6052c63380ed121230244374c678296017c4f388450cea22946338c8f86f231dc6874a71842629c2633c4cf12a1279e0a580ed1212279c604c513061e349c17c8499006a340c11549e78296266e2898d271101242628980ed09b6053432c81811a4e115424c856f805e0fa20a5c93d00be052c6478517866e0cc4446414b9072233c02f89e70cea052c28b887a8a931c7439d451781d6152426a893b0a2e1c4c17b89c51a991526075890b0b5a319c3c4871d0a2f0bec18782f705f222d43be873b0442216a129c473030e2394203840504a60ed42a4866289db24244a0414b829624f20fac5950b1e07d45ca41c9815607220a7c56f0ca9052e46788390296127426f805f06a2053c193849d127e0bdc17d82f91a6a08943be414b80be279c4cd805f06a224fc18482f905f6053c0a6814b064e13b426a85b10daa1de2276c2f905f60bdc33e890b116a1df42d68c670f121c7439d885b0d9e01fc0c0817b006e13b428b499b933625025f8c3790f21266e19384b313352dc611382130eb529c6113878c940b0de41b9888a93cf0de444c499b919e20e433e805f11320de4484cd1d0f231dfc4ca8a528d8b1dfc327428f977600d424b405f85ea017c444422587be0894147405f85ea017a214c6c50f090e9e3af858480bf21fc02f888683af279c07883ce80bf21bc6a581d700bd08fe12285b317e228120ebc1d70f220d1c1d3823f0cfa21ec43e8525096e20140df830105fe0bf43c1886d08ca0dcc61b423f848a0d1c08d8a71060233b417f8cd5079d03a603383db0b7e106a06fc04302ad017e3c88347074e075c02f80df01d20fec44080670b7e106c1ef8b9c81d3075c440834700ce046c0ac83a701d20bf466c40e9868e019c08d8159064a34c412184ad1336302206fc1d7056229c443e85250cfa1e9c4388877110621d440289810b420fb44d181bf17923124305860d0eaa198c0de837d1a75017e3c88347074e075c5b88881068e019c06f85bf047e27ec21480e907f6302c02f43a78132026c48482fd074d037e08980df02ad10a669b8a7101d2037c2144b7183ae) (ReplayFast.packedGroup 6 0x87c62548b9869a22e22a4c9c90a9102de19480b6839b00140e64a318d0a333a50ec041143928ae26d8bd294131a0c67749d5899a28c2459c5b3116514062d785009397140c58b49bd83be31024d4c507182d266e1a58c98930f0ff463e46c18bce1b022b7c4510add07ee15681fa93030bd45b34979941622024aecaf50cb125262d4825e85a718cc31a844108f106ee16981bb076d24c62fa85e31585248e2f88abc923b004c00589308cf719ec4c3490f80aa097a484cb1513522ca228bc3ab0a2d23be19688a48a2f145c64648e3990e20a2469c2fb103522e640e8861042a326244ec213044e005a42fc3cb0b05206e10e8b70841f083c10a820b04361d42107c8270442083c3ad4819932a271463c8b110cc10446109857481eb0be407a8822807b00f408840f581ea1e4a3e3c0550b5a0982226c515089905e60bc83b48e7b086c10580168e070bec3a8467d8416086c3c7444d8be219621e9c6bd0e790b1e5a9844d16990a2e28a82898bee1962129c5210cc5017e26287f28047008c02f8970830b0be43b1814b81de089c187405f8046222402f813f869a0be417d8c3b19621d8a02fc02311ba2574444805f114e211c09f8185029620940df832d0d06094c3c4871d07620db40b7425381e61a0c67781a19232136c62c8964830b23740a5882506c605be17b88c2829703cc28989c918121a6c4848bd50cb2301c2ee8a50827f008c4a340b7846e318a011c1a112b6017c0d0889d029621fc4698d03004604fc1a680f305f60be43d0805b016d008e196867704a60bdc1a680f30e06202442f881b117212cc26784db1292243c011895702de25641d985a7137905be688895480470cb433b83790f8e23bc49185a10c9e1dfc3c489950e16271438e8c79144a0d6c60d8185188619841d783b1047203fc08585c905160a240b1816f058e06ac0a888e3139a012c1e9802285d727145684253869a03ac17d82eb061d06860a582530342162e1a68c2c84a7068443742098b6615da0d0cd030296068410480f3069a0c3c17d82f904361e4a104c8870343340c0a5805f1032266c0d0832d1336340c079814b069a206402f820903420de433e825300ce27740ad80ff0356272a129c99b1a06052c40c813f00be08240d08a09132219f41bc81bf07621c5c37f8713138a26541fb89810c9e28ac2cc890d0cc20c6c2d085fd045a164c4a6413f869a03cc50b8497092a13fc1298979155e0be425484ad123a0f3409f821b17a6342c13382b10b1609c24bcc19f0a79094e1a680f302b60554021805b022a094a0d0c34d0cfa0bdc50281a1113625e4574852515e61e6403389dd0dca34520d0c1a117a62d9a0d0c0f3092a13cc17b834d034206fc502867d112613044ea851d155e2e04187499b80be052c6818819041219f4435832d06f2266c40281bf17e20ec443e8713132a27145c54c3789fe2bd25c5c3790cfa2d0a4cdcd031032285a104c20901e60d34187821505ee285c40442098f52285c4028d4306ce212468084ff0a1e2b0c2f2827f0caa1a6c17082950412085c18284369033340c33e814b00be12cc26784db15e60de440c899b037e2e2c5f84a2b837e28aa5f8c32d14552e2e4cd814b1a0619f426784db00be12cc579837910320d8c5c580f3069a0c3c10d8bf4971706fc29283790cfa30dc680499b9322052c68184db1336282628980ed069a2fc44e4830f14121a6a4cdc99b1a0528ae1bc867d14560ec2504c21b0932301c1f44819896621f4486832d171620640df8d1707621c5c37f864f0b32169c4a58a09129d345e40c83631a492bce33e886b1136224c1a682f70a4a068444581bf15e61e644d1875911422f84451889f1a2316dc5044d0b82b6302c05e81e89a07052c66bcc5d10f5323e0e283b5015a155262ec34d05f20bec3be8d2f196130b617c82fb19721e2a5ecc21b061d2e2e1a680eb05f634b418741a183420bec5c0c20b04361e3241ec1bf06ce0ec20d0c2fb1715052e0d0814b12b51c0e17c830f05f634420a5cb81034221fc38189570296217c6818c170bca195434d829712a9052e0d0870312ae234c33b8b81107a017c44e832906f2052c160895517e2206c66c83670e261c5c4cf8995138a1bfc2fe831b063a198c1168bd912b216bc2c84bd98a3a03fc41e85a90c9e127c25689488e0706844698677170220f402f889d06520de40a5857d0b46261c4ac8a5312aa265438185e70efe1e5469c864f0cc60ac44c0851d09512e060d0893c930f0ca41bc8b808f230a3c18744b5896a32521f8c525096a304a0d0c1a111b6017c0d0882f0a2e19d444683f10f22234425b886f17b21dfc4c38bbe97b3193c2d685a915ef3514464479187e20684417805f111a052c4378791130f0e0c400c2f711511e46079849700be145c33a888d11aa0f6c46484c10b5a335c32745d18ba2198a3b8cabd0c1f2bf4430425385f20f320d0c05f04a6068442285170cfa22941bc87d5130e25420d0c2530cfa0fc40a5879106f2068441d8525096e285c40081bf191d11be55f860f084e1dc423786aa8343017c28b879106f2094c33e83f10342252c3e589878a4a12dc50a879b0f321e5438e87090dca1bfc18d8a53130e1284677864f0466287412a8bd88343017c28b83790cfa31740798bf113222bdc17b87af16721c4c38b89c50dfe)))) (q (q (ReplayFast.packedGroup 6 0xfc429284f70aa606f40d78bbd0cbd03a626d80e883370d3c53e40b980b630fa03bc4cf092900be17b802e80df08742bd402f917a00bc4ab894100de235c17a88a112d20cb4283895f00ee066c3fc8d650172193c10a84d7154e2ab46598966842b141c604896712f62ab20cdc50709b20596079849481731e2438e877f132a01bc46b82f5114225a4196836d174a29cc4a6881f09960e3a03bc6710d022d4c4b3402f805e12cc26284c10ff2244c4a080f3092e0f6c4af402f80de235c34182f5114222f4196836d005e2ce438b89410dfe193c2cc895f05f602e418482f90aee0f943bb402f917a250403788d705ea228440f802f12d21a0c196836d0a2601dc4b58ccd12ce05943fc819b10c60d844df8841069a35ba0cdc81f05ea228401783090ed905964b3806f11ae0bd4450836d0386264c4208215043a218c4bb829080ef01bc4b485130a861974677406f942601bc4b3869512d101be5bf8a130696263c4ab82f511420d24420806f05ee0c9c33887f9098a16a4327877f12d21a2c4b58a9d0f0e1d643c486f50d6a27143858995125623dc3e788bd101a0e0c5128c7913a21984080822f0a42171c3148d270aaa110c4c686a1009a1d2427c406f85ea22845bf832706922104509867106961fe44c78957098a16a4327877f12d21a2c4b58a9d0f0e1d643c486f5138a1c2c4ca892b11ee1f3c03782f7117a20341c189d10cc214843008d2708de1552037c4f305ea22845bf832706922104509867106961fe44c78957098a16a4327877f12d21a2c4b58a9d0f0a1b343c387590f121bd437d89c5132a0eac49588f70f9e01dc03781b9130a13d40cd880d13a2151455b406f85ea22845bf832706922104509867106961fe44c78957098a16a4327877f12d21a2c4b58a9d138a1c2c4ca8787077624ac3e7881f05ee22f4565880d0706289463c89d1070e1984080822f0a4201bc30080af02c901de1628b5914ce18dc319847708da152c3008a79185e1afc37b870f0e6209ec60a836900ed349e63c822f144a04041c181b9038229e40b28b71858a299a54ec38916e1284e4b4865518f6195c4af85e1142613fc4a0498f92be25a434b86570a1613f46288a12844b26544c740b985f20bec1128d27061d024e04980b915392dfe4a082f905f61ddc07d8b7f061d35be17d82f90eee086c6b6c0fb061d349e07d877699df349c4af4b7f844a257a587c51d06d626aa0cdc2f7117900be0b6802f061e0be45bf402f92d20c4401787f901d60bec17c87771282144c24a8499029a33ba017c9690fa204a44a082f701f20be428982fb1882195c24c877707ba00bc158817f033606040d1855f096213823b6c2fb05f22dfc587877684f31db413c4c4b80fe312a612c3db0a2630926b5cafd07ca29240054d6981da06026b3c5db0bd2002a47ac8f111e9359626284bf098e255c4a68935122513be11b847483af019c26783470236303c17f81d702ad080e10182051319068e27781a29ac70afc16886a29ac304542574d5f8d1e262a6aec3e5044e15e253ec3c7077e077c1c64a0b8b7a282a1ebc3dd07ae29f26adc2c90d02356632787410c6d355e21d80150016004c1e684929aab1eec66f42358c0e08d42c44d5385a2097a2e8c3830ba1309e4068c26921f16944874d5185f21e2a6a7c4810c8d353617c8c40870b1f8c3f987fd05f60be43c78bd3070a1fda1c3c0f90301063e1c3835d031e198a671c1bf06ce0eda1c2c22707ca33445248ce30be215e2150c38506b60a843304d4b885a10e42fc4d498a0e124a086c4a30942043450e4a2d8ebe28b206fc04501bd35161b68a529a030b04680439f873e236a69dc5a3103534de5218213044e0f3a69acd35105e0cec3f34d3586720cdc3ef4d33843a16f413849e783c2339c011447587da16842c3446b88d611d44f34d2b94821e4a643c36d17492d1608489508b9f178c2ba419b935e048c0cd817a85bf025416f85ce8bf72d3c643445388a617ea2cec3cb0792237c2ce88f6958f2d1456385dd10c9349634389ee935726ac1d84ac5965a2b142ee8960937f0b3c2d489be940f281c2f885729a3b166c2c24d1b88ee155268cc59b0b52169c4208833107e33ec4134d1786da229231cc6390ca508c6101823103e5345610086f08f87247c47587c31399342e13a835a873f0e7c4334bd197a215d2681c88307ea21f211dc00d000a1e3a11cc31b063a08ec11c8a5c9547119424983d7154501a61ed841b082a02ec034802713f93406164884299df00bc0c04ccf8606333a66ac4ff1585333e18283ce993326bc2784c8d8ade1262643c5e90ae531f607d80e70f4105e608481b702f1318e38983b0989703dc0c0403b808200ec20445d1938a26542e88a2498870bec07d8792988311946194c2d81f6039c00b4c1b861e0be45a54c178b7e27f2604c69316a5301e1f280f109352fc601a83cc96f70b041668b7a97d3019c02d8bba97a703ec073878e97171684488403f808200fc2c34417932a29d2031c063082d07260e4863696e32654119831a831b26540c6831c92f325e44244b5f8b66282a4bcc59912f1268e25d89a292430cdc49042778bae09da58ac2111a3111be22e846e962319e45af4acb849e2b2a0e4c45703911b3e1c186ce92431a044904af3800a3352574c5b317d11bc619d86f0957b) (q (ReplayFast.packedGroup 6 0xdc626d897a835b0dc40d683b0835319a4333864119ba06a41ce82a907420e9249ac5e10ca524ae0798076922702f405148f781de0bec00b40c385ce030a47ac303060a005a46bc95916422eb2184c50f09fe2d22002c0050611066e002819a918f00144f348bd800a35321ebc00507ad22ce0028bf0915b001462047b3800a1eca450c00519cd22460028ce08edb00143b646f7800a1bda441c00516c9020e002808290e700145f245b5800a16d2431c005173921060028bb885c700141714837800a28ea3edc0050fb50f3600283cc886b001421a481f800a27ea21bc005086d10ae002842a872700141c94567800a159a1d0c00507410e76002839c8ac700142b14735800a1cd216dc00505b5028e00280a28ff30a9c12547d785ee22123b5cd3102360d1461141b587de161a09ac6f50d6a06d402a88f5026914b61208368844b19c44e44175800a10d4215843700721e3c41b87a1015a1a0c3c189810ff21e2438e8cad17e902b600284370ed6330c67b87b2804700141d580390f1e1974011842b086a10dc41b877c807304a43c983390fae00e4448886280d313340344039800a1df421b878300721ecc45080ac807304a43eb80d700721f5c42088730f4102b6002877d0f061ecc5fa8005086e1df44d481c30d06027c279878302521f5c1e780ad0ef226041b68cad13561c4c28e8224815b04a43eb88828073001438884370efa1e244488783103e26a434181c309e61e1c3ac854f0e3a22b41d8819500720edc14f8555015a1a8c3a7809f0dbe05d427488830a59207e3b182f7103d22b6002877d086e228604f836317e9224600287930efa1e0c33b87890e3a10ac21a843711421ecc448809e9143001438e842b086a10dc5a5876b11232bec36d48838f060bdc45688830efe26546438980910700143be8339086e218c3b1881f135221ce34187f890c719dc3fc4841800a1df42a18763086e1e4c34489a90cad20de2a184d91352355a40fc005115a1e0c023878b0efa30cc3d984b316961dac19c898106da195c3388a730e2e1bfc3fcc7f90c9d206616286328fe31fc425747f9800a16641e684350f261da43c185770ae62cb42d4881a8faf00141e684b310e635243be47d38c360e64336457d8afa2b82017ca6b005d1f4669b802e8f9f20dc01747cd8afa2bc22cec57d0b391f2640c802e823b0474017453f8a7e00ba3e2cb5f005d0826104802e858f0b1c01747b99a2200ba11fc23f005d07d60fa802e8f6333ec017448d891a00ba3d4ccf9005d1e964ea802e8f4726ec017479d93e200ba3bbcced005d1db6662802e8e6f331c017470f938e00ba37dc8b3005d1bde574802e8d8f330401745018a0200ba230c461005d177e2ef802e8c5315f463f4625983a00ba310cc53005d0a5e14b802e8c3f15f45e5461d8d8e00ba30ccae7005d185e559802e8c272df401745db980200ba2e0ca7b005d16e65a6802e8b6f2fec01745b58e6e00ba2d9cb89005d16c6582802e8b5f2d8c017459795aa00ba2cacae5005d164e2be8aa68b2328f4017458f948600ba2c6ca55005d15ee4ff802e84930924017454b8b1a00ba120c241005d091e123802e87eb0fd401745458c3200ba237c61f005d11b630e802e888f184c0174245848a00ba221c5b7005d10ee2d9802e87f716e401743f98b6200ba1ddc5b5005d0e3e2be8624871b15f4310424d8afa09321c3c597005d0da62c9802e85631644017423b8b2a00ba0f4c58f005d054e30b802e826315f41fd40df8afa0fe204dc57d0561010e2d7802e801f15f42e040058fae010c33880050cad00362ee8652800b0014006800f01361f24283877c8137026c021800f000a0034341867f0cea1ec43e987630bba287a04dc00f001a001404d877d09fe0e1a04dc9b1008502662ed863e81230ba42de86488093015455d40478d16195a022c333020a06c45304043813602640488043008a1ea43eb89e1071e011c024864f096608ec079813101be054c2898507069607a2024c091013602644f087d70f9a1ea40248043001a16641b483db0832106c26b838d088e30f432c438d8b32179c5a6857b1a7600ba1b4c7d70f9a1ea43dc8aa50b4e16843e98d110fa108ee007823b0122026c04c89e10fae1f34002800d10e6224426389350f7104c62598091013602644f087cd0f5203cc03b82ef0f8a12ec3dc4047801e003400287a90f9a1f5c048809b013227841c7838d07761e2c3b187890dea1c741b48047199a2c5c3e987a507662fd2023c38f0122026c04c89e10fae1f341b48049008e003c002800d09e6144c287850709fe1dac3d0843b037e334c2f0802f0caa1a1c3e987ad0f720f6c09885790f46080405b43bb801e001400687630d16287c32b8c7b0bc213fc21d438f8122026c04c89e10f9a1ea41b48311066625cc198879d0f4603cc5d7438d8efe27143d4838d0f620eec3e884430cc217f41c7444386d2001422143bb938a26543e687a906d200141dd87a314a6110e1c18bf487770da4023800518062fd461a87d2871b0e343bf438f8092011c2cb438d938a0da41bc86610bfa0124023838d0b2e1f421c6c9c506d226543eb87cd0f5200345298ad10f46206c5d387d2870f143c21d43698f5200144c04309869e29f41e082e7071900be0178882852312dc463427b91ca267210ac4711466) (ReplayFast.packedGroup 6 0x22622b811f10ee116404487870eb22c9450981ab037e1fbc409834d01d60bec0c082f9061e00b4388408988b2115c2d5806f084a108c210808d0116022432785a112362d8422f890688b3115c2d5842508461084046808b011213cc5b4875712361bfc28784ff0c9e29ac2cc85a116c229f44834457823e01bc2d58877084a108c210808d0116022422d8457098a246c3f78ce501e60e7442b879f00ee225417b81bf09e622c42a8871b1959047e43b811f0966130426289071236275c3f7411f906a047c19b86830b561164327877f0ebe27ea08fc8cb023e242448d411f9196047c497883508b2116c22e85b50cbe24dc6af8926823f16ac43b88cb154a20d422c845b08ae19fc2da8b070f862c8c3bd86570eb2047a2dac5ab0b6a1e5a3e1c5ab08b6117422b8b070c6224dc2ea8a1e88b3168c2d5406f8b5621dc2128423084202340458089123611642cc85a30b42166c41a8907125e2d841ed85e700dd11663e1845911961a0c48f84b710ee215c53d4459923e1f0c25b85ab08b6116451d85ab0b362aec49749098ce219d433f8937125e287c6668c7b12112aee212842308420234045808915751f0e48f87c311962acc48d4abb976a2d82559c697154d1f0e48d8aa70a0e16ac3388b1d0b361f0c25984d914f60ce43f747c390ee215c53d84bb097e241c3e187ee94f729ec3624857865a215a53dc45b08b231223e1c0f305de249a2dac6c913f516ae48d85ab18f6195432b84ff156629aa2d5ca7b124e16d448385ab126e1a1c49785a70d12130459188770f862ca45c387750ef6012c37f87590c9e2824509832d106a1fbc17d823f112929ee3388c7b0caa195c48d89098a0e13fc33f8a6b0bba24ba42bc2f5112916ae43b842508461084046808b01122d842d58857044e084c17d843490af1094044808d0842108c0458b610b5616d44838973125e215c2ea8abb0cb1215e22d845d08ae19cc2d38b9a8b571094044808d0842108c0458b6110ee16ac41a843b043a15dc017844f0bc229aa2d5c42501120234210842301162d8442b85ab1195215e2da842501120234210842301162d8448388770b5a215c49785b912e600d410982fb0045215e33b8a7a8b5716d4483887708b6117422b8bb505f224bc2d58673173624242ea82c510ae088c48d82fb18b61c4255bc2fb0e212ab65da8baf08760be417d8abd086e186253dc9090f870b3c16488350f8a215a2dac8770b6a0fe449346af97aa125429e85068b6b246c2da88cb0d5e1f0c4ebc0f318b2249a3e1c5b511961abc21284230842023404580890fde1f0c283897b16c11f0e2da88cb098a284c3aa873f084a108c210808d0116022422d845909422d843e185b108be29f453d46af88b6116425984db099a135c3f7891f0d5e284a2dac9d70ce216d455649d793ae195c63d8ab714d62aee27f891a956f275c32a8ab38bc2249a556c91b154f141c32b49d790ee1a5c4eb8aa5896613143f7891b01e60d2c17d830f092e07e445949d787562c8c34b845b08ba115c4eb84f30d2e0eac591842508461084046808b0112116c22e845912362d8422f891f096e2b8a551c5610ad6067c0f2854581460b6c2a28646952b0cbc61349d1857a2dea024c5a5009117ee21685fa93530d3c4e8495b89b6256a4acc4d712b106b61b181ac91c3144c58b48c783b235a211ac59f0469077e26a89a88187077c06147a1812a231a2a1c50711c1137e2a184de89c7150c27141e78a86079a0f5c54303d5146e2a1851a8a33150c28c44e18a86138234dc5430d351a762a1869c890f150c243448b8a86122a242c543090914f62a1853c8a77150c29d45698ad21e822b2c5650f4115862b087a08ad715ac3d041e183c21e820f2c1e50f41074e0e987a083ab07543d0452f8a5e1e8227ec4fd0f4113ee27d87a083c7078c3d044cb89961e822afc55f0f41134e26987a089a313443d044dd89ba1e822aec55d0f41120e24187a088ff11fc3d0447d88fa1e822adc55b0f4114d629a87a08a6314c43d045338a661e822acc5590f41141628287a08a17142c3d0468d8d1a1e82284c5090f41076e0ed87a08a1b14343d045578aae1e8234cc6990f41136626c87a08a0f141c3d046938d261e82344c6890f411a4634887a08d2f1a5c3d044d789ae1e8251fc447147d29f62f08a2294f713fc53545b18be216c2535c0150026002c38845b58d06232c33a867f126e16d44974a698d2a0ba40cd4a5587ea08ea521c219005d28f62c48b9f063d28ee5e389fa942713140e18683164927fe25d8c9493f7116422e858293e330e44a149e783d218642e685728f930e0c3e449e187d608ea4eac34b13492746450824314d227e24e3c3f517b926ee5ad825f00a21aca3e9c5bf0da918ee3e9866d114218ec1e249ab854e21624adc3db00ce305c106821f103e25560718496927b010c3e7487f8fa2039c62c47a1927a21fc4d582f905f61e844ad89549363133c1fb85c303e926ae43f82f918f9266653a89990c9d26a61fa8d60931f0d8c04b49778b5a295a4adc95b10fe089c1f28cd1135212624b9c5e70b8125ae0a9866692d30d9c540496788860da24afc4cd0af525664d48aa292af0f6c2dc494d888e174a4a0c5e106851bae221869505d217742238640874b1a5454a423d98f2289411e81010dd50e760eb809b181d))) (q (q (ReplayFast.packedGroup 6 0x24fa0cac937032906765718aa1030e27c44678943005222d456d89470d02166c42d8ad716ba06dc25f83b712761c6429986cd15ba199a0cac32715c62a840c388cf0052250c2cd893f10b6065444c83410fe6251432b8c7b0caa178456a87b51402098c40b4195928a2b8c4a18187119e1a0455089f10052166c49f885b0f7e239c32b8c7b0caa178456a87b509ca098c40b836719c628040df87190fe61b3462e89cf10720ddc1d6418795c6250c014859b127e2a8442d87bf11ce251432b8c7b0caa13cc2ea85e115aa1ed433f84e504c6205c3be87f300be06e40ce832706920cf4327883911321dfc3c38785058a08dc4ca87590d9a153c4e78187032a0c820cec93f128a195c63d86550bc21ed42758ae312862b5433f85d50052166c0ce82f7077e22d415b857d0cda251c17a8b01070622620cec93f128a195c32a85e115aa31ec3da82630efa2b8c01482f7054e0f1c0ce81e7012a187c17a83a8854f25141b58ae3128624fc32b86550bc22b5433f85d50052166c15b82a71602251a153c945127e19542f08ae30052195c63d861f0f6909860b68a4c8053251401486570a1624fc32b84fd18a21ed2014c945054e2b8c4a18029107216a4550885b058a103c33f893f0cae31ec32a87b50baa0bd444c833104c2242c23884c11ab1098617a8899066217542d4867f07f229ec49d84b70c9e1e243c286f50d9a18dc31984670bfa1074130841f07be2dca130c04b08222fdc130441d86d22a0c20e42a7927e31444a24029927e2b8c4a18aa1081e00a42d3890b043a2a52131c5030cad00a610e894310b600a454a890a8053087401785d5087615dc33f83fd08e21304474802905ea226413187f30666295c6ad8785119e1b341a484630c6d098e21d821d0aee00a4019834d0172098c0ad8c0b054e244a207cae3128619fc49f8aa1096613541f5840f07ea242c27185a708e2265c41c821d08760d34017857711d217541e880b9080a0adc37c4997932e2b7e467877d8696052e17c814a881f0fdc1fc840f0aee084c11384df85f61df226ac93f09aa20e410e8a9518ba138a26ac4b315c6250c33f893f1542216c16285a905ea2264198864f0f0a1b3426f8ae909aa242c2388637126f175449b44df95c6250c2d484b30cfe24fc550885b058a0bd444c83310c9e1e14366824f09be0fe40fa81e915be16ba574c5a9096619fc3f984e306760fe42c6861d0c9e08b42fe87890f0a1bd4366825b0c6608042ea85ae932f250c42d899715cf0bd444c49978cfe0cdc2d484b30c9e1e2438e83b30e770bdc45a432986520db46a289970e75052e17d814b0ef92b964c5893e95c724fc4c5894495c31ee44a24ad78252017c3418b4095ab13f428587b4814b029411c4ad1845a0fac1c34ac998360bec697416182c2058c48d4abb86920efc1e081d501052ade1b08cbe887f16bc21f8578954b14cc2544aa1928a19544a285f3127d2a5617d82f90fa61df253dc3f5155505160a283c68e9307540f280a28b5716ac32746a18a5e158227cc4f90d421d224ecc6870a91098e10e843b13b2098c47442b9846e0154024890f11e2081415c82c3102529e604a848693a708dc197804913a60c6a536c5330cd529ae25f893a94bb17643984a4d8a86195a3d8c7b1127d28ee27e850b0e211ec63d889450d260b1a3d8c04308fa25143498a0714750f662cc85a30b5216b449f894312160f643d8847d128a28ee3498b53147e13f43da47b18b4624fc2d6890b0b32233c19b8677128a1ec442d8959116a0dcc59a8713138a2854330893b0bfa18723d8c7b110f5284e1ed89d10b1e109428083d91472184a3b5c1e30ed527ee079834b02a9279610983ce8a8b1a640f281d50a89275e6378c9e93a313ec4bd43d787ea2ff41dd83d6939b25bc58d898a9377251c4b787c1934e179c4b24099888e02620bfc0850f8205fa4c6cafd089a004a4bbc3db14fa292400947238e461ce213ec27d0bca0a524acc2f710f524de32a8944926b1a1455049339406141c49a85610a62355a47cc3ed11f124be2fe81e880df01bc4dd413580de04d2493c06f1ac5247e0378a94840701bc101491b80de263211cc06f0471242603789d0920f01bc5f7403d80de00f2480c06f1955071e03781c68d4f01bc35346cb80de1b2a465c06f149922c60378ad6839701bc0e5489580de2cf243fc06f13991a8603786a08d5301bc354473180de1cc2355c06f0d551a8e03786a28d8701bc361408f80de023a43bc06f12011ce603787388d6701bc359485780de2b2241ac06f14f1204e0378a5c80b301bc02c415f80de057a008c007002208a23f7c2450f451f0e2d388328f3f19cc1988b828e370b1438d477b866213b2178c09d05e11c6e33986f08e232b0400980150016008a32dc5d517cd184e00a8bf88b6b08744f242bb8c0e0aec31a45ab988e153a037c06f1265117623f81e50ad1116e19d897687af11f426b852f07ea184c1eb841488b313ac2494457867629b2212c3f909ae21fc1ed858f18b2106c20a821d044e03cc630442387f2288a05fc3f517f902262b280bf0ac10036006895880df0224037887712361086283811f899622f2046c50b0cb5022643b82f9156e21dc04488cb023e086c54880fb1235022e10d80ef15210226341811f00de16ac044832d067222543f7839d1235) (ReplayFast.packedGroup 6 0x21ec07881510ace26a4133411b827a046c2678d3c8237050c09e811b068e0c8c5798d30828704f408d877705ea0e7443d413d85ea21f2030c2ff10f210ac030813d0286044c459849719ad273e1ca8c10885734f421589cf142e0bd43c14a1790f227c6106820b1101273e43c89bd843626a610f88808857044c071834713f222840a84265886e10d4215851b1aad018643c834704ca01841c98324932f061c43d498d80ce13740ac493787da12ec2528474922716f44b1490589d614ea474c4d9128921e61a388e910f2099c4d48323077921e604181d111d20d1c08b815105ea21e4078887a91d3016c43cc2f5102f0c04408c2ff0f051fc626c887a8fa719cc4b8456985ea22020ebc67f0cea25ba0b0c4cb154903a603381d701d204c40b0447f83c211fc2b4437189b20dc424485608df3166459685748def090452a457f845a16642fe857f0561192626b847d0ad514b626c8bd489431364283863c88a31a5c32b4317862e0e0c3758314874f0d2c65b43158156221a16bc2d7114102ae29284b70cea0e9c05583330212128c3a2873f13421c243bf8795063e193c5cb822d0b3217f415840ab8dee21ec44087a710e20c5c1c187af06f219d425b83a70c920e241c58525093a1f8c05584f30cb2257458b85d509ca0c14424837107ee21d42d38471173617f4086882906620b1432787411161043621d8a410a5a10d2055c6f70fc621ec440831707061ebc1bc8675096e0e9c3248389071614940868829087602ac228864f062a128c39f87550a9a304c233887500ce136c5ed445188a2169c43a40ab8a4a1dfc3c3873f0eb212840558c131439043633a84b7062e0de41c183a70f5e19241c4838b0a4a0cc42d4810c8def0c5c1c186eb85ee1eba086c64f021a1e1c3ac80aa8c9b03ec6b546498b02204225ac885168e32ba228c8810b3221ec37b8c3714450b5610f87d2815702ac2a7410d8a4a1dfc39f810d0a4a1dfc39f8d21093a34a43c38759138a08540e38be084b3096416a820511e2000a1d3c3a70666042429284b70cea128c3a2873f13421c243bf8795063e193c2bf8b96874f0c5c1c183790a4a12dc33a8451066208dc2d1864f0efe1cfc1d384b50f5e160457b88ce8b031604317c2f71101160617b8bb51109114618b838306f21ebc22882f71051114624e813105ee1f8c437862f14d2313444243178a4a12dc33a849d0b020c9c196833106661144098864d142a1e643cb89a30dca1b2431784a301fe0c5c2c286050dd61fc437c86488fe320bc4218bb5107d1be637c87e70fee2ed43fd46f98df2244403389dc8df303cc10e80e915222322375c963128a21143fe80e9122d18be43d87e3105221d4074888088a316041968331066618ba0bec0e3000e144c0ec8a17118e12640be84db08a2059c4c683e88c9331743f9462f864e149425b86750c9a28543cc87970dc21b943ac86cd0946128407f83eb0c9221144a28963110e18bc21d82fb048234aa324c65d0df2220443d87e3105221bc21d80e9148221d43f8878301c621d4440843b137a205c4428b470dd617ec34a82e9090e192240bc52517c20fc423881ab09e6054424c804b10f11fc6440843b0b2214b42ea8b470bfa324237cc6f911aa20bc467843b05f629046a846f98df21f7c3e0c839107e0bec079881b061d1be655682f90fee24fc17d80f30ed2187e10d8a908b0319d430f877f096e28543cd8709063608b432785250f321b9425083eb0b02166411d46f7910221ec3f1837110ea2cdc2d388848d531a545a9462f908a18844b1461f8cea2efa055c0ab0a99135607380fb0855118e1668b98883b1aa448244118d521d3a207c8a70212254c08284111112246402a8129101e16a415f82d1059e23942318965083a1e1c370840f12e1118e37986b10dc21e14204862f0c9d104648c8129101e08dc23187890dea104448744638b52193c4b886710cfe108655389468823222416288690822259220ec5a90c9e25c433f89470996141c45e8888882325c41118946836b042408286b30e4e06d2207c953027e211c246891900aa097c15f82c511ca21a452c89df13d10eb618e831b020208bc0014321899e28da16cc2fb134a0be43b14223844617cc62d82f918550a9e0288d5284db0bec3f8426192ca179c4d38946827f04fc19f826c82df0db4547413f92e209841908b2b128e04fc3ff82a71862237433888a705b205bc1b683b314e621a441288e112c90c864b8813f0ffe251c1538c3111ba098433888a70d360b6417b88c3195a1f0441242d9827e1ffc4538947054e237416c89530e262654643816e85b325c44a382a704c2259410e8421174e1a6a136c26d128d0a9e1a4826c84eb0874637426d85f60be461d8d6d0ec50986130894712e2327432a82638bc22592130c65712e102e610e834d0012016c05c82f504da0b64126423f8a0e194a0cec93f07b224f44a34195805221ea0b0c6f7022608fa014c94505ee098c41c8187119e06543f9833915c6250c3408aa113e200a42cd885b0f7e239c45a836115b62b5c4a38261102e06745ae83350bae176425f87130e2e24ec38586ef14da299c1b5835b06ba09d40b04263830e233c0ca87f3067224fc5718aa113e2250c014859b10b6087417b88b506c22b5c1308817033a2d742ea8b6d0b7e15d20cac1950296)) (q (ReplayFast.packedGroup 6 0x180430486050baa176432c84f316220fc46098739148a1c9c642445d8cae113462888cc88ab233c209c87b06922b221a3c697132d05f60be883906620b5e573887a82fb0c9c564887a82cf059c16b8ab313da144c227817d08aa222444280d10fc6018467281d790d60c5c43e417d8a26075c0be849883af03e4076817f980a1f8a0bec3fd064e144c4d387bb02fa20a460283310fc621ac1a381d682fb02142098c1a82cf144c0b6817f05ae27b40b38ce501da05f40eb844d010a35ac444887d015a0c5c17f886a83af0ff40768513191a231a0b3c2d7089e27b40bf85130042075c260845d134e1754042888912ba221423885a70c9e1dfc3c289950d9a18dc5f38631058a17f441487ef087621ac52087a3045a1f6c63c886c810b144c57e844d01f219345498085169e059c17c87b288bb27b422e847512ca27b422781d70a26220417a80f90fee261c32787890efe227c18b804f18aa1e1436687870dc211c45f386310c6e182416588e517da101223ac51308aa220222ec44f12c111562b386d0889f144c34a865685af0b5c437435f889a2bf456042d781f20be428982fb134e1eec3d9864d11a905fe2898ab302fe2bf446a417f90de272434989a70a2603e416b85f9158219340bf81671aa10b5e22784550936157c0c0420f849e2a440d8c2fb041d0686353831e800b0b5c00240218042216a09ec4d10a6629b422e8562809f06c41c5813c8043008442781a1109621241af885508ea219c2a0857b09e6144c27f8803009e1c3c50f87e110d2183c37b470f866606e43d6460f869603cc2678b910f2115ee1af88550af6219a2a0c60f087213fc2a0460f8042213c43286950c1d1c0e4ca831e872b1c3c4e383f5073a2aac546435f8342212c1ca886906be135c26686f7862e21721afc35f10911b8e4e3860d97aa0e7223ac021109e2acc433435f883e0d7a1cac39510cd107e1ee80fb092d0e56010884f143e011c27f804e84f30e64334421f899612520f8c4d713a1065e0e28d1a831b201c4a4413d820a063429481968043008423a884c809f04f4430402186b2013c404802110cd013e306886110ce07c40d0884b009e2184306836d1092216c1ca82fb104e087c02d858f083e21520f8c13d0bc2212442d82fb09fe150410f858f10a9013e30681a11096013c1b6832d0e26265418d822d138a1c2c43286e303e21bdc43441f196f20a841ad85c903e209e237bc93d10c11b8e43288670ce21a0c33b886912d614c4307cac70ca91836433860d0ce21a0c3408b27047e216a306c1a110960db4196804f0e262654529882710ce1c5c37f88611092216c2da860d0b36193c20f8c1710a918364308cb310c9013e43381a110960cb4306856b1006008642d851303420eac42480f90042218457e8b91009e0d5c42a821d182d008628980208c1b1834283885a8c1b216c2bd865910aa135c43089d1027915ee3078540830713cc37140218042215426d885b030621222b5c6831959148e0d885228acf03e417c8a9105f622ca2a0c861009f013c24c884901f6039c17c875088eb0bdc424442b81ae1262027c04f169d0e8e265852f193212b2027c47510d20f941e883a30fc2107c3ed884d009e219a1afc2f90e05013e02786710ce62d4c432404f8342212c1c1842b10ba0ccc42885410efe1e1c4ca870b138a1b8418e8c790cc2198c07f857f0546147427884b102ba0fac1af8a29080e07c402788128a830684425833314ae116c2d385a1104e21943dc884888570684425833314ea26543bf8867085621942d3867314ad11d61f28541019e11d22a0c3e5092a159c29885408acf0f941d183fd09c214dc2a0c4f101aa11d63a882f910910e8e43380218746008424c43a390c211d443285a707fa0e8c1fb885d083e068442583d107c2195c3b886590ce2150418b847110d21a2c427832d0c9e1e1c3c286e10d9a10141f6847e8a8313640108bd488ff17542b6892f0c6111d61d1885d10ce2184215c1a110962d4c4928693062e21a220fc4c1083e141c433441f8976217426387e1074701dc010c0f31091006e00d802104b90e8615b825e872b16d401743938b5a0cec59940c183c613743b583c1078e0e5c1ca8393018211fc2a0856a873b13340a14347893235ac43143258996124a191c689154d091e28384d71159090e12383bb14a9087e1098b8c839b0fec37b41bd88fa135c21281311a7d068617a884882870fd42bd81430951067e63b864e830703e462c88608287069c29e413d8bc2248a09dc4ff092503a634880e8822f107c266813081d31d241e240b3806a3112058c0f30b5a068202dc3370d0226fa01bc881006e205c43d84d9146d00de08d849d016203fc089811710f6220407483f710ea14fc49b822d027a16f466d88891022046c24e834700b603c41f2821f006e099c05980a3055604ec24c413d868e0bfc3c1805b148d04ee48283a10cdd02c61a3813d05fe0c9412181cd10f60bfc62f81bf023604f43bb8347064a090c116805b01e205440ab84b309b621d42d0868302861d5c09d8183197602c4440803787ca087c01b4183833e0e8c3378881110e0f9410f86870f9a15e209dc11b13061ddc3d38871068e22243d08525179232ec09d81bd0c1a182c0c1887e839b0d1c40281cd18bd050e3b08474827b0c8c40b834700b6) (ReplayFast.packedGroup 6 0x10c41a385cb07a215e206ec2370b460cc406e8584868f023c5bb412f870a1dac26386d50d3e04bc28587a1128e19ec1a388ce8f471a5c01447a18d120652285c5070f42142c3f647a18a0e117c3cfc30b0cad04be1c2876b098e1b5434f82370b460cc44a88917128a0f6c0f8845f0a0a2d540978767131104be38486f5063e04bc12f825d058a080467880208ed71b5411b85a306621dac4a887390c9e1e443e98989099614cc3b384ad0e122ac23b5c3310b460e143bb869f0ed61ce43c8c64f10f619c4014476b8a0e1dac28585a30662026c4868161123219cc4dc476b846e0cc448782c506851b5634f83110ed61b541fe809b0f22141c204894f09962f7410f47918d3e1dac36a83fd0136168c11b833112a205844b88989110e1d9c3848c790dd51dde2d186a70dd91dc626386d50ed7250c4a2869315c91b563b5850708121b523b5c91712a225b42dd83db03e2117c51c850516a91b564a7845f12291a7e1c286d50ed61a843bf869f0966131c25f800d92c2258c49f891112961a4c283800c8d3f168c198864f0ce21a7c4b1440d881a25923b5c6d50b460cc426287390c9e258c49f86830cea011e46a8965008e287c3b0c4ff15891ce611b85a313691b5611b85a306621b54262867f136d1b562d183310daa19ec340873914ae193c4b1893f12ca244425984bf081a252a39cc6a70efd1b564b188d50d971a5c34fcaa7127d03763b387091935006e00d8ca30d3e0372350c75f0a8d19f633f88188cbf0b14010465b8fbe0be417d8bd30cfa2a42324c65b0cb117ae4f780208b3f0bd43f1454594121d045184529844e0fe436a450b89ae25ea204c69316a50d0e58b802085ab17ac01042578a0e1962106c881110e21ec5a38a0318ca2b0a055c0ab081221ea055c3430b322224443888110f6083444285a90b4e166c414887508461a8416a8a7d15ea159c0f880ab10d50836440887b0bce0834349823e841b22042f3887b111219dc2cc83690a1621d42d085ad12e620a45058a99041a1e0c39b886b01560de443e8257060a21b467e87c918c5142e2cc83db1472142c3a88ac28a17143c59b4343910e142c2cd85a30b422d1c414887511020d0c43d450b910e21ec2cc88810352189c2d485a7105221d416a842307b6163c2d88a7d15ea292464980cf0f0510261b4864f0ce21a0c553888686d30ce43f1832d19fe00de01b886a835322145a386870351095e43d8887038606fc3f18ce51009067630286790ebe271432f859f0c0a11c423b85250a521b2a00fc409003e10120bcc2370b321ce40ce8ab917fe0da44b2831708fa05e446a86990a8a095c4b1850b147e13f466f4257862e1a64324893e82f31ce40ce836912ca24fc0bc831704ab141c4b141798e7206741b48965062e2ffc49f84d7062231ac12a8257092a220406b867701e603e43fb8991097e05e21b4c19d157216a42cc823712c61a1c0d4896b158a13ac32b419d846e1ce424e85ad0b3208b40ce8929122e0fdc3e783691232111c18b86930e91067611b85a90b32093c0ce896d0dee250a391c34b05f60be444e88f7061d1bde1888a2313fa0f6c5968a49006207d466781f9061a0c1e0678306833b08dc11685990f9e1ce4127819d0dee16e41ed89470b720f6c5a985e7062e1c8c5da8a3a833b08dc11685990f9e1ce4127819d0def25c418b86f70f61067611b822d0b721a541ed819c8e7316a42d68599046e08b439c8b570b1a24344a8879d127516362c6823b122e25cc2dc803510ea0bec4f247398b321ce23a8c4ff166d1d265a985b91a1e0b1a39ccbff14aa252a391c42f013211f45e846f789ae284a247c9cb004108461088020889300540058013079d086610c802084df191c22480bb890e09bc04a80bb14220932132c0fb091e0992368c67f157e18c2350c3db1a06279a2b0c38306b5122626284bf098e21f443d8875110e141c22f8880801b11f4350800c881b141c24985330d1212a4206856088c333a401042458602091423040899406141c499860f091214c404446a78ebe262230cc10911f1183e57a823e85cb0b9401045b78bba347a1d2c50f074915ee15b83c28ac70d2c0f1869707810ab61418281055a0ac2227c8d512c224fc4b1844f10390f561e4872307a9148626584a888eb11d42aa44a58a42197a23ac4e70aa507160d981c50d8506a62db81530c820b6c0d4446b89961742209c50d162d0d7e252858282af283c243406d82aa01b40ab417d88d618da0b3c17d02ce0d7c18589c886bf05f44e4817d08262acc46a8ab30a2607c41af441388ea21bc23a817d0ac6220434a888507b62a4c07b851308be30944bf8afd0d2a27b443585670fc62c6406884128acf0fe461086188ac705f423a85130622158c22f83148ac7220423ac17d0a2603e40428a8d08ea27b42688965062e252a2a0c3170fe9134617a889e88eb05f404288d488ab313c3f144138ce221f44428b190b3618143278ab5172d0c5643e8b19062a21aa0bec8cf02fa250c34a8ae482fb233c0b38997127e233c485841302fa233a1f8c93b062e22620bec8390d16251c34b817d127634f444c848d0f3e256445a417d862e0b5a0b3c02102ce233c47387bf02fa115441c85ad127e1174338868b0d2a1a5c4a38943098211c4162864f0efe1e1c3c289c50dc21d643668bcf0c6e))))) (q (q (q (ReplayFast.packedGroup 6 0xff408784c90d261d1c020892701d1055602480010112134c11b85a3066214cc0aa40e180020224070833114da02a45544155895a12a407f83eb1479038600080e102aa00741bc88d511b6195c6288a3a82ab055446182f701950556070801d02930db450c40e181520124065834b0002078c04484d3046e168c198801d0eee0dac1e282b704be012c5588158819702a4065886f01c200040448331029205544448673110e2d1c32a4155955229b20a4c0e10002022400e836b029229b4444414981c205244428375110d052600e836b0eee012400081e3046e168c1988a2d0af61dfc074c40304bd03860008697110d032e0008089003a0dac1bc888914da1a2444340898196052433881bd0ce603843138001009205541a580e902b6141c440888912f602220adc049019605541a5887a82ab052433881bd01c21a0400081268197052433881bd01c21a0400080490196078c093caa7119d032e06581490ce206f433980e10aa21a043138001009208dc2d1833106221ddc12f804b02aa2374093815909b2233a093c127013a069429a866d0f9a08fc46741558aa2168c11b83310eee097c02580cb029219c4024831102aa056409381a5078105560a486710002012426c818701d1032e0a481bd0b460cc42a886810002012411b82fb0eee097c02580e90196078c43740e980021fc402440cb82b2032c0ad40e18aa206f40a486730d02189c0008049046e168c198824f0622236c4b881e3031a221c1a580e911d2055407f812701c2056c0258a77063d0556024800111d206f40a4868111b6221c1a581e302aa03cc4a240e9813a0e6c17880e8831b012400081bd02921a0446d81e30ce625c4338888706960b8a0a4c1bd0002012411b85a306621ddc0c6825f059e0b140a48549077a21bc46788c911aa0be468984d918b106363bb81bd0002012409482370b460cc42a884030efe1e143af86cd0b12118c31a83ff031a0f4c16944038eee00040248129046e168c198864f13121d7c3b984630c6618d4220840308f115460de8001059e0b1401083bd11b623542f98257119d0ef6024800103c60adc00e836b07860ef434b834b110d05264a888d102921a5c32a45498b460cc425d89891366193a23cc47907a60632231c2d112710b36166877d10f50b3626e83db03e215e46528930837b0b344b6888712c600040de88db0d320124571826589b221ca0dec94512a200042d1833104ca258c0de891707da2e82132c04901e60004231836b06f225c42a484fb0a0a09945aa454989b21252231c0010d1a00741bc8970859b000402482cd110a118c46c894309b2141c0798bd50a5a2cac1bc801c8a5b2b143294463910a01241bbc72312c10dd60008693046e168c1988989032a1d9c283870916a631e402b43478d2606544b285e7047d0b36000869300920b342f38881032a2b14079852c859b0004349823f03290006023864b0001081e46488db1436236202bc62f11750006350801d06d602a40008047096e13042598049046e168c19886ed0ee6262418f876501fe1b9402b810f059a081c49d890d196a21f2166c3311102258446a862f025e1ebc5c18964840f093c103887b110a21d413c845f07b6316427f850f0af2038c56182011082197c12d420795be28dc0798c5911920d2c036410f92c6221c48b8cb51289015e11b8331063e03fc313810f0f5e1dec02b8111963604444408965025e2352087c627021e160446a88cf14362322087c2f7110d0076054833114a5000619880a914a61a0c0548047096e13042598049025208dc2d1833106220de41bb8375000216243b3875f0e3a1bd43b987ab063e03fc00e8041021e015e1668950803b0b3c31a801d04be11dc02b86bb0d65043e10382c10042349408789ee859b258c443894501e60372103c2070d0e043e0878964840f1a0c4f785490042338c4c8410f8bce0c2c34385bb1446251a020c961110a245465a8942800302a402082370b460cc44c4831f0ece1bd400040a98b461c1436489888083168c35387548003011c26084b707de1ca43698377009204a4087800101fe01041ba86ab0662168c23180a9046e0b3400e825b12021c9437483eb06f21a0c25985470ece1d7c38e8773068e081c6718991074e18ec255851d0aa213cc2e58b3719ca250a31dc94f12a627644a845cb92a2245c22f8944874f24fc4a5896319ca2072053c01d04be1a9405386b287431ef42a943478cfe2f3c31a83ef08ee1ca435e818c853f05441de804b074109e62ea85f30cbe18ca023c739008d08364cd83a704022c7a097c68b06960f041df88a103a21cd413c40478eee012411b85a30662193c4c486710d0619fc33a87670eca1c243728a53063e0dac07f811112c6011c49f4111846e0cc4088812f1112221410682658c2a19a2097c98b0e462362088c5a312da236c4a2888712e20d2c07980dd12a218ec28e89ff122e136c1ed8d3908b21b0206ec4cf095e316404d4049846e168c1988311070a1a7c06e812f098a1ddc39c87910c9e262433886830cfe19d43b387650e121b843d58a53063e0dac024829f12a225b44438971122e117c26685bb18b21dbc07380f90d820444132429f9316253c48a845f18a20c22082c8fb131623fa024c105046e01544878049053e08041a382b907960f24203434780aa) (q (ReplayFast.packedGroup 6 0x7aa0a4c885027a1fec4a182f901f2142410f894f12da0894123891505ee22fc64389950efe295c66585a10f8a021209ec13d069a221209ec13d01d6221209ec13d110904b60968c1a827b0bec097c73d061d04b617d873c82230be417d8c2d0e7a2a42087c9e90041042e1a7809d03a22242074c4cf092618f423283cc800b00140cd408f8b7e256a02ec293004101260ef83f500ce0fec0e689f3103d01061e6849680371814000400d800208dc2d183310036193c2598049001a017446d888712c61f544a28d4506da1c0438289950e1a1ac436487130b0e0fac0478cb5122e12ec2008951146a097402081610a1225c44c8860b06c606b41ad81ef1211023e25984c1021d017600680490662168c00d864f0002023c467887b032a24fc6a28329132a008438980e1098232b4485899100ba2dca070c689144e18144a3408f801a168c198801b0c9e12cc047850702ca023c28380490662093c43788811a8a0ca42048995004232043898413131e2642047c00d00920cc42d1801b0c9e1304047886f110221d46a2836d184a265467a8990811f168c198801b0c9e13040068049096603cc04788d518b22322047c00d0b460cc400d864f096e3514194899500421c4c656899111c20e9a006c3850b460cc400d864f01ba012425984c508b612fc0068771011e236c4a285cb06da0b3c2848acf036e2642047c0010c0a142c4a386890051003646a8963127e0034488894b0cf61032024c3310b46006c327808f00921fdc4b1893f098a2aca024c38507560cc42d1864f0002131422d84bf0ee21814070891712a225c4024813c81c31a5c285819481bb12243f1408f8966000404781e301c2007406e40e18d96258a06ec88710f61a5c28386530c1e15945a385311911023e25984c1096e043c0478881127e244417d82f9014f107c3b4408f803a21ec43a887d096a117c30284ff11122bd450f401d869621cc0a5401b8036023c198877f132a294c1b580e9003a029c097868b10f62f0463d8cd50cad029e04782370efe1d7c1988995063e03fc6a2886f119e03cc05384db18b22352053c8cf013623242778c0d11a100763bf87890dea1e1c00e808f003603a42d182370ebe0564198899514a60e041b583110f560c7c63c837f1a8a1d6439f80e110de233c01080ff000217f411b85a3066203cc0888b5911aa037446884b7021627d40534111858a0442070c0e1003503a619882370ebe265418f80ff110e2514079896301ba20dc4a884db09de245a065c34b134a02a617c82fb0f25006e04785a3046e1dfc198899518f21e2437a86df0152209411b899518f2251c529814902521d7c0ac831f01fe0dac18887ab06fe22241a582d901e60bec17c8021053e0c3c45981ab0402126412d81f309e60b0c00d815e815308dc198877f132a31e45298149011e168c1b587890dea0834444408f846e1dfc198899518f2023c4b8801d046e0cc43bf899518f2023c3ff84c5063e042405488250b461d7c529838106221eac1bf87870eb21e2437a89bb054e1a8c3a780cb074204b412f840f07fa06d2065c237054e11c40da408f811e1fcc054808f06621dfc4ca8d450fce1f744f687fc811f1dfc198899514a60dac00085fd0cd20cc43bf899514a60dac00085fd13ea00742628331046e1dfc4ca8c970152168c3af8a5307020dac18887ab063e31e41bf8d450f0e1d643c486f506b203a446d868f011e032a0acc3cb0b0d032e2d187890f0e1d64198877f132a00742628237063e0c443d5837f0dea1d7c065896c811f236c2628001046e168c198831103560704096808f0d86097c12e86fd02b223ec12c4159856e093c162862b00421534279872f10460d540aacc4b01f20be417d87b281d308dc12783110d162c6c1ab880b019604b412e8201183621ba065c237054e2f840da40a9803a0cc43bf899514a60e041b583110f5608dc18f8c7906fe35143c387590f121bd43af80010bfa168c06587e70292231446d84c50cd202a458d40cb8662168c00e877f132a294c1c0836b06221eac11b831f06fe1e1c3ac87890dea1d7c00085fd019603a43fe88ff098a02a44b6868f0cd103a606580e186621dfc4ca8a5306d600042fe868b0cd1032e19885a3003a1dfc4ca8a5307020c443d58237063e31e41bf8d450f0e1d643c486f50ebe00043ff890312e2131444480a9163601ba054c1b9046e17fc1538985036a21fc238847480df195c03784ff005101be63d865504c6294200ec3310efe2654529838106d608dc18f8c791a8a1e2437a80010bfa168c00e80a900de25c434b842081132a9c014406f86620c7c63c80490cda14cc04485310a660cc418887ab063e0dfc1c28c97021223ac50f865718f6156c60f83c30bca0adc037802081530dac3f381490212012453688d081132d143fe401d86621dfc4ca8a5306d608dc63c801d029225c42b18888803b0cc43bf899514a60dac00085fd1a8a08dc63c80490cda0c7c07f8531003901264ef869111b5007600e88cf0646236a00ec1e30d22065426c89fb110e183c4404001846e0cc400080e10152055400e8d4518f2277c4b8401d81c2000400e85590112032c024873b008303cc10f401d81c219c43bb801d01520124000808909a6127409482370b460cc418885470ebe1dfc327831f0f5603fc0c884ab0136) (ReplayFast.packedGroup 6 0xc5c26d80f30c1a252a053c243099a16cc0534395913e0c5c4a584cd0729050e281899080d301a42b4806900de16a42d185ad0b3211fc0a18915110a25b42948a7d0acd050e03482f500de11fc2d185ad10ea108c2f3888680d301bc0a180690b52228c2d688930b460eac45285b907b60f62034c14300d201bc2d48317073a0f5e4428445110d0e7618b82250b460eac21283d8844b16b41ce8928828701a403785a912c2227c18b8121888a258a034c06f0b52168c2d68677066e01a411281790242123449f891112c2133405f83d70286147453d86cf1176258c371830301d112360378069024216a42d185ad049e12342ca8914891b01bc2d18069024216b42cc824f08fe12341fa81f50b1d1236127839d122e16342dc85e712e60f840fa89ab10b2152c1a3439d888a245a090c5a90b4616b41d5890d12960f643ce895080d301a44a8806f0b4601a44a585a90b5a0e74486406980de168c2d485ad00d2048424689290b7225cc01a8862891b168c2d4839d87561e741ec4121927e24444b08445099a257c05f8243073a16cc09086af027600cc21a406992c601bc2d18599049e11fc24683f50c4a01a2246c5ad122d11fe1d583d8844b168c2d6824f1126226c44f848d114906a62d485a30b32093c645896d0b62250c53e83db0b1e2d2437b8a4911460bfc0188c2d0352159a015c15f041e0094015822503de299402e4453847e17c42f0845288f3245c2628b6d0a0e1e7a23bc5d10efd118607380fb0ef10f7e1ef846088c70e0c5d2445d8b4620fa229c50709b2355a222c693154e06521eac3ab0a1a144c34d845d127d08ae160822b11b10f0e2388d5a81f303e44c84261859621fa089c11300d9088e41c88450a0e1a4c5a9883e83db33fc17a851683b731ec585413f862e20ea081c1db132103b648b8c4d12a101be0378888816303b44c840858a122642037c97112ca04fc423806f0206237419b89470162088c0798085058226441b381ed14fe2ec42598c59123107b64a3806f01e6061626c81078a0e1252081c06f12ca0d2c17d818480df01bc338813f108e1ffc130896f0b520cec2228697098a193c3c286cd0f0e1d6437087890dea25944a38223010a0b144c88a6703722614081891900aa1eb42388bcf080213d431b85c707a9040e3ff826112de04fc423896504460b1403786710b520cec2228697098a193c3c486f507b6040c3288c9d08463344100825b046e0f0a081c96507b61114111808513221ffc130896f00de19c409f88470b520cec34b84c50c9e1e1c3ac81b9130a1e2437a82c514ce1e1436686b512061f6457e865918aa117c2f882790c6e254c3268a5108ee040c4c18a4901ae039c5308763020e07b4301444580de04fc42387ff04c225bc2d4896511ba1a6c4a382230a0e02144c881b712d2203c25f845f12a510863fe8a7512a1104e1398560881f0f443c286cd0f0e1b84569847e881b1a5c11f440987b6136c652440385f200e2200c4710982102a1ffcc550c650fee16a85c0843f150c10f403981e6039c07d803917a5071e472899d038d0a3e0788a371456125c147856f03210d1e53c864284c325c41308889128e088c4b2426192e222244b28347098a04fc423833b0c4e09844e685e7104a251c1b382c114fe168c2d684231231040e08183d381b204ca1e1c2f5114d0d1e1a38970877b0f342bb43a78222210a1bac01506e90e7e2de8c6e87032e3c0c3857885bf0be417d82df0ed10dd6009800b06ad032e45280cb0ff90d5e01c878e859b03cc5e940cb92a2306448b402181960082156c2cd00410a1e14382ac86ab24c40104323850e352a0b3c28702cd0bc62098020810b0a1c04242898512008213ec27d00410b8e67580208447088c01042e1850e0bc216fc9a500410b764ea802085b30a1c3094011850e0042169ca4300410ad637d8020853f177c0104297852e008214dc50100410a661438452852b282c0104293850e0e7a145c5cf00410a0e3e2802085030a2c010427f850e33f2131cb1500410976654802084b32834010422b850e2cfa114c287050508964f5802080fb01f40104087850e021a110c27f0041085e2f28020841b178c01041f3850e17e203fc07f004107be16e802083d70a1c11541df850e08a20e6c287050106f614c80208103020401041b58bea00820cdc5f70041066614a802083230a6c010418d8bde00820c3c5f30041058610b802082bf0884010415b85c200820acc05116a1055646b8942827b250c096c6570ec21952088c7d7128604b40888884825f0ad41c6412d92c2250c46c8885025e22fc0aa812d027a1fea096c12d104205644518683065a32b438b86ff0e261c2c1b68885043a06fc1b184c502de193c4b6894f0df20d7429b815d1515056617a888482ab2364442812f117e25bc0aa82f5114505561b98683025a20841968317195a253c3898717132a271437f831b0cc6198428e857f0c9e12cc54d412f91b222140968821117e0d8c0aa896f0cee0dcc09e87fb067206dc53989430e2604bc19f88a302de11ac4a7415582aa25b2097c2f905f630b409741558d122a9c4a1413d869a32e45ba412d910a04b409e8349110905262228572827b0c9c442833f114625b444282f711b2250c2898149110a04f40428960827b221409e894316ea055463482df0332))) (q (q (ReplayFast.packedGroup 6 0x12f625e8780834f257c05f89c7034e137e5ea84de8a2717f428e84c8895f12bc280c1a709bd085628082148a1b1474261412f899204bc261421582862b020f3c679042905b60b681e68a1705b428c450982da146a07ec16d01f9021e0b6808682d305b40b4417b82f626420e7c1cf132101f603e899080ff01fc4c8407b80f6264207bc0f7132107760ee899083b307644c845038a262642075c0eb1321140628a899089df197434d43a98cba0ea226fc65d0a79037e32e80de89ab1974311406f8cde01ba264c66700dd130e335806e895719a4037449f8cda01ba247c53500dd1236348806e88db11b4037447d8a7201ba1cdc39b00dd0e661cc806e88f314dc0374391872201ba1cbc39700dd11be30d806e88af1854037415382a601ba228c66500dd0eb6347806e865f1a1c037432b8d1601ba0e5c4cd0959071e0e381ca807b130c01e4135865e04d2175c67305d50ae62d282b88227319c1d64007800e044a122c5a90cf9046e08d824482df0cac0b7444d898a2ada05ec1b712d1024e05e8092808b1314022443f866e26fa20cc677133d10062d3840081830d1406041978d0a065a1ecc18d0cb10f56196856a817316f405c4395898e115a1acc33b0f8d0bc65d586c685af19dc57d42b586d221ba151c77d041909d62de8274851b13f4228428b868a273a144c5dd12990a060888c8a83930ce40e44219898e11e2106c01f119d0726199888c837b13543dd419582121c0a0c7c9350391046e08d853f093a0fda089c0e3022505ce31a8471122d032600f812901920b8a0a5c53100dd0526340868312c611144b040e189f62d52064c1b5041a0dd2063c50f05110206344806e80d310bc2fd403386da0c6a00fc87b128a020449f8d3d11321a0c00f8959116a003441c8c5d0fe6070c02f821d032a0cb4034806f0d0e250c2cd8791156e1e243c381730e3a1d642798cad14de264448585bf091e0a0414587b4803f21ec00f893f0a522dca00fc033003e0206034806f0f422512019c32d05ad007e48584c10d0624fc00f8839087600cc4a184710b4e193c3c285970592086415a840f005d00ce00f8839127e2b8443d401f921624fc06480c7003e1ea44a2401f9216032450487850d9a1e1c3ac87890dea1c742d684c10d0601a403783ab128611c416789350baa065434e80330bb2007c12d8659051a13cc1d788970a9900ce1d5890b0b5a28240648943032a1a7416787850d9a24d42ea80c7049e24fc034806f10f62e3c1c0843f07ce00cc0de82f701010326034806f0bfa054c2a28942818f10f450487890dea16b4064801f018e065200fca090f0a1b343c386e10b5a130449f806900de08b449e838712860fac2388545126a007c15185c70e421c7c30840c9927e0adc16782c112860b5402181490c85031e49f83ab04b60804063869d0be22f8c2bc40c78bd2170201ec055027204dc063803c80d321ec39d89450cee1974064836306c221ec4c88069070a24fc62e82f5068620e444c80e107a901a6064836106c626441d5835910f606544a28069107216d449f865d05e2123c226869b073e1c42064c3ab032a19744a280c910f61a6c49f814b196620e20a5c93f0756065432e8945019221ec34d867715ce038600685b912e600d410984de819306541b989450cee289c0708385127e0e5419b805b059e21ec1d78713132a1c2c4e28b0d031e0d74274814b0682226451280c9093e14aa1cac83919ae0e12070c94506b201a441c893f0672065451383730cee03843cd871d15f632844c882c905e1038619c8195144e0dcc33b8661161217f4141843b0fde0b2444c83af0f921c4a034c339128a22d41b9865d032a19c403483d9072a1c4c38b89c50dfe198452b87910bfa24fc18584c514d603841fc861c87b3251445a865d075606541b1836113220f64313869b05e224fa1ecc8b506c219740348339128a0dcc0ca867111ce1efc4a18a27031a070c262864f0efe1e243c389c50e3a1d645868661138617f415b82bd07b215542338643127e010c2dd860b15b2242a1ecc4f30cb10e5619c8671194228bc1678a26868f07c426b83db08fa16ec69f8a390bf611220b3c53300dd012626d8048812f022c04b8a910416059617d8768812f03cc49f40578582258c0b38057088a258434088810c5e22ec04b836d0e26016c4ca893f0a0e059408f894a82cb12cc64381650fed059e4b1836702ce264202bc2c100ae05e63418331001a025c1b687130e2e265437f831d0636282407f8179122224fc32784b705e7257c4a541679102059c1b082a585ee22ea0abc1570c7d0a1626c816b89f61252040c2fb05f2196432a868902d601fc0408519087213ac142846f055e19ba0b5c19116060a941798285017a10bc21c816b0a3106060c08990822f045c20c4243841a0b8a103c9ab068e216204cc1fb0ba501a603485990b5a168c2d48243072a081c1ec8929122e089434a85b90bce1d241f0844702ae02621ecc06f07b6288c08a81f107b216e424688a5062e25442e584cd14f512361ed85b908ff0bd444343d983e210e42c783db00de25b43ce8a49062e00c42b388a2822b2b14360896c80db0454036439580d20e54467439d92a20c5c4524395848616a44a18bb51289090e2d48961024216a44b085ad1222168c4408963127e0bd4037889f072a) (ReplayFast.packedGroup 6 0x5841d5812905fa0d4c435809f0606221c24480ab0f0e1d643c4871d06d2083422281c30d0600941b58379065e00d426184ab1a0a338c28e846f02a620a415b854f049a13cc31c812482c30eac1068887013e058427f80c91101058644380b38686220204fc3051a81009600483050f060ce424480ab0efe265453a887d0f121c741d5820d004a0ec40e181b701ee087a012c009060a1e0c19c848901561dfc4ca8a7510fa0eac1068025014e0f9404f8325166e146204fc3ab041a13fc28183670191009600483050f0600641888339091202ac3bf899514ea21f418e80ff063608b43c387590f121c7443883ab02520d4c106841b03860ed401284f30a1e13fc2818c8f00160d9c11c805d88da088410b85d2804b0adc32b832f110a3204164816104ce02cc012849880130eac1068311067204a400482f9060607f40fc81ff06a6122443680ab0efe1e244ca89c50e3a0c7453a80ff10fa064c0e18683195a0ed41d882b7110e0d8413e809f018e0d0c32b805d06ea029c197807d08f232040e58ca683270c7407f841b099619dc5a1417186da21b20a6c0550cfe1004214845a813311b404c83868273054c1d684aa81b70be462140a78046220201ec5030cb100d628186568047258c01a801f064e008c0f6403592c6007c05381a7007a140c06d82190069036e17b801f01b603e42818aa7093212542b7855f0301036e00f8503117604e406d8035870a196400f850301f2126424a87bb0ade0fa40c08035029a0c3a09cc6770e261c5c37f864f0b322e2c17a87c9113d036e00f8503075628bc1b08659031a146201ec1a7014e258c00f867705ee036c5ff815d0362193c3c487870e3a1ad437a87591a1209cc123833f037e2ce44c983b1076a22ac45f82b7057a063401e838505ea222c18b88b7099e0a3c5dd403d837e093c33b83ab0252013402a8139165e04dc0b88201032614941c9887700790cfe2228507092a13641c281b705ae264c45f4273915e2ce41b1844500b624520d8c01f096608641c280f3092a14cc283415d8756056e17a805681b7007c33b80db075e1c5c37f815b088a141c665864f043224441c284bb1256252a0adc67701b60ebc38b86ff0e262714385815b0966130425b88af121a0bd42e8889282b719dc1298367003e0eac32787af19922e2c66586610cc60d74479835b054214740ae82730b92109c5458289087a1c4206dc01f0cee036c222818d107e22ec0d88023067e056c59c8363113e0664209871281b7007c33b83ab1996036c2778bb31672296c38b45338982244206dc01f0756036c21680c70e2110b610b825681b7007c2838ccb0cee10b406d84b309b2132c32783850efe1e244ca871d05ae0bd445b8ba511150ebe1b3883d075e111416483a688bb2ffc543424781e614cc1c241a785ea0bdc50240a792c6007c05381a7067e008a0d3c963014e069c29b801f113e0c5c4a584cd083e091c1a68022848f227c00f8385098a091c0d4c3790cee1ada0d3c537003e0bd444f83171296133402481a680470be417d803917b2008a053c0a712c5041e53d8486814f041c1c2801f014e1e2438e81a91296133420f824797ea0b5c17c8503115906a629c8536814f007c123883f020e0e1400f8677098a193c22e81a90a72252c26680a7034d14e618b84d08a6f007c123c4d70a0e22f2083c4d1003e136c079810706f2091c00f84db01e62f5433b8317129624ac2438503107a1c4c4ca8a53107d091e00f84db01e62f541d582f905ea107c24a82470046143c2818013042e1954277883f002619dc44f83790a6a2ce41b1800d0e260a24209c70b082514d618288ba8a67035c07c81b7072914c617a839a89a70484320855d0c8506960db808480af227c02b88d48247004c2248167095212c4269849f034a11ec1cb8122824304842228627022a13ec4a2452d82ce1322290c1670a41005627d84d901e6002c00a8013008114ae0008b0a8907211400088a4873723bc46d439987360e64051427183921f9c19687e480d7191c138848300d511ee1ba8ac088870e5c26142db858631c43f242c386620ccc3ef424b8d2a0b0c0a984ab09920e6c1cc839705b6028c23d86570caa13ac2ee8449002a07a41c38443049511ee2f6847b0c89146e0718a488a0320a4198886a858f13340d342c38d2a262c49f82c3088a1a545e682c70a1e19542ee8487183e0c5c57682f504d5121e4af8501017d0b1e5e686270a590b0e34a82c7179a189c5628cae84d7195c27f85b70ca9014e02982c304d5092612481cc82af11143a485e70086281c223815687ff0d3c0ec83c6858f1a54163893e816b02d424343bb8776353a0c5c67511021aa4442859b01a2193a0bec87511020ffc0be888512e616e401a87da82fb139443887a706d2007c27f82fd10d6062c05587850d9a05f20c5c4b301ba301c3ed417d86f2169c16486770efe1e244e2871d076a062c62a817c87ff19dc28d88750136168429586050592007c27f83ff003e19dc3b98775138a1bfc05584c109762c1c43e851d0a41146e28d852b910a1d4400f451b8756189c00f84ff03e214662778656817b122400f82c9017a221c319850318a914561d5810f068613bc283449b888a236a245c15312cd106e2658167095901de0588076882b02c4042849a80cb106c20a80650915)) (q (ReplayFast.packedGroup 6 0xbd403384db0092277460580d283170cbc636415d82ba04c20bcc21b04161da20adc15b107d015e09883ab05ea05e402b883e82f30be417d876900121fdc0cd834d17b104c649f84030362258c17c818b014e04c44b082f505be227c193834d107e0b3c00f80c7033e337c10b842d0cb2069c27987ad122228ac3b4853506c605e20cfc963014e007c16f834d107e062c0988961050a069c0d5892106c60a920c5c9630336062c0cf8658833703e449f418b92c6066c10b8cdf031606c600487f68317258c053818b010206ac0d3813112c222e417a883f113e264c1b682a4835712cc5ea893e834f06ac0df81c30fee03ac17c81a7030201fc0b241a792c606fc0cfc503003d062e32a865718f6085c0a18cde82630cbc2f5406380c604c4443406380c6037425d81a710e904c603188290262111408886730c0a19843ca86ff0f2e1b242cd8881015621ec4378583081a0fb457a81f110e904c603184b70cea149450a89a30f321e5443a87590dfe069c05587e310de062c279854f0372140c43d40638b4622040d880630fc60cec44381bb0cea067a031c887036222042d1849d026206ec18b86750a4a21ac50a89a30f321e5c3ca88750dca1b2436686ff0c9e0c9c641887b09462ed426d83db01fe22143028d1d045a094414589f70c6a119c03141bb8b46111444286050ce6198443d87970f2a1b3437f82790c9e103464141b1910212cc06e84b7097621d443d834707b6221420a86050ce619843cd871d036221bc6418cd90a2a221a0d8c87b068e221433986050b4606c41628aff110e175420641b190f60f6c0f882ad04220d5417181ad92aa1e0a0d3c8811052023c43d4175887210bc28481750bba32ba0d2c397095505d621c842f0a12177428584f30b8a1e9c438886f19061a0c0df88811a7221d42608a090f121e1c38e875908e615542a7846918da0cbc60a8ad9120e341a0b8c3e510c505be33f81b90b5504e61cc813882272bac05440b38d0602cc1a0834d114a2114194816081670eac29883ab022602cc0b0c2f71181044e25984c1041a245c064c41f015102ce05982f5114902ce34183ab001a2114059864f041a1684037891681671a0c00688450efe1e244ca871d006607dc1d9822d056e25b4489826880df023c4b14059809a297c3274025821203fc47f8319046e044c392895112be0fcc54489168047059c261400980b2258c02c80c9004a05841d5820d001204a417c82fb06ae02cc279833905ee141c28784ff0a06008c341800b06ce05bc0b885d3039a01e4157832f00de14742a7875d0eae1c7437f88530502193a0b8c36708ae11b44ba8b5d14fe0b041d3416f89e619442e684ab161e132202cc0c9004a04a400482f905f60d5c1d5820d07ca089c2bc85770b32016428384ff0a0628045964059801204a417c82fb06ae089c1d5820d07ca15dc2cc8579019200940b080b306720bdc1498a8100b213ec08a405985ee0eac14982f905f60d5c11383e50aee16642bc80390d0601644e084330582359c1d340c987560834004812905f20bec1ab80b3004a0bd419c82f702be05bc1f282e301920e042bb82d5086613ec2cc8cf30c9e230445287890e3a0f520b7c12900120be417d835702be00940b084f305ea0eac106803905ee258c283850f09fe140c011800b165e085c1278655065e0e9c19c88bb0f5a227c1b18683075608340b7830b083e13344a541639a2e23020b0c3ab041a070c0d240b38966107c10c407985f20bdc0e68229055e12aa02cc2f907ca089c2bc8577037a142459784390b7a0a62012c02500f2016433883ab041a04a400482f905f60d5c01c849907c622cc1ee83d108ca12cc63a82f50672008c040832f09c2332c32787870dc202cc32c8b2f042e044423d847909e226bc25883eb170a2442059cccb038611341b0845d074d01e61d5820d0252002417c82fb06ae0bdc01c8c751175016632b802580120eac106812905f20bec1ab803918ea258a004c88702c200240128653030e2202012c009075605d44428681004a21b4443848901561e1c3ac87890e3a0da410684f30a0e140c0e18a7305ae153c1b5850c801300241d58175110a1a040b0802510da221c24480ab0f0a1b343c387590f121b7c38e87a710e20da410680b3036e29cc16b8d43066a06ec0d6817106de02041db88290d8621ac4c289790d7e0c043c1801900f20164279850f09fe15540bb800b0c5a18ac0b185c50da10166004802506d20eac0ba88850d0221b424480ab0f121c740598a7302e221ac180878300320dbc3d38d43037606b43558753110e0b5c0408335036e1e1c3ac86b5041a04a423281a707fa0f7402c8bf30931069e43a84e108e212741d040b387560584443820d0a0602ca004c02505fe21ac0b88008831b03dc1ee849882eb0584012886d110e122405587890e3a0da41d5820d031a05d419782d7007905d644383ab04d608320b0c02510da221c24480ab0f121c741b483ab041a09fc0b08885088a070c34183b106e60cbc1354161804a09fc4368887091202ac3c4871d06d20eac10686270d020ecc164885310d63284092850706020bfc1b5837302ea020407b84ab047e31d42e687bb03e5009644383ab041a027c0b08025110a1a04164812501ee140c63a8880824b122405587890e3a0da41b389ac804b) (ReplayFast.packedGroup 6 0x109410c81290282211411288a50666077427d850516aa070c4b686730c9e067c3bf41c38006010c6374025908a229419984c50cea0c5c4a8802503b2000a0a0c0030876290405440c5914a03e40e682f9108a070c09c82f712da23040f580030b520ccc262867f0c9e1dfc3c487870f0a265435a86f50dc21b345b881730a5205043c98c73018a247a0b9c2c5122e05cc02a899d0bfa2b4412f41c3839a211407c88a5038607ae04281dd800631d405441c38666131433a831712a2070c012c9170b5a015422d877f0f121e1c4ca86f50dc223c417b80a9118200645128c7906fe009440941b58006221c4528297171e06ac4b6858f108a245c0f281dd01b6038600182fb05f21e4c12182e318ea06d407041dd8b520ccc33f81dd14be295a0f2c00305f603e417c87930486028463a419f85ee067a0eec333029a1c3c36c83d109e610aa02cc55700b20a620ecc3f91786185a0eac3f311ca1c9c0e0874d0741073e11982bf129104e6001804302a60eb409c82b103d2132404a82ed077621641fb847913ad073600180f9175d072e00182d505a60a5c41441c38006121c219845e800f01841a284cf0f4a001c0ddc2ff17ad00860108886816b112c05a4199833220aa0d8c33b06621f920cfc19f1149066e446819b115100e601c878a8357036c10741a79556068625784a8833f23044ca87fd06660e0c235842082ef04a40bb8c5c83372654231846b11a1022e1a48697014e0be40f182fb011614444c6874283330d2417c889905f62e046b6878c832f0b841e2418d85f20bec3a180fb0c3d062e17b869703c60d2c2b183c705c20aa41d4418180521a544a2417985ea20aa0bbc24f05f2196c04582fb059a26041e68a91062e125c2678d2c82eb0fd40fa41658e6222520afc479098505761a4884482b7038c0788782829313ac09740a586d602941cc414181fe04244af895080e301c40bb4133869204cc17380830732073c1e04133877e0f1c0ee8398826319046328457158501461d5805081df0bec1a5830f01de0be421a412b89020e62033c1d9069e0cac1e0806707fd01e603c85d281fb0be41e640eb88e22f84289863080ff15340cb851e80fb06440cc807d00fe0e3c65340e585f230a206cc655179a24b2069c175158502fe24680a7073212341e080bf093e156c32b40cd89f605ac066816909e102fe1e083bf03aa1cd204bc46d0955016623684c880a303ac4ed830e802b141400a404788da174a001c003110100ce2678476805b0e44255402b82821db2001c03311aa258c36584d10006066c17c802d02ca0bdc01988d506960144001802b107e011c3bf89610cfe258c45d80590a0624fa02cc00d0662195c1958acb0f9206342e1402d80a2000c015883f12c219fc01988d512c60c3c17b820105f61da40af8027005a0b1402c87f70de2244449f8503031901660ec818102a205ec0a18a62805700cc46a82f901ca00aa028c0030066189c227402b8c3e0592001c96300662354001802b0d2a17aa015c2f5113e0a943e588f312c219fc00189630056346402c87f7127e20fc02387890d6a131419881b9009a1e1c37086f50efe2654006880d06fe025c06c8051026e056c07f810911ca252c4ce818a80a304ac0284097927e0cc40dc84c5072a298425c891101fe0bca02cc03311aa0bec16e80d2805700cc46a89630692025c10785b505ee07bc09882fb01fa097410b802a808f258433f804700b101160ce86348007258c01988d500061a5431386550cae2b1427f893e8007258433f800305ea0bec44f8047008a016441f8179026224fa02ccab90662193a023c2fb05f21da426284c1127e1fdc5158910808b00cc46a8327069205243274003927e01143c286cd0f0e1d643c486f50d6a1dfc3af89610cfe011c17d813102f220fc55c80030fee03cc17a82f905ee227c0f588b3117628ac24b800d1361000e17d813102f220fc162820106760d6412d84d1067619fc0dc84c500b20b144798b590466000c06c8856808f01143c286cd0f0e1d643c486f50d6a1dfc3af896100662354193834b067a0d243fb889f107e13140dc870f15720b140268b59000604041e94003898a19fc0dc854f0a3a24444c28b3b11e61f2c35280030e4a011c29189830d66252c1f78235017d011e28e88f30f96246c2eb82450c0617fc293815c808b1e2437a86b512c200cc46a896311e61f2c27984f709ea24fc0cf832706960cf41a487f7113e20fc26281b915720b140268b59008a035c06c865912360c8c2e28d54808b13140dc804d0cfe23cc3e58395159a04cc25c8045122203fc080894b0c06011c4af419f927e13cc17d813102f20be417d81eb116600c424c418b92be24420aec0bf1295014602881a082b70a9c168822f0dcd052655c883e82630bec18780fb01a70be43b440a783ca2f12033c2e7073100ce00f80330361015e0408aa680930cbc32b403382620eac0ad8049125603cc03380a70292015c24a84b309b613641fb82f5113e0bdc45d83d50e261c5c4ca86ff0066193c1168b8b0916332a033c32d09a1012612a81b102ba20fc079834d00ae0bdc45d82f5113e0cb41b683d500921c4c25984c1132a2fa4488831d01fe2772024c96309fe143c66f80a702ba20fc1a680f300ae06fc279814902620d9c0c5896105921eb44e089110b36)))) (q (q (q (ReplayFast.packedGroup 6 0x63c222815900e604420c7c507057a07c426b829703ee355a0acc44502e2086444286730c9e1dfc4ca887d08c6141c436801702fa091a07dc507064a0e8c057c20f045d01ce339821910ea169c327877f10fa105c1bc8017956621ba008c015002e00441c28073004207640e580af03b2072c10082fb061a091445984370f661c6c10d8308815f0bec3a14011802a063c00b8073004221ac3f1801103f2077c4598031043612642798503110a1c3c43a407384e60a5c1638073039602bc18b824301ce0a6a057c461045101ce16381d6802f0e140c7826b002a0a540b883110cea008419080171056224c451845b0e82040200bc26b052a05c433a82c30c9e1dfc3c487870f0a265438589c50dea1b84366801700e611c401d8101015e0bec17b82f9105a1d6c1b280fb0a060bb2080c471029a0b141e8827a815f0bec17b82f9105a1d6c1c182a11a16006411e40738f6e20cc5b882f7115e0e0c512883504a62dac0808159015e01cc1014017852a0bec17c8017185a067c176823906110c860c7826b002a0a540b883110cea008422a864f0f0a1b3418ec171063221d4442882907a20b14238827b950a05ca0c7c311002a063c09c845504f61f8c09c886b0cea27c409c8293040a278c3c18305001221b443787c904961dfc08885a70c9d09ee163827a85a315043f2427b8272075a0c7c01504120a4c0c78295022209ac188827b053b08241498205063509ee33a845510ea169c23882e30c9d00860c38257063a0b3c22a82010fc6061c15e82830cea21ac4148875062e116c3bf87890f0e013c37a86e100420e4c1ac8885053a0b4413d431d830e095c0c38173052a0a0c0c382bd07a20b3418c831b85f603f218cc8290fc621d40a6888482a7054c0884311896625fc3f589c705b9041e083822682e324a40b883a685e700bc17181f282e324a43e1401588fe005208dc327023634d201cc0e70071000e0b8800282af055c00141138226000a132c265000501a6034800285e3114c00142ef87be000a08ac11500050bb663a800285cf255c00140918122000a171c40f00050b861cf800285bf1cdc001414f829e000a16ecbab00050b5e1c0800285ab20dc00142d39282000a082c1050005007600e800284f309e4001425984b2000a0c3c18700050b3e5c7800285070a0c00142cd85c6000a087c10f00050afe1a180028237046c00142bd8846000a158cc5100050abe3268002855b262c00140b98172000a154cb3700050a8e151800283e307c4001410d821a000a13ac27500050a9e60b8002854b0dc4001429b92ee000a14cca7d0005023e0478002852f16c4001429592e6000a149c43b000500be0178002851f2274001428b8b22000a142ca0700050a062d7800284fb1884001427387f2000a135c58f000509a617780028087010c00142098412000a131cbb50005097e6ae800284bb0a54001425b9a66000a12ac7d1000509466038002848f257400142459036000a121ca71000508fe69c800284733344001423584c6000a119ca37000508be5a7800284530bc4001422788be000a112c431000508866018002843f316c001421d957a000a10dc5b90005085e5d4800284272edc0014211975e000a107cafd0005082e57a8002840f165c00142059482000a0fbc5e1000507ce2bb800283d715b400141d9844e000a0e5c213000507162dd8002838717c400141b587c2000a0d9c5710005067e1f28002832715cc001418f8aea000a0b9c5790005058e4be800282a716f400141418bce000a09cc21d000504d61ed800281c316fc001402591a6000a010c1cb00061e1c37087890dea010c06e87e305360b541fd88750ae6080402a85ad07a20e4c203822d13c1005601288a5110e1ff403a8129108a245c198802111b600544b68cf3059e04e40a0813501c20d9c17b88c102c607dc21f8713097626544e2819312a1038607980e08283236c4b682cf19e616b450487890f0a1c7436689350baa05040fb81608283000c17180a88273000c46d8cf312da1ff403a88450252245c1bc814109b204e20a0c2cf0b5a1f5450484c10a8a1dfc3c289930c1218044e286cd037e06cc0c781c504a629740f240158006229400a8141024104e651b80a88043000c4438129122e01d442288a5004204e44b6815300060b142d68331098211c433f864f0f0a1b3431b85d51aba02a20a9c4d90039050618b888312a104e603a88a50272005418b80c4826b000c079828509b204a403a8085082a24ac5a783f708da02642b681e88253102400141218006010c0a9840903d20bec17c83f706420f3a00ac00301e60a1426c80750086275c10988ad002a176c22387f909a501b6267806c818b000c1a580f305f6007417c830f099e089c3bc4075800610ec520821d05f60be41de40598006010c16a815307f601a410382b0804b009400488da804b000c44388a5036a05044228025027225b40628075000612340a0813901520f9407d85790932016424b40c5800616a419984c50cfe193c3c487870f0a1bd437086cd02e60fe408940258006009403ac227015100960018141004a109448b8219108a089406288a5066604a406b807512da19cc38d864f040a04d43c440758006035c02a80430d3217042bb812107a21244551846708161ccc3958135040a01d435641298006) (ReplayFast.packedGroup 6 0x5c400288e3110a19fc01983f7002213fc0b1864f0f0a1b3403480c30cb207ac28d843503fa0e1c2fe8279105101a607882ec80b3005c00a804100660fdc149820503d211b402c822f0326070c04f874a80b3005c00a8293040a00cc02083f704fa09040f484ff086a035454584510cad0106008808f014500ce00884cf046601040088015002e016401984cf04660014010809f00d2143c3a581f708da174c039809903fe0d441e780e300d901ce149828b050d01a6057849280bb140c03b4059899e13fc23c804700ee18f402c8a8a806700440478096802f005400880330a0e136445e80150066001400b802f8086095a00bc005002a00cc0c7805d07ee00bc4718445110a19cc010886f002e09fc075401782fa005a017c0110a0e1364128844509420a4c0348043005e0a2c459819280d30a4c00884d9087205ac21a810d048227c4067405d8022005425084d90a0e01dc074830304ae010c29784f100b312b408c81688067001400a803309de2f3432a8043838607dc3884033800a00cc03a80150282010c034865909fe1c4414481fb0bb500ce0eb8011099e08cc019804181e60bec17c80408067017402c8011099e041c002803280bb016400884cf020e001403a82b50cea21bc435886d10ea1744260877f0155001600a801100ba0cac00284d903c6009601c82f0800b005402e832b002201cc0028087025203cc1a582f907ee0c3c0a78024818708ec0fe80248147008400a8011026a136c139826b052e0a6409d82d8810f017403980050a020054195824b0042073c43e819b10ea20a433f84b702e20fdc23882c50c9e1e1436686370baa194c632809911d9019e19582f70caa2f341054005802a0cac1258021002201d40478293040a001403383f7050a08ec04381e9090a0acc061846d0732028c3a5847d0985025e139817504d501ce00884cf0466005424e80c500ba0cac01081cf033619fc43a84c108e2169c03985011052193c16287870f0a1d643668637179e17542fe865303061322039c32b04960a4c0338285010e1214061839902be025c561405d802a2acc008805d03ae03cc1a582fb018a0c3c18b824280bb0044267810700e60054125817100ba004424e84cf018a140433a886b10da21d42e884c10d8901ce00a8293002201d412581d7099e01cc0fb820b09fe2f5409d80e90366047412080cf89aa0aac0a340738022133c1498075005e0a2c0c988b302b62abc08584de80bb005417b8ab300b2075a02dc13f1055016600884cf008e08cc0394021802a008400a8187057a0164067815700ba015c07d8283030e0af4442886f10d620a443a886d06da130402d8d43018f140c15f405d802a061c15e80cf02ae03ec141805911c6017415f80c704ae205418484f309fe140c0df87ad1239033e00a8187019e095a075ca0510d620a443a886d190210fc52584bb0e2611ac43e40cf80b2033c00a80fb0506061c15e8011006719d4471886f10d620a443a886d062e2824019887c819f00540c3810f057e031c12b84ef09fe0a7c388405980b20052039c011099e333c0d04059821e19c415f84ff01f605640c3840d04960eac16682bd050600444358875062a14040b884c1099e06843278ccf08ee1eba023c305060608cc21a4039829613ec2b2402584762e540f44011804a005402b8011004a00542cf8039098a008416f82f50656073c4148c05034a19fc16285a90bfa193c3c286cd179e09e415e8874802b23fc00a4025804a21c417a8010804b004400a859f004a2acc01cc2f5001221ba012c011002a167c01084c5004a00e419d82f50baa19d43d38b4704160b142d484e505fa193c436877f0f0a27143668b13153e22c201cc2df05ea20a2012c0110b3e131401082df057a009408d82f5105221d443785ad1a4600f2012c59f05ea092c4148875063222141e8871b040205ca010c2ff030e0b3407d8c5e8027067c07b84988023004447f801300221fa4447833311fe00942838445031e008408f8ab311f6237c10c88eb118a19cc2d383791331009600887e9111e0ccc47f83c9079619d4188831711d60b1c46f8009118a092c47d85a708e21014214864e8023004400a801380ae0e14039867f0c4e0164188819b002601d40b880cf0c9e00e40238201004a0b1437880091191033e19981c903620662023c62702e2002433f87850d9a00e44178101119100e63c286cd0f0e1d641958655006a0ac463d8bcd0baa06e4075891c8027066c039867f0c4e0164188845510ea11c42d3864f0f0a1b340098829063a0b1468a40138f0a0a4c102803913e2081c3c182c91632027c0678285050e004c1718a490415004e63280470025066e139826b033604e40fa82fb04a9066e13582bd026a082c524803103f2027c18340738336055c0e7807282af0cbc0ab41cf865604b20cdc135057a0b9c1358115149200c40fc830d11ea0c1a0acc32b021d01660c382bd050601640b880fb08aa0c44442867f0c9e1e1c3ac86e10f121bd435a886b10ea20a418c847100aa26741e88b6f039e075424e84bd09c22f7a07dc187059a0c6c16b403985260bca008c0150022141c0108ab301f6072c0ec8039042d03ee00a801100422acc138818f070a0864222829d02e20bdc03986730012193c0cd877e80e7002446c4021804203ec1c2845510d6)) (q (ReplayFast.packedGroup 6 0x193c3bf8785138a0bac36684a507160e245f386350bb2175c1304033800a133c008809b034e0afa018c00500222d1c08881530d2a0ba41d280bb0121005e4438017005701b425a401788aa221c00b8005002221ac43a87e301ba19d42d0864f0f0a1b3425a870f18ae2f9a00bc887012e001433c888708aa00443f5859b0c9e1e14366800510f621d428186488023001402383fd0022005c22280330d2e13740f1804100560a341a5856301160bec06082b1078e062c2be812301260e62015c02b002f004400b81290545005e0088047002e01841a2805b0c4e00c41958159072e110c031887b026a136c22c805f0a75018e0e8819680bf0d1418081ba8063016c008801710f6011c01880050c0a19fc2cd834510fa149458380630f321e5c1b586e50d920a4457c858480b721ec0428884802f005c43d403d865600f432b8021800a10e40a440178022008400b403d8416195200bc047010a221433f808f00ce005a010c011010a023c0464011808e004434b802100520044015c87b00432acc0234011808e0044010832b00520014023832b056231ec17a865700b204b45e68aed0cfe2c2c00686da8043004401082f5070a017c015833305b60384108821d130100ae002804704c6250c2cd86750c9e1dfc4e2806880430044010804704c6016407d82f5000a0b6c0158605007a016c16282d1008b00142cd86050cea06e4262864f0efe1e243c286b50d9a2cc4022403d826a089c16e84cd083e021c0738239039610da015c1350132089c16e830901ce0a3c11c402185ea011c1318021128600ac03a4021826a140c07c8498802321ec3f18005008e00f40108085110a04d41958065093a00441cb81a508861474051832702fe0b4c2be838d078a025404e816c814700142fe84c50cfe166c327816f0f0a13cc366865304f21f3424c809d15de27e44144011800a01942628047007a008404288850cfe166c22a864f0efe1e2435a849d026a21ac00884b905a6035c52488ed001501960028047007a008404288850cfe166c19580a30886147443e8005098a166c113806509e605fc0b740a3898a06e422a864f0f0e21f411382dd099a2e8a010c32b004100f601e887a812f098c0884075800a20e400d8898807b011c03a8085012e00c400288850cf2166c4bf817f0c9e1dfc3c387850eb21b3401e409f89e60afa01ec0050cf218143d387e310fa20a40ce852504f2154c0dc803c806304d411382dd099a13fc28781a7089208e40188c208133253c18b88a2812f021403a808d80da2212043c0050a1e13fc2958aec80db01b40024085826a011c0e2807280eb04d402380e100e60444032807501a21f8a03ac00512fe166c33c86050c9e1dfc4e28b9710f9019616980e1026a089c26684ff0a1e112403240738282064a023c945008e221c26b80c880db20a400d886a80d32264027873a80970acc06f4047808e221c0948944808f01b444387fd12fe01a417a8005108a0cec4a88047128a04d40dc88a509060e7411b81090bfa01cc338867f12da071418f87070dae1b9409b84a30096147408b812b093d01ce00282370676168c32781950efd01a6034888680db221c4a280db05b901a6070811280b304e41534047808e221c4a284d7010a03e4134404f986a0012015c0e1027200ac0f94047928a221c002813501f2126421981cd05ea229442282f71182003433f896d022a08fa00bc00510d620a4006886c8023001443587e3105221f411b8194801704d424c4005800a0bd40054007802e195a002c007000a0044005820d000a1e8a020c1c3011900e634b86550cae13f410540338d2e043a017c34b05f60be4686802e800f00141068007000a002c008832b005100be18781d90f2500ae10882f905f608741e6402198f60ac432b81431585001e00280070419005e1588214800f001c193800b002e0be416d87c105f60054198878c800f002c0038005054500561a581d91961001e008800b000a226400280170496250c1d58317000a017c33a88e70f7e0fc43f988390b521e443bf87890f0e1e1454e804f0dc21d6436680070baa070c0fb81870f6a0b1427288b0800f001441c87bf0cb2001c279890b14de1c3c00a401785260be4108813905f608741e68208802b07040e34011800a2512005c00510f5001e13983f503ea0a02002c0150022001400b82f5000e0bc434b802f0101001e00a80050056005c0108041000e00e41fb850f05fe0c0417e8783001607dc23685d304920e1a015c011181e133c1198c20800f010400a8005007213cc28180030436001c442886f056a32f443a402790de21d42a28828800f01040028015002e00e4001821b0a06143c0088345000e0bfc18088850f0603c4119800b096600ac11c802702a203fc0194039800a004417f830100d21e0a019c87d10e21e9c43a82910e7e26843aa879503cd005e00884ff05fe0c040348434800b00540088017000a136404082f10072052c02381d3019a040a002c017000a008400a801100660164094807502420fdc0b8808700da01cc2878503102a247428b83671a022ec2039c01100ea021c036822f01e61262036c01101e613fc17d82f905da10d202cc033002e005402083f700b201b4039850f010e1d2c005809e810f07dc04c407380da091c00a406d8082005c00a815700b2) (ReplayFast.packedGroup 6 0x400788d90b3619cc1c280190036008402c82190c9e0e1400780190036008417a80010032006c00788d90ce61dfc4e283850042223402788008043221433980030592049200dc38500120004001820d000203ec46d4019801e0e1401080190012001400088d9105e006c00ec2f5111900660028019001e0e1444286050ce6166c00e4021870a00240008021041a000407c88db0a060bb40724021800a003c088859b0ce6181400c8385003b000c19c80dd0c9e1e1436680bc8033000410680c703ca005e0638886801f0004106838500120004007849a8023168c691400f870a00240028001070a131433a800f11b605040088d35105e168c327877f132a0bd40028001105e34d444684ed04be2fd200ac503055100460008275102a0aa2007c00300120e12001c86f0003000c17a800f0022123400180010052000c26c801c8023000c0008047000a00440018001001e005c19580150caa0bec02d82f9086a19fc17b800d0425005e000802f00050046001800106961f0400780330002000c1a587c1027201440078011002e195c63d830f01de03cc285401780060d2c3e08c5d00060d2c3e0813900a20bec01e862701e60be43c981dd04be00840de850880230004001800f065600ba000c00f00022294195865705622bb444c4001801e000c000848d011200140088017001e000424680030136032c2908028802f003c000848d002e0ac463d828d00662c2a00bc005001e000401680170b36189c1c28333002200ac2468003013623fc4228139006a14840b387910efe26540208023025e029421785cd00320f9c0b94041801e12342964035800a166c199895107da04245c9822d00820dac01a85fd06bd010608488fd174900d600183490272123424f851d091e129c041874504ce0f1435a86b88067000c1a4848d1576029c1cc402d8006004448b8833069202fa00bc3a7002e00ca000c005001e000c00887eb006a06c42d180010cfe003432787850d9a00b419581590caa0b142ea863708e20182016c16100050006020802d04c600043fe402d827a25b2000c0050096000c0208105000217f411b80110fd6098c01688c100be060403181b900aa0dfc18f88cb0dda1bcc11886d700a601344094055800a015438287070d621b5c15c813680c70014020804b000603e4031820113a60dac2554063800600b418784c909560bec05481a307320ee403d817a80bf000c00882cf044a0b940c880b50c89010619583ad12d900d61c2804100c6003c001805f0656195c279870f006a04cc41c405f800a010433f80110fd6166c199864f0f0e018c23886e10b3a18643ac877f132a1bfc0078003108a254417b88c1101a017c13b8065037211d44c284110741019600182fb01ea084202fc0050006004404d81ab00bd018e0018011106606344854041800a003c0018011074e098c1d6884502ba054c11082e904de11bc17c824c802f0eb417480030692096c001834900220514108400f800a000c00780410c0a005c0008047802a2d9a00bc00f00060d2c3e0801704ca317200bc003069605dc3e0400f800a0104302862700060044339859b008e20c4449888f0fca2294031824f08b6003c3bf87870f0a271437087590d9a09e432a8697002e0962031c1990005011e00280410b3619cc0018011008e0e1410c83330c9e1dfc4e2804f00c6019434b828d0caa0bdc109406380060044030c2f7115d011e002804100360c5c0308063000a166c3398605070a0ccc52b877f0f0a26543af89c50d9a293c42f804680cb00142cd867300061ff417b833314ae23043bf89c5009d018e002804100360c5c0308627000600440318065001e0962032c005057e13cc0c38003059e00441a481ef00fa1c3c1c24063800a000c0208011013621140d5805f01d9018600280030022026c419890d031a017e271826c8083010402dc003005e098c1bb40418082228c13188a480830014025804100b60e1460c803900be05544b6405f800a000c008809b0302132c136405b800a01040018675001a016c17b88be80b7000c13181608097004448b826312290106002800300220e9c1318917108a1ff42d0813905ee0d240a982e104420ba410c8333118208b40208c79172626544a8877f0c9e1e443388675099601ac26984648083012c002403d800a000c1a587c100770bec09c83a702a602e407e81f2804b1364012403992a211144a7403384460e9a015c00501361fb4290802a8007000c01c8886805708643f940038056189c001803d110d00c65e682b103b500ae25a8886802f001430284a508e22f9c01d8635057617642eb82cb17d621fc522818917c1000e43d8887002e000c00280110136303c00280110e5a12d2001c0050cea00443f58017110e000c2c9817f0c9e1e1436688750fc620a425a86270c0a0534007827907a2064a001c0050cea004443a87e30b42000c23880d105fe193c3c286cd144217541808783137a087a001c11102a6000c0394017910e005c002801110e21e9c43d886b10ea075c01586750982168402e834f0062181423880330082016c3aa877314662f9c31a82bb0bb2175c1658a4510fe06bc5f0405b800a181431385a10cea1d7c4e2862906261612023c0050c0a12942388be70c6a17642eb82cb02ca2faa020c00508e218142d084c10cea))) (q (q (ReplayFast.packedGroup 5 0x2417a800c80170004002801511b6002c004800f0c4e166c34e8021066e009c48b84c108e2005c2a28d5b014217f430285d500f1009e0038129001100860008005000e236c422813901650056003800901e6140c17c82fb05da02b2007c005001e1a0c0048013002a0036452800d0dd5005e003800514121dfc3af85a100ee25441f68015114a08dc2c3401585ea0022009c01b1089003e00088db002a2362005c013001300040038005001e320c00b867f001600841628003110e002467184b3096e130438b86ef10ea21f409a82dd0276056c105817305fe080405b886a804300040058017001e320c0018887004e008443a4027837e00a2010c007030e04d426d82ef046a06b2005c0070002001400180b1002e19fc0078c830b46093c43887a7110e031c02e850310fa002c25b8875004e02ac23883ed0c0e17fc3bf87871ab61cfc3ac85d9152e13e403f40178002003c64188850006005c0158009096e130443e88750042089a015c885002a221a00bc885002e221c1ec8021910e003c28784ff01a5003e00280070042003c2cd800306d200ac1648367176221d404788288057001c4438021000606fc1b4800f1052023c43a8029813e1eb2007c007000a22144438141004200a4001836706d21a0c4148023011e054c43a85a109822ec432782b70f121c7441e8379001d00a6443888504ba20a2010c005000e02c400183690042166c00b88870a06002c62a887509820f0a011c007006e20a2010c885110e001c001805d0a060124414887d062e00da00dc0050076001a008c005000e000441782fb01723542003c007070900260088004800f0024003401381f60792007c32f0092143c098400780021f9c0038d470391001e000800711b6000400789df024d001e000820d00021f9c00d867f000e004c43780210002351a010c005000220bc446801f801a2002009c005000206e4262859b0cfe193c3c3875911b621bc02c88c914de13cc000865903860abc07240078002000c009800711b5004e000801b0c4e1a74281801301c9006e000820d0002003c46d801980022c6c06c400f800a0e1400780190036008419c8677036e0d9c00f86050b360b245408a01076e131c25f84190e261c5438c837b06fa1d7c4e286dd0d9a217c01f8583160e18d431983ef0882175c394841d0d56139c2748070803f00040028339003e0e9c11585a31382131410c84bf12da141c11380388043000400d8019001e0e1446c80211a6a20bc11588db008a083400280010b3619cc302825704f2010c3ba81f10dfe116c4644021800208340008385001e006400d802100460bd40e44023800a) (ReplayFast.packedGroup 3 0x260038011001203cc005832703da04e4187400b800a001c004800f001a03ec00882c900160d9c2cd80f314fe12cc16a40118002002400e80050002003c33f80090022007c4174011800e00042c58008801f001c0028009001a03ec00580f3001e0d9c00885a3066e0b046918bb1096612dc5ea81150026245418582ac802708fc16e894e8023001400786830012003407d800b074e006c0a0817903da08fc0188833065e13041bc81a91079003e0008009001a006446c8011003a00140008675003e0022006c0070002002c00480f311b606fc0068845002601bc17a891707361eb427981dc801b000400288db0d06)) (q (ReplayFast.packedGroup 2 0x1c079800909b20b52001c009110e015c003800b0006093c00280e301e21e0c17f806c800b00241eb4003800e00140018009110e111444286810a0e002c058836909b2008c24981b5001e0de41758713075e0032007c0070012141c222808105e200940a581e1054900360048507057d002e4438007030a) (ReplayFast.packedGroup 0 0x6000410640038006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h58 h60 h89 h94 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,Z1827,Z2808⟩,⟨⟨Z292,(R (R Z4028 u26 26) u50 50),Z292,Z292⟩,(R Z1070 u69 69),Z2056,(R u60 Z3282 60)⟩,⟨⟨Z496,(R Z4100 u62 62),Z496,Z496⟩,(R u121 (R u89 Z1277 89) 121),Z2362,Z3574⟩,⟨(R Z704 u94 94),Z1565,Z2604,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3976,(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,(R u37 Z1873 37),Z2855⟩,⟨⟨(R u71 Z332 71),Z4045,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1145 7),(R (R Z2191 u41 41) u59 59),Z3318⟩,⟨⟨Z538,Z4117,Z538,Z538⟩,(R Z1366 u59 59),Z2385,Z3632⟩,⟨(R u71 Z742 71),Z1597,(R u60 Z2655 60),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3994,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,(R u37 Z1908 37),Z2907⟩,⟨⟨(R u71 Z370 71),(R Z4063 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1193,(R u60 Z2240 60),Z3382⟩,⟨⟨Z579,(R Z4135 u42 42),Z579,Z579⟩,Z1423,Z2434,Z3719⟩,⟨Z776,(R Z1655 u94 94),(R Z2698 u124 124),(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z184,(R Z4011 u50 50),Z184,Z184⟩,Z996,(R u101 (R u71 Z1997 71) 101),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z469,Z4080,Z469,Z469⟩,Z1221,(R Z2274 u124 124),Z3467⟩,⟨⟨Z605,(R Z4154 u50 50),Z605,Z605⟩,Z1502,Z2482,Z3787⟩,⟨Z802,Z1755,Z2784,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,Z1843,Z2815⟩,⟨⟨(R u7 Z306 7),(R Z4033 u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1077,Z2060,Z3293⟩,⟨⟨Z503,Z4104,Z503,Z503⟩,(R u89 Z1316 89),Z2368,Z3579⟩,⟨(R u7 Z713 7),Z1571,(R Z2619 u59 59),Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3981 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,Z911,(R u101 Z1889 101),Z2862⟩,⟨⟨(R u7 Z341 7),Z4050,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R (R Z2217 u105 105) u123 123),Z3324⟩,⟨⟨Z546,(R Z4121 u50 50),Z546,Z546⟩,Z1399,Z2392,Z3651⟩,⟨(R u71 Z751 71),Z1605,(R u60 Z2665 60),(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3999 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z961,(R u101 Z1934 101),Z2911⟩,⟨⟨(R u1 Z398 1),Z4067,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1197,(R Z2245 u42 42),Z3388⟩,⟨⟨Z587,Z4140,Z587,Z587⟩,Z1431,Z2444,Z3742⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3926⟩⟩,⟨⟨⟨Z188,Z4016,Z188,Z188⟩,Z1018,Z2022,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z477,(R Z4086 u42 42),Z477,Z477⟩,Z1226,(R u37 Z2291 37),Z3489⟩,⟨⟨(R Z646 u69 69),(R Z4160 u62 62),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1523 u26 26) u62 62),Z2486,Z3805⟩,⟨Z808,Z1761,Z2791,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1848,Z2832⟩,⟨⟨(R u71 Z319 71),Z4037,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1100,Z2158,Z3300⟩,⟨⟨Z519,(R Z4108 u50 50),Z519,Z519⟩,Z1341,Z2373,Z3613⟩,⟨(R u7 Z722 7),Z1583,(R (R Z2642 u113 113) u123 123),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,(R u101 Z1895 101),Z2880⟩,⟨⟨(R u71 Z362 71),Z4054,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),(R (R Z2222 u105 105) u123 123),Z3335⟩,⟨⟨Z563,Z4125,Z563,Z563⟩,(R u60 Z1403 60),Z2411,Z3658⟩,⟨Z765,Z1629,Z2676,Z3910⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,Z975,(R u101 Z1938 101),Z3198⟩,⟨⟨(R u65 Z424 65),Z4071,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1201,Z2254,Z3427⟩,⟨⟨Z593,(R Z4145 u62 62),Z593,Z593⟩,(R Z1442 u124 124),Z2459,Z3756⟩,⟨Z790,Z1712,(R u101 Z2742 101),Z3930⟩⟩,⟨⟨⟨Z261,(R Z4020 u26 26),Z261,Z261⟩,Z1022,Z2028,Z3264⟩,⟨⟨Z481,Z4090,Z481,Z481⟩,Z1231,(R (R Z2325 u105 105) u125 125),Z3512⟩,⟨⟨Z664,(R Z4167 u62 62),Z664,Z664⟩,Z1556,Z2586,Z3825⟩,⟨(R u1 Z823 1),Z1788,Z2796,Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z3972,Z35,Z35⟩,Z903,Z1867,Z2839⟩,⟨⟨(R u71 Z327 71),(R Z4041 u42 42),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1127 u94 94),(R (R Z2168 u105 105) u122 122),Z3310⟩,⟨⟨Z526,Z4113,Z526,Z526⟩,Z1358,Z2377,Z3617⟩,⟨(R u71 Z733 71),Z1588,Z2647,Z3885⟩⟩,⟨⟨⟨Z88,(R Z3990 u42 42),Z88,Z88⟩,Z932,(R u101 Z1901 101),Z2886⟩,⟨⟨(R u71 Z366 71),Z4058,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,Z2230,Z3351⟩,⟨⟨Z572,Z4131,Z572,Z572⟩,(R u60 Z1413 60),Z2424,Z3665⟩,⟨Z771,Z1638,Z2683,Z3916⟩⟩,⟨⟨⟨Z164,Z4007,Z164,Z164⟩,Z982,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z441,Z4075,Z441,Z441⟩,Z1215,Z2262,Z3439⟩,⟨⟨Z597,Z4149,Z597,Z597⟩,Z1447,Z2464,Z3762⟩,⟨Z796,Z1750,Z2769,Z3937⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4024 u26 26),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1046 u5 5),Z2033,Z3272⟩,⟨⟨Z485,Z4094,Z485,Z485⟩,(R u121 (R u89 Z1270 89) 121),(R (R Z2354 u42 42) u62 62),Z3524⟩,⟨Z678,Z1560,(R (R Z2592 u113 113) u122 122),Z3830⟩,⟨(R u89 (R u65 Z845 65) 89),Z1814,Z2802,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z865,Z1836,Z2810⟩,⟨⟨(R Z295 u69 69),(R Z4029 u26 26),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1072 u69 69),Z2057,(R u60 Z3283 60)⟩,⟨⟨Z497,Z4101,Z497,Z497⟩,(R u121 (R u89 Z1279 89) 121),Z2365,Z3575⟩,⟨Z705,Z1566,(R (R Z2615 u49 49) u59 59),Z3861⟩⟩,⟨⟨⟨Z61,(R Z3978 u62 62),Z61,Z61⟩,Z908,(R u37 Z1879 37),Z2856⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4046,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),(R (R Z2193 u41 41) u59 59),Z3319⟩,⟨⟨Z540,Z4118,Z540,Z540⟩,(R u89 Z1378 89),Z2386,Z3635⟩,⟨(R u71 Z746 71),Z1598,(R u60 Z2656 60),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3995,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,(R u37 Z1913 37),Z2908⟩,⟨⟨Z386,Z4064,Z386,Z386⟩,Z1194,Z2241,Z3384⟩,⟨⟨Z581,(R Z4136 u42 42),Z581,Z581⟩,Z1425,Z2435,Z3722⟩,⟨Z777,(R Z1656 u94 94),(R Z2699 u124 124),Z3923⟩⟩,⟨⟨⟨Z185,Z4012,Z185,Z185⟩,Z997,(R u101 (R u71 Z1999 71) 101),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z470,Z4083,Z470,Z470⟩,Z1222,(R Z2275 u124 124),Z3469⟩,⟨⟨Z609,(R (R Z4156 u50 50) u62 62),Z609,Z609⟩,Z1503,Z2483,Z3789⟩,⟨Z803,Z1756,Z2786,(R Z3942 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,Z892,Z1844,Z2817⟩,⟨⟨(R u7 Z315 7),Z4034,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1079,Z2061,Z3294⟩,⟨⟨Z509,(R Z4105 u42 42),Z509,Z509⟩,(R u89 Z1317 89),Z2369,Z3589⟩,⟨(R u7 Z714 7),Z1572,Z2630,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,Z913,(R u101 Z1890 101),Z2869⟩,⟨⟨(R u7 Z343 7),Z4051,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),(R Z2218 u105 105),Z3328⟩,⟨⟨Z548,Z4122,Z548,Z548⟩,Z1400,Z2404,Z3653⟩,⟨Z758,Z1606,Z2666,Z3905⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,Z964,(R u101 Z1935 101),(R u60 (R u58 Z3064 58) 60)⟩,⟨⟨(R u65 Z415 65),Z4068,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1198,Z2250,Z3390⟩,⟨⟨Z588,(R Z4141 u50 50),Z588,Z588⟩,Z1432,Z2450,Z3743⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),(R (R Z2722 u49 49) u61 61),(R Z3927 u50 50)⟩⟩,⟨⟨⟨Z189,(R Z4017 u26 26),Z189,Z189⟩,Z1019,Z2023,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z478,Z4087,Z478,Z478⟩,Z1227,(R u101 Z2304 101),Z3500⟩,⟨⟨(R Z651 u69 69),Z4161,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1553,Z2487,Z3818⟩,⟨Z809,Z1765,Z2792,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,Z1864,Z2833⟩,⟨⟨(R u71 Z320 71),Z4038,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1123 u94 94),(R (R Z2164 u105 105) u122 122),Z3304⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,Z1346,Z2374,Z3614⟩,⟨(R u7 Z723 7),Z1584,(R Z2643 u113 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,(R u101 Z1896 101),Z2881⟩,⟨⟨(R u71 Z363 71),Z4055,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),Z2223,Z3338⟩,⟨⟨Z569,(R Z4128 u62 62),Z569,Z569⟩,(R u60 Z1404 60),Z2414,Z3660⟩,⟨Z768,Z1630,Z2677,Z3912⟩⟩,⟨⟨⟨Z160,Z4004,Z160,Z160⟩,Z976,(R u101 Z1939 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4072,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,Z1202,Z2256,Z3430⟩,⟨⟨Z594,Z4146,Z594,Z594⟩,(R Z1443 u124 124),Z2460,Z3757⟩,⟨Z791,Z1725,(R (R Z2748 u113 113) u125 125),Z3932⟩⟩,⟨⟨⟨Z263,(R Z4021 u26 26),Z263,Z263⟩,Z1023,Z2029,(R u60 Z3269 60)⟩,⟨⟨Z482,(R Z4091 u50 50),Z482,Z482⟩,Z1233,Z2329,Z3514⟩,⟨Z671,Z1557,(R (R Z2588 u113 113) u122 122),Z3826⟩,⟨(R (R Z833 u25 25) u49 49),Z1791,Z2797,(R Z3951 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3973,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,Z1868,Z2841⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1128 u94 94),(R Z2169 u122 122),(R Z3315 u124 124)⟩,⟨⟨Z529,(R Z4114 u42 42),Z529,Z529⟩,(R (R Z1363 u25 25) u59 59),Z2379,Z3618⟩,⟨(R u71 Z736 71),Z1589,(R u60 Z2652 60),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3991,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,(R u101 (R Z1904 u69 69) 101),Z2889⟩,⟨⟨(R u71 Z367 71),(R Z4059 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1186,(R u60 Z2231 60),Z3353⟩,⟨⟨Z573,(R Z4132 u42 42),Z573,Z573⟩,(R u60 Z1414 60),Z2430,Z3666⟩,⟨Z772,Z1651,Z2685,Z3919⟩⟩,⟨⟨⟨Z181,(R Z4008 u42 42),Z181,Z181⟩,Z992,(R u37 (R u7 Z1973 7) 37),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z451,(R Z4077 u62 62),Z451,Z451⟩,Z1217,Z2264,Z3446⟩,⟨⟨Z598,(R Z4151 u62 62),Z598,Z598⟩,(R (R Z1469 u25 25) u61 61),Z2465,Z3763⟩,⟨Z797,Z1752,Z2780,Z3938⟩⟩,⟨⟨⟨Z284,(R (R Z4025 u26 26) u42 42),Z284,Z284⟩,(R Z1049 u5 5),Z2053,Z3273⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,(R u121 (R u89 Z1271 89) 121),Z2356,Z3534⟩,⟨(R Z699 u94 94),Z1562,(R Z2593 u122 122),Z3831⟩,⟨(R u65 Z849 65),Z1817,Z2803,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3962 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z876,Z1839,Z2811⟩,⟨⟨(R Z296 u69 69),(R Z4030 u26 26),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1075 u69 69),Z2058,Z3284⟩,⟨⟨Z499,Z4102,Z499,Z499⟩,(R u121 (R u89 Z1280 89) 121),Z2366,Z3577⟩,⟨(R u7 Z707 7),Z1568,(R (R Z2616 u49 49) u59 59),Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3979,(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,(R u37 Z1880 37),Z2858⟩,⟨⟨Z334,(R Z4048 u62 62),Z334,Z334⟩,(R u71 Z1158 71),(R (R Z2194 u41 41) u59 59),Z3321⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,(R Z1392 u123 123),Z2388,Z3644⟩,⟨(R u71 Z748 71),Z1600,Z2657,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3997 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,(R u101 Z1932 101),Z2909⟩,⟨⟨Z387,Z4065,Z387,Z387⟩,Z1195,(R u60 Z2242 60),Z3385⟩,⟨⟨Z583,(R (R Z4138 u42 42) u62 62),Z583,Z583⟩,Z1426,Z2437,Z3724⟩,⟨Z778,Z1657,Z2700,Z3924⟩⟩,⟨⟨⟨Z186,Z4013,Z186,Z186⟩,Z999,(R u101 (R u71 Z2000 71) 101),Z3245⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,Z1223,Z2276,Z3477⟩,⟨⟨(R Z621 u5 5),(R Z4157 u50 50),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1508,Z2484,Z3791⟩,⟨Z804,Z1758,Z2788,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1845,Z2824⟩,⟨⟨(R u7 Z316 7),Z4035,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1094,Z2154,Z3298⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,(R u89 Z1322 89),Z2371,Z3591⟩,⟨(R u7 Z716 7),Z1581,Z2639,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R u101 Z1891 101),Z2875⟩,⟨⟨(R u7 Z344 7),Z4052,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),(R (R Z2219 u105 105) u123 123),Z3330⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,(R u60 Z1401 60),Z2408,Z3654⟩,⟨Z761,Z1627,(R u60 Z2667 60),Z3906⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,Z969,(R u101 Z1936 101),(R u60 (R u58 Z3067 58) 60)⟩,⟨⟨(R u65 Z418 65),Z4069,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1199,Z2251,Z3397⟩,⟨⟨Z591,Z4142,Z591,Z591⟩,Z1434,Z2456,Z3753⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),(R u101 Z2729 101),(R Z3928 u50 50)⟩⟩,⟨⟨⟨Z190,(R Z4018 u26 26),Z190,Z190⟩,Z1020,Z2025,(R Z3261 u125 125)⟩,⟨⟨Z479,Z4088,Z479,Z479⟩,Z1228,(R u101 Z2311 101),Z3508⟩,⟨⟨Z652,(R Z4163 u62 62),Z652,Z652⟩,Z1554,Z2579,Z3820⟩,⟨Z811,Z1773,Z2793,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,Z901,Z1865,Z2834⟩,⟨⟨(R u71 Z321 71),Z4039,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1124 u94 94),(R (R Z2166 u105 105) u122 122),Z3305⟩,⟨⟨Z523,Z4110,Z523,Z523⟩,Z1347,Z2375,Z3615⟩,⟨(R u7 Z725 7),Z1585,(R (R Z2644 u113 113) u123 123),Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,(R u101 Z1898 101),Z2884⟩,⟨⟨(R u71 Z364 71),(R Z4056 u42 42),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),Z2228,Z3339⟩,⟨⟨Z570,(R Z4129 u62 62),Z570,Z570⟩,Z1411,Z2418,Z3661⟩,⟨Z769,Z1631,Z2679,Z3914⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,Z977,(R u101 Z1941 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),(R Z4073 u50 50),(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,Z1206,Z2258,Z3434⟩,⟨⟨Z595,(R Z4147 u50 50),Z595,Z595⟩,(R Z1444 u124 124),Z2461,Z3758⟩,⟨Z794,(R (R Z1737 u42 42) u50 50),Z2753,(R Z3935 u62 62)⟩⟩,⟨⟨⟨Z264,(R Z4022 u26 26),Z264,Z264⟩,Z1028,Z2030,(R u60 Z3270 60)⟩,⟨⟨Z483,(R Z4092 u50 50),Z483,Z483⟩,(R u121 (R u89 Z1265 89) 121),Z2333,Z3515⟩,⟨Z675,Z1558,(R (R Z2589 u113 113) u122 122),Z3828⟩,⟨(R u65 Z840 65),Z1799,Z2798,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3974 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,Z1869,Z2843⟩,⟨⟨(R u71 Z330 71),Z4043,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),Z2170,(R Z3316 u124 124)⟩,⟨⟨Z531,(R Z4115 u42 42),Z531,Z531⟩,(R (R Z1364 u25 25) u59 59),Z2382,Z3619⟩,⟨(R u71 Z739 71),Z1594,Z2653,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3992,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z940,Z1905,Z2892⟩,⟨⟨(R u71 Z368 71),Z4060,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1187,Z2232,Z3359⟩,⟨⟨Z574,(R Z4133 u42 42),Z574,Z574⟩,Z1421,Z2432,Z3696⟩,⟨Z773,(R Z1653 u94 94),Z2686,Z3920⟩⟩,⟨⟨⟨Z182,Z4009,Z182,Z182⟩,Z994,(R u37 (R u7 Z1974 7) 37),Z3211⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4078,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,Z1219,Z2267,Z3452⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,(R (R Z1470 u25 25) u61 61),Z2475,Z3764⟩,⟨Z798,Z1753,Z2781,Z3939⟩⟩,⟨⟨⟨Z287,(R Z4026 u26 26),Z287,Z287⟩,Z1056,Z2054,Z3274⟩,⟨⟨Z488,Z4096,Z488,Z488⟩,(R u121 (R u89 Z1274 89) 121),Z2358,Z3550⟩,⟨(R Z701 u94 94),Z1563,Z2594,Z3854⟩,⟨(R u89 (R u65 Z851 65) 89),Z1818,Z2806,(R Z3958 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z889 u26 26) u50 50),Z1842,Z2813⟩,⟨⟨(R Z298 u69 69),(R (R Z4032 u26 26) u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,Z2059,Z3292⟩,⟨⟨Z500,Z4103,Z500,Z500⟩,(R u89 Z1282 89),Z2367,Z3578⟩,⟨(R u7 Z710 7),Z1569,(R (R Z2618 u49 49) u59 59),Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,(R u37 (R Z1888 u5 5) 37),Z2859⟩,⟨⟨(R u7 Z339 7),Z4049,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),(R Z2195 u59 59),Z3322⟩,⟨⟨Z545,(R Z4120 u50 50),Z545,Z545⟩,Z1394,Z2389,Z3645⟩,⟨(R u71 Z749 71),Z1603,(R u60 Z2664 60),(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,(R u101 Z1933 101),Z2910⟩,⟨⟨(R u1 Z389 1),Z4066,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1196,(R u60 Z2243 60),Z3386⟩,⟨⟨Z586,(R Z4139 u42 42),Z586,Z586⟩,Z1428,Z2442,Z3729⟩,⟨Z779,(R Z1658 u94 94),(R u37 Z2703 37),Z3925⟩⟩,⟨⟨⟨Z187,(R Z4015 u62 62),Z187,Z187⟩,Z1017,Z2011,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z476,(R Z4085 u42 42),Z476,Z476⟩,Z1225,(R u37 Z2278 37),Z3488⟩,⟨⟨Z632,Z4158,Z632,Z632⟩,Z1514,Z2485,Z3792⟩,⟨Z806,Z1760,Z2790,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,Z1846,Z2829⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1098,Z2156,Z3299⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,(R (R Z1340 u94 94) u122 122),Z2372,Z3599⟩,⟨(R u7 Z720 7),Z1582,(R (R Z2641 u113 113) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,Z919,(R u101 Z1892 101),Z2879⟩,⟨⟨Z360,Z4053,Z360,Z360⟩,(R u71 Z1169 71),(R (R Z2220 u105 105) u123 123),Z3333⟩,⟨⟨Z555,Z4124,Z555,Z555⟩,Z1402,Z2409,Z3656⟩,⟨Z762,Z1628,Z2674,Z3908⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,Z970,(R u101 Z1937 101),(R u60 (R Z3077 u59 59) 60)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R Z4070 u42 42),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,Z1200,Z2253,Z3412⟩,⟨⟨Z592,Z4143,Z592,Z592⟩,Z1437,Z2458,Z3754⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101),Z3929⟩⟩,⟨⟨⟨Z247,(R Z4019 u26 26),Z247,Z247⟩,Z1021,Z2026,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z480,Z4089,Z480,Z480⟩,Z1229,(R u101 Z2317 101),Z3510⟩,⟨⟨Z653,Z4164,Z653,Z653⟩,Z1555,Z2580,Z3823⟩,⟨(R u1 Z817 1),Z1787,Z2794,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3971 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,Z1866,Z2837⟩,⟨⟨(R u71 Z322 71),Z4040,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1126 u94 94),(R (R Z2167 u105 105) u122 122),Z3306⟩,⟨⟨Z525,(R Z4112 u62 62),Z525,Z525⟩,Z1349,Z2376,Z3616⟩,⟨Z728,Z1586,(R (R Z2646 u113 113) u123 123),Z3884⟩⟩,⟨⟨⟨Z87,Z3989,Z87,Z87⟩,Z926,(R u101 Z1899 101),Z2885⟩,⟨⟨(R u71 Z365 71),Z4057,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R u60 Z2229 60),Z3341⟩,⟨⟨Z571,Z4130,Z571,Z571⟩,(R u60 Z1412 60),Z2420,Z3663⟩,⟨Z770,Z1632,Z2680,Z3915⟩⟩,⟨⟨⟨Z163,Z4006,Z163,Z163⟩,Z979,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z440,Z4074,Z440,Z440⟩,Z1213,Z2260,Z3437⟩,⟨⟨Z596,Z4148,Z596,Z596⟩,(R Z1445 u124 124),Z2462,Z3760⟩,⟨Z795,Z1749,Z2757,(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4023 u26 26),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1032,Z2031,(R u60 Z3271 60)⟩,⟨⟨Z484,Z4093,Z484,Z484⟩,(R u121 (R u89 Z1268 89) 121),Z2344,Z3519⟩,⟨Z676,Z1559,(R (R Z2591 u113 113) u122 122),Z3829⟩,⟨(R u65 Z843 65),Z1813,Z2799,(R Z3954 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1870,Z2850⟩,⟨⟨(R u71 Z331 71),(R Z4044 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1137 7),Z2177,Z3317⟩,⟨⟨Z535,Z4116,Z535,Z535⟩,(R (R Z1365 u25 25) u59 59),Z2383,Z3620⟩,⟨(R u71 Z740 71),Z1595,Z2654,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3993 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,(R u37 Z1907 37),Z2906⟩,⟨⟨(R u71 Z369 71),Z4061,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1189,(R u60 Z2233 60),Z3373⟩,⟨⟨Z577,(R (R Z4134 u42 42) u50 50),Z577,Z577⟩,Z1422,Z2433,Z3716⟩,⟨Z774,(R Z1654 u94 94),Z2689,(R Z3921 u42 42)⟩⟩,⟨⟨⟨Z183,Z4010,Z183,Z183⟩,Z995,(R u101 (R u71 Z1988 71) 101),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z467,Z4079,Z467,Z467⟩,Z1220,(R Z2270 u124 124),Z3458⟩,⟨⟨Z602,(R Z4153 u50 50),Z602,Z602⟩,(R (R Z1473 u25 25) u61 61),Z2480,Z3784⟩,⟨Z801,Z1754,Z2783,Z3940⟩⟩,⟨⟨⟨Z290,(R Z4027 u26 26),Z290,Z290⟩,Z1058,Z2055,(R u60 Z3281 60)⟩,⟨⟨Z493,(R Z4099 u62 62),Z493,Z493⟩,(R u121 (R u89 Z1276 89) 121),Z2361,Z3572⟩,⟨(R Z703 u94 94),Z1564,Z2601,Z3858⟩,⟨(R u89 (R u65 Z854 65) 89),Z1825,Z2807,Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
