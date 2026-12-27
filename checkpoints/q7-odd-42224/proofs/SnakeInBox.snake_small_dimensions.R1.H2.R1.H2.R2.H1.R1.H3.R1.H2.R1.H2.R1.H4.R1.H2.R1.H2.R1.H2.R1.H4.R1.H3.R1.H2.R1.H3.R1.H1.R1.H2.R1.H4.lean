import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2287684 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 35737953443865) (lf 130857387475110) (lf 819207)) (node (lf 10671562903) (lf 140200686117023) (lf 8855513644349823500462) (lf 117660629778496)) (node (lf 123705863954585) (lf 876623) (lf 140754603065534) (lf 123705863954585)) (node (lf 97318390243469) (lf 14967087323) (lf 3293515) (lf 97318390243469))) (node (node (lf 11342651529) (lf 94905178124558541550665770) (lf 132506789404841) (lf 126454038577176)) (node (lf 50031738724379) (lf 11806208975238779502624) (lf 132507192107217) (lf 1695828)) (node (lf 55528357437477) (lf 14832738445) (lf 3350935) (lf 55528357437477)) (node (lf 16040468655) (lf 121510666272924) (lf 3391845) (lf 16040468655))) (node (node (lf 112711552966797) (lf 68723839311917) (lf 68726792478765) (lf 94569274638376)) (node (lf 6936696433977169445004) (lf 565315) (lf 811059) (lf 126458199326806)) (node (lf 89464347826477860678582308) (lf 132506252353737) (lf 3227943) (lf 89464347826477860678582308)) (node (lf 62126769446953) (lf 1843297) (lf 3457393) (lf 62126769446953))) (node (node (lf 3288604689) (lf 1564735) (lf 1957999) (lf 117659287601196)) (node (lf 14966579351) (lf 126458200178887) (lf 68726792364093) (lf 14966579351)) (node (lf 10994520702001000833058) (lf 14430027926) (lf 3522875) (lf 10994520702001000833058)) (node (lf 132504104607913) (lf 6778806307) (lf 3441021) (lf 132504104607913)))) (node (node (node (lf 1220749) (lf 1581241) (lf 57731273498697) (lf 92369177608216)) (node (lf 117658348617879) (lf 140200551866543) (lf 62129856946281) (lf 12885917760)) (node (lf 123705863938201) (lf 1925339) (lf 141304358904033) (lf 123705863938201)) (node (lf 8707655931444491223180) (lf 68725987057755) (lf 3244369) (lf 8707655931444491223180))) (node (node (lf 110511187435657) (lf 104466222637226) (lf 131957033337000) (lf 92369446043676)) (node (lf 120409073885339) (lf 106115691421873) (lf 9445818464107210014928) (lf 16107044943)) (node (lf 1417381) (lf 778319) (lf 3178765) (lf 1417381)) (node (lf 12819226791) (lf 69825364418591) (lf 3359079) (lf 12819226791))) (node (node (lf 9961593105864873607174) (lf 11658900734477227884572) (lf 68727060930637) (lf 11274936360)) (node (lf 2214846491) (lf 55530505183301) (lf 974935) (lf 126458870415456)) (node (lf 128104447402149) (lf 8855378520966094717072) (lf 3457321) (lf 128104447402149)) (node (lf 106114751783085) (lf 53332555735073) (lf 3252619) (lf 106114751783085))) (node (node (lf 10805715081) (lf 69823350956079) (lf 69826572574767) (lf 105565599039546)) (node (lf 35736342749209) (lf 5436416069) (lf 14020088513050138345532) (lf 35736342749209)) (node (lf 129205167038635) (lf 712777) (lf 3350935) (lf 129205167038635)) (node (lf 3959840803) (lf 13134550210374361710628) (lf 3383707) (lf 3959840803)))) (node (node (node (lf 1613989) (lf 12953526425) (lf 7047274569) (lf 10201096216)) (node (lf 6789122479188201341064) (lf 1581121) (lf 62129856913457) (lf 819267)) (node (lf 106113677861009) (lf 5436448781) (lf 141304291786976) (lf 106113677861009)) (node (lf 1433647) (lf 68725987057693) (lf 3359067) (lf 1433647))) (node (node (lf 24740957921293) (lf 1548349) (lf 16040960235) (lf 10469531676)) (node (lf 33537319477269) (lf 141300197744801) (lf 9445818464106941382832) (lf 15033172052)) (node (lf 11745435815) (lf 1827023) (lf 3244303) (lf 11745435815)) (node (lf 62125695688745) (lf 140202833862871) (lf 3441003) (lf 62125695688745))) (node (node (lf 1695903) (lf 12685107373) (lf 59930162339885) (lf 126455112319016)) (node (lf 10805829787) (lf 11953940561512800755778) (lf 206716105719864) (lf 131956831289446)) (node (lf 6789194545579406164104) (lf 6241820741) (lf 3309867) (lf 6789194545579406164104)) (node (lf 132504104607919) (lf 1153045214564942032) (lf 3449251) (lf 132504104607919))) (node (node (lf 14027071633) (lf 11732696719070832476190) (lf 110621361574202983892762670) (lf 12483067962)) (node (lf 35736342700049) (lf 1044949476249747652) (lf 14093884496544902529118) (lf 35736342700049)) (node (lf 33538393350181) (lf 696345) (lf 3473729) (lf 33538393350181)) (node (lf 103366442385556) (lf 108203214782563847118798886) (lf 3539327) (lf 103366442385556)))) (node (node (node (lf 581639) (lf 12416524441) (lf 7047258185) (lf 10201235480)) (node (lf 828750302635262088) (lf 35738356228129) (lf 13577312605488242360368) (lf 117661166649416)) (node (lf 2617548835) (lf 15906513101) (lf 3195139) (lf 2617548835)) (node (lf 7449468967) (lf 105180088500219139439820828) (lf 3277151) (lf 7449468967))) (node (node (lf 13758505101) (lf 33539064438813) (lf 62129722712165) (lf 10469802012)) (node (lf 85837127663781805736230924) (lf 9445602264933595545760) (lf 1007715) (lf 1015892)) (node (lf 1384489) (lf 101553310987325458780586000) (lf 3195163) (lf 1384489)) (node (lf 62125695672361) (lf 140202699579551) (lf 3342703) (lf 62125695672361))) (node (node (lf 5435957261) (lf 12953559197) (lf 132507057873069) (lf 105564659515436)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 8389615675) (lf 10671579287)) (node (lf 8560118009301034107016) (lf 122609976533143) (lf 3457325) (lf 8560118009301034107016)) (node (lf 106114751766673) (lf 1153045214564843680) (lf 3219847) (lf 106114751766673))) (node (node (lf 10537345173) (lf 12953575599) (lf 132507192058031) (lf 109964048269376)) (node (lf 88521357631641) (lf 1044949476249747592) (lf 14093884494345342271550) (lf 88521357631641)) (node (lf 90673421238059478307602444) (lf 1794139) (lf 3227975) (lf 90673421238059478307602444)) (node (lf 12752191638) (lf 130857454854342) (lf 11543085063) (lf 12752191638))))) (node (node (node (node (lf 1220745) (lf 4362543145) (lf 1908841) (lf 16107044871)) (node (lf 118208171548823) (lf 12819325103) (lf 9372026984762365821102) (lf 12885721152)) (node (lf 123708011454623) (lf 12175328519692063703106) (lf 140754602934462) (lf 123708011454623)) (node (lf 130304812884109) (lf 14832853147) (lf 3342667) (lf 130304812884109))) (node (node (lf 13490135177) (lf 94905178124558541550665754) (lf 128108608430249) (lf 131951596797976)) (node (lf 10404368998033204142098) (lf 11806208975238511067168) (lf 132507191877809) (lf 14362001487)) (node (lf 11611218085) (lf 8707854109071898083468) (lf 3482023) (lf 11611218085)) (node (lf 11745452199) (lf 1826911) (lf 3424613) (lf 11745452199))) (node (node (lf 647185) (lf 68723839311901) (lf 68727060930661) (lf 102265856147496)) (node (lf 8117414157133615939732) (lf 581699) (lf 13651140118577370775602) (lf 131955757547606)) (node (lf 89464347790445215167578120) (lf 123709085524113) (lf 3326247) (lf 89464347790445215167578120)) (node (lf 62126769446929) (lf 6510338141) (lf 3482023) (lf 62126769446929))) (node (node (lf 10805715085) (lf 35738356244527) (lf 69826572574827) (lf 11543543852)) (node (lf 14966841503) (lf 1646665) (lf 1711436586065690716) (lf 14966841503)) (node (lf 10994736874783114616866) (lf 122060220711062) (lf 3277117) (lf 10994736874783114616866)) (node (lf 132503030800529) (lf 7181492323) (lf 3473789) (lf 132503030800529)))) (node (node (node (lf 1613965) (lf 1515689) (lf 57731273498665) (lf 94568200896536)) (node (lf 1253401) (lf 140200551866527) (lf 62129856946257) (lf 13422362691)) (node (lf 106113677893777) (lf 128657491869900) (lf 141304358904001) (lf 106113677893777)) (node (lf 8707709976289488486540) (lf 68725718605909) (lf 3342673) (lf 8707709976289488486540))) (node (node (lf 110512261177481) (lf 104466222637210) (lf 7449976939) (lf 94568469331996)) (node (lf 119857371906203) (lf 106115691421857) (lf 9445818464107210014896) (lf 1015887)) (node (lf 1368103) (lf 909391) (lf 3326221) (lf 1368103)) (node (lf 16040583343) (lf 105784551419033653416149022) (lf 3408231) (lf 16040583343))) (node (node (lf 1302673) (lf 12953559227) (lf 68727060930605) (lf 11274977320)) (node (lf 4228128799) (lf 55531042054213) (lf 8523800679) (lf 15435874404)) (node (lf 97318121824393) (lf 6107603027) (lf 3522857) (lf 97318121824393)) (node (lf 132503030849709) (lf 123710025212113) (lf 3375481) (lf 132503030849709))) (node (node (lf 11879456905) (lf 69823350956063) (lf 69826438324327) (lf 109963645616186)) (node (lf 35736342732825) (lf 44535120437257) (lf 1711436585126035516) (lf 35736342732825)) (node (lf 128654538801323) (lf 712729) (lf 3375425) (lf 128654538801323)) (node (lf 3959840787) (lf 13134568226422339960868) (lf 3408255) (lf 3959840787)))) (node (node (node (lf 882795696851353736) (lf 12416524441) (lf 7047274537) (lf 109961363914776)) (node (lf 828750302635278484) (lf 35738356260921) (lf 62129722695729) (lf 1015875)) (node (lf 123705863905425) (lf 5167947789) (lf 141304291786944) (lf 123705863905425)) (node (lf 7449485359) (lf 68725718556749) (lf 3178845) (lf 7449485359))) (node (node (lf 42334217805837) (lf 35738222026797) (lf 16040943787) (lf 109961632350236)) (node (lf 51131384602653) (lf 141300197728433) (lf 9445818463007429755056) (lf 819284)) (node (lf 15503532199) (lf 1958095) (lf 3260687) (lf 15503532199)) (node (lf 62126769446959) (lf 123710025162911) (lf 3309933) (lf 62126769446959))) (node (node (lf 113261375897744) (lf 12685107357) (lf 68726792233005) (lf 131952670539816)) (node (lf 10805829783) (lf 13758963909) (lf 8523849851) (lf 15436054630)) (node (lf 8560118009301034123428) (lf 5704818709) (lf 3326251) (lf 8560118009301034123428)) (node (lf 106114751766697) (lf 1013431976714698912) (lf 3473785) (lf 106114751766697))) (node (node (lf 14027202705) (lf 12953575611) (lf 132507192090855) (lf 131953878499386)) (node (lf 53330676293657) (lf 936859236700815496) (lf 14093884496544902529086) (lf 53330676293657)) (node (lf 59927477723173) (lf 794697) (lf 3522881) (lf 59927477723173)) (node (lf 12819161239) (lf 108203214755541699262988326) (lf 10200743943) (lf 12819161239)))) (node (node (node (lf 9740205143287027277830) (lf 106115288604825) (lf 7047258153) (lf 117657945423896)) (node (lf 1269787) (lf 35738222010417) (lf 13577312604388730732592) (lf 13422592072)) (node (lf 1351717) (lf 14832738501) (lf 3227907) (lf 1351717)) (node (lf 7449600047) (lf 123709890977949) (lf 3318163) (lf 7449600047))) (node (node (lf 95118293082253) (lf 68723570860077) (lf 68727060930667) (lf 126454307012636)) (node (lf 121506572230805) (lf 9445602264933595480224) (lf 1007699) (lf 17046683732)) (node (lf 26940786663461) (lf 123709085556937) (lf 3522845) (lf 26940786663461)) (node (lf 35737416605713) (lf 8265145767599913156766) (lf 3375473) (lf 35737416605713))) (node (node (lf 2214731785) (lf 106115557073053) (lf 132507057627309) (lf 109962706092076)) (node (lf 12819095707) (lf 127008023060679) (lf 8523833451) (lf 12819095707)) (node (lf 1400875) (lf 14899929286) (lf 3522861) (lf 1400875)) (node (lf 132504104607917) (lf 1153045214430625952) (lf 3375485) (lf 132504104607917))) (node (node (lf 10537345173) (lf 12953575583) (lf 140203907735727) (lf 12885549120)) (node (lf 106113677910173) (lf 1044949476249731208) (lf 141304358756543) (lf 106113677910173)) (node (lf 130303739125925) (lf 6376104027) (lf 3195211) (lf 130303739125925)) (node (lf 12349390998) (lf 130857454854310) (lf 13422362631) (lf 12349390998))))) (node (node (node (node (lf 1351817) (lf 4362543129) (lf 62129454243941) (lf 1015815)) (node (lf 14429659287) (lf 12819325087) (lf 9372022478413690945710) (lf 126456722931776)) (node (lf 88521223381137) (lf 1794253) (lf 1153061708313116862) (lf 88521223381137)) (node (lf 6936768500368374268044) (lf 14967070875) (lf 3178833) (lf 6936768500368374268044))) (node (node (lf 13490266249) (lf 94905178124558541550600218) (lf 132506789159081) (lf 10201563160)) (node (lf 10404369013426501148690) (lf 11806208974138999439392) (lf 141303419347177) (lf 14362992726)) (node (lf 11611218085) (lf 663631) (lf 3547567) (lf 11611218085)) (node (lf 12819226795) (lf 69825364451415) (lf 3457381) (lf 12819226795))) (node (node (lf 647199) (lf 68723570745373) (lf 62129722662989) (lf 105564391079976)) (node (lf 8117414155484147122316) (lf 811075) (lf 1040503) (lf 14362312790)) (node (lf 89464347826477860678582280) (lf 132505178546321) (lf 3408169) (lf 89464347826477860678582280)) (node (lf 91882494582086001678942224) (lf 6510338129) (lf 3391859) (lf 91882494582086001678942224))) (node (node (lf 11879456909) (lf 35738356244511) (lf 62129856929839) (lf 131952938975276)) (node (lf 1318945) (lf 44535120453701) (lf 1711436586065690684) (lf 1318945)) (node (lf 10994736881380318601250) (lf 712789) (lf 3326269) (lf 10994736881380318601250)) (node (lf 132504104607889) (lf 13134568226422340206660) (lf 3539325) (lf 132504104607889)))) (node (node (node (lf 1351829) (lf 1515673) (lf 7584161895) (lf 102264782405656)) (node (lf 2214797321) (lf 17114325167) (lf 62129856946225) (lf 688195)) (node (lf 123705863938193) (lf 5436448837) (lf 141304358772929) (lf 123705863938193)) (node (lf 8707709974640019669132) (lf 68725718605853) (lf 3391829) (lf 8707709974640019669132))) (node (node (lf 110512261243017) (lf 103366643761306) (lf 7315742763) (lf 102265050841116)) (node (lf 119859250970779) (lf 141300197744829) (lf 8892402629997261095088) (lf 17046683727)) (node (lf 10846892702916925472774) (lf 1712335) (lf 3162383) (lf 10846892702916925472774)) (node (lf 1450033) (lf 123710025195735) (lf 3424615) (lf 1450033))) (node (node (lf 1433745) (lf 106115557187757) (lf 68726792429645) (lf 117659019165736)) (node (lf 6375612447) (lf 55531042086981) (lf 974905) (lf 16107044964)) (node (lf 128104447402121) (lf 5704933395) (lf 3195179) (lf 128104447402121)) (node (lf 106114751783081) (lf 141302345490653) (lf 3408249) (lf 106114751783081))) (node (node (lf 14026940553) (lf 69823216705583) (lf 69826438291503) (lf 12482936890)) (node (lf 35736342732817) (lf 5436416009) (lf 2089087) (lf 35736342732817)) (node (lf 128655344124075) (lf 794709) (lf 3408193) (lf 128655344124075)) (node (lf 1515669) (lf 1892455) (lf 3441023) (lf 1515669)))) (node (node (node (lf 73735) (lf 12953526441) (lf 7584161893) (lf 10201194520)) (node (lf 828746454143238280) (lf 35738356260913) (lf 13577312605488510992464) (lf 13422420040)) (node (lf 123708011454617) (lf 7315628109) (lf 141304291655872) (lf 123708011454617)) (node (lf 7449468971) (lf 68725718556701) (lf 3277149) (lf 7449468971))) (node (node (lf 1207006483456327693) (lf 35738222026781) (lf 130857723322538) (lf 10469670940)) (node (lf 85835946946058649289785356) (lf 7121298999747529801888) (lf 1007735) (lf 15435874388)) (node (lf 15503581351) (lf 1712209) (lf 3326223) (lf 15503581351)) (node (lf 35737416605737) (lf 140202833862815) (lf 3211631) (lf 35737416605737))) (node (node (lf 1187857) (lf 103916399599773) (lf 110016382146554406048989228) (lf 11275305000)) (node (lf 12819112095) (lf 1630279) (lf 8389615723) (lf 139653412798566)) (node (lf 8560118005452542083208) (lf 12544200348022960848916) (lf 3391789) (lf 8560118005452542083208)) (node (lf 97318390276241) (lf 1153045214564941984) (lf 3539321) (lf 97318390276241))) (node (node (lf 7674638256168252833928) (lf 106115691405487) (lf 140203907735787) (lf 12483264570)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 14093884496544902398014) (lf 87046200935750735069642768)) (node (lf 90673421238059478307651620) (lf 794649) (lf 3547567) (lf 90673421238059478307651620)) (node (lf 104465954029718) (lf 108203214782563847118569510) (lf 10469212167) (lf 104465954029718)))) (node (node (node (lf 11342585993) (lf 1531963) (lf 7584161833) (lf 123155503644696)) (node (lf 32437673631771) (lf 11806208975238779568176) (lf 132507192107241) (lf 13422788680)) (node (lf 55528088969251) (lf 15906480325) (lf 3252619) (lf 55528088969251)) (node (lf 11879702695) (lf 123709890863261) (lf 3342687) (lf 11879702695))) (node (node (lf 112711552868493) (lf 68723570860061) (lf 68726792478821) (lf 131951865233436)) (node (lf 121506572230797) (lf 9445602264933327044768) (lf 1007667) (lf 123159664394326)) (node (lf 31338833174565) (lf 132506252353741) (lf 3178785) (lf 31338833174565)) (node (lf 62126769446957) (lf 9371954918371161129118) (lf 3408241) (lf 62126769446957))) (node (node (lf 3288473609) (lf 12684992669) (lf 131957302051020) (lf 11543371820)) (node (lf 14966579355) (lf 117661570236615) (lf 8523833435) (lf 14966579355)) (node (lf 32438747504683) (lf 122060220711062) (lf 3178801) (lf 32438747504683)) (node (lf 132503030833297) (lf 6913040483) (lf 3391869) (lf 132503030833297))) (node (node (lf 1253525) (lf 17114341567) (lf 140203773485287) (lf 13893107776)) (node (lf 123705863954589) (lf 647245) (lf 140203773386943) (lf 123705863954589)) (node (lf 103915460059277) (lf 6107586587) (lf 3244363) (lf 103915460059277)) (node (lf 12752044182) (lf 1071984270166769830) (lf 688135) (lf 12752044182))))) (node (node (node (node (lf 1613961) (lf 3825541145) (lf 7047274597) (lf 85772107743256)) (node (lf 14429708439) (lf 17114325179) (lf 1974385) (lf 131954281152576)) (node (lf 106113677893785) (lf 1925325) (lf 140203706269886) (lf 106113677893785)) (node (lf 8707709976289488486564) (lf 1810525) (lf 3211601) (lf 8707709976289488486564))) (node (node (lf 92919001391241) (lf 105015911211163) (lf 131957033582792) (lf 139648178307096)) (node (lf 102815008792731) (lf 106115691421881) (lf 132507057856689) (lf 819279)) (node (lf 1384613) (lf 647239) (lf 3227913) (lf 1384613)) (node (lf 16040452267) (lf 69825364451359) (lf 3539301) (lf 16040452267))) (node (node (lf 647215) (lf 11658630518499585654812) (lf 62129722662957) (lf 109962437656616)) (node (lf 8117414157133615890572) (lf 1613893) (lf 974951) (lf 139652339056726)) (node (lf 89464347826477860678565896) (lf 132506252353681) (lf 3424553) (lf 89464347826477860678565896)) (node (lf 97318524526761) (lf 6510321697) (lf 3424627) (lf 97318524526761))) (node (node (lf 14026940557) (lf 69823350956091) (lf 69826572574823) (lf 11543740460)) (node (lf 35736342749213) (lf 4899528773) (lf 1711436586065559612) (lf 35736342749213)) (node (lf 102816082665643) (lf 794711) (lf 3277119) (lf 102816082665643)) (node (lf 8855234388183685070992) (lf 13134568226422340206628) (lf 3359103) (lf 8855234388183685070992)))) (node (node (node (lf 1613973) (lf 12953526441) (lf 62129454243881) (lf 105563317338136)) (node (lf 88520954929289) (lf 17114325151) (lf 62129856913489) (lf 14362001475)) (node (lf 123708011454621) (lf 6241787981) (lf 141303419248833) (lf 123708011454621)) (node (lf 8707709976289488437388) (lf 68725987057749) (lf 3424597) (lf 8707709976289488437388))) (node (node (lf 1155085) (lf 104466155389082) (lf 109412288176133265261609002) (lf 105563585773596)) (node (lf 1286173) (lf 141300197744817) (lf 9445818464107209818288) (lf 14362001492)) (node (lf 10847144907794593103878) (lf 1695943) (lf 3211535) (lf 10847144907794593103878)) (node (lf 35737416622121) (lf 140202833862875) (lf 3359083) (lf 35737416622121))) (node (node (lf 1433759) (lf 106115557187741) (lf 68726792429613) (lf 11275108392)) (node (lf 6375596059) (lf 11953868503918762827842) (lf 860217) (lf 1015908)) (node (lf 128105521160329) (lf 5704933445) (lf 3260715) (lf 128105521160329)) (node (lf 132503030849705) (lf 123710025212065) (lf 3424633) (lf 132503030849705))) (node (node (lf 11879587985) (lf 69823216705567) (lf 110620845065368920025317422) (lf 117660227125306)) (node (lf 53330676293661) (lf 128107132035271) (lf 69826438225983) (lf 53330676293661)) (node (lf 1417261) (lf 696393) (lf 3440961) (lf 1417261)) (node (lf 12684927125) (lf 108203214782563847118798918) (lf 3473791) (lf 12684927125)))) (node (node (node (lf 319495) (lf 12953526425) (lf 62129454227497) (lf 13892780056)) (node (lf 828750302635278472) (lf 35738356228145) (lf 13577312605488510992432) (lf 13422461000)) (node (lf 123708011454609) (lf 14832771277) (lf 141303352131776) (lf 123708011454609)) (node (lf 4228243495) (lf 68725718491165) (lf 3211615) (lf 4228243495))) (node (node (lf 11611021453) (lf 68723839311931) (lf 1941613) (lf 117658213859356)) (node (lf 85837127663781805736280084) (lf 9445602264933595545776) (lf 974947) (lf 16107044948)) (node (lf 126455515512999) (lf 62127843418185) (lf 3162395) (lf 126455515512999)) (node (lf 26941055115281) (lf 140202699612375) (lf 3285391) (lf 26941055115281))) (node (node (lf 1140957193) (lf 12953559213) (lf 110016824881924623630434348) (lf 102266124582956)) (node (lf 14966595743) (lf 56630687899719) (lf 8389615707) (lf 16107143280)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3440941) (lf 8560118009301034123400)) (node (lf 132503030833321) (lf 9445746397716005126304) (lf 3187075) (lf 132503030833321))) (node (node (lf 1220629) (lf 106115691405471) (lf 140203907735783) (lf 12885450816)) (node (lf 87046201075363972919787536) (lf 1044945627757707400) (lf 14093884496544365527102) (lf 87046201075363972919787536)) (node (lf 90673421184014633310388236) (lf 598041) (lf 3227973) (lf 90673421184014633310388236)) (node (lf 12752191654) (lf 131407277777063) (lf 11274616839) (lf 12752191654)))) (node (node (node (lf 13490069641) (lf 94902964506261946789871642) (lf 132506789404873) (lf 10201366552)) (node (lf 32437539397651) (lf 11806208975238779568160) (lf 141303419363565) (lf 688207)) (node (lf 55528357404707) (lf 15906611405) (lf 3285391) (lf 55528357404707)) (node (lf 12819243183) (lf 123160135155916) (lf 3375461) (lf 12819243183))) (node (node (lf 11611119757) (lf 35738221912093) (lf 59930565189677) (lf 10469998620)) (node (lf 121508719730829) (lf 9445602263833815416992) (lf 811091) (lf 14362116182)) (node (lf 31339370061861) (lf 132505178579089) (lf 3277089) (lf 31339370061861)) (node (lf 35737416572945) (lf 9371950412022486253726) (lf 3441009) (lf 35737416572945))) (node (node (lf 5435957257) (lf 864795044787617948) (lf 130307833036972) (lf 11543412780)) (node (lf 12819095703) (lf 126457663258823) (lf 8523833403) (lf 12819095703)) (node (lf 32438613270563) (lf 14899929238) (lf 3359035) (lf 32438613270563)) (node (lf 106114751733905) (lf 7181475939) (lf 3416479) (lf 106114751733905))) (node (node (lf 1286293) (lf 140200686117039) (lf 140203773452463) (lf 12885590080)) (node (lf 106113677910169) (lf 745551) (lf 140754603065566) (lf 106113677910169)) (node (lf 130303739125901) (lf 104576584825608357357961242) (lf 3260747) (lf 130303739125901)) (node (lf 1515577) (lf 127558852591782) (lf 14362001415) (lf 1515577))))))
set_option maxRecDepth 524288 in
private def p2287684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3341bd834900c214842ce45c584e6093410882b50f5602040fc45c38b861c2430945c386d20ddc30d4359850e08ba0bfc35907a505ee014834500e9053e0bf817b002505360a6814f03ed170614382288b63007403a45af8c9e110c329459b8d4205a4185456984aa1d82170c32f0ed50b7e19782e085bb0cbc16e42d9865e0b7a161c32705860b622b2c5690ac9154e2b485528a8715a42a1452b8ad214aa181c59b060515062e485408af317242bc45758bb21d6a024c5d7009114de2eb85368a9715d42a5455b8aea156a261c5d1098516062ef85808b23170c2e0452d8bd214b21bfc5e906fd130e2e384c28b031714261442f8b6210ba296c5af085d0dfe2c8837e8607160418140498a5a0122298c53100911d9612a87c48e9f084c3a747538fa21f72237c32b08dd1b6612a876480a301443a94471880e1db2097c017025d04b600b812c85a30b0416843ab865611c21a4c32907550b3e16082ce8037005400d42d980320b6219cc32506710cce143850683430ccc0d0432d865a0d22240c33309011af635e86d8877b0cc41de44838666120a1dfc331077d0eee19883ba890b0ccc242477b834e1f2a05dc0bb0ef5142e13e850b05792036233880b87ba0fc2404c50d100f0ec41ea43f985b60fe23d8c2db0f6114ce29980488e2700740a845cf8b9e1c4c27948058836107436645618aea15822afc5e90abd1cde03787368b6b13041f341cb83ba072c029457b886605b2237c30308de15ec2ec85b490071c642e5480186ca0dc430d47ff810e07e21aec08506b91ff620e876e8ff700b404c47f984aa1fde0b482288feb11d428047f389a61dbc37184e28fe30c5c18f84ae8fdf01ac00947ed87520e9438f453d809214b42eb853c8fd711f428045b789a6139a1b1c2db06c514ce2db85328fd310dc27147e786da0dc430e46bd86da0d9435e47e588b612ba3f1c41f08ee12c23f0c0af07411d3e0fc81f701021d3a3ebc2d50fad1f7e09881f68fbb12c4259831f08620c2a3edc38106b51f6613d827900a51f5e16382f08e67077c39946ed851a1bb23eac34307b11f4e04280968fa30ccc19684b08f9f001404847cd883a13423e5c43302d51f2601581568f8f134c27a47c58ec21d9408280c68aef17242bb47c38b9e17442df45278b92149a3e0c2870a0114ee107853a8f7f13643dec39109cd1eee10a81f08b07160c181473583f607e40d487348f7308dc37447b784b207c23dac4bd098213a43d9c5a507cd1ec601682f68f2f0b2c3cb47af89ca1eb638d849a8f5707640e480528abb1574024473d87ca169639e85a48f53110c272452f8a5e01222a4c2610f29148e29185488f4f08343c347a582821e8e13087a1825607da2c2c0490b0a175c296479f86ca1b1a3cec13303ed151e2e885468f3708d43cc457d8afa0c0a3ccc0eb053d1e5e1ee83e48f2b02140fc4793810a084c0fc408f811e05423c8c42509651656119829c8aff165428fc3030a3e15fa3c7c12b07e51e36020818e8f1713a425c83e68f1305a40c6470382021c0a3c3c08503f51e1637d829c8f071ad43c0c3650d811dfe1f384b909c91df6079871d09c91dee1c180aa8acf04440ef821b057909c602482710a6616dc2b347798dc613923bbc06f00a5001e00382f88eeb020402947078e0e157a0e7c1cf00a50d661ac82f28ee707940e880528ee302141af476f898a13420d0c06f0342014a3b6c3dd07cd1dae170842305b91da626984e489f3017402d82a289ef13e425a84f68ecf137c110476580761d823b1c47b039e12c22c7c5d10b1d1d863ab80530ebf029c142822a8eaf059c3ab475d88ce12523adc57b06051d66128822a8eaf0a0c1144755846619d213bc3b10a0509d613a82768ea703443a6c22b045a03543a6472184fe0a0402945a98e4216a23a8c27303f11d3e09880528e9b0694029474b8246075c0ac4749851e07e23a3c4c70992188416d861a8e8b04cc0aa47438b4a134429185d28e83134c22784e48e7f15cc15246e182f21b84272473d8b86178a39dc12302b10fa61ee840707d11ce613e850084ef09dc029453b826214ea39bc19f0e6b0354029453b84f207d2292c5250a751b862f185598b8615622d0c6e10b411cce0e680528e6316f4380c5df0b4115ce2b9870109a10ffe16d83fe8a73176429c45558bbe15522a6c5d90a991cbe1a082f88e5b1034268472b8d42014a394c34107b5168e2e885a28a9f16dc2a74727842e0864322472583c212c2391c0dd01551c862f485ba8e3f0124181852f0bb215ea38ec6fb05491c6e2ee85bc8e171c642dd45e78e16179a2d6c5d10b590d8604283608e3317a42f3471784020a8a38ac5ad0e2717442f647118ba2173a387c0eb05491c3609983fe8e1717a42b5470986d61a62383c5e90bb51c161ca84e68e07044c02945358076063a290c0490a4214d2380c5250ba91bfe0b6818a8dfb0a7c37dc56d0bbb177c2ee46f9868e0f5a37bc215056d1bd61f8859f0de717a42d4451d853e14662e785d10add000600080490a321764297451b8002147428d46f18b861692377c5250ae51bb614780528b1b177c2c646eb80020c0c28d85c90af91ba626c84e48dcf1394372c4d10dc71774370c5df0b99157629685d70ab91b7e12a822703151b7608680fd00a51b6e210813302ad1b6635783670d61) (ReplayFast.packedGroup 6 0xada448c443111f0f7420283e6911b132c406488b84ba07c2444c4310909221e2ee8740910b0f7420283f0910700b40ac475d805605621e2c5e30b22176c38c840508ce1d741e284f09103024c001809682bb134c26584670ed220242ed829702b921fe0a9806b02a91dde068877690fb135421e84e48f671ecc3a04861871a218243dc6e30ed11d16109874490f3084c040809690ef084c09981570132025406981ce82db063c0c2845902d903ee08580fa90eb11cc1fc487383c208540a9487188e60fea437c1d70f1903ee07d805290db085415a405d80ba017c24d41a184fa0ae415b885f034121ae23b84ff01c61402434c4c7082613423a4c0810e91219e0eb84aa8883135422084e490cb10143ee48638b4a1da23bac4430ee91f762f484670fb9218626b84e687eb119c1fa485f81a607e242ac10b01f61f6442a47ad8f5a13aa42ec3e50972138a42dc26904d61c7a21dc43b10b517260d985c90e3e216e26a84e48e2b11a4231871e801b000c006815487eb17a438a83f4901b1014406485985e60b1c1f2485784820a7242ac7ab056d214e09381528a5304cc0fd4049809214a401a484f89b6213a428c82702c1213e26e871e909b111c24b471781e61c5a2d4c5a907dd212e03e81f083bf042c0ef82be909306f422582a10df613920b5c1a302d5073e0f181ce8eeb1cc41f244cd84221f640fb81f9026a1dd221fc43f0999210610681fa8fcb077419f87e490771c74275482384b218b240bc4f10e161252404c7690e371c6c24b48078e56113c3d0c6f10bc613923bec4e50e3612523a3c1db04ae0afa395c44f0ed91ca622581b90f5d1c3e0e0870e82ff05fc20d86b302fe106c0d7c3710c3d05fe0bf81ae899b0f7c3b6438f8076031a0bfc83302fe133430c8617071e0dbc3f3880107b60f5430983b30686014c10487d903ee067415e438f8c3213643078203046e1d1c2e585cd0e321774273838f0c3a201c1ea86270746131440b44cd82fe20cc1b884cd0e52081c26c837706ea0dac34b86b10d5e0f6c1ea880906860e8c1d986bb0e5613143b785cb0e3213c423084670d6a0b6c09a8400899b0dc40bf88330cfe1334394458183d20f842c044cd846e081c26c81c10d66110c3be87af0d620cd41ed446583d60d342c041998332064c0a04389832611ba0d8c1b108c90ace23a84fe855b1e840a0417f82fe06be30683710cd906060d78269053905fe41983890c3220ec26c88411096188c0c088231096188c3a381ff0c2e13942f18591099a0acc15682570c1606e43d78497066a0dbc3f388010c2614343ff862703f207dc2338621026a014c00f8075001605fa266c4e50bb61c6442586230e8e07fc30b836f0fce133440086130a1a189c42482b503f207dc41f81ad033a1ebc0f3833500d605fc007801103e1212e28787e6909309843ec84f506860e8c1e9484189b217342ee818109ca139c1c7861d0a1e208c3114181846208ec11e86070c16185c03f81809077183c101883b0e8f13441b787e71002131430986270e8e0ec41ad483b8c1e08dc10186150be6184426c85cb0baa173438c86ef0bba098c27284e7071e0c541c5861d1076188c2848627098a099c420829f053a10ac41081bf0e3d20ee307823709b217342ee84e51047110c30f4389906620ec1b886b70712143c4154389840e212c2e685dd0baa1bbc2e587190d3e1a342fe84d90cfe08dc1318823109213942738521062a21342c1838906f61ac428486bb098a099c3e3484d8cfe08dc26c884b0b9a1774272843d0d65212e2688375098a1ac428486ba88ab11542d9c3030b6506060c080c6909306fc07882a4908f18f412e86649083131413384f2907720cc41d83710cfe210426c8207108e17342ee883909c9211e3b783750d7614343584181807608243ec8180908b0ddc34b484388c613ca420c23b0cbe08c433f820709b20dd4358850d0d7613143b785cb0e320ddc1b586970d5e210427a876107461ad416d835a90831a841308209107f0ad43ff87aa8aff15fc1cc47b784b2095c31541818f6e060415a483d87261124271482787c2209a41dc48709b20a440e082370a2e144c1b8836b0d5e0ec41e983350f5e20e622186b28d231a9c34886010e3d146628c829c906f192c1b886089027082415f8813057120d616183f2801300240c748338c4a0dc435c432380820c8a232c465092d20c6104827d03ed20be0f5851a8b0b125c24d81990b0a0ce2394c6b706ee0dd434b87290d6120b6350830a90570dd435848078fce201c40048298372070432c4827823a0f9a412c2670b291266192832b0931208e0748265053d098e0d782630539165e2cb83489043032c06684f4903f0cac19484f0903b137c136846909e5206e03f8819825207c240bc26709e920561338760902709ec3b948118252199a21cc4630872125a407c14102560fea3eec70b092d1f46133879a8f971184280467d8cfa0c2a3e2c26904d614c23b6c12107cd1cc639884968ed71afc09086608ec3137c2f4475b89be099c2f3c29d0bce17a2384c33507ad17a6265846709e5177e1ee83f28bb300fc06341b7836e00c40bc45d780fe031a2cac1b50b29057638c84f28003057400045d18372126a2e4c1b308761c7a29ac2550a69171e26985cb0baa173438c86ef0bba1f1c14f829d09ce)) (q (ReplayFast.packedGroup 6 0x227c0e788528a730f743b485db0bc21bcc2d183f30fae0f92267c4d3014a17a42f585dd0c3e2194221829b0ed10df61c584e6869b119c2028898814b02943128261040619543c982d186ca1b12161c121088e1cc214cc741089e1694238429786ca1932052c20303fe098405287e700fa07e404283650e9e193206cc01b0285029614984d304ce183414b80d904a6181c1ca84e70bc2168c2c785e50a4a176c379826103fe080c30480a503ee187c099844f0c42101c1ee835307c9029610186090c2a17cc149829904d609a4133826103fe02e405b803300621f1429785770af214e40528355099e0d941b782d1058607dc09581330bbe1882052c37d069a029206cc2670c1a05bc149826103fe036408d82030c12187c3a0844f0bc2168c238879d0c4103660ff81f103f207dc115822901b205ac03f830901550a5e13382970c4a24ac48386748c83080c304429784ce0a5c496826704c207fc3f386410406190c03e874f8e9e009c08980988c83098412882030c821e4c497c3650cc124b630682510c150a5e14b892b83fe212c1018929824e04a4320429783fe098413382970c1a182c101860903f207dc45287590c3e04cc06c862100a60dbc00e889b0c26109431147e78d7a1f9a0bbc17702b608a2493c89f039e05422aec31f031d092626f84db09ba09242b285828a6b069c24241dd8ad2077429a41c58aba0712492c375055b1f9c30c429584c20a5415649238252222e03d888a91ab086446a44f786560ca427b492181de090c14f491f8cce08dc32b491d88361342427c715109e13ca48dc4f709ea137438a45b380fa206222bc05700910fa63a183e9059a16cc22b4919837e03b41514917836a08fc14e4915836a215a165c2cb07d1244e39b81f69223084c484490f842621e60e781e301021cd443c463b8746098427a46298c5218ec31583dd100d24360e0889a8eb707043ad490b841a242603e8902920f094433348f9841a240a43bc18110ee0a7c47c82a48e570f74205872a8d7b01f410686bc920b0d9c35746bd92061af2034c06900a5240e0428095012601a439a4901847e23ea477c13102a103e607c88ee91ff18d432f88fd80f61d920d1c1cb031d04de114813703ed036e14e829f037e03d202dc05b01e902b605680db018104de0d1813691f7080c0da82a491f306fc3e2487781ce03b429847cf81aa1f3a237c87708de13c217ac00500220bd247bc3450fc523d608880ff00a523ce014809690cf108443348f1876e13fa477c10500a51c76077871d0e6523b60e786da91d702141afc3b106bd23a625480730955239e02986ed0ffd2396376874e91c71bb40fb81f9026a2386040805291bf00a4029471b8e3613921c4c42b071121161b8884491bb100417083fa87fb108423b83fc88fb11f420048db850e09da46cc477083e12a21dcc6ed0a0614041dc847b00a5229e25a87a88343068439c47bd84c2140a399c4b50f790cbe19787328eef0cbc3bb4855865e229a0efc32f03bd096e197825a907f0cbc42a40fb865e03ea266c32f0999073e19781ce90270cbc41f47d9865e204a185c32f06151eae19787aa8b8b0cbc2e24773865e1f6239bc32f0e6d1bb619786ec8e430cbc390474f865e1d3a0e5c32f03951cd619787348ecb0cbc3b2474d865e1dca36cc32f0db11c0e19787028dbb0cbc3a64569865e15a213ac32f04e9014e197805287070cbc36e40ad8182031c1c180ac80db01b403981568c2f12dc30b46a1882e0f9a30bc447082e1db2197c6a1065e185a46bc5410f892356093884a91a7048c03f86a5841607c2197c32f0d49234626386e6919f01fc01f80c4919b070414e444988920e5c27546a58d4a0d9435048cb8896139203cc109007e01e406343318482201a197c32f06620d72464c71109a1231e10c812703e122c609288b08013049400447bb82461eea37dc6fb10ad1d0e203874308e12316102829c8c2f0dc430b48c384120ada3bcc2030ef221a2460c24110ae1bec3a0488f900a194a3e1c7c3092d1cc6398888e917f192c45ec41b0d6521ee22187f28da321ec3b746518316061421b811b07cd0bbe17783fb05bd103e32886d10d96103c36646d18816105c36846518c9e194c20286509177110c1f548b9896a139245bc41d0b461c441f384b70f991cc62338730916b113c09086e09167029c06048b1807e063a43bc4f5033613c229ec0a9045511ce10881f881eb14f407a443582d2116423984348b0b005c2c243c589960f12424c241109117260e185c88b0b12642c24855884221da12dc25b10a91c5619587148fdb0ca43f641df841e077a3dfc23d0f7d21be147885e8f2f116c437471383aa1c4a204c4090f2d0146025805090eb107c43a48af84aa1762456c167045108b60b4822c8e1f1694274420184021c3a455c27303ed1c4e092871287ff04cc21183fe9147177427141df9146077c3ec48a988961b3a453c7d90ffe014a452c131050607da451c2b70572073407d48a18812177a443c8870c49227e0fd80df03ed16a62d484948f4304c414681f68e77110c3d08890803b075400e873a913b112c3b4489b8996119c221840510ca125c13085bb03ee1bcc095888488db132c134846d09e52196269844310c922662218808912f09043a048958cfe06f432f48638886218c448489384e6) (ReplayFast.packedGroup 6 0x124e1e089248913095c3dd4145802a005c2fb81c1083a0512043c08700a5111607682a480f30dc402fc05f00f2189410c87308873134c2e5871909e61754377875d0fce0f041b2829d0326171a03cc07908720dc4311443980be01e410589090ef9070e0e380528367039419a83d880f30dc403c40b382461a9203cc05f016606cc03c40cd89a6134406685ce83671d7421481b30386105421c4429848210a221cc2190bbd10a60de87850b1d070e3ae84d3036613442e5871909e603342e685dd0b1e10a2066c4d10baa1bbc38586e680f31f9c1e0875d016606cc26985f30c2218540e1860d046e03342db883d00f213920e1c05f0166070c135c4150c3d070e0d9860704a61d7426885cd0bba163c12441b389a61d7412185390bb617942f087190dde1c44279829d09221342059c05f04c209a413581b301661d7426885cd0bba163c214875d09a217342ee85b707161da422181c2885308c41aa43f5841616ba1aac1390492084c177c9291095092630388d30c15070e2e685dd0876134c41e824903861a42124c5cd0bba1754377875d07e906ce02f826109a61d7429c85e10e221344059c40d082a0d9430f82130f2607dc058c1330d8101e61c58079053a0a7c2e484930366208203cc56b0ade1c6438884f30912134202fc37100be195436b84ed0522144c31280790d9e1d7420e84d10baa1bbc0e0829d0ba616442e687010d561a4c30282ef0976137405880b3088a111c12440b389721db424d83e5061a0922058c41d0eba13442e98591038210e42ea86ef05460a742e6858d0b961c643f383c1016202cc48c80e706aa0d9416685750b2e246a177c75d083a13442ea86ef03820a8c14e82310c4a152c2e587190d561f9c1e084f309ea208423482ef0c7e016c03d8147081f046c10681f087f70dbc34e42ef874603943558605078202bc48c83650a4216741a483d507b20de418b83a080f3098410681f9010a0b4202fc05f06e201e432940db8b96175438c86ef01b613d203cc6230d52180c269875d0fce0f0440286cd09a2172c2ea85cd0e321bbc2a585dd0a72225c31e8665108e0bbc27a80db046e19cc03c838707360e742718437025200fc3c4830a85df01ec1338673052a16dc1c3876480bf0dc402f812d8c120d94485864c80b7005402d405f8382134c096875d100a1f342ea85cd0dde177429c83f509a61d743e685cd0bba20f42c785390ba6164438085d50a961bbc2e587190382201424c84ed0522144c3f383c100be13cc27a82a308c211a41d180e51042103c22186010d9603d427c8145025610041fd842905b60bbc1ec440f8fe6126c1c3870880bf0704207843900bd103e30f829584620834425811b0529017e13481c109a6110c3f982c1104e126c1c585830a8604bc0a2801500be14b21fac58f09a61b9c2db829d08860e1c133861f0c72198c47e867086c308dc3ad412d86e204b20fdc393089a138a0d9c8c90bd904b61f6840f0eba04b436786d70c4a134410685cb0de6203409583650f0e1b12096c75d0fce04b412181b303f6188c31e820d010a042403d809283f70fb4207846706c208340fd43618c1207042f341fb89a60fb420787d5010a0d840fd81f905aa04ac13083f4836706cc3bec3650d8506ce1b281b28bcf187c26884430f8506ce32686bf0c360704106889a825b134c1f6840f0eba04b40d986530c4621a410689030b9a01ec2ee85390c7906ce26981b30c9e187c2f38549841a1522096c4d306ca04b20d9c4671132070408c412d8c9a1afc36184430ef1046620284670886134c3b48863069a1df42ed81c303660c943798719101a13cc00b811902591e3607e801103961e3241fc22701811c2e246829c85830b0416283e4819b134c2ed85e50e321bbc27987c7053a0a7c23480cd038603d2297c07d013114b6134826b0a5e153413381c110b61c5421c83df0b7616f4296870110a1126640f870b0931036e0c0829f019a036a096c8d70259179e0e085e68fab182431286230c42243430f475d840a0092382c425039e1c0c09881528e0710940e7875d00a5120e016883e877f0b7c3974083884a00b40aa8159033a073c3818083012d067e013809882bb06f4426400d805a04cc211815703ee00340cf87d6804b00940ff87e709da0a440ae836f0e0a24243c0813303ee227c46e81ab0e06014c01388ed09060c241df85130faa1c323c0c9090f011f7619a82f28faf1c0c04980990102237a3e2c00501310576012815d03fe1cc23c7c43708e11cc648482d08e1b0d9434c41bb847e03b40dd82a082bb009405281ff02ba1c141b784d30fce1cc429c878f005a1c34366863d024e225c03d884703e11e3e34d8633112e16bc32d473187da176c38c87c707460d94398802d12121d3e16f86c30e5f1094397473185b20d7434c470d884a049c48781588e0b00940ff820306ca2424326429b810a0d7442082d50f1d057626981ff0bd217ac2ee85390b1e0a6c2ef8405088605722efc6390cc616be091888a8b1f090444e453984861c1214dc48707da103c29c815d89a6057414d87dc8a73080c2d744cf826614e2012c6250406182401284cf0c4114e6210858e899f0dbc30984230e1a0b6c4004025840618240ff87e7099e188c30f840706de184c21283410b1e04ac012874b0c16090422785388b1f))) (q (q (ReplayFast.packedGroup 6 0x181c31284d3098a017c012807901620f0412980a50482182c124860900fe106c26880db0b9a0a0c14285dd03960e0c02988af00760e1c06087e90dbd036e303860b04a60874165839d0905029600d860704a6189426986150be6131401285b90492182420d80db09a1006e2628025003501e614d86b90d660a4c0588079070e029413084c5041a14e426885d50b9a152c2ee88970b6e08c414a82ee85370c8c149c0b1014a01e430c861f04c2099c306862506de184c40084c500be006c303839b073a0c2c16588750c161884120829281631af4156407984c2131405880790c3e1acc02f834b0c9e04761068017023901e605280b100f2099c14d84f90482090c2d782310ad113e614d84d3014a02c403c826704c21314191866d0a721b9c22784f88a73101c45f85970d69133e016874a86470984106846b002e133a03cc26704c2131430c860d0c4a017c1918241048601e430543238c32131402f82670c1a09842dc860b003601e630382cb05a60c8a00dc62509a6131429c85e10e22134420380790416006a2dcc62509a6131422782930dce160603c841b04161822058c0b10d360dbc35940b181620a6c12182410462099c2c086190b5f23fc336458184ce0984262805f090615a61068017023a0bba241c60d0c16181c165807f00820c8c22d878d018d0a6e13086250d72083400b811d090502c6052829b04ce02c430c866d09f3197c12884f881630d9413084cb041a11ac00b80b089970dbc309429b89960a6c130829308d6133e1b280b089071b4c2cb86548163099c13080b1099d0a6e26286250906184a058c61b0d8a083414d80b0899f1834235866e8997131435c86970907134c22784190dcd11ae10687948037189400d860885271314203801709a2083444385cc814b09842628203014a0a4c30c864b0d661ae43c985970d5e1ad408c86b7069611961b4869687d3134c3d4438984a60944315437b8ed216dc18a837b07110f8e21583e307dd0efe226885a86470cf422d8322874b113c3d94355837e1112041c02d0e5e084c3a2808305bd0d2e109802d0f261e741df42cb84aa1fe429e830a847f06d446041198996046209bc36506de1e0403e89030c9a120c34c411d80f21cc42628079047e1f9c1e0875d053604dc26984c5083613442e685dd112e0b2c49184d30b961c6440f85f5023a18b2165c5cb0e32207c48f86570bf2119214dc29b026f0d9409b429b847e01f448184c50eba106c26885cd0bba225c03e829b04a607c4094892e853713143ae841b09a217342ee88970c56094440c423f89a613143ae85390bc20d9438884d1083604de48486be80f3131402f86210c4a01e4267860880f313143ae801b0c3e181c262841b09a217342ee889700f2182a08ec267046e036a03cc25d1035006e26984c50eba14e42f0871109a2106c30f401786aa005c1f687e700f20d941b7890b0c9a1a64016874e8033242c35f401787da13143f3875d027221a42e68701003208c400d801709be134c31f81370ce9005e26284130eba21a42e587190b9a1c0400d82310bba175437786f3027201e440f8017023a1a4c31f86750d9e01ec133882507ba07c427984f5023611ac1d183e905360e94362411d846e090408e862c802f08c41f687e7002e18fc09bc6cf00f60d2a00bc46d04620fb426287e7048204dc1308283050a13cc27a805308d6015400b86391246198a00bc3a3098a0f740fd8017053608fc03d81f10fae046c16586990d161fb211fc6310fda18da00dc231048608fc27c8666803313143ae88690b9a1c0409c83ed0fce006c00c84df09a61b3c31f867500f6094c1a5c1f1026e046c14182cb0fae1a7200cc01b098a1d7443485cb0e32104c3f383c1103e00641a586010ce2119613380da8697172c38c881f0de60f7400b80db04ce19d43168331023b248c32b4019898a1d7443485cb0e32207c00d813907da1f9c1e080190c0218e406d825304c204da00cc4c50eba21a42e58719103e1bcc209813907da1f9c1e083dd002e036c130813704a6047431f40178032005c1f9411d84a2094c314401b898a1d7443485d50dde047426f84d30cea181435586cf10ee149c00d8568823b13143ae88690b9a177438085d50dde172c38c8079103e14e434986050d9e21dc1ee8527003615a433a826708ca13cc28d846b0b0204741a583e88ad3199c48384f9825213e200dc8690b9a1c0420985d50a961bbc09081b512020b2c0a380ed00350d56262805f0c4a15a4304861f06aa08c4121824104910d5630484d30c2a17cc262875d080e134446885cd0872113c2ee8267125a14e41aa456989a60fb426287e70eba04e420988690b9a1c042ee85390c0e15a4118823704821834305861f0ebe1d5c09b86d907ba072c1c1865100fe20fa2b4c4d30b9a177429c86070e0218542f987e707821d7427380db07260e2c30f82670c1a184430a85f30e5621f4305885b00aa15a22a1c5430b71167636280850c49165e105879c8a53082c2944079898a01e22c7c8df05e51636042888081631e540fb80b10c9915d649481f080f3121c03c42c383720b0a22bc443116d005600a845689ef108c3d8440b89ee213a006c21300190b0e20582c281bf037c3e7452d84861c720bfc13902fd13e6106884a89bb131c3a144bb84861cca24cc25d119d) (ReplayFast.packedGroup 6 0x195e20a844b040e160426784838b9a1784241419f8222067a29cc24b0a7117e6013815885bb084c1fe85f9005a0b72328c4770a0118c6040888081ff18c407f874c8c9f06d410184d10baa1bbc2a587a50b29187630e83710d611906267856e8c7f0994073829e8c7b0e0418546398a0223a4376463182e60adc13c88f48c07180c01387728c5f1dcc15e462d8422142a0b9c21105720afc0f2877282e305cc0b884968c57086c157832f0c5302040fa462190061cb22dbc2b9033a034c0378052800308e4000453590721ada1f6c3ed0b6d14ae1f68534834f0fb40d343c98a560f22246c3ed091905560aa83c885970b2c1e443fd87fa0f22294c5290791165e2cb83c88c0b238c1e446038f3a0f22300c8f7079117fe43383c88bf323b41e445f78fd60f222fac8d9079111f623e83c889ef13dc1e445e791ba0f221b1c36307910ffe1ff83c8886b10d41e443f987f20f222efc8750791173e43883c88b9321ac1e444cd899a0f222e3c80f079116e63f183c8826b04d41e442db85b60f2223cc47907910fde1fb83c888ff11fc1e4413382660f22210c4210791108e21183c8883f107c1e4440188020f2223bc47707910b7e1f682de890b0fb4242442787da109a16cc3ed05b116be36d83c88ac7158c12345a5881a23422a1c5a50f510eae2a183aa86b3110c373427584920d62127c4d90b5d0746016821b02b1042e15f82b903b209d207dc24f0b72042c07d827503a116e615c82bf03ca09d22dbc345009a10942588889064516be11d88ca8b1b0e5443d41d183a20ada2bec2bf057209ec19743c98f060f242be4137826e000221dc44f0dcd0f261e482090f2a1dcc088858c87930f24364843b0d6a0dc431088eb0f0510ee36a86850d6a005e1b8801687930db435a430f84461c1c272419789a2174c2c885cd0bba112c21d86e709d6126c26b83c9061d016e2a586ef053a05040a380cb032e016a2c0c5dd0e020484229457d8c420dc435a45778486106c09089010ada1c042ee845288831c042ee878a83671b8c2754155805a108c0aa4181888206cc0c0857c8ad309f4235444988921caa29cc2bf056e044413a400189be088c3b3809d013e0002224c44f0e1d111621d886108921c7c2e4844488a31a041b5860e862711440bc831307d514ae23b87c08a33094c31744d588960914275443d89aa10f427144f98aee1622246c229034e140222ac07f0c690f8e133823706f7134c26285cb0baa173438c86ef0bba1f1c279829d0ed212341bd426f89ca139c18a83e308a9033e1378223019e13d2068c25d023200fc24c80d1018d09b620a84d0832b09b4110819509e5133e20b85a30e22185c268448391721342240c3050612117a0c4c1b9031108be3798719111a1e8c2f4417d845e05f411543bf8836131426885cd0bba175437784d304860d5443083bf0dcd11be34186890cb219a422786e888a7113c3bf444d8d0619640908644871f09741c7437d8c4a0dac36240cd819a1a2432c823b0cd10d7e1af8645040e183a1afc2050c810cce2d283ea8527044c35e4277841207da092c3710d72049441583710a12097c1b883b10cbe1adc2258291112a090410587a111ce012c13b84e509b219b414383330b2e12043bd830906f909de2f285e10dde1c4442b82610b2e1ad4263872c824b0dc412f837110560dc435c820b0f42239c02582770cda136432f824105220ec409286b70a06225422582610df6139213bc2870a0614040fb83b702d60df2092c3710522049412fc36b0d5d049610587a10762239c15981e311b6049412f812703e2000c13b815103e60d7a092c10d05261be41cd882c806f049401b443990fe070c0a943fd82660ff2187c30f0afd10ce0de815d1152125a1c1c6ff0076014a062c0c500c6030a1bec3590452094c055434b888620ea191c3450f210b2e02986ed08fe1402156c28703ed028e0f580a2815b1bf4272406580ca02b214dc5bf02b9069e21981a70901062620b8121028100de01b8188847f1a8c11f4295839612ba149c383073a1be2124c3850e4508fe34785ff0e3d06ce1c981b283d314ac2c5416b886605aa0d9c45309d5068e0c0887d0e3e0e4c22684ea8303135c1be415f903e134c355413783d2057c3b3411d84161c12004c1d7024600243524119807e04a40d140db874611ba066c91f04821d52058c02102b101e61b2890b0d85017e1b2836f12161a62006c017019a192c00686350c321ae402f824100f1017e00b80cd0c96003431a861900be01e61fa865e80bf005c066864b0d66186403c805f0161033600b86b304061864006863500f21ae411f865f004b04a4106888a801b005c30c80b1004a0032060c4c5082a06f428c84d0801b1acc00686b8814b086421284ce8107131420a80cc801b090c325800d01061ada006c64b12161abc08c86b506d2003434b405f80be020e48586af06d21a5c21281270105017e35c84c50e82176c38c87c70746178c2c8844f09a613b414885130d6e105442481bd0366126a012c0170d661a342fe869f00f21ae410184c5083613442ea86ef123217342ee84d304861b9c43e829f0302218422680e70e3d006e21284b0802f006c262805f041a047400b81368037187c31286150be6131401280790036183411b80a509a2101c2c040a5898a10e200dc61f0036)) (q (ReplayFast.packedGroup 6 0x20b406e816700a600f4055806900fe032418d87ee81930944034831f0252063a051c203040a192c1fa861880c3134c262867f0d1a0e3c3b484e7062a01842b587190f8e13cc21583c30655018618a84d3098a17f4346829f053a018405184f3104210ac0c9847881470c542f88561078e0e641958593085a14dc11282210192028a1c7c4d3098a19fc2fe85db0bca178438c86ef0e2213cc14f829d09a220840308193117a12440e242a38a8e171a142c44f09b90a0e1a082f8834b116c22c882c830b0d1c1ec83db07620ebc35783a106d60da401e861902f61a5a0a7c6e50f7d03ce0d280528163109433a40a98762140a041c213016101a612a807f015217640948499007e029c04180f3031e061418e816700d2053a079c737115a1dda041c255105a166c3fc87370309010635b84c50d1a0104141828500a6020c325820303821f3421480f30baa0dec32f86ef04860a8c31a80e500fe0e3c00687170319020e35b84450852197c35980830462090c469863481e7134c31085e88083010432580f3088b081400640f3898a03cc26883bf882a1aca079c4d30b961c642f485968083131409c820303821f3421485d50cbe1bbc14e82a30462090c07287f70c6a01fc29e882d001a0104079818d018d030e101824310fa0efa054c0a9018506361ce839b03190bf60428211022a025c0f4c0290ee61e520cbc23109b211220bcc341083e001e16d800705e1032e1b882070272015e35d88bf0edd00d612082a50196112c2e685d30bba164445c8497032e066c2224015883a06d41198203002a15b42b785710aaa151c2c88179028e126c02b831106d20d9c01a81e90671005620e81b50466080c131829d04ca0bf429185590b22051c0bc849b0622005217ec4c90ba613420c6c253105a0e1c2cd822d017a04a40c688bf05fa10dc3f986ba81eb03d428d866c81eb0e1c05780f5004b009432f451b8c32083412986b90406186403d8387015e04e40f8811b0d6622fc012865f036a0904227883b09d6016c2f240f58d72186410684d9048206d42fe820309ce17942f086ef0e22215c47d8263104a21a413286bb01ea01543024025804a186217ec25d0b36170209bc51b05f9010e021813680b7010c02d41978086065a0c0c043030109be021826e8003010c0004445808611121dfc043077d147e02186ea8347010c0d141c58086071200ac043002903d602180f48093010c024447980861c7a195c0430afd0c0e02183028653010c28f43258086160a180c0430a410bfe021853285fb010c2984271808609c20b9c1170ee503fe07f817284b70d0c179423f84b6057e15c82bf04f61eaa023c3710c15010e34f804306ca1a8a021c69f008619244888478808b21543b9813104ed010e18082ff05fa011c02280430d2208fc26383250d560cac2d586f30b5a1c042e585ed0e56057c32e86ad065219ec0d0c20904ae0682194c23f0826131c193c20309a108fe34f830105fe0bf4023804500860d941b8836f047e185434a82db06ba0c040218047008a0bf417f869f06ca08fc1b686a7064e1aa420a86ab088616a41d883290d590c9e34f830105fe0bf4023804500860d941b6836f047e1a5416d841f0682001c193449587620f42193c41f0d3e0c0417f82fd008e0114021836506da0c9c11f42f185b60bc2193c2db06820bc2192c30105fe0bf4023804500861a4434f836d064a142435483010086011c02282fd05fe0d9411f83b106de1a5424a83710c2a105419382db06b90c96192867b0ce61ab2192c3010086011c17e82ff008a1a7c1b6850f0d520dbc34a84950a1a1ab40af85ef0b220c943484495898e0c040218047008a0bf417f84c9047e0b6c34f85a906ba11e2195c4070c7d0c96355832b064a110c20a84948c7f0f7433845a986020bfc17e8047008a010c26284c90c7e1ab2193c6ab06560c9c19285a88ceb0d04259463f876208fa23cc3710c2911be3ec8103022e1d343b982b681af0f441ed80d7022e014c3a68479096110ee08a83da826f08e409b430f89b20c3a177c4d30875065626f8194819f137c06740cd819a11ba10dc20d05dd023e10d808e8b5f086c2d740ff842203fa11ac2350c7d187606a885e833f086c0cf457d841e15f2288c4c50eb90f061e085108a2b0f0428a439f87820e7a28bc3c10a2d0ef61e083bc87770f041dd43d987b218721e9c3d30c390f5e1eb861c87ab0f5430e43d187a218721edc3db0c39044e089861c822f045c30e40fd81fa1872080c1010c39040e081861c875b0eb430e439b8736187208ac1150c390d1e1a3861c86870d0c30e4341868218721e7c3cf0c390f2e1e5861c87670ecc30e43b5876a18721d7c3af0c390ec61d8861c879b0f3430e433d867a18721cec39d0c390cee19d861c8a13142430e410982121872086c10d0c39143e287861c8a1b143430e410f821e1872339c0170d3d0ca6194832b064a134c40b45a988860f742d44671864e0cac1f74667912a1ada332c12b0f4d0d8611b826706c20dec3fe460384ae180610b85b2838707540e1408f91ea04c4047853a8b5f180c2d7432386461e3c300416d80c605b2062c1d304ae1bda061c0c50dba030a246c2870919198e21288828cb3134c26384070875187635e861c89f31084099812710e50c3626986e6859f0c3416784f90671) (q (ReplayFast.packedGroup 6 0x136401b84370bfa1a34051864b08260c9c2ea85cd0dde177411a826306aa018c2738301062a0c9406ec87d0d65028e0eb8790812b030c04186b704ba18d42638037086e00f4336816f0d2e1044268814f0b9617542e686f30e321bbc2ee80a301ba192c091820b03ae025425984af0d661e6c23083dd04c20fc40a6812b124d037611b84d909ce0c541c38063046a17f4346826306aa0bfc23c859910fa10ac13782d70d5e0d2427884950d75028e01b803d0cda08dc26c84c701861a5c20884d10b9a17742738315070e097431a80630baa1bbc11a85cb0e321bcc0a780830d6e05bc2fe868d068e028c325826306aa0bfc23c859910fa10ac13782d70d5e0d2427883b90d75028e1a3803d0cda082c05187d10f361aec13087a103f2014c43780e107a9030e04186b704ba080c102816d0c95028e30c834711ca056a04ac1190c31020e41c803680c708f4430406184fa21bc3d582b6806f018401e866d0d721364031867f046e13942ed871901061adc1df80370b4a05f4061864a806f1adc01e866d03fe080c102864b0c32048c0be88150d7623940ea802702a201f401b8095034e07cc280408380c619fc06e864b0106028c102816d8c32029434b81198232056e00686ba8233075c472837302260612041c0dd0c96048c01e866d0d721364031867f046e1394030816f01e6020c35d40f38cfe08dc133838e8107075c07988d1080610440418697092602c2079c4770bfd037601e866d0d721364031867f046e13942f0871102721de4101829d0d7622fc23b86e709fe132406e86ae80c7046435b82570fb2018408c86b703b6095c4618129031e061c03180f282331ae412b803d0cda08240ad87ab015a057c31a886f0d6608f408c415b8d72082412b803d0cda0adc15f816d04c201841df86b904ae00f433684d909ca176c2f0855f0b46056c031872102321aca0adc18f0316046c0ad86b30b6a0882079c0d501e505f6091820b0266227c21c84230d2e0da442286af0f0e1862030c0610d71030e26c823709ca1794377868d04060d840e088cd0d761c6c13087ca80c3018406181a10cfd018635980610d6e030c33f803d0cda04640b6c23d015a18d208cc6bb082a095c01e866d09b20fa436885db0bc21c4406586010c31032e0ff86bb01960dac422864b0d5e042e11783fe8187018435b86b3007a19b426c823701861aec262800d082a081437340c3807a19b411b84d900c213942f087110d66030c18f83190d6e105408586af1216124c24a410b89920dac1b383270c320f6c325811311c9030e01e866d046e136403086b701861acc4168431082a13fc28080e30dda037435783bb09920dac1b486e70c321a5c051811306860e841ed40dd8762242c24940c3860a0c2422e4061834a0de4359803d0cda136403086bb034219fc11b80c30c6a097405180dd11a6192a06ec41b01b9030e01e866d047a06941bc80610d76136427285e50dde030c32588bf040603763bc86e708ee132447886ae818700f4336823d034a136409181d70186081430c8083014a127434b88f106d21aba061c0c30c32020c20188d10841030e1ba818d075e1ef2030c6b3007a19b4030823d0ed2179437780c30c96031433f800d040a099c0c640c583ae048c12b87d9018a1dcc13c816c8187131420d830d0406081c33f861904ae03fa030c03d0cda05bc31a80ad0cfe08dc006820504ce0182056c25d041208fa028c2db0fb500f601e867f04e60944104810b056e18743d5403d8d72014401e86bb0bfa1a34359800d040a030c056876f0baa173437785dd01ba18d40c680b504c2165c32540dd840a1dbc2e685dd09a601a41c384e3086e04a40ee40ad80a200f435d80c3086a00343598251117e106409181d70d2e02b431a80690f2e20b41ba839a815b0814269824301d60dd40588437015a09842cb40c38d661adc20a80c280a300f435d80510d6e103435c80c3801a14d410287f30da20e1c121809b80d218d2028c6b9007a1aec12885fd0d1a134c359800d080e08143b785d50b9a1bbc29285dd0136192c05a863500d201fc1c384e3086e046401f8051116502d610280c30319026e10282510246075c0c98635048603ac06e818d031e0984017817d013602cc03b80b48327134c1288069070e138c21b88b0831b090c3cc40dd886e1ae41218768807b00f414385028157090c28e8326807b00f435d80dd0d720e8c055818d04da064c2f68711053a192c091822704a208b446a861906d6211435783ad076620b40e1833b07b60c842ae429d8cfe131445e832684db0944130822a844f1ae406e867f031a0f3c03486350486039405583a304a21d6436e826102261864102829f0ad61c640c982870d75064e26287c6831b037401e867f0d760dd400640dd81560944139822a8177040c08b8052815700f405580bb04e619fa05dc3850d721acc06e83a304a21aec1de80ab09a613140068261044e13d4102818d0bda048c0e18711030e09b40d286b6815703741c283bd0d7202ac1d182510176014c0c9867f0d760944059818d8d6613142fe868d0c9622fc10184d10b96173438c85dd0f8e030c31a818d00d1064e3d58117057502ee12888ac815702ec03480aa807b1f0427e803c8193110c22b85e109c612d425c826d0b421a8201ec12904a208ac1c2822902d2) (ReplayFast.packedGroup 6 0xed435c8241089e13ac2f085a30e221cac1f384d10c96046c0ff870480831ae4004865f0d6600540198697068204541ed83d9070201043258121070e085c20383dd00921d3407183b505721aec11883a48093085c004865f0a720afc0cb866c808310940f08752806f08ec374403380660834051403386d21abc35980090cbe00cc33f86b90482113c01b889709ca13ac35d84d90cda0a1c3e082ad015205ac1c8822904a618d201bc40707ba131c2ed85e10de6168c38883e509a20b9c10288a10c3204ac3c3403386d21abc01986bb0d720da435782e305b21acc26380090cbe134c01b85eb06ee1864235863b06b900de22787010bba1cac272864b046209140ef8634806715a405140018e32157c11d84d3088e04840dc84170e52201c45a8617087e209c1898809098212fc02c881d019e1c540248001013e0e34277837e802b00543368009006600dc139820911260ae430e806f065e079c0ce81f6806f005433686b70d661054004865f088e19fc33380370c96080c26785bf092e11843e086bb001a0dd404140378d6e19fc0048033002a19b435984150cbe00dc35d800d040a1dbc01ec5cd0bba225c35c4037850e12342cb4033802a19b435b86b30012197c2fe823104a6092c35c86350cfe199c019864b006e098414380410d7500de35b8597069a1aec3e08503034e09d2019c415088e195c2c08577040600342b685bd01ce03b448a8497033609c200ac6b70d66002432f8015006e00cc33f8203099e00f2019c1b9024208c420a84470bfa1a3412c86350d72136412788b5100e1ca42f08033006213041ef83e10b46027c1f5830f05d2098403282ce806f00dc32583670d5e082c484849280cb124c1b38064806f192c00a82310d6e1acc004865f088e00dc03882150d72136412785db0bc2168c38880a50b2e224408d80d1035a0af40478103022e186402987a10195034620a871b069a118439c86ba80e300dc32586b70d66002432f867f0cce037403886bb0182186410c859711ca131c068872c81bb07fc1028619001a1aec02bc0dd11c900de325801504621adc35980090cbe098401b867f00ae1aec060861904321bb406ec113004e14ba068c3dd098e015420a84470b9617342e986f30e02164423883e50936046c16782e505c62284213812b10fd031626481330f0e1aba060c64b001202b6102812480af003410280c0806f098411886b7082a002432f8447054e0aac15486b909b2093c2ed85e10e321c4413e86bb098a1b443b084f501960e8c30c83d907aa0c5c01b832d005a108c04c81ef02b100de15482a7004e067c09981ef02a100563598037002a015c35b80ad0c96030e3b981170af9015e35986b7006e00540568261043a1054004865f0bfa1a3406182070c3209f43b986bb00aa137c16180570c6a08e435c824f0087201c2ed84c10abe010a061c0090cbe02b4041827d0d75027e04f80a10a3d017620a805d09a102b6004865f00c2192c09080ad0d72093c22b85e0815b07fc10382b9022a1862041c4150ede017626785d50b9a16fc2a5870100b9018610a82b70572040c197405d888e04840dc814707d6126c02e82eb059d005635986b70012197c33f86670466018400a8619040a020c4628261014a00f62f0803c814b105438884cf09a2192c26385968107002432f820500e21aec2b784cf024a192a038c23304ce030200ac0150d65018635984150012197c030861911aa192c1018121099e15bc106864f122e1324130806588d61aba030c233040a03ac152856d0bba00f612786b8806f1adc35980090cbe124c01b867f002a03bc01e88d50c9500f61018641120100562238635007a192c1018121002a133c357856f08d609842ca403d80f6231a01bc4930d6e00f401b4057842e041c15c82bf00f60194266403d8d661ae426f80090cbe111c1278373078a0d9c34b86af042e1334042829311e500de24986bb06ce15a435740098d7200dc01e866d0012095c05682090c6a057c29a806103b6031407f86bb056e192c45f8619098a1dcc103814f022d002633f808304ba002401b8437007a19b429a806300ae11dc2e4865103960b2c14a828d00ce1f941a3807107060c241cf85d681470ddc30c409588ee107c31c4083801200dc21b803d0cda18d40418535012a018c3254095883e04e410188bf00ae17d423b83410956053c0d6852c810700dc34b8535001200f43368037086e018c02b847709fe0dcc1d783b5052a0d1c19e882d0dda17da02bc64b04061a3435d83e300ad018e091820b026610840eb8152801300dc21b80630c96020c004853480c7025434b8411098e00f4336823709b200dc21b83270a6a17342ee84e7070e018c052863480c700dc01e866d046e136404a86970822131c19385cd0bba139c18a82030baa1bbc13185fd0d1a018a04ac083098e00f4336823709b200dc2fe868d012a192c2098327040617542e686ef0bba098c2738315018618d4031c23506aa018c05140c3807a19b42638083012a192c2098037046e136419385cd0bba139c29a8387086e029603f80d08147037423c4095806e10dc01e81230a6a075c212811d030e12ac027857a8107131c01e866d04ba18d404186b701860254051834106ea053c30c8413014a192a051c0950186020c35b825d0c6a131c01e866d046e))))) (q (q (q (ReplayFast.packedGroup 6 0x19e3ca8787015e019a082c13b092d000611d83e90bb617942f0855b0b460002080c50f01760af207cc133084609dc107827b0ee60cbc3e44093884a024a010c021042614ba007c00f013103560eb86628187030c35d406783e606a402988df00cd030e106807d12061e7a057c20d010207e410680d50c61025e2b9829e812700b41414071843e12f411240678226025a013c911011e1a04013806704821b12033c027046204e410d402780ce084c013800f004200440a889130131009e01380c311ca012c03380110d7e04cc1ee812b00e20b1c347821305c61c1435786c3080a111c1f2859f0b461bcc2f086c5030222e42bc883480e3198403380c304260084008807102a21c4c0e186ed0c5101c6330802100ce003c109809300e218dc07c809880e3198406180710d8604cc057810104a2024614382290456092404841018266019c16386bf0cde1b1407dc40507ba110c26c854307c901c610981d70cc6009a033c07100ce1b0c212802680cf01c417080c3090e0404213802d11ca04140a482f300ce03ea082c2130186121c0388101084e00b417088e5024e054403982f28203023c08086610d021afc03884030186084c09982ad0cde111c2f3846102ba16f42ee80370d89040608081330186084c38988e48203121c038842700fa084c06188e50d5e0db408987fa81f701f4009407180e2009e06188e5004e1a64109807d06e603be089809880e3084c077813300e103be01682df05ed030e04786810d8e022c0064093838e23ba048c1a70a0d023e09380930426023c0618090812703bc04780930426009c0a5862e818703bc0988093018503be049808f0afa084c077832f055218a2061c08103e6159c029408f8186023a049c0fb026201f447a8213033e238404940fb842618ac07d409180fa024207dc02102a103be1098151011e009c31740dd8226040402940d186820f6a065c34109510316062824b0a31031641186688187073447a40c18e4e183c10a8608815b143c08a82bc8153083c0f080a90a1e0ada054c50f0185029610e817e8147143c3a34095866a122c42c4085884a0d0417d40838fa60214149873480e3049c0aa406f884204cc2e740498b221bc41f582cf093500d626885d50dde00d442b4043821a014a01ec4d904761ca2019c38707ad00561a387728013002432f86b3002a00cc35c80430cfe012403786bb00e21864092864b036a124c1b58845007a1aba038c0330d66010c33f86b90106002432f8015009201bc35d8241089e01c434b80950c96108410c80a30b9a1c042ee84e50efe136408d86510b9219b414481cf0bf2014a051c0c509a102561208121036a16042a283690282199435740718106005401980090cbe1ae4021867f009201bc35d847704821acc227841f00e2192c09081b50b020a8c24140718066010c004865f002a1ae433f804900de1aec04a841f08ee01c2041c0150066002432f86b9008619fc024806f0d7611dc3598403117e106409286970c320254038c071120a13dc2ef831d08bd01c610c802d068221e4258406f84821acc26280a30019010e35c80330d660054004865f008601bc30c80710d76131404180a385de106434b837502f2097a041c0090cbe005435c8209010501c60378033002a11dc038874d0502141424983b480e311dc30c849304be0ec447882b30a0a20b43b9833f0fe2045c1eb406f8066005403788bf00e1020e122823b0c6a03ec3364071842e010c35c8033002a1acc004865f099a03fc0f281110462142c35d8061898a0bba021c6b30012197c35c8033002a17f434681ff00c21864038864b117e133407f805503ca044411882590496142c15e86350cda1aec13084d900861d02038c0150066018430c806f83c216ba030c20709f2192a024c1ff040608143258619001a1aec020c7490a52021416e403d86820ec41ec83d101ca0e1c35c844f048220ea019c0410c3200cc10380090cbe1acc09082850d7100ce02080150c9600cc01e80490cfe085428587a110de014c2498116809300cc02080c10c3100f6019864b0082186400a800903c202b433f40338c9600cc34b8015007a078c1f6403d84161aec01986970d66101c1ee80150012197c024803d0cfe07843b98061057a01bc081811b023900f602086190d66101c26380090cbe081401e84d08093124c020c0330d2e005402483450082192c04188e50d75010610680710d761d240204083843200540198697084a022c359840707ba002432f800d0cfe078435c81d10a72046c336823b0749012604580330d2e005402486bb001a19fc038864b084a078409381d080e3022c006867f0d66101c1ee80150012197c09080ff00df08c41d286b8809301241068748809300cc34b86b3080e0f7426380150082192c2128219005a073c03784b102ae056402984610256046c37a832280831acc20384c70012197c02080530092039408881050cfe18d4101857312010126004865f0d66048400a86b9089e1374101867f0e9a18b2020c0090cbe1acc02086b90242113c26e82030cfe09fc0324041811600cc34b80150d66002432f8341008219fc00686bb0092039408081130212014c31a806f0c9615dc35c406f884a1d8a024c08b008219fc00686bb002a00cc34b83410d66101c1ee84c70012197c1ed83d9070e) (ReplayFast.packedGroup 6 0x1ee40f485e509921bbc35785491199009600e864b040622fc00380c3004a093400485090d7201a42ea85e509761342034c6ef124209840324025801a009200ec00d0c32007403c8213004e02bc06a8464803b003430c8069000e030c14884870426002403e851711ca00a4213801c80d3003430c80070186084c099822511c9003635c82050d66001c06182910012003403c85350a2e01a433684d9046e1694422825705b60ec41ad406980120a4428b81d7013608a4048853d00d207f2048c079082a081400380c3049a090c07580910c960704100873f0ada1774453409183ae02442cb4069873a01a204dc00700c70a1c061400d8012001c06183750a11001e03182910d7213b400686b30012144c28a8205098a090417786590806106434b8341000e095a031c2910d7213b40048513090e1454031809a816b024c34b409b8cda099c26f84c5052208dc22280f309ce0e1c006808b0d66026c20d817f01ca025a04dc00d052200242768513090e19b411b8267098a1a342fe864b03b6134404b85d5031603c407486ef038a2312031c0790012142406184c50d72134c0318437093e1294359800d040a026c2f0871109a2211412b840707f1026e27284e304860e1c04d406380f2002428480c3001a075c14880790012142406184c5040a018c268829d108a095c201864b0682075405784ad031e061c0b4852b0016048a031c84500f21ae400485090186134c2e685dd06821acc0068205016a093412184e500c6139a05ac1d700d20e6c1ce80bd0615018e0eb80c30b9a17742ea86ef0d1a17f41c384e100d2093407580b5031a0a943258261035a1094057806303ce12b42958186839b1424061416f8cda07340b742238762030a077c1b5049615b442b40c7818e0932014c02901dd020e10b808284430824287846e808b083c02241e9882a0d62050c2210446058c05081e884af0dc412f40d383ee07e409a80d284ab0d94340421b802e0dbc33c41818d06005c359417d836a086c34341138226192a096c36b0c11044e1b8812c820f0d9417e864c815b1d34056406b85220d7c03e81ff05220d7c481864d06ca192a007c2910806105420c840703c6191c1a0865502fa030c28483c90bea041c32181ad006e1794377825503fe0d7c302811300d6003c0c042558a12195412082a510ae039413087f503be0c7c1ed41078682041a0f4c3030aa1020e0f48082833304241264189811e192a087c10f0499030e35d83710186189a097c447024217542e6854b0e0206240cc843f104e0eac0974251847a1ba2126c24d0c6900562308015095d07b608a81ec849b0dc4303836d06ca0dbc31b863300cf08340334239841a08e2123c2470aca0c920aec50f02b9092e1208580808f09cc0234249848223ea07fc24b01fd08b630983710d2d078e0cf865283b7101c20a806300f102f611681e3017a029c0e581da835f06bc359416d83820d2a023c16d008d035606a804680d301a4023423f852a011a0b7c5d9008d018e0318046824b05bc09242398b66011a0e1c1c3008d057e0af8046846b05bc24040cd82de0332119c16f089902ce0598046845b08b4023416b82de05aa113c489008d08963898046803b0074023421f9026011a10ec16f0ed5086e0b7882883fb166c02341ef8f56011a0f6c5c5008d072e0e5804683cf1fdc02341e38ff2011a01dc03b008d07260e4804682d305a402341838306011a0efc16f08bd00fe01f804683a7074c02341dd8dfe011a0c3c187008d063e0c7804683b71b7c02341d988b2011a0ebc251008d07560eb804683a3076402341cd84aa011a0e3c25d008d06a612b8046834b09cc45587510496040a03cc6b7034a01e431141a78c06011a0d2c3710d6d06860d08046834706cc26841a184a216ca0cfc6b706e2188c0cec365004d059e0b38046832f009c322419389b6210a04dc09b008d050608a82170147028c023412986720c042c540d9825e0362043c4470ba101b6006860e807304cc211887e800b131c2628627000a188c23b84c90c361864265841f07f10016002861306de1862002c4c70992186c01c84c50c4e0014249813505b60d8c0f980870a0e007c1a183f705f100e626286270992186c24983b08027133c14d4005898e131431384c90c3601b430488310c1e070430f835f05b6064c0098011025200140238447099e16fc3ee849a8027132430d84c705b6100426384c50c4e132430d82db08fa11fc00984fd06b5004e0fb81fd010e0d6c00f83b7061600e416981ed002501b616d820b0266108c0a0806d05ea21fa0c9c19304d6188a0c9c4c90c36131c0c982db0c26106430f4193898a189c26383fd0c3e106c304418b8b961c64269846d04d20dea0c2c2450b0106061a2802905f5053e1a0814e81ef0bfc29f80f682fb005c45f416d83b6093415d415d868210ea0adc31f061505662ee81a282af186c1b886ae82ab112c24b414f81ba0f620a6c1db008d0526126804682831bb40fb41238682048a09dc34107d611c41638123883e0bc201bc44f006d010e07e804282370d041ec411991ea237c3e941018a1e0ae408082b6808f011c32f41038b6e0ada069c0d300a50406081874c81130404026804f0a76011404441118256202c09941078a1216e2057c1391251011e1b68047041a0d941b786610cb6)) (q (ReplayFast.packedGroup 6 0x14a043c645025e08cc01a8199010e07341b7867906820f641118254810f001c22781990d0e05f40648457070e17842df855700f6093c0668087018a0cd406383db07a600bc06a8176825f062c11c412d8bba1c0442e84e3087a0b3426b84d9048d016e377805b0549008e10782730292008c45280ba824703a410787df0175035e00d83d081330d0420f80cb0036035a03ec109029d018e03181e68047074c436401982be05cc00c40078046001c34181230c3e0dcc34d83670259008e091861f00fa001c34181230c3e045410b88f90d7e0da404c80230d3504b604186be82470dc4359401381d2004a00cc2b70572072405d4007835e00641b2800681df03bc0fb400d801a018c0d0822902d607da07dc20d031d004600882f281eb03d409140e181f6038201fc03f018d048e1c480a7814e08aa08dc0e9024504460d4881103e103c60748103057903860b3822881531b141b286b880d701ac00d812f00df005c344401b863e01ac00d806f086e0e1c26984e30bc21c443b7812f006a0dbc1b280a9002e19e2054c017030219f434084070bbd006e035806f086e0e1c00b801b0a1e00d434484d309c60dbc1b285e10cf21a0438880510ede101c0c0401b8152006c00440a9815201ac00b83810d721a2407081150235006e05480e107020d041ec8115029e013c035806f086e0e1c26984e306ca1784388876f002e1a0402880f10826006c32240e181520e041b783650ee21a62054c00900d604bc0a5406b81e2073409481a502220d040e6831f01521b1418586bf03b204bc340824101c2006c326800f00d503860e6804f0212053c0ab40a982220d040e680e1096207540f2874d0152042408c40e182b607642648111086e0e1c2018425025e0384228812d06fa0c9c12081b281c3044420f82df094e0d040e680e1039e0f3c08481c500a5002e005817a83ab0d9401a41cf81de048a0e2c17b0016163a0d2c38101c104460d2831f0d2e07341b281330d3204a421884a1022106960e6884506d20dbc30c86af006a045411183d909420d1c054811883070dbc35c4129844604a2035c31f03be10c40e68437070e04a4091822304c2087435f84410ada04bc035868082a708c4110412f863e054c184812e82a70c7c0ef80f282672114265412f8fc20692078c31f086204bc18f81f901e203ce0d4822081e303cc07884a10862127c18f8017022302f406e8110825f05bc18541118c7a0f62079c0f10862127c18f867d070207f400440f18862127c037831f086e0e1c185816f001206bc100883306e2005c1218005016a13ac20386e481c702ec05140bf821e05a415f40a981e603c40294089884a0d04287872480df07140ff831f049a0224037813303be0752044c1c5098e02a40ed8089049a07fc18f8437017e101c07181df03aa00d40c18461093a127c0a98131022204bc2d58701024a102407587050459060e01a80e10297005c10040e388620384109803481c3073409440bf8c3e081434140a983b602240e281ff063e0f341c083cb061601bc21880bf0962073c07180e1076607d416f814b05f202a205fc1c503b6022421280a98b86211403682228113076c0e281ff015202243b982ab068e02fa099c4210266054a05fc1e1063e16c405f81f9030502260f08088849b049c0e242358c4a0a6430f42258d121a0c122829884271444100c3710c1d076e0e2808f033b067401a41c5838a076c0ff850f063e05040fc80de83b701040e2831f03b6076433e8381006a07f61b287710d01076e02081c503b60c7c0fcc2350fc1076e03d803503af23e412a40df822a05a408082bf01be1d320e2c1c506be088411a81a8838f03a409241c5863e1f841af81a582d2088206fc07b01be07c2065c41f0195068603180c2831f008c03d8098831b00ec03a401b839e006a0c5c1c7049903f607e824c821b04341264187873a09320b7c39b049900ee01d824c817f02fc126403f807e093203fc07f049905a612c824c80f701ec12640a7814e09320a2c4ed078104be27684848187141c061412989fe030a092c5030185048e28080c2823314140614109876a030a081c50d018503ee14480c281eb0a2c06140f38502030a078c27f018503be14680c281d70a3c06140e984fa030a06ac4fb018502f623d80c2816f11d406140b588ee030a04ac48f012902ae10180aa807b107401e400f8836003a043c417010d027e1088118813708dc07d406586da0192048c4d309e501ae101891480d308240d2405780820512021c19f111d0106101806a802f005c0034035800e19fa013c2cd02510096021824c803b027c05b4013841209dc08181f8801b094c1264007801a1acc00380c3002601e400e864b117e080c35c80ef04c200240328508803b00340098079000e030c0128027003a084c0204025800e030c30c8205024900761ab836b06ce0da416f80b50c31004e00686b3000e030c1488487082a004c32580090a2e00740ff820500ae186200ec6b9037a001c061868d0bfa049401a86190992009a009c00d0d66111c20a80070406004c09084dd025e1f3425a84b706621ae2006c6b30522003430c801d0c96009403c8091049a1ae429a800900f6145c08480f502de08dc0344091804a01e400e864b0d66003430c86b90a6a090c1068069034219b2034c20309b2) (ReplayFast.packedGroup 6 0x81c0204025804a1a7404180a880830dc402e403d8caa009404788328073003c0018487006f05141b68008805b134c279846107f100ae003800f080a000c23384470b3e16ec2ed889102e21da2007c00f00f100761cb82c9066613a2007c02b003a143c0078008803b00d4007c3710056003c287801d005a184c1b78008805b00ac007850f001200ac0168179003a2002016c007005a007430481210006003c015815304690076016802b001e143c14880ff042e037c01c8009000e00dc00182450e8217842d185e50ab614942ed87190abe1314227802b072a0dbc2fd868b0cd6191c090841b036e10fc41383eb0f6a0b341a980cf032a03dc00e4039800e00dc001802b005a003c287821701be09143a085db0e32045426284d3068205741ec8387074613c423080990892044a016c02b001e143c004802b001e08540168007006e000c28781e1017e09143a085db0e321314269836f0c26022423084f10746019a016c08f001d008608a8020801f001c01b802b000601b401c800f006200b433c836f006900b60168034801f106c0078644805b00ac1a08039005a00dc0018007089e005c33b82330c8a106c01e81ff008209143a085e106ca168c09d8680808306640c7403d800e106c01b8003098a134c227802b0ede1fcc2e585cd070e0e541c583930e321c040cc843f01b60f4a01cc039005a000c0158093006a005c16d8254805b00dc0018007089e101c01680310466137411281ff00f6240c043402d800e101c1ee802d007300d410d8002805b08640038037089e00ac001805f005a09140428741058e1cf201bc6b900670dc435c80030056005c3448625042e04541b286250b3a2202018c003000e0104120806080570db41ba803506e6186434b836701061aba013c13903121862012c06f0005003603f82268007003400180e900c9004e02988df00e9003601a836d0005001600384150085000e0018103000a083c09180f1065e04240e340058006040c0e380050446095a002c003000a1894074846b0151001600280030206001c006860901d200943118209002601a4118860d09b2009c05d80bd039d009e08182bd0e9a042408c80b5094600cc224402581d2048420d844f020606e4009806904ee05a4118860d0256061426c824f007a151438d86e10bc6050c230803105da04640248223100100360898003000a001c0068025004e08442398081015a01e2013c41b089e040c0dc81850b7a125c230811a804b00340018115020608240b482b8801b03a4001400b821e1edc15d40058006040c0d480128007009c01a83710006001c005807d0c4a0dbc116809504460014105804f00ae049c029811d00aa0d0c01c802b033e02340de83dd080e0dc4002862506de090422785f30c22009400683d30c1a0e1c01b84d901361eb42f0873b059a0d3c19c811f098620bc2c4409580fa200401a408d872a001c1ee8241089e06f420284d50f5a176c2f285e10bc61bcc37785a30b220f9421982cd08c2025406182d504c20fcc15081bb01ce161202fc19900f61fea005c0350006017c03e800b033e02bc1058057009e1c0c099406780ce04ca005c07d004e00d4003800300be02bc1058057009e070c029800b06e21894002820b08861054121839509d604cc2ed85e1005600e437985a302a20f741f2812b058e0fcc16a825a80fb067400140678682035c058405f806a0674400405781d61ffa027c13101dd009e01a8003040204e41b28196803701ec39381f08017062c03f80b28007000c41b8003006a0dbc3238067052d000e01a800b100201f401a83710016001c001801b0c46189420d836f045a0d040e6822307b2039400280ab04c2049200dc3710c4a080c013400b80fa080c01a807d0006002c0e68007003601e40338007004e0fea00dc079004e0b42005c0350192001c01a807d0006090c1ca841b004e01e402f8341009e006c26383dd10d2068c2e58437089e1bcc0e5823f08c202f406e83ef11be014c16a800b05e5006e1a080b5083e032c2588437003606b441d80e501a1009e121839508360dbc0e0844302da068c27587ad01da039c25a84b70bca178438d86ef0a96168c466805707ca066c013408783aa1a0203ec0d5006a016e4858254809f013c03e4003806a000c020835f00f6075a001c087106e021c003800301f6016c031862480b706d420d812100b6092c2b68545049202340a3406386e200d2001c007010e03ec01a841b06e218442f9883300c6188c05b818b0006039407e810d00a60644070860d046e001426880970e7e173413281bf02b1000e0c5817f01ea03140e5803b068e01d400180c6816f0dc40318623039a05bc0c3830b016e04a4400406386e220cc221818b025a17342ee87b90c1a031401d810d00c601fc063406386e220cc221812d0b9a17743dc860d031605bc0c38063061504b620d8005064d03ee04380d5840200d2066c5dd025a13aa043c035010e03261fd836500ce1b12043c035000e022c04380c9001e016c0cc836f01f6191a02dc241024206d402d85a70bca114a064c0350192062c03d820d0ae903260cc80c9039a03341a083db07b201ac08481cb047e02f446f818d00a5033603d836f11f21c32064c199019201e2062c18b01890326003807b0316103c0c580c9070e00fa062c0e101ea))) (q (q (ReplayFast.packedGroup 5 0x2841d381eb026d00ce11e8397071a00b2018c003000e119c448813d110900b6001881d000201540e882b504c2064c2058325013a154c0b18070804f009400081a70022009400486b90a1e1adc00184c5000e14d4011841b123a174c2c885cb0de6003c3f98387000206a430c8257041200f402040238022192c012802700221ae401280090a1e14d435b802d03fe000c269864b000e0004011866d04a2176c422810b04ad00b600180110d72134c01280010c96131400380090a1e1adc0f4823d004619b2008c025000200e401983950006134c003802d0836009400081a90062110c00884e303fe176c0998801003208bc020827904e60abc01e80510fc20c1c18f832103b9010610f811701a500f613982b102fd00e60798078805b009400081a9006200cc1ca803d008207fc1b88609007200040e9800309a606a4262800708860d94271861b0bb61c640168261056a045c022402d89a617a4211802c808300f40198025000206a40188003002e0dc430480c10072001c20a8010807b00c4099403983c6040407181ab011100de1b8862480630094015c001034d009601a80218006005c02d803c803f19140ce803c8023000c2c68006801f001c20d800308ce1374082888c800b118404840018042003c2438003098a001c01b803900821864400836f0062000c0078487000e009401b802b021e05a401c80010476008416186130c1a0b6c10488ab04e604d415a885500fe007c039801103e1000600780210372001c0908003004a134c2438005088e1b443d488b50e52201c40482070bca0c4402c82c507be0f8423485f30ab60ce400081750b0e15340b240398006003c2438007000a009401b80210242134c0458039048a00c43d487290bc20ba42d188ba8073000c0078487006e00ac08a821702d201ec3e281f08063001c007800300420b0c0dc8121004a134c2438005088e09140c288b50e52201c4048545062201641f0846906721624293854101b100ae001800f090e00140128021027200c401a837106ca01b44858680804300ac010836f0c95008601c802b06ee0dbc001800f090e00dc01086188057010c01c883700921a5c07c82150006003c003802509a608bc01540498006003c24380370266085401280490462091408780f900060094269800f090e0014003844708ce0f7401587190bd2098415a81ad02aa1dd42de83511145012610a80f9000600942698007001e1ea411785da8087003c2438003006e010c323864b020e00e2021c08f007300e401ec00300c601b201cc19d004a003c243800500621912012c183001e000c2628007007200f401286250083) (ReplayFast.packedGroup 4 0x1413982b5014e07ba002c0130016000400887b703fe00642878079000e081c00d84430006134c087841b098a005c0bf8611070e0f3427180cd0bb617ac0998801045e0d8c10f82db03e6098400284008037006c312400b8016007c03c801d8022043c000850f008d002e0008011021e007c0058015842e028c03c400b803e007400180070026106c3b785cb0e3200440878001098a05fc03c806b029a143c0058261002a024200fc01d0006134c003801308361dbc2e685dd03f6174c2c887010e22004408784c5002e110c0f487f30582209c1c3838b003e029400380130836000c00e876f08861fcc1c385d30b22172c379800f0022043c00080238f6e01ec063803b0999007e00085630002000c003854f06520f7c231842f0362058200ec02b006d006e03d81108027000c00b801f00060044000818b002e004c000801106e2003430440139252006a008c0070046106c008868d0bfa009400184c5002e000400481a90a1e1ae435b853509a6009c0ff82070c3204540f6866d047a09442ed85e50bc2157c37987190a4a168c40e88270062133402a804d0096074415a82610f8e00cc016801d0d2e027c01483430d5e01dc00983a9005e03dc05c401d803a0cdc09f87ae805b000c00081d1056a09840c987c700aa207411e84d3005a)) (q (ReplayFast.packedGroup 2 0x174c37985910282005429a87f3001e0e1c0114009800e002c20d8011000a00d408780030002002435c801d0a6a1fcc1c3845500190026003800b083600440028035021e000c35c817f070e00243f9850f0a69003601a87b7007d002e002864b006a0004008800c800b008400880010f6e043c00581ff0056) (q (ReplayFast.packedGroup 1 0x41ba800280030004003800586da000e0008005006a002c0018207000f069c30c40038012001c005841b0022001401a810f0002000c35c876f0b96) (ReplayFast.packedGroup 0 0x5006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287684 : (runProg 6 (evenMask 217) (s2287684,get4 s2287684 0) p2287684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h60 h64 h66 h90 h91 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2287684 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1411,(R (R Z2646 u113 113) u123 123),(R Z3927 u114 114)⟩,⟨(R u91 Z525 91),Z1589,Z2855,Z4071⟩,⟨Z791,(R u37 Z1880 37),(R (R Z3259 u123 123) u125 125),Z791⟩,⟨Z1114,(R u101 Z2304 101),Z3668,Z1114⟩⟩,⟨⟨(R u66 Z181 66),Z1469,Z2680,Z3955⟩,⟨Z609,(R Z1630 u64 64),Z2888,(R Z4115 u106 106)⟩,⟨Z877,(R u101 Z1940 101),Z3328,Z877⟩,⟨(R u71 Z1165 71),(R (R Z2380 u106 106) u126 126),Z3776,(R u71 Z1165 71)⟩⟩,⟨⟨Z293,Z1515,Z2762,Z3980⟩,⟨Z699,(R u37 (R u1 Z1666 1) 37),(R u57 Z2927 57),Z4142⟩,⟨Z992,Z2054,Z3501,Z992⟩,⟨Z1200,Z2435,Z3829,Z1200⟩⟩,⟨⟨(R u7 Z342 7),Z1553,Z2806,Z4009⟩,⟨(R u71 Z749 71),(R (R Z1817 u67 67) u97 97),Z3178,(R u71 Z749 71)⟩,⟨(R Z1044 u5 5),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3596,(R Z1044 u5 5)⟩,⟨Z1226,(R u57 Z2497 57),Z3876,Z1226⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u91 (R u90 Z1421 90) 91),Z2650,Z3940⟩,⟨(R (R Z541 u67 67) u73 73),Z1594,Z2860,(R Z4077 u126 126)⟩,⟨Z797,(R u101 Z1901 101),Z3298,Z797⟩,⟨Z1125,Z2332,Z3691,Z1125⟩⟩,⟨⟨Z185,(R (R Z1495 u89 89) u125 125),(R (R Z2699 u114 114) u124 124),Z3960⟩,⟨Z635,Z1634,Z2906,Z4124⟩,⟨(R u90 (R u66 Z907 66) 90),(R u37 (R u7 Z1973 7) 37),Z3372,(R u90 (R u66 Z907 66) 90)⟩,⟨(R u71 Z1172 71),Z2401,Z3784,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1525 u26 26),Z2767,Z3988⟩,⟨(R u7 Z707 7),Z1724,(R u60 (R u57 Z3002 57) 60),Z4148⟩,⟨Z1000,Z2060,Z3512,Z1000⟩,⟨Z1210,Z2450,Z3854,Z1210⟩⟩,⟨⟨(R u71 Z365 71),Z1562,Z2815,Z4050⟩,⟨Z764,(R u44 Z1829 44),(R Z3183 u58 58),Z764⟩,⟨Z1058,(R u60 (R u44 Z2231 44) 60),Z3613,Z1058⟩,⟨(R u57 Z1253 57),(R Z2565 u58 58),Z3881,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u91 Z1426 91),(R u60 Z2655 60),Z3946⟩,⟨Z593,Z1606,Z2866,(R Z4091 u114 114)⟩,⟨Z801,(R u37 Z1909 37),(R (R Z3311 u124 124) u126 126),Z801⟩,⟨Z1129,Z2345,Z3733,Z1129⟩⟩,⟨⟨Z261,Z1500,(R u101 Z2729 101),Z3966⟩,⟨Z664,Z1642,Z2910,(R Z4133 u106 106)⟩,⟨(R u91 Z948 91),(R u101 (R u71 Z1999 71) 101),Z3385,(R u91 Z948 91)⟩,⟨Z1189,Z2414,Z3805,Z1189⟩⟩,⟨⟨(R u71 Z331 71),(R u90 Z1531 90),Z2772,Z3994⟩,⟨(R u71 Z733 71),(R Z1735 u2 2),(R (R u60 (R Z3074 u58 58) 60) u64 64),Z4158⟩,⟨Z1017,(R u44 Z2128 44),Z3524,Z1017⟩,⟨Z1217,(R Z2482 u108 108),Z3861,Z1217⟩⟩,⟨⟨(R u71 Z369 71),(R Z1579 u27 27),Z2832,(R Z4059 u114 114)⟩,⟨Z775,(R Z1865 u108 108),(R Z3232 u64 64),Z775⟩,⟨Z1087,(R u60 (R u44 Z2239 44) 60),Z3617,Z1087⟩,⟨(R u90 (R Z1335 u89 89) 90),Z2616,Z3886,(R u90 (R Z1335 u89 89) 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u90 Z1434 90),(R u60 Z2661 60),(R Z3951 u106 106)⟩,⟨(R Z598 u108 108),Z1612,(R Z2884 u64 64),Z4106⟩,⟨(R u1 Z814 1),(R u101 Z1934 101),Z3319,(R u1 Z814 1)⟩,⟨(R u7 Z1148 7),Z2351,Z3754,(R u7 Z1148 7)⟩⟩,⟨⟨(R u66 Z286 66),Z1508,Z2754,(R Z3974 u114 114)⟩,⟨Z678,Z1655,(R u57 Z2923 57),(R (R Z4138 u106 106) u126 126)⟩,⟨Z970,Z2033,Z3443,Z970⟩,⟨Z1195,Z2427,Z3825,Z1195⟩⟩,⟨⟨(R u7 Z338 7),(R u90 Z1538 90),Z2783,Z4002⟩,⟨(R u71 Z742 71),Z1787,(R u57 Z3112 57),(R u71 Z742 71)⟩,⟨Z1022,Z2214,Z3531,Z1022⟩,⟨Z1222,(R Z2486 u108 108),Z3868,Z1222⟩⟩,⟨⟨(R u66 Z477 66),(R u91 Z1584 91),Z2839,Z4067⟩,⟨Z785,(R Z1869 u108 108),(R Z3236 u64 64),Z785⟩,⟨Z1102,Z2276,Z3645,Z1102⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z2641 u113 113) u123 123),Z3901,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u60 Z1412 60),Z2647,Z3931⟩,⟨Z526,(R u91 Z1590 91),Z2856,(R Z4073 u114 114)⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),(R (R Z3260 u123 123) u125 125),Z794⟩,⟨Z1122,(R u101 Z2311 101),Z3670,Z1122⟩⟩,⟨⟨(R u66 Z182 66),Z1470,Z2683,Z3956⟩,⟨(R Z621 u5 5),(R Z1631 u64 64),Z2895,Z4116⟩,⟨(R u90 Z901 90),Z1957,Z3335,(R u90 Z901 90)⟩,⟨(R u71 Z1167 71),Z2382,Z3778,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1516,Z2764,Z3983⟩,⟨Z701,(R u37 (R u1 Z1672 1) 37),(R (R u57 Z2929 57) u58 58),Z4143⟩,⟨Z993,Z2055,Z3506,Z993⟩,⟨Z1202,(R u44 Z2436 44),Z3830,Z1202⟩⟩,⟨⟨(R u71 Z362 71),Z1555,Z2808,(R Z4011 u114 114)⟩,⟨(R u71 Z751 71),Z1818,(R (R Z3179 u58 58) u64 64),(R u71 Z751 71)⟩,⟨(R Z1046 u5 5),(R (R Z2221 u108 108) u123 123),Z3602,(R Z1046 u5 5)⟩,⟨Z1227,(R u57 Z2499 57),Z3877,Z1227⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u91 (R u90 Z1422 90) 91),Z2651,Z3941⟩,⟨Z546,Z1595,Z2862,Z4079⟩,⟨Z798,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3299,Z798⟩,⟨Z1126,Z2335,Z3696,Z1126⟩⟩,⟨⟨Z186,(R (R Z1496 u89 89) u125 125),(R u37 Z2703 37),Z3961⟩,⟨(R (R Z647 u69 69) u73 73),Z1635,Z2907,(R Z4128 u126 126)⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),Z3380,Z917⟩,⟨(R u71 Z1175 71),Z2404,Z3786,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1527 90),Z2768,(R Z3990 u106 106)⟩,⟨(R u7 Z713 7),Z1726,(R u57 Z3010 57),(R Z4153 u114 114)⟩,⟨Z1002,(R u57 Z2070 57),Z3515,Z1002⟩,⟨Z1212,Z2463,Z3858,Z1212⟩⟩,⟨⟨(R u71 Z366 71),Z1563,Z2817,Z4053⟩,⟨Z770,Z1831,(R (R Z3184 u58 58) u64 64),Z770⟩,⟨(R (R Z1072 u69 69) u81 81),(R u60 (R u44 Z2233 44) 60),Z3614,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u57 Z1254 57),(R Z2567 u58 58),Z3882,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u91 Z1428 91),(R u60 Z2656 60),Z3948⟩,⟨(R Z595 u108 108),Z1607,Z2872,(R Z4099 u126 126)⟩,⟨Z802,(R u37 Z1912 37),(R (R Z3312 u124 124) u126 126),Z802⟩,⟨(R u7 Z1139 7),Z2346,Z3742,(R u7 Z1139 7)⟩⟩,⟨⟨Z267,Z1502,(R u101 Z2742 101),Z3968⟩,⟨Z668,Z1647,Z2911,(R (R Z4134 u106 106) u114 114)⟩,⟨(R u91 Z952 91),(R u101 (R u71 Z2000 71) 101),Z3386,(R u91 Z952 91)⟩,⟨Z1191,Z2415,Z3816,Z1191⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u90 Z1532 90),Z2773,Z3995⟩,⟨(R u71 Z736 71),(R u66 Z1751 66),(R u57 Z3106 57),(R Z4160 u126 126)⟩,⟨Z1018,(R u44 Z2132 44),Z3525,Z1018⟩,⟨Z1219,(R Z2483 u108 108),Z3862,Z1219⟩⟩,⟨⟨(R u71 Z370 71),(R u91 Z1580 91),Z2833,Z4061⟩,⟨Z777,(R Z1866 u108 108),(R Z3233 u64 64),Z777⟩,⟨Z1094,(R u60 (R u44 Z2240 44) 60),Z3619,Z1094⟩,⟨(R u91 Z1384 91),Z2618,Z3895,(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z1437,(R u60 Z2662 60),Z3952⟩,⟨Z599,Z1617,(R Z2885 u64 64),(R Z4108 u114 114)⟩,⟨Z864,(R u101 Z1936 101),Z3321,Z864⟩,⟨(R u7 Z1149 7),Z2359,Z3756,(R u7 Z1149 7)⟩⟩,⟨⟨Z287,Z1509,Z2755,Z3975⟩,⟨Z685,Z1656,(R u57 Z2924 57),(R Z4139 u106 106)⟩,⟨Z971,Z2048,Z3458,Z971⟩,⟨Z1196,Z2430,Z3826,Z1196⟩⟩,⟨⟨(R u7 Z339 7),Z1540,Z2795,Z4005⟩,⟨(R u71 Z745 71),Z1799,(R u57 Z3116 57),(R u71 Z745 71)⟩,⟨Z1023,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3534,Z1023⟩,⟨Z1223,(R Z2487 u108 108),Z3873,Z1223⟩⟩,⟨⟨(R u90 Z478 90),(R u91 Z1585 91),Z2841,Z4068⟩,⟨Z787,(R Z1870 u108 108),Z3247,Z787⟩,⟨Z1109,(R u37 Z2278 37),Z3663,Z1109⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z2642 u113 113) u123 123),Z3915,(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u60 Z1413 60),Z2648,(R Z3935 u126 126)⟩,⟨(R u91 Z529 91),(R u91 Z1591 91),Z2858,Z4074⟩,⟨Z795,(R u101 Z1891 101),(R Z3262 u123 123),Z795⟩,⟨Z1123,(R u101 Z2317 101),Z3689,Z1123⟩⟩,⟨⟨(R u66 Z183 66),Z1471,Z2692,(R Z3958 u126 126)⟩,⟨(R Z625 u5 5),(R Z1632 u64 64),Z2896,Z4117⟩,⟨(R u66 Z902 66),(R u37 (R u7 Z1962 7) 37),Z3339,(R u66 Z902 66)⟩,⟨(R u71 Z1169 71),Z2394,Z3780,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z315 7),Z1520,Z2765,Z3984⟩,⟨Z703,(R u37 (R u1 Z1678 1) 37),(R u60 (R u57 Z3000 57) 60),(R Z4145 u126 126)⟩,⟨Z995,Z2056,Z3509,Z995⟩,⟨Z1205,(R u44 Z2440 44),Z3835,Z1205⟩⟩,⟨⟨(R u71 Z363 71),Z1556,Z2810,Z4013⟩,⟨Z758,Z1819,(R (R Z3180 u58 58) u64 64),Z758⟩,⟨(R Z1049 u5 5),(R u60 (R u44 Z2226 44) 60),Z3604,(R Z1049 u5 5)⟩,⟨Z1228,(R Z2562 u58 58),Z3879,Z1228⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u91 (R u90 Z1423 90) 91),(R u60 Z2652 60),Z3944⟩,⟨(R u44 Z564 44),(R u91 Z1597 91),Z2863,(R Z4085 u106 106)⟩,⟨Z799,(R u37 Z1906 37),Z3300,Z799⟩,⟨Z1127,Z2339,Z3708,Z1127⟩⟩,⟨⟨Z187,(R (R Z1498 u89 89) u125 125),(R u37 Z2710 37),Z3964⟩,⟨(R (R Z651 u69 69) u73 73),Z1636,Z2908,Z4130⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1988 71) 101),Z3382,(R Z938 u27 27)⟩,⟨Z1182,Z2409,Z3787,Z1182⟩⟩,⟨⟨(R u71 Z321 71),Z1528,Z2770,Z3991⟩,⟨(R u7 Z714 7),Z1729,(R u60 (R u44 Z3062 44) 60),(R Z4154 u114 114)⟩,⟨Z1006,(R u57 Z2074 57),Z3519,Z1006⟩,⟨Z1213,Z2464,Z3859,Z1213⟩⟩,⟨⟨(R u71 Z367 71),Z1568,Z2824,(R Z4056 u106 106)⟩,⟨Z772,(R u44 Z1836 44),Z3211,Z772⟩,⟨(R (R Z1075 u69 69) u81 81),(R u60 (R u44 Z2235 44) 60),Z3615,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z2594,Z3883,(R u122 (R u90 Z1330 90) 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u90 Z1431 90),(R u60 Z2658 60),Z3949⟩,⟨(R Z596 u108 108),Z1608,(R Z2880 u64 64),Z4103⟩,⟨Z803,(R u37 Z1913 37),(R (R Z3313 u124 124) u126 126),Z803⟩,⟨(R u7 Z1145 7),Z2348,Z3746,(R u7 Z1145 7)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1503,(R (R Z2748 u113 113) u125 125),(R Z3971 u106 106)⟩,⟨Z673,Z1653,(R u57 Z2919 57),(R Z4135 u106 106)⟩,⟨(R u91 Z961 91),Z2011,Z3390,(R u91 Z961 91)⟩,⟨Z1193,Z2418,Z3820,Z1193⟩⟩,⟨⟨Z334,Z1534,Z2776,(R Z3997 u126 126)⟩,⟨(R u71 Z739 71),Z1765,(R u57 Z3110 57),Z4161⟩,⟨Z1020,(R Z2142 u58 58),Z3528,Z1020⟩,⟨Z1220,(R Z2484 u108 108),Z3864,Z1220⟩⟩,⟨⟨Z386,Z1581,Z2834,(R Z4063 u126 126)⟩,⟨Z780,Z1867,(R Z3234 u64 64),Z780⟩,⟨Z1098,(R u60 (R u44 Z2242 44) 60),Z3620,Z1098⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2619,Z3897,(R u91 (R Z1388 u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z1447,(R u60 Z2665 60),Z3953⟩,⟨Z602,(R Z1628 u64 64),Z2886,(R Z4112 u126 126)⟩,⟨Z868,(R u101 Z1937 101),Z3322,Z868⟩,⟨(R u71 Z1161 71),Z2370,Z3757,(R u71 Z1161 71)⟩⟩,⟨⟨Z289,Z1510,Z2758,Z3976⟩,⟨Z687,Z1657,(R u57 Z2925 57),Z4140⟩,⟨Z972,Z2051,Z3469,Z972⟩,⟨Z1197,Z2432,Z3827,Z1197⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1543 90),(R (R Z2800 u114 114) u126 126),Z4006⟩,⟨(R u71 Z746 71),(R (R Z1813 u67 67) u97 97),(R u57 Z3117 57),(R u71 Z746 71)⟩,⟨Z1025,(R (R Z2218 u105 105) u108 108),Z3545,Z1025⟩,⟨Z1224,(R u57 Z2490 57),Z3874,Z1224⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),(R u91 Z1586 91),Z2843,Z4069⟩,⟨Z788,(R u37 Z1873 37),Z3257,Z788⟩,⟨Z1110,(R u37 Z2294 37),Z3665,Z1110⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2643 u113 113),(R Z3921 u106 106),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u60 Z1414 60),(R u60 Z2649 60),Z3939⟩,⟨(R u91 Z538 91),(R u91 Z1592 91),Z2859,Z4075⟩,⟨Z796,(R u101 Z1892 101),(R (R Z3263 u123 123) u125 125),Z796⟩,⟨Z1124,Z2329,Z3690,Z1124⟩⟩,⟨⟨Z184,Z1487,(R (R Z2694 u114 114) u124 124),Z3959⟩,⟨Z628,Z1633,Z2898,(R Z4120 u114 114)⟩,⟨(R u90 (R u66 Z904 66) 90),(R u37 (R u7 Z1971 7) 37),Z3353,(R u90 (R u66 Z904 66) 90)⟩,⟨(R u71 Z1171 71),Z2398,Z3783,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1521 u26 26),Z2766,Z3987⟩,⟨Z704,Z1712,(R u60 (R u57 Z3001 57) 60),Z4146⟩,⟨Z996,Z2057,Z3510,Z996⟩,⟨Z1209,(R u44 Z2448 44),Z3837,Z1209⟩⟩,⟨⟨(R u71 Z364 71),Z1557,Z2811,(R Z4015 u126 126)⟩,⟨Z761,(R u44 Z1820 44),(R (R Z3181 u58 58) u64 64),Z761⟩,⟨Z1051,(R u60 (R u44 Z2229 44) 60),Z3610,Z1051⟩,⟨Z1231,(R Z2563 u58 58),Z3880,Z1231⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u91 Z1425 91),Z2654,Z3945⟩,⟨Z577,(R u91 Z1598 91),Z2865,Z4087⟩,⟨Z800,(R u37 Z1907 37),Z3310,Z800⟩,⟨Z1128,Z2341,Z3710,Z1128⟩⟩,⟨⟨Z247,(R (R Z1499 u89 89) u125 125),Z2722,Z3965⟩,⟨Z652,Z1641,Z2909,(R Z4132 u106 106)⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1997 71) 101),Z3384,(R Z943 u27 27)⟩,⟨Z1187,Z2411,Z3801,Z1187⟩⟩,⟨⟨(R u71 Z330 71),Z1529,Z2771,(R Z3993 u114 114)⟩,⟨(R u7 Z720 7),(R Z1734 u2 2),(R u60 (R u44 Z3072 44) 60),(R (R Z4156 u114 114) u126 126)⟩,⟨Z1016,(R u44 Z2119 44),Z3522,Z1016⟩,⟨Z1215,Z2465,Z3860,Z1215⟩⟩,⟨⟨(R u71 Z368 71),Z1569,Z2829,Z4057⟩,⟨Z774,Z1850,Z3231,Z774⟩,⟨Z1076,(R u60 (R u44 Z2237 44) 60),Z3616,Z1076⟩,⟨(R u90 Z1331 90),Z2615,Z3884,(R u90 Z1331 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u90 Z1432 90),Z2660,Z3950⟩,⟨(R Z597 u108 108),Z1611,(R Z2881 u64 64),(R Z4105 u106 106)⟩,⟨Z804,(R u101 Z1933 101),(R (R Z3316 u124 124) u126 126),Z804⟩,⟨(R u7 Z1146 7),Z2349,Z3752,(R u7 Z1146 7)⟩⟩,⟨⟨(R u66 Z285 66),Z1504,Z2753,Z3972⟩,⟨Z675,Z1654,(R u57 Z2920 57),(R Z4136 u106 106)⟩,⟨(R (R Z966 u67 67) u81 81),Z2023,Z3441,(R (R Z966 u67 67) u81 81)⟩,⟨Z1194,Z2420,Z3823,Z1194⟩⟩,⟨⟨(R u7 Z335 7),(R u90 Z1537 90),Z2777,Z4001⟩,⟨(R u71 Z740 71),Z1773,(R u57 Z3111 57),(R Z4163 u126 126)⟩,⟨Z1021,Z2170,Z3530,Z1021⟩,⟨Z1221,Z2485,Z3866,Z1221⟩⟩,⟨⟨Z440,Z1582,Z2837,Z4065⟩,⟨Z783,(R Z1868 u108 108),(R Z3235 u64 64),Z783⟩,⟨Z1099,(R u60 (R u44 Z2243 44) 60),Z3635,Z1099⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2627,Z3899,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z1468,Z2679,(R Z3954 u114 114)⟩,⟨Z605,(R Z1629 u64 64),Z2887,(R Z4114 u106 106)⟩,⟨Z871,(R u101 Z1939 101),Z3324,Z871⟩,⟨(R u71 Z1163 71),(R (R Z2376 u106 106) u126 126),Z3775,(R u71 Z1163 71)⟩⟩,⟨⟨(R u66 Z290 66),Z1514,Z2760,(R Z3978 u126 126)⟩,⟨Z698,Z1658,(R u57 Z2926 57),(R Z4141 u114 114)⟩,⟨Z981,Z2053,Z3472,Z981⟩,⟨Z1199,Z2434,Z3828,Z1199⟩⟩,⟨⟨(R u7 Z341 7),(R Z1550 u126 126),(R (R Z2804 u114 114) u126 126),(R Z4008 u106 106)⟩,⟨(R u71 Z748 71),(R (R Z1814 u67 67) u97 97),(R u57 Z3118 57),(R u71 Z748 71)⟩,⟨Z1028,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3589,Z1028⟩,⟨Z1225,(R u57 Z2493 57),Z3875,Z1225⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z1588,Z2850,(R Z4070 u106 106)⟩,⟨Z790,(R u37 Z1879 37),(R (R Z3258 u123 123) u125 125),Z790⟩,⟨Z1112,Z2299,Z3666,Z1112⟩,⟨Z1394,(R (R Z2644 u113 113) u123 123),Z3923,Z1394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287684 ok2287684)
