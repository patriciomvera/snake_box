import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2471449 : Store4 := (node (node (node (node (node (lf 286725) (lf 102816082665643) (lf 1810581) (lf 3375401)) (node (lf 3288473609) (lf 1482805) (lf 6778806307) (lf 3244399)) (node (lf 50031738724379) (lf 1548349) (lf 15906726061) (lf 100067638165556)) (node (lf 29140078370853) (lf 55530236715013) (lf 8389615675) (lf 29140078370853))) (node (node (lf 13221601413) (lf 103915460059301) (lf 6510288969) (lf 3522871)) (node (lf 1220629) (lf 34638307581975) (lf 1892455) (lf 3539321)) (node (lf 8117414155484147122316) (lf 68723570810909) (lf 13503584176538449985582) (lf 138550948364346)) (node (lf 99517413531813) (lf 1646665) (lf 17114710206) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 12819243183) (lf 15101304989) (lf 3375433)) (node (lf 1237015) (lf 3825655861) (lf 7047274537) (lf 16912539772)) (node (lf 1318945) (lf 1564735) (lf 130857723297968) (lf 16912449615)) (node (lf 56627600613411) (lf 15705161932) (lf 3350935) (lf 56627600613411))) (node (node (lf 7379454313395251101828) (lf 11879702701) (lf 139652943691934) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 101717107875993) (lf 1925227) (lf 100066832859176)) (node (lf 1008894837821505680) (lf 140200551833775) (lf 958517) (lf 1008894837821505680)) (node (lf 127005875364007) (lf 1695943) (lf 3326223) (lf 127005875364007)))) (node (node (node (lf 1335431) (lf 837765199746654370) (lf 52232641372183) (lf 3522857)) (node (lf 10805715085) (lf 93091568025198314593337364) (lf 59930162520101) (lf 3482023)) (node (lf 1286173) (lf 68723839311931) (lf 16980484325) (lf 13893009460)) (node (lf 29140078338053) (lf 125907840344261) (lf 8389615725) (lf 29140078338053))) (node (node (lf 73735) (lf 130303739076749) (lf 15101272265) (lf 3277119)) (node (lf 15944596496389) (lf 93696104703966975552176150) (lf 108203214782563847118569510) (lf 3416479)) (node (lf 6375596055) (lf 139100906021045) (lf 17114718439) (lf 1695808)) (node (lf 125906229469349) (lf 99135754527527676485877768) (lf 8523849825) (lf 125906229469349))) (node (node (lf 79790579942186610048679940) (lf 16040583343) (lf 16980353181) (lf 3490121)) (node (lf 47830836387863) (lf 3825655849) (lf 57731139051561) (lf 10201071640)) (node (lf 35736342732825) (lf 35738356211759) (lf 974965) (lf 15301640278)) (node (lf 56628003266595) (lf 15906513101) (lf 3522821) (lf 56628003266595))) (node (node (lf 95118293082253) (lf 11879686289) (lf 123710025212113) (lf 3391845)) (node (lf 88520954929301) (lf 34638576050203) (lf 8255299691) (lf 11274993704)) (node (lf 87650737709102135901454371) (lf 1144019320927797406) (lf 1040503) (lf 87650737709102135901454371)) (node (lf 89464347826477860678582308) (lf 53331750395977) (lf 3408153) (lf 89464347826477860678582308)))) (node (node (node (lf 2483101701) (lf 59926672416805) (lf 103367511432038939215052822) (lf 3391797)) (node (lf 14026940553) (lf 101716973625493) (lf 107598678058756990325784612) (lf 3539315)) (node (lf 121506840682651) (lf 35738221977645) (lf 16980484269) (lf 139650057355316)) (node (lf 88255274378863047984037892) (lf 13758931077) (lf 16980476092) (lf 88255274378863047984037892))) (node (node (lf 1122439) (lf 3288719399) (lf 6376087579) (lf 3522881)) (node (lf 10537345173) (lf 104465954168998) (lf 1071984270166769830) (lf 11275395112)) (node (lf 12819112095) (lf 103915996946589) (lf 140203773485231) (lf 15435874368)) (node (lf 125905692565637) (lf 8560262142083443769540) (lf 1024097) (lf 125905692565637))) (node (node (lf 92918464454789) (lf 35737416622125) (lf 69825498701915) (lf 3178833)) (node (lf 84023517438318590189256710) (lf 3825639465) (lf 15638257865) (lf 94568469331996)) (node (lf 53330676293657) (lf 34638576148511) (lf 974947) (lf 126458870415456)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 3227913) (lf 88859811084653856798556166))) (node (node (lf 918828892453732493) (lf 3959857203) (lf 123709890896033) (lf 3539301)) (node (lf 6789122479188201341064) (lf 94905178124558541550600218) (lf 16040943787) (lf 98967589650476)) (node (lf 93469629776035) (lf 4362575929) (lf 8523800679) (lf 93469629776035)) (node (lf 101716705222821) (lf 14027432081) (lf 3522845) (lf 101716705222821)))) (node (node (node (lf 78582687194285503361908741) (lf 90673421238059478307651596) (lf 53332287348761) (lf 3359031)) (node (lf 7674638256168252833928) (lf 101167217803412) (lf 1062977070777794724) (lf 3424633)) (node (lf 121506572181645) (lf 68723839311917) (lf 130307497500845) (lf 12482773050)) (node (lf 125905424130211) (lf 56630687899719) (lf 139104060407996) (lf 125905424130211))) (node (node (lf 1122313) (lf 7449468967) (lf 53332555702301) (lf 3293509)) (node (lf 10537312389) (lf 1515577) (lf 7047274597) (lf 1105984)) (node (lf 14966579355) (lf 851282596235411612) (lf 15906709713) (lf 16912449603)) (node (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 3195139) (lf 8412526040113556504708))) (node (node (lf 110511187435657) (lf 35737416605713) (lf 52232909938719) (lf 3473751)) (node (lf 1253401) (lf 4362543129) (lf 15638241449) (lf 10469687324)) (node (lf 123705863938201) (lf 105015911309471) (lf 811059) (lf 138553901154406)) (node (lf 127004935774371) (lf 647239) (lf 3211535) (lf 127004935774371))) (node (node (lf 1433745) (lf 3691405347) (lf 1013431976446263456) (lf 3506535)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 68726792429613) (lf 13892943916)) (node (lf 55528088969251) (lf 581699) (lf 7986667575) (lf 55528088969251)) (node (lf 8560118009301034123400) (lf 15101206673) (lf 3211559) (lf 8560118009301034123400))))) (node (node (node (node (lf 9518817198302440767492) (lf 102815948431523) (lf 1613973) (lf 3408169)) (node (lf 5435957257) (lf 33538661720085) (lf 7181492323) (lf 3285391)) (node (lf 102815008792731) (lf 35738222026805) (lf 139104127639781) (lf 102266661453876)) (node (lf 24741763391493) (lf 11953832472922519257092) (lf 8255266875) (lf 24741763391493))) (node (node (lf 11074183301) (lf 130303739125925) (lf 53332287234073) (lf 3359035)) (node (lf 15944596496403) (lf 93694038668630720082395158) (lf 108203214782563847118798918) (lf 3187075)) (node (lf 8117414157133615890572) (lf 68723570745373) (lf 16040943847) (lf 548928)) (node (lf 95119098552453) (lf 40136939708425) (lf 17114579134) (lf 95119098552453))) (node (node (lf 40133852274697) (lf 11745452199) (lf 139103322218653) (lf 3408201)) (node (lf 30238247673875) (lf 35737953558569) (lf 57731273269289) (lf 92369177608216)) (node (lf 18144022470681) (lf 35738356244535) (lf 130857723101360) (lf 16913129596)) (node (lf 30239724216359) (lf 5436448837) (lf 3416479) (lf 30239724216359))) (node (node (lf 24740957921293) (lf 11879702697) (lf 1843297) (lf 3490145)) (node (lf 84628054252196339615170568) (lf 101716973658265) (lf 7449976939) (lf 11274813480)) (node (lf 1335331) (lf 140200551833759) (lf 8389566565) (lf 1335331)) (node (lf 6715398561535624495238) (lf 1827023) (lf 3522835) (lf 6715398561535624495238)))) (node (node (node (lf 10872733828) (lf 1053937981860438178) (lf 12618104422856315822150) (lf 3522861)) (node (lf 14026940557) (lf 93091568007182266614972436) (lf 107598678076773038304280644) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 33539064504365) (lf 15906676941) (lf 12080300084)) (node (lf 55528894341157) (lf 15369576645) (lf 8389500989) (lf 55528894341157))) (node (node (lf 188423) (lf 6936768500368374268044) (lf 15101272217) (lf 3350935)) (node (lf 29139004497941) (lf 93696104730989123407757334) (lf 131407143297191) (lf 3441021)) (node (lf 6375858207) (lf 103916399599773) (lf 17114718383) (lf 704576)) (node (lf 125905424130181) (lf 99135754527527676485861384) (lf 8523849793) (lf 125905424130181))) (node (node (lf 79791760533807327459983364) (lf 8781505959783715651750) (lf 139103053652125) (lf 3539273)) (node (lf 47832447000599) (lf 3825655833) (lf 7047028777) (lf 109961363914776)) (node (lf 53328528777241) (lf 35738356211743) (lf 1007733) (lf 15435874390)) (node (lf 56628540137507) (lf 14832738501) (lf 3547567) (lf 56628540137507))) (node (node (lf 95118293049477) (lf 11879653521) (lf 123710025212065) (lf 3424613)) (node (lf 84122774184073) (lf 94902964506261946789871642) (lf 7449960491) (lf 123156577386536)) (node (lf 11208532131) (lf 35738356162593) (lf 974951) (lf 11208532131)) (node (lf 89464347826474012186542088) (lf 53331750363153) (lf 3424537) (lf 89464347826474012186542088)))) (node (node (node (lf 2483200005) (lf 59926672416781) (lf 1777753) (lf 3424565)) (node (lf 11879587985) (lf 103915996881045) (lf 107598678076773038304034852) (lf 3252619)) (node (lf 103914386186389) (lf 35738221977629) (lf 15906480301) (lf 12214337590)) (node (lf 88255274414894044026257412) (lf 15369543813) (lf 16980345020) (lf 88255274414894044026257412))) (node (node (lf 1237127) (lf 4228259887) (lf 1810525) (lf 3547567)) (node (lf 99516071190661) (lf 104465954168982) (lf 127558852591782) (lf 11543830572)) (node (lf 14966595743) (lf 139100905971885) (lf 16040960233) (lf 16912449600)) (node (lf 125906229436549) (lf 7969930299079227113608) (lf 1024065) (lf 125906229436549))) (node (node (lf 92919001325701) (lf 35737416622121) (lf 53332690034719) (lf 3211601)) (node (lf 100615985504407) (lf 3825639449) (lf 15638257833) (lf 98966515908636)) (node (lf 87046201075363972919820304) (lf 69823216705591) (lf 974899) (lf 138553498501216)) (node (lf 88859811120685952352403462) (lf 14832738445) (lf 3293449) (lf 88859811120685952352403462))) (node (node (lf 918828892453707908) (lf 3557187619) (lf 1013431976714764496) (lf 3359079)) (node (lf 7969714099905612644488) (lf 105016045559979) (lf 130857723322538) (lf 102266124582956)) (node (lf 1351717) (lf 4362543153) (lf 8523800631) (lf 1351717)) (node (lf 97318121808009) (lf 15101206729) (lf 3178785) (lf 97318121808009)))) (node (node (node (lf 10000343173) (lf 90673421238059478307602444) (lf 5973401673) (lf 3408183)) (node (lf 1543675923) (lf 103366241058964) (lf 127558718357668) (lf 3449251)) (node (lf 121508719730837) (lf 68723839311901) (lf 139104127393965) (lf 12482953274)) (node (lf 99517413499043) (lf 98530627489893313900199942) (lf 2089087) (lf 99517413499043))) (node (node (lf 22541666164741) (lf 7449600047) (lf 68725718491165) (lf 3342661)) (node (lf 12147990677) (lf 35737953558581) (lf 57731273498697) (lf 13422362631)) (node (lf 12819095703) (lf 1135011022429913260) (lf 15906709681) (lf 13422477384)) (node (lf 8412526040113757855876) (lf 8560262142083443753096) (lf 3227907) (lf 8412526040113757855876))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 105785658228184424664121374) (lf 3490135)) (node (lf 18143619768341) (lf 3825541145) (lf 128108474212521) (lf 138548935098396)) (node (lf 123705863938193) (lf 140200551866551) (lf 13651140118578578866226) (lf 139654889193596)) (node (lf 100617059377319) (lf 778319) (lf 3244303) (lf 100617059377319))) (node (node (lf 1433759) (lf 3691405331) (lf 1013430876934635680) (lf 3539303)) (node (lf 7969822190145161560200) (lf 855787295844155546) (lf 59930162339885) (lf 11543429164)) (node (lf 29140078338083) (lf 811075) (lf 13872483031964266987576) (lf 29140078338083)) (node (lf 8560118009301034107016) (lf 8265082710607389065360) (lf 3227943) (lf 8560118009301034107016))))) (node (node (node (node (lf 1106053) (lf 129205167038635) (lf 120960776175764) (lf 3424553)) (node (lf 3288604689) (lf 93089501971846011145191444) (lf 6913024035) (lf 3309935)) (node (lf 10604478619) (lf 35738222026797) (lf 130307900350637) (lf 12080119860)) (node (lf 55528357437477) (lf 11953940561512599404548) (lf 8255135803) (lf 55528357437477))) (node (node (lf 13221798021) (lf 103915728511141) (lf 6510288921) (lf 3506491)) (node (lf 29138736029715) (lf 93696104730989123407855654) (lf 108203214782563847118798886) (lf 3219847)) (node (lf 4228128799) (lf 103916399665325) (lf 17114718443) (lf 13422362688)) (node (lf 125905692598437) (lf 99135754527527676485877828) (lf 140203706269886) (lf 125905692598437))) (node (node (lf 40134926016521) (lf 12819226795) (lf 16980353229) (lf 3424585)) (node (lf 47830433718291) (lf 4362543159) (lf 7047258185) (lf 98966247473176)) (node (lf 35736342749209) (lf 35738356244527) (lf 130857454665904) (lf 17047347326)) (node (lf 56628003282983) (lf 6241755205) (lf 3449251) (lf 56628003282983))) (node (node (lf 24740957888517) (lf 97318390276241) (lf 106389051217826615441096736) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 101717040758936) (lf 7315742763) (lf 109962437656616)) (node (lf 2617548835) (lf 860289795624386718) (lf 8389566517) (lf 2617548835)) (node (lf 8486285992611741450374) (lf 1958095) (lf 3211543) (lf 8486285992611741450374)))) (node (node (node (lf 872488965) (lf 1053944579064430763) (lf 12618104422856315822102) (lf 3309873)) (node (lf 10805715081) (lf 93091568025196665124454420) (lf 107598678076773038304280612) (lf 3391859)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 15906676909) (lf 125356405981236)) (node (lf 55528357404677) (lf 13490495621) (lf 114852565098911132447113276) (lf 55528357404677))) (node (node (lf 319495) (lf 8707709976289488486540) (lf 14564270233) (lf 3375425)) (node (lf 29138736029701) (lf 105015777091751) (lf 130857454854342) (lf 3473789)) (node (lf 10805829787) (lf 139100906021037) (lf 140203773485287) (lf 15033172032)) (node (lf 99517413499013) (lf 128106595147973) (lf 1040481) (lf 99517413499013))) (node (node (lf 79791760605864921497911300) (lf 1450033) (lf 1826911) (lf 3195211)) (node (lf 47832446984211) (lf 35737953542169) (lf 15638257893) (lf 10201251864)) (node (lf 35736342700049) (lf 69823350956087) (lf 958563) (lf 16912449622)) (node (lf 56628540203047) (lf 15906480325) (lf 3383707) (lf 56628540203047))) (node (node (lf 112711552966797) (lf 797232803100295312) (lf 123710025179345) (lf 3457381)) (node (lf 88520954929289) (lf 94905178124558541550665770) (lf 16040960235) (lf 125355600674856)) (node (lf 11476967587) (lf 4362592305) (lf 974935) (lf 11476967587)) (node (lf 89464347826477860678582280) (lf 12396644407632502292496) (lf 3490073) (lf 89464347826477860678582280)))) (node (node (node (lf 4630683653) (lf 90671650296583557193433100) (lf 53332287348809) (lf 3473717)) (node (lf 14027071633) (lf 103366442524836) (lf 129757943210180) (lf 3375481)) (node (lf 103914654638229) (lf 68723839311925) (lf 139104127590605) (lf 12214517814)) (node (lf 95119098552483) (lf 1026932878649892996) (lf 139104060407996) (lf 95119098552483))) (node (node (lf 1368199) (lf 7449485359) (lf 53332555816989) (lf 3178821)) (node (lf 10268876933) (lf 101167352037526) (lf 130857387475110) (lf 12080701492)) (node (lf 10671579287) (lf 139100905971869) (lf 16040960209) (lf 17046683712)) (node (lf 8412526040113757855906) (lf 8560226109437932765320) (lf 794689) (lf 8412526040113757855906))) (node (node (lf 110511187370117) (lf 35737416605737) (lf 53332690001951) (lf 3342673)) (node (lf 86871620378758) (lf 35737953443865) (lf 128108608430249) (lf 10469507100)) (node (lf 123705863954589) (lf 96114251527134608856825886) (lf 1007715) (lf 139653010145376)) (node (lf 96218610196643) (lf 8707854109071898083468) (lf 3326217) (lf 96218610196643))) (node (node (lf 9961593105864873607174) (lf 3557187603) (lf 1013431976714764448) (lf 3408231)) (node (lf 7969822190145161576596) (lf 105015911211163) (lf 1941613) (lf 11543248940)) (node (lf 24741763391523) (lf 96716463925156082222497824) (lf 7986798679) (lf 24741763391523)) (node (lf 6789194545579406164104) (lf 123709085524113) (lf 3359011) (lf 6789194545579406164104)))) (node (node (node (lf 11074084997) (lf 97318390292645) (lf 48934106505241) (lf 3473719)) (node (lf 1812111379) (lf 1499191) (lf 129757741613220) (lf 3473785)) (node (lf 6936696433977169445004) (lf 33538661785629) (lf 9298226494919463764140) (lf 123157785346106)) (node (lf 125905692565667) (lf 113263121064070) (lf 140203773386943) (lf 125905692565667))) (node (node (lf 40133852209157) (lf 11879702699) (lf 15101305037) (lf 3211591)) (node (lf 12147925125) (lf 31339772813353) (lf 57731273498665) (lf 15033491552)) (node (lf 14966579351) (lf 1135011022429847708) (lf 15638077617) (lf 125357748158536)) (node (lf 1368103) (lf 12175328519692063703106) (lf 3252619) (lf 1368103))) (node (node (lf 110512261243017) (lf 11215908654132681342992) (lf 140202833862815) (lf 3539287)) (node (lf 13745439023113) (lf 101717107974313) (lf 15638012073) (lf 94569274638376)) (node (lf 123705863905425) (lf 140200551866543) (lf 1024117) (lf 123705863905425)) (node (lf 127005875314855) (lf 909391) (lf 3260687) (lf 127005875314855))) (node (node (lf 927837191354318982) (lf 3959840803) (lf 6913040483) (lf 3162479)) (node (lf 32437673631771) (lf 103366643761306) (lf 15906726117) (lf 125355869110316)) (node (lf 55528357404707) (lf 1613893) (lf 8389615723) (lf 55528357404707)) (node (lf 32438613270563) (lf 1777861) (lf 3309863) (lf 32438613270563))))) (node (node (node (node (lf 1335429) (lf 129204361715875) (lf 48934106488855) (lf 3457321)) (node (lf 5436219409) (lf 93091568025198314593337380) (lf 1876069) (lf 3342703)) (node (lf 12483543195) (lf 35738222026781) (lf 139104127639725) (lf 109963242962996)) (node (lf 55528894308389) (lf 13758963909) (lf 2072701) (lf 55528894308389))) (node (node (lf 7231862348606289805445) (lf 130304812884133) (lf 5973286937) (lf 3522875)) (node (lf 29139004465171) (lf 93696104730989123407855638) (lf 108203214755541699262988326) (lf 3391869)) (node (lf 4228112407) (lf 103916399665309) (lf 16040943791) (lf 647232)) (node (lf 99517145063557) (lf 99135754527523827993837576) (lf 1040509) (lf 99517145063557))) (node (node (lf 40134926082057) (lf 12819226791) (lf 14832738461) (lf 3457353)) (node (lf 30238650343447) (lf 31339772715033) (lf 7047258153) (lf 100065759117336)) (node (lf 18143888220177) (lf 35738356244511) (lf 129757943038128) (lf 15033172054)) (node (lf 56628540153895) (lf 7315497029) (lf 3482023) (lf 56628540153895))) (node (node (lf 95117487743109) (lf 11879686313) (lf 123710025212121) (lf 3375461)) (node (lf 84628054252200188107194376) (lf 101716906541208) (lf 7449960547) (lf 13892911144)) (node (lf 2886000675) (lf 1144019321196232862) (lf 7852564533) (lf 2886000675)) (node (lf 1384489) (lf 1712209) (lf 3375385) (lf 1384489)))) (node (node (node (lf 1409359877) (lf 1417261) (lf 12618104419557713690646) (lf 3375413)) (node (lf 11879456905) (lf 93091568025198314593222676) (lf 107598382910851810972958756) (lf 3506547)) (node (lf 85837127663781805736230924) (lf 68723570860085) (lf 16980484301) (lf 138550545711156)) (node (lf 55528894275589) (lf 15369609413) (lf 16980476124) (lf 55528894275589))) (node (node (lf 581639) (lf 8707709976289488437388) (lf 123709622395033) (lf 3440961)) (node (lf 99516339658901) (lf 855785096552431766) (lf 130857454854310) (lf 3383707)) (node (lf 10805829783) (lf 139100906021021) (lf 131407411994799) (lf 15301640256)) (node (lf 125906229502117) (lf 128106595147913) (lf 1040449) (lf 125906229502117))) (node (node (lf 84122371432581) (lf 26941189365801) (lf 53332690034775) (lf 3244363)) (node (lf 47832447049751) (lf 4362543157) (lf 128108608659657) (lf 138548666662936)) (node (lf 53328528744465) (lf 34638576148527) (lf 958515) (lf 17046683734)) (node (lf 88858040197222780681601030) (lf 13758931085) (lf 3178761) (lf 88858040197222780681601030))) (node (node (lf 918828891648401540) (lf 3691421747) (lf 123709890961569) (lf 3506533)) (node (lf 101715631349909) (lf 94905178124558541550665754) (lf 15906726059) (lf 138549740404776)) (node (lf 11476983971) (lf 4362592289) (lf 974903) (lf 11476983971)) (node (lf 89464347826477860678565896) (lf 15101206733) (lf 3522841) (lf 89464347826477860678565896)))) (node (node (node (lf 4630814725) (lf 90673421238059478307651620) (lf 6510288983) (lf 3522869)) (node (lf 14027202705) (lf 103366442524820) (lf 129757943210148) (lf 3408249)) (node (lf 121508719763613) (lf 35738221912093) (lf 139104127590573) (lf 138550679928886)) (node (lf 99517145063587) (lf 1630279) (lf 139104060407996) (lf 99517145063587))) (node (node (lf 1630343) (lf 4228243495) (lf 68725718605853) (lf 3227973)) (node (lf 12147957909) (lf 104465886920854) (lf 1908841) (lf 524295)) (node (lf 12819095707) (lf 139100905906333) (lf 16040960177) (lf 13422362691)) (node (lf 8412526037914533249156) (lf 8560262138234951729288) (lf 3162371) (lf 8412526037914533249156))) (node (node (lf 92919001391241) (lf 26941055115281) (lf 69825498701855) (lf 3359063)) (node (lf 100066162565254) (lf 4362543145) (lf 15638241481) (lf 13892812828)) (node (lf 123705863954585) (lf 105015911309487) (lf 1007667) (lf 138553766936676)) (node (lf 100616656707747) (lf 663631) (lf 3162383) (lf 100616656707747))) (node (node (lf 1302673) (lf 3959873587) (lf 1013431976714698912) (lf 3457383)) (node (lf 7969822186296669536392) (lf 104466222637226) (lf 59930565189677) (lf 109962706092076)) (node (lf 29139809902627) (lf 565315) (lf 7986798647) (lf 29139809902627)) (node (lf 8560118009301034123428) (lf 14027399313) (lf 3178789) (lf 8560118009301034123428)))) (node (node (node (lf 10000375941) (lf 103915728511147) (lf 5973401625) (lf 3506487)) (node (lf 10109040946669330530323) (lf 30239992635415) (lf 1062977070777794724) (lf 3506553)) (node (lf 8117288054694580748428) (lf 68723570810925) (lf 1957999) (lf 125356808634426)) (node (lf 125906229436579) (lf 126457663250566) (lf 17114710238) (lf 125906229436579))) (node (node (lf 40134925950981) (lf 11879702695) (lf 16980386013) (lf 3342663)) (node (lf 810733705035423876) (lf 31339772813337) (lf 7047274569) (lf 16912449543)) (node (lf 14966841503) (lf 1135011022027194524) (lf 130857723298000) (lf 138551887888456)) (node (lf 30239321546787) (lf 1925325) (lf 3326211) (lf 30239321546787))) (node (node (lf 6198790635083801870468) (lf 97318524526761) (lf 123160269275294) (lf 3211615)) (node (lf 18143619768329) (lf 101717107974297) (lf 1049465172316979368) (lf 98967321215016)) (node (lf 725166411895472272) (lf 140200551866527) (lf 958565) (lf 725166411895472272)) (node (lf 127005875298467) (lf 1712335) (lf 3293455) (lf 127005875298467))) (node (node (lf 1187857) (lf 3959840787) (lf 7181475939) (lf 3211631)) (node (lf 32437539397651) (lf 104466155389082) (lf 16980484331) (lf 138550008840236)) (node (lf 55528894275619) (lf 55530505183301) (lf 8389615707) (lf 55528894275619)) (node (lf 96218878664867) (lf 1810629) (lf 3326247) (lf 96218878664867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7e23aec1a70015 0x1d723afc4d303ba 0x1aa4308475d832e 0x1a5a3b1c6970ec3) (w 0x17042df47658d52 0x10fc2c745bf8006 0x16ec349864e8ecf 0xd923b4c003077a)) (q (w 0x18c23b5c07700f2 0x9bc14446318b96 0x1dbe28783c08edb 0x18543b8c6890cd9) (w 0x16f42dd4773891a 0x1a942ec45bb8006 0x16f600180750b72 0x19ca3bac6af0c31))) (q (q (w 0x129433386738d5e 0x11f40c281c7091a 0x1dd434a47778aee 0x1dee2d987248ef3) (w 0xa22353c6a90d4d 0x61c143477d84e2 0x170c346855a8eff 0x1a360c582868b87)) (q (w 0x17823c0c181050d 0xaa22e0c0750b82 0x17862bb84a50ab2 0x1342eb86a30b9d) (w 0x1a2c2ad404d80ea 0x57403e45cd8b9a 0x1e0e05b82988d17 0x17a630886a90bd1)))) (q (q (q (w 0x185a308c41f0e75 0x6cc00546178b96 0x71c252473b833e 0x1e1e2a685490f0b) (w 0x12723c4c6730d29 0x1a6c34c478b87fe 0x18862e586208d33 0x198a3c6c4030939)) (q (w 0x11242c946638cca 0xff61fe849a8f1f 0xac415a813b01a9 0x1764352864c8f23) (w 0x179a3c9c075077a 0x41230cc6190d5e 0x1dd430047958272 0x1e6639d829a8f2f))) (q (q (w 0x3da3cdc2e30dc5 0x10123cec0b7085a 0x1a6c335479f816e 0x1e8635c800a8cd7) (w 0x10b43d1c3f308f5 0x1e9e1c584948f4b 0x1c123d4c3f30771 0xe2c24d47ab85c6)) (q (w 0x1ebe0ca800a8f5b 0x2a359c6b30015 0x99c37a46b58d6a 0x1ece27683c08f63) (w 0xf023dac5110b21 0x5ac0dc47b78a02 0x19a23dcc1fb03f2 0x1d9433446a98d52))))) (q (q (q (q (w 0x17c62e585f08cd3 0x1f23b2c1d70569 0x1ef612087bb8262 0x12423dfc1d7055d) (w 0xa2a3e0c47d0972 0x1eba3e1c26f0582 0x15843e147af8d72 0x1ab634486ac8f87)) (q (w 0xa623e2c26300f9 0x171c34e47c78eba 0x1f2e29485a08f93 0xf2e1e683cb0b1d) (w 0x166619985110b31 0xa6a3e6c56d0dd1 0x1f4619987cf8336 0x1f4e18883150dfd))) (q (q (w 0x7ea3eac1db00f9 0x1caa3ebc1f902d6 0xe2c20247d9882e 0x1f761ae82f68fb7) (w 0x1c723efc35b0565 0x6f40b847e18b6a 0x1f96284872e8fc7 0x1f9e1ae835f00f9)) (q (w 0xf02182c3050e41 0x163a3f4c5070a36 0xd5c17b47eb89ea 0x193632683bc8fdb) (w 0x1fb224fc50d093d 0xd6417c47ed8402 0x1fb403e83598206 0x15cc1a982a68fdb)))) (q (q (q (w 0x14ac131854486a7 0xe9c04183a48ae7 0x138c273848a8fdf 0xe7c26a839c89c7) (w 0x1fc623e848c89ab 0xc0c14347f38abe 0x12523fac56104e2 0x148c25747f789fa)) (q (w 0x1fee29184ac8ff3 0x1eb23fec5090b1d 0x24c03e47ff899e 0x1a0c31448018266) (w 0x1c0dd45dd8bba 0x1abc32b41b5836a 0x18a63b182868377 0x195e17f81350209))) (q (q (w 0x1a0e25e81c703d1 0x200e2bb81c70549 0x1e02345c1570d15 0x1232402c30b04e2) (w 0x19b4403c58d0aaa 0x18542e285c70d56 0x19942f645c58c26 0x184e09a81068bdb)) (q (w 0xd3e0e1834f0549 0x7ba117c06d045d 0x13742a348098306 0x203625f857a9017) (w 0x180a407c04701cd 0x193c1de48118d52 0x193e2668496877b 0x15ea302c69b0c09)))))) (q (q (q (q (q (w 0x171c30348138ef2 0x181e3e486068b8f 0x15ea3e4c139020d 0xa5a314c5610c52) (w 0x176403a4815816e 0x172e2e585ee8bb3 0x19b22f5c69b0bd5 0xe6425345ef8d5a)) (q (w 0x32c2bc82a68cdb 0x1e460eb87908d5b 0xad240bc2cd051d 0xc3c3be4819837a) (w 0x61c137828a8efb 0x31c06185bc8517 0x16342f7848c9037 0x17be2b185570ab2))) (q (q (w 0xad415982470f75 0xfae1f583a88f77 0x12661c584d70931 0xa2240ec26f0551) (w 0x123240fc2710606 0x11f425e86831022 0x208e192829a9043 0x12b2412c4ed0a89)) (q (w 0x1a4c2e848278a52 0x20a6060840e8ba3 0x1c4a415c0cb01c5 0x1a4c31b482d8582) (w 0x1a8c2db80028c6f 0x20c6227840a905f 0x20ce29484d1095d 0x20d6135805b03f1)))) (q (q (q (w 0x125241bc20302e1 0xf7c2a2483989ae 0x15c04c483b87ca 0x20fe0dd8694907b) (w 0xd8c03e4841881e 0xf443d9484386c2 0x1f523d9c5450a8e 0x1f5615982b101a6)) (q (w 0x15bc26381870c51 0x1512422c26f0582 0x150a423c4d10a52 0x15bc38a48498a26) (w 0x9bc40147158ada 0xd542ee80749097 0x175c35185f286ab 0x13142bd45dd80ea))) (q (q (w 0x213629285a08be7 0x213e195820505ed 0x21460198035055d 0x1ca429c52b0a85) (w 0x20f407d83d3003e 0x80c17b401f80ae 0x9a4130807c87a7 0x2156265857a907b)) (q (w 0x6442db86a30bed 0x156424641918006 0x24e04987bc8b6f 0x189a311c6af0c45) (w 0x71c0f546278c66 0x14602881f48f7b 0x1292001c5b90005 0xf8c22f45b988fa))))) (q (q (q (q (w 0x11861f1846088bf 0x7920f1c03503c5 0xcc06b41e5806a 0x35601980d481af) (w 0x17a1efc3df07f5 0xc4030405f8062 0xfee1f1880080c3 0xfb2068c02b01a1)) (q (w 0xbc1cd43d787ae 0x12601480488737 0xe0a025c0290095 0xddc1c2438386ee) (w 0xfb61ed845a870b 0x74222dc3dd0a41 0xb40e741d1805a 0x74e01681d2839f))) (q (q (w 0xd4a290c55f0f81 0xb3c3fa435384ee 0x1fce25c87f28f83 0x20d23bec5650ef9) (w 0xa402647f589ba 0x1dde25e8776809b 0x206a2e2c5630b89 0x20ec3d948018056)) (q (w 0x1f5617087d48f67 0x1d200cc5c90031 0x175c03a45c98bb6 0x1d62ef80748baf) (w 0x5a204fc5e3013d 0x1a442ad41698bea 0x156e347855a8bb7 0x191a0b4c6af02d1)))) (q (q (q (w 0x1a2433b45df8d12 0x17d633286488bc7 0x1912323c6650cb5 0x18cc30546458d36) (w 0x182631986088c17 0x27a00cc6330031 0x1a8c33e409f8c66 0x175e35185d68c67)) (q (w 0x1932001c6a50005 0x1a4c2fd46498d4a 0x174e33085d28bf7 0x1d231cc6610c71) (w 0x18ac2ea40758cc2 0x17fe31585fe8bab 0xe6e1ec83790735 0xe7a1cec3e10739))) (q (q (w 0xf8426a439f87c2 0xf86358800a87b3 0x2a26ac6c10015 0xcac3f6462b8d7a) (w 0x1ca410283c08c9b 0x19863db822c8cb7 0xbda332c26f0549 0x9d42dd467786b6)) (q (w 0xfdc04c467d84e6 0xd6c17f468980b2 0x106c21386cc8d1f 0x1a4430886ca8d23) (w 0x186e3b0861a8c23 0x7ba348c13501ad 0x5d40f54693830a 0x191c207469b837e))))))) (q (q (q (q (q (q (w 0x18641a9461f8c3e 0x6143f8435381c6 0x70c0df88008c33 0x1a960cd82948d47) (w 0x1dba2c1c58305d9 0x12140b446af8df2 0x53c073416983fa 0x115c3c9414f8082)) (q (w 0x11f425341fd88a2 0x15dc0e384bd08a3 0x1af60dd85e688af 0xac415a813b01a9) (w 0x1b360c2848c8d97 0x124237cc7090781 0x1aa432147098ce2 0x1ede1d384910edf))) (q (q (w 0x1fb623e84bd0919 0xf023f8c5e30c29 0x30415b481b8e52 0x6f42574835837a) (w 0xe2441c483b83d2 0x145e28b85968713 0x54a373c6e70781 0xcd436a41538bba)) (q (w 0x20e602381ea8bbb 0x215e0f4801103d9 0x1bf20bcc1790919 0x51c07346fd8a12) (w 0x143c40d48598082 0x1d0e3a183c090b7 0x7b242ec351054d 0x172242fc1ef02ca)))) (q (q (q (w 0x6fc0f44861829a 0xec404486382ea 0x21960dd840e9013 0x5e2433c50f0dcd) (w 0x21407341798902 0x976306825c90d3 0x1c12306c2771005 0x12ba184c309061e)) (q (w 0x21b6268886b83be 0x16ea150c2a103d9 0x2172240c3bd0902 0xd3a42ec277018e) (w 0x11fc366434f84ee 0x139e27385cc90df 0x127a438c61f0551 0x13e436641af835e))) (q (q (w 0x21ce0e381ec893f 0x208a298c5310b41 0xfc44244875816e 0x9ec001426984d2) (w 0x3142de427984f2 0x11642e448498192 0x13dc43743bd877a 0xc342b0828890df)) (q (w 0x2a407348778156 0x178c30e48798076 0x71c40184a90c3b 0x21f61be83b290f7) (w 0x82a3e2c26b0f89 0xe6a105c24302de 0x164a43fc0030c7a 0x14242c84881887e))))) (q (q (q (q (w 0x221621f87fc9107 0x1c8438c85b50e3a 0x1c762af871f0aba 0x15240e3839910e1) (w 0x6c4005471f8a9e 0xffc2c74871833a 0x22260a580e0910f 0x382445c2dd0f21)) (q (w 0x183a35ec40d0d7a 0xe64432488d8b9a 0x1dfe137877e911f 0x167c2d0813f08bd) (w 0x1fb60c387ec9123 0x21f2449c6730945 0x7ba43ec4910072 0x14a425a48958302))) (q (q (w 0x16de2db8286912f 0xc33e80a50511 0x35a33ec5d90b92 0x1dbc1d2413d827a) (w 0xa84072476f8916 0xa8616385cb0c12 0x178c1548559094d 0x15dc32e86590c42)) (q (w 0x32c20e8399081e 0x6fc2de48998aee 0x197c1f641c38386 0x16f61cc841087db) (w 0x150232fc5cb01c9 0x1e24254489b84ce 0x227e334857a913b 0x2dc07d48a18fe6)))) (q (q (q (w 0x71c2ac84a49147 0xe6420548a59006 0x209e2668826914f 0x22a628681a5092d) (w 0x1242455c18b0c51 0x1d9a456c2870ab2 0x22be2d987210a22 0x22bc39083391101)) (q (w 0x42414087e10b66 0x3ec09780f68fc3 0x22be29484ae9103 0x22c617080d301f1) (w 0xe0a246c6690919 0x15ea334c82f0c6a 0x1c62459c1e90c0e 0x11fc24047e18fc2))) (q (q (w 0x9bc18e88aa88ff 0x15ea240c56f0582 0x12362a98559091a 0x18a23d1c4290f45) (w 0x5c2455c26f0ade 0x39a45ac245048e 0x2a45bc0470846 0x1b5c1e048b9804a)) (q (w 0xc8418987328daf 0x3d400d80f89177 0x22f60ef82b48037 0x35245fc5230969) (w 0xb5445b40d5826a 0x16c0fd413582a2 0x7ee29585a082a3 0x151a16ac1a90f59)))))) (q (q (q (q (q (w 0x5ec2dd48b7879a 0x76c1b082b09183 0x231605e800a9187 0xd601980350569) (w 0x156e20786470ab5 0xac2323c35b0b41 0x1da2463c2b50276 0x19b2464c37f0702)) (q (w 0x1142336c4bb08fa 0xcbc2cb44518976 0x76c1ab82b0865f 0xe7601b839c9197) (w 0x68c02848cd8966 0xa142a7828e80a3 0xf540888104850b 0x87411182f90132))) (q (q (w 0x19c012801d0442 0xcdc283859480cf 0x8763a283c08223 0x1242111c4c31131) (w 0xa3e2b38381031e 0x2222111c1c70445 0x116a20cc0cb0832 0x220406b459589ee)) (q (w 0x233e0d382989113 0x176a468c60903d1 0x5bc0f245db8c42 0xe7e01b839e83cb) (w 0x1bf201bc03707b1 0x144435743d98a22 0xe2628583888d5f 0x88a028c26500a1)))) (q (q (q (w 0x9f40b44223858e 0x9f6138887682d3 0x127a145c2bd0515 0x159c3bf42c78ac6) (w 0xb5626d82d4893f 0x1e4226dc2c11155 0xd43dd46fd8012 0x19a61bb86688eff)) (q (w 0x2192246c54f0919 0xf6c0fe47918aea 0xef61ed83bc83fb 0x21221edc57710f5) (w 0x15dc45247bb8056 0x70e01681c29093 0x2322206c5790819 0xb4c13e487786ee))) (q (q (w 0xa2e2b3828a84fb 0x1fb224fc2bd093d 0x2444547ed8ace 0x144c280874290f7) (w 0x132626486929117 0x1b32349c195106d 0x20de2af847d113e 0x229628584fd0e85)) (q (w 0x1a12455c4fd092d 0x10407248c980ea 0x234e3b887f28083 0xf262a283c90a81) (w 0x74e00185f903a5 0x164a46ac04507d5 0xf0246bc59107a2 0x16a437748d98a32))))) (q (q (q (q (w 0x8b428986608b53 0x92411484f2845b 0x4dc3268369116a 0x1a41e087e705fa) (w 0x80c004832b00da 0x80c195822c80d3 0x9bc356406980d2 0x8a628288d880db)) (q (w 0x1936101832b05f9 0x1a432681371079 0x1a619583d30012 0x1b8a326c763102d) (w 0x76434946618b66 0x1a4e2d9870483b3 0x1c1246cc5b30e5d 0xa9246dc2d705a2))) (q (q (w 0x38246ec5590aa2 0x154c15145e98bd2 0x1e5c34142a38556 0x1b8616286e08557) (w 0xaec14347978dc6 0x167c3a242bb84de 0xaa21f1c3e507c6 0xf8a061c27b0186)) (q (w 0x18521f1c7290b5e 0x26c15443e591a6 0x1d1615e884a8e53 0x212e0c382bd03d5) (w 0x12e02585d10b91 0xcba469c329052d 0x7140f6432f8886 0x238616f829691bf)))) (q (q (q (w 0xa62471c1810509 0x5bc0f148e585be 0x239e05788e083c7 0x2a474c1090209) (w 0xe52475c299032e 0xb2c35648ed804a 0x239e19a88e691df 0xe6420e80cb0f21)) (q (w 0x1b6c223874291e3 0x23d605c84d491e7 0xf661ec850d0dfd 0xf02408c8110921) (w 0xc5436a43c187c6 0x101245dc8bb0db6 0x23de05c83918722 0x1f4c399831f0de9))) (q (q (w 0x1dce3b9828691f3 0x1a2a03ec3e300f9 0xf8c3bf468b87c6 0x20f61f1883c8eff) (w 0x1f9a3eac3e30fa9 0xf8c42147e787c6 0x24e1f180929087 0x1a23e2c3e30f89)) (q (w 0xf8c116406987c6 0x8a61f18228845b 0xf021f1c3e30fd1 0x11141e0438f871e) (w 0x111440d47e98b1e 0x23f628a881a91f7 0x1aba47fc0d505f1 0x24062c886af89fe)))))))) (q (q (q (q (q (q (q (w 0x216a3a3c5b50e8d 0x16d4395485b89fe 0x145e19b85169207 0x1012482c1730939) (w 0x15b43a34907871a 0x1b2e0ef86ca8e8f 0x1d3a223c44711ed 0x163a2b4c56d0ad2)) (q (w 0x1cf228ac4450a2a 0xf023a7c4cb098e 0x134c45748f78a36 0x126e1c7849a9213) (w 0xf02485c1db00f9 0xd6c15b490d8a0e 0x15ac2b6874a921f 0x2446281849c8e97))) (q (q (w 0x244e39983030e41 0x244c18483150e31 0x134c25943098502 0x24562d9874c9227) (w 0xde25a8037095d 0x1f248bc05900f9 0xac415981e101a6 0x1f5248cc0351086)) (q (w 0x12ca48dc0351086 0x25c2a0491d83be 0x246a48fc53f012f 0x100c07d491b85c2) (w 0x1d7e3e2875e8807 0x226a490c32d0b21 0x6c424e489b89a6 0x2d407d41b18726)))) (q (q (q (w 0x15b43a3872a9247 0x44447b832e8e8f 0x1b6437d871b0886 0xc4c18883030ada) (w 0xc0e44287468223 0x1d2426381870ee5 0x15243b384f50606 0xb442b685510aa6)) (q (w 0x2452088c7470222 0x15b439581110ada 0x16cc2da87528223 0xe9c3f780488607) (w 0x44608887cc865f 0x15a42a4c1dd1211 0x4463a587150222 0x154600e80250769))) (q (q (w 0x1822b4c1dd1225 0x1dc09880f1003a 0x1c3c18c86f081e3 0xb5c36f46d98fa6) (w 0x13fc43346df859e 0x13fc28786f88df7 0x1c5612a88b28df3 0x1d5238dc5a70e1d)) (q (w 0x1d2e2da87478b5e 0x1cd43aac5ad0e59 0x6cc26a474b8e96 0x157c14c8757033e) (w 0x3c414c47738aba 0x67c0d987a081e3 0x1b4618986d08f9b 0x245a24cc5090931))))) (q (q (q (q (w 0x13fc1e047d38062 0x7fe0ff817090cf 0x79247bc5b10e65 0x242c15741e58486) (w 0x143c43342af90a2 0x15742b0870e90a3 0x242e059829890cf 0x244e2ae855f0ead)) (q (w 0x245e0cb81a70f41 0x249600185f9039d 0x7d412f826500f9 0x26c207425f832a) (w 0x9961e386688137 0x1dfa493c4d70f4d 0x24a607b80f5011a 0x24ae1c584d70761))) (q (q (w 0x24b623e84bd058d 0xe24497c4fd0781 0xc9437f4931924e 0x146c283881a9267) (w 0xe6420a840a926b 0x24de05a87a0882b 0x1d721f1c3e31241 0x2dc07b82990066)) (q (w 0x24862ef869c8067 0x2dc4754939874e 0xc601980530062 0x62c142403385c2) (w 0x1c560e3871491d7 0xf823e6c7cd0535 0xda249dc1b3033e 0xb2438943698262)))) (q (q (q (w 0x1e5e3cb893d85ae 0xa9249fc0210729 0x71c2dc49418472 0x41609b81049287) (w 0x1c5a09bc85b0b21 0x41417e49458aba 0xccc3da410585ee 0x111c10283c085fb)) (q (w 0x1a4195800b05ee 0x251e2908730888f 0x23f24a4c85b0b2d 0x153424948fd8a06) (w 0xb8c018448f891e 0x124e26284e28063 0x872271c4a1073d 0x200a10ec50f09fe))) (q (q (w 0x5cc41142ab8556 0x1ffe39d87fe9297 0x206a4a6c2d30d91 0x175432a444b8896) (w 0x129611b84a48bab 0x195646387c503e9 0x231e02384cb03dd 0xf824a7c2d90d9d)) (q (w 0x1b7636e81ad0336 0x6840cb81a70d65 0x24ca359c6dd034f 0xccc37946dd8652) (w 0x24ea36ec6dd0e42 0xdec25141a98352 0x13743d446f386f2 0x19cc40c84508f53)))))) (q (q (q (q (q (w 0x24ce02b80fa9033 0x1c5a370c93d0dc1 0x54403e493b858a 0x1c220a8c4dd0f8a) (w 0x1940c6803d0032 0xf602381ec8033 0x1c261bb837b0915 0x208a430c14510c1)) (q (w 0x20443414951835a 0x204623e8255030a 0x2062486c90d0ded 0x20661cc81bb1052) (w 0xa9a414c83501c9 0x9d4144427984f2 0x78e12181e2906b 0x2292121c3cf127d))) (q (q (w 0x144444543cf8a12 0xf6624383d89117 0x22a2332c1110cc9 0x15d433648a5899a) (w 0x97e004825e8cdb 0x219a454c4bd1285 0x157c24947738ee6 0x18a608886288927)) (q (w 0x11fa49fc575111d 0x12f441b437b86f6 0x10562ba841488ff 0x3c232ac0350ca9) (w 0xe0400c40f18276 0x19e03b80668033 0x11fa09dc5771151 0x2a400c447f8ad6)))) (q (q (q (w 0x20de3e983b28033 0x1a1a454c1a11045 0xb425345ff8bfe 0x12e439e402f805e) (w 0x6cc14c473d897e 0x176c40149438166 0x186c3a245db88fa 0x1bec3b3461b893e)) (q (w 0xe4c05a84048df7 0x241e05a89069007 0x1f5a4a9c1571161 0x126a4aac4dd0f8a) (w 0x179c070449b9156 0x256605c812292af 0x12524adc0cb10c9 0x19441eb495d8a16))) (q (q (w 0x219430745d78bae 0x1bae37d86ea8ca3 0x1ab237dc8510ecd 0x324072486584ee) (w 0x17c00e87ac92bf 0xe2c1db83b10122 0x6860d082e480bf 0x15121d8c8930d29)) (q (w 0x13fc36b43b789ba 0x1eb6189870e8daf 0x2236138888d0ef9 0x1eb2182c3190609) (w 0x13c4105431b8636 0x61446886708417 0x17a2278c4bd125a 0x49c35e45e98196))))) (q (q (q (q (w 0x5a2092c12b024a 0xf020b4c1750382 0xd0c38b417589da 0xa6c0d082968383) (w 0xfc4033822e8343 0x80403e888b107a 0x19e17c810305ee 0x1ac2117c48d0c51)) (q (w 0xac201ac03505ba 0x160444643f186b6 0xed602d83b48d63 0x202a35ec57912b5) (w 0x146c48647ad87ee 0x1e242bd46f78dee 0x1f43f381fa8f13 0x7b40e287ba83f7))) (q (q (w 0x1de447741ed90be 0x149427947bb8af6 0xc5c18886d29017 0x1b4c36886f08da7) (w 0x17a62f4876c8da3 0xaea369c1650321 0x163a15dc5670316 0x224e224888d8d5e)) (q (w 0x1db2468c38f12b9 0xcac47f490d8156 0x1e3247fc35b0fbe 0x44435842298452) (w 0x232422d46b18aca 0x1e2433643dd87ba 0x232620d856b0abe 0x129a4aec18703dd)))) (q (q (q (w 0x25862b68399097e 0xac24b1c15d0e95 0xd43e3496582d6 0x1cba01ac1e705ba) (w 0xb5c3614947928e 0xb6c36446c385b2 0x233a361c6c30dc6 0xd0c30648cf85ba)) (q (w 0x1bd40c286e28c1b 0x222407b49678e5e 0x97e0eb825e81ef 0x222616984270c51) (w 0x142c40d4969898a 0x1743af496b89fa 0xb4c48b87048ebf 0x10ac4a9496d8d92))) (q (q (w 0x245c38282c10e26 0x15ea4a9c96d0e96 0x25be392896d8836 0xe7c3b087a90d2e) (w 0x22c438987c30e56 0x1f1434589530856 0x157c35c80a104c6 0x7cc0b9872f0972)) (q (w 0x1cd439885710e96 0x1f122b8c9170e0a 0x10ac2b886b91102 0x7c60f981f10e96) (w 0x1cd20f9c7670e65 0x1c4c44b80cb06a6 0x1b0c39586cb073a 0x1b8c3928047084e))))))) (q (q (q (q (q (q (w 0x1cc439a88330d92 0x1b0c20f847f0b4e 0x1cbc27c86e30d92 0x8dc1aa43538e56) (w 0x23bc15485a7024a 0x172c38988590196 0x1a5435086cb0eea 0x11fc246857b0e62)) (q (w 0x1cac1a9856d083e 0x1adc39386c3098e 0x13e42b186e30d92 0x4dc39986d50e5e) (w 0x1e8405d80b70142 0x67c0b5819b0dea 0xa4c48b82910f42 0x1e82092c1730046))) (q (q (w 0x1c1401188f9033a 0x8c3d74291824a 0xd4e0cc87a08527 0x164446b85031035) (w 0x15c601187a086ab 0x1b2e2bd841b0e55 0x185c14283550521 0x236c36586a10523)) (q (w 0x135c37187250ac2 0x2840b984b709b2 0xd5609287050222 0x1c1405081730521) (w 0x1b2a148c12511b6 0x1c9426582910d42 0x236c38285610222 0x13f440d4291824a)))) (q (q (q (w 0x1b8c14883890f4e 0xa46011835306aa 0x13d427c85910e65 0x242439843538fe6) (w 0x169c399435386a6 0x1cd41c4c13706ab 0xa1430a877106a6 0x5ac0ca86f5063a)) (q (w 0x5cc05887a10daa 0xa4439780230142 0x2522365c1250e0a 0x8c05f83550892) (w 0x1cc23b3c6cb024a 0x1ea625b84b9115e 0xa1430a877106a5 0x5ac05f878f11f2))) (q (q (w 0x1cd414986f50372 0x2840b986cb0ece 0x1c14148872f0046 0x107c39541b9824a) (w 0x131c1a9c57b0527 0x2c436485670222 0x28414287610d2e 0x100620087a48d97)) (q (w 0x1c4c1a0861b0e61 0x9843bf824b108e 0x1a2c0ae80ef0a56 0x1c1435c840101d2) (w 0xfcc0b6816b024a 0x100620382a884c3 0x1cac20d82610e49 0x131c2bd85b10e5a))))) (q (q (q (q (w 0x1d8434b86cb017e 0x8c0508173050a 0x49438285670222 0x1a418442618e6a) (w 0x1c1439982611176 0x1cbc3da8261824a 0x8c0db81b50dc6 0xe2409282910372)) (q (w 0x106c1cc86508373 0x1c94138872b051a 0x1fd439887190182 0x152433b831d0eca) (w 0x5b438986f51236 0x1b54160816b032a 0x5cc4a680b10f42 0x159c08880230142))) (q (q (w 0x49438282910e5e 0xe2439a81b90572 0xa4416886e28523 0x6e609287050372) (w 0x1c92148c4270be5 0x1d8434b82910f46 0xb4c08a811b050a 0x44405086c9017e)) (q (w 0x1c1439785670602 0x55c0778954822b 0x233435c805d0f4a 0x163c27a87f30e62) (w 0xe72077c43f0e5e 0x22f448e80d30ebe 0x2c4077833e8713 0x7c2077c72d022a)))) (q (q (q (w 0xee43eb83f51236 0x206208ac19900ba 0xe7c08a87250836 0x10ac39583890e62) (w 0x1c4c15c82d30d92 0x19c430b87c3050a 0x1ae439680ef0cce 0x44401180a102e6)) (q (w 0x6540b581b90602 0x1c142b881990e5e 0xd6c32b40ef824a 0x1d2c19c8115921e) (w 0xb0436487130162 0x15ea0f8c70505a6 0x4443a587d90f52 0xe2623187050ace))) (q (q (w 0x7c414287610d2e 0x2840b980ef08c6 0x6540b581b90602 0x15c40cc872f02da) (w 0x15ea077c1250e0a 0x1d8434b839f884a 0x4440508173050a 0x1cbc2b381b90602)) (q (w 0x49438285710332 0xb4c36480ef096e 0x101e36481250e0a 0x1d8434b81f10711) (w 0x454389826f051a 0x101c058874b0672 0xc0405081730e5a 0x5b40ca816b0372)))))) (q (q (q (q (q (w 0x15c40cc872f0ace 0x163a08ac1250e0a 0xcfc21f81f190b6 0x1a5c1a9428d8162) (w 0x44416982850ec2 0xa3436484b70ace 0x65439780ef022a 0x2840b985710332)) (q (w 0x6e418081250e0a 0x49401180be81df 0x9bc477872a817f 0x1a3c17f87130682) (w 0x6740b687fd0676 0x2fc08d81130f42 0x183c3ba80230d92 0x3bc37182d1050a))) (q (q (w 0xc04092870502e6 0x2fe39a80a10372 0x1454089c80b1035 0xcfc39a84870fca) (w 0x2c43d0819d02da 0x6e40928023017e 0x1cb44428732817f 0x2fe05f85ad0b4e)) (q (w 0x4563aa85a703e5 0x9842c784450225 0x1c1437182d10442 0x6dc11381150e6a) (w 0x3bc05f872f036a 0x8e01181250372 0xa1a05fc3870781 0x3be138818b0616)))) (q (q (q (w 0x44e27e850b0781 0x4560b9882312cd 0x112a08dc3c91035 0xf2092c6d509fe) (w 0x131c2bd403d8986 0x6de2b3868c836b 0x17320dcc44d0b79 0x91427941f38b02)) (q (w 0x1464282881a8443 0x107c16d847e844f 0x1b8c36487310e5e 0x24d437a42618e56) (w 0xe2618888ea851b 0x101e088856d0e15 0xaa4225c0cb0e91 0x49c068450b8eea))) (q (q (w 0xea2068c2a9054a 0x17641f48003007e 0x20d228ac8d50f26 0x33428a40a5814a) (w 0x120c46e82a90476 0x12a422a8559090a 0xe6420a89611062 0x1056265856d038e)) (q (w 0x115635486a7100d 0x163a241c06b12b1 0x1bec3a8451590a2 0x3f607e82ee8a33) (w 0x1022a4c55f0521 0x131c1cf4041828e 0x16d439845718abe 0x131424689688b7b))))) (q (q (q (q (w 0xf241e0448d85a6 0x9c418782868793 0x14662de8518861f 0xbe21c8c0b50721) (w 0x1e0217cc5a30f2a 0x13e42b285c50bde 0x14642d987588b7b 0x16d435c45198e62)) (q (w 0x11c3de45c58c56 0x16cc37d86c08bb3 0x171400480050f42 0xf92002c009000a) (w 0x9bc16081b70316 0xf9605b80f68013 0x14622e2c4450b1d 0x14a428c44cd899a))) (q (q (w 0x12b625685188a53 0x1462259c4b30a31 0x12c428c44af895e 0x12d625a85188963) (w 0x1462268c4d10a31 0x128426f44cf899e 0x134e269851889bf 0x14620eec1dd0a31)) (q (w 0x148c28c452f8a5e 0x14b629685188a47 0x14620efc1df0a31 0x78428c44ab8956) (w 0x17ce423851883c3 0x1462315c83b0a31 0x21b428c465190d6 0x19de41385188caf)))) (q (q (q (w 0x1462345c7cb0a31 0x1fe428c464f8c9e 0x1ae645f85188d1b 0x7920ecc1d90a31) (w 0xdc28c41e58942 0x1b064528518806f 0x1462365c89b0a31 0x22f428c47319232)) (q (w 0x15a62b485188e97 0x14623a8c7ff0a31 0x22bc28c47558ff6 0x1d7e25089468eb3) (w 0x98228cc8970a31 0x1400542618942 0x1286190876c8017 0xfdc1da47678156))) (q (q (w 0x130438a43b589ba 0x60426588888e2b 0x238a185c30b04e2 0xaf43b6478f863a) (w 0x1e5620d880c8f27 0xfea03ec00500f9 0x1441e43fb800a 0x1e9600287d48f47)) (q (w 0x210a3d4c0050fcd 0x1404947af800a 0x1ed600287c48127 0x1d723dec00510e1) (w 0x14462475d800a 0x1f1600287c68f87 0x1d423ccc0050f31 0x142234751800a))))))))) (q (q (q (q (q (q (q (q (w 0x5460028150888f 0x19a0fdc00503f5 0x1445c4067800a 0x16002873a8f8f) (w 0x41610180690209 0x212c11980810095 0xaa43a281270d06 0x71c15e826f0222)) (q (w 0x49e02183ea8097 0x1f215ec0c501c5 0x1fc03e43eb81a6 0x1cee0de84b480ff) (w 0x24fa3a2c31d11d5 0xe7425947cb8182 0x9c418682868967 0x38c0a38800861b))) (q (q (w 0x148c279414781ce 0x133e26787a68fab 0x167a258c4d30961 0x21443a947a78a52) (w 0x1f5c29287e88faf 0x1d1e3a388910ea6 0x1cb23a9c2df1285 0x141fe47478e8e)) (q (w 0x161c181872c87fb 0x13e400443038e8e 0x3543ef4009863e 0x1e4434a468f8d1e) (w 0x1d1e05b87c48e5b 0x7ca3ebc2e30f89 0xb7414c41f384ee 0x1f9605e89508fbf)))) (q (q (q (w 0x1b223f3c2710c51 0x229a3f4c2d3059e 0x221418147f58836 0x1fee213880c8ff3) (w 0xc0a3fec31d036d 0x16d43a086fb8df6 0x1e52393c7270b66 0x4ea3a0c7f5107e)) (q (w 0x15ea3f8c49f0fe2 0x109c02383a91242 0xe7433b47ff8996 0x10a621483028cef) (w 0xc0a21fc43f0605 0x119c181442b8856 0x110e221830288cf 0xc0a0adc15b0605))) (q (q (w 0x1104181415982b2 0x10f621e83028883 0xc0a1f7c3ef0605 0x11a4181445d88ba) (w 0x11ae235830288d3 0xc0a1f9c3f30605 0xfe418143f587ea 0x11c6238830287f3)) (q (w 0xc0a236c46d0605 0x11bc181442f885e 0x55e0ab830288df 0xc0a0aac1550605) (w 0x11ec181415d82ba 0x11ce239830288f7 0xc0a23ac4750605 0x11e4181447788ee))))) (q (q (q (q (w 0x117e231845e8607 0x5821efc46307bd 0x161c433416188c6 0x11e6216890688c7) (w 0x1b215dc3110575 0x159c077406d857e 0xc3e2b2830e81df 0x1e52403c4bb1191)) (q (w 0x15d445347958aea 0x49e21181269017 0x2492211c56308a9 0x130c2ec4455805a) (w 0x17662ba87408987 0x22b23a0c2c31021 0xafc2f4480d8ace 0x16f60c085bc8bd3))) (q (q (w 0x151a2bbc5770bb5 0x25423945db87e6 0x10f4239481188ea 0xb6c407481987de) (w 0x1ffe16d87fe901f 0x11ca3ebc0b70fad 0xfd41d943fb87f6 0x156414f89609047)) (q (w 0x156414f84a6904f 0x20c61f7847a853f 0x2002026c7270099 0x1c9c2e448018e4e) (w 0x1a8e39386a28b93 0x170203ac72700e9 0x1c9c32445c18e4e 0x54e39381528c93)))) (q (q (q (w 0x70a33ec7270cf9 0x1c9c43b41c38e4e 0xdee393837a9067 0x175a41ac72710c1) (w 0x1c9c3b445d78e4e 0x7b639381ec8ed3 0x12a20ac7270829 0x1c9c0a3404b8e4e)) (q (w 0x1c9e2dd85c8828f 0x87621f821d0b1d 0x1f1a41dc4e31255 0x13f4279883d82da) (w 0x1fde29188ab0fee 0x20fe2b283210bd1 0x1674421c7b50a89 0x13742ed484788ba))) (q (q (w 0x93c12b88008bb7 0x130c01e869b0306 0xc0a0c1c1c7008e 0xfcc1dc424f87f2) (w 0x212e3d185428d37 0x1da242cc5290d95 0x1a12080c0ff0202 0x4e422f46398c72)) (q (w 0xb240e388068273 0x6341c0849090c3 0x1aa443e81ee90d7 0x21b635086970c12) (w 0x1f2438c15901f5 0xfcc1d9487782b6 0x1e541cc83b090fb 0x62c26d43b1897e)))))) (q (q (q (q (q (w 0x222621f858e910b 0x16d42d9821d0eb5 0x5c00a8284843b 0x5e0be8768802b) (w 0x224626981dd0d19 0x5e27d84f7002d 0x225e26e83f30775 0x2a438c0af10e1)) (q (w 0x1f7e3ef80bd10f6 0x70a40ec1111039 0x1a8c05180e50286 0x12320a1c1bf028e) (w 0x21ca0a3c18b09f2 0x10b407d41bf84b6 0xca438c41c380ba 0x1a8e3ae829a8653))) (q (q (w 0x102a439c3d10781 0xfcc29f489b872e 0x10bc1f9892a914b 0x22ae1f9847a914f) (w 0x10fc44648ad8852 0x22be189890c911b 0x22c612c82510b91 0xfd60ae83f50605)) (q (w 0x1f245cc20f0671 0x1cfa45ec15d02ae 0x135245fc74d0836 0x16142ad48c5816a) (w 0xdfc27d876e8ab7 0x7e00f847a8b0b 0x10aa0cbc1970f05 0x12140c8476f8b6a)))) (q (q (q (w 0x1152464c9610cda 0x1bec3a644558472 0x23562da85b3119b 0x1caa46bc2e11195) (w 0x57407c48d591aa 0x155c17848dd80ae 0x155417742eb85d6 0x6ac01342ef8ab2)) (q (w 0x97c35a40278726 0x34c170805700a2 0x10ac201849c80a3 0x574028820d09de) (w 0x246c1f8817100ae 0x1ad43b281991186 0x1462da82e10e22 0x14602881d70d69))) (q (q (w 0x83602e842f0d35 0xfb2028c5af00a1 0x141403842f18c92 0x10f4220815d0782) (w 0x200c07d80270f16 0x14c0d5842b016a 0x9e2da82e100a2 0x76c0fa80930f49)) (q (w 0x220407d815d00fa 0x14617085b50856 0x19ac3f9852f006d 0x118c27c858d0d56) (w 0x1c0c38783c10b02 0x232c219843f087a 0x68c20286f10da2 0x1c02881730f8e))))) (q (q (q (q (w 0x76c0ac80270e1a 0x220407d815d00fa 0xde17085b50856 0x10fc46583390b25) (w 0x246c38885ab0e1e 0x1f401b86b504be 0x220407d815902ba 0xde2da842b05c2)) (q (w 0xe5419c83cd0b2d 0x10ac21f840511ae 0x230a028c05300ba 0x14438d407185c2) (w 0x1c438880270b6a 0x235c3094051806e 0x3d42028243023e 0x10ac17081590882))) (q (q (w 0x6540ff407180ba 0x1c402886b503b6 0xdc02985b5004e 0x34c0ab80f4804f) (w 0xdc02b802700fa 0x9e2da842b05c2 0xde48d85af0e21 0x1dfc07c405180ae)) (q (w 0x16d421582e111ba 0x9ac00f407180a2 0x97c01b83f90856 0x14403880d301d2) (w 0x9c05a80b10d6a 0x11ea013c5b505c2 0x26407d801f0232 0x3d200fc15d00ae)))) (q (q (q (w 0xacc09880f1085a 0xde16f80d3016e 0x2a028c2df1251 0x21f2038c1ad0336) (w 0x101204cc52106fa 0x3a6215843f0f8e 0x1344078c39d0969 0x4663ac852901f3)) (q (w 0x832098c3f70aa1 0x4c43dc419589ba 0x13743da815100fa 0x5461e2858c8263) (w 0x1bfa0d1c13f08bd 0x20f417b41f5911a 0x20ec3a841ff880a 0x11ca106c3f30852))) (q (q (w 0x1bf43e1425f87e6 0xb743ae8299016e 0xe4e36988c88673 0xf1640384550761) (w 0x9cc13a801504c9 0x56143880d0b6e 0x128c2538239039d 0x6f42dc81dc84cb)) (q (w 0x7960f2868e87db 0x1bd42d985b503e9 0xfde1fc847683eb 0x100e26582db1071) (w 0x118e2b784c10f09 0x14162b784c10f12 0x7aa13dc27b0e51 0x742009c00f0026))))))) (q (q (q (q (q (q (w 0x1ab4478881d046e 0x1dd4160826f0196 0x8de22685d883a3 0xaa40a980a90285) (w 0x1dd413b885d069e 0x172c07280e30d2a 0x227c29041438d42 0xb8c0e141538972)) (q (w 0xd2c15341c3816e 0xb061a48940854f 0x1ea21a4c4e909cd 0x12242e1434b87ea) (w 0x1ec426e8540869f 0xf6e2a783da87eb 0x123a244c8410af5 0x11240f844e78316))) (q (q (w 0x14be304862a89d3 0x15460ef865701e1 0x1c1204bc09707bd 0x5cc25b84db000a) (w 0x1084443849d092a 0x155e39283011112 0x104c20b843f0fb5 0x5cc011870509b6)) (q (w 0x12743958005096e 0x23f4180838b092a 0x165c47e85568b2f 0x165e0aa88768aaf) (w 0x1922221c4430a2d 0x116c1ee867f08a6 0x1144251823903fa 0x17f20fec47d005e)))) (q (q (q (w 0x1146132832f0ba6 0x1fd211dc23b0949 0x1d4229c40f0252 0x8e401782650bfa) (w 0x12962b583990946 0x145e2af84c510d5 0x16ae27b84fb0c91 0x15ac2af837302a5)) (q (w 0x11642d545b78836 0x116c1ee867f1016 0x6ec35487f309ee 0xec434a8697005a) (w 0x16bc1b9857b100e 0x157c26285b706ee 0x94420d847d0ad6 0x31416c8488805b))) (q (q (w 0xa42e885bb0092 0xef41b985d88093 0x15ac2af84c50092 0xdfc1bb83990836) (w 0xdcc3ca40298052 0x16ec06785c88093 0xef62b587f486e7 0xa41a48827081d)) (q (w 0x12941cc856b0946 0x1a540dd86730cda 0x11f420d855f0092 0x9e43294029898a) (w 0xef41eb812b0252 0xb1401483a90bae 0x106c1bb837f094a 0x17d40dd87750732))))) (q (q (q (q (w 0x19cc017866d0d3e 0x15ac2af80490d2a 0x1aa4245847d098a 0x5f410880490d2e) (w 0x954128802d031a 0x16d423e855f098a 0x13ec22985d68053 0x17d4017848b074a)) (q (w 0x1a7c0dd86730d52 0x157c26286950d2e 0xe6420d847d0ad6 0x12620d84a4805b) (w 0x124162802d0af5 0x61420d85b50abe 0x11f4251823902fa 0x19b41cc84c50ad6))) (q (q (w 0x116c2ff8264805b 0x124c3ca85af058a 0x190c2fa86a90d3e 0x128c11c802d0fde) (w 0x15ac2af84c50cda 0x6141cc841b08fa 0x1754197402d82fa 0x1e5427d82d907ae)) (q (w 0x1a5424583a50fde 0x19e433986a90bea 0x11f42af84c50cea 0x1261cc841b0b6a) (w 0x1e5416282d908a1 0x19640dd85df0d2a 0x6140be8049005a 0x11f42b5855f098a)))) (q (q (q (w 0x1652016c3990836 0x16bc1b882170c66 0x128c0b385cf0392 0x17d4228832f0cda) (w 0xb5c16c86730c16 0x199c338866f058a 0xb42db849102a6 0x11f42b5855f098a)) (q (w 0x116a016c3990836 0x1a0410a821b09ca 0x17ec11c85af06e2 0x182c132866d0946) (w 0xfc00682c50ce6 0x1edc0a986670ce2 0x40c685170b6e 0x15ac2af84c5005a))) (q (q (w 0x61cc841b08fa 0x7d2006c27d0fc1 0x9dc2e1402d8eee 0xd2c2d1403f8b02) (w 0x4ae3d782b08093 0x11ea0b3c7a30459 0x1be444441c98866 0x85645e83028423)) (q (w 0x7d20d2c1a503e9 0x6740fa4217888e 0x9e0138700833b 0xb6436282c50dbe) (w 0x846108870e8437 0x852116c5b30b6a 0x8c14b421587e6 0x14340fa4251852a)))))) (q (q (q (q (q (w 0x10fc2cc81f484cb 0x9a613481f484f3 0x1bea14ac5b30d91 0xbf40fa432f8b6a) (w 0xcce19981f485fb 0x16120f2c1e507e1 0xb24282434987d2 0x17e26b805e8697)) (q (w 0xa5614a832f0d9d 0xf8c0fa43718d92 0x15ec20f874887af 0xa84119880087c7) (w 0x182406e80db0026 0xf442b887e81b7 0x4ec22585e08543 0x1a521f4c7750ce6))) (q (q (w 0x156423e83e30a16 0x71c26082c90ade 0xf8c149834a87c7 0x1caa1a5c55d0b66) (w 0xd2c1b843e38b66 0xaa42a7857a8697 0x18842b780cb083e 0xfc633986950cf6)) (q (w 0x4d439744478e92 0x4ec42485cb01b6 0x19cc0e387750bc2 0x1704009814e826b) (w 0x53e31e863f0006 0xe6c09a825b0e5d 0x12141508233029e 0x12a401580cb018e)))) (q (q (q (w 0x178437984630276 0x172c30480c31092 0x1a5435087750ce6 0x71c26082c90ade) (w 0x16d43974135884a 0x15bc09a8571029f 0x111c3c341358592 0xb242b7857b0abe)) (q (w 0xfa2223c1c70982 0xdc40e384c10592 0x13d4288802c87d3 0x1d242af874d1112) (w 0xdc409a8447083e 0xb61f486950696 0x15ea09ac43d0e85 0x171c339869d0f0e))) (q (q (w 0x1304164856f0c02 0x1d343fc802c8697 0x97603a825c87d3 0xa0c1c283c702a1) (w 0x20bc31d85f70326 0x203c1d580130b7e 0x11c2ae8085010e 0x9741b5880e810b)) (q (w 0x130c0c1808501b6 0x172c0e384c10592 0x8cc063802b0c12 0xec0098868810b) (w 0x18f431f80030b82 0x31c2e580850736 0x182401582a10466 0xee16484c1038e))))) (q (q (q (q (w 0x17e209805f0c21 0x155424283970076 0x1bcc23184a91092 0x1a9c2fa80c30bc2) (w 0x1a5c34f87750ce6 0x79c2b786950d42 0x121c0e384c10592 0xee1b883e9005a)) (q (w 0xec2bd84e300bd 0x79c2b783e90aba 0xee01684c10592 0xfc42f087871025) (w 0xb242b780cb083e 0x164202fc1c70982 0x1d34042c5090aae 0x17c01d85b10b6a))) (q (q (w 0x1cca016c371005a 0x157c2da872f010a 0xb242b785b10af6 0x4ec0a7403b8982) (w 0x17e01d86950ce6 0xb438280b70f99 0x155c02f408580be 0x30e1e7805e810f)) (q (w 0x1054063c9270e7d 0x6ec04380c30e9a 0x15bc379869f0bea 0x13040e385e10056) (w 0x1a5433987750592 0x2142d8805f0076 0x31c24c8724810b 0x34420a85b107b2)))) (q (q (q (w 0x4c0b980030bca 0x1e4c3c0828704f6 0xd2c01680d9010a 0x17d435086170376) (w 0x1e1c2b786f30d3e 0x13043ba85e10056 0x12142ac81c70592 0xec34a867308c6)) (q (w 0x220c47b403b80be 0x16d401d830100be 0x4e009804a8077 0xee01d84171205) (w 0x22743ca404b8df6 0x1c2c383805f8732 0x1d0c45e8830810b 0x10ac2d085250a56))) (q (q (w 0x10f44268742810f 0xd041a6875b010e 0x7d2043c02d0076 0x13043a085211296) (w 0x11740fd40c38abe 0xdf41d9804900b2 0xfcc30687210186 0x19d439f86210d52)) (q (w 0xb2409d88070cf6 0x2dc01d842b038e 0xf6c02f4049805a 0x1d5c106873f0732) (w 0x21c2d7875b0092 0x71c26082c90ade 0x1ccc3a684e30076 0x1824009828a8093)))))))) (q (q (q (q (q (q (q (w 0x61c33d86170c42 0x1d5a009c1c70276 0x10bc1f980131256 0x219c387805f0e7e) (w 0x12c35f874d0092 0x71c26082c90ade 0x138c01d802d01b2 0x1fc42c587ec8027)) (q (w 0x12633385b30e5e 0x124339813b11b1 0xb421783f31256 0x157402f877b0076) (w 0x15bc16484c1038e 0x12600984e307c6 0x212025c3e30025 0x1304164856f114e))) (q (q (w 0x138c01d802d038e 0x21602480130aba 0x216042803b0419 0x71c2ae805f0ef5) (w 0x2142b782c90982 0x196a042c04b0026 0xc940ff82f7087a 0x208a043c0b710ea)) (q (w 0x7ac3d4837d0072 0x1c6408a80870ebe 0x1aa449681f5007e 0x2dc33d86750c12) (w 0x1cd423e813b085e 0x169c39787050e4a 0xec01681e70b66 0x13040e3855d00be)))) (q (q (q (w 0x12c042856f0592 0x4e27180130092 0x7d2016c25707b9 0x8040fa403b8456) (w 0x7541038170807f 0x27c32e840e8093 0x12e13f80ff0146 0xcfa02fc20f0675)) (q (w 0xcc40fa4085841e 0x27e19581f4810f 0x7d2061c26703e9 0x6b40fa40c7844a) (w 0x36e0cd81f481a3 0x7d207fc32503e9 0x144c0fa4115865a 0x53e28081f48277))) (q (q (w 0x7d20a8c20f0679 0x83c10441718a36 0x64e107826c8307 0x7d2037c20f00dd) (w 0x80c0fa419b866e 0x1ae03581f4835b 0x7d20eac20f0a39 0x8140fa41fb8a0e)) (q (w 0x1ce107807283ff 0x7d2100c21f03e9 0x213c0fa42038fa2 0x81e3d181f4840b) (w 0x7d20d7c1af03e9 0xf4c0fa42098f7a 0x87e44581f4841b 0x7d2034c06903e9))))) (q (q (q (q (w 0x83c47c42258d82 0x8ce10786d88457 0x7d2105c20f0415 0x19c0fa425791fe) (w 0x6860d081f480cf 0x7d212ec20f12cd 0x89c0fa42678f9e 0x9b624181f4844f)) (q (w 0x7d213dc6cb03e9 0x1a940fa41d983b2 0x8a611481f484ff 0x7d2082c10503e9) (w 0x21640fa42838fca 0x6c60d881f4850f 0x7d2145c84b03e9 0x110c0fa42a19152))) (q (q (w 0x7e107801e8593 0x7d2098c20f0261 0x1c40fa416782ce 0x36e06d87c680e3) (w 0x41614181050015 0xee12282410075 0x99c14d80d10015 0x83e13483c083eb)) (q (w 0x9063a682230e7d 0x1242082c0ff0209 0x90436742458ac6 0x34414d42418e2e) (w 0x80c00540d1817a 0x1c62068c33301a2 0x1fa4148420381fe 0x99e088855f0d92)))) (q (q (q (w 0x9a62b782cb0f75 0xfda192c0ab107d 0x168c29587a90b2e 0x20641e0432b8b3e) (w 0xcc621e83c0865b 0xcde18083111201 0x1bba067c0cf054d 0x8141e042a78482)) (q (w 0xcee06185da840b 0x38210ec21d0e69 0x1f0a19ec0c50146 0x9fe172829704fe) (w 0x108a15ec0a30579 0xcfe0c284f90646 0x18a2178c12905e1 0x237a0bbc17704e6))) (q (q (w 0x143c36b434b84a6 0x16cc36d85b51112 0x7643e1434d8daa 0x3fc0fa41d98542) (w 0x996132864e86d7 0x103a1b8c5b51111 0x83400542f185e2 0x79617381e4872f)) (q (w 0x20121cdc42d0065 0x61c18643ab8ac2 0x12e4294430d8fc2 0x1d344328720878f) (w 0x2dc06843d38d9e 0xb26164834c81a3 0x1fda05dc0bb0699 0x15c1f543db899a)))))) (q (q (q (q (q (w 0x15e45e80fb01ea 0xd3207ac4410699 0xfa618e83dd89d2 0x22121f5c0690699) (w 0xc441f443f1898a 0x165c012803a87d3 0x2e4035826d080a 0x1a404f82170016)) (q (w 0x2c41a640258882 0xc2401288ba8077 0x1e2c0ce800a804b 0xd32058c2270362) (w 0xa342c840b982b2 0x85e23e856882b3 0x159c08882d10369 0x89e3b18744836b))) (q (q (w 0x1bba1fbc3f30be5 0x1a2c10e44158b66 0x3ac3a583e0885b 0x6a60d482988887) (w 0xd9c46985a70ddd 0x77c1588519043a 0x13c221839d07c2 0x1b0c01b82b900f2)) (q (w 0x242a027c6e10dbe 0xae40278061003a 0x228a027c6df0d86 0x12d2030c6df0572) (w 0x1f40f082b10492 0x5721b3c39d12c6 0xd9c39884438b6a 0xdc15c804f00c2)))) (q (q (q (w 0x13e37086df0d86 0xe34030c4d10775 0x15407d8731012a 0x1b8436180b3009e) (w 0x5421b3c2b90dbe 0xac40b0835701d2 0x11e40f086b3022e 0x258c03e829911c2)) (q (w 0x2cc02a80fb06ce 0x1b0c01b82b9000e 0x15602786e10dbe 0x2384202843f02a1) (w 0x92432884b5075a 0x13c43888bd06ae 0x1541f081df0562 0x1b7c37086c301f6))) (q (q (w 0x239c2d440b38572 0xdc10e896302c2 0xf840ef80b30232 0x1b8436180fb00aa) (w 0x2392059c2b90dbe 0x1b0c36f80b30d66 0x1b7c36180b70dc2 0x19441d784b48167)) (q (w 0x78415883e10492 0x13c02a80b30fa6 0x1b7c36180370572 0x16bc10e404f8dc2) (w 0x1b0c02c87af00ab 0x16d418140b38dc2 0x24404785450b3a 0x137c2d7821d0256))))) (q (q (q (q (w 0xae415a80ed0562 0x2cc02786c30dc2 0xad415880eb0352 0xae437086df0d86) (w 0x5ac00e83e08123 0x1b0c47286de803b 0x24400e80b70dc2 0x4aa00ec6c30dbe)) (q (w 0x11e41f0816b0886 0xae4361801d01f6 0x24637085af043a 0x24421e85310dcd) (w 0x7407d88bd06c2 0x87437086c30572 0x1b0c47285b50b5e 0x168a048c6df0dc2))) (q (q (w 0x22f4202836108d6 0x1acc00085b506fa 0x87404886e50532 0x6a437486ed0b5e) (w 0x13c00e82b901f6 0x2dc36f86c30dc2 0x1b0c3b786df0d86 0x13e33086ee803b)) (q (w 0x1b8c2da86eb0829 0x2ce01f81668123 0x1bba08bc6930e1d 0x2282095c70f112a) (w 0x58625c856b0abe 0x1f1a0efc5270441 0x63400b41e192ca 0x12e42af875f0916)))) (q (q (q (w 0x5e35b872308fa 0x8861f783fb1061 0x1742a284ab03f1 0x65626983f3032a) (w 0x25b2124c3f30a89 0x6f408c42b5898a 0x21341a086650c36 0x87424f860f0eea)) (q (w 0x11741b185a48233 0xd9e06c861086af 0x132c1d6c6fb0e7d 0xeee0f184f2875f) (w 0x3ea1f0c4290605 0xd3202cc05902ba 0x10bc02c40fb8246 0x48e45a836480b3))) (q (q (w 0x1d5a04bc0970a7d 0xf721fdc32f0b66 0x224c1a644438156 0x112e01f87dc888f) (w 0x1e9a193c3270699 0x114634583f3108e 0x22c2229c09f0699 0xb3c10d44599182)) (q (w 0xb3e1a182a48437 0xbe21dfc3bf11a1 0xfbc45b42f986b6 0x43c032810088c7) (w 0x19c10240658216 0x4b4059807c80cf 0x1354035812104da 0x59a059c06911ea))))))) (q (q (q (q (q (q (w 0x9b40358121025a 0xc5418088f509aa 0xd34188830900d2 0xbd4033410b8626) (w 0x484085806909aa 0xc0447a84d500d6 0xd341848069062a 0x59a033c3110626)) (q (w 0xc0403484d500d6 0x19c47981ff069a 0xc4418483150626 0x4743d483688217) (w 0x1dc081835905f6 0x23cc0ff810b00f6 0x23d426a806b00ce 0xc2403483150602))) (q (q (w 0x19e189834d0622 0x19a035c26d0015 0x7ec1b84067866e 0xf040b885c48207) (w 0x107c48a41038206 0x61c32681b48217 0xfda087c56100ce 0xa442bd873f0972)) (q (w 0x147c1e383ec823b 0x1c5c0608647121e 0x172c3b6800d01c2 0x1a5435086730c2e) (w 0x43c37780c3023a 0xb3403381110216 0x16cc0a480ab0ac2 0x16d437d85af043a)))) (q (q (q (w 0xf1c1ab87b48217 0x15ec08e87170dde 0x245420f85e9021e 0x42c1c487610d2e) (w 0x16d42d7821d0df6 0xb3403381110b66 0xfec0a480ab0ac2 0x43e20f874c8217)) (q (w 0x165c103821f10a5 0xfcc12f88ad08ba 0xf1208ec4410852 0x1a5423e874d03a2) (w 0x4442b0873f0522 0x1afc39c80030bf2 0xc10f82868007 0x1a843778617014a))) (q (q (w 0xa440c3818f02fe 0x9c408e873f12d2 0x158416680670222 0x154081810b069a) (w 0x112c2cb40038b66 0x27c03484d504da 0xd3422080030e42 0x16cc02a81030216)) (q (w 0x52001c3fb0b6a 0x191c25c851f0762 0x16bc10e835b0d16 0x1afc0c585610222) (w 0x3bc39082bb0e2e 0x15642da86fb0b66 0xc16683fb036e 0x1d3434b86a900ce))))) (q (q (q (q (w 0xe2da86fb0b66 0x12dc25c84510439 0x15ec2d7873f0dde 0x4440018291036a) (w 0x1bec2d98561059a 0x165a001c3fb0b6a 0x8741f988ad0ae6 0x16bc39f86ef096e)) (q (w 0x1a5c14881b50af6 0xb3408880030ec2 0xd3422085b30ac2 0xfec2da86fb0216) (w 0x16cc2da86fb021e 0xc49883668007 0x2b40c488168207 0x27c035410b80ce))) (q (q (w 0xbe438b406980d2 0xb3413e88af0e42 0xa04042821d0ac2 0x16cc197834d0b5e) (w 0x1a5c3fd867680d7 0x24c439f806b0ec2 0xc2b082cd0222 0x16cc19785af043a)) (q (w 0x1fec11286ee80d7 0x16d4498873f075e 0x79c0c840858af6 0x44139867703ca) (w 0x39c39087171262 0x9f445788170512 0x1a8430b85cb014a 0x16bc10e806b010a)))) (q (q (q (w 0xa041a680ab0292 0xb3406c80670222 0x40c00184870ac2 0x16cc19787390d7e) (w 0xdf448287c08023 0xe6412b83a70e42 0x185c1ec874d054e 0x21434f85f50d42)) (q (w 0x44416685610206 0x1cfc02383af0022 0x79c173832f0b66 0xc49880d90502) (w 0x1a40ad80b280d7 0xe4a034c441013e 0x1d34132806b015a 0x207c2d78173043a))) (q (q (w 0x1cfc03487210f82 0x1ce435f84871262 0x29434a86730022 0xcbc04286a10c2e) (w 0x44400181030b66 0x16d4166856100ce 0x1a54081888e80d3 0x24c439f81110ff6)) (q (w 0xb3419785b30006 0x8ec33e406b8ac2 0x11640bd855906ea 0x37406488170512) (w 0x1ce435f806b01be 0x18c434a8673097e 0x185c0858067014a 0xb3408887fb0d42)))))) (q (q (q (q (q (w 0x1cfc021856100d2 0xcbc2d980031262 0x17d43a68399074e 0x4443fd84bf0d3e) (w 0x1cfc0818561059a 0xcbc2d980031262 0x1a433b805480d3 0x1561be80031262)) (q (w 0xcac0b987c10e41 0x1fd41e7844d093a 0x1a5435081bb0c2e 0x16bc10e86770ff6) (w 0x110439f80550e9a 0xcbc00885b51262 0x4442b080030b66 0xd141ba4003859a))) (q (q (w 0xd1c07e401184a6 0x1a62cb834c80ab 0x1e7a022c045037d 0x140c279406b8856) (w 0x27e1658712810b 0x72052c37d112d 0xb6404f401d85ae 0x2b627f87d4813f)) (q (w 0x1eb2059c0bd119d 0xb0c30640dd84d6 0x39e16883aa81bf 0x15c207ec2db118d) (w 0x15ac3fd410385b6 0x4762a9829e8217 0xc32090c42f0429 0xb440bb412d8ace)))) (q (q (q (w 0x15e170805682cf 0x1282067c579019d 0x9dc16741718aca 0x5ee15f876682ef) (w 0x1d0202ac30700a9 0x109c2464189897a 0x6de18f85bc8323 0x54a0dfc5750761)) (q (w 0x96401441538abe 0xb611a802c8053 0x92025c0c50095 0x107c13440258456) (w 0x1161618044818b 0x520e8c2c50e29 0x12ec0fe40158ace 0x7ee1ad821c83cb))) (q (q (w 0x8720fec59d0439 0x149410e41ff8a52 0x856295821c840b 0x872112c3630439) (w 0xd7c10e422b86c2 0x94e1ae821c846b 0x87212bc52d0439 0x169410e425988ba)) (q (w 0x9962d0821c84bf 0x872134c5a30439 0x166c230421d8b3e 0x2be057834c84d7) (w 0xd32136c3350699 0x56c1a642738892 0x5560aa834c82b7 0xd320cdc19b0699))))) (q (q (q (q (w 0x47c1a64087810e 0x1ce0848072823f 0x5420afc10902bd 0x42445c41518212) (w 0xa1e0ff853e8213 0x10ac39281470d91 0xa4618f84130852 0x2fa14fc4df03fd)) (q (w 0x11cc09987b5104a 0xaee1f988ad09ba 0x147c0ff847d037d 0x150c14f8546857f) (w 0x99214fc42908da 0x53c14542c3842a 0xb3e3da83b6859b 0x1ed426e84630769))) (q (q (w 0x87217ac07d09c6 0x95c07841a38346 0x10fc146858e81e3 0xbe61398592851b) (w 0x87217dc19b02b1 0x164a186c51f089a 0x4e4134419b8336 0xc4620e882a8273)) (q (w 0x2ce059887b0f41 0xc4e01d80f50809 0x1e8218ac1fb04c9 0x10741d3431f87d6) (w 0x249c04b432b8732 0x8f40c94097899a 0x80648f85410402 0x1c6417985ad04c9)))) (q (q (q (w 0x1c94210862904e2 0x131c0c3820109a2 0x148c2c880970e5e 0x111447d885b015a) (w 0x7c437d82d103ce 0xfcc0498544815b 0x106c39284d1115a 0x16c40ff82650e56)) (q (w 0x131c0c3822f0b4e 0x7c6056873305a2 0x13d40f8896b0e5d 0x1cbc26381b683e3) (w 0xf4440d814f09fa 0x2b439982d10866 0x91c35c41f183e2 0xfbc1ce807d1036))) (q (q (w 0x6da100c3f307f2 0x150c14580930392 0x131c168842b0402 0x7fc10e8265027e) (w 0x7fa0e4c5b10b4e 0x13341df80970b4e 0x964100853e812f 0x169c0ff821d04ca)) (q (w 0x72439784cd012e 0x25e056873303e2 0x185c142844311ed 0x4440c381030d42) (w 0x2b4399410385a2 0xa4c36440ad8b62 0x6f426684b28393 0x25c36481810806)))))))))) (q (q (q (q (q (w 0x1d2c3d041818e4a 0x38c3b680c10e26 0x2ac18f42018ac2 0x193a0d8c1b10402) (w 0x6c438c830f02e6 0x185c2e586090302 0x4442b088550d42 0x7242678725008e)) (q (w 0x79c14082e703e2 0x80616880970d92 0x9f410082c90e65 0x18240c081b10e32) (w 0x215435086170b96 0x7242678725008e 0x1b2416885610222 0x79c140809705ce))) (q (q (w 0x74a056c1f1015a 0x2574201828f0462 0x156413a86090d52 0x1a8434b884502ce) (w 0x99c2138969008e 0x1b2416887230d6e 0x1cbc0c384c7012e 0x1aa400a4167815a)) (q (w 0x5635086970c2e 0x158408886b706a6 0x1cbc263818702ce 0xb4404b86c9015a) (w 0x59e26888a4815b 0x113439284291021 0x6ec34f840d0a92 0x32c2b785e70bda)))) (q (q (q (w 0x7fc2584181883e 0xa8c1cc81bd0363 0x1a5437187750d7a 0x1c941ce8549008e) (w 0x1cac20f80cb0ade 0x13e413084d08393 0x7f40828545059e 0x3940e484291022)) (q (w 0x107c19287050302 0x1c4c1a0872b0196 0x56c04a80930282 0x1f40ae86c9013e) (w 0x1cbc0fd823504a6 0xd5204ac6fb0e66 0x19520aec5ad0df6 0xb84011876501d6))) (q (q (w 0x1cca075c93703ae 0x180c0f441818df6 0x1861f9806083a7 0x9940ebc1fb02a1) (w 0x1bec40d84ed04a2 0x3d42d381f187a2 0xae437188db127a 0x80637d801d0e66)) (q (w 0xf44100814f1035 0x2dc10d4201803a 0x1ec02b801b0f42 0xae406987bf02ae) (w 0xaba118c42b0402 0x16cc40d423d91ba 0x1e9213ac14f043e 0x11a42338275003e))))) (q (q (q (q (w 0x80411887b507a2 0x13bc40d401f8572 0xcc299821b0496 0x1ed41e880ed03f2) (w 0x76c15c8231047a 0x169c3a140ed8402 0x14d412f824b09de 0xf4407686fb0606)) (q (w 0x76c00f82310f6a 0x93c03e40ed8402 0x7c11880ed117a 0x169c115401f8856) (w 0x86c39980eb00ae 0x7c10086fb0066 0x7740fb401f8856 0x253c39940ed89a6))) (q (q (w 0x7de19c870483bb 0x7c0ee87e90b66 0x24ba00fc2010df6 0x4fc42141dd87a2) (w 0x134c10e826508d2 0x14c15c892283f3 0x55c23888428463 0xb1436342318462)) (q (w 0x8c211ec09f0d92 0x7c100823d0856 0x11bc05a80f68463 0x14e11e80530572) (w 0xae4181813d0035 0x8f4029842b047a 0x8c429c801f0402 0x14e10d882c8037)))) (q (q (q (w 0x2a05ac6fb022e 0x6c10082b9032e 0x1cca00dc01f016a 0x6c11e40b59276) (w 0x6e1e88175003e 0x1b3c3ab810f08fd 0x3de13b80c4803f 0x64c04783ff00c1)) (q (w 0x874257823f08ce 0x23e1f984d10a8a 0x17ec2dd80cd039d 0x43e0dd8681081e) (w 0x1a541c0823908b6 0xe640df816102ca 0x106c40387950002 0x7e423e856b0e9a))) (w 0x1afc39c873f0dde 0x244c00d84f50b66 0xf440ea84ed09c2 0x18df6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,39383004311747713619785180016338640936),(1,4362510361),(2,15369412773),(4,4612149944718035689517),(5,1327236),(6,1387210943368503321),(8,792301272401087145672169562144),(9,60480052191273),(10,7646725942632884655588061114302470),(11,7221102350691475307071520190603282),(12,2353017036080757964170407656497157),(13,130306959736889),(14,11274821689),(15,5111731766721891504571638295666729),(17,11074183232),(18,1135025859796115509),(19,6641589058989466239028),(20,31133566489232894696235053),(22,311994441502340579984106831878),(23,13208400238713586335751),(24,118759403888793),(25,972878136974057625),(26,100617462030484),(27,824258248886706329),(29,10268876828),(30,732891635790277062173288349721),(31,102816082649132),(32,693273020434064475570141577233),(34,732891939128613180793608806417),(36,1058442131042238627),(37,292180448849430019954954149907),(38,21762362033678585266511876),(39,16912810024),(40,7969817698090406297748),(41,100067638190133),(42,94905178138068790072827933),(43,65288746551240207293907040),(44,7416419864085248745568),(47,1135011022429913133),(48,7969898771128894931040),(50,25942836127355588952794822908137608699918113996806),(51,4362575925),(52,95668316930076),(53,990899682308989024),(54,11437373172956055117849),(55,918813498284212269),(56,12148056108),(57,918811848412078109),(58,1823983139865886726),(62,11678236816),(63,11678236689),(66,1139541563380900010),(67,103915995889692),(71,589326259267722510758602080301),(72,1376296),(73,12819243169),(74,564567155881710707765119025216),(75,5645163088905513639977),(76,7221072669752793914038463840911396),(77,103367511405016790553763859),(79,12214280217),(82,7969898756285487906885),(86,459402350390845481),(87,99516071190556),(88,125908912963628),(89,824258248953757760),(90,138550679928889),(92,88520954478620),(93,12147925020),(95,15705120965),(97,11879653420),(98,35062686083438833786306585),(99,103915728445484),(103,93694961046367352297766943),(104,139100368871468),(106,10403119255),(107,12215107735),(109,108314043392044),(110,129755862343825),(111,11437445232199628939305),(115,1387141124380270633),(116,9334795684306259968096),(117,824251650810224704),(118,6789226074625289781350),(119,11363649245406799765549),(120,1058455874735947878),(122,14831845404),(123,35062686083438834054783001),(124,130857521430630),(125,8117414157133011845148),(126,10920801280799883427865),(127,103916399665196),(128,2150123604822501335320604474130436),(129,30528955901883051371995161),(130,12550840364),(132,851282596234371101),(133,13872474017616106029081),(135,37729103360975762404858642450275427388150039756804),(136,974901),(137,1941733),(138,139100906020908),(139,16912908340),(140,581869903353959139678580285481),(141,1071985369745326144),(142,108202698242185890940477463),(143,8117288053044910587932),(144,999909629873037408),(145,7047494005754304946334),(146,1139541012684210204),(147,99135754568056224639819793),(149,49186547456971201120809344757481709576),(150,93094150754016218652680221),(152,37887075134480309149838162207525896237),(154,1135035763789889632),(155,16980082752),(156,104464007544929),(157,15906480172),(161,2311091582478672528854426255300722409159078514342546702342),(163,309515538445246090846027489305),(167,15906725932),(168,1135011022428807197),(169,35667112162822690261368868),(170,88521357131804),(171,88521357598816),(172,139100837904428),(173,88520417607708),(174,1040448),(175,725166411626971165),(176,3984960646214125551652),(179,1071986467175972960),(180,15237474508084322050083),(184,93091900048576693099798548),(187,93696104744501571624558630),(188,107598678076773038303813667),(189,93091900318792670742028313),(192,8322285632),(193,837765199679471661),(196,287233222680611883879655383081),(200,32644723700693638750437401),(202,60755311630180694562226272),(205,139102985224220),(206,125905155678252),(208,6936795526362976911404),(209,130854702530657),(210,125905424130092),(211,99517145063468),(212,1031425481885515816),(214,102815814148140),(215,1044961020786155564),(216,891805646093008998),(218,1693408991134523433),(219,309516445619311713928253644841),(220,846818388839539144148914872342),(221,3383639),(223,35062907516445105695825976),(224,9297978736455878959163),(225,905323042246492313),(228,4056793912147972408383513234186249),(232,2393611566453098093047441747419172),(233,125732122414916735919767588),(234,9298226494919463764013),(235,76169374143238738398257181),(236,842272647462830124),(238,15906676957),(239,129758144225455),(240,887313592546156709),(241,100067035119783),(242,3991994021428528507722167613644032620240584720),(246,27038940069582819443830034803662372305639823179780),(248,39382862243267789245495147967719776285),(249,124826203092717423957598263),(250,103366240927788),(251,100616655863860),(252,8781645567520584548448),(253,105015911309438),(254,131406606360702),(255,16040050790),(257,851279839670779948),(258,16040943742),(259,11879563308),(260,15369281580),(261,131403116503085),(262,855787295844098092),(263,130857588367404),(264,98964368785460),(266,16040452222),(267,891813342875525219),(269,12080128057),(270,15973728382),(271,15905816620),(272,8117540282663536279648),(273,3800421132487614603289),(274,105015642677374),(275,113944984993212408256503828),(276,125905088454700),(277,105015642808446),(278,12080128052),(279,267426484283590772382398586916),(281,1135006066506440749),(282,105015911112830),(283,8227770331061922897976),(285,108203214755541699262930991),(286,12215058489),(288,76169706153089825214619689),(289,125357748953229),(290,107599010100150317097713700),(292,1071984268153323616),(296,103366442524736),(297,105015911243902),(299,131407411134566),(300,122606217838688),(302,1026913078312542245),(303,130856783429758),(304,68914970508649153268547629),(306,15973466238),(307,13872636146103179804725),(308,14899724414),(309,14966571135),(310,139100905971740),(313,16980353052),(314,15906471980),(316,139100368404524),(317,1071986465028489260),(318,1387141124380139545),(319,6936795526364050685996),(321,102816484991020),(322,11363464596172608667668),(323,1062977069367935078),(325,1071986467646193708),(326,139094663888940),(328,65588837855028403333668909),(329,5973213209),(330,10201079832),(335,584376615542642758377242869856),(336,842272647463206956),(337,11437260579666835849238),(339,76169706153098623186862183),(341,2089338271804474187570574700912676),(346,113643380997849625827811384),(349,71636972352447244456501344),(350,693273021577830162134544310280),(351,72237966823953755946950712),(352,767558491764084351127427366959),(353,12752117886),(355,107599010100150317097525289),(358,1071985917890379820),(359,1071971074013733022),(362,125907571744937),(373,11584834534455803985946),(375,11585001168741595570202),(376,3813598950869927821146892419640266068788297794),(378,61964864630086630942498912),(380,16980082716),(381,139092516241436),(382,16980025388),(385,999917878492004448),(386,1135009365041324077),(388,138550947848245),(389,2693490376279687766041),(390,8456626271),(391,11363757331797856657444),(392,693272718829866438707034357768),(393,972885281919991836),(394,130854434562174),(397,1135006066506440733),(403,103916399665180),(404,1139514621720789050),(405,812120101642940573180854738952),(406,128657760387168),(408,15705284704),(409,139100905971756),(412,12282405033),(413,1062960024320213036),(414,693273021577830163784080236563),(415,1032479775533247787902085439517),(420,19275915559573570128121376235560943661),(421,732891939128577147048250646536),(423,1032478869355459474338089418789),(435,13422501913),(437,102816485113900),(441,14456693229382109350876470473903882244),(445,30529029805961730265759748),(449,1459208065542299652),(450,1459221259950268420),(455,15705350341),(456,990910679035879557),(459,855787295843844140),(461,905324142563500185),(462,1638599),(463,113643380997851275766202393),(470,109959485063240),(477,8781713157802637459623),(478,1540287703718486089),(479,15571132621),(480,1917132),(484,130857589080240),(485,16980222149),(489,767598993546444902812659154999),(491,16980074540),(493,15772459110),(494,16979066908),(495,941364485729419361),(496,999913479975731296),(497,1024086),(498,7969822202241668554888),(500,139092314988589),(503,14027432032),(504,30528623901022121380716589),(505,14027399264),(506,8781713139110066520108),(508,14026940512),(509,15301640257),(510,127558718529717),(512,6287839157883098720849212251455526),(513,10920801276951391404057),(515,1474679),(522,138549739921448),(524,693275741660924309344107044884),(529,1032479775680835256241600561188),(532,14564270176),(533,14563876960),(534,12751716454),(535,119310501748832),(542,14832738400),(543,16980353120),(547,16978903068),(553,103916398542876),(554,274842637989806587797473214468),(555,13208332683067693391913),(557,1648386740300103726),(559,14966571105),(564,122610379268192),(565,122610378874976),(569,999920078052524128),(570,999920078052130912),(571,999920077515260000),(572,120959769190533),(573,990910679237263456),(575,32644797613786116519206953),(576,31435797948630255207292957),(583,13134568226422339960868),(589,15571132580),(591,11363649245956488470569),(598,130857454583910),(599,130857454321766),(600,1071965574308085862),(602,130855172620390),(612,732891031327367254858969456648),(614,15638241382),(616,15638012006),(617,15637749862),(621,3837319117087835594788),(623,1049464070926041191),(625,1630311),(627,107598382910851808959569965),(632,309516143387694676285791215654),(650,2072796),(657,16040943718),(663,8782872687961408054393787048599588),(676,13872483023715849142297),(680,130854165962854),(683,1139536612490215479),(685,19608465940005286728449907341566296086),(699,2474741204868184376578898745770025),(705,94904624722236330264117290),(733,14647012050793696116740),(735,15089733908562725355524),(736,1841997538375368710),(739,3481897),(740,1783450743219552262),(741,3547417),(742,15237560108917600305202),(747,29017208385589903601303558),(748,4280108547545120710712),(749,1062960024790573152),(750,1139514621720789020),(753,3481959),(757,3449113),(758,3514649),(759,309517654655852345188011106340),(760,3547421),(762,3514697),(770,3449129),(771,3088681),(772,3547433),(773,3547437),(776,13423018073),(779,3547445),(780,881448370804924730888379801641),(782,2941239),(783,11474406286987721490454),(784,3547447),(785,3383611),(787,3547451),(788,31435318207184098948431908),(792,3547457),(795,3252549),(796,3006789),(802,3449161),(815,130869466852459754039721992),(816,11275313192),(817,3514721),(820,22972247214591635689095172),(825,3383655),(833,732891636823294734149783724068),(836,7416383839136856023180),(838,129208186880102),(840,12215083159),(844,3449209),(849,103366241099924),(851,3416445),(852,3416421),(854,93694961032856553415655449),(855,16980484140),(856,4612127403630221762580),(860,129205905178726),(862,15237406969484752117785),(865,11275534393),(870,881448370804924729788666847273),(878,851279843697311788),(891,1139541011274989612),(893,2072672),(900,13134604257418583777347),(910,12483207226),(911,2373296965874916321722687740518422),(915,163421989087109479419942584324),(918,13909308950722971746326),(925,130855172096039),(926,125357748199527),(929,138554170245244),(931,101167217844377),(935,125357748199465),(937,1031424932129742981),(938,129208187142246),(942,12148088997),(944,3416373),(948,262470491963644302907209203716),(949,105015844192401),(952,3481957),(953,138550814343285),(954,3383607),(956,3088695),(958,11363757331797856657428),(961,101167217803417),(966,129757741351061),(967,93089354384378223936118804),(968,15237474524030059462678),(970,13872474017617045692472),(971,12215189561),(972,125906699329684),(973,833265447134036008),(974,7416419879478747119752),(976,10872717376),(978,855784545856987280),(981,833258850064269364),(984,97318120980524),(985,127558181585072),(986,11879653534),(994,101167217844372),(995,13221798050),(996,14966800539),(997,15237690705058577702985),(1001,905319193217540233),(1003,12148088985),(1004,6510288960),(1005,1031445275444060308),(1007,824258248953856152),(1008,102258474131485),(1009,93469495549991),(1011,31435318207185748417224740),(1012,10201014325),(1013,16980344941),(1014,13134568225872584024105),(1017,1603340847884836900),(1022,93091014604860055328497693),(1023,35667591683584768331816985),(1027,3800484190580187267110),(1028,732891937394506636878170759173),(1029,12618036868861905264713),(1034,103366442524825),(1036,122060287877216),(1037,15705145408),(1039,93091568047717962198982676),(1040,2353026940205645760928668862193700),(1044,5679545161548999289758971408359432),(1047,14351864145614343290884),(1048,990910679035936864),(1049,262473817026188621641226010630),(1050,14610114065644726198278),(1051,534852968530387177594783252633),(1064,2072813),(1066,113643380997842478062567465),(1067,89464347826477860678582277),(1069,16980484160),(1070,93696104717478324525588505),(1071,89464347826477860678557704),(1072,3800484190580187258921),(1073,732891937394538163725098360867),(1075,16912908405),(1078,34439041093239171465292842389228192041439504703524),(1079,107598678072269438676475945),(1081,15906717917),(1084,693273020434064477219677478917),(1090,31435797948633004120645677),(1096,129204898570342),(1099,7969898771131109802080),(1100,257522661221276436268543426585),(1101,12618469227620675027031),(1109,990910678767501408),(1110,120959769247840),(1113,2393611566755329507414853835604004),(1118,95668317397088),(1119,138551887888473),(1122,1134996176808091772),(1126,8322285654),(1130,86),(1132,15301845092),(1133,12080062505),(1136,846777347407552660),(1138,824258248618221716),(1140,10604470301),(1142,1026932878649893029),(1143,11437373172956055093273),(1147,16912228416),(1149,139103926198336),(1160,1139539913710534820),(1161,16913301621),(1176,1876169),(1177,65288783422205408773832849),(1179,89070710726720),(1180,113945095817803035383988232),(1182,12214280233),(1183,15237474524030059487254),(1186,138550679871542),(1195,124522606299482950872514580),(1197,124825944703176458405077017),(1198,732891939054749636707565772808),(1199,693273021577830163784214454280),(1200,13208332681419566948390),(1207,930991360187540774315549524024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471449,get4 s2471449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e422d818d021d 0x6fc0b081650d2a 0x106c40387950732 0x7e423e856b0e9a) (w 0x1afc39c873f0dde 0x43e00d84f50df6 0xe641bf82f10bb1 0x1c9409ec56d0836)) (q (w 0x122c384858d0afe 0x1a5c0dd86a90d4e 0x11f427084f50d2a 0x5943ca872482cb) (w 0x244c00d84330e7a 0xc8c37d83d103aa 0x5940fc86e282cb 0x1384276810f0002))) (q (q (w 0x1bec48983d103aa 0x6000872b01ea 0x4087c8d90ead 0x15fc09e40018df6) (w 0x15ec34a81bb0afa 0x4f62b684c50836 0x61e8800104e9 0x25ba0b2c3d104e9)) (q (w 0x236419f86970b66 0x244c00d84330ada 0x59407a80010e9e 0x102a0b2c3e30df6) (w 0x11340f5848f0746 0x6f40dd86090d52 0x1a543508697043a 0x106c23f857b01e2)))) (q (q (q (w 0x13b40c2874d0ada 0x1cfc3a1821f0eae 0x13d4000874f02ca 0x1bec489801b07a2) (w 0x8ac132400183ba 0x1cbc16386e282cb 0xc8c2c685b30aaa 0x1d5c30c86ee82eb)) (q (w 0x1a5c35486a702ea 0x43a0bac9130af6 0xfec397410f88fa 0x9544108716831b) (w 0x10020c9c1850b66 0xc8c0e384570bde 0x19cc0c987330e26 0x61436686670eea))) (q (q (w 0x65e2b68913031a 0x20dc344802100e5 0x594235825900fa 0x43c0278197043a) (w 0x10cc21780f502ea 0xfcc00d83d109ea 0x53c2b686fb03ba 0x137429d84b710e6)) (q (w 0x8600084d109c6 0x98420a85b3003d 0x13d426884dd0042 0x1bec0ee80010036) (w 0xf82010c873029e 0xb3c12c825f0126 0x151437d83f3009e 0x74a027c00107e6))))) (q (q (q (q (w 0x16cc397825d0846 0x23c000407383ce 0x1cba047c1e7029e 0x130427880730632) (w 0x1c1416f81f080e7 0x98438981b701ea 0x1cc0e385b30e5e 0x79c00d84f50866)) (q (w 0x9643e940738982 0x10bc10e81650772 0x1d5c00f87330326 0x13c04784e300e6) (w 0x1bec489801b09ea 0xfcc2a2824d029e 0x77443980210002 0x6c1f1874c8037))) (q (q (w 0xfcc3d9401b8df6 0x6c29b85330002 0x6e05686e28003 0x1cca00fc5a70001) (w 0x13e37d80218b5e 0x1bec000801f0041 0x5bc18a81828003 0x3c427981df03c6)) (q (w 0x13c0fc816704ca 0x1bec21e87430a46 0x9ac0fe40218002 0x13e00083030a86) (w 0xce05a80330039 0x3ea039c3390e2d 0x21c0fa408f8486 0x138c43640ad8176)))) (q (q (q (w 0x10fc0cd40b588fa 0x23e047831281f7 0x132201fc03f05ed 0x11c16d85490c0e) (w 0x95c1dd84b4821f 0x1c841a1873282df 0xc385417587a6 0x70439041938e56)) (q (w 0x66e0ff821c832f 0x6be26b838b035d 0x70c3ce812f01ad 0x35e171805d0736) (w 0x15a097c34104c9 0x94c01f41c182ca 0x70e10582b0807f 0xbe20e7c22b0561))) (q (q (w 0x7ec15941d384da 0x77e102831483bb 0x1aa02cc05900f9 0x2dc47282df03c2) (w 0x15ec3bc82a883c3 0xb2c2b7841f0196 0x147c00981fe83c7 0x3e607c84ae83d7)) (q (w 0x117a027c04f08f5 0x7c6132821d044a 0x3d4215803b011d 0xb8449987a4811f) (w 0xfe01f807c83f3 0x7e20fec22b0f49 0xec21580570456 0x1f2c0ee41f98172)))))) (q (q (q (q (q (w 0x96405f88368403 0xc541348215040a 0x82e1f9842f03f6 0xf02090c2590241) (w 0x53e0a782318276 0x7c11cc2bb112d 0x11da11fc33b00ba 0x94c161424b84b2)) (q (w 0x1c12135c07d049f 0x8140b24275815a 0x114c083811e82cb 0x11d4047824304b2) (w 0xec07a80b9115a 0x164a083c42b0626 0x93c3e4426d84da 0xfe412c811f00fa))) (q (q (w 0x22b423d84750486 0x3d401d842b0626 0x1bec37742438172 0x1c4c0368192851f) (w 0x1dd413283150682 0x58434a830903fe 0x1c941b382670322 0x206a036c2810d92)) (q (w 0x854166828b0276 0xfcc0aa815b00fa 0x9aa0c8c0f5115a 0x11ec23a83f904b2) (w 0x1ffc1cc819a84d7 0xa7c0c9847707ce 0x66e0c6855f04d6 0x66c0aa815b007d)))) (q (q (q (w 0x3f438c824d08a6 0x1a8430b8609061e 0x1c94036826709ea 0x4440c380f50322) (w 0x90c364818d0502 0x15b4395403f8e66 0x66e0ff855081fb 0xfe07d803f04e9)) (q (w 0xc13ac6fb0d9d 0x3ec05685b30e1e 0x1a8201fc243007e 0x1cec20140fb8a5e) (w 0x15b42a486a10c12 0x11fc0ff872b073a 0x13e40c2872506ce 0x93407d42818d92))) (q (q (w 0x107c268857b0a8a 0x85407e872b04c2 0x22b40aa815b00fa 0x13e407a828107e6) (w 0x131c2af803f030a 0x60412186c9031a 0x8b6001822c81fb 0x11340a9889b0d71)) (q (w 0x1014239837d017e 0x6f421483f30376 0x15ec459873f0d2a 0x1d342b6841f021e) (w 0x3d437d870f0176 0x9542d982750006 0x6142af84c701fa 0x244121818d007e))))) (q (q (q (q (w 0x3f621788aa807f 0x1ac41888ed11c9 0x24f407a80fd0856 0x236c36180af0172) (w 0x7437140af807e 0x13a01fc03f015e 0x22f412c8469040e 0x1c4c0b2821d04ca)) (q (w 0x10ac40d82050232 0x131c219843d036e 0x1c92057c8db0e0a 0x1e5407ec7130416) (w 0x1cac271812d093e 0x19c435486170d2e 0x157c202837d048a 0x2bc23e8187098e))) (q (q (w 0x10ac382832111b6 0x1f8413780fc815f 0x138c35885cd0836 0x1fb40da85890e56) (w 0x18543b087710d2e 0x2bc05082850c1e 0xc840c381110abe 0x2be38288db08fa)) (q (w 0x1d8434b82930369 0x2bc36480ab050a 0x61c46d83210036 0x48200dc1810e0a) (w 0x21840b7407b80f6 0x1c4c3958725073a 0x71c12684f0815f 0x1ec0b38543059a)))) (q (q (q (w 0x81438980af07e6 0x11a4235804e815f 0x9940a880d3018e 0x144472821d062a) (w 0x410280af11c2 0x10ac2c3843d0782 0x63401f801b016e 0xf042bb80f0809f)) (q (w 0x9dc12384790722 0x80c1b2800b0b02 0x36c0fa81050246 0xd0410e82590abe) (w 0x1ac38981eb04ca 0x7ca057c42b016e 0x151438c84d108fa 0xfcc4568093012a))) (q (q (w 0x1a5c2bd841b0e4a 0x13e424786670d52 0x7ac13280af030a 0xdf4263855f0e26) (w 0x634395856d00d6 0x7840eb80708127 0x13c04988e111ca 0xfc00d80b70b0e)) (q (w 0x11a4166404f831a 0x874049c20504b2 0x25621e83c1040a 0x50c0508203052d) (w 0x1c8c35b80470622 0x1a842e5841f0ada 0x8c414540af8196 0x22b42398133059a))))))) (q (q (q (q (q (q (w 0x2bc392842907e6 0xb9406581eb0082 0x172c364841f0e26 0x992020c0950d42) (w 0xa640ff84b5055a 0x66a057c0710bb2 0x2bc05e87a10bb2 0x2be392818d0abe)) (q (w 0x5043ff840901c9 0x1134239847507ce 0x15ec35085cb015e 0x157c263841f0ada) (w 0x2be3928047031a 0x964103814f053d 0x36e2af82be818f 0xe7405780c7043a))) (q (q (w 0x15ec02080950e4a 0x157c263841f0ada 0x6c02786c90e56 0x83a020c03f031a) (w 0x138c1d940af859a 0x2bc10281ff017e 0x11cc099815f011a 0x10a41f9808d915a)) (q (w 0x1a5c19f80950082 0x1cac2b6841f0af6 0x13c36484c70abe 0x20ca04ac18d007e) (w 0x21bc15e848f02f2 0x104023818509f2 0x25421b86b70e4a 0x1a5c35486a10b96)))) (q (q (q (w 0x1cac20f856d0af6 0x131c02786c9007e 0xf52020c18d0abe 0x8141e080bf0276) (w 0x4cc0af8089015e 0x11ca044c8ad07e6 0xdec16380890852 0x22b40a0833d10f2)) (q (w 0x172c354804107e6 0x10dc2bd86a10d2e 0x15b420f84330876 0x157c35b872b012a) (w 0xfc02786c9098e 0xbfa020c181031a 0x13e18a81fb0386 0xf2c11580590729))) (q (q (w 0x3a403581e1000e 0x1c40278151087e 0xa6402880d311d2 0xae421580b7102a) (w 0x63401f801b0d86 0x752003c041127a 0x1843468167079a 0x164200dc1ff09a2)) (q (w 0x10639f83330dee 0x6a028c21f0515 0x13a02cc039016a 0xdc470815111d2) (w 0x239201bc0b705be 0x2dc01b806180e2 0x2562d98006806f 0x1cfc1f9807b00a1))))) (q (q (q (q (w 0x2d637d874d0836 0xe40de801b117d 0x954095868303d2 0x136c30a85c7016a) (w 0x7421581eb093e 0x1bec3878187098e 0x1f9c3f040c7831a 0x22b2069c315016a)) (q (w 0x36c45e873f026a 0x3a637d8205042a 0x1cfc00d84e30131 0x7a420d8039037a) (w 0x171c3b8862912ba 0x1f8412a861504e2 0x3a418a80d3025a 0x61c06387170e9a))) (q (q (w 0xfc37d870f0636 0x1c00e80950856 0x1d0a00dc18d098e 0xfbc1ce84df02de) (w 0x2662a1854107e6 0x1d0c29e88610ea9 0x20641818041073a 0x81c0ab825900f6)) (q (w 0x63410f874d0132 0x2660f5829d0856 0xfcc03d824f106d 0x138c430837d0e7e) (w 0x1d342af842b0312 0x93c45e826a818f 0x10ac0c680c70042 0x1f1c0b580f8818f)))) (q (q (q (w 0xaac010806b0536 0x1c840a8819704ee 0x7ac14e80b7018e 0x26412a818d030a) (w 0x1c04a801d0036 0x1c5a00ec6fb007e 0x6c00e86fb006e 0x9d200dc03f012a)) (q (w 0x862d9801d845a 0x116a01bc0ff04fd 0x10f4202406b89d6 0x26621483c1017e) (w 0x11c20e88290079 0x2261988088807b 0x89403e83f9015d 0xcb2057c2650456))) (q (q (w 0x1d32044c4290112 0x1c5c0cb8277018a 0xdc13f83330dba 0x134407d403784ea) (w 0x1cfc20f857b03a2 0x15bc0f5810f0e9a 0x614263855f0e2e 0x1bec16b827504aa)) (q (w 0x2540108037031a 0x131c2af80070036 0x10201bc0af031a 0xdc10280db0112) (w 0xfc01082790e9a 0x6c04a800705ae 0xa0c1cb4021831a 0x1640f7403781fe)))))) (q (q (q (q (q (w 0x6f421483f30c12 0x15ec459873f0d42 0x1d342b6841f021e 0x614263855f04ea) (w 0xb5c12a86fb031a 0x1c00d80950042 0x1c1478661000f 0x6e0ff827a800f)) (q (w 0x12c2010c56d11a9 0xd040de825f0372 0x1ab40f180cb007f 0x1c4a020c11104de) (w 0xe7406d8041015e 0x1a543ba81bb0e56 0x1c941b384c50a92 0x1c08386c90322))) (q (q (w 0x1c14088818d0abe 0x15c0ed81ce8083 0x1fa4075842b00b3 0x1c02082b900a6) (w 0x92439240418e0a 0x12dc25c84c503fe 0x155409e848a8113 0x10cc000858d0036)) (q (w 0x134c256401b8abe 0x10141be848b08fa 0x6e06d855f0036 0x28400d8589069d) (w 0xc8413784db02e2 0x1a9c35486a10c2e 0x44420d857b0d2e 0x3ac0e0401b8abe)))) (q (q (q (w 0xe7406d801b0e26 0x22421583a10e56 0x1c1402080070f62 0x1c9200dc18d0e46) (w 0x10ac003801b047e 0x14c07580588037 0x1c215801b0572 0xbd4392401b8e0a)) (q (w 0x36c0ff82591036 0x7ec1278269040a 0x340bd8713062a 0x107c2bd86a10c2e) (w 0x1fa43d880890e56 0x444020801b0d92 0x6342af80070e0a 0x1e0a00dc0ad001b))) (q (q (w 0x10600381e70f36 0x83418883410391 0xa0c15087a10142 0xe8439587190406) (w 0x1ab401f81e280b3 0x1dd4065805904ee 0x1a842e586950376 0x157c2b6841f0af6)) (q (w 0xe841ce872b01b6 0xcec00f808c807f 0xfc392842907e6 0x1ec404480b30e26) (w 0x69c0c680410d92 0x6e00d8007001a 0x1d1c00fc3390479 0x1c006801b0572))))) (q (q (q (q (w 0x341468732801b 0x7fc3aa811a801b 0x1d1c003401b89a6 0xc41f88704807f) (w 0x63405c808f0602 0xfa018c7250856 0xc424087050f56 0x1c94262872b0836)) (q (w 0x1c4c0068007031a 0x1bc045847a8063 0x3cc1c38691023e 0x2e401d831308f2) (w 0xfe02e842b01ea 0x60427c80a509cd 0x18543b8805d0856 0xfc389826f0ffa))) (q (q (w 0x1c3d5800d0062 0xb3a01fc18d0572 0xfcc0ff804180f6 0x63401f80598972) (w 0x65201fc031000e 0x1ccc004807b0f6a 0x1c12037c7130df6 0x174215806f07ca)) (q (w 0x340c68031007e 0x1e40fe4031800e 0x10ac01880eb00ae 0x81429f4031800e) (w 0xb3a01fc0011036 0x7fc45683f302aa 0x62c004806d00af 0x2639984f901ea)))) (q (q (q (w 0x10443da83990035 0x12c200dc44d04b2 0x1af41518399037a 0x6ec00d825f0682) (w 0x152406d86950eea 0x107c2b78725073a 0x2a00dc72b0196 0xe3405f807d0092)) (q (w 0x10140aa815b0eba 0x2ec00d8429115a 0x1c0c680090e0a 0x8f438986c9001a) (w 0x2637d80f50062 0x37201fc43d007d 0x9640af805b0472 0xfcc01f88ad08e6))) (q (q (w 0x63400d842909ba 0x8f438986c9000e 0x13a004c0090062 0x15a00dc1dd01aa) (w 0x3d40c5806d02c2 0x107c0fb873309f2 0xc436480070e56 0x1260c6800d0012)) (q (w 0x1c02482d303ed 0x1bec00480310d92 0x75401f82208093 0x22441f9828704c6) (w 0x58439284b70112 0xa443f48147045e 0xc436480070316 0xc8c0c684f90012)))))))) (q (q (q (q (q (q (q (w 0xfe00680490e66 0xb74128801b02a1 0x1cac20f803f0e0a 0xc4364800d000e) (w 0x2637d80490012 0x36061821f0bb5 0x1cfa00dc3f30081 0x8cc1f8888500b2)) (q (w 0x682018c717022e 0x255a01fc0870176 0xa841cc80a10d7a 0x10620e80cb03b2) (w 0x7fc26987550791 0x15e2d980088093 0x8d403e83f900a1 0x160a028c26504a6))) (q (q (w 0x7340df845b00d6 0x5dc0de81b108fa 0x1a1c0288721032e 0x185c14480a70b7e) (w 0x5fc0c787750c46 0x15ec26d86950d42 0x1d341ce841b01b6 0xb142b7829d0abe)) (q (w 0x1afc39c826f00ce 0x41c006873f098a 0x1c0c680570e1e 0x17c04740518012) (w 0x2e407a88ad04d6 0x6c39f40598856 0x1d3420d80e90037 0x63402885b30062)))) (q (q (q (w 0x24162829d000e 0x1463eb80068063 0x25840df80a708a9 0x19cc30b80ed103e) (w 0x1a840b9817f031e 0x1f842bd80d30d2a 0x2d418a84c5042e 0x34074873f073a)) (q (w 0xb8446a81f90186 0x79c02b87390e2e 0x101c10d818d0abe 0x144018802700ce) (w 0xad202dc009000e 0x1d8434b801b0abe 0x3a418a87e101de 0x1642d9871711aa))) (q (q (w 0x101c018802700b6 0x1c0c680510436 0x16cc367401b8012 0x11ca00dc0090036) (w 0x59c167800104b2 0x5d2013c3f303fe 0x1a543ba874d0082 0x15bc16c873f0a92)) (q (w 0xc387803f0292 0x63400680d9053a 0x2400d8057000e 0x5d419386a2801b) (w 0x15bc2a486950eea 0x15c001870f0176 0x2400d80d905b2 0x14fa018c007031a))))) (q (q (q (q (w 0xfcc20282050576 0x1cfc214809909ba 0x1c07a80bb0062 0x6c00180570e1e) (w 0xa402440318012 0x4bc1ba4029849a 0x36c35086310052 0x15bc39f839d0a92)) (q (w 0x197a014c74d05b2 0x15ec1dc86a10072 0xfcc01384b909c6 0x32c014842909ba) (w 0xc5c0a4874d083e 0x15bc02b800d0062 0xb640c6855f000e 0x1c3a006c0090036))) (q (q (w 0xc006805700e6 0x1bec00480070036 0x2612b8264800f 0x182006c8f7000d) (w 0x16d4003401b816e 0xbec006c00d004f 0x105c3f5822e8053 0x236c1f482730e56)) (q (w 0x1642018c4c70e0a 0xe62ee826d024a 0x634014825d0062 0x18a2014c00d000e) (w 0x45438c82710fb2 0x236c0c381590602 0x63426380070e0a 0xc4068800c8063)))) (q (q (q (w 0x1202018c6c9001a 0x11fa01fc4c70fb2 0x23ea024c0970fb2 0x16442c7810903be) (w 0xfc389804909ea 0xfe38288db063a 0x1aa434b87d90af5 0x22024c7130ade)) (q (w 0xd4415240098346 0x22cc34a802d0eea 0x4c0e387d90af6 0xca447d82770012) (w 0x21bc42d85910b1e 0x1c4c2b781eb0092 0x131c2af86b7000e 0xb6006825d031a))) (q (q (w 0x163c47d820503e1 0xb4028c85b0093 0x1b240148031007e 0xa6006818d000e) (w 0x1c01480511279 0x68c2164029801a 0x81410e402d83fe 0x1c2da80288063)) (q (w 0x40c18081588053 0x6342da82fd0e0a 0xfe014800d000e 0x1a840b485f100c9) (w 0x52c2b5839f0d2a 0x15e1f4810280a3 0x19a40868213021d 0x17c405480a30202)))))) (q (q (q (q (q (w 0x1a54350805102d2 0x11fc0a9839f09f6 0x138410280090ad6 0x216c2c7843311f6) (w 0x52c09b83010652 0x1c8c02b87050072 0x1094263855f0d6e 0x1b0c01f85b5030a)) (q (w 0x1c0c6802901b2 0x9c3714009801a 0x1dac13240098012 0x8141fa854307be) (w 0xf5c2c7844511f6 0xa635787b1053a 0x1abc01480490e25 0x16d40038009001a))) (q (q (w 0x8ac0984029800e 0xe60148009044a 0x3601383dd0019 0x105c00ac0150af5) (w 0x157c35b800711aa 0xc740c580210742 0x12e400680290e0a 0x1e92010c027031a)) (q (w 0x99410a813100ee 0xae402984e30072 0x1c1402e80290042 0x1c0168009004e) (w 0x52010c00901ae 0x157c0c582d3063a 0x19a200ac56b0972 0xba400b821909f6)))) (q (q (q (w 0x63408684650862 0x17c40a584250d6e 0x1a5c35486a10c16 0x5a016c69f0cc6) (w 0xb421a84390706 0x18c04080830c6a 0x2a40e5804d105e 0x78c19e80e50476)) (q (w 0x1adc06580f70832 0x9dc23e814b0e46 0x1aa435085cb0ce6 0x1a543ba885d0d2e) (w 0x157c21284b90af6 0x8f4395856b031a 0xca418081e70e26 0x543828009026e))) (q (q (w 0x843648007084a 0xa400686b70742 0x2419c8027031a 0x1c21280150e0a) (w 0x1adc1d080210d92 0x9c0c68029001a 0x56013800711ee 0x4fc3da885b0a81)) (q (w 0x137400bc42d043a 0x1c00a88f703fe 0x13a00ac0270012 0x1c4c17081fb0272) (w 0x1c14084818b09b6 0x1e6c3a340218602 0xa40f381370042 0x10840c684c5001a))))) (q (q (q (q (w 0x1c01380150e4a 0x9c2d887330012 0x89c1334021800e 0xb636487e90156) (w 0x2cc227823d0bb1 0x1fcc245817d1066 0x157c23e872b0d6e 0x7944054039898a)) (q (w 0x6ec33985f5024e 0x138401c86670cde 0xd2442d858f11f6 0x1c8c39583990096) (w 0x1b2409b832908fa 0x16c439980090abe 0x1c26284210ad6 0x1c94010802d0e0a))) (q (q (w 0x634014800d002a 0x256c34a4039804e 0xae416e857b0e26 0x15ac21084c50abe) (w 0x156c3b4403f8732 0x1c4c0b180cb04ee 0x1f1405e80b30f42 0x1cac1cc804b007e)) (q (w 0xca401c84fb09ee 0x642d88733026e 0x1c8c35b847d0ad6 0x1c21084c50abe) (w 0xb438286c90012 0x3400a87250042 0x36013818d0052 0x23dc0ff84d3002d)))) (q (q (q (w 0x1c0138009001a 0x16bc0c085ad000f 0x1e00385a7000e 0x1a004c0cd06e5) (w 0x1e64003400d890e 0x5e1048006802b 0x1a00ac3270029 0x1274003401989b2)) (q (w 0x9e24b80068043 0xe12014c495000d 0x67c003400d801a 0xe60d98006805b) (w 0x1a01fc1ab000d 0xe3c00340498332 0x13648880068097 0x1a027c2d5000d))) (q (q (w 0x44c0034005800a 0x14e266800680a3 0x1a02bc7db000d 0x1d4c00340598452) (w 0x1761fe800680b7 0x1a02fc3db000d 0x24c400340618936 0x1962ab800680c7)) (q (w 0x1a033c19d000d 0x6a4003406d834a 0x1ce042800680df 0x1a03bc78d000d) (w 0x6bc0034079877e 0x1e058800680f7 0x5203ec02d0015 0x1f447240158176))))))) (q (q (q (q (q (q (w 0xfc005407d80b6 0x11c49c400b8092 0x1c4a040c8550996 0x17c1e0406580ca) (w 0x82029c05300f2 0xd9c0404017802e 0x17e1bb83790e6e 0x10a407a80bb00ad)) (q (w 0x64036802680af 0x1cb43ca4027829e 0x1c5c036c0cb0732 0xac49f86ba80f3) (w 0x1e543a6402b80a6 0xc5428f81be8107 0x18ec00640858ab2 0x97a043c85f0b7e))) (q (q (w 0x4741528341046e 0x1a543c887750ce6 0x15ac3ca83990836 0x2334044c053097e) (w 0x14c0e380130a3e 0xcac1be80208117 0x15ac30f88ee811b 0x23e02980cb04ee)) (q (w 0xe38380030e49 0x5a04ac5af02b9 0x64c1cc808106fa 0x18c05683670006) (w 0x1b8c0a7856b0d92 0x1ccc2ae802700a6 0x80438c4003888e 0x1c14173827d002f)))) (q (q (q (w 0x1b8c1118713012a 0x8204bc0530d92 0x2041be809700e2 0x1a5435083990c2e) (w 0x1e0038514812f 0x1c9439580970af5 0x1ccc2ae806306ce 0x53c2b586c9000e)) (q (w 0x9c02986e30982 0x5b40c140038006 0x13418a8073004f 0x23ec1ff820502ca) (w 0x13609b851500ca 0x19604a800311ee 0x92a036c06d00a5 0x151c13187b500d2))) (q (q (w 0xa41be83a507ce 0x1c943958399097e 0x14402980f500c6 0x1b2403183670032) (w 0xc2c00b4029812a 0x1b2404a870505ce 0x87200bc0530dc6 0x1422680210a66)) (q (w 0x2ec202805d0bb2 0x1b8c040837d002e 0x1a542b580f50052 0x42c34f85f50732) (w 0x1c94395806d0e26 0x1574032806306ce 0x1b24001804d0e66 0x1c62002c053012a))))) (q (q (q (q (w 0x2ac13e8289010a 0x14c08586a10c2e 0xb401c87a0802f 0x2041be80510042) (w 0x5c38280b30dc6 0x1b438980050646 0xd9c392872b0732 0x134399855d00c6)) (q (w 0xc2b586c9012a 0x7dc04f400380a6 0x1b2400186c30fd2 0xa002c5b50007) (w 0x7400140178b66 0x7600185b3000a 0x65c0474029815a 0x3201cc7210e2e))) (q (q (w 0x14619583a90786 0x18241ba83410079 0xf602986310b96 0x1534251830d0779) (w 0x197433d86a110aa 0xe401a86ef0ad6 0x1cfc3a684bf0732 0x15c3088015002e)) (q (w 0x74c05d8005012a 0x1760298003003a 0x178c032c06b0945 0x27432c82eb05de) (w 0x16ec34380e30136 0xdbc41a85c103da 0xd2c42f814d028a 0x189c304803d1012)))) (q (q (q (w 0x954023805d0b96 0xe6401c80350dde 0x1afc39c874d097e 0xc1400b873f0e42) (w 0x15c00a81d30c22 0x7404a80bb0052 0x14c00180050ad6 0xa601b801c802b)) (q (w 0x1f7c38b80410071 0x1c400180150292 0x1cfc3a683990c22 0x7417e807b002e) (w 0x7ec014403580a6 0x257c2eb4029812a 0x1ffc35083c30b96 0xe642b5810b0102))) (q (q (w 0xbb201bc053008e 0x14c311867300ca 0x190443c80508073 0x18dc34280390bce) (w 0x11c1cc85c900ea 0x17b4312404180a6 0x104064805501ca 0xdc2a5854d0a9e)) (q (w 0x1afc2b5837504b6 0x1cfc02384bf0e9a 0x1c8418380110c22 0x1ec04a82a70052) (w 0xbf401a86ef000a 0x540a48017003a 0x232008c0530006 0x1c41b6803d0c96)))))) (q (q (q (q (q (w 0xc1c10f8047097e 0x1bbc15380290e42 0x5c39f874d006a 0x52400e807b05fa) (w 0xde0298003002a 0x153c00686390071 0x21541e1854b0a9a 0x21e41a5832b0752)) (q (w 0x17ac30286450d32 0xdc008862d0c5e 0x11c0148721060e 0xe6401a86ef054e) (w 0x5c39f874d097e 0x25417e807b0c22 0x540a4856b003a 0x1c9a006c0530006))) (q (q (w 0x1bec03c400f801e 0x4602983ad119a 0x3840678043001d 0x172c310833d01ca) (w 0x103c0e581cd0cba 0x1ce438b80cb1132 0x1bec25f83990d7e 0x442a783ad119a)) (q (w 0x743ae804f0fbe 0x5c0a480050ad6 0x3e0298003002a 0x182443c833d010d) (w 0x1a54350802b0b96 0x2043ff857b0786 0x11c260856b00be 0x902008c0530732)))) (q (q (q (w 0x1fa014c0530df6 0xadc2eb822b044a 0x4a406081bd038a 0x103c01789610786) (w 0x19ec19583a9077a 0xa401e864b0cba 0x23341cc80110a9a 0x95403183ad008e)) (q (w 0x254007828f0982 0xc5c0a480050ad6 0x5c0018015001a 0x107c466400d80a6) (w 0xa540028017001a 0x7c36140038006 0x1da001c01d0006 0x19c02c400590a2))) (q (q (w 0xc171806e801b 0x4601687a0801f 0x56389805b11ca 0x16d42d880070e65) (w 0x1ccc2d6804c800f 0x1e2da80070b62 0x1b8c024803f0f41 0x6600c8060802f)) (q (w 0x1caa00bc6e3002e 0x71c28f85a70112 0x5c46d85610026 0x18c39287050e66) (w 0x169c018401d80a6 0x101402585d9089a 0x14c2b080070856 0x9c010401f8006))))) (q (q (q (q (w 0x5941ff84f30126 0x206c1028031062a 0x7c000843d0b4e 0x1c9400e87130e56) (w 0x1ccc00b88db00c6 0x1c37d80070e0a 0x129c0d687e28003 0x1e3c3be85590e32)) (q (w 0x1a8433986170512 0x1cac1cc87950d2a 0x1ccc01280630e4a 0x15842b580070856) (w 0x5c46d84c10e0a 0x8c49b803b0142 0x1400180530002 0x62000c0010046))) (q (q (w 0x1bec00084150016 0x16cc1084005800e 0xc2005c0070002 0x1d342ec844d0b5e) (w 0x101402585b3075a 0x219c000821b0856 0xc029800700c6 0x662d98000802f)) (q (w 0x24c390861701cd 0x1e5401883150d42 0x814045874d0e2e 0x641d685af0e86) (w 0x18c00b843d0016 0x1400380010436 0x1c37d805310ce 0x1d8434b8082802f)))) (q (q (q (w 0x16cc00688c48033 0x5c00080070df6 0x641d6400d8006 0x2c00685b30f1e) (w 0x1c03186fb10ce 0xec05080010436 0xc0298005002e 0x2dc00780908003)) (q (w 0x222002c0030002 0x5402981c703d6 0x405b815d0e56 0x2e00180630e4a) (w 0x1e5c3c1805b0021 0x79c000800b0572 0x16bc005c003000a 0x22c03e8716801b))) (q (q (w 0x342d98063075a 0x2dc003800b05ae 0x2e00180050002 0x71c06f861d12c1) (w 0x6c1b589450e3a 0x14c2a68001016e 0x215c004400d8006 0x1824160804510c6)) (q (w 0x1c7c4b0867b0c42 0x13042b58013038e 0x95420d854f0a9a 0xb7c3b9400980a6) (w 0x1d3400680090e2e 0x1ce40198063075a 0x2c2ae81810d7e 0x405b80070856))))))))) (q (w 0x1c37d8003000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h73 h96 h105 h107 h109 h120
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2471449 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1051,(R u106 (R u105 Z2150 105) 106),Z3508⟩,⟨(R u7 Z340 7),Z1288,(R u57 Z2497 57),Z3821⟩,⟨Z609,Z1500,(R u120 Z2783 120),Z4017⟩,⟨Z875,Z1728,(R u57 Z3112 57),Z875⟩⟩,⟨⟨(R u65 Z68 65),Z1107,(R u60 Z2240 60),Z3579⟩,⟨Z440,Z1358,Z2594,Z3864⟩,⟨Z703,Z1519,(R Z2830 u56 56),Z4063⟩,⟨Z901,Z1818,(R (R (R Z3259 u123 123) u125 125) u128 128),Z901⟩⟩,⟨⟨Z158,(R u71 Z1163 71),(R u106 Z2368 106),Z3652⟩,⟨Z493,(R u60 Z1398 60),(R u60 Z2656 60),Z3936⟩,⟨Z758,Z1553,(R (R u120 Z2907 120) u128 128),Z4128⟩,⟨Z921,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3328,Z921⟩⟩,⟨⟨Z190,(R u120 Z1212 120),(R (R Z2434 u107 107) u109 109),Z3756⟩,⟨Z569,Z1428,Z2700,Z3982⟩,⟨(R Z808 u96 96),Z1597,(R u60 (R u57 Z2950 57) 60),(R Z808 u96 96)⟩,⟨Z961,(R u101 (R u71 Z1997 71) 101),Z3390,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1070 u69 69),Z2188,Z3515⟩,⟨(R u71 Z362 71),Z1311,Z2548,Z3830⟩,⟨Z652,Z1504,(R u120 Z2790 120),Z4024⟩,⟨Z881,Z1750,(R u64 Z3160 64),Z881⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1121,(R u106 Z2260 106),Z3610⟩,⟨Z451,Z1365,Z2619,Z3875⟩,⟨(R u7 Z723 7),Z1533,(R u120 Z2837 120),(R Z4069 u96 96)⟩,⟨Z905,Z1843,(R u64 Z3267 64),Z905⟩⟩,⟨⟨Z162,(R u71 Z1175 71),(R u106 Z2374 106),Z3658⟩,⟨Z500,(R u60 Z1403 60),Z2663,(R Z3945 u96 96)⟩,⟨Z770,Z1558,(R u57 Z2914 57),(R Z4141 u107 107)⟩,⟨Z930,(R u101 Z1934 101),Z3338,Z930⟩⟩,⟨⟨Z287,(R u120 Z1224 120),Z2463,Z3776⟩,⟨Z573,Z1461,(R u37 Z2714 37),(R Z3991 u107 107)⟩,⟨Z833,(R Z1604 u96 96),(R u60 (R u57 Z3000 57) 60),Z833⟩,⟨Z992,Z2022,Z3433,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1089,Z2195,Z3564⟩,⟨(R u71 Z367 71),Z1328,Z2565,Z3841⟩,⟨Z682,Z1511,(R u120 Z2794 120),Z4033⟩,⟨Z887,(R u106 Z1756 106),(R (R (R Z3206 u122 122) u125 125) u128 128),Z887⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1135 7),(R u37 Z2291 37),Z3619⟩,⟨(R u106 Z479 106),(R (R Z1389 u89 89) u123 123),(R Z2643 u113 113),Z3900⟩,⟨(R u71 Z739 71),Z1543,Z2847,(R Z4074 u96 96)⟩,⟨Z909,Z1865,(R u64 (R u60 Z3276 60) 64),Z909⟩⟩,⟨⟨Z179,Z1184,Z2385,Z3689⟩,⟨Z515,(R u60 Z1409 60),(R u120 Z2679 120),Z3961⟩,⟨Z777,Z1565,(R u57 Z2920 57),Z4148⟩,⟨Z940,(R u101 Z1939 101),Z3353,Z940⟩⟩,⟨⟨(R Z297 u69 69),(R u57 Z1242 57),Z2476,Z3783⟩,⟨Z593,Z1471,(R u101 Z2742 101),Z3999⟩,⟨(R (R Z859 u89 89) u113 113),(R u64 Z1619 64),(R u57 Z3010 57),(R (R Z859 u89 89) u113 113)⟩,⟨Z1007,(R u120 Z2053 120),Z3458,Z1007⟩⟩⟩,⟨⟨⟨Z61,Z1100,Z2230,Z3572⟩,⟨Z386,(R (R Z1338 u89 89) u122 122),(R Z2590 u113 113),Z3860⟩,⟨Z696,Z1515,Z2798,(R Z4050 u96 96)⟩,⟨Z894,Z1773,(R (R Z3210 u122 122) u128 128),Z894⟩⟩,⟨⟨Z141,(R u7 Z1148 7),Z2344,Z3639⟩,⟨(R u106 Z484 106),Z1394,(R u60 Z2649 60),(R Z3910 u96 96)⟩,⟨(R u71 Z746 71),(R Z1547 u96 96),(R u120 Z2897 120),Z4099⟩,⟨Z915,Z1869,Z3319,Z915⟩⟩,⟨⟨Z185,Z1196,Z2395,Z3721⟩,⟨Z546,(R u60 Z1413 60),(R u120 Z2686 120),(R Z3972 u107 107)⟩,⟨Z797,Z1591,(R u57 Z2927 57),Z4160⟩,⟨Z947,(R u37 (R u7 Z1971 7) 37),Z3384,Z947⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1250 57),(R Z2486 u128 128),Z3791⟩,⟨Z597,(R (R Z1496 u89 89) u125 125),Z2771,Z4007⟩,⟨Z868,(R u37 (R u1 Z1672 1) 37),(R u57 Z3015 57),Z868⟩,⟨Z1021,(R u120 Z2057 120),Z3500,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1054,(R u106 (R u105 Z2152 105) 106),Z3509⟩,⟨(R u7 Z341 7),Z1305,(R u57 Z2499 57),Z3823⟩,⟨Z628,Z1501,Z2784,Z4018⟩,⟨Z876,(R Z1734 u42 42),(R u57 Z3123 57),Z876⟩⟩,⟨⟨(R u65 Z69 65),Z1109,Z2241,Z3589⟩,⟨Z441,Z1362,Z2615,Z3866⟩,⟨Z704,Z1520,(R u120 Z2833 120),(R Z4065 u96 96)⟩,⟨Z902,Z1822,(R (R (R Z3260 u123 123) u125 125) u128 128),Z902⟩⟩,⟨⟨Z159,(R u71 Z1167 71),Z2371,Z3653⟩,⟨Z496,Z1399,Z2657,Z3940⟩,⟨Z759,Z1554,(R (R u120 Z2909 120) u128 128),Z4129⟩,⟨Z922,(R u37 Z1906 37),Z3331,Z922⟩⟩,⟨⟨Z261,(R u120 Z1215 120),Z2435,Z3762⟩,⟨Z570,Z1434,(R u37 Z2703 37),(R Z3984 u96 96)⟩,⟨Z811,Z1598,(R u57 Z2951 57),Z811⟩,⟨Z964,(R u101 (R u71 Z1999 71) 101),Z3410,Z964⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z1072 u69 69),(R Z2191 u41 41),Z3534⟩,⟨(R u71 Z364 71),Z1312,Z2562,Z3833⟩,⟨Z675,Z1505,(R u120 Z2791 120),(R Z4026 u107 107)⟩,⟨Z882,(R u106 Z1752 106),(R u64 Z3173 64),Z882⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1123,(R u106 Z2262 106),Z3613⟩,⟨Z452,Z1366,Z2639,Z3876⟩,⟨(R u7 Z725 7),Z1534,(R u120 Z2841 120),(R (R Z4071 u96 96) u107 107)⟩,⟨Z906,Z1844,(R u64 Z3268 64),Z906⟩⟩,⟨⟨Z163,Z1177,Z2375,Z3660⟩,⟨Z503,(R u60 Z1404 60),(R u60 Z2667 60),Z3948⟩,⟨Z771,Z1559,(R u57 Z2915 57),(R Z4142 u107 107)⟩,⟨Z932,(R u101 Z1936 101),Z3339,Z932⟩⟩,⟨⟨Z290,(R u120 Z1227 120),Z2465,Z3778⟩,⟨Z574,Z1468,(R u37 Z2716 37),Z3992⟩,⟨(R u65 Z840 65),Z1614,(R u60 (R u57 Z3001 57) 60),(R u65 Z840 65)⟩,⟨Z994,Z2029,Z3434,Z994⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1092,Z2223,Z3566⟩,⟨(R u71 Z368 71),Z1331,Z2567,Z3854⟩,⟨Z684,Z1512,(R u120 Z2795 120),(R Z4035 u96 96)⟩,⟨Z889,(R u106 Z1758 106),(R (R (R Z3207 u122 122) u125 125) u128 128),Z889⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1137 7),Z2329,Z3620⟩,⟨Z480,(R (R Z1390 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z3902⟩,⟨(R u71 Z740 71),Z1544,(R u120 Z2886 120),(R Z4077 u96 96)⟩,⟨Z910,Z1866,(R u64 (R u60 Z3277 60) 64),Z910⟩⟩,⟨⟨Z181,Z1187,Z2386,Z3690⟩,⟨Z525,(R u60 Z1410 60),(R u120 Z2680 120),Z3962⟩,⟨Z782,Z1566,(R u57 Z2922 57),Z4151⟩,⟨Z943,(R u101 Z1940 101),Z3357,Z943⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1244 57),(R Z2482 u128 128),Z3784⟩,⟨Z594,Z1475,(R (R Z2748 u113 113) u125 125),Z4001⟩,⟨Z864,(R u64 Z1624 64),(R u57 Z3012 57),Z864⟩,⟨Z1008,(R u120 Z2054 120),Z3469,Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1102,(R u60 Z2231 60),Z3574⟩,⟨(R u1 Z389 1),(R (R Z1339 u89 89) u122 122),(R (R Z2591 u113 113) u122 122),Z3861⟩,⟨Z697,Z1516,Z2799,(R Z4057 u107 107)⟩,⟨Z895,Z1787,Z3211,Z895⟩⟩,⟨⟨Z155,(R u7 Z1149 7),Z2349,Z3641⟩,⟨(R u106 Z485 106),Z1395,Z2650,Z3915⟩,⟨(R u71 Z748 71),(R Z1548 u96 96),(R u120 Z2898 120),(R Z4106 u107 107)⟩,⟨Z916,Z1870,Z3321,Z916⟩⟩,⟨⟨Z186,Z1199,Z2406,Z3722⟩,⟨Z547,(R u60 Z1414 60),Z2689,Z3978⟩,⟨Z799,Z1592,(R u57 (R Z2929 u41 41) 57),Z4167⟩,⟨Z948,(R u37 (R u7 Z1973 7) 37),Z3385,Z948⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1251 57),(R Z2487 u128 128),Z3792⟩,⟨Z598,(R Z1497 u125 125),Z2772,(R Z4009 u107 107)⟩,⟨Z869,(R u37 (R u1 Z1678 1) 37),(R u60 Z3076 60),Z869⟩,⟨Z1022,Z2059,Z3501,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1058,(R (R u106 Z2169 106) u122 122),Z3510⟩,⟨(R u7 Z342 7),Z1309,(R u57 Z2503 57),Z3824⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1502,Z2786,(R Z4019 u96 96)⟩,⟨Z877,(R Z1737 u42 42),(R u57 Z3124 57),Z877⟩⟩,⟨⟨(R u65 Z71 65),Z1113,(R u60 Z2242 60),Z3595⟩,⟨Z443,Z1363,Z2616,Z3868⟩,⟨(R u7 Z713 7),Z1531,(R u120 Z2834 120),(R Z4067 u96 96)⟩,⟨Z903,Z1839,(R (R Z3262 u123 123) u128 128),Z903⟩⟩,⟨⟨Z160,(R u71 Z1169 71),(R u106 Z2372 106),Z3654⟩,⟨Z497,(R u60 Z1401 60),(R u60 Z2661 60),Z3942⟩,⟨Z764,Z1555,(R (R u120 Z2910 120) u128 128),Z4131⟩,⟨Z924,(R u37 Z1910 37),Z3333,Z924⟩⟩,⟨⟨Z264,Z1220,Z2457,Z3763⟩,⟨Z571,(R (R Z1445 u96 96) u124 124),(R u37 Z2710 37),Z3987⟩,⟨(R u1 Z814 1),(R Z1600 u96 96),(R u57 Z2953 57),(R u1 Z814 1)⟩,⟨Z966,(R u101 (R u71 Z2000 71) 101),Z3424,Z966⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1073 u69 69),(R Z2193 u41 41),Z3550⟩,⟨(R u71 Z365 71),Z1313,Z2563,Z3835⟩,⟨Z676,Z1506,(R u120 Z2792 120),Z4028⟩,⟨Z883,(R u106 Z1753 106),Z3183,Z883⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1126,(R u106 Z2264 106),Z3614⟩,⟨Z454,Z1372,(R (R Z2641 u113 113) u123 123),Z3877⟩,⟨(R u71 Z733 71),Z1535,Z2843,(R Z4072 u96 96)⟩,⟨Z907,Z1847,(R u64 (R u60 Z3270 60) 64),Z907⟩⟩,⟨⟨Z164,Z1182,Z2382,Z3663⟩,⟨Z509,Z1406,(R u120 Z2674 120),(R Z3952 u107 107)⟩,⟨Z775,Z1560,(R u57 Z2916 57),(R Z4145 u107 107)⟩,⟨Z935,(R u101 Z1937 101),Z3341,Z935⟩⟩,⟨⟨Z293,(R Z1229 u96 96),Z2466,Z3780⟩,⟨Z577,Z1469,(R u101 Z2729 101),Z3993⟩,⟨(R u65 Z843 65),(R u64 Z1615 64),(R u60 (R u57 Z3002 57) 60),(R u65 Z843 65)⟩,⟨Z995,(R Z2035 u56 56),Z3437,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1097,Z2228,Z3568⟩,⟨(R u71 Z369 71),(R (R Z1336 u89 89) u122 122),(R (R Z2588 u113 113) u122 122),Z3858⟩,⟨Z690,Z1513,Z2796,(R Z4042 u107 107)⟩,⟨Z891,(R Z1761 u97 97),(R (R Z3208 u125 125) u128 128),Z891⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1139 7),Z2333,Z3632⟩,⟨(R u106 Z481 106),(R (R Z1391 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3904⟩,⟨(R u71 Z742 71),Z1545,(R u120 Z2888 120),(R Z4078 u96 96)⟩,⟨Z912,Z1867,(R u64 (R u60 Z3283 60) 64),Z912⟩⟩,⟨⟨Z182,Z1193,Z2389,Z3696⟩,⟨(R (R Z541 u73 73) u107 107),Z1411,Z2683,(R Z3965 u96 96)⟩,⟨Z788,Z1577,(R u57 Z2923 57),Z4152⟩,⟨Z944,Z1957,Z3359,Z944⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1245 57),(R Z2484 u128 128),Z3786⟩,⟨Z595,Z1487,Z2753,(R Z4002 u96 96)⟩,⟨Z865,Z1627,(R u57 Z3013 57),Z865⟩,⟨Z1017,Z2055,Z3477,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1103,Z2232,Z3577⟩,⟨(R u1 Z392 1),Z1341,(R (R Z2592 u113 113) u122 122),Z3862⟩,⟨Z699,Z1517,Z2804,Z4058⟩,⟨Z897,(R (R Z1813 u97 97) u107 107),Z3257,Z897⟩⟩,⟨⟨Z156,(R u71 Z1158 71),(R u106 Z2366 106),Z3644⟩,⟨(R u106 Z486 106),Z1396,Z2651,Z3926⟩,⟨(R u71 Z749 71),(R Z1550 u96 96),(R u120 Z2904 120),Z4108⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),Z3322,Z917⟩⟩,⟨⟨Z187,(R Z1206 u56 56),Z2418,Z3724⟩,⟨Z548,Z1422,(R u120 Z2692 120),Z3980⟩,⟨Z802,Z1594,(R u60 (R u57 Z2947 57) 60),Z802⟩,⟨Z952,(R u37 (R u7 Z1974 7) 37),Z3386,Z952⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1253 57),(R u57 Z2490 57),Z3818⟩,⟨Z602,(R (R Z1498 u89 89) u125 125),(R u120 Z2780 120),Z4011⟩,⟨Z871,Z1712,(R u57 Z3110 57),Z871⟩,⟨Z1028,(R u106 (R u105 Z2145 105) 106),Z3505,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1062,Z2179,Z3512⟩,⟨(R u7 Z344 7),Z1310,Z2541,Z3825⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1503,Z2788,Z4022⟩,⟨Z879,(R u106 Z1749 106),Z3158,Z879⟩⟩,⟨⟨Z87,Z1120,(R u60 Z2243 60),Z3596⟩,⟨Z446,Z1364,Z2618,Z3874⟩,⟨(R u7 Z722 7),Z1532,(R u120 Z2836 120),(R Z4068 u96 96)⟩,⟨Z904,Z1842,(R u64 (R u60 Z3265 60) 64),Z904⟩⟩,⟨⟨Z161,(R u71 Z1172 71),(R u106 Z2373 106),Z3656⟩,⟨Z499,Z1402,(R u60 Z2662 60),Z3943⟩,⟨Z769,Z1556,(R (R u120 Z2911 120) u128 128),(R Z4140 u107 107)⟩,⟨Z926,(R u37 Z1911 37),Z3335,Z926⟩⟩,⟨⟨Z285,(R u120 Z1221 120),Z2462,Z3775⟩,⟨Z572,(R (R Z1446 u96 96) u124 124),(R u37 Z2712 37),Z3989⟩,⟨(R u1 Z823 1),(R Z1603 u96 96),(R u57 Z2955 57),(R u1 Z823 1)⟩,⟨Z970,Z2011,Z3432,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1076,(R Z2194 u41 41),Z3563⟩,⟨(R u71 Z366 71),Z1314,Z2564,Z3840⟩,⟨Z678,Z1507,(R u120 Z2793 120),Z4032⟩,⟨Z884,(R u106 Z1755 106),(R (R (R Z3205 u122 122) u125 125) u128 128),Z884⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1128,Z2267,Z3616⟩,⟨Z478,(R Z1388 u89 89),(R (R Z2642 u113 113) u123 123),Z3881⟩,⟨(R u71 Z736 71),Z1536,Z2845,(R Z4073 u96 96)⟩,⟨Z908,Z1854,(R u64 (R u60 Z3271 60) 64),Z908⟩⟩,⟨⟨Z178,Z1183,Z2383,Z3665⟩,⟨Z512,(R u60 Z1407 60),Z2676,Z3958⟩,⟨Z776,Z1564,(R u57 Z2918 57),(R Z4146 u107 107)⟩,⟨Z938,(R u101 Z1938 101),Z3351,Z938⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1239 57),Z2474,Z3782⟩,⟨Z584,Z1470,(R u101 Z2736 101),Z3997⟩,⟨(R u65 Z849 65),(R u64 Z1616 64),(R u60 (R u57 Z3003 57) 60),(R u65 Z849 65)⟩,⟨Z996,(R u120 Z2051 120),Z3439,Z996⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1098,(R u60 Z2229 60),Z3570⟩,⟨(R u71 Z370 71),(R (R Z1337 u89 89) u122 122),(R (R Z2589 u113 113) u122 122),Z3859⟩,⟨Z694,Z1514,Z2797,Z4048⟩,⟨Z892,Z1765,(R (R Z3209 u122 122) u125 125),Z892⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1146 7),Z2339,Z3635⟩,⟨(R u106 Z482 106),(R (R Z1393 u89 89) u123 123),Z2647,(R Z3909 u96 96)⟩,⟨(R u71 Z745 71),Z1546,(R u120 Z2889 120),Z4079⟩,⟨Z914,Z1868,Z3317,Z914⟩⟩,⟨⟨Z184,Z1194,Z2392,Z3716⟩,⟨(R (R Z545 u73 73) u107 107),(R u60 Z1412 60),(R u120 Z2685 120),Z3970⟩,⟨Z791,Z1590,(R u57 Z2925 57),Z4156⟩,⟨Z945,(R u37 (R u7 Z1962 7) 37),Z3382,Z945⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),(R Z2485 u128 128),Z3789⟩,⟨Z596,(R (R Z1495 u89 89) u125 125),Z2760,Z4005⟩,⟨Z866,(R u37 (R u1 Z1666 1) 37),(R u57 Z3014 57),Z866⟩,⟨Z1018,(R u120 Z2056 120),Z3488,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1104,(R u60 Z2233 60),Z3578⟩,⟨(R Z410 u41 41),Z1355,(R Z2593 u122 122),Z3863⟩,⟨Z700,Z1518,Z2806,Z4059⟩,⟨Z899,(R (R Z1817 u97 97) u107 107),(R (R (R Z3258 u123 123) u125 125) u128 128),Z899⟩⟩,⟨⟨Z157,(R u71 Z1161 71),(R u106 Z2367 106),Z3651⟩,⟨(R Z487 u73 73),Z1397,(R u60 Z2655 60),Z3935⟩,⟨(R u71 Z751 71),(R Z1552 u96 96),(R (R u120 Z2906 120) u128 128),Z4112⟩,⟨Z919,(R u101 Z1892 101),Z3327,Z919⟩⟩,⟨⟨Z188,Z1209,(R (R Z2430 u107 107) u109 109),Z3752⟩,⟨Z551,Z1423,(R Z2697 u124 124),Z3981⟩,⟨(R Z805 u96 96),Z1595,(R u60 (R u57 Z2948 57) 60),(R Z805 u96 96)⟩,⟨Z958,(R u101 (R u71 Z1988 71) 101),Z3388,Z958⟩⟩,⟨⟨Z334,(R u57 Z1254 57),(R u57 Z2493 57),Z3820⟩,⟨Z605,(R (R Z1499 u89 89) u125 125),(R u120 Z2781 120),Z4015⟩,⟨Z873,Z1724,(R u57 Z3111 57),Z873⟩,⟨Z1050,(R u106 (R u105 Z2148 105) 106),Z3506,Z1050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
