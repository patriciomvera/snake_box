import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066027552796) (lf 57349) (lf 57349)) (lf 24741897609229) (lf 62128917192721) (lf 140754468831452)) (node (node (lf 1433735) (lf 139650191573046) (lf 1433735) (lf 1433735)) (lf 1396146674501730326) (lf 53332555817045) (lf 3326217)) (node (node (lf 84628054252200188107194376) (lf 16107823216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9298023808193998979228) (lf 13208364209916567142438) (lf 3522881)) (node (lf 123708011454617) (lf 1026932878448541828) (lf 62129856929895) (lf 3187075))) (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 1540282755513507910) (lf 70927023841345)) (node (node (lf 11879456905) (lf 12885590080) (lf 11879456905) (lf 11879456905)) (lf 1531963) (lf 1826911) (lf 3424537)) (node (node (lf 10404369013426501148690) (lf 126458199326806) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117047) (lf 15638257865) (lf 3359063)) (node (lf 99517413499043) (lf 7969930299079227113608) (lf 111225344864161882050265136) (lf 10200743943))) (node (node (node (lf 1237127) (lf 100067638165556) (lf 1237127) (lf 1237127)) (lf 62125695672337) (lf 66526426882073) (lf 141304359002337)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311931) (lf 53332690018385) (lf 3309863)) (node (node (lf 121506572230805) (lf 136354877866086) (lf 121506572230805) (lf 121506572230805)) (lf 35738356260897) (lf 130857723322538) (lf 3440993)) (node (lf 11745419427) (lf 1925327) (lf 991285) (lf 14362402902))) (node (node (node (lf 42334217805837) (lf 139650057355316) (lf 42334217805837) (lf 42334217805837)) (lf 1482805) (lf 119311441666201) (lf 9482770506747171700960)) (node (node (lf 47832447049751) (lf 125357748158536) (lf 47832447049751) (lf 47832447049751)) (lf 103916399665309) (lf 1876069) (lf 3473719)) (node (lf 35736342732817) (lf 1153027620231151776) (lf 139104127639781) (lf 3211631)) (node (lf 127555161325704) (lf 15906611405) (lf 1892535) (lf 10201096216)))) (node (node (node (node (lf 548899) (lf 13087506460) (lf 548899) (lf 548899)) (lf 90673421238059478307651620) (lf 123709085524113) (lf 1153060608667254972)) (node (node (lf 927837191354318982) (lf 12482936890) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282290327) (lf 53332555702301) (lf 3244303)) (node (node (lf 119307280490633) (lf 16913129596) (lf 119307280490633) (lf 119307280490633)) (lf 35738356211759) (lf 62129454243941) (lf 3490121)) (node (lf 8265006124671624741008) (lf 7896134315035445444742) (lf 69826572574767) (lf 3416479))) (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 14430036119) (lf 70927023743073)) (node (node (lf 14027202705) (lf 126456722931776) (lf 14027202705) (lf 14027202705)) (lf 1414164371881811994) (lf 53332690001951) (lf 3195163)) (node (node (lf 120409073901723) (lf 139652339056726) (lf 120409073901723) (lf 120409073901723)) (lf 105015911309471) (lf 136904835899593) (lf 3490135)) (node (lf 15369347237) (lf 8560262142083443753096) (lf 141303419347153) (lf 11543830572))) (node (node (node (lf 13745036271621) (lf 13087703092) (lf 13745036271621) (lf 13745036271621)) (lf 12953460911) (lf 66526426865737) (lf 141304358969537)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 35738221977629) (lf 106390194929471083827036192) (lf 3375405)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 70922862534705) (lf 62129722712109) (lf 3375461)) (node (lf 15503581351) (lf 1053962173398220994) (lf 827477) (lf 15436144742))) (node (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (lf 12617949348) (lf 136904298930329) (lf 3195139)) (node (node (lf 100615582834835) (lf 138551887888456) (lf 100615582834835) (lf 100615582834835)) (lf 139100906021021) (lf 129757943210180) (lf 3309881)) (node (lf 88521357631641) (lf 581699) (lf 132507057823949) (lf 3408241)) (node (lf 58827831877675) (lf 778319) (lf 8658034777) (lf 13892780056)))) (node (node (node (node (lf 1335429) (lf 10469670940) (lf 1335429) (lf 1335429)) (lf 130304812916909) (lf 8855378520966094717072) (lf 1720445434923434046)) (node (node (lf 2214731785) (lf 131953878499386) (lf 2214731785) (lf 2214731785)) (lf 35737953558553) (lf 68725718491165) (lf 3457297)) (node (node (lf 972861642219094152) (lf 15301640276) (lf 972861642219094152) (lf 972861642219094152)) (lf 34638576148511) (lf 66527500755017) (lf 3293515)) (node (lf 11208532131) (lf 44535120453701) (lf 140203907735787) (lf 3359103))) (node (node (node (lf 13221568645) (lf 11543412780) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 48934106603593) (lf 70926621089889)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 104466222637210) (lf 105784551419033653416149022) (lf 3375389)) (node (node (lf 981886983952629915) (lf 136354475212896) (lf 981886983952629915) (lf 981886983952629915)) (lf 9371810785588751548590) (lf 16712081641) (lf 3178845)) (node (lf 99517413499013) (lf 745551) (lf 9445818464107210014928) (lf 12214919222))) (node (node (node (lf 13490004101) (lf 12080283700) (lf 13490004101) (lf 13490004101)) (lf 11879686289) (lf 53332287234073) (lf 141304224751841)) (node (node (lf 810733705035423890) (lf 16644595832) (lf 810733705035423890) (lf 810733705035423890)) (lf 68723839311901) (lf 141302345490641) (lf 3522861)) (node (node (lf 12819095707) (lf 139654889193596) (lf 12819095707) (lf 12819095707)) (lf 96718788228421268288176160) (lf 62129722466349) (lf 3359079)) (node (lf 11208532105) (lf 5436448781) (lf 2089209) (lf 16912539772))) (node (node (node (lf 647185) (lf 12214501430) (lf 647185) (lf 647185)) (lf 103366241058964) (lf 1117015867454455960) (lf 3285391)) (node (node (lf 7896026202252887867526) (lf 14362001487) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 139101174472877) (lf 1062977070777794724) (lf 3522875)) (node (lf 123705863954585) (lf 46734412161093) (lf 132507057627309) (lf 3178869)) (node (lf 102816082665643) (lf 1827023) (lf 17249018073) (lf 125354526933016)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 8707709974640019669132) (lf 1761367) (lf 1153061708313116862)) (node (node (lf 82209907429036952849055752) (lf 13087801408) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 66524816023605) (lf 139103322218701) (lf 3227927)) (node (node (lf 32437673631771) (lf 16912449620) (lf 32437673631771) (lf 32437673631771)) (lf 106115691405487) (lf 13282196226605860028488) (lf 3342673)) (node (lf 1351717) (lf 119311039013061) (lf 1974385) (lf 3473791))) (node (node (node (lf 73735) (lf 131952938975276) (lf 73735) (lf 73735)) (lf 35737416622125) (lf 66526963769431) (lf 116061638510497148122693696)) (node (node (lf 29139004497941) (lf 688195) (lf 29139004497941) (lf 29139004497941)) (lf 1548349) (lf 140202833862871) (lf 3522845)) (node (node (lf 85837127537679366701088780) (lf 131956697071716) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9371806279240076607646) (lf 7449960491) (lf 3293535)) (node (lf 8412526040113556504708) (lf 1695949) (lf 9445818463007429755056) (lf 13422878792))) (node (node (node (lf 13490135177) (lf 126455917625396) (lf 13490135177) (lf 13490135177)) (lf 16174817457) (lf 103972048137830297584074776) (lf 141304224555201)) (node (node (lf 30238247673875) (lf 13893173320) (lf 30238247673875) (lf 30238247673875)) (lf 106115557187765) (lf 141302345375905) (lf 3424565)) (node (lf 53330676293663) (lf 141300197744817) (lf 110016824881924623630630988) (lf 3539303)) (node (lf 127555161342116) (lf 14832771277) (lf 2089191) (lf 98966247473176))) (node (node (node (lf 1187975) (lf 126456051843126) (lf 1187975) (lf 1187975)) (lf 31339772698647) (lf 1558297154291458074) (lf 3482023)) (node (node (lf 84628054144109948558278664) (lf 15301640271) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100905971869) (lf 61029808136231) (lf 3408193)) (node (lf 123705863938201) (lf 46734412128261) (lf 139104127393965) (lf 3424633)) (node (lf 837765199746654370) (lf 62128917192781) (lf 8389501021) (lf 138548666662936))))) (node (node (node (node (node (lf 155653) (lf 102265050841116) (lf 155653) (lf 155653)) (lf 59927477723179) (lf 101553901283135817486237712) (lf 140754468831420)) (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (lf 1396149973036613654) (lf 53332555816989) (lf 3178765)) (node (node (lf 84122774184073) (lf 16643981391) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 15503777959) (lf 3547567)) (node (lf 123708011454609) (lf 1630279) (lf 69826572574827) (lf 3219847))) (node (node (node (lf 872488965) (lf 98967589650476) (lf 872488965) (lf 872488965)) (lf 11879702699) (lf 1540282755513507862) (lf 70927023808625)) (node (node (lf 14026940553) (lf 117660629778496) (lf 14026940553) (lf 14026940553)) (lf 33539064422427) (lf 53332690034775) (lf 3473689)) (node (node (lf 102815008792731) (lf 131955757547606) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117039) (lf 136905372803301) (lf 3408215)) (node (lf 125906229436579) (lf 8560226109437932765320) (lf 111225898279995991730552880) (lf 10201653272))) (node (node (node (lf 1368199) (lf 102266661453876) (lf 1368199) (lf 1368199)) (lf 62126769446929) (lf 53332287332425) (lf 141304359002305)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 33539064504349) (lf 106390194929471084095537232) (lf 3195179)) (node (node (lf 121506840682645) (lf 138553901154406) (lf 121506840682645) (lf 121506840682645)) (lf 70922862583869) (lf 1941613) (lf 3490145)) (node (lf 12282290339) (lf 1794243) (lf 1024101) (lf 15033491552))) (node (node (node (lf 9887797112474236461060) (lf 102266795671606) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11363464596172608667668) (lf 136903762043033) (lf 9482770506746634698944)) (node (node (lf 84022336846697872777953286) (lf 126457259802696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139100906021045) (lf 13134568226422339960868) (lf 3506487)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 130307900350637) (lf 3244399)) (node (lf 1400875) (lf 15906480269) (lf 1761463) (lf 13087473688)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421238059478307651596) (lf 132505178546321) (lf 2089087)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 104465886920854) (lf 68725987057693) (lf 3260687)) (node (node (lf 119307817394313) (lf 17046683727) (lf 119307817394313) (lf 119307817394313)) (lf 35738356211743) (lf 57731273498697) (lf 3162443)) (node (lf 1335331) (lf 8486430125394151096454) (lf 69826438324271) (lf 3473789))) (node (node (node (lf 4630618117) (lf 13087637548) (lf 4630618117) (lf 4630618117)) (lf 12819226795) (lf 999917878962077846) (lf 70927023743041)) (node (node (lf 1812127763) (lf 131954281152576) (lf 1812127763) (lf 1812127763)) (lf 1414164371814563866) (lf 69825498701855) (lf 3244315)) (node (node (lf 120409073868947) (lf 125359358771296) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866551) (lf 16712016101) (lf 3539287)) (node (lf 12148056197) (lf 647245) (lf 141303419347121) (lf 12080021511))) (node (node (node (lf 40133315338245) (lf 109963242962996) (lf 40133315338245) (lf 40133315338245)) (lf 16174686383) (lf 48933972287513) (lf 141304358904001)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (lf 68723839311925) (lf 106390194929469984315408416) (lf 3391789)) (node (node (lf 10805829787) (lf 139654083887216) (lf 10805829787) (lf 10805829787)) (lf 96716463925156082222497824) (lf 62129722662957) (lf 3391845)) (node (lf 15503646887) (lf 1679437) (lf 827445) (lf 16107233392))) (node (node (node (lf 918820095555379332) (lf 109963377180726) (lf 918820095555379332) (lf 918820095555379332)) (lf 12617949332) (lf 136903761928345) (lf 3219847)) (node (node (lf 118207768879251) (lf 139651399532616) (lf 118207768879251) (lf 118207768879251)) (lf 106115557138605) (lf 129757943210148) (lf 3359035)) (node (lf 106113677910173) (lf 1614019) (lf 132507057823917) (lf 3457393)) (node (lf 10994520702001000833058) (lf 909391) (lf 8121032793) (lf 10201235480)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (lf 130303739076749) (lf 8855446076609906966672) (lf 1720445434923302974)) (node (node (lf 3288473609) (lf 136351925076026) (lf 3288473609) (lf 3288473609)) (lf 66524816023607) (lf 105181121531399715726983244) (lf 3490065)) (node (node (lf 972865490711134344) (lf 15435874388) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216705591) (lf 66528037642341) (lf 3342667)) (node (lf 11476967587) (lf 44535120437257) (lf 140203907735727) (lf 3383707))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 66526426882133) (lf 70926621089857)) (node (node (lf 84672462880915) (lf 13422362691) (lf 84672462880915) (lf 84672462880915)) (lf 855787295844155546) (lf 105785658228184424664121374) (lf 3391773)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 9371810785588751548574) (lf 16175145161) (lf 3211615)) (node (lf 125906229502117) (lf 876623) (lf 9445818464107210014896) (lf 12483354682))) (node (node (node (lf 10268844169) (lf 117659824472116) (lf 10268844169) (lf 10268844169)) (lf 16174686381) (lf 66526963769369) (lf 141304224751809)) (node (node (lf 810733704834072708) (lf 16913031292) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661785629) (lf 123709890961569) (lf 3309873)) (node (lf 8191210140627843104918) (lf 96718788228421268019740704) (lf 68726792429613) (lf 3424615)) (node (lf 11879637129) (lf 5167947789) (lf 2040039) (lf 17046757502))) (node (node (node (lf 647199) (lf 117659958689846) (lf 647199) (lf 647199)) (lf 1499191) (lf 6376104027) (lf 3318163)) (node (node (lf 7896026205551489900678) (lf 14362992726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 139101174472861) (lf 1892455) (lf 3195197)) (node (lf 123708011454623) (lf 55531042054213) (lf 139104127590605) (lf 3252619)) (node (lf 102815948431523) (lf 1958095) (lf 16712016089) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 52232775720983) (lf 2105473)) (node (node (lf 10805715085) (lf 109964048269376) (lf 10805715085) (lf 10805715085)) (lf 66524279119897) (lf 139103322218653) (lf 3277079)) (node (node (lf 32437539397651) (lf 17046683732) (lf 32437539397651) (lf 32437539397651)) (lf 106115691405471) (lf 15638257893) (lf 3375445)) (node (lf 11611185315) (lf 119310502109321) (lf 62129856716849) (lf 3506559))) (node (node (node (lf 188423) (lf 136350985551916) (lf 188423) (lf 188423)) (lf 62126769446959) (lf 53332287348761) (lf 116061638501487749844697152)) (node (node (lf 46731190542357) (lf 1597524) (lf 46731190542357) (lf 46731190542357)) (lf 35738222026805) (lf 140202833862815) (lf 3211559)) (node (node (lf 85837127663781805736280084) (lf 136354743648356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1581121) (lf 1630363545496281130) (lf 3318163)) (node (lf 1368103) (lf 1794253) (lf 1024121) (lf 1695879))) (node (node (node (lf 7379382255801213173892) (lf 131953475846196) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16174686353) (lf 103972048137830297449857048) (lf 141303956250849)) (node (node (lf 30238650343447) (lf 13422461000) (lf 30238650343447) (lf 30238650343447)) (lf 106115557187741) (lf 9445746397716005191840) (lf 3359031)) (node (lf 18143888220177) (lf 141300197728417) (lf 132507057873125) (lf 3178857)) (node (lf 1044931881714614408) (lf 15906513101) (lf 2089175) (lf 100065759117336))) (node (node (node (lf 1302673) (lf 131953610063926) (lf 1302673) (lf 1302673)) (lf 34638307581975) (lf 14832853147) (lf 3547567)) (node (node (lf 84628054252200188107210772) (lf 15302516836) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139100905906333) (lf 1612349146718330950) (lf 3440961)) (node (lf 106113677893777) (lf 125907840344261) (lf 8855504637150434525356) (lf 3449251)) (node (lf 1053937981860438178) (lf 53331750395921) (lf 14020102025498287898684) (lf 139648178307096))))) (node (node (node (node (node (lf 286725) (lf 105563585773596) (lf 286725) (lf 286725)) (lf 33538393350181) (lf 132506252353741) (lf 140754468700348)) (node (node (lf 1695903) (lf 13087752250) (lf 1695903) (lf 1695903)) (lf 105015642742935) (lf 53332555767885) (lf 3162383)) (node (node (lf 88520954929289) (lf 16644694136) (lf 88520954929289) (lf 88520954929289)) (lf 35738356244535) (lf 1071984270166769830) (lf 3260743)) (node (lf 8264866511433774596240) (lf 56630687899719) (lf 69826572574823) (lf 3375485))) (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 1540279456911376406) (lf 70927023808609)) (node (node (lf 11879587985) (lf 123158187999296) (lf 11879587985) (lf 11879587985)) (lf 34638576050203) (lf 69825498701915) (lf 3490073)) (node (node (lf 102814874558611) (lf 136353804124246) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117023) (lf 132506789388489) (lf 3424599)) (node (lf 12148121765) (lf 8560262138234951729288) (lf 111225898279994892218925104) (lf 10469212167))) (node (node (node (lf 1630343) (lf 105565196386356) (lf 1630343) (lf 1630343)) (lf 11216124826914795126800) (lf 66526963769429) (lf 141304358969585)) (node (node (lf 99516071190675) (lf 15301640259) (lf 99516071190675) (lf 99516071190675)) (lf 33539064438813) (lf 106389051217826615441096736) (lf 3260715)) (node (node (lf 8117414157133615939732) (lf 139653412798566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222010417) (lf 62129722712165) (lf 3514795)) (node (lf 15503515811) (lf 1925315) (lf 1024085) (lf 15301640199))) (node (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 103915996881045) (lf 136904298930377) (lf 9482770504547611443392)) (node (node (lf 84023517438318590189256710) (lf 131954818023496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916399599773) (lf 130307766132901) (lf 3522871)) (node (lf 53330676293657) (lf 1153027620096835744) (lf 139104127639725) (lf 3285391)) (node (lf 32438747504683) (lf 663631) (lf 2039929) (lf 109961363914776)))) (node (node (node (node (lf 1106053) (lf 10469629980) (lf 1106053) (lf 1106053)) (lf 90673421238059478307602444) (lf 132506252353681) (lf 70927023726687)) (node (node (lf 1140957193) (lf 125356808634426) (lf 1140957193) (lf 1140957193)) (lf 35737953558581) (lf 51132995575837) (lf 3293455)) (node (node (lf 720660063086346376) (lf 14362001492) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823350956087) (lf 66528037642343) (lf 3195211)) (node (lf 2885984291) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 3506557))) (node (node (node (lf 10000343173) (lf 109962706092076) (lf 10000343173) (lf 10000343173)) (lf 16040452267) (lf 1777753) (lf 70927023611969)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 105016045559979) (lf 69825364451415) (lf 3277083)) (node (node (lf 837756402579759250) (lf 126458870415456) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866543) (lf 15638241481) (lf 3178841)) (node (lf 15369412773) (lf 745549) (lf 132507057660081) (lf 12080701492))) (node (node (node (lf 9740205138888510980100) (lf 12080242740) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132504104607919) (lf 66526426865689) (lf 141304358772929)) (node (node (lf 99516339626117) (lf 16107724912) (lf 99516339626117) (lf 99516339626117)) (lf 35738221912093) (lf 123710025212113) (lf 3440941)) (node (node (lf 12819112095) (lf 138555109113976) (lf 12819112095) (lf 12819112095)) (lf 96718788228421268288241712) (lf 68727060930637) (lf 3424613)) (node (lf 8486322024707295297670) (lf 5436448837) (lf 696373) (lf 16643981319))) (node (node (node (lf 253969) (lf 12214460470) (lf 253969) (lf 253969)) (lf 12148048020) (lf 1117015867454570696) (lf 3227907)) (node (node (lf 100615985504407) (lf 688207) (lf 100615985504407) (lf 100615985504407)) (lf 106115557138589) (lf 127558718357668) (lf 3391803)) (node (lf 123705863954589) (lf 1630403) (lf 139104396091597) (lf 3482023)) (node (lf 10994736874783114616866) (lf 1712335) (lf 13872528070709319761976) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 6936768500368374268044) (lf 6241820693) (lf 14093889002892771967038)) (node (node (lf 5435957257) (lf 138550948364346) (lf 5435957257) (lf 5435957257)) (lf 66524279136281) (lf 139103322218715) (lf 3162391)) (node (node (lf 972865490711117960) (lf 16107044948) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216705583) (lf 62129454227529) (lf 3178833)) (node (lf 11476983971) (lf 99135754527527676485877828) (lf 9372026984762365821102) (lf 3408255))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715651750) (lf 48934106603545) (lf 70926620958785)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (lf 103366643761306) (lf 105785658223678075989245982) (lf 3440925)) (node (node (lf 51131384569883) (lf 139653010145376) (lf 51131384569883) (lf 51131384569883)) (lf 9371810785588751483038) (lf 16712016073) (lf 3244383)) (node (lf 125905692565637) (lf 876635) (lf 9445818464107209818288) (lf 12886007872))) (node (node (node (lf 110511187435657) (lf 123157382692916) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607917) (lf 66526426767385) (lf 141304224686305)) (node (node (lf 810733705035423876) (lf 17047249022) (lf 810733705035423876) (lf 810733705035423876)) (lf 68723570745373) (lf 141302345474257) (lf 3375413)) (node (lf 1318945) (lf 96718788228420168508112928) (lf 59930162339885) (lf 3457383)) (node (lf 15637733513) (lf 7315628109) (lf 2040023) (lf 85772107743256))) (node (node (node (lf 647215) (lf 123157516910646) (lf 647215) (lf 647215)) (lf 34638441930791) (lf 6241869851) (lf 3416479)) (node (node (lf 7896026205551422750854) (lf 15033172047) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103915996946589) (lf 61029942616103) (lf 3350935)) (node (lf 88521223381137) (lf 46734143692805) (lf 139104127590573) (lf 3375481)) (node (lf 129205167038635) (lf 1712209) (lf 140754200363224) (lf 131951596797976)))) (node (node (node (node (lf 1597603) (lf 136349911810076) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 48934106488855) (lf 70927023841393)) (node (node (lf 11879456909) (lf 12885549120) (lf 11879456909) (lf 11879456909)) (lf 66524816023577) (lf 139103053652125) (lf 3375385)) (node (node (lf 50031738724379) (lf 123159664394326) (lf 50031738724379) (lf 50031738724379)) (lf 106115691372719) (lf 16175145191) (lf 3391829)) (node (lf 12148056227) (lf 119311039013001) (lf 111225898279995991999184976) (lf 3539327))) (node (node (node (lf 319495) (lf 138550008840236) (lf 319495) (lf 319495)) (lf 35737416605713) (lf 66526426882121) (lf 141304359002361)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 35738222026797) (lf 140202699612375) (lf 3227943)) (node (node (lf 85837127663781805736230924) (lf 138553766936676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356260921) (lf 16040960235) (lf 3375457)) (node (lf 10846928735012479320070) (lf 1925325) (lf 991333) (lf 688135))) (node (node (node (lf 24740957921293) (lf 136351522422836) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 136904298930391) (lf 141303956250817)) (node (node (lf 47830836387863) (lf 117661166649416) (lf 47830836387863) (lf 47830836387863)) (lf 139101174472891) (lf 9445746397716005126304) (lf 3408183)) (node (lf 35736342732825) (lf 141300197630113) (lf 139104396091627) (lf 3441003)) (node (lf 127554490237064) (lf 14832738501) (lf 2089143) (lf 102264782405656))) (node (node (node (lf 1433745) (lf 136351656640566) (lf 1433745) (lf 1433745)) (lf 1396149973103861798) (lf 122060556427418) (lf 3383707)) (node (node (lf 84628054252196339615170568) (lf 15436734566) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 7084401006900703232156) (lf 1612349146718330918) (lf 3473729)) (node (lf 106113677861009) (lf 125907571875973) (lf 9298226494919463764140) (lf 3506553)) (node (lf 1053944579064430763) (lf 62128917192777) (lf 141304224653501) (lf 94568469331996))))) (node (node (node (node (node (lf 548869) (lf 10469531676) (lf 548869) (lf 548869)) (lf 90671650296583557193433100) (lf 132506252353737) (lf 139104060407996)) (node (node (lf 1695919) (lf 13893058618) (lf 1695919) (lf 1695919)) (lf 12819292327) (lf 53332555767837) (lf 3211535)) (node (node (lf 119307817394327) (lf 16912449615) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956091) (lf 1908841) (lf 3375433)) (node (lf 8265006124671624773776) (lf 98530627489893313900199942) (lf 62129856897071) (lf 3391869))) (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 12617996333166656798742) (lf 70927023808577)) (node (node (lf 14027071633) (lf 125357211287616) (lf 14027071633) (lf 14027071633)) (lf 1414164371881812010) (lf 69825498701911) (lf 3522841)) (node (node (lf 120409073885339) (lf 138552827412566) (lf 120409073885339) (lf 120409073885339)) (lf 105015911309487) (lf 16175145189) (lf 3473751)) (node (lf 11611185285) (lf 8560262142083443769480) (lf 132507192107217) (lf 10470088732))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 11879702701) (lf 53332287332377) (lf 141304358969569)) (node (node (lf 99516339626131) (lf 15302418532) (lf 99516339626131) (lf 99516339626131)) (lf 35738221977645) (lf 106390194929471084095537184) (lf 3309867)) (node (node (lf 8117414155484147122316) (lf 136355548954736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35737953509409) (lf 68727060930667) (lf 3539297)) (node (lf 12282355879) (lf 1925339) (lf 1024053) (lf 15301927012))) (node (node (node (lf 95118293049477) (lf 12214362166) (lf 95118293049477) (lf 95118293049477)) (lf 103366241058964) (lf 123709622395033) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 136352864600136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100906021037) (lf 130307497435301) (lf 3178809)) (node (lf 53330676293649) (lf 565315) (lf 139104396091621) (lf 3375473)) (node (lf 32438613270563) (lf 647239) (lf 8658034793) (lf 10201194520)))) (node (node (node (node (lf 1204357) (lf 13892812828) (lf 1204357) (lf 1204357)) (lf 130303739125901) (lf 8265082710607389065360) (lf 1720445434923434078)) (node (node (lf 5435957261) (lf 126456320278586) (lf 5435957261) (lf 5435957261)) (lf 31339772813337) (lf 68725718556701) (lf 3408145)) (node (node (lf 972865490711134356) (lf 15033172052) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823350956079) (lf 62129454243913) (lf 3260747)) (node (lf 2886000675) (lf 1646665) (lf 110621361578709332567638062) (lf 3539325))) (node (node (node (lf 11074084997) (lf 13892943916) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 53332287348821) (lf 70926889525345)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 104466222637226) (lf 69825364418591) (lf 3326235)) (node (node (lf 981871590655615122) (lf 131956428636256) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866527) (lf 136905372803273) (lf 3359067)) (node (lf 15369281669) (lf 876621) (lf 141303419117745) (lf 12214255623))) (node (node (node (lf 10268778629) (lf 13893009460) (lf 10268778629) (lf 10268778629)) (lf 12953460909) (lf 66526963769417) (lf 141304224751857)) (node (node (lf 702645114753925252) (lf 16643981379) (lf 702645114753925252) (lf 702645114753925252)) (lf 68723839311917) (lf 123710025212065) (lf 3457325)) (node (node (lf 10671579287) (lf 139654620758136) (lf 10671579287) (lf 10671579287)) (lf 96718788228421268288241696) (lf 68727060930605) (lf 3539301)) (node (lf 11879637157) (lf 6241787981) (lf 13724936103171109584948) (lf 16644104312))) (node (node (node (lf 385041) (lf 13893025846) (lf 385041) (lf 385041)) (lf 103366241058964) (lf 1008925627905540248) (lf 3252619)) (node (node (lf 118208171548823) (lf 1695828) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472885) (lf 129757741613220) (lf 3506491)) (node (lf 106113677910169) (lf 1613893) (lf 139104396091565) (lf 3539313)) (node (lf 10994736881380318601250) (lf 1695943) (lf 17249018089) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 12544200349672429617172) (lf 1720444884026638398)) (node (node (lf 5436219409) (lf 139650460008506) (lf 5436219409) (lf 5436219409)) (lf 35737953542169) (lf 139103053766813) (lf 3211543)) (node (node (lf 1269787) (lf 16643981396) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 66528037642313) (lf 3211601)) (node (lf 93469629776035) (lf 110514274869385) (lf 9372022478413690945710) (lf 3441023))) (node (node (node (lf 13221798021) (lf 125355869110316) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 53332287348809) (lf 70926084087873)) (node (node (lf 46730922074131) (lf 1695939) (lf 46730922074131) (lf 46730922074131)) (lf 104466155389082) (lf 140202833862875) (lf 3473693)) (node (node (lf 85835946946058649289785356) (lf 126459138850916) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9371810785588483047582) (lf 7315742763) (lf 3277151)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 1597575))) (node (node (node (lf 13490069641) (lf 125356405981236) (lf 13490069641) (lf 13490069641)) (lf 12953460881) (lf 103971162662587912732344344) (lf 141304224686273)) (node (node (lf 1237015) (lf 13422420040) (lf 1237015) (lf 1237015)) (lf 95509714816837451367415836) (lf 123709622460577) (lf 3391797)) (node (lf 35736342749213) (lf 106115691421873) (lf 68726792233005) (lf 3506535)) (node (lf 96768164659336) (lf 14027432133) (lf 2039991) (lf 94568200896536))) (node (node (node (lf 9961593105864873607174) (lf 125356540198966) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638441930775) (lf 6376087579) (lf 3449251)) (node (node (lf 1253401) (lf 15034081376) (lf 1253401) (lf 1253401)) (lf 139100905971885) (lf 57731273252903) (lf 3375425)) (node (lf 106113677893785) (lf 55530236715013) (lf 130307497500845) (lf 3408249)) (node (lf 129205167022243) (lf 53331750395977) (lf 2072701) (lf 136349643374616)))) (node (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468971) (lf 52232641372183) (lf 70927023841377)) (node (node (lf 10805715081) (lf 13893107776) (lf 10805715081) (lf 10805715081)) (lf 11511308765289750364184) (lf 1008927827197264028) (lf 3408153)) (node (node (lf 10404368998033204142098) (lf 125358687682646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691372703) (lf 16712016103) (lf 3424597)) (node (lf 15369281699) (lf 8560262142083443769540) (lf 111225898279995991999184944) (lf 3178881))) (node (node (node (lf 1122439) (lf 139649520484396) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 48934106505241) (lf 141304359002353)) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (lf 35738222026781) (lf 1843297) (lf 3260711)) (node (node (lf 103914386186389) (lf 139653278580836) (lf 103914386186389) (lf 103914386186389)) (lf 35738356260913) (lf 15906726059) (lf 3408225)) (node (lf 10847144907794593103878) (lf 1794255) (lf 991317) (lf 1106004))) (node (node (node (lf 24740957888517) (lf 138550545711156) (lf 24740957888517) (lf 24740957888517)) (lf 8855301943827497320592) (lf 136903762043081) (lf 141303956119745)) (node (node (lf 47832447000599) (lf 123158724870216) (lf 47832447000599) (lf 47832447000599)) (lf 103916399665325) (lf 9445746397715736690848) (lf 3424567)) (node (lf 53328528777241) (lf 1153027620231151792) (lf 132507057873069) (lf 3178861)) (node (lf 127555161342088) (lf 15906480325) (lf 1892567) (lf 105563317338136))) (node (node (node (lf 1302663) (lf 138550679928886) (lf 1302663) (lf 1302663)) (lf 1396149973103861782) (lf 1810525) (lf 3178761)) (node (node (lf 84628054252200188107210760) (lf 16107044943) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9298023808194401632412) (lf 1612345848116068390) (lf 3506497)) (node (lf 123705863905425) (lf 918844288368394372) (lf 1957999) (lf 3539321)) (node (lf 1417261) (lf 53331750363153) (lf 139104127525053) (lf 98966515908636))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b24271472d8002035c0dd806d0092000c19080e5008e008c0148025004e012c04880930912123c24385c90c751b26366877b0e991a6644287b3003d18ee259863b109619be422855710a918ee1d7889b11d2238431cc2ef0bcf06b413443af93ce24ac1d784670225122609e86b50d6e19dc33c871f0d9e08341ea84590a9610ce46d88a10c72245220ec1ad04e10f5620b842d085e10cc2e285c913d20f54425885d13ee215c29485f487ab044c1d789e713e10ebe453818112550eb6049809100960124037806d004e00940148023008e001400183ad075e0f54162812103de1ab43b286c487ab122433a86f90696107413186d90cee1ad436683d489131acc36583d5827a0f54106441d883a083436786790d6e04f4244848d0bce1faa31cc53309ed179e46d85cf921e22842abc46708ad12ce3f2845b8fe214b44f544598b9e236a22bc181022510762aa855107aa107409e86b50cee1c7c20b842d0866115a190c06d00de01240de8279012602440388027004a008c00380050006000434a86970d321a6c333866b0cde19c435486c30e1a1cd43b186bf0e0a06fc4f183b5024227940f482c50f3e1d6c396806d00de01240de827904f606ec06b80930122012c0388027004a00a4011804708b604f435886b30d6a1adc33e86750cee19e43a887910df21ddc38f86cf069608342aa85510aae0c8420e8417085a111422bc9e908ae116442544578222031425988b50f72238422b8969132d12ce259858f93ce146629a893a8967279c0ef893904b2229a20dc93b0baa247a190c1bb0642107420b85bf0835116625985ea8837116431d841b0c25107620e8457092212ce42b852510b5115e4db88e0883b12cc2f543218b1e18e428c8321082e10742df8458883b107420b432189e60c8422b85ed083b107427d44578bce212c42b885d0a5217aa190c4570bda0c822f3c4b30922270a28cc5070a3217ac2598417086607740d685e68bd7211442d84f784b2077a259c4910bd62382248c9e71221116e3cf87710e5a01b40378049037a09e413d8095012602440258071004e00a4011804707aa12242468491041a1b2436586cd0cfa19d433b87210ea21e4437c87690eee1d341a584f701ae116c258845709650c864fa832093d31f943f887f70a5227aa190c3210b9e270e4e188e08b9f27a448844b38376173c28384f50c2e12cc4fa89ec93ef211442f865310b927d6487891b0c8e245a4f6c9ed13e71fec2e887f693db21444f689ef13e3277447349ef88d6118449249ed8bea044c4568181126112ce28384f30b7a143419089a913d224e449e865512550c864f58321096527ae3f885eb0fb10c8619089e90bd6212a4f4c9e710a10c861f98939114e1f1c49f85930641173e27184fb0b9e15fc2f6861b0966188c4f488eb0bb623724f4c8510bce279e29685eb835a07722f3c93f0bb6247a259c5e7113623a447088e50a4e12ca2f3c5e7126622bc49e8949080e14b42f4c2590b6d179e48888a1122a14b4259c2590ace16ca22dc4b308b6106c2f585e909f6184c2d2858e8967108425985e70b9e138c27a85090c7618422f3c9e709ea179c30849e789f618342f644f780da01bc02481bd04f209ec04a8093009601c40138029000e000427c84f7070e138c2d0841f083a185c31c85ed0b9d0ed61da811d03dd279638686a900e201b40038003024207a41db49e385a6098c36c86770d6a1b3409e820d07aa11d429b83b6837b0014001800101c606f434d89e18eca1afa4e2c9c5069927764d488db0b9223844ee89df8a5617d24eec8db0b8a23a42e488e1116a17cc0d684eb04da13b42b9803506fd276e4cf835093b326cc39e46e58dca108c33d872a93af09fc07d89d58db61e4c34e45878b0e16044e9c077076e1a1c3c1870c93a306b447049cf8dfe1d0e3a28742939b1e2439f49a9935223a42e288da939726cc3b349a9935226ea4dbc52711c926a64db852b12fa212c4db81ad1351272611f89c78b0a0d444e2c611133f267c3c849c38a56239a3a9c77b0ea5270633d86e4937f14ac27549bd890e058c26349bb92f2239a4dcc97d109526de47089b58b92236a4d9c7930f2126c63a9877b0f2d26161aa89850bd926be3bd8778935b19f439084229357129c26349a989d617f413449a78f2e1b7e3bd86de934b1e5c4d1c77b0e49268629588e0933f1e4c37b4997916a032c27684eb07be0dfa4b9c17f01110c8612c8321133a265c1b14321864225ca4cec25902de0d8a4cdc155008e03fa4ccc077009a1a143c0867e932f05f404449958916131a4c9c195039925ce19282590112014c4b949918f121be23c3c7890f0d263e0d6826c931b0bbc1af498b8f261d424c4c6f7130f1e4c36d49858ef2260e3bd86fa930304f409d805f023604644bfc00b00ee19a43c186868cdb002c337866c92fb173446d497b8b962382380c67b0e0125e62df88da92ef1e2438e497585de180a4b9c1df03c206440e64971881a096c2db496f8db609fa4b6c7890dad25ae0d2826892d306740d5801e878b0f1400f4967818a007a254c0e10952108a4b2c3f912c7122426549618906128c263451390ee144c43d495f912620ec4a382bd060a257611f834c92b709a41358959818a032c0ce801e92af0a34149885c92ab1ec43da82930f9d254e14682910fb1) (ReplayFast.packedGroup 6 0x11c1ea82fc892320ac3d488230c7620ea1eac5c909250bf601280270122024c036806f009206f413d8279064206ec025804709f200940138091012601b40378049037a09ec13c83210376011c17e858f0a5a215c2df849085fb011c0dd8025004e0244049806d00de01240de827b04f20c8417e81dc8407011c0118029004a009c04580490096024404a80d7037601b403781bd04f2024c13d8135040e0f542e58047004600a40128027011601240258091012a035c0dd806d00de06f413c809304f604d410383d50b9a080a354c69709671e0c35443d587aa1f5c3ef841f0fb10f561ea85c90965081e20d86bf059a0d2c10386f90d971e24365441b85a6098c103841b0db11afe35f845b8fca116c362c5c90fd51afe1ea86bf13691b0e177826a8d7f172445085bd122e14d42f5c5eb03bd19be062826a8c7725a423580c50221116612485eb0f9e23444828459003d17ae23585f506ba044a20dc77b0d990f5620d884f0f5a212c42b88450a5a17ac0ef8249011205bc089842d08d6119c230847510aa214442984870c620f5426589cd0e39106e20d84f991c21e7c0ee852b1375106e24889e70f8e231c47d88a7083607740ef896904921166062808902de04320f5c5bd0fed04d6037813503d601b402481bd04f209ec0dd80930122012c0138025008e116427c8321092720c446d863b0926077231dc5350a6f16f448b44f98376011c2e584b39062228412781d70927069442844598b9207aa20fc24f034a075a1d7c5750c0507ae01280270122024c036806f009206f413d827903d60c8409a81bb0096011c20f820286430b24190826312da1be2101c3af040610ce48881a91061080e2198202883f17340f543af91362384416824f0352075a190c2c906950a8e3c186c28407229c101883683d706ec025804703d61162101c24f03ad07ae09a81e300da01bc02481bd04f209ec0dd81170126024402580250046011c1d781ea83df16fc3fb41eb83de04d40dd80d70122012c024806f004a00a40118047000a0004101832107aa06fc38f86bb0cee19ac35a86c3027a0a8c0f543af875e0eb4247841f109623a43cf882d08730bdc134441f85fa107a219c52d03b9107e0ee841b8b7e163a1d7c2b9057e124c15a8438875b04f41a5838793221aca190c1ef0376035c04a809100960124037806d004a00a4011804704060f5438d871d0e3e19f433a86770ea21cfc35a813d05720a8c20f41ef826a01b40378049037a09e413d81bb01ae024c048804b00e200940148023008e001c00280030002039434b869b0cd619c436186bf0e0a07ac0f681bf070e0a8c29c81ef06961bdc33e875109f60c8417e879e8643141c0ee42fd85fa215c0d4882285fb279c0d2883683df080c0f784b28407123c243863a83df04f435886b50cfa19dc3a8871f09f6105c28381dd0f3e077c0f78845049e208a0f7c3af13ce111420d413580da01bc02481bd04f209ec0dd80d70096011c002800300020c8407283ad05fa0ae416982cd058a04d410185370cd61aec0df866f08b206ec04a8093009601bc03680270052011c00280030866142427187490e9619f433a87210ed216942d0861b0b0213e40f786c50ce21ab40908477084216f421688db122e1b5e29a85f48cdf06ec06b80950122012c024806f00da0094014804707aa1c6c38e867d0cea1d4439f85c9083f06ec20f84b28a6f01bc00286c3076a279220fc41f0927212c3cf8268883f035c20f83af0cdd107e0028003085e131426584a3083e186c09086ad0ce21b140f7853909f616fc2838475091311ac2fa447590ba279c49d4439911a279c42142fd81ae06ec036806f009206f413d82790002000c19080e5075a10640ff813301260244025808b00e2009c01280290046011c0108007000a122419d834b0df21bec33a86770d661b2c36b8779027a0834131847f08ea150c29b89e5076e19ac385870f0d76199c33881bf0e621d7c35684f302420a8421c86c90aa6172424984bf0b7a0bf43f547918c9e17d217ec8db0ec60bf42998535128d0bf608981870106077c0ee825f022604440c3807f010a17e442482fd10be0e3430485af074d17e60ce80c50ab322ec00f443989e607fc3c887eb03fe04cc2fc84388a33101c1d344398ab2124c2cc84bf0c6e146421c850d0bd91e462a1847f06761064099848f090e15642cc85bf0f221f943f887f90fee1fbc296895988ca1dda3c8c7911386163e2c7852d10ad1e460ee879f0f2211ac23389308f3f2744425479183be0774089811104be02040418087030e1cd44f3884905fa217c1c683a709b218223bbc6510be91cd642b88c712b1122606b81bb00da01bc02481bd04f609e40008003064203941d680930122012c0458071004e00940118047000e0014244826313c61b6438587110cee199c33986b50d9a1cc43af86c7027a08341da85370b9606ec06b85cd0fd607fc09987350b32153c24984bf0b82146628c88da8ee314ac3adc6530be914663b1875b0a5a14623b1c46b122d1d6e0ef81130eb6097c04181868eb709240b7874d8f7e23bc04447358b8e1562396c38d074d122606b81bb00da01bc02481bd04f609e40008003064203941d680930122012c01380250052008c0238005091211d44f2866b0d7606fc396845908661b262a58509041a)) (q (ReplayFast.packedGroup 6 0x97c0d6801f12b613ac0ca85ad0ace0e9c17f83ef0112053415b463b83c206b44cb41b9809606e43cf863a8373099c06b804b0116011c0108491037218ec20f885d122e06940f085eb0d93172449d45eb84d20844275441f867604cc2f584e108d6107c424884f05fa19e62e985d50719107e2358113136a107a2f5c46b022217ac0d487348bd711ac088811303ba078411285eb1322034a2f5c1e104d2084427588fb083d12463db8043008a1eb43dc87cf13ce11ac17e41b9809618ec0108047004600a4012808b0096024406b826703720cec0998093004e19e424882cd0e961afc099846b0d9e044c12f8083030e17ac42d86c91387174c42c45eb88d604442fc87770aa6174c2f5474b839e11d4235811302221cd44f38849109e1adc2fa825f0ba61754041838d030e13641d346798042011c01180250116012c04880d704ce06e419d8093004e0774112825f0cf21afc367c4e108d626d435bc5f50b5e174c2ea83a9074e0dac1c646798e9620ec49d8917059a13ac2a18567041a2534367848f0cf21adc09e474b88d61d2c2fa85ab09d51d2e47d88c70e9506e60dc863b93e2212a0dcc1e103be010c19d8133138618ec2e481b893a3077c02181e1022203144db89688c7707840ef8191008606b4424884f10ba11ac08985f50ba617542eb838d039a0e9c04184d9030d06e60ef804303c206e4463863b1275270e3b188510bf20442133c021008e008c01280270116012402580910126099c4e189cd8b9a1faa4e1c2a508b71fdc2df87ea837b078413482590fea0ae417787f9091e153c0de42a58fb21f7c3f285350fd60a943eb824f034a0782152c7e50a6a1e8c3ec87df0fd204cc152808908b6270c0d681cf0fe2154c3fc82ef0ca60d940a6835e938709b406789918032174c2eb81cc854b09240f081df035a08bc3f885530ff2194c4c6426781ae012c0458047054a099c44d896712f716fc45049678f6a227c456846b0a6a044c20f87508ebf1734422451f8eee22ba20fc1a503ba07842fa8269044a094c2e882f7011205c43314267854a04cc025808b008e008428f88b50f7201ac425875f00960084023808b026622d43dc806b1096099c295897a84cf012c0108047011604cc45a87b900d6212c12781e1035225ea035c24f083e0694175806b04ce06544b3451f854a011c28f85c1132126de1b5836d074926d61dc88b707da0fbc1c083a2932326441f1c52d134101ae10a821707c601aa4d0c5bd132f16fc4884991849e07840d481a50b7a215a28fc047054a147c219896d8a5a14d42e5893a8867093c0ff843303c1238e18d80888867172c2e684328a3f011c152851f0f3f14b429a86db8d7e24ea28fc24f03c206a40d286db10ad0a9604980910096009c012802900460a9444d882d0f3e19ac42582d30a3e1d7a398c1c70e61147e29585310a3e238447286c911c519ae3dc88b50aae19ac474479f809620b40498091004e009401183d513711d7e2e088e688af070c145441b8e8a1e321eac26108ad0a9606b80930122022c01380250046011c01082a5083600840238023004a009c04580910126035c15283d50ea31c2c422474b8bea16bc396c5d30baa1cb2385c5cd11410f560108047004600a401280270116024404980d7054a0f5429985210a5a14d438585cf8b7a173a398c31d05151c2e49d894110ba251c16986c887ab011c06b802100460094013808b0122024c15283d50b7a1b6a382c11302de1ae404446db8b96170c3a843d5808e035c0108023004a009c045809101260a941ea86738b8201ba2e7c5c110ad0f5639885cf0ce60f522e7c0430b9d1ae61f683ef074d163e235875a87ab001c2e685c70ec6245c101875b12110a961ea82a51051116633d86b887ab11641ea870508b20f542de858f0ce70dac1b688d108d60e92335c5bb11b6239c2a989a08aaf0bbc4ad445790961ee445a88db12b60bbc474855311c21e7c4cb826c8837208c20d852d0b9620da20dc82310561ea441788290406170441d42038aae11ac101870a876b092404442a58f5220ac1908831026b16fc41d41218f121d2a037c5bf10a1001e427885d08d6115c101400585a604d40498091009201c4037806d004e00940118007000a000c000841b04c6278c36a870d0e1e1c4433e866b0ce219cc36d86970d5a1b1c07183b504fa0a94090475190ba27dc24447318f8e23ec453893b08d61c2e089816f011209240dcc1e103be06440dc47058a6a1b662de86be8d9b067413446bf8b92245a2f5c9430d9225222c7c5eb0b1d154e16a8553091e06f60de820c8bd7010c3da85cf8bd61f3a2c7c5c911420c8448b449386d613b222cc459035a16fc2dd88a109f2246222cc1ad0a5a1164275854309260b5410686cf0cf21adc09e848f0916173a22cc52d035a078400e84591131124e4f3852d035a078411280430926097c190894d09f30bbc134449384b2159c45743d58f8e231c453891106420d6e2df893a864311ac29a85f502260d6c4ad42fd874e0e941eb838084f7132c103c6770e81080e23585290bea19742e985d5071a0e9c1d283d7082506f609e86cf0eda1ada09ac13500da01bc02481bd04f209ec0dd80d7012a024c048804b0116009c01280290046011c1038203004a009c048809300da01bc02481bd04f609e419081bb0096) (q (ReplayFast.packedGroup 6 0x1f9429a87eb139a1f640dc87f903820bb417587d50fae06f42a9817683831f643d187e312d20a943ea41b985de09a42e48177835a1fc209bc70d076d00160008049004a024401080470116012c3f28029012a001422d406f864e0aba002c9910fd61e8c3f185350a0628543ea4001800201bc00285ad0b7e228445d855714190016000804b12f201bc0008a0f0009034e15e8894800b01bc00085ad000a0ae4249895a800b034c0008005012a024c0488025004628242308467085a04dc35986750e7e16fc487890d0c6a13240dc84a70526246c2ee887081a7011c06b806f011600840bb81c10572034c3d382cd12d61ea2069c2b901a620244ad40d3857204440628113057e256c1e1888501c604bc06941c1800216b4010804701ae01bc0bb8111018a044c000800501260244045802500460d7440888bb0bf2007c1d086350c66243c48a81710a6602240e081dc874304dc35986750df206e41a882930606115c438435d8b7e00020bbc8b702ed0c86196832f0111091e45385671155080e2dd885e82f307cc15a41778d7214b41d0406f800201bc2e0800082970c644714139894e184a071c14b01a70ac415a814d13c901ae12380888003001406b80930122012c0458027004a00a40118047004200040358133136901ae06b832101c6034c45a87b9113601ac416866b07a9034e19080d30f9e234448b88ad00d61e7c2ab883b129a123c2a9813912761ad40d6867703c21c7c12481790e09034e23585350006034c089835d13a1038e4f8833b01ae0c8406987cf11a2245c0bb81370d6a19dc38f817902260444062801f01c6080c0b889310c5a121c4a78417085e0f8e2ed892484071f3c468801f04c2241404481c10d7e11d20bcc42d08ce105c243893082ef23443e782b912b5038e06b813703721acc33a86f906a20c0c13b873481a709842358535136e1ae424883e28003012c4dc8021008e022c02580010266034c071416985d21812071c0d702ed034e00080d70116011c01087b70a6a11ac4db800302f2038c35c80d281c726dc021804503be0bf41d385af0e95034e09981690e59000602589b90002186c00187b6800f071c193828a800714d424440018116011c010800101ae001c3db80d708d614d408889b70d72034c00a800304061d42003c8490f5a211400389ec80db147c452400381ae10cc4b3400181ae022c0238001103a14d44ff872c8003001406b809301220124045806d004a008c02380210006000420f813703721acc33a86f906a209dc07186950cce1b9c14f87b70bae282e2e688708e6b115c43e441f859a0b2441187ad10ba14d420f41b98e6a04da002c049141606e400287d50f461f8c3f58a1592d20be4509c5c50ff125a61358269018e25a2508c5bf121d282e06b80470372282c010808b009600144da8a0f8b7e22ec3df895b05f228362dd891894170084023808b0096035c00281b9136a28262df8810936b0c84064811113e211ac3b188d10f9e17144ad82f912990c8640487a7101e202c40e846b0a6a0c841f141b98ce6001406b804b0092022c0238021037226d2503c9b30f0906460ef819103c126d60bb8991939a1f620bbc7b7137211ac0898991108a05dc3ff49918a6a26d44c889f8936b11ac29a85f50d7226dc32e87b502d220120dcc04b0372212c025897c837301244da81b90fb126d64da852d0a6a280649d85cb10b926d650089b4940b07cc10b41698222044c0618169003e02240e08a038496077a500c7b713ff11ac2fa864f13fb27e442889fb8b8a217a4fcc5cd0b8e24624dac00501ae022c023872c82f3119c0bc8112932326444da846b136e25b417e472d867627b43db846b13221cb408947b78f6e21724c8c46b132127b62f589eb90a227a62e488568e5b11ac35c89b70bea1744331817909b21e9c39649e5845602224f1c19f03b9264635c89b70eee1d2c4b6c0450cf11c760d0826e8d9f06cc35bc57509d5094e0d0843883d71e2435940058096012400287e504a614b429a81eb0fe118ee2b384ea84a70124002825308b5099e1ef83dd0c01094e024800500961f9413380950122022c0128029008e008412987d90a071fa43d187e306761fac1f1842d08ca1fbc24384170e3a19d439f84cb0c5a17443fd43e38cf20bf40d681dd03c213ac13482250d6e084412f4253800a06e602489cc800b012c002897d0371061e2348776800b06e42e081b912da06e413386cf067604cc06b808b008e0014022807f0f9e0e9c089818709b217d2002c04703721b3c35c89b704c204cc06b808b0042044c08880050c76034c0d4801903ba07841128253011205c43a5850307c51ede2e689168e971ae41d283a706f6104a39ac38706a900160dc800504cd1b3e2e68762800b173448b8831000a175c14688708c7706e42f5c5cb07590f8e1c685e303990eb62e68910837306e40258979075a0f8c0dc43a187720fb41f7838107410eb60dc83ad0b5b16fc3df43ad8372012c4bc81b9008e0eb403781a503c217ac4d043ad837216f41d644938b7e22ea1d6c1b904ce045c06b80930122022c0128023008e0084037833b026618ec4cb89e7035a089412f849304da256c27580c50572159c00f82ff038606542d684670b7e21c448c890f0526122c1d68303056d16b60d6849304da031408989e7044a) (ReplayFast.packedGroup 6 0x168a1e6c3cf079a105a514c2f705f21ff2513c5750c0d11e624084a508f10c5e2558316944b0c542c4861093c306c413849b781be129c4db4477860a0d3c37b898704a226cc010827d054e0aa451186130c22036406d8221031e11dc08f803d13c21ab2511c30711a928862c2860e943f13242cd8614862f0c5c30949cb8b0a23544e5859e943b011c0804a1b8ac2181a3a5c0130e9528661838670942f0be43024a158bae2092465c89f119521260098848941f17442eb888093ff15cc2b0876a93e30c1c09c476b909e1daa4f3c16502ba20524f2c86f003a004c00d8772936f111c333842313330e8434e499392ee105a4c0c0c70ed925fe3078973934a1082389c481090a1c4a1ffc307069a267c46a43f787fe0fdc46948d58b0a1842415c01310551b1e03b86690d8e1ab40f6811f0555234e25284ab13a521a6009886891a3006c39d48cd8ca618f4458476b803a006c009876a9197007400d80130ed9231e06680c70f01230e0d08268917f22d43c948b785f621441298559116b031c135489987f2274a434c01b003a1cba424c01d00361d123a5c01d0e9520ae00e801b0f012026329865111490fd60f2897e87531c6c39e841709960dbc1fa83a886eb0dd420b47e38dc61f0e38884248f771eec3fe82bd10051efe27684eb07be0dfa3ddc2bf059a209a0a7c48b02c604ea058c14f016203d22a3c23b0a8e274a3d4c42b0bbe0e2a3d3c2b102560f0a3a5c01b0ab10fbe3a582fc800b0b94002427b889e09ea071c07f01c50db61f7836c803f1f2c00f47938f861e4a3c4c7d10f111e0e3d187828f031f3c3c047738f621dca3b6c7b50ed91dae3d6876a8ab31efc2ac475d8f821d723aac7c90ea91d163d387448e771f1c39d47398fa61ce2397c7a90e5d1ca63dc87288deb00d41bf467987de19e2378c0430de10e361f7838c87130fbc1c4438b87de0e2a1e4c7bb0de9007600e83c88027004c1e4401b80360f2200fc8cd003d1e4e461801e8f13234c00f47838fc6007a3c0c8d1003d1dce434801e8edb226400f476b9092007a3aec8bf003d1d56465801e8e8b202400f473b918e007a39cc8d5003d1cbe415801e8e5322d400f46f5916e007a1e1c3c3003d0dae1b5801e8d5f1bd435746818dea1a021dbc73b076d01de39d80768e071cec39c46bd8ee61af209bc783026d002e3c1800a8de71e0c37946858f021a12368c7030da11bb63c486ec8d1b1d1434647118e8a1ca2384c7450e111a463b686908d271db43b5468f8eda1d5223cc79308f114ee3ae853a88f31cbc23c43b78e220eda04cc68f01311a4634880988d1b1a4c04c40778d1a01da342c68500ed1a26344807692db0b144c04475802611d22c6c3eb0b1909ee28b827a8e5b0b34396408b87e6022a071c08501c50bf64db82fc917700e44cc468b886a1a2a048c62901210db61b6896c8ec314cc4b944918aca12420dfc05913cd00f601e81be88070f9420144b587d212d2258c3e90961013601c804c81cf00ec07340e580760392386c65b1175024e1f980928cf30db433c437f86d60dfa02dc03f00b510461f68410881f0fb4207441387da104a07ac04101e903ce02080f28de308a44c941cd808607322cac3f30b290e361b6838c87130db41c4459787e6165a1c5c36d071503c602080f086bb05041ae468b81be108a334c68b00ed002e334800a8dd71c0c37842518f261baa035c25100d50cce0f982ae86630ccc04183308b1b0edc2c6870d0f061d824e8c04f02251ece44387b2939b0b940fa82ae9373014c08644af895e12b44e949b58376077a4c4c1a909e11d9603e807b06710fc61f883ed09bd1a2e3b2868a888b111422687ee88f711ec158438186d60e0218ec31f063a02221dac2570769260e1f983ed0b6d0936028824c8f671ecc0444215835e13aa0cdc19b03e608524b9c25b00ae077a4b7c0df02be108c392c4c7040f081c392496b849e0d7a390c7930e4210923c8c5310f211c4e38983b692d303fc249835492cf150c303495b8516074413647798b7e246a13dc63107fa17b413d877891c711ac29a805907490d2e1488305069626243bd48bb8a5e221623285f48f3f171448d477b81be09fa39ac52b09d91a9e0af84ca8d4b114433a441b88361a92350c77b0d4119ee33d86a68e0b08fc14e87048d0f1a1c03b472d88a60a7411f86be8e3f0e1427d470f8b82218233ec67d01be25ba382c63313091b9e11181fc8d7f18d40b189848d67172449f46958b7e253a33bc9cf099519d61fe84ca8ce30afc0ae834e8cd717344304667888e059407d45f9890e110c1b984168b5f146c2754105820a075a2abc3b70ce21c3a2a9c5ed01f61df428fc7450d49140e1be84ec8927260c350449185ce07d410c4475835e077427584ed07be00c41bf445b82e225ca219c4550bd9107e28d81d887ab0c34315834c87431e4c390435d815e11ec097432982fa095c1b1432785b209a2152c52b049b06bc0ee422d85de18120e0c24b011106f629985b882ef09741268088812702941138088812316142538614811714f42ca8233045a0aba037c09301220d4a025c9150caa243a024c231044e077a012c77b0e3d0086189827e800b0014044812306520ac2002c1f100dd000602480010042011c0118025004e022c0258091012600140bb845a837316142ce41778fbe)))) (q (q (ReplayFast.packedGroup 6 0x243c48c8811094e122c5464ae38b8a24ca570c0df06262b1c4d3813895bf2b141478a3495bb21cc147885295a717142ac4ac58b8a214255fc84f051e21ba55dc5c511dd26562e288ae90db171443f486791de171448447af88362afc432441b852e2aea1a4cab70a6a08dc0f08051008e076455585d10bae174c2ea8349141e24a4148828f01be22c4430826904da0ae417782eb05da02d44a8883f10421ebc2a7841b0bea1194568441b8c36197c49a848b02be17ec20d80f88f5f174450782911162252c32e8adc8693174c2eb85d1156e14d411b81e1008e07644ca8349068a0d1c14b8291156a2aec134826d016a1ebc43d8ac50bea0e7456c47af8ba6175c43c88670f5e21b411f882514b60bdc17a83df10fe2004511879d0f2a19ec22c878701f203742a3848f10e12b162eb864f158926562ea85d7156e14d411b81e100a20764555899515a62b7430d865f0ca619744a4887b124624bc14784a710b609a417682d910360f7c245815f06262a3256ec5d30bae17442fa8465073a2b4456c8adb90f60a3c42d4ad38ba6174429a81e103b222ac569839d0be22b662dc85b704622b5e29e859695a71e4456a88ae932b17542eb8ab7046e14d40ec81bb03c226544328abf114609a406f8ad3097e11940368ad58b8a2282569c5d51146174c45485990ba222943ab88a709da13ac1cd85f50bfa198a4cac5d30bae2adc29a823703c201440ec8aab132a0e6c23285f109da27b4568c26904da0bb40678019039a020c117818506c526562ea85d30bae14d42fa8a930eb6186c562828f132a2b3e49985c5121d26564ca8927159b17144864995894e265442f891904d20bb440f8ac9890e25ba4cac4a715921cf44ca85c510a22044565c2ed04d12b2625383a113661a2c52a858512252b1643f8a358b8a21c23abc4a70b0a13f451a8756956f2adc5624ac786260a0a27ec50909f92b1629a85d5158710b45608a9311421f7c21a88a295832b04561890f08762432561c447086a2472560c7eb0fde10bc3f64abf908a0a3c3ef4ab7956e175c3f58abd852221c22a3c243027617ec08e85469577254c4204ab9904a08fc43d4ab78a6a10b42fa8ab5085e10d43f7865114252ad62eb85d510e60a443f64ab3852e0a34558c5d70fb52abe29a8aad80b20782555c53500ae0782554c62d0271224e17182ef11260c1c4564aa78bba178c4a78aa5894e2492551c0310701212649a89330c3a24ba050c1d901420772407c80f109106e61c28437094e06e22f4c6570bd10ffe31583fe954324142b08573105515b6482856d0aba20aa54fc22b045e065a54ec1a304d12a6e16282a88907120c25284c689870ff42614a9981da044a54bc49d0ada181a4dac17b13692a5612c81d8936b05ac044402d84da00b402d4281936a0a022a6c02f00b5151e2a685469527197c2fa4a9193aa1dea527c0df087e0e145274a8f93461e5c3094a8d8c2627642634a8b81be2a1a544c0b7017a002a4d8c58513612a1e1c28424950b14c42fa44ad895a16141c2897e950716242c189d2806f00c401b81dc9503011c0ef40d587fa143c06a499582be265253fc1ad09d526c646a89b10a0129f6284871f8b0a13ea34cc5850e3d06c60d8869894f7148c2764a7989da13ac2b9837e8e0f26cc46a459b8b361842341c1a50871018e342868300c50c3e1ca84fb13161c1a11dc30f04760d4a379c0d702250b5e34386f305ad29de064826a94eb270413f489988022262539c9d914a929c629184e907ae29be2dc85b1044e165a535c43b147a26b437b4a6989d6099c01b837e9483152c2cf41b989f61d5c388842081ab18a40dc40d181a2003c06a49c582f6224612b8364911f1eec52046cf8846266407d43df87be224c2df888887bf0f7c29586ce87bf0f7c367c88d0b9222221efca6914d6174c44785d10bae225c43188890b8a173444a88430d9e06b4413826909d613b416582b905de0f7c01a889111060dfc2c2862b047e0c3424489c505221f72536c15f01f529ae53588430b9a2222535c1ad04d229ac44a85c5111129ae2fe84ea94d322242e685c91086263c4464a678ace180a532c3dd09e1298e388875694c306ac0ce86988d7f113c35f42cb8a4e18ea114c2c105950656114819494bf04941584a4d8ef629343454195832a07ea0e0c25b038128f63168a3c94bb0c3413f4a5b834a0b7c1344a5981be03ea52bc5c9127928d638884228e831a843a042cb85720b2c16782d11086209c4018269034228d41354a55894e183a529c5f514a3175423748858a522212527c7e30501293638886e294971ff445a872e8eab206406687549493200406687728b4b0bd4063826e8b0f16942cf840107f2161a523c3130272201e4d3877a88f3047423c47559032031c3aa4311819a031c2ac40db81b60c423d2c7a5100e274a522c3130c21162e2c5861088ab115446d4a4391f223143e289d29483057438245258a4a0dfa188c31104fd28fe484801d0026006c3c44a3d82ca0d3a3a5c8ef0e9528ee2b3860091a328e4468401f8ade15e400f4a398ace15cc00fc901003a004c00d801e91a324e447d856d003a004c4684a3790b6159c42b498582ca261251ac0c7019a1a62519c2bf1463058c1a74a2f818e03343c14a2d8902131a01dc03b007203fa515c2ef05f220122d1c3e507d6) (q (ReplayFast.packedGroup 6 0x276c0b187d4867b2bc4036c5d7067a091c2cc853500da186c2fa84650ba21e7c31488a5121e2c24424479f8c36166449a8ab70c5e25bc4a8406d867a091c2cc806d0f3e254c2e88ae512a223344b7c22d05de180c1f085e70d0609a42bd819d03560f1c39c88b5093d254e2e888b08f3f1e7c036c06d146a01b42fb833d0baa14d44a988a116020c9c1ef831315ca2b0c4868acb12dd2b9629a875292df2044487815f15c9254e2e2806c8c1f03344a9406d848e0cf42cc853500da2464450875b08ca194c11682ef0d8618e41348603033a06941f0831109fb1d542bd406d848e0cf427e85d50a6a01b4457860f12661d4e2328a928c1f249c25387530d160c9c4d183df0f2e17c6189813880db14d419e85d51586174c12384fd0be217d43ad806d1012228c134860f090e28aa2f8c5d30b32175423285f112de2c1c4528b098c722b42583cb070c1d25be451822d05de1b0c31c82690c0600cc0ce81a507c21d742bd88b50eab0f1c24f460f81be129c21189a30f2e25bc515826b04d2183c0ce85850ea92c1e23f84871456181227ec5d50a6a2194439887f0ca61d6c3b0846510e221d40af84fc867b0a4419e8b058bae21c255ac9110b86246219ec33d15692bf62e28926867b0cf457e4b03938e24b257ec2910a6a175c43a84650eee21b2568c5c912550cf6148833d141d2afe0d686b2867b091c31b85d70679276e15c82e307be27c418389da867b129c2e28165086a0a4443f87610176121c2638747151a1164181833d060e04ec1ef811714e70b8c158476190020be43b04953835609c23b0c801116a09a4135819d149113f625384350ba621e43b0858514e6131a123c5d7048e13f44a98af109fb14d412385d7157e1fd43fc87eb0b9213f416587f0957f0a4443d887110fe172443b863b835a18ea3b0c47f090e285c40042478a6a2afc5688761115e22842e488a7048e29fa3b0c7611292245431c8afe95a32afc57e8ad50ec314d42e885f508ca174c2eb8760955714d42e885f508ca174c2eb88b112961d8612c8aab033a2c0c0ef8761073a16dc2dc853d0b2e020c1198ad096072b640e6840b010608bc568c36306be0bb40c24aab84b214d42fa84650ba6175c54a8aab03c201445684b01835a081a55fcabf15d32ba42a34afd8b8a24523cfc5d10f3d2afe57e8abf0fea193c3fc4abf95fa0a442eb8abf10f52bfe2e4893895fb2bc414885d7146903862eb80e095f7172448f4af98846268c3cb813895ef2464327891495d7228c11f883295bf20f431e883e957b228411f88308f0f229c11f88368a8f151c32e86531291151e455864f115d050e57588b10c8a22aa070c54701c2050c20d85e5157a1e1c4fb4abd8a8e03840a187af0ca60a3c3c3887e9103218414788808f0f151c56f80e18a8e1e1c55e878701c206b40a1820715df2284329891895730c4c46a478781c206940a185470a6a2bbc55c85c500db17545618787097e2a4c0364ab985222ae4327895310fd2bbe07081a50286151c216846508be17143c3829115722afe327887e8f0f2afc3a986531146186c32988cd10ca129c3c38ac910092afe404893295730a4455c4ab791620a444404ab3845607ea540c871051e21424c6c855051e21d24c0cad512a70a4451a47e7807e010c0ef41438bae050a3f0c2971141050e3f08a3502851f860a1854701c20a3c56281ad091f1714103c5c31221050e2a380e10bae081c14881430f5e22840d683498b92229a0a1c207028603842a385350bea11942e882370bae1d4c2e980f9033a06ac0d2898d05de1b0c24780cf0c0602bc18c82b5050714fc0fd40f9851e14d42fa845f08ca10b43d6885110a62afc42a88610ffe037c25383490176057c21183df0e560c4c33d89c1050603e40dd8a80840f050c07085470a6a17d423285d1046e175c3a985d310e21ec443782070692123c3d0c5cd1081123e4c682ef0eca0d940a68184840f1ebc0d685c910ed050e07085470ba208dc2eb87530ba6050c50782070f5e06740d582f904d6031c3b942078a6a17d4232887508be21cc253886f0f6210b417983490c0a0d7c1b2848f08fe0c0c0aa887b0c522a320a1c0e10a8e14d42fa845f0ba208dc2eb875305220a3c3c382f30c0a0d940a186c310a6037c43085350bea0bcc302836502861b0c22f885308ca215421684a70846081c3ab47878f5e06740d582f9130209aa3abc5350bea10b4179860506be0d944e2847f02aa050c26386c30c521eb442d8abf0296123a3a9c91910fe0a3c42f81ad14ad151e3f580e109fb17242e687f1035a1f62247c35f06ca1d940a68089045e08cc0ef839d0b6d0d2616e835f02960c6402b834783be09de0c881cc81c308dc29a81d903c206ec55b834915de1fd407085f50736119422f87ef0fda17443fd85d70fb6174c3f984ed0b0a1fc427e87570ea609dc3cb8090868b254c3ed40e1869217543f6861b15de1fd43f087a10fce08dc29a81d903762bdc3ef8345068e08fc55987d70fb2175c52d85d10ba61f6c1ef843904d209b43fd87f30ff20bd405a8a230faa1e743ca89c108b21e1c56380e10a8e123c3f54af78ca62bca577c3490a6a08dc0f081d915de2bd63278af38ff22bc62e287ea95df14d42fa839d0ba2174c56c4aed8b8a2542575c6490cba252a574c5c515cf228432e891495cb) (ReplayFast.packedGroup 6 0x8b41ae826a832b0abc2de8905010e021408485d70c160cda017c3bf010e0f040ca801f11a207f401781fa8b5716fc477459d85c61672017c02f0b3b172c427419592020f041dc89090b3a15f44df83c1010e07ec0ca819314f6171c427839b8a4607640ee85ab027e0e6c4ef49bf8b7624122cec9010ad624242cac5c311f50d161dc83c1077e213c2e6874a85b7172447d42278ca216ca109c5c91061067e2e489128337173448c417985b627140a5834482a3067c4df41238b9a217a034c3fd0b39001617281f3000a01a415a406b844e1652002c2e5000a0cca034c123002e01ac0cd400583e6005c0bc82e500d2019400e814b06420ad40a88005066e2a7c11982130a812a0e45288ab113622c40dc88a89503180c1f0860494f30c4c13e4a7185f6289a0bcc2e5024e05e22d9c49b0c090f6e2db83db0b65293632e8a4c94d707dc15a45b58ab616442da4525834609ba1eec4ef09d60f742924a4d84b20d92524c55b09d528fe09382b0947314fc1574a35892e18124f2c603152e125c2ae89e4945f24fc186887694472b4c3c44a1f8ad2156c51f49d593aa09fa2b8c8b50d9a183c3c4455f8ae2157c51f47af88d21eba4ebc12708f911de1488476911f15a453845a383fe223a0a1c14313ad003e00a800e8b3718a42cd45878b46161a23bc62b08ed276e31689da941f18a450f49f1894e29aa447c133111d275e0018aaa87ef0fa41fb49b787d62a0a44cc3e5113124d614789d6895f0fa425748d387d2234a406c01114f11e9640687a488eb0a444db424d849a11d234cc5090d3124a62188a8a847718ac11d414f85a2053a028c52d00a1092e07b824a91d718b44f848698c56288a071c07b01c520ae2eb8aa68d670324517401f8aca007a33cc561147117e641788688be72414415438d808a0e321c5c045071517be1778a668213174448d866b0ba2246c55f8a0f0212174448d85d5125210d42eb826904da02d457680df01ee0be417782e3104222c4125889702ba0c1454880fa82a702b408941098ba2246c33581530bde04242e8891b13be1aca0a9c1090ba21fec3e986790bea054c2f9826d04d2032c15285d1123613ac2fe8aec8be7054c2e887fb02121f4c33c81ad03560a9602c82fc82a717443fd891b157e174448d826d01961efc35941098ba21fec48d85d51252174c4a285f308d611a44758935070a0a9413680b50192032c08488210f7e24fc2fc871b131623ac09f81dd127e06ec0a942a58ba22afc48d404f809e0a944dac1e1044a07324c0c2fd12d7032c0d5826c919b07d415a48498aca180a3f0c0df087629b21cac3fd0a1e0e52249c49301f51ebe298865b0be91e9e03d805301ea044a3d1c84b0372214a390c8b50d9a183c39c431986320ad40c981fa8257129c526400f8256006400783c70f4e2acc15a429b870a1c8212dc7a304b60a6c3db424d8a5a0932101c20310b91e8e428825b0b4f16fc42e45818ac2180a2a6c5c911410e260228388814317144a1405b8142016c0ee4405892e27fa12dc5d704b50bc6178896a84b703dc202806d04b62602202c405051e0a6c43e440590ba0a54420434586be0d8412489b484b7174c2ea858103722b72125c06d068a04fc2a641b98a1e16140dc413f8a5606b44c787bf006a13b2017c2e30d9900b6017802d0c9e04fc2eb87e084632004148880482db171c42241538a1613fa09fcaf5005b00bc11885d7019e04fc01681c0827f1ed43d882910f45033e44f87e9052221ba016c531005e175c1a2823104b601b4067802d035a2122078c4a7084100b601681dc819f14c401785d7068a17542e982310496174403681cd039e006400886cd04da03c406788cd05f2171420d40f181e21f943f687f3070a1f7c3fd87db061a17d42168a53019e0be4170816d027e1fe4198862102a6128454784208463174c298802f0ba201b411885a7080a28d42eb8a49068b1ebc1a287de949306b44c786f509d9169e2dc85a70b6d28d601785d7109321242a6c8cd0b92229c1488876868f17243f842318a62174403685d7046100be29885d100da197412c85f50ba6175c0178231846216cc2db83db081e01f41a342318b4e16e451a807d0462153251ac597077a103c1a3c0a3068d169e29e85a70b2e2b6403e854d809215340ec49718b6616dc1ed80a7081d00be12c8a3503b2077c017805b00fa25c420685970a7a16e251ac25915b2135c2068363045e0734008805b032126362e488ee930321ac147884a8b03216414788788a7716040f4853a92df12fc237495390ea0a4445248cd90e20a444504755877a1d52440c5c910a11f864c0841a8f3f1b345244757818e09b220dc87f052222ba07cc5c50f110386531842480db175c07c80e100da174444040f981c201b42eb80f9067b173454040f981c201b42eb87af08360cf42ea8add10a2129c420860b0bca1a2c1d0873d0b8a217c4fb85d30f3e18a456d82590eae03e23cfc5c50ba6216442f8841094e1a2c4d1879707421cf421d860b159229543ff85850eae096456d47538fc2214219ec5d701c201b429a898d0ea61eba123c5cd121d0386036899080a301440d781e080db14d4123806d01c2186c2fa84650ba21fbc31487fa81c3175403687ed01c214d42e887fb067a1fe44ac87ef0f3e179c424c6c50fe11e7e17787df05f2))) (q (ReplayFast.packedGroup 6 0x1a0c4124873857e058c54b47a9885a118c4ae84a710e5030e1d28a0a80ab05d402a80c30f4d04461d289ba81d70314075811100b21ea23b9c2e30d9a0e6c4b580c50ee52bb60b184c3859a0d3a21bc4a7086e130a437c62d10dd2b9641e82c1104d13c613085c7134a25321bec37d09e12b76043827e95b726dc3084ad988860d1254bc62d06a21bdc4d988d50ba621e24f2c39b055e09a406280cb03261dca466c0cb13c103be1c580ef0855193e3028a810c06125c2ae874a8923193c54b86050c06125c2ae876a836b0494466801a80cf0ba45138497093a019c0da849100251b4e32789e50c09166e3278a66848b019c2484077812e01dc2cd86d3048928160d08a049567129c4de49e3834606dc3c049c5812a132a312c62d0c4a22b20a2c1270289218e186830710c526ee43e89978b7e21c21d2c3a51236175c34a83a58bae17841d28abf0db2178c02c8ad3137629da1d2c5e1074916562de8910874b271455f89970bc60e344b5836b0a5a278a1b5cac9074a0bf40df859506fa010c1b549e3956617244f189169567278c49d4997957e29dc2f1899713772acc4dd8aab128126ee4dd81b9128e16fc48a499795a61b6636c899695a706b42938acb84da032c3df4ac9818a03a40884ac38b92156255fc5d7137d28e617486050c0628e41e740b38f9e24ec29683a50b2a02ca55dc21506fe13a24cbc99712752ade5478858956723f449249bd885e26f2484c90901e10b9e17388229073206440d81b9101520b6419882d037220e2555c5bf12252a9e42188eb10a5258616f883c805f00bc4b089d285870afc1614a9f85c609a2516c4a514591de63bc894e938b175c4e2471f8a1e1c7a392c62d10a6212c42887ff094e1c9254ac5cd10212a3e3d1885a951721642e6891294f706740d5879294ef2844498497b92f622b250fc19d035615624e2c9bf143e27143b180590b9224ec29681ad0b2a227c1364a5791262532518c5c51299287e4df89c513c701642df85bd122214b40d6859504da03140658558938b178c23649bf9306267e4cf8916934b16ec2e0885e933f260c2e08850877f01041df828a930716fc3db495d890e058c3168a8c8e4b0e140b184870e4a03c2484c819070a202a47ec5bf12190b0e1618842828b125c0a248f78b7616fc48c48f38b7616f4136893d034606dc3c4468982ae058434448ef85ce289a401c81311d6200a46cc92711d622520acc159098d227e06280cb0f01221e2e28a569107129c57c44c38c52130a437ca33133e23aa3f4c19d03561e02372c6cd04d61b9413445ab802600742d546e580661e020b7c17d02de02222adc5690ab617ca35bc0eb02211aa60d486b68ceb118c2fa45ab80361e0a2cec2e70c0516560e189e2898b1314217844311b91316486843711b5015602a817502291156226845485870b0c16482bb100512d645082bb11110b0e44182c31009116e24384c4879f125c24e85f28793158427743c18c7e18121dfc1c701110106020804305150ee6487849b10210ed63028565092e1d2a1a2c6370ce90ce611f81650c6e0d52190c11d13a505e626584730969007e00f8178800b007c002431d803e0ed20e0c01f0381004e00f80128037007c00d401d803e0072178c01f06390b6e00f832082ef007c0bb4195803e116a0a5c01f0295022600f808881cf028c05481de81a314bc2fa40cf8156047c35480e681670df41b540859062289c488402f898e0f3c264401f8b2a23bc2e988fd010a007c47b80d1021202cc3f48abb121200bc44f89590bae236443780cf061a04c649480f38e5627043bd40d18a560b6a059cabb1212061c29585aa803f007c2e988fc810f129c372401f91de007c084802f113e02140dc88d9010e1fa405985d710dd02ce253830d0d16269404840878a6a11ac0ca402f810e00bc042c5d511e500be55d89090ca6174c47e8109003e0214001802f0671021620c85ab110e2aec4848653077e021429585d702a203cc30182150c720bcc1e4813101a202ca043cabb1212194c00f859907820ee404382f10af618e41a243398b3a23da043c8870212182c04380850bae0ce2443cabb121224144438344920b194c480c2dd0c0523ee319823f057a219a443cabb12120b8c00f859907820ee452d8269035a15ea433c293060a0d32382c1650e09213e163895c905f0a543bd46b98bce1a0c2bd45e9804e22ea2d8c1ab07e516ae16d88ee86330e1421042b186320ac22cec1b911b10fce065827087db0be453b402f88d200ba00fc595120214c42ce88fb0b2a007c48083ed07e616c432785c312111676480859507e60fb400f85230b62193c43345958b5624122bec1ad0595157e1828a3287e30b24518439b85c609aa1a5c3030699073e0d28270805f06041f8401f92020efc017856b003e16542af419580b21ae2017c901005e24141df83c10b7a23ec46885bb143d00be1cd882f005e24041df83c107da0fcc2988abb1212234432785e91306227c0e78195110e172c15e884f069609a21cdc9010b3a24241e083b9073615f24c6c29d0699203e29381ad15290e6e4df85270b8e213c0d6839b09d916761df83c1131a23421a5c3b9077e0f0417c880f021214c42eb898310de175411b88f3066e1fa43d788f702c6276a19bc15d06950656042859d0b96213c15a81950cae) (q (ReplayFast.packedGroup 6 0x2284316830d005e10b43c889150ba6244c02a83f305f20bdc15c816680ab0184000802f085a1e4448a85d3122616141b680c311420c343168851051a0244000802f085a1e442e98061074a204411a8054805f030c03088a1061a18b400080a9057200bc3c889150ba6244c1b680f110a20be417b816790222af40b189c681e31614450830d0c5a0a34078881101230fc437b89871366297430a809101ae1284215890c81e30ae445082e905f60f7c55e83fe805f0ae4186862d11da22e43de846308d6243446d84a701e2214417c82e305ee20441ef883102c623ac4ed879d0f3608f411c86eb0e860a9c15481e9023200ba078c30d0c5a0a3407884a705d20f7c475879b0e22174c18c89128153030c03088a1061a18b400083f310a20a340548791122a174c489858502ce0fc437b89871366297430a809101ae1284486836d0855059e0308001018602a43c885d31226245445083f310a20a341868811046a24341c68add0372035c46d80590a6a238c0ba83a6815322841f98851051a0c343168463121a02a4078c81107e21bdc4d98aa8815311ac46d8463121a02a40dc80eb8ba6244a054c5f7122a2bdc327406181520184000846b0b9a2114072c13f069102a60308001074a1e442e9823511460e34541809980b214d447183a707ae104c03e80a904ee039a030c00101860e94316830d00c20ae404c842d085e1e442e980e502c617340c582f70baa248c4908aeb138d039621780eb02cd026603082b901860c34316800101e2058c2e680990f22174c2ea80e512ba0bdc25388331246272449040e58c5a214c42d80e510b10cc611f81d98a96272a04cc30d0b9a118c235809912ba129c09f8afa81e30184061830d0c5a00040ec87910ba608d41c685cd01e2204c3ff881b103228a411f81b913b6202c441815500b21bca078c7910c5a0be4078885300b214d44718883074e035c0bac3d7082605d408942358baa000210ec5c9102d0766231846b0b9a03c417c82e31026200c3cd87110ba62422078c7ff10a6212c1748aa70f361c440788385138501860008061085e17340c586cd0cde16c4077418b8baa214a0b3c5d5102503ae21687910baa015621684c5071a0152030c0c3061a000403086cd0cde16c4075874512ba129c077c5d50eb903ae33786cd0192183c13881ad0b921cea030c0c3061a18b400080610b9a02643c885d310b621642ea885301cb02444ec8ab2813304cc231846b0e4a270a030c0c3061a000403087910ba6173442c87ff10b617541c68853156e129c04880590a6a238c3cd83a70e220f5c209842302ea1bca02ac0590a6a238c1d383d700aa104a030c46308d617343ff84910ba62ada000c0c30c4a00044508917061a0a4c030844f11b602641f982f905c620444448a330dee261c53c81bb037e1652030c0011142030c48b8293061a1894030809907e60be4171881110de222204cc001133d0186149830d121a19cc1f982f905c620444448a330dee1bec4c389b3135e29e430885ed09ea177c48940019616118431280c3074a0c344c1816712aa0a4c5788b07103a0ae417182f702c60cc41ef883b00c210bc221892511ce016404c80e506a21bdc4c3800081cb08dc11f81e10a66251a04cc7e904ca1ada000c059124a058c3e688cf12060c3407b825113662a6c15383170c26046c0f281e70942130407587e9013206ec56380e50d2e1a6c005866900be000411e868d0dfe0d4204cc5df03ba250429988d5128d01862438163160e0ae41868a8d0942129c49280eb0fd202644c3806081331fa458382b90f9a233c48186b10dee0d4411e823912d61e04136818b016a25b2030c487061a058c54684a7095612943e688cf120603dc12889b315360a9c308811b03c607940f381e90afe03bc0dd8ac701ca1a5c34d8137001619a403083790182000411e83fb13260262077c4a7124a12ac25284a10f9a233c07783510dfe1d0c26583f71132239c4a380590a660772077c237047e075c0ec8235128e014c02c80890a3a03ba0b3c30d0c4a03dc0b382b905f20b8c17b85bf1206233c3e6881d07be20ec0b1886f14661bdc37e898704a226cc23c802115360a9c18b811b03ca079c0f480e50d2e1a6c09b800b0cd201841fd8001047a1a420b3c5bf160d0566255815880ef0d4c265821d00ed025e0b38353012e132a230c625018610b43b989bd11421ef445c891710a20c3414983f305720be417182f710222224418816310de28cc48686f70df61bfc230898704a226cc4d7874311b629e415386130c2217b4241822103d213d428b858d07ee258a1f9c6cd0cde156450f83f2937b26f4585c5bf115926f63b989bd0b7e2174552c2f7160d26f6061830d085a18944de829312ae20ec578881d02c6121c5858aa515192c2e578881d059a121c0b1830d085a118447389ef15f12c260f483f6960f1b3444f826a93df08fc1a289cf06a126f6061830d0ee61894583846d0b7e27bc41d885d094e2bc440e8aed139e26f2583c0c3061a1dcc31284610b7e20ec473885d15e220740b1848715da1bfc3a18ad915f3251c57ac57d0db52bc617c80c9116a2a5e3f4827090e7208c57687fe8f530fac1f486148ee717340a2c5c1122d0446174814481870e9443288710222030c42087730ec20f7c43187a90f2221ec439823f1417) (ReplayFast.packedGroup 6 0x261c23b8493911629e406d82a7066e21a451282a90c26079c08e803d09621c0c3604477873609a453d81ad015e24ac15a854b03c6082223ac68310690f3618685d710e90e1e52c891c86e30094174881505f20c5e366860f117d062624e818881fb10944cc80fc8443124c1a940d9846a00961748347004a0b8c06c83df044200ec118c48701760c1c0b284470c5a025c338422185f204d42eb8230826b0be417183df060e0ae40b2862d069e1bdc4d985d510050366174802505f20d1c0b284470c5a018c24380d905220a7443e889310562a3206cc2f905c6018c17b8135019e0c1c1ef40cf890e02ec0b284470c5a033a031c5bf103900961a3851d004a00ee2eb824a804b14741a38165088e18b4174806300760c0c186830707be29cc08b80d90176121c1668387027608fc35a81eb0d42009439f84f081b329cc1cd80af0bae1e7a01dc165088e18b401d80bb090e033e576809786e20d1201dc165088e18b41e683df057a0d3c37b86fb0dfe09444d986a10e860c5c09c8a2d007609cc13580b501f6033c154403b82ca18b422382bd069e1bfc3a18a2d0df61a8401d86f71366184409c83170f5209444c38475012e008453c82a7055208840f4858301b2047c35686af0cd20dc423b87128b07059431682bd069e1bdc1288475012e0a9c4c38a79031e26cc15484470dfe1d0c51686fb0d4200ec09c8317017a02dc08f86ab0cda11de2ea88bc88eb059415e84770ec10f361cd80b5079a11d436682690066175440980c70eb90f362eb8760868b1bfc3a18165088e18b42c68344812f21ec369880080c714741748063061a0c1c1ef85d714b62092031c34705d2147403184870c4901be3668a5b0b1209a2031c165088e18b41e6806306e201bc30a809686e31bec37f86a10e862714080404d8486100433b835280530d9c01489b706e201321e6c3cd07be18b40b285831432189613586cd04d21a0c2c4c0331495160e2238a8d09561bfc3a18063068900263088a8d095612941f4858907ee160c0a380090d8d18563a081008b1b18b42c643cd80c6175c52d882508ea17544194345888e132c51686f70df21bec4d989770d42111c01d87a90202105c1e683670689018e05a826a8047008c03145b1873602bc3724387859a0d541c3813a8b171a0c41d451d85d216fc1c9c269035a1b6a1a2c393028e0d12278c10109e2105a201c60510920f3a1d4c8b50dc901de316815900ed0d1620187170e2a04dc2c5868485d30d1c088800110aa26fc1d485a900570ae40b2862d05d21ffc015885b04b60d144e7834e8057121c05d8165088e1664016834f0df21bec37f81eb12ee1a843a1813d0056105a174c2b902ca04cc17483df0b62216c23b851c8b630594316802d069e130637b89b309810ea64df8111075216a6186851d8bae21021d4c11110aa0d1c4df809510b6096c223862d0a3a1ffc05d8487068a1d1c39f870112ee21cc20b836f13da14ac2ba8988868b121c05d825b02ca111c3168a2d1566056426583f7068a214c200884b08be14d427a869d143a0ea228ec11110aa0d1c4df80950a3a11fc4f6885510b6096c0b2862d144e1454411823f06a61bdc4d986150b0a270a28ac51510a91476099885b04b60594223862d109a1eac2fb851d0e7a1d1c4d9870106a6090c26082a105ae16362558a8c8a3b0594223862d098e1456253818a89eb18b442387ab13662b6a16bc1650c5a28f41a9823b047e0b5a04ac59b13d900ae015809487e318b41a9824307e113c60148094898b125c4eb44c18baa2a9a23cc4790fde18b4016848300da09ac3fa87d50fca0ae417b8163090e110c4f787d6868f00041eb8479068d120e17c844504d511e61868ab0868f0f5c00083470baa2b021a3c11107ae00043f787d9068e11143ea895d094e11862ea87ec888b0be436686b2868f00041a381110002263c3ec43d7800207ba088c1110e1506262b98606812b111c20b84cb020202541e68393080601343408718828f18441eb8612822317343b984610b9a243c00087eb04c21d4c222887102222b0448680df15b904462ea877280cb049c088814700ca0622230c30d1609114e2ea890c888b175c3b943fb95020fea0fac56503ea085a1fdc47b093d0fe628a88ba87ef12141fc84ca87e318b41a98adb0956283a1ebc4ab136d0ace24e85790c0d083e0938111028e01941078189029a0aca03bc0770c2108e622984450fd50006000810904710e960658277836e09c211cc0010ef1026606280cb0e7100060008099159d013e008804e8133000445283a510ea0c341f882390f220db449785d30c5624b404c88df0a1e09dc42a82fd07ae0bdc495833110690fc6000890f074a08e4235827710aa2b441ebc52b035a174c406804f0f260de6062826c85fb1b342d8866f0f2509de0008246809f14ac0274239800229da11ac5bf126105d628d84ec82cf0ae413540f189e2080a054c29910f9024641c8812800300040488a0d122e02a44288167000611ac02c853501e2198a0b3c0910002246450689170152030e42885c3027e2442048c0910002030c00186630152171429a805908d6000c42f80f186da25ac1d382fd0b5229fa061c091000202a42e2885f0b9204fc49e40a9800227e2048c00100a9018658387b680ab1714017c5bf12990006061800100c2))))) (q (q (q (ReplayFast.packedGroup 6 0x175c2e280970165033e0d68a9e816700242df80b2816f0b340b080b6816713cc4a688e7154a119c41d80770bc601644b5823f071a2b241b580b30a0e076204bc5bf012d02de11e8350812f0e3c2e285d704c200941398007129a233c481829f0d061ba441d85e3124a10c436480330a1e08fc25689cb0a9215441db40958a66146203bc8e7128e119c02c8533080e0e9c2f1838c80672b4c4a3402b811208cc2db40258bae07ba003c30d000e1e8455f8007861a0c0c2e2800710c61f6c43f82e313c9001e2e2802503fe0c1c181800900ee0254003866f14c219bc020826b006603240ce8789078a0f0c53982af025e020c0fd4007860601041838265000e2984074828b03a2071c015400784ca0104171819d0356001c3c440958fba1fe41cd82e314e600cc15780af03261e0a03bc5c50bae09a42df8a5680cb10c41c2842514c61402003c0e90516001c0e8802b832a0432012c3070b8a00ac012804d112a0bdc413404d85c62582015c7d70d061fe2012c2690cde06940ce81ab0e5d0026305833b001217144998025033200ac315892f05962b42015c00900ee182c19d811110aa171449982e3111600043f782f913ce20540128095012e00ac41a82b9118223d403286f70df2261c12889b303d6184c02680bb01b62a6c3bd82a7023a12c40f482010e6604f42468136812f0c1c44582e315c5025615c87ef0676254c14e8931005a24bc3158095047e171449983cd05f2279c2f08b02812b00ac41a40778012182c19d811110aa1714499802500d306641344065902a279c261404d90ea175c11a402b85ee2b8a014c14114d5009e0d184ea8013033c4df833b0c16000408880cf0fb2059422380d90b8a059c42f85a90056025442d8009040a1bfc3a1862d004e100428a84c8804f0cec30580010222033c3ec8165088e03642e2816710be16a4015809510b6002410286f70dfe1d0c31683f7145a26cc42387ab028d0026067860b0676044400085c510be1f640b385a90056025442d80d9088e213442387ab10460024026802908fe12042428a2710ae13040b2884d108e1eac31683530476090c0a3879d0f3219ec34980fb0202009c03280dd031501964e989b711760fe42a280688053111c0b28028809b0024067860b06760444411816700021f6406c85c510be16a4015809510b604ac42687ab0542013423f8a2713d9013622381650c5a163404b804d05ad0026067860b06760444411816700021f6406c85c510be16a4015809510b604ac42688470f5602d403283df082a02dc22381650c5a013403b86f70dfe09444d98743001101de223862d02ca2a3425284ab009a02dc11d868709662a2408f818d05561bbc37687430f2a01da032c0cf0c160cec088816700021f6406c85c510be16a4015809510b604ac3ff82b300ca11fc3038565041e1daa032c5c50c160cec08880cf10be059c00087d901b216a4015809510b604ac3ff82b3088e05940cc862d009a019437b86ff0e8628b41fb815909e9019615087ff01b21f640b2884d0f56217c316833b06a60b5c11b814903ea1dac24b80648257111c0b2884d108e1eac05d84870053163401440d98fb2096c14e885c819f17140b3860b0676000406c812b04520f5c017834502ce0664138860b0676059c2e280d9025608a400083d7005e16fc067813505f20f7c1188062819f033c095881d0d9a231a04bc44702ca18b404b420582ca18b451e820506a5033e2df822901b20cec305800102ce171409583d7019e162c01743d7888e05940cc862d05a20a74148887d04d20be40318487151a129c2f18924868b0bdc17c85bf1076033c03142298256182c19d83d6805318b42238165009a0d1411d86850cfe2a3425282290e7a1d1c39f89b30cf625dc30881010052105a114c1650c5a111c026834504762b641fb83f10f3a19ec2f48100826b0b8c16f82e1107a033c40f412b82ce066413485c501b208a41ef841b0676182c0008443025608c409a412b8bae21fc09584618baa249a222c81f0eae09c4174c6cd05d1110e3fc84830faa21bc230441b883600ee19d803a883708a41ef80d90b8a18b419d860b00021fe423c844500da00b43ea87e50fea0afc0b18487088627bc34187d685d30ba440f422981b217140b381990676182c0008a9f04d21fe416f82e1107a207c01d80ce81b3059c2e28229060e06641ef8a9f01b10dc61688a9f07bd0b463fc829d129908a6186830707be066413482e30451096e12d87d88343231c40e41678c160cec01285c500020dc408889fb02ce1fe416883df04620c1c40f81a1107a0af451e86f71366175446c42d18c160cec01285c500020dc408889fb02ce1fe452d883d05ea207c16880ce85eb0b842b842d18b8a182c19d802506e20c34114c5d710fd068617a826904d622d401981a10f11059e3fc833b0bae106a037c2b9059e0b440b3806f0451096e12d802d10b50e1e14e8a3086e3009402a434783d61a7a174c0cd0f11036647b894c804b0d1c174802501b20dc41e683870bae254a1c3c0bb08ea0e1c315892f0a6218ec5684387859a05742eb8875069e1bec3508477047e24bc3c885d5085a0e1a23bc2cd02ba0d3c37b89b304a2261c2eb887509e224bc23b82e3092513c63c885d5085a247406f822088ef0b340ae834f0df21b2c37b89b304a2) (q (ReplayFast.packedGroup 6 0x1e04a8025000e0066046881c800f001c0ae8019004a250443e830d05220254315808b0f3a1c041a9823f0b15022e00c802510fa0c3431588d480c30a444ea80a080130064012887d00120c340038291012a18ac2cc892501be018404b881d0936022c1ef8021130e1bdc4af80b30db5022e40e82f90b32182c303808b015609bc0d287e9033a049452f82b504560a0a055c81d124a037c21a88c7038a02ac2908505070603cc21240ab8712141428d86c8812f001c06f8435061a0a4454880a080c300944928019004a21f400382910c560c340ca89408033009404a808d103a0064030408d85f20ea2030c007012a00940308683107608fc315815d06a61bdc4d988d5012d01861818307007b0f7c0468a7280730afc243816306a2273c56c400b8b9a2172003c007012a00942df87f7103a2bc44c140078b7e018401c8007004a0064315887d07be1f344678903057e052437b86f9130e09444d981eb14f2008415382a9144a21a4308818f015614e408e803d0d761af4151800b026e1a240f6805f091a030409e414980c2009401c887d0b32025400c862b12be173442e82f702571fdc583885c8073052401c85cd012a00942df881d07da2172059c51b0d5100e603080390dee26cc2df83df10d202ca01cc5bf0c5602540a4806100720064003834d047e009441d8683130500e609982b9057e1eec0958200804700e4011404f835e013a113c5490a75088632b85ee84030cec100414788d6051a046c2e30b61008e046802281531954054421585f6100a108c8f31349083e15f8336840b0bec159420182660b0a0fac2df140906d617281b483a3125c53841398c3e04e20d8c17d1371059e25f823882c30bac0e74061812a052401285bf00c20b8c4df4149804a07ba095c253087219bc0d840a182ba02ec07d409580aa00960128095001202842e6818d1385028601285d3014100962e6802481b318ac427402589e6025429584e10012182c01285990cb604040958a3701b2085403b870d06fd04ae0048025012a27ec080c70d027d009604a8019001204ac32885d50bae05840b38149086a063442d88410c560c3406f810107be0094434418d82b204fa0a4c52b02b204fc0a441618ca2175c29585d5071e04fc42d8853108218ac218830d029224a406f872b020227040b04149830e1f62095c5d5001202542eb818d15fa04ac0198149003221b40cac80711a904ae2eb812a831b27ec19d81351425016e29581ad049a016a098c50f070a26c2095c30d10d9025600c80090c16221c2e485d3126e04ac49c87af0bae1fc42ea8877145e247c1c680df012a23844948a750e5504ae4f685c90012221c00c860b0baa056448f88e102561fc42eb8877145e04c2095c62b0c160cec2eb8877145e1c1c34183ed0dee20dc3c38817059a0f5204ac5310ca20252080c12b02021ffc11f815d0176088204ac465080e02541cf8267154505a617c822682030b9c080416782b223720b0c02107bd056629a895882af171441e412f8ae617e2080c8230b3a18145408565020104ae24d8168820312543b54077877a223a01dc8f107ce0fac1f4897e804b269c010401980320a74012829710ba00ec03b8af8816f06b43644077853a0a5c42e829110fa1a0c41d823f0bee03dc2f089410b9224ec0d6837104d20be440e815d0c560c1c15f89c6807700640128386806718843158948804b00ec00cc025006600643158627128e18844a6887d15ea255a019c0190c4e0094004862b13061fdc2f08077071e00cc36d40a98c0a12542b68602804b006431580090bae009405487af02b102a6004862b06761ebc09a8afe804b00b43fa4019804a0064080812b01520cec4aa800913760a4c05b8157025e06fa0abc1ad0a362b2a097c05908ce07240e28195113e0452095c5d3003104063ed82930ba61fda00cc025000e04bc0958101003202a64ab80a91081040643c82931281006600c80b7020206b416585c502c100de4da80368203251c149887a816f26ec14986da80330cec4aa80090b3202dc0ab846700b204040df81ad0a5a07841128195039a044c00c8a9d004e084412f87a7081210a41d341018b8a0584080829312762c1c2848166820316142cc887d10ee144c46a87990d260404505415790d60a4c47340b78b0a143c0c685c502c2033c4dd8293119e1f344818af1160e0f7c40e82b905ee235441d879d0f3208fc38086eb0d26167c1a880b7054e0aa42a4855102ae0794190418d8a1e17140b089bb052624ec583816785ee0cc441d4161929a0a4c43f415990b60a3443d412b800e0094097812b001211a44f6852b0eee00942e2885f051a21fa095c009067604d409541478a6a01641b68980826b1ebc23481ad0a5604fc55784eb06da01640df82250bce0e9c108840904bd04ae09580090baa11a44b5838d13ba14d4152412b871e17540a3813f0256172449b412b871e04fc09580090f5e2bfa095c38f12d604d4287838508622354095879910ee1a3c34c41498b8a25220a3c38f12d62bec09ac1ad0a561efa097c025000e1f6c3f982930fee00b403687f50fca143c2ea87ed08620e14095c8d513621e6c13c87c2823f014c08a4101847e2902012c025157d037632a85270ace29a406cc5270ace13a2012c0250b7e02ce2eb80978bc22502012c025000e) (ReplayFast.packedGroup 6 0x63618a82a7043e18420a4c3bb078e15ea0a0c8090c0500de019883b0ca620a2018c031006d04ee1c2851109fd048e182882e823b0bec10283b50c0503ce2b184ea81a70da41b388b3072a2322037c5cb122101863888a868047174448b8019812a008c33580950046006403788970582254415f8061104101be011809500de2084079801880df0254011806100dd028611781cc804716fc0ec80a1023a006415d83df058e20ec164881d017e0ae401181b7040a24c40a080d302ca0654492812310fa0cac0a4412381be24d208ec0a10032217408e881d059a162a08ec01905720ea442e40d3800a1f3c2f981b5078a069c12240a1824601be03780190572028406983df057e069422240a180320bd4050406f80de00662df801880c30be43904019812a00640ec894e8033174400c405180a21b6a02ac40b037900662ee85bf0032008c43e85db124a10d406f80608033015414e829701ee171409d85d10032217202ac5cd00aa07642d3405580aa0254504811c80ab16fc02a415d8cf223442ae893880ab17740ae818d00aa18f4498802300aa18f430d8165069e1bdc4c383e30ef621f20c6c05503b20be43018543142e125c23f80230462050449888cf0f9a085443e89471542059441d863712760d3c11f86f70dfa1bfc1d086930e86131c2ed85d9124a250425484a30341057602a8641045216fc40e86410452063410e41238b8a048a02ac5d100a905062268447126103ce1668a5b107d008e04a81090046025434a402380461774079413b8ba20b42011c023007b025408489be804707ac04a8023021204ec18185bf103a0afc01e413b8b7e02540f58023021204ec1ef82bd0b1504ee04a830300460ae40f581090276251c3e688cf036e24c40ae843506820cfc1a18a7314be28fc2ee85d910fa250418580df152e02d40a086cf0cce181c4b384a30d462a84349893b034314242c3413b8c7e181430184970ad902a655086da8143207c1668a5b1079008e0ae81eb004617444df40238b7e17740548435060608e411d861b0c7a190443e8931060a0c2418583df14e60b8c157811703c6028440e8a5f147e008c0fb81a1152d008e40e816512060f3c2f9805b079608142a1883b067208fc37c89690d96008c10540a182ca02ec0508347027508ee18185d110fa0c141ef82e3055e2a04302860308f614fc2f94239812a037c084887c846b0bdc1d740a98bba0c0c2e8887d128e0c1431f83df05c628e405483fb078108c617c863f0782180c24b85d10ad908a617c85b283d716fc2e281d91299079e2eb894c83b3025408441c18bae24920dbc6410b65065625e84c482bb176c2df85d1124904ee243813a82b316fc4a3413781be1b3a09ac1a50b4904c606689e0824b033413b411d9042174440e40f3853a0a44098887c81d7079c15340d395ca0b3c06940dd8b8200ca06cc015001a1e0a057c095122216f401940958b7e00ca045c43b1355016e17186068067002448b800b0066016c00480d9122d016e00486da809b009c4f1837d0f0100ce0c780098baa0022012c0df08762b72004c5d7004a002404a80f700da21c4486830d01be00cc02681d915820472026c159001100ce09b80250066171c0928b0104d100ce004809501ee01b42ea803305720254012890d121e03cc58240338012013432888850bd600ca026c9f90067002415c8095009a0f7c092870d0066175c17b8131004a20c42e98915047e0ffc4894033812a0024386804d07be0c1c02d8025006624542eb88710baa174c48681951225013602682e30249013604580af009a0b7c060c5c5106102be057812505c2009440840af818207fc02d82b9012a0cec099815d0602175c012891910e21884186834f0dee26cc0808871061a188448a88d501d5016e004809501ee01b2004c009137e002448b80af0012016c06cc0070afa251a057c6db00131754004813500b6025419d802503d624343a9885113da14ac58286a90ef620c44c386f701b203740db4009827e02bc2ea800882d3183c45a86cd0ab1002602d809501ee070423787910ba606dc004890d122606e448740af826a016c04a86510baa174c0e08025121a2444489843f0a160e1405783df160a0a4406f877b0cfa1b8437186f70d1e1c440b484fb084620443068670815f0b8c54f839b0c0a2a043018a1f092a02bc00d82018a7e0ad20f6c5610e9507ae305811110a10766012890e8383009446d41b7804a24520d7c5c5122d016e02d818f9462245a0a4c2e5139a28fc2f9405b80b604de012891882630cec125405b8c160cec02d81110182009409f885080b7030404a89f90c4204d402d81010249016e07b802511b6214448a805b0376174c2ea89130262243209ac30d0bae00944384125804a214208ec0870ef503ce18680df13e103060128ab4812f14cc0e08190812b025c04a89be812f0cec3058095012e0304000802513da171c48c852b030d030604a808b8116214204bc0250fd50256130808b122e098404580970182182c19d8871061a00041f987af026a174c48a8911122614242e1891905ee20c455e80948183098404580ab8bae245a04bc26101161faa04ac62b03b1023606581b704d9022e012885d0116009400389470afa0094364408b804a28c2003c5bf000e1734012885c800f16fc00385df0011))) (q (ReplayFast.packedGroup 6 0x12fc20940a189be02821a0c4dd01410cfe26d80a082ff05fc0504183830602820b8c171014105ce0b980a0866f1254050433589a602820c0c18101410cc623380a086571354050432189ae028218ec40d01410c6e26c80a0863310240504317880e028218ac4cf01410c3e26680a0861b1344050430b89760282184c4b701410c0625c80a085fb126405042fb8936028217ac46901410bc632a80a085cf190405042df8cbe028216dc64d01410b5e22e80a085a3194405042cf8c8e0282165c65901410b261f08a64800318fc32a8000853f172447c429188ca028212dc01f07bd061e29a818704b50a361f583e707ca142c1b9830e850717344764277887a0c62088cabd122900062e0800103420442082c089038e041439842678a662ab2126c19d04d9091e2968502823f05f408f41b18e6206c4044808112b60432050c90f0b8a284449880a104962292050c933048e215417782fd014209341238855142224c449982ef0ca6099c2fa82690c062a0427287910d0613f2133c0a1049a091c42a8a11126224cc3aa826704df0bbc32982970bae00ac3018a810d71099e5088a5112610286499824710aa0bbc50880a112610936123885512660bbc18b4177857e219a0b7c0eb002d025e16e8096829702041b1411b86b200fc08cc0ed0515041e0768040801b003412640ef801a099a06cc00d020d027e006809e812f003408d402b801a00aa049c00d012d0226006816e803f003400f4081801a0bc203fc00d05b501e60068092808b00340bb4043801a052a020c00d011100fe006831c802f0b1408c4015817229b2006c017001a0054164829f05960a4400b800d002a09bc3c982c905061ce401f8729037203ba01fc04101b209bc03c827708260b24022803f08d60e9a020c017001a0054137879305220a3414187390c52010c01f82c903ba0b2c06c807904ee104c020808100fe01143c185d50eba06e4394806d0746291c1c084e707be1d3448280f8851b09dc14642cb852e0b262d687ce84cb13cc132402b89e600aa02ac4f300a9067e2d7819e848b09140cf403189e600c2069c4f301a502ce059819e82eb05d40cf409189e60242027c4f3009d0b0e2798a6e80ef13cc03b42bb883e067a0e4c1c9033d07160e2819e8397072c0cf42b38bb2067a158c5df033d0ab628d819e855717840cf42a989e61bc20e6c4f303990a96282819e854713cc1c542978ba6067a06cc08100fe01e406c874c852309dc3e540d9852203642b9829681b316b43e78017001a005413b80d9051a0a7e2958ac30f8d0a360408079008600fc0ef81dd04be06940d489ec81b3005c006801504de1e4c13b87cb0b5a1f3c020808100fe01e4022803f053e1f0415187b90a6a0fbc235855901b201b414187d30c521714523828c854709bc14f87c10b5a1f3c00b800d002a1e4c13b85d10f9616b43e787d30372174c3e4429f8b5a17543e7426f8b5a1f3c00b800d002a156414f846504de16b43e7813f05210a7e00b8015001a15642d687cf053e1ed4549852b05210a7e00b8015001a16b43e780330ba21ce214bc5c50fa10a363d989050fa109de2d682830fa600cc13b87b4850716b42e887ce84ef16b43e78531008600fc27b426f8b9a1eb2020c08100fe1ec414182a10bba09bc19a804084df1ec42eb87cf04ee1eb413787b10bae1f3c31c828c84ef09dc3d842918b921f1a141c7b100fe01e404087b30bae1f3c141826e851b16f43e342838f9e17043d68a9f0b7a06b43e34279812a156213bc5d70b821f3a137c5bb0fa1080e2e38202833f067c545426785ba046c1b0825702950996119859684b717442c78000820f05bc083873084a30b74302420185ba02863298604813f0d841b2825d029500ae299825906be0d9401581910142077a015c14d013e0e740154055881601f429985b715ae01520cfcaab1282067c45480330ba225120cfc19f05de09444a1419f833e179c49b415b87362a7c18d835d04020ac209ec15b027909462e28912849b0d941b0831f0639092e0198108848b016429081dc84870404456423b891618bc105411b86ca0d7c0be814a82330aa4153811902360fd211cc52f0911030e11c833b15ce246400185c7018508e632980030ba62c1448a88db122609cc2e8879104b214c43d7891b0baa10b43f3890f121a129c1c2823905ba08ec2bf823d92e6185a11dc3db12e216dc1b18765081d08e61af836502de08cc4b841a38022068c1ee42298aaa08341e984e2843f15dc2b188ca820308a408041438ca218f408841018baa228c3a88101027e15344534101915614c4080870d091222943ef802d114208e442281430bae129c432826b0b8a087c34542398ba2044205ec0bd06e908c62328754843f1cac457867b034e28aa080c2291156040444d852f0bea1d44080889b1142117c4518465114a11ac3ef842d115602d411485d710ca092c06f854d114e087c367815f0b8a22bc5158a66843f129c0a141018202087c080854d114e0e3c11488ab0a46294a080c8a10692228445581010ebd044608888b084532b542a3421d9142087410fc5d1000108761a4813f097e221410ac8091329082e2a782d50bf507ae188881083c7129c21341d98b7600ca0dec0950fd506de0b182cd06a9069e05d87e0834300cc48d80190ff50656156822b03f1) (q (ReplayFast.packedGroup 6 0x1814171888905560ac4438820f121901ae055802b122a01a404d883100d6145c46d8a0d035a09a415c81310fd618e454f88a111120a7419c86f705560ac44c3887102462432035c14d11b606b409882ad09da067c48a863104da021c0ee8397054a0acc29e806b0575021e05a81670fd6072c0e2887106220a5440882b102be021a0a6c1ad055a13b41c780358f7e00d44c74127953a0532055c9170156049a0a6c66f074a1562055c917015621c4015891500d206b4295813f0baa0c9c0fb8489121a042444486290fd601b452341218bb62432015c069005615f448c402b8056246c2e880cc81c7159c0a6402b84c20484015891701c601a20a6c2e30c0504860348121035a149c2754121914200cc0908068826306b4123824506f207142ac41218ace2832071c5ef1419027e07b81670c6a2612034c069013d023e17e860080d301a42f2813080d3076c450848f12320bbc0348889039e038a034c12103b62284247804312320bbc2ca8917122a2444034808e824316540b78916811f0a840b4860b011e08dc1af8365029a04840c285d70ec90486047823706be0c0c04d8831048205a440882970a12152c3de88b90baa064c486887102421d2427181f711b60ddc34c803b0dd61d62090c7eb130e262c3bd869900da236a047c2970b0a026c418816910220b14284854b0f7a22e404785a10ece1dbc3b489b30da20484104820d045207a40f2805d03f5023e14b85850a12026c418854b011e1d3c3ac876f09c629f42cf83910c52236c0fbc535052217d2047c2970b0a026c418816910220b142a587bd11721bac3688209041a07a40f283d1011e017c0fb89b303f707ec31488d3144107ee3de88b90baa04e44868303095e185a0fbc5850a12152c3b3859f0c5200ec181813880d3076c450848f12320bbc03441db8b2a092c48b41cf81362464480815b0459038e1af836101c600fa0c9c0810306003209cc35f06c205cc01f40a7857a1c1204dc1390326246c01988a1049e04e40c9891b0066228417580a706be0d940d2809a832704e42e88916827304e4506409b8436085c04d814d03b504e617b80a70c0504763148108814f04e448c85790aca1d2c08e881105ee181419b847f0aea24442b7891514b622242de8917039e064c3f58253014d073e314816e8327057c2eb88710baa24340c9873d011605ba0c9c9b30be205be2e8891a82730334103856b122a296c44485d710e2277c295813f0baa12241488109121a1fac036862f148d04d617580a682630024093c5d1114200cc48d40cd8b76245a053c8cd0ab203140e7409f8a6e2442022c127147e0ae40228831057a22241638851056a027c0fb831104d5027e15c804510620af444482c710a20ad411581fb032609a2022c5e5137e011400283110572073a022c2b90676222425a82c110a2246402280cd116d021e2a980df1219011638e813502621562021c91905de0fca012c3990585002614b80250b32030c18183690cba09642988329133a0d8c2fa80090082042c02483db068a16da012c025060600ac2e8891b0cba09641af8b050626222416e89f8804b1fac2e8891b0cba14c401685f500860a4422f890d004a2c12021c8db0cba14c42fa842d0fd600ac58285d5121a0e1414780df0fc500ae29888510cba05bc022802b11120b64021809f04ba029c2db402b90a219742ea890d0bae21c42cc80450606030c3f580df02de17d414b85d11236096401685b700421b7c3cb8087149a00ac4b78320810f0bbc48c8139052204fc247404582de214432e85d5121a17d421685d710e2174448d8599008a222418980c30fd6037c12c802d06c616dc0108087064105be42885d5121a05bc141404585b2027c1af80e300890a0e32e85f5085a175c43885d11236166412c835f06c60bbc16c81551232222418980c30fd600b406f80210dc61b7c28f879701fe04e4023817303060124020416f8afe214432e85d5121a175c43885f50ba2246c14b859906060994061853d0fd6037c12c802d0b7205bc46d813f12de0e14488831d0a16010c27d88890eb22704010416f8b32030c01682590fd619742ea890d0bae21c42e8891b004a05ba0edc22b008105be299831680af015c0ed40098bca0bd42fa82df13ea0024450405b866e0bf4009400f90a20b8c02d800f069e21443a582e1083a00a61708029062102560d6809510a100ee01d816e802f00ec00b41438076155a038c2cb00e100763298142803716fc41840139196006c00e801304f101d60d6837880e706ec0df403b8076241c2e288ec80e30bf4304403b86d600ec2ea8902807723b414f803b11fe23c41f483e7051a23b4217842107421cf41b58903050621341d983b1075601d4039807107ca166c11082f9113a1e940b1845a807723c414688ed085e0dac48185d1121618a401d428d86e60df41b88283109a0ecc1d883ab00ea01cc0388375085a0a4446b88ed051a04fc52143758506213444e82cb05de17d4134814109ca0dd21bec36b0496240a18bc3170b710dd614f88ec86e70dac481437186d60a5c481436b8b7e23b20b7c2c502dd00e631b8038851f0a3c3bd43698cba08e2000c6570001080e2fb820286cf12fc331435d897e19821acc4bf08d90d5625f8470830b12fc0c2434f897e127a1a3c4bf0cc90d1625f840e8687) (ReplayFast.packedGroup 6 0x1f64086850f0ba221842c2814110be18742ea88530bae210449480df134601943cb8a450c2209d40984141821a05040a282d710a60e140a187d90ba221842eb884112521c9c347871e828b17942e8886100661dc442241438ba221842f28033108a050416f89eb05ea277a0a0c5d110c204341c785d50f460a5a098c3df031604be09789fb0bca17444308033108a0b7c4808201066e27fc4f4412f821a17942e888610066211425385c50d16217c39583a105ba080433d873d08fe069c21b87ff0922216a086c5e50ba22184019884510960434097845f05221f644288853094e220442b85d71082171406f868b10be27dc395867b138201b40d380210ffe0f7c1288405120104be425846b0219018606f80608243095400d40558bca015208dc5e50cba1914422803310c10436086884502331794125410f865a0aba086c10d0676179456289f6821b1b5c42541078c522952068c65d01a1040e2e4881081df132c23984c881db0bec53840e181c213ea02dc8a105e6016c0a2816910a1016e45082f30bee2bbc02d88510b96244430281890c06125c0f640e988a2113c3fb40c58122247a01bc0c501dd006e00d803681b30a540af827a8183122c353407380b2036202fc07304f900de418815700be03a407685f7006e20ec060805f02061ff40af852b02121d6c50a85d5085a18e4419882301be02e449a830306260f7c10082dd120a11ec087410385e6180c3028497021d030607681071076030441e82df021a043c19b822d02050436060883d1076041c19d814110620bbc086410f8ac204ba086c5cd1045041e02f80e981d220a2082c29704720172075c16315b1017e02f87d6806f20ec41e803715bd017e41d805f0a5603b202fc0eb1076017c08285d1107e00dc0018675105a20c402e85c9106d0416060883c8207208c2e6883080bf20ec17a85f5059e0b7c02f40ed842620da075c297107503a60198023107d017e41f8033105101762b3852300ee2aea00bc05f00ba005a06cc52d03c101a603489be816f0e142c2823c813316dc2dc853d04c901a648b80b700d213e40c74069915a00cc2ee894e808717042df804310a1002e02a85bf001601540348a1f0ce501a602a80690ce5024649f81b9127101562eb89170016172449d81ad137d014604888208017002c02881c10132036402a811300a2043407481c308c605da028c051018716fc2f280c28103149c29886d8802f03ac00b400b80aa014406c80990226002c17a80810187016c4df408180aa03640748099021a044c00582f5038616fc0bb405581d20364028805303a6052a006c0590662044a005c2ab00a2036400685dd0016030c001805506c60964090405581020d5c02a81208187002c20c809900a2036400680ed02060c0c040835700a6044c0f083590a622bfc0614103813203a406c805106520d8c1df81d30bae0d6454c40ed813203a406c85d706b2044c4e881d50f7d026607481c700a20262074c05101b20034098803f06ae046204cc0ed050a0ca4020400b8bae0364028800b06c6020407480988017002c074c5bb0b7e010c4df400b81b200fc0768051001a0d5c14581d315321064005835881b30314082400b80b203643b18363007e03b422b810d113e002a04cc2ab0bba253c0dc88e700b2014412b814d0651014602880990c8619240c7409980a2026416f816e8133014404c84f90ca61eda04cc05103ce014404c81af06762ba204cc5990bae0d72028c10700a203a40e381030386177404c870e820f03a414480e9038e0224028811300b2041c20c82ab021e05d44d2410f81d2071c044805113a2070c03484f91445041e2f188fc8207022408f8107021d03a615585e30236075c02c80530bba020414580e90206050c136870f04da08440bac6570596170454741438236075c02980810516040c13685d70556178c2ee805911ce24944a78203129a195c16581b9128d01460ba805900a2046c0eb4051828605d4235805901b2070c0bf80e901da1e0401f805082ff070c0868177913e26fa0bac5e302ea175c1ac417582860bd40b7c2cb031d050e0a182cb11ed050e2f281430bc60d620a6c28703ad050e0a1825904cd050e2f285dd06ba13e44df41218242251a098c1d7020a014c0a541218b7616f42e08949127218e442d411182fe0c6405040ff85b2179a062c249011102ae165800d032605cc01f835e813f050c39b400180020d1a04dc0ff008e0a02043c1c9140501ae48d81090d2901a606280e9036100d6339802b80d602ac02d88a102621fac14e80690056026c0888915006a143441881ad153e222415e809f010e04844084131815600ac48a805b114218cc04d8111006a1434034812705720be41718811111204c4438829302ee0c141ff86f70df6246c4c389af04fa09fc2f681bb01ae10b40df88db054610f435f890d060210aa098c1ad06f2049c171898f011a15640e181bf032e048c1de837f0791048e37381fd03ae01f4041822b02060efa090c02b0136016c08888a1122a00d444483ff123602ac28688310b461104090405b80d2016c31c891880d7016c48c4035815601ac01a8a0d010f04cc1dc8a1680b716ec055403580d2016c0d682ad006a05d202dc81100d601a4055802b013606b4098819f0fd60acc48d8a0d0c721584450811100b6)))) (q (q (ReplayFast.packedGroup 6 0x24016c5bf003b00d448b400d803e2172003c86510e2001c43d400b806622b2001c5d100061724005400380060bd4004846308d60034470891f01220a5a006c003001a11ac09f400d8262002a001c06b0bca00cc004802d008e0534294801d00060d9c2ea82970bae0db40278059074e0cac18d830d0632003405680f501621db4041847d02a206440de81d0803b14a410e8845003a1222023c02d008e012616f81f6808f00b40048049003e011c0a340498b9a002a023c5d50bae0db408d403780a602b43d3402d80161714004802d006e011c2ea82970ee20172023c0370bca01ac019824300920a5a01bc02d0bca0b4401b89df029900de01682d10016002403581810bae175414b8115006e277c1ef88e110ee247c1898431016e12840508765065100b62f2806b006622bc49e802d00d600244a4829711d206e4230400b801601ac2f280330012045448c8aef0baa0a5c0c3890d11b606e417a804680bb0314470400b80d60024005846b08c60bd446d8915121a06e414b400b801601ac2f28033043a05b2005c00b0b8e0b7c0cd405180120452024c5e50066226c0dc81428017002c4ef8206808f066c4ef806e801717dc004836700160f7c2e3801f05b20fca005c06b0bca00cc57385f700120d9c2e3801f0046002406583f300160a5c17688710b0a0094522848b140e082a012c025102100c629682c908f60d3a012c063004a040c40b40258012206c2958047009217444108011004a204440f85d70baa0a5c400881300a2163c08f87d4802314ac16f81f7052e175c39a87bf002200c2024c5e5100a00cc2e88820808f06b454a801e805b0b7c4ef40258b8a2042004c0090b3204640ca81008013166408c810102ae1724004802d0b32046408080250282055a012c59902320404004865d127a01740128816805b166408c80d1020100962cc811902020a5c02487f10cba14c40168a8504b2175c0fb85d5085a21dc470891f02ae037c494838501761cac07e867b008e03ec0ef810502aa08bc1b140098b320464080865d00920424004815700ee00943f8844700ba205c0af80bb005a175c2ea8877026e247a02ec2f3146a057430140258b32046408082970cba1744291805d1476299c2b385f505e613a4118802480ef166408c810102ae19742ea812f124d00262cc81190202172400440558b8e007a024c5e50b32012412581008093015429185d10cba0da414b85d70bea0bd403b825900fa02642db80890216012202ac5d10bca166402a82730a6201ac01981010cba0da45428259010e0a5c17a819301120964082809900a60d141de826507b5021e32e8a8505ea09641b4853100aa09cc09a83630216021c02480a2826b197454282f504b20da4298805504e608cc05182968227008c00f40558b32044c02a819f10ed044e2f285d10b3206840804105820a077a04cc09906c503e62938a488047078401140cb8c5e0452011c023005604644ca8119004600ac0ee81130691008e01180cb0232026a065c0cb0046056432981d315e604d433780f88197008c0b080cb0fd605f4509402383c6078407b85e51142008c0a441e38b8a00640f081c5115d07860d281e082c305842f2824b1142077413541e182b209a20eec185132907562e2802a834300cc035414983422282076c1ff0291006e076801a824707fc091400f83fe003a09ac1350035074e461801a82b707fc0ad41d1843e006a079c0f30035073e477801a816702cc00d41cb840a006a0e4caa50035019e033801a836b06d400d4005800a006a0b0c1610035071e199801a838b1a0c00d41c183e6006a0dec1ff04bd06ce10c801a8363085c00d41a983fe0bfa0d3c575003506960d2801a83470b9400d415985d6006a0a9c1f50035045648a8159022a17942e88152822b045442d819f127218e40ca8948833f17240ab41958b8a055a08ac5cd02ad028617a80a1067e0f642084113875e006a04bc1f1003500de01b8096815b044c056811481c70bc42c8854101c608d40d181f9032a088c30c830f0b69066e015885082f305e4264419381120d8a0c5c5bf0bda19cc30d802a82fb18f4329817c830b0bdc00d41778fd605dc0f7417f85ce0b2c0bec7fb037a1f7a0bbc1770fbe06f4084417785a21b143f8817705de26420bbc6050b0205da068c29101a105de19b82fd0b5505d60d9801a82df15ac00d4137894e04da0b4ca3b0b9d055e004891482a7252c0198100829b24fc01988a682970cdc17e85f2828b074400d41438bca17540848033114504be09785c9127a050609f81318b9a007a097c5d710fe14d400185f50ff201b421680df1232042425384230e5619ec4e081a70042096c40f411f894e161434589a30f2e041a08dc53508d6238c02c837b074e0d0c0be87a702a6047a086c19b003d039e0d4801a814716dc1ed807d868a039c03e80a3020b06440e6409b843a1f7a032c313054d007e4f5806510b6046c08685e50ba2218401988450a46175c420812f026210b414b82590baa214c1c281050fb200b406f81e30e5619ec4e0802107be007c3ff815f013504162e8806510b6046c428810513f504c6032885b02362a12097c06510b6046c54285d110c2019442d85d71082043417a82d70fb2214c42880df005a0a5c494872b025e2704010884280cb0a5c4f588510286) (q (ReplayFast.packedGroup 6 0x1604d8005003d005e22a80e90fc90046008801681d703fc00b40e781ce005a01ec03d002d03964ef801680af015c00b40e38b02005a06ec221002d01d603a801681a3263c00b404d809a005a067c0cf002d009e0138016819b1efc00b40cb8792005a064c80f002d031e2be8016818b04fc00b40bf883a005a05ec639002d02ee2f38016817306fc00b40b78ac2005a059c4ed002d02ae2b48016814f15cc00b409d89d6005a044c16f002d01f60d6801680bb14b400b40538a52005a022c411068100ce0198044806b02240294017802e16f400b85c300ba1b6403e803500550036006894c80a7014c3a54099929a00244a440218b9a0082020c0950132095c01f8041013a0d8204cc09506be0d9404c804080ff01fc15b407990fa002443d401981060064020808306c201e403583150c0901e61b0835f02e601e202ec05d002d01f62e4801680c705dc3fc4045813622b200bc017075a215a00bc0170db100660c18890802f006405988a7008a005c32982ef004600241168603150203b405340458166229c17786c304d2024403e40178166229c2ea891f0ca60bbc01580030fe2005c0228303052e07dc05588e110ee24a44d18797001224e446a8108808b0bbc3298138802f02cc453865305de181405988a7016e175448f86530056000c3f8843505de008c46287c508fe009405d8603008a1d6c2eb829710ee037c29a813911c20c0c03189290536223439586b10e360b143758016808b02cc45380b705de194c30180030fe200ac01280bb08fe175448f8023118a1f14148833511c20d841b2830300c62234162803f063e0a5c43b89290e561c8c375845912ee005e0228016816f002408e8938816726840198109127501f60d5819d0e750066247893c80030064000404f809e16fc01689190b76013e004804f122d01de22a84490fc9010603e8077008102c62df801c815f25341ef8925001e187c570400d801a0bbc095409b803a1d7c14b81090bae02bc080809b10ca047c0a140af81ca08540fb40ad826606a2053c133069d0286099812c804b0bec012409d82d6009204cc17b0049025e1798024812b0bb40124091818e0092046c0c90049022624e8024810f182c1ae406b8c3201aa042c30b00d5020e16d806a80ff0cbc035407d864a01aa03bc32300d501ce2c9806a80e3192c035406f8c8601aa033c5db00d5018e16e815a80bf121c0754057835a01ca025c3310221011622580bc807b00242ad403580022bba018c02300c500a600480ca8043055c00ec00111410016130800480270c24035400f8fee00243fa400785ce01aa002c03d0003004c4df8013122e283401a81db00e221c400989170c6a00840028889000e0fcc3f5816502ce06b400e829309c20004035863f022a14340c580a70efe1df404287010e8611fc2af86a5004a236c296807c800f01c44388013122e00d4010800511120c1400e829303b6000403582b90096246431f82f9030a0454012823f11f6143439686bf0dee1fac46d898700bd00160098917141a01dc0ed802b000201ac009891700e221c414980350c6a0084171863f022a143400286fb135e17b40938166800b004c48b800100d601dc015863f022a0b8c0ed807110e20a4c01a8021001e00140ba8007034e073c0378025039a11fc0b1827b11b600c4009891700e221c414980350c6a076c000806b060601fc1a982370a5a015a007c013122e00040358077005618fc08a82e300e221c414980350c6a076c11f81b7004a0624007874b147e01141a5400f85c604941308561143600a400785250ab1001600281a300ce05140c481b50ab101f60a281cb01e61d2a03bc013137d01c6000805b8bba01aa025c013019900d60098917000201ac50682e700690086000801b856601aa009c0010211001e04b810e8003076401985c10bca000444489190db2033c42840018066000415e82bf004a0cec15084b510a20ae42f2801d1232069436c860b003605140c4834701f2004a000c0330bca0cec00e860b1232001c0008851068e15f405740079232008405780330bca0a8400e817f000e0a641498851012a21c403a808d07e607144c782790bfa13bc01381c3032e14b409183bd06fd001e01985e5003a05fc02583070c4e001c3ce8701069a08fc339818507e5001e05780330bca0cec00e817f005a012c18386270c2221a42bf80b3055a0aac11f8007069a1bdc4c38a79056206ec152838901ba06fc4284021923200cc2f286d900660a742f2801d00960c1c31380210f3a1c0450c898d004a08fc00d402180660a7401685e50676007402583070c4e21a405982ab047e001c1a686f7130e00841588046807702e405f805b0049005e00b813d007501be0e081c702a606cc04e807e80c707240c74053892e0092027c009005a28c2023c90d01be21c2016c02d00a60bc419b822d001228ec0238a00805b013c035800900160bc4016405385e2002400e8053009e01ac00485bf0015014e178800900a615744ba89be80a70024029856d0be6002417882fd147624ec03882ef00bb172c006405380a60bc44ba82f100ba0bf40b4405d8b821daa029c5990b7a2342027c2f100120074027800900a60cdc17e85bf0be5014e1788009147617241ad404f85e200242ae8603003a180402385cd001a038c36d404785e2) (ReplayFast.packedGroup 5 0x452007c5bb0036003c05e87f8801f003c010800d0036005c037822d08fe036402040178016003c31880090bca005c28682950bda1df42dd802107fa1c2406980610e861dd44c389af001a006c075889501b600a4113802302be03bc4b2809f02f1008e00d809501220ba405f4021801225e2007c00b001a006c004811500e201f404080c904b2028c03981cd013a02cc12680ab0de900360078021004603dc00d82610012031400640238042003c0214021803602f4007802100360024062894c8043265c010800f0036008c05e800b0a1a188c00d87f901d60a5421988950eea26cc053402983c2006a011c01b001202f447440218046003c014801b0042026406e81148053006c43d80dd10fd00860078020804b006c00488e901ba2392010c00b0036002408a80dd11d21fe428880eb0192115414a8895037629e44c387750315003e007801f803616ec03e8011035d003e005801f0c3e003c012848b0046008400d803102b200a2011c01b00fa0024040896b0199003e005801f0c3e0094245800f00460086105854f0041008e0078599003617dc011808703a9003e012801f00a2045401585bb00f2003c00585bb119e1f340af80e90916187c2fb801b00120a8c07580c903760f7c0578313151a128401a8ac701ae0d54215403582be187c2458313151a0b5436e86e30dbe1bb43a1879700ca063458480c08057002c00d81a502b2022409081b105520322012c01b012a1b3403e82710b8a07aa00fc009003617144d4802a803726fc08489bf000626fc00f80350036171c031401b937e175c4df801f067a26fc00f8049006a27f401282d3067600ec16f8009002203942ea8199085a098c36a85cd008e006a024c9bf006a039c0084035801600d402481b9137e007c2e68452809326fc00f800912f900d602889be80431e2c34980d48037002c486829b11b5005622a80770fd50026004801b00a6194c00a82ef0eb6038c13740158036012400d801f0b9a006c084801b00a600242c785d50fd6243421d85d7008e21c40368021094e18a44d68a470d3a0f7c00a8905040202dc01a40218042006a014c5bf07e5006e4df80bd0013002402480f8801303e4001800b01f2179400d800901321fe40af8919090e1754084892701da161408389d90115002600580f90012006c01485c70226175408481150b0a08ec3c289b314aa2b3200dc01b012e043402a8096814f2ae40054097803603c2005c29700150246048826a811f029c04740258596009404b86048037025405d400b803603e407a80f3001503e60c780f5816223dc079c0bd137d03b62f280290c520262040c0810229))) (q (ReplayFast.packedGroup 4 0xd440a780150606045c47382b70016007a012c01100d200140088031128e00d400d80c7004300e41c9401b802200140068947006e01f404080250042009c066803d003e006c049800b025201fa01ac005006a00de0688004806300140088030800b00144df4009801a019a002c0090009000601b80008007000c0004039801202b201ac08d000100c60188000802b017c00a403380ae0002017c04b000100ae03a8000805305c4000402592d60002005c2a90015008e01c80148043227c000401f8172000200ec4870029006e02c8000803300240de4017882e0056004801c8003003c0088001001a27ca008c0090161003e004809b12f50036004801d001216fc0194009801a002400d80bd00fa2464008802e801b007c004c00d00b60022006c0090bae002403480c3003616ec00680bd010d0036005801b0b320374012800d124e129c13b87270d1e04ec0dd80c8801b178c004c009001a042400781ae8013003c00d8009018a02f44a6400f8b76010c00d85bb001e02f443f400f801a003c00d8019001a16ec0078021002e018c004801500ce002c2868295124e0e1406f8a4f037600a418180230afe0382014c0df0fc620ba011c01b00fa020c03584a1010a109c01f872b03ae0d8c33d899a8043006c00488e900330bbc00c4017809e) (q (ReplayFast.packedGroup 3 0x3c00a80a90bfe004c23e80a100f600a40224015800600440188005000200340048599072600d40058039001e001c047807d0c02052c06586f501a1003e0028031000600440068001000e00ac02e801f0066013411280190152004c017400b800a004400180cf031d00260008005000600440188035128e00b400d80208003000c0088069001e00440188005004a08fc31b8599006a00740b182cd10fa002c1ef830500460d4447386f900fa017400f803312ee089400c80090166029400080d106de10b405a8016801700c40078011000a009411f8637006a058c16680cf01a2253405a823b0f1e1e3438084590e86) (ReplayFast.packedGroup 1 0x4008800300d100060028031000600440068001006a00242cc802b0726002c01c8007011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h84 h92 h106 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3963,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1082,Z2031,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z328 71),Z4049,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1365 u25 25) u59 59),Z2330,Z3359⟩,⟨⟨Z572,Z4125,Z572,Z572⟩,Z1552,(R Z2619 u59 59),Z3619⟩,⟨Z803,(R Z1763 u106 106),Z2807,Z3866⟩⟩,⟨⟨⟨Z35,Z3979,Z35,Z35⟩,(R u7 Z1148 7),(R (R Z2191 u41 41) u59 59),Z3268⟩,⟨⟨(R u71 Z366 71),(R Z4070 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1447,Z2382,Z3434⟩,⟨⟨(R Z625 u5 5),Z4142,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1586,(R u84 Z2683 84),Z3716⟩,⟨Z895,Z1866,Z2882,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4017,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1198,Z2233,Z3293⟩,⟨⟨Z458,Z4089,Z458,Z458⟩,Z1504,Z2440,Z3505⟩,⟨⟨Z685,Z4159,Z685,Z685⟩,Z1609,(R (R Z2748 u113 113) u125 125),Z3760⟩,⟨(R u84 Z944 84),(R u101 Z1896 101),(R u58 (R u57 Z2950 57) 58),Z3924⟩⟩,⟨⟨⟨Z267,Z4033,Z267,Z267⟩,Z1288,Z2258,Z3311⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,Z1532,Z2541,Z3577⟩,⟨Z772,(R Z1655 u92 92),Z2784,Z3820⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z1939 101),(R u123 (R u121 Z3040 121) 123),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3967,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1098,Z2055,(R Z3210 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4056 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u123 Z1387 123),Z2344,Z3385⟩,⟨⟨Z587,Z4129,Z587,Z587⟩,Z1558,Z2648,Z3658⟩,⟨Z809,Z1813,Z2815,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),(R u123 Z2216 123),Z3272⟩,⟨⟨(R u71 Z370 71),Z4074,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1470 u25 25) u61 61),Z2389,Z3443⟩,⟨⟨Z641,Z4146,Z641,Z641⟩,Z1591,Z2687,Z3722⟩,⟨(R u84 Z903 84),Z1870,Z2899,Z3902⟩⟩,⟨⟨⟨Z152,Z4021,Z152,Z152⟩,(R u84 Z1213 84),Z2237,Z3297⟩,⟨⟨Z478,Z4093,Z478,Z478⟩,Z1512,Z2460,Z3527⟩,⟨⟨Z705,Z4163,Z705,Z705⟩,Z1624,Z2757,Z3775⟩,⟨(R u84 Z950 84),(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2954 57) 58),Z3930⟩⟩,⟨⟨⟨Z293,Z4037,Z293,Z293⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2268,Z3319⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,Z1536,(R (R Z2588 u113 113) u122 122),Z3586⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),Z2791,Z3827⟩,⟨Z1032,(R u37 (R u7 Z1973 7) 37),(R u58 Z3064 58),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3971 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1117,Z2060,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u7 Z339 7),Z4061,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1400,Z2349,Z3395⟩,⟨⟨(R Z596 u92 92),(R Z4134 u106 106),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1565,Z2655,Z3668⟩,⟨(R u65 Z840 65),Z1819,Z2834,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4008 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),Z2225,Z3281⟩,⟨⟨(R u65 Z424 65),Z4078,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1496 u89 89) u125 125),Z2404,Z3451⟩,⟨⟨(R Z649 u69 69),Z4150,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1601,(R u84 Z2691 84),Z3742⟩,⟨Z907,(R u37 Z1879 37),Z2906,Z3906⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4025 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1220 84),Z2241,Z3302⟩,⟨⟨(R Z489 u106 106),Z4098,(R Z489 u106 106),(R Z489 u106 106)⟩,Z1516,Z2469,Z3534⟩,⟨⟨(R u71 Z745 71),Z4167,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1630,Z2769,Z3784⟩,⟨(R u84 Z999 84),(R u37 Z1909 37),(R u123 (R u121 Z3026 121) 123),Z3936⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4041 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1340 u92 92) u122 122),(R Z2275 u106 106),Z3324⟩,⟨⟨Z543,Z4116,Z543,Z543⟩,Z1541,(R Z2593 u122 122),Z3596⟩,⟨Z791,Z1723,Z2795,Z3842⟩,⟨Z1051,(R u101 (R u71 Z1999 71) 101),(R u123 Z3084 123),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1127,Z2170,(R Z3261 u125 125)⟩,⟨⟨Z360,Z4066,Z360,Z360⟩,Z1407,Z2369,Z3425⟩,⟨⟨Z602,(R Z4138 u106 106),Z602,Z602⟩,Z1581,(R Z2673 u20 20),Z3696⟩,⟨Z864,Z1855,Z2859,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4013,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1184,Z2229,Z3288⟩,⟨⟨Z452,(R Z4085 u106 106),Z452,Z452⟩,Z1500,Z2414,Z3458⟩,⟨⟨Z674,Z4154,Z674,Z674⟩,Z1605,(R u37 Z2716 37),Z3755⟩,⟨Z915,(R u101 Z1889 101),Z2911,Z3916⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4029,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1226 84),Z2248,Z3306⟩,⟨⟨Z496,Z4104,Z496,Z496⟩,Z1527,Z2481,Z3566⟩,⟨Z768,Z1641,Z2774,Z3792⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z1933 101),(R u123 (R u121 Z3036 121) 123),Z3942⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4045,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1349,(R (R Z2299 u41 41) u61 61),Z3335⟩,⟨⟨Z568,Z4120,Z568,Z568⟩,Z1545,Z2613,Z3615⟩,⟨Z797,Z1730,Z2799,Z3860⟩,⟨(R Z1070 u69 69),Z2025,(R u58 Z3175 58),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3964,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1085,Z2034,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4050,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1367 u25 25) u59 59),Z2333,Z3372⟩,⟨⟨Z574,Z4126,Z574,Z574⟩,Z1553,(R u123 Z2640 123),Z3620⟩,⟨Z804,Z1765,Z2808,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3999,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1158 71),(R (R Z2193 u41 41) u59 59),Z3269⟩,⟨⟨(R u71 Z367 71),Z4071,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1455,Z2383,Z3436⟩,⟨⟨Z628,Z4143,Z628,Z628⟩,Z1588,Z2684,Z3718⟩,⟨Z899,Z1867,Z2884,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,Z2234,Z3294⟩,⟨⟨Z467,Z4090,Z467,Z467⟩,Z1506,Z2456,Z3519⟩,⟨⟨Z691,Z4160,Z691,Z691⟩,Z1610,Z2753,Z3762⟩,⟨(R u84 Z945 84),(R u101 Z1898 101),(R u58 (R u57 Z2951 57) 58),Z3926⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4034,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1309 u25 25),Z2259,Z3314⟩,⟨⟨Z514,Z4109,Z514,Z514⟩,Z1533,(R Z2564 u49 49),Z3578⟩,⟨Z774,(R Z1657 u92 92),Z2786,Z3821⟩,⟨Z1023,(R u101 Z1941 101),(R u123 (R u121 Z3041 121) 123),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1100,Z2056,Z3211⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,(R (R Z1388 u89 89) u92 92),Z2345,Z3386⟩,⟨⟨Z590,Z4130,Z590,Z590⟩,Z1559,Z2650,Z3661⟩,⟨Z811,Z1814,Z2821,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4004,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1169 71),(R Z2218 u105 105),Z3273⟩,⟨⟨(R u1 Z398 1),Z4075,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1473 u25 25) u61 61),Z2392,Z3445⟩,⟨⟨Z644,Z4147,Z644,Z644⟩,Z1592,(R u84 Z2688 84),Z3724⟩,⟨(R u84 Z904 84),(R u37 Z1873 37),Z2900,Z3903⟩⟩,⟨⟨⟨Z154,Z4022,Z154,Z154⟩,(R u84 Z1215 84),Z2238,Z3299⟩,⟨⟨Z480,Z4094,Z480,Z480⟩,Z1513,Z2461,Z3528⟩,⟨⟨(R u71 Z733 71),Z4164,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1627,Z2766,Z3776⟩,⟨(R u84 Z952 84),Z1905,(R u58 (R u57 Z2955 57) 58),Z3932⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4038,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2269,Z3320⟩,⟨⟨Z523,Z4113,Z523,Z523⟩,Z1537,(R (R Z2589 u113 113) u122 122),Z3589⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2792,Z3829⟩,⟨(R Z1044 u5 5),(R u37 (R u7 Z1974 7) 37),(R u58 Z3066 58),(R Z3951 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3972,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1121,Z2061,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u7 Z340 7),Z4062,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1401,Z2350,Z3397⟩,⟨⟨(R Z597 u92 92),(R Z4135 u106 106),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1566,Z2658,Z3670⟩,⟨(R u65 Z843 65),Z1831,Z2841,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4009,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1175 71),Z2226,Z3282⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4079,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1497 u125 125),Z2406,Z3452⟩,⟨⟨Z652,Z4151,Z652,Z652⟩,Z1602,(R u84 Z2692 84),Z3752⟩,⟨Z908,(R u37 Z1880 37),Z2907,Z3908⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4026,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1221 84),Z2242,Z3303⟩,⟨⟨(R Z491 u106 106),Z4100,(R Z491 u106 106),(R Z491 u106 106)⟩,Z1517,Z2474,Z3550⟩,⟨Z754,Z1631,Z2771,Z3787⟩,⟨(R u84 Z1002 84),(R u37 Z1912 37),(R u123 (R u121 Z3027 121) 123),Z3938⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4042,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1341,(R u37 Z2278 37),Z3326⟩,⟨⟨Z544,Z4117,Z544,Z544⟩,Z1542,Z2594,Z3599⟩,⟨Z794,Z1726,Z2796,Z3854⟩,⟨Z1054,(R u101 (R u71 Z2000 71) 101),(R u123 Z3086 123),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,Z2177,Z3264⟩,⟨⟨(R u71 Z362 71),Z4067,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1410,Z2371,Z3427⟩,⟨⟨Z605,(R Z4139 u106 106),Z605,Z605⟩,Z1582,(R u84 Z2677 84),Z3707⟩,⟨(R u84 Z891 84),Z1859,Z2869,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4014,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,Z2230,Z3290⟩,⟨⟨Z453,(R Z4086 u106 106),Z453,Z453⟩,Z1501,Z2418,Z3500⟩,⟨⟨Z675,Z4155,Z675,Z675⟩,Z1606,(R (R Z2722 u49 49) u61 61),Z3756⟩,⟨Z917,(R u101 Z1891 101),(R u58 (R u57 Z2947 57) 58),Z3920⟩⟩,⟨⟨⟨Z189,Z4030,Z189,Z189⟩,(R u84 Z1227 84),Z2249,Z3307⟩,⟨⟨Z499,(R Z4105 u106 106),Z499,Z499⟩,Z1529,Z2484,Z3572⟩,⟨Z769,Z1648,Z2780,Z3793⟩,⟨(R u84 Z1019 84),(R u101 Z1934 101),(R u123 (R u121 Z3037 121) 123),Z3943⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4046,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1358,(R u101 Z2311 101),Z3339⟩,⟨⟨Z569,Z4121,Z569,Z569⟩,Z1546,(R (R Z2615 u49 49) u59 59),Z3616⟩,⟨Z798,Z1750,Z2802,Z3861⟩,⟨(R Z1072 u69 69),Z2026,(R Z3182 u61 61),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3965,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1087,Z2051,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z331 71),Z4052,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1384,Z2340,Z3382⟩,⟨⟨Z577,Z4127,Z577,Z577⟩,Z1554,(R Z2643 u113 113),Z3647⟩,⟨Z806,Z1773,Z2811,Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1161 71),(R (R Z2194 u41 41) u59 59),Z3270⟩,⟨⟨(R u71 Z368 71),Z4072,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1461,Z2385,Z3437⟩,⟨⟨Z631,Z4144,Z631,Z631⟩,Z1589,Z2685,Z3719⟩,⟨(R u84 Z901 84),Z1868,Z2885,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4019,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1205 u20 20),Z2235,Z3295⟩,⟨⟨Z469,Z4091,Z469,Z469⟩,Z1508,Z2457,Z3522⟩,⟨⟨Z701,Z4161,Z701,Z701⟩,Z1617,Z2754,Z3763⟩,⟨(R u84 Z947 84),(R u101 Z1899 101),(R u58 (R u57 Z2952 57) 58),Z3927⟩⟩,⟨⟨⟨Z287,Z4035,Z287,Z287⟩,Z1331,Z2266,Z3315⟩,⟨⟨Z515,Z4110,Z515,Z515⟩,Z1534,Z2580,Z3579⟩,⟨Z777,(R Z1658 u92 92),Z2788,Z3823⟩,⟨Z1025,(R u37 (R u7 Z1962 7) 37),Z3052,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1102,Z2057,Z3219⟩,⟨⟨(R u7 Z335 7),Z4059,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1395,Z2347,Z3388⟩,⟨⟨(R Z593 u92 92),(R Z4132 u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1560,Z2652,Z3663⟩,⟨(R u1 Z817 1),Z1817,Z2829,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4005,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1171 71),Z2223,Z3274⟩,⟨⟨(R u65 Z415 65),Z4076,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1475,Z2394,Z3446⟩,⟨⟨(R Z646 u69 69),Z4148,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1594,(R u84 Z2689 84),Z3725⟩,⟨(R u84 Z905 84),(R u37 Z1875 37),Z2901,Z3904⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4023,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1217,Z2239,Z3300⟩,⟨⟨Z483,Z4096,Z483,Z483⟩,Z1514,Z2463,Z3530⟩,⟨⟨(R u71 Z739 71),Z4165,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1628,Z2767,Z3778⟩,⟨Z969,(R u37 Z1906 37),(R u58 (R u57 Z2956 57) 58),Z3933⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4039,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2270 u106 106),Z3321⟩,⟨⟨Z525,(R Z4114 u106 106),Z525,Z525⟩,Z1538,(R (R Z2591 u113 113) u122 122),Z3591⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),Z2793,Z3830⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R Z3077 u59 59),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1123,(R u58 Z2136 58),(R Z3236 u59 59)⟩,⟨⟨(R u7 Z341 7),Z4063,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1404,Z2358,Z3422⟩,⟨⟨(R Z598 u92 92),(R Z4136 u106 106),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1568,Z2659,Z3689⟩,⟨(R u65 Z849 65),Z1839,Z2856,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1177,Z2227,Z3283⟩,⟨⟨Z440,Z4080,Z440,Z440⟩,(R (R Z1498 u89 89) u125 125),Z2408,Z3454⟩,⟨⟨Z662,Z4152,Z662,Z662⟩,Z1603,(R u84 Z2693 84),Z3753⟩,⟨Z909,(R u37 Z1885 37),Z2909,Z3910⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,Z1223,Z2243,Z3304⟩,⟨⟨(R Z492 u106 106),Z4102,(R Z492 u106 106),(R Z492 u106 106)⟩,Z1520,Z2475,Z3563⟩,⟨Z758,Z1632,Z2772,Z3789⟩,⟨(R u84 Z1006 84),(R u37 Z1913 37),(R u123 (R u121 Z3028 121) 123),Z3939⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4043,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1346,(R u37 Z2285 37),Z3331⟩,⟨⟨Z545,Z4118,Z545,Z545⟩,Z1543,Z2601,Z3613⟩,⟨Z795,Z1727,Z2797,Z3858⟩,⟨Z1058,Z2011,(R (R Z3104 u92 92) u122 122),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3977,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1139 7),Z2179,Z3266⟩,⟨⟨(R u71 Z363 71),Z4068,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1413,Z2375,Z3432⟩,⟨⟨Z609,Z4140,Z609,Z609⟩,Z1584,(R u84 Z2680 84),Z3708⟩,⟨(R u84 Z892 84),Z1862,Z2880,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4015,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,Z2231,Z3291⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,Z1502,Z2420,Z3501⟩,⟨⟨Z678,Z4156,Z678,Z678⟩,Z1607,(R u101 Z2729 101),Z3758⟩,⟨(R Z938 u20 20),(R u101 Z1892 101),(R u58 (R u57 Z2948 57) 58),(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z261,Z4031,Z261,Z261⟩,Z1228,Z2255,Z3308⟩,⟨⟨Z500,Z4106,Z500,Z500⟩,Z1530,Z2485,Z3574⟩,⟨Z770,Z1652,Z2781,Z3805⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z1936 101),(R u123 (R u121 Z3038 121) 123),Z3944⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4047,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1363 u25 25) u59 59),(R (R Z2325 u105 105) u125 125),Z3341⟩,⟨⟨Z570,Z4123,Z570,Z570⟩,Z1547,(R (R Z2616 u49 49) u59 59),Z3617⟩,⟨Z801,Z1754,Z2804,Z3863⟩,⟨(R Z1073 u69 69),Z2028,Z3199,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3966,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1097,Z2054,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z332 71),Z4055,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u123 Z1385 123),Z2342,Z3384⟩,⟨⟨Z579,Z4128,Z579,Z579⟩,Z1557,Z2647,Z3652⟩,⟨Z808,Z1787,Z2813,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),(R Z2195 u59 59),Z3271⟩,⟨⟨(R u71 Z369 71),Z4073,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1469 u25 25) u61 61),Z2388,Z3439⟩,⟨⟨Z635,Z4145,Z635,Z635⟩,Z1590,(R u84 Z2686 84),Z3721⟩,⟨(R u84 Z902 84),Z1869,Z2888,Z3898⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,(R u84 Z1209 84),Z2236,Z3296⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,Z1511,Z2458,Z3524⟩,⟨⟨Z703,Z4162,Z703,Z703⟩,Z1623,Z2755,Z3764⟩,⟨(R u84 Z948 84),(R u101 Z1901 101),(R u58 (R u57 Z2953 57) 58),Z3928⟩⟩,⟨⟨⟨Z290,Z4036,Z290,Z290⟩,(R (R Z1335 u89 89) u92 92),Z2267,Z3318⟩,⟨⟨Z519,Z4111,Z519,Z519⟩,Z1535,Z2586,Z3581⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),Z2790,Z3826⟩,⟨Z1028,(R u37 (R u7 Z1971 7) 37),(R u58 Z3063 58),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1112,Z2059,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u7 Z338 7),Z4060,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1397,Z2348,Z3393⟩,⟨⟨(R Z595 u92 92),(R Z4133 u106 106),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1562,Z2653,Z3666⟩,⟨(R u1 Z823 1),Z1818,Z2830,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1172 71),Z2224,Z3278⟩,⟨⟨(R u65 Z418 65),Z4077,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1495 u89 89) u125 125),Z2401,Z3449⟩,⟨⟨(R Z647 u69 69),Z4149,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1595,Z2690,Z3733⟩,⟨(R u84 Z906 84),(R u37 Z1876 37),Z2905,Z3905⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4024,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1219 84),Z2240,Z3301⟩,⟨⟨(R Z488 u106 106),Z4097,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1515,Z2465,Z3531⟩,⟨⟨(R u71 Z742 71),Z4166,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1629,Z2768,Z3783⟩,⟨(R u84 Z997 84),(R u37 Z1907 37),(R u58 Z2972 58),Z3934⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4040,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1339 u89 89) u122 122),(R Z2271 u106 106),Z3322⟩,⟨⟨Z526,(R Z4115 u106 106),Z526,Z526⟩,Z1539,(R (R Z2592 u113 113) u122 122),Z3595⟩,⟨Z790,Z1712,Z2794,Z3832⟩,⟨(R Z1049 u5 5),(R u101 (R u71 Z1997 71) 101),(R u123 Z3083 123),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1124,(R Z2139 u41 41),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z344 7),Z4064,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1406,Z2365,Z3424⟩,⟨⟨Z599,(R Z4137 u106 106),Z599,Z599⟩,Z1569,Z2664,Z3690⟩,⟨(R (R Z859 u89 89) u113 113),Z1848,Z2858,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2228,Z3284⟩,⟨⟨Z444,Z4084,Z444,Z444⟩,(R (R Z1499 u89 89) u125 125),Z2411,Z3455⟩,⟨⟨Z673,Z4153,Z673,Z673⟩,Z1604,(R u37 Z2710 37),Z3754⟩,⟨Z910,(R u37 (R Z1888 u5 5) 37),Z2910,Z3914⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4028,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1225 84),Z2245,Z3305⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,Z1525,Z2479,Z3564⟩,⟨Z761,Z1634,Z2773,Z3791⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1932 101),(R u123 (R u121 Z3029 121) 123),Z3941⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4044,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1347,(R u37 Z2291 37),Z3333⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,Z1544,Z2604,Z3614⟩,⟨Z796,Z1728,Z2798,Z3859⟩,⟨Z1067,Z2022,Z3158,Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3978,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1145 7),Z2188,Z3267⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1418 u20 20),(R Z2377 u106 106),Z3433⟩,⟨⟨(R Z621 u5 5),Z4141,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1585,(R u84 Z2682 84),Z3710⟩,⟨(R u84 Z894 84),Z1865,Z2881,Z3887⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1197,Z2232,Z3292⟩,⟨⟨Z456,Z4088,Z456,Z456⟩,Z1503,Z2435,Z3503⟩,⟨⟨Z684,Z4157,Z684,Z684⟩,Z1608,(R u101 Z2736 101),Z3759⟩,⟨(R Z940 u20 20),(R u101 Z1895 101),(R u58 (R u57 Z2949 57) 58),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z264,Z4032,Z264,Z264⟩,Z1232,Z2257,Z3309⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,Z1531,Z2486,Z3575⟩,⟨Z771,(R Z1654 u92 92),Z2783,Z3810⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z1937 101),(R u123 (R u121 Z3039 121) 123),Z3945⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4048,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1364 u25 25) u59 59),Z2329,Z3351⟩,⟨⟨Z571,Z4124,Z571,Z571⟩,Z1550,(R (R Z2618 u49 49) u59 59),Z3618⟩,⟨Z802,(R Z1760 u106 106),Z2806,Z3864⟩,⟨Z1076,Z2029,Z3204,Z3962⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
