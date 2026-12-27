import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1809497 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (lf 55528088969251) (lf 1459221259681832964) (lf 132506789404901)) (node (node (lf 2214731785) (lf 3473789) (lf 2214731785) (lf 2214731785)) (lf 10920940892388331929636) (lf 15101206729) (lf 141303419363565)) (node (node (lf 47832447000599) (lf 125356540198966) (lf 47832447000599) (lf 47832447000599)) (lf 91882494649641645491191824) (lf 66526426767385) (lf 3252619)) (node (lf 1302559) (lf 1116992775226982552) (lf 141302345490641) (lf 3522857))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 127008023060679) (lf 136905372803273)) (node (node (lf 5570207763) (lf 1245208) (lf 5570207763) (lf 5570207763)) (lf 59927477755949) (lf 51133264076869) (lf 8121147495)) (node (node (lf 13745439023113) (lf 125357748158536) (lf 13745439023113) (lf 13745439023113)) (lf 8855301943827497287824) (lf 136903762026649) (lf 3244301)) (node (lf 14966579351) (lf 4094074925) (lf 59930430971973) (lf 3506485))) (node (node (node (lf 40134926082057) (lf 3539303) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546787) (lf 99135754527527676485861384) (lf 59930565189677)) (node (node (lf 46731190542357) (lf 105564391079976) (lf 46731190542357) (lf 46731190542357)) (lf 8707709974640019669132) (lf 52232641372183) (lf 140754200363224)) (node (node (lf 14563942553) (lf 126458870415456) (lf 14563942553) (lf 14563942553)) (lf 34638307680279) (lf 6510321749) (lf 3277079)) (node (lf 87046200935750735069642768) (lf 1432179319744348190) (lf 108203214782563847118798886) (lf 3440961))) (node (node (node (lf 1206988891270258692) (lf 3424627) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 127005875298467) (lf 1810629) (lf 1648379043718709294)) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 48934106603545) (lf 70926621089889)) (node (lf 51131384569877) (lf 16711688375) (lf 1576312652513853470) (lf 3359011)) (node (lf 123708011454617) (lf 35738221944865) (lf 62129454243913) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (lf 24741763391493) (lf 125908377215173) (lf 136905372803303)) (node (node (lf 5436088337) (lf 85772107743256) (lf 5436088337) (lf 5436088337)) (lf 11342766217) (lf 132505178546321) (lf 9445818464107210014896)) (node (node (lf 10256777031044749778962) (lf 109964048269376) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132503030849705) (lf 119311441764505) (lf 3326211)) (node (lf 2080595991) (lf 1564843) (lf 9445746397716005126304) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 1646665) (lf 9150666052579048063144)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (lf 90673421238059478307651596) (lf 12544200349672429731908) (lf 7986798647)) (node (node (lf 48930482233365) (lf 117661971955796) (lf 48930482233365) (lf 48930482233365)) (lf 3691405347) (lf 136903761928345) (lf 3244303)) (node (lf 35736342749209) (lf 12953559197) (lf 13134568226422340206628) (lf 3424567))) (node (node (node (lf 92919001325701) (lf 3309933) (lf 92919001325701) (lf 92919001325701)) (lf 56628540153895) (lf 128107668906181) (lf 7584194605)) (node (node (lf 29139004465157) (lf 123156577386536) (lf 29139004465157) (lf 29139004465157)) (lf 4228259887) (lf 103367511405016791359471638) (lf 208915800096828)) (node (node (lf 1270031589472165906) (lf 126459138850916) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 11437260579116744491030) (lf 12839366271999406669852) (lf 3408153)) (node (lf 123705863954589) (lf 106115691372719) (lf 128108608413863) (lf 3547567))) (node (node (node (lf 11611119757) (lf 3408249) (lf 11611119757) (lf 11611119757)) (lf 1384489) (lf 1810573) (lf 16108085422)) (node (node (lf 117108257235077) (lf 117659824472116) (lf 117108257235077) (lf 117108257235077)) (lf 62125695688745) (lf 66526426882121) (lf 141303956250849)) (node (lf 85837127663781805736230924) (lf 12953493673) (lf 14967029918) (lf 3178789)) (node (lf 2617548835) (lf 11806492703664571285536) (lf 57731273269289) (lf 3195211)))) (node (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (lf 55528088969221) (lf 14295801989) (lf 136904835915945)) (node (node (lf 10805715081) (lf 100065759117336) (lf 10805715081) (lf 10805715081)) (lf 25841543503907) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 118207768879251) (lf 125357211287616) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 136903762043081) (lf 3482023)) (node (lf 6375858207) (lf 1548349) (lf 7181475939) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229469349) (lf 57729796874309) (lf 7449976939)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (lf 130304007577771) (lf 12544200349672429617172) (lf 13872528070710259417176)) (node (node (lf 10330573015638421454856) (lf 131955623329876) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1387141674136125476) (lf 6376087635) (lf 3457297)) (node (lf 35736342732825) (lf 106115557138605) (lf 129757943210180) (lf 3211583))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 110511187435657) (lf 110511187435657)) (lf 10846928735012546469922) (lf 8560262138234951729288) (lf 132507057823917)) (node (node (lf 83418980732527781374738436) (lf 1376296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468967) (lf 999917878962077846) (lf 1711438234393477180)) (node (node (lf 10671579283) (lf 131956831289446) (lf 10671579283) (lf 10671579283)) (lf 11437512784544503480342) (lf 14832803997) (lf 3522841)) (node (lf 88521223381137) (lf 864796144030826654) (lf 127558852591782) (lf 3293509))) (node (node (node (lf 148437157003280) (lf 3506553) (lf 148437157003280) (lf 148437157003280)) (lf 26940786663433) (lf 62128917192777) (lf 70926084186161)) (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 66526963769429) (lf 141303889133792)) (node (lf 121506572230805) (lf 16711590057) (lf 53332555800609) (lf 3211559)) (node (lf 87650737709102135901454371) (lf 17248559265) (lf 66527500738633) (lf 3342667)))) (node (node (node (node (lf 2483134469) (lf 3162463) (lf 2483134469) (lf 2483134469)) (lf 88255274378863047984037892) (lf 56630687899719) (lf 132506789388457)) (node (node (lf 7674638256168252833928) (lf 123155503644696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611234467) (lf 48933972369477) (lf 811091)) (node (node (lf 963857191877664914) (lf 1572928) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607913) (lf 136904298930389) (lf 3227913)) (node (lf 14966595743) (lf 35738221912093) (lf 7181459491) (lf 3375413))) (node (node (node (lf 40134925950981) (lf 3359079) (lf 40134925950981) (lf 40134925950981)) (lf 125905692565637) (lf 48933703852041) (lf 13355938164705535475754)) (node (node (lf 29139004465171) (lf 1277980) (lf 29139004465171) (lf 29139004465171)) (lf 130304007577765) (lf 118761551593620) (lf 1693423836756508760)) (node (node (lf 14563877015) (lf 126458199326806) (lf 14563877015) (lf 14563877015)) (lf 1387141674136010772) (lf 53332555817045) (lf 3178773)) (node (lf 35736342700049) (lf 1564735) (lf 129757741613220) (lf 3326271))) (node (node (node (lf 900812294652502148) (lf 3457393) (lf 900812294652502148) (lf 900812294652502148)) (lf 127004935774371) (lf 22146793562) (lf 1957999)) (node (node (lf 117108257235091) (lf 125355869110316) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 1777753) (lf 8658034753)) (node (node (lf 18143888187405) (lf 2031736) (lf 18143888187405) (lf 18143888187405)) (lf 12282405017) (lf 53332690034719) (lf 3522845)) (node (lf 123705863938193) (lf 70922862583869) (lf 66527500755045) (lf 3260743))) (node (node (node (lf 11678236816) (lf 3375485) (lf 11678236816) (lf 11678236816)) (lf 57727649128485) (lf 1513271053890756680) (lf 111225898279995991999184944)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446953) (lf 66526426865689) (lf 3162371)) (node (lf 8117414157133615939732) (lf 16711688345) (lf 106390194929469984315408416) (lf 3408169)) (node (lf 93469629776035) (lf 46734143692805) (lf 66528037642281) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 286725) (lf 286725)) (lf 29140078338083) (lf 1459221260487139332) (lf 136904835916005)) (node (node (lf 3288473609) (lf 3506557) (lf 3288473609) (lf 3288473609)) (lf 10920940888539839889416) (lf 16175079633) (lf 141303419363505)) (node (node (lf 47832446984211) (lf 131953610063926) (lf 47832446984211) (lf 47832446984211)) (lf 97318524526761) (lf 123709622509781) (lf 3260675)) (node (lf 2214846487) (lf 1116998272919339160) (lf 123709890961617) (lf 3195179))) (node (node (node (lf 78582687194285503361908741) (lf 3342687) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413499043) (lf 14362935495) (lf 136905372803241)) (node (node (lf 1812127763) (lf 92369446043676) (lf 1812127763) (lf 1812127763)) (lf 59927477723173) (lf 51133264076821) (lf 8121147479)) (node (node (lf 18143619768329) (lf 126457259802696) (lf 18143619768329) (lf 18143619768329)) (lf 3691421747) (lf 136904298930377) (lf 3326221)) (node (lf 1318945) (lf 4094074909) (lf 59930430971941) (lf 3522869))) (node (node (node (lf 9740205143287027277828) (lf 3228009) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 56627600613411) (lf 128106595147973) (lf 7315742765)) (node (node (lf 29138736029701) (lf 109962437656616) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488437388) (lf 103367511432038939215151174) (lf 8657936445)) (node (node (lf 14563877001) (lf 131956428636256) (lf 14563877001) (lf 14563877001)) (lf 34638307581975) (lf 53332555767837) (lf 3293463)) (node (lf 87046201075363972919820304) (lf 12953575607) (lf 108203214755541699262988326) (lf 3473729))) (node (node (node (lf 95118293082253) (lf 3228023) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 1941701) (lf 1648378493627318318)) (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (lf 26941189365801) (lf 53332287348809) (lf 70926621089857)) (node (lf 85837127663781805736280084) (lf 12282306713) (lf 1576312102422495262) (lf 3391779)) (node (lf 123708011454609) (lf 11806492703664705601584) (lf 62129454243881) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 117111478853765) (lf 132506789404873)) (node (node (lf 5436219409) (lf 92369177608216) (lf 5436219409) (lf 5436219409)) (lf 15637749897) (lf 132506252353681) (lf 8892402629997261095088)) (node (node (lf 10256777044239291965458) (lf 116561118134336) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132504104607919) (lf 123709622509769) (lf 3350935)) (node (lf 4228112411) (lf 1564827) (lf 9445746397715736690848) (lf 3440941))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 40136939708425) (lf 8855486620552901755048)) (node (node (lf 10403094675) (lf 109961632350236) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307602444) (lf 12544200349672429731860) (lf 7986667575)) (node (node (lf 10330320810210796666888) (lf 123159530176596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691405331) (lf 9150593986187843240088) (lf 3260687)) (node (lf 53328528793625) (lf 12685058221) (lf 13134550210374361710628) (lf 3473719))) (node (node (node (lf 110511187370117) (lf 3162479) (lf 110511187370117) (lf 110511187370117)) (lf 30239724199971) (lf 8560262142083443769540) (lf 7315693613)) (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (lf 7449485359) (lf 103367511432038939215052822) (lf 208915799965756)) (node (node (lf 1270064574955216914) (lf 131956697071716) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 11437512784544503578662) (lf 15101305045) (lf 3424537)) (node (lf 106113677910169) (lf 106115691372703) (lf 131407143297191) (lf 3178821))) (node (node (node (lf 253969) (lf 3424633) (lf 253969) (lf 253969)) (lf 26940786663461) (lf 1941645) (lf 16040902830)) (node (node (lf 117110136316053) (lf 123157382692916) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446959) (lf 48934106505241) (lf 141303956250817)) (node (lf 88521223397525) (lf 12953493657) (lf 1843297) (lf 3195173)) (node (lf 6644080675) (lf 12953575601) (lf 66528037642341) (lf 3244363)))) (node (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (lf 29140078338053) (lf 125908377182341) (lf 128108608430249)) (node (node (lf 11879456905) (lf 105563317338136) (lf 11879456905) (lf 11879456905)) (lf 1342130966160048171) (lf 6107619411) (lf 974947)) (node (node (lf 118209782161559) (lf 126456722931776) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766673) (lf 119311441666201) (lf 3490053)) (node (lf 10805829787) (lf 35738221977645) (lf 6778806307) (lf 3211569))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (lf 125905424130181) (lf 44535120437257) (lf 7315742819)) (node (node (lf 15944596496403) (lf 126454307012636) (lf 15944596496403) (lf 15944596496403)) (lf 95119232770189) (lf 120960776315076) (lf 1693423836756623464)) (node (node (lf 10330573015638421438472) (lf 1736788) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1387141674136125460) (lf 6107586587) (lf 3358995)) (node (lf 53328528777241) (lf 106115557138589) (lf 129757943210148) (lf 3244351))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 110512261177481) (lf 110512261177481)) (lf 10847144907794660253730) (lf 8560262142083443769480) (lf 16175177901)) (node (node (lf 83418980840616371454885892) (lf 98967589650476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449600047) (lf 122060287959190) (lf 2105473)) (node (node (lf 1286173) (lf 1884262) (lf 1286173) (lf 1286173)) (lf 104465886920854) (lf 123160135106716) (lf 3277083)) (node (lf 106113677893785) (lf 1581121) (lf 130857387475110) (lf 3342661))) (node (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (lf 57727649128487) (lf 53331750363153) (lf 62129722499121)) (node (node (lf 117110136283269) (lf 136351522422836) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605713) (lf 53332287332377) (lf 141303889133760)) (node (lf 121506840682645) (lf 16711590041) (lf 53332555735073) (lf 3227943)) (node (lf 11208532131) (lf 9445602264933595480224) (lf 66527500738601) (lf 3178833)))) (node (node (node (node (lf 4630618117) (lf 3211615) (lf 4630618117) (lf 4630618117)) (lf 88255274414894044026257412) (lf 179226167279687) (lf 136904835899593)) (node (node (lf 1204243) (lf 125354526933016) (lf 1204243) (lf 1204243)) (lf 11745452195) (lf 48933972369429) (lf 811059)) (node (node (lf 963870386419859607) (lf 116561655005256) (lf 963870386419859607) (lf 963870386419859607)) (lf 132503030800529) (lf 123709622493337) (lf 3326217)) (node (lf 10671579287) (lf 4362575917) (lf 1876069) (lf 3391797))) (node (node (node (lf 22541666230281) (lf 3408231) (lf 22541666230281) (lf 22541666230281)) (lf 125906229436549) (lf 99135164195684672269221896) (lf 1941613)) (node (node (lf 46732801122323) (lf 94569274638376) (lf 46732801122323) (lf 46732801122323)) (lf 6936768500368374268044) (lf 120960574849172) (lf 17249018089)) (node (node (lf 10805780629) (lf 131955757547606) (lf 10805780629) (lf 10805780629)) (lf 12148056213) (lf 6510321755) (lf 3227925)) (node (lf 53328528744465) (lf 35738356211759) (lf 1062977070777794724) (lf 3350935))) (node (node (node (lf 1206980094371930116) (lf 3482023) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 127005338443943) (lf 1712325) (lf 62129856929895)) (node (node (lf 99516339626131) (lf 131952938975276) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 53332287348821) (lf 8657969249)) (node (lf 33537319477269) (lf 16711606453) (lf 53332690001951) (lf 3178785)) (node (lf 123708011454621) (lf 35738356162593) (lf 57731273498697) (lf 3342663))) (node (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 57727112224777) (lf 1513262256791027728) (lf 111225898279995991998988336)) (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 62125695639569) (lf 66526963769417) (lf 3187075)) (node (lf 8117414157133615939724) (lf 16711491737) (lf 123710025212121) (lf 3424553)) (node (lf 1351717) (lf 55530236715013) (lf 62129453998121) (lf 3293521))))) (node (node (node (node (node (lf 141839281831940) (lf 3473749) (lf 141839281831940) (lf 141839281831940)) (lf 55528894275619) (lf 14295834821) (lf 128108608659657)) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (lf 10920940892388331929608) (lf 15101206673) (lf 141303419347121)) (node (node (lf 47832447049751) (lf 136351656640566) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783085) (lf 119311441764553) (lf 3285391)) (node (lf 4228128799) (lf 1116998272785121432) (lf 123709890896033) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (lf 125905692565667) (lf 15436677319) (lf 132506789159081)) (node (node (lf 3422740499) (lf 98966515908636) (lf 3422740499) (lf 3422740499)) (lf 90671650296583557193433100) (lf 48933972254741) (lf 8121147447)) (node (node (lf 48929945346057) (lf 131954818023496) (lf 48929945346057) (lf 48929945346057)) (lf 3557187619) (lf 123709622395033) (lf 3162383)) (node (lf 18144022470681) (lf 4094009373) (lf 59930162274341) (lf 3359031))) (node (node (node (lf 9740205152083120300036) (lf 3359083) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 30239724216359) (lf 110514274869385) (lf 7584194661)) (node (node (lf 46730922074117) (lf 116559507521576) (lf 46730922074117) (lf 46730922074117)) (lf 1433647) (lf 103366625961301253300994070) (lf 7315628093)) (node (node (lf 7969714099905612644488) (lf 136354475212896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 65425170161703) (lf 6510321693) (lf 3326231)) (node (lf 88521357631641) (lf 12953575599) (lf 108203214782563847118569510) (lf 3506497))) (node (node (node (lf 10537279629) (lf 3252619) (lf 10537279629) (lf 10537279629)) (lf 819750800968704162) (lf 1613965) (lf 132507192058031)) (node (node (lf 117108525703317) (lf 109963242962996) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622125) (lf 66526963769431) (lf 70926620958785)) (node (lf 85837127663781805736280076) (lf 16711606441) (lf 123710025162911) (lf 3457315)) (node (lf 8265006124671624741008) (lf 11806492703664705601568) (lf 66527500755017) (lf 3539273)))) (node (node (node (node (lf 10872832132) (lf 3408215) (lf 10872832132) (lf 10872832132)) (lf 29139809902597) (lf 125907571875973) (lf 132506789404841)) (node (node (lf 82209907429036952849055752) (lf 94568200896536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8560081976655523119240) (lf 5839167571) (lf 9445818464107209818288)) (node (node (lf 87421443301523) (lf 117660629778496) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766697) (lf 136904298930391) (lf 3416479)) (node (lf 4228112407) (lf 1400987) (lf 9445746396616225063072) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3375461) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 57729796874311) (lf 9150666052579047833768)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (lf 97318390292645) (lf 12544182333624451366932) (lf 13798705064517816729654)) (node (node (lf 10330573015638421454868) (lf 125358553464916) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1482805) (lf 9150562459341049888920) (lf 3293455)) (node (lf 53330676293663) (lf 12685058205) (lf 13134568224772871192612) (lf 3506487))) (node (node (node (lf 110512261111941) (lf 3244399) (lf 110512261111941) (lf 110512261111941)) (lf 56628540137507) (lf 7969930299079227113608) (lf 13429734148749317144620)) (node (node (lf 46732801122309) (lf 126455112319016) (lf 46732801122309) (lf 46732801122309)) (lf 4228243499) (lf 103367511432038389123694614) (lf 1711438234393477180)) (node (node (lf 10671595675) (lf 136354743648356) (lf 10671595675) (lf 10671595675)) (lf 11437512784544503578646) (lf 123709890928797) (lf 3473689)) (node (lf 123705863954585) (lf 12819292335) (lf 130857454854342) (lf 3195205))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (lf 22542605918217) (lf 1062970472298741900) (lf 1974385)) (node (node (lf 99516339626117) (lf 125356405981236) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 66526426882073) (lf 141303956119745)) (node (lf 88521223397517) (lf 16711688373) (lf 53332690051153) (lf 3227941)) (node (lf 6644097059) (lf 12953575585) (lf 62129454227529) (lf 3260747)))) (node (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 1026937276696404100) (lf 136905372803301)) (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (lf 1342130966160039970) (lf 5839151123) (lf 974931)) (node (node (lf 118209782145171) (lf 131954281152576) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607917) (lf 136903762043033) (lf 3514795)) (node (lf 10805829783) (lf 35738221977629) (lf 7181492323) (lf 3244337))) (node (node (node (lf 22541666164741) (lf 3506533) (lf 22541666164741) (lf 22541666164741)) (lf 99517413499013) (lf 48933166948361) (lf 7315742763)) (node (node (lf 29138736029715) (lf 131951865233436) (lf 29138736029715) (lf 29138736029715)) (lf 103915728511141) (lf 990910679573102740) (lf 1693423836756623448)) (node (node (lf 10268893333) (lf 123159664394326) (lf 10268893333) (lf 10268893333)) (lf 1387137825643986964) (lf 12765570287955625000986) (lf 3391763)) (node (lf 35736342732817) (lf 106115557073053) (lf 1062977070777794724) (lf 3277119))) (node (node (node (lf 110512261243017) (lf 3408241) (lf 110512261243017) (lf 110512261243017)) (lf 10847144912193109418018) (lf 8560262142083443753096) (lf 15906676909)) (node (node (lf 86321931657363) (lf 100067101294636) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 118761685827734) (lf 8658034801)) (node (node (lf 18143888236565) (lf 136355548954736) (lf 18143888236565) (lf 18143888236565)) (lf 12953510069) (lf 1826911) (lf 3440925)) (node (lf 123705863938201) (lf 35738356260913) (lf 1908841) (lf 3211591))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 57727112241161) (lf 62127843385361) (lf 62129454063665)) (node (node (lf 7822230218758660702340) (lf 1474612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62126769446957) (lf 66526426865737) (lf 141303889002688)) (node (lf 121506572181645) (lf 12953395353) (lf 106390194929471084095537184) (lf 3326247)) (node (lf 11476967587) (lf 1613893) (lf 57731139051561) (lf 3211601)))) (node (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (lf 95119098552483) (lf 179227241021511) (lf 136904835899561)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 51132995624981) (lf 679987)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 132504104607889) (lf 136903762026697) (lf 3178765)) (node (lf 12819095707) (lf 4362575901) (lf 59930162520133) (lf 3424565))) (node (node (node (lf 40133852274697) (lf 3457383) (lf 40133852274697) (lf 40133852274697)) (lf 8412526037914533249156) (lf 99135754527523827993837576) (lf 7584194667)) (node (node (lf 15944596496389) (lf 98967321215016) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488486564) (lf 1761367) (lf 17249018073)) (node (node (lf 10268876937) (lf 1753174) (lf 10268876937) (lf 10268876937)) (lf 103366241058964) (lf 6241869909) (lf 3277077)) (node (lf 53330676293657) (lf 35738356211743) (lf 1892455) (lf 3375425))) (node (node (node (lf 1206988890464952324) (lf 3359091) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 127005875314855) (lf 1810641) (lf 62129856929839)) (node (node (lf 117108525670547) (lf 136350985551916) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 48934106603593) (lf 8657969217)) (node (lf 51129505521685) (lf 12953510057) (lf 52232909938719) (lf 3244321)) (node (lf 106113677861009) (lf 70922862583857) (lf 57731273498665) (lf 3375433))) (node (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (lf 57727649128457) (lf 1513271052884049936) (lf 111225898279995991730552880)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446929) (lf 53332287234073) (lf 3195139)) (node (lf 8117414155484147122316) (lf 864791196094234776) (lf 123710025212113) (lf 3457321)) (node (lf 24741763391523) (lf 55531042021381) (lf 66527500509225) (lf 3342673))))) (node (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 15369576645) (lf 128108608659625)) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (lf 10920940892388331913224) (lf 132506252353737) (lf 9445818464107210014928)) (node (node (lf 10256632915856673923090) (lf 1490998) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132503030849709) (lf 136903762043093) (lf 3318163)) (node (lf 6375612447) (lf 12819194011) (lf 9445746397716005191840) (lf 3375405))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (lf 125906229436579) (lf 15436792007) (lf 136904835670185)) (node (node (lf 82814444134824463330082835) (lf 100066027552796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 90673421238059478307651620) (lf 51132995510293) (lf 7986798679)) (node (node (lf 18143619751945) (lf 1638472) (lf 18143619751945) (lf 18143619751945)) (lf 3557187603) (lf 136904298930329) (lf 3211535)) (node (lf 35736342749213) (lf 12953559213) (lf 13134568226422340206660) (lf 3408183))) (node (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (lf 56628003282983) (lf 128107132035271) (lf 62129722662957)) (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 103367511432038939215151126) (lf 208915800096860)) (node (node (lf 1269787) (lf 1835104) (lf 1269787) (lf 1269787)) (lf 65425170161687) (lf 6241820701) (lf 3375385)) (node (lf 106113677910173) (lf 12953575583) (lf 108203214782563297027211302) (lf 3522881))) (node (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (lf 1035927981531660455) (lf 1941725) (lf 16108085478)) (node (node (lf 99516071190661) (lf 116560312827956) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622121) (lf 53332287348761) (lf 70926084087873)) (node (lf 85837127663780156267462668) (lf 16711606425) (lf 15034212510) (lf 3522851)) (node (lf 1335331) (lf 11806492703664705503264) (lf 66527500754985) (lf 3162443)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (lf 55528894308389) (lf 15369674949) (lf 136904835915977)) (node (node (lf 10805715085) (lf 98966247473176) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 100615582834835) (lf 123158187999296) (lf 100615582834835) (lf 100615582834835)) (lf 97318390276241) (lf 123709622509721) (lf 3449251)) (node (lf 6375596055) (lf 104466222497946) (lf 6913040483) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 44535120453641) (lf 9150666052578913616040)) (node (node (lf 84672462880915) (lf 123155772080156) (lf 84672462880915) (lf 84672462880915)) (lf 97318390292621) (lf 12544200348022960848916) (lf 2039929)) (node (node (lf 10330573011789929414664) (lf 126458065109076) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 33538661720085) (lf 6376104027) (lf 3326223)) (node (lf 18143888220177) (lf 12684992669) (lf 13134568226422339960868) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (lf 56628540203047) (lf 8560226109437932765320) (lf 16175177957)) (node (node (lf 83417800140907063963435012) (lf 131952670539816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243495) (lf 122060287959238) (lf 208914457788476)) (node (node (lf 10537361555) (lf 1867876) (lf 10537361555) (lf 10537361555)) (lf 11437512780695877238806) (lf 15101304989) (lf 3490073)) (node (lf 123708011454623) (lf 12819292319) (lf 130857454854310) (lf 3227973))) (node (node (node (lf 385055) (lf 3473785) (lf 385055) (lf 385055)) (lf 57727112241189) (lf 1712209) (lf 62129722695761)) (node (node (lf 117108525670533) (lf 126455917625396) (lf 117108525670533) (lf 117108525670533)) (lf 26941055115281) (lf 53332287332425) (lf 141303419248833)) (node (lf 121506840682651) (lf 12148088985) (lf 53332690051105) (lf 3309861)) (node (lf 3422904355) (lf 17248559281) (lf 62129454227497) (lf 3293515)))) (node (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 1630279) (lf 132506789388489)) (node (node (lf 11879587985) (lf 117657945423896) (lf 11879587985) (lf 11879587985)) (lf 11745468587) (lf 1744981) (lf 974899)) (node (node (lf 819742003801809042) (lf 136352327729216) (lf 819742003801809042) (lf 819742003801809042)) (lf 132503030833297) (lf 123709622493385) (lf 3547567)) (node (lf 12819112095) (lf 4362575925) (lf 6913024035) (lf 3309873))) (node (node (node (lf 40133852209157) (lf 3539301) (lf 40133852209157) (lf 40133852209157)) (lf 125906229502117) (lf 57729259970569) (lf 7449960547)) (node (node (lf 46730922074131) (lf 136349911810076) (lf 46730922074131) (lf 46730922074131)) (lf 97318390243469) (lf 120960776315028) (lf 1693419988264484952)) (node (node (lf 10805780631) (lf 125358687682646) (lf 10805780631) (lf 10805780631)) (lf 11363464594523139899412) (lf 1810525) (lf 3490067)) (node (lf 53330676293661) (lf 103915996946589) (lf 127558718357668) (lf 3309887))) (node (node (node (lf 756688309946753156) (lf 3441009) (lf 756688309946753156) (lf 756688309946753156)) (lf 96218610196643) (lf 876635) (lf 131957302001836)) (node (node (lf 99516071190675) (lf 123156845821996) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 122060220711062) (lf 8658034785)) (node (node (lf 51131384569883) (lf 1966192) (lf 51131384569883) (lf 51131384569883)) (lf 12282405033) (lf 53332690034775) (lf 3490077)) (node (lf 106113677893777) (lf 35738356260897) (lf 62129454243941) (lf 3227975))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 26940786647049) (lf 62128917192721) (lf 111225898279995991999184976)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 48933972287513) (lf 141303352131776)) (node (lf 6936696433977169445004) (lf 16711688361) (lf 106390194929471083827036192) (lf 3375401)) (node (lf 11476983971) (lf 55531042054213) (lf 66528037642313) (lf 3244369)))) (node (node (node (node (lf 4630683653) (lf 3293535) (lf 4630683653) (lf 4630683653)) (lf 99517145063587) (lf 179227241136199) (lf 128108474212521)) (node (node (lf 3422724115) (lf 131951596797976) (lf 3422724115) (lf 3422724115)) (lf 33538393350181) (lf 46734814781461) (lf 1666396739890462770)) (node (node (lf 18143619768341) (lf 123158724870216) (lf 18143619768341) (lf 18143619768341)) (lf 7084346957107568115856) (lf 119311307448473) (lf 3195149)) (node (lf 14966579355) (lf 33538661785629) (lf 59930162520101) (lf 3473717))) (node (node (node (lf 40134926016521) (lf 3506535) (lf 40134926016521) (lf 40134926016521)) (lf 1368103) (lf 99135754527527676485877768) (lf 7315742821)) (node (node (lf 29139004497941) (lf 100066832859176) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486540) (lf 48934106488855) (lf 16712016089)) (node (node (lf 119307280490633) (lf 125359358771296) (lf 119307280490633) (lf 119307280490633)) (lf 1499191) (lf 6241869853) (lf 3227927)) (node (lf 53330676293649) (lf 1432179870104141854) (lf 108203214782563847118798918) (lf 3408193))) (node (node (node (lf 1206988891270283277) (lf 3391859) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 127005338427555) (lf 1941713) (lf 62129856897071)) (node (node (lf 117110136283283) (lf 1409068) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 66526426882133) (lf 8657838145)) (node (lf 51131384602653) (lf 12953510041) (lf 1576312652513886238) (lf 3277089)) (node (lf 123705863905425) (lf 70922862583841) (lf 66528037642343) (lf 3408201))) (node (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (lf 10920688686960707141640) (lf 1513271053890756624) (lf 111225898279994892218925104)) (node (node (lf 47830836387863) (lf 123157516910646) (lf 47830836387863) (lf 47830836387863)) (lf 91882494582086001678942224) (lf 66526963769369) (lf 3227907)) (node (lf 8117414157133615890572) (lf 1116998272919437464) (lf 123710025212065) (lf 3506473)) (node (lf 29139809902627) (lf 1459212463588810756) (lf 108807456308923179341512744) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p1809497 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cbe1e38b2d829a0e3a595c1d706052ca620c85c2964f0c4c1828078964b135449e496792ce01c2575c8330b4d28a60d98578906728a44194a1b89fa2baa3a7ca1b0e9d2c8e32286c88e9721b43a54b218586237a58fc33512d61ae23a8c0f111711c5e38b87508e4f1c9c0384b1d92d21f7a58dc9cb02652c662c785be96030bb45804b17954a1ada58ac58d08b612ca589c60f0d812c4603482c0946b28d43be47118e221df2587c98f0d6d2c3637281b7146328c435c4b0b8d46123435b89ff095526164c282868ef721b43bd4b09846e0cf2583c6010b652c065188a68930b26143bd4a1d88e215e2386cb010e1a21a435b86930d2a16ac50e84ac960b1a9448347eb8fd61162581c1b107c92c06400882f15dd2bfe3be885b0e992bf64e4880095f716bc57cc9f50ef12bde2c785a68adf15bc0964af587ee17b42d74af380660a1a578c4f3037a04b2577c5ab0d3212b2576c4ef07ee12c2575c1b315c52ba61fa84b095cf186c3604ae589ee2b8e020813295c31a844a94adf8c0e16ca56ec0c709592b6e35084f515b3179435b4ad7955e1ad256ac6250d212b4e2d8894e95a31a84352895314ee241a567caaf0d712b3620785b8902f082414347ed902e1c1622c87050fd92b2e03482c2958f01042808ab5158e04ba564c6b9025a2b1e4388ac590561d3a561c9850e951c3e3ce870f10fe1b3a560c6d712b12afe28a89ee950b181c5424abd8b662aee23185b6938307344e04ab989f61ae255bc5fb08e210fa55ac5010d712ace21086050ba12ac6354824906952abe4b58332955b21ec3644aab8bba09241404aa9849217a41414aa78dbe06f44ef86c8954b25ac1984aa3818e0ce2550c88710152a7e1d083308df702241408287059e01c439286fb0eb61fcc0e0804108f52a7603883c115371cac42787b4953325bc3644a97812e01e2068c00501a21be443a8738952b08e4112800c9527102430285b69523193c3484a8f880e112a546c5cd0ba22a2e16d86689513133c20484b30afa112a543c64f0b612a1611085b286130c2403c4a2d945a1024541c0e909712a06025840b08a129fe088800c94fb0c74185807894f7025c16c80788fcf10043f388750f9529e637d87e708b129de0898a3294eb163c2d44a7393361b22538c0c709ee0ccc34e84ac94df1ae42f8894e94db16ac535c981066129a62fe86b894cf23cc107894c94cb21fc401c86d1005298e3ce8a618e1e21fc3654a5f8aca01e252ec29714a5296e0a780ae8fd30a641c747578fd2116238ac7150ead29661f48a550f7e1a5438688010959295e3528a5594621ad2529c14d00f1294627886b4943f1b9435a470b88b21c2c3f84303878a287a155c30300f10a5615282ab0c6a0a52527c6210d812936240858c9497139435a4a2d8c3e28b2524c4870a4a1632523ca37144929164e284ac94870e5c51c4a4185320af251ec6a5147928fe4b586b2947b1acc4b58a269477088c19e4a3987d2280c19c47d9909e1f6251bc8330d6628d6388886e9467108426a4a31930e0fa2517c64b0d9128b628f8409142a088400680d9097128ae3e383e89453216c4404a2786460cd2512c58f0bb216aa511c335144326042d5446b857611ac15e4a1f878e01e250ec83310b6201250dc82b1105065e16b819700f12866388879e8eb31c5c3ac478d90b61e3250bc96d105d285620485b693eb21f441747438c960aac4fa85ae8e0f1c1c3a148278af21c3c4134a13874615140b44a1189be283e24684ac941b194418a84870dde1a42505c5eb0dc61acc4d3c98707cd1f1e3e389a70d6528262a386ce940f10842e8478990fa1e223c5c79d10da1e2a502c22d0c3e0a32501c9690f7d1e0e43b8782940312b44ffc97910d127f62ec86e50d6527ee37184df0d6927e62ef86b293ef10242d849f58f1620c6436883093e724440f0893e93e30dac1b788c093df180c36049ed869e27ae4c487768f4b1e94443874693d301c422c872713cf21dc3f449e587ea12e24f1c54d096d278630a86c093bf264c1f44829905620a24eec57510f621f441249db932221523d7c7170f5d2766436886a907320e42e049d7931a219a4eac1b107d1274e113823b00191ea643687a893a309242e049cf8dae1ad24e6c7170f45272e3cd89c990fa1d224e3c63b0d91217634f86cb10ba221c43c49c593321e824e1c5470d9527060ef8078937f217434f49bd81e20cf24ddc3ad067926e635485c10d360d3a4dbc063058526d63ed872f80e21c2c39749b38a8a15d24d8c207066126be0318098935b0e8410a83309357073c0f18078935318ec36749a78e2e21ca4d2c6151341268e32882370b65268632885b2933f083c198499d8666266e4b9887e93331c544034997837a0f944cac6cb13271efc4c8c87d10f5263e4c48866905b20b44c6c8871071262e3de8989910e1e924c3c86b130b21b43e04701800a01c437e88770e4d1bfe00287010dfd260e2d489818f3e25fe42d883292fb0c8c199497b8e2e1f1a4bcc87d100125de058833c92eb001422c86ff10ca1faa4b9c70f0f3925c636486b312df21ec4b6c87d10d125ae434896990fa1e6a4b3c72510ea1e424b2c3af070e0afa4b1c1d9039201e2117c3b503b60fca10fc21f045e00324b0c6ab0202139c264495f849e197c2e0495d881212ca4adc2f507c5) (q (ReplayFast.packedGroup 6 0x2f745f48305092e154c5f6c07917d705341c78299055e2d540bb4be98616246441c89af092e2f8c2a983b5179a1abc37883f297cb0ba417d8a9b877e2a6c038472b909e1caa5f1c30317bb125c2a98bcd062601440318b8b88ba02620bac1750d6926be29b86af065a2e2c5ee8be5135e2fa45f1805380a60e025f4c3030a6e2e2c5ee8be5092e154c1da831517be075c0318b0517cf1ad40ba817708ce25925f2cbdf11aa235c44686a5177e031c4358869174e21b443e81fb10fe200425883f50d8e18ec2d288d90c2e16ea4d7cb8b17ba125c2a989af0606125c2a989af17c70c545828be1892e154c1da8bdf0d6a05d45ebc553076a2f5c0b781c700f20a5c1c7417590d221f4435886d10fe14dc0588175168607ec161863b0d8d26be18a81d7135d2f7e27884f911312f7646f8b8b17ba01441818497179a154c18a83b50fd12f7646f8b8b092e2f3418a8553076a26bc18187e98aa62f5c06a817101c21fa40064bd788ce2f5a5edc32315612f5e2a9846902ee2f5652e82be935f12244d74b8b892e1bbc46f831517162f6c5e68bd700a22f525edc6af065a0e025ecc4f911412f5e18a84870dde2f345e88bd586062f4e1d383f297a311a404c4b8b8dde0c542438625063928361d18b8a9073241c18588df0dae24645e78947141a1a94369894f090e0c5418e85d5090e0c54191831d0c4a182c4688953041e09242c7854f11720e8c32983310d1a1e6432c888710711e761d180cb06461a94199879b0f3a1e8443e886d105621a443f88070d6e12c42d086ce979f1b544ab4a0d8daa1b5c4ab8617141a251a4ffc48d09be27fc35a4bcb866a2f263be8280978f2aac3be833497831acc2dac86b10da2e8a21bc699093e16aa1e5c22d0b690c2e21b83cb0616246252fc48d0955250653086b090171a942be430b86162284493880b06ea2342405c3a1040e24e45e58323101524e6352880b86be241a185c53712820c2c36986d7128e22840f08525090e162c2aa8939063a0c6453e88d10aca0d7c103893d120e123426f8b4b0f321e84443882b1016201c26184a9082e2f2249cc3a10baa189430b894f178a2f1a185c94112720c2a4a0c6a315c2228449e860b178124e61d0853714c10c2e4508497179a1acc35a85d509e2137c1858935178225042f3837511910c2e26f84d90baa1bbc243858b063a0c2c2f384870dde137c2ea831d1272137c26c85d510f6108449e49399272159453e431d88ce1a42185c31906160c7452f88c696c32d842554bcd83a607842a943cb8796255a597c3a9165d2f062898bc0879710dc45083cb12312f06210887b88c2117422543cb86ea21ea1e4c3cb079201e243dc53710f60d7c5e0487b8a6e0e8436a86490da221ec43e88690d4a2ecc4684bcb8bfa13d458b4bc987ea112a5e0c3a1117e240c36a8bc0978f192c5a9870f06612f1610a820711952f0e19189b0978319242fc86d110f6221443e87c910d21e8c35986971361013e0278098977f1a944e74bbd90f621f45ddc8690d712ee624684c8976f11c433f4b818dae0e845c08a6313612ece36a8b3b8bf21aca4b6c6170b6110de1d0853709f2031c5db8919086e251a2c1c57d0d2e2ed22bec96d0d9510de06384f9074214dc59d879b0f3a1e8443e886d105621a443f880709561a7434a848d15ae1adc36786d30daa175431d8957127a10dc2be8565177110de27c8537018e1e8441588070956123449e879b10fa21a434a86b70baa12c43a48bb3124e17f421b88d1025e0c6407b86910b06134a5d9c4870f3621f443484f9018e1e84415880709561a5435b85d50a162eca5dcca7d0d212cee1d0853706660ce434b869d040e2cec255863b0c92200443e88690d6a1adc36985d512ae120c348831911a12ece2c581a317652ede36b8b81176b298c1994b818dae1a5c5c0496f92de273a5d9c0c70f361e8443e882b0e92201c5ac84b100662ec61fa8454975f03dc2aa84d2975b087414c82ba97570a640fc4ba9829e05e25d3ca2712d6273a5d2c4930aae130a5d1c87f0d8d2e8603181d102fd2e7e43a86f900091f3e43287ce973b0ee41a54b9b81f204ba38cc8650e3127fe4ff84a89733254c3548906972f24f43558906972b0e5c47a4b93931a1dda5c8c60312a52e3e1998b8d938a12aa5c5c6b510d221f440080cb167e2b5a5c4c5450d952e1e45c839512312e161cb8918970727044a34b81939e2986530886a8fe31fc422c4b7f86662df64e5812a96f70eac19e4b79841e17bc14349c989e6031c2a089c896ef19442dd4b758c761b424e4c13313922d0a5b9c6210a461b025b8c23f06a52dbe0988ac307d12db62c785dd15562be42d44aad90fa2ab25b5c13316d3272c1994b6786460d3a5b2c473087d25b643d896d0d692d8e2f5864515321ae25b0ca650d952d7e519895296bb154425a4b218c76192c59048278dc211c435c882710d52d6e058813296b3031c0994b5783b6251a5aac0e101aa00325a9c69b0d9e20ce41985a896a301542284b4f8b2a165c4ba4b4d8a8212aa5a5c323153d2d2607e80f90e012d1e1078a26968b08dc46f4af787ee2bda5a1c79b10022d0619a8b3f8d3a12aa59ec6550b71286630889528efb28643be4b3b8d9e29942554b39847e0a1259bc40f129d2cd6107894e96671b244edc9db0cfd2cc608086ab0699) (ReplayFast.packedGroup 6 0x1f240f847818f921e023c7c7c90f1d1a7e436869e8e6b21f439a472d90fa1cb2392c87d0e4914d641585348e5320ac39440239056008a3b3c82b10211d9641587e28e63216c398408d90b602323b1c85b10b11d8642d883c8e6f216c3f04639910e18e2399c8870e65029e44380a68d5b218c356469f90c21a7a39ac85f0d3d18e642286388a6b205429a44598fde11620f8c76703e11cce3b081f08e631d940f8472d8ec607c2053c733014d1ca639b80a68e4b1cd4053408d8e620232038c72d00e11c4e39280708e071ca403840238e26008a002c70300091c26384800495030be45f24a5d89be2c2a524c6d516c5209e2fb8826941b142c54447e789c21f9a4fec4f916b127ee2a58b1493cf1a8c4fd496f8d4227f24afc6a912bd236e28f8a80917f176453a43cb8b1e1702027c3cb17b2013c1d185471119013e02788b8905f10842e647e7891a040426343cb92320d7c02787e707951fa62108b508e571cac03847e78d2e1a9446b88a68797246402780470fce22e448385470fd20f2c2788927128e1bbc52447e98a8e28322a9c327064a083437f404f809e011c24b832d0aa51bf612d82de8c5311644f3881a870f1bf4002430b87ee10f2027c91906be24641da8047009e0fcc1ba830b0dde0e1a2c0c24905050e1e3f486af070e136427a84df12de20bc47c88fd00d205fc09e813509a61954519858108c618a422a482f80d2236c0bd817f03f6053c0588a3d0caa2abc3d1c5f30bf2252a1c3cb050d6a21cc43487c910fa1e8c417896f070e18ec48188bf00d2236c2fc817f03f602c432a83350df224024d5c0f709a90e1e03488db070e05fa4b7c45f00c62e844b2c13d01310f262a084f112de1b1a185c919076a013c1f980470d5e26ac378404f9232011c027413f90de25fc2d7404f876a0c0c582806317420c2c0bd80b101aa07ec4b2863b009e224452e83c90dde04fa1e4c06306162abc1e48bb30d6617cc54a894a8793018c18581fb10e621a43e4887d0f4620bc1e4833512061a6c54a85f90b522402557c1fb117e233c51e8a950bd6232a52ec1fb11fe232451e8a950be624fa448c54109e22242027c45f009d065e04b819690d70b5409b83528df31a6c2d44553875e154c03486f88aa721ac03485528df305fc0bd802b029e03d210cc00504321be443a8768937f17f435b48d78a8e235a2a9c3af0aa605fc0bd814f01ea009422f8098935f221c4df4317862e0c1c03c49ab8ca61fa63f48069075e2f540bd47e9875e018c5d082bf01aa03843f448db80d2154e1d7817b14ba0aea09fc0631742122c2c6813f01310f261d7806317420c2c1c3c0b103f6289a185c3af02f60e1c15d40478616011c46f4173838e01e2023c04702e624642a98315179e0f222a9c49707860f243698552900321cc43487c910fa1e8c4008839967e0cca2a9c553074e0fcc4d582970f37119c23482be87930d7c29b88a1117213e406383a30b0505ce2a7804712321e6c0b98305062601e40e383c9076a14dc5978beb08ce0ab45ef84610b72253c36a86450bd62ef43634173923205cc023479b9232011c1da846908ce118429b8173062a0c3418283131286233c03c84f10dae071c0a68b2f02ee0ab405885b9112207d6107894a82e7125c1da83c308ce14dc1968acb03f605cc1f9835d06be2f7c0fa86d3016222420fac173076a11a423382bf159607d422e8bd710721e6c11e4891968621f443486b50d2e1a545c68334900f1a842ef86b08fd30a64006479b8f360b0a3cec3f516ed1e6e0138bd0808f0c2c02388de80a717c435b4047808e014c3f486d50a9e241c4ab89270a6e0f2e27a83230d4a22e41d180cb0f3a0ccc4a7879b0f42194443e882b10d2201c35b84b10baa17f41fa83cb11a11fa602380530fd223e427a85370a9e229c1d1888d8196160a3f4c04700a61fa427a83230a6e153c46b88aa8fd3011c29b86a5141a153c45c475b886e12a2023c30b11be011c36b894682e7075c0b98bd6808f2c1402341758eb601c2023c05312321abc1968047061a0e043f48497179a0c4c1828553076a2f8c5f6404780a61fa448c8047092e154c1da81750d5e0cb45f18bd703ae018c0bb8381029e2eb42338acb04560032023c91900a6011c3f4c4f509e2247a023c4970aa60ed40ba8bcd17c61fa4031817708ba053c5e8804708ce003414c82be8eb71c9443a875a90d70ebc565483982ee0b0c0a78a948e1719441e540538616246441c89af00a6223458285370a9e1c2c27c889106462aba385c6b5141a236c4358869111222d4451886d10fa031c43f8801168612ac10681ff0922123c00286c70e1218f43854aaf89f2235c44448db8d6a28344358869111222d4436887d018e21fc4008b43096207ec1fa86c70c761914458861f0b750a2e145844c911b2c1444648d78746032c5da488d8a9e26bc3f3c375120e0c8c4ab88b911a20e8c0658aaf17651dae43b876a80a70c2c48c8839135e10a429b8bdd17be014c46a88d711b622343528bbf018e21ac4348ba710da21f443f8801095612c424780210d8e169431e87e708b1014e58286af065a014c1868380971729e43e5405397ce2f8424b85530d5e0cb40eb831300c6014c5c54be797be2f8e18184970aa60ed40eb831300c62f9a5eecbdd0616237a5eec49712322f342a983b517c6))) (q (q (ReplayFast.packedGroup 6 0x2d425fac20f17e9337619180c70ade2d8a66dc4710bf619f266cca030665267e191899e99af14745894cd5837a0f9a669c5070d8133464bc880c90b321641a7485b818e216a41ac0c71069333e2638beb025933360d9812c999717d4020828715fe04c2664c2f917ad26164c283e8961b13ec5864cc7877a06b41f24cc5869e0d2c002818d0e820422661c4f30646031c5a689c5066533063b187c2997f141c2674887870e1f5420d431b818628e41f48015110d0c2618d830894e31ba436086090c421092522c96912f229c241ac20f106a1a6c34c8a45066901760b181690316017438f8726906b083c41a4baf958a20a40968baf0ae928fe51f8332997b1d843d54cbb8a9632e6241858c996f12e423084b698e300d405e81328c831904638455d8fd615743814cb584160bc43238b6c99670ca41958386996303ac5bd4caf93be1b42656c645041e29cc5514cab90fe1b22654c2490509329e1fa85b0994b26c4103879f0e222aa2651c31519430ed41f94c9f92fe22043644c9d8c8a083c649c6c9182b266c198443789de1504365887f1062200c43c83f70bea2bb46498c7d095218fc34e8695092210dc3f88c1504221c2264dc2ef169132663258bee992f17442e682db85b6099264ac50d0d812bf62568afd025d324e1fb85f50b4e1a642544c918dd2121c291858c991f03040d88ae498fb123c29e8c7d0d95323624684e10a821b1c43f88030956031c47a4b8d916603b45c64c8b9852229a644c1151465283e2708a0e990f0edc06d833c990b1cdc40249d585f2275252fc4e114bd320e2798b4c932f15044cb4a8f8d462b84493893d090e142c2108a8e99032a6435a4c7b89e231ea63fc46502fd31f643f8803095131ee2a0857c98f3251c493893d090e142c2c64c77923e108449a4c7585da2a9a5c6cb8d116531ce0de8541184126de18989b698e316445f74c6f8306063c2ba41eb83d60a0a636c2d105960a02635c21b050531a6331867c98cf16442d34c658d32170a631c7eb0b261bfa630c315009d317e1a1828495df09842e7479793ea25e41fe821115dd0c0603887970601317632684591091316e043813298b3123c2544c5785ee31560dc83e898a7237c1db88b8986306ac07e81308fdb140448d45498fda1522457cba7115d2ba62c98c308d8b18ec3628ae90b71314655084c8989f313437f8817806a205a626c1fd04820a02625c34b162a0d32624c1b90e05311e20d85c2988b019c0184c4383520f92620c28703d20a1261fc255050930f6034846c98770bbc1434c398906162261bc03b035e04ca61ac2e107e530ce42287ea986308042d44b7187722dc2617c03b037204ca616c223159530ae1408015050930a6076800c8cbb0e1c37f87270cba1faa613c041050530962cb85c2984715642ba4c2188fa15e24d3c5f905f2269c35c4c1f85d221bc3b188730f020104238828505a219f2545c6051515307617b81b907cd306e0d4818f02593066247852f0955305e0ba81c2982b08042c98437135d304e1fe8386982311f42bb4c0f8a462b9a606c7bf07c5302e3b982548a73123c29c84aa92db101c4b64c09880e18142d84c0788de11b203bc07700e60c82602ca03066120d62d58837106a27344cc83350d3a2b72601c0f706a52f7e27b8bde98032a8c4e58ae497ff120c3484bfd8efa0a1a5fdcadd0036016a5fcc7610f3d2fde1038a3897eb163c2ee85a897e711f453c87f297e310f42d589f50fbd2fbe10585a897db03dc0974beb95421d1a2a1c4f30182150c2554be98c0616ca545c42115662a2c2e64be78e061f5c20e4be58d5209242ee8be48adf040424684f30f321e845508ac5133215ba5f2c58f0b852f8e06383350f3e1c440208aa9018e0cd43d0879f158a1d9438884f317b201042fd8ae505062adc0d58245152915be3dd856f09552f862888ae697bf17d41fb8aee97bb216419a4bd9807606ec0994bd7808217ec1434bd5826604b401d8b4897a300d414140a7892203e40534bcd892212aa5dec7810fc92e9e0768b8d81b600325b1c0c706652d663078b518a221b023a6c7370e990c2e2fa830a92ef07ec4bb4b438842113259fc041156d2cb602084fd156d2c56122824116912c2e1fc84b095a30bc433f4ac7969209141718284955f09040fe8282952b26d420f4a898c062af2443cac3026521f630486c090ef082c14348758a8a06dc0b1486d875e018c15d4865827a0a32431c2eb0c7a27a2144c23f069e03dc144814490c31cbc411485f914213fc4a3485b8646207c199885992d21e9a427c94709ca24f2425c8a10a02249a422c325064e1bfa421c82b0f360afc41ec465097520ae23384630975209e570826100190f3e0a683cf071d0c161d38305062620820a8c10d02a202ba410c303165a01e240fc32306992066191834a8df7061437d481589f6209a408c5fd158d1f9e2898ad08f771aac3f347098f761c223dcc7bb0f711dd63dd87748e8b1eec3a247238f761c8a38dc7bb0e351166410845880e3208403847d190421f423fdc8210ff51fe6410881e800b213c00247ef909e1fe2356c8650d591f8e43288428ee721943b9476d90ca1db239fc8650e7d1cee432873a8faf21943eb475790ee1d5a1c3c877070d1f3643b87cc8e3f21dc38f471390ea1c4a3f0c87510951f2643a881883e3) (ReplayFast.packedGroup 6 0x8745d548778bea21da3d2c1310f4a0d42554c2490d5201046908aa89a3302a465b4761841e163c19186a904920d3c3d387ab13ea1c443b08d190b552bce2ee858f041e1c444bf8bf50b5618ec1fa869108aa0b845794bf98bba163c3548249168e2fe42e14aa984921aa402087af0f022ac41a88aa9050a0ca410882f705ce2d224bbc809106e12b44bb85aa90c71b744314c7389e631ca64fc397193d29d62f78a748d0f193c3434ddd807a3772242c6dd0909269e37189a693ff1a8c4ff40a7816e029a431c2fd10c531ce36f8c728f230f543c84be386462f8a68cc5e91a3132961918ca49bbb13f46ee4485872e12126a8c6a91aa137be36f8996983f17ec60f4c2d876e30b21e4c6d70791339e3538ce693b7178c4ed4d0f872a343a63dc6d718f520861d4882091231b5c4484ded8a2629da6f5c6a50d6534d636f8d34905f18144174d6b8d4635aa697c6211a5d029e19580a690eb0e7443a4af78bb62bda5b9c6e916e525b6327896c936f0ed44db4827904e2c120a8c0d902a137a61d7817f02f2019c0a7800c9bcf178c17c82809a6300ec01a8d3097bb0c8c0638bdd069d37960f081d5170d378e376891905f20e5c1408de18efa0cc26efc7810501377623981bb087e1d363a681309bb7025402b4dd9881212e2666c10109ce33326eac2491ba9375e4cd86cc9bab17a44074b6989d62da40964dd389e61b7c6e94ba38c8a2e8a6e9c541072e340a242c645193d050e2c785db0b5101960ec848500ca16340a1809899cf2a844c68ce70991372e12e8dca9ba3184c5034dcf81de373606e800c9b97181c2e84dc98c8a1b1a6e3c4231519371611f85d09b8709642e74dc188e606fc2bc4dbf875e053c0be4b298bb6163c5944dbd9b0234726ddc3f70b5536e6335868e9b6f22c40768dae9b6b0e8410a83369b6726443654c6598ca13220cdc8ef1b4e23b2056c0ad0335225644a88f09b6303042a38b609b5f003406d88b09b5b1fcc23e4dab912e24626d4c4b701be00326d3c6451b453696363887f106216b424f885c9b47163c2eb85a8912f1bac4ab489591ce23ac47488ed0c8a323226dc4db112a24ac2738928912b13cc270893489b7225444c84db112d36860de8d8a8337066c08c4d9f81ca147c25a4d9d818600dc0994d9b81ca35226ccc5410d95365e2a38a5e98ef31dc44c892b119224fc41ac4f70bea20d26cac6df1231001e003800b0479364e06580bf112936462a289dc846708cc110800c9b1f0e5c6c6c2f907c52a5e0c98a969b17010427e81328d8b273c434899112f21b5c2a086c70d8a31ea6c4c3230d4a2c5a6c3c33d07620e0a6c2c3b71379360e1078327016a0cd26c0c63f0d9135fe3258215142e1ae44b58a9e9afb12b434c85a6942f1a5c34d8a170d6d318e2c88c629af7044c28484d49af3081410b80b912e935de2a286d7074602fc27f85829aeb13fc35a4d738a7e1b2a680c3a306720cc405c80c9064a1b2c37f86c90a7e34026b8c2811adf28d435b47cb973e1f2c1ff4a17942e16a26b6c7bf0f8225a44ec83330d2e1ad26b5c6e51495288625b84b301620fd451083389ad30b242bc8575011606443814d6787761c0a6b2c2cb058e17026b1c0b906653586198869b0b5535761078d5c9abf081437f4d5d842a0bfa6adc601134505ce0eb8172905f2acc16d882e9ab3020c042867e9aaf021404085769aab1a842f386b29aa731942614d519562092434d85c09a9f275c2e24d4d84062de26a5c1e90661352628384b68f231b7c1dd83bd0e5e1c4c3c886cb0a76218c3f882ff1a8f190c3644d45837a1b7c1f44d438a82340a6a0c9911a7f150469ec6df0d9534ee40d855e9a730914120870099ff14dc67f4d379542132a686c3331a1a1b2a65ec3150ca216c422d8690902703dc20b84d4901f1aa408084eb0832203c264869d0d320d3c65e85c2901f1aa4409880f0f5e1d841a7869b0b8534d60de8d3389e615042ba4d3199661c9a697c5230dd2121c22584530052015c0488093063a3242696c69d099132fe2838cbf09aa06842b34d2b8c7e08044ba4d298dd23252693c28513d60d42692c12f1a4702dc062838698bf1c5c3c08c5f026134861de83bb0f5e1e0414182850422080417b8b490e4e32cc1a7426b864625ec4e687af04d60f8a689cba51a261b2a68fc53b0d9534763658d1b8a761faa135c34b04d60cc268cc6a904922aa421585c29a2f0f8c1f48cc7077606fc4f44d1585ee06fc1f44d1393222032688c55b0aae27a2368c2f10da12df65be83389a1f02fc0d88b1b96360ce2686c0b11a1714dc25b4d0986720cc4683c0c31089293e28e8a4e96f31c9c3818387108a02d41994a758c8a083c5bc877912d227d437cc6f90661276e322820f14e91b464ed86d09a0b07ec3ce4d03818e1b2c442887f139a200c41c4d018c7e1faa41ac3f7106932b636e8cac993f083c64f85ae99ff0fd425d4cfd8c7a1b22431c8630d91154e19c8553066527764ee86ca99f706cc4d94cf9813a041a67bc5e1083210fa67ac5370d9516d634985b50d6133ce00f80d099e30e6c1f14cef84c20d4a08bc4710aed02a626a84cf034202a408b4ced891a130a675c3fb108933a607b84d099cf1a642df4ce588162a0a671c2cd153933864c685be9803031c60046878c2a16c422d86910d0e0b643354cdf8c42)) (q (ReplayFast.packedGroup 6 0x24241fb88c0890b0a6403483af057e1a0c4ab8223053201a41d782bf060a1a0c1708171001238d40fd84849c2f088c47a448585b2173c30784151b4e175447a8c07064623dc47d88f907ee12126d3c6dd1231301e3228c9d072e242c4848af5106221fc42b86c70cfe14dc603468385320c1410e8223075e182418b85cf0ba20f3c34186c11c320df26cac46702f52d0e34d869306950b6616c86689657224c41a890894f7227c41a8924923f20d449348f38a222d0a44ec92b18ee22642e888350c1e247a436caab13d62f6a0cec3870fea11ea0b8c29900d20ebc4798e0710da25645e783af053201a44798e0712ae38a447a889d175601a446883af053238d44368171033a07e40fd88f31c0e0afc31d89590f460ee453d8449123129ee1e18303160a241c0eb8b2b147a02c429b817e91e738bc0b84449872e1b746c6825f955a1efa0cec171077222745d5806911a221b471483af053238d411f81f304be098415d82c105c20c140cb863b1b4e067403c8317089223cc4a68905122e25541cb86dd1c2d23ce47989111296240436c83970bf21a946f5826b10e523ce2f9820f05021ddc3bc8711131227d443785a90d361a4c1a58bb31205112647688f311c2238c47885f30d4a1b646f98a0b10ce21cc43489890f0226441a8828502461b1c447853701ca2e820b8c89d175601a4468886d1c520ebc14c8e35071e053422481f304c20aec16082e1060a0c5c31d8463105605c405884d911ea08fc53d894d14ce24144aa83230bde2f2a53dc0090016209c5e786b510e621a44e6899114f61b2410783971221210e00b84330f95112671483af053201a471a889d0aa20e3c5d5886d0892210c072816b1b2a0e12224c3af071e05341828317089205fc072838494f70ce4513839711ed112653d816b0b9e12dc25d84490c5d2eae12c8baa9c4337ac1918aa4913b0a641d7889d071e01a40a68e211c572344187cbad05570c3c1554e2185320ebc44e838f029a38cc71482691c422b8471580b101ca05ac6ca8e39129223bc48985f31c6d38e6719894f1c42179c71483af113a38cc14c838f029a38ac05880e504d205ac6ca8ae1123223d471bc3971be6083c4b583389c5b0afc15d863b03f616a26cac86d1c5236541c04e2b80d215441d7817f096e20ac25d88430346136416083f5080a0b84182831703f638945708bcf0d6221a44fa8e2b144a2bec4a84e2b91da24441cb8a549c4321b44ac4d9585320ebc1c7814d00d221b459383f3057e0aec70386f108c607cc0b883530a0602b244ec069113a38aa0fac8cf03ea23c25fec55108d92f0648c8e3111e92cae5e78bc0913b0ebc14c80691c6a38a40cb889d057e0aec703863b03f62cac4688bfd12c60f344ab8907129e2464716895297fb0ee4468894712ae246447a89531b2a38c2436c86d0a3a3882436c86d0a322ff271ac2250caa0b02718cd8f0f7e27d44ed894e90db21b42908bfc96670e5c3668885139a0cc41918b53120121b614c83af10da0e3c034814d1666368618b8e0696670ebc4368e331c520a641c7814d1c4238c448c8da1166538ce112865515992cce4a386df124e255c4a788f508e219142f6839716653686714886d075e0a641c78e21029a38c448c806905c2210c5d682bf057602c432a81fb1b42232417c89429b431b7c46882f9113e23c44a58da11a0e1d22718cb27108605ac35e83f290db21b4717c069032e38ae1c58da69b43233c44f8da11249369e1d7855102f529d61918b3090db21b435f8e20913b0ebc44e486d875e21b444ec069175921b61dc8e29053200241d780591c560f3c1e183cd00f2018c43682bf1c0e07ec0f982250dee1b0428384230ba2234422f80990346246444e8da70dbe251a44ec92311de25244a8889d072e0be40208a749b4f255c17c83e70f7e27d46d3894e9c57002402c8e2905320ebc1be83ed1c5538b617c8b6c9c570c0c031809908be0afa714c2231b0938867118bfc85af0b5c7104e279c4e38a44a485e3129538a62ee85ef12a1389e46588cf0bae2332710c30507a105c6259817109712ff65fe8e2105320ebc231846108ca0afc0cb838b02f52ff614c83af071e32dc2a88069029a02c407280f109660fd4231840f16220afc0fd821d05c20c5c59388c117fa22f446188cb119e0e5c2f68afb13020ce25fecbfd1c4b38942f785fb124138964a585f512492ff65fe888f1136121444f4bfd9c4a23c4492839700822ff419c4e259c4a1de466488e5090a2482712c96913ea2bec476839706712bee32285ae918324544498909122223042fa864515f62f5a711c4051c4315442594e1f83e607dc12f886d1041387620580ef0971386e05f81b11471386628a85290845385e1f18a03133d385601f8b64819303244224e13818e12aa3cbc0c50f2d2f3605b8bcc946b17e455a8a3517ad368e2fc8041156a21cc434878113ea2f5c1418da30b5e2ba417483fb070e1dc412a4e118bf220c44ec85a90d262eca707c09b0e1138361e2838e9c17351c1018e098dfe3472703c653057d381611b8d849c0715042584e01844e0cf26ffc1bb007604c26fec07110a137ee4c886c69bf30a5c15d4df78e561d040854d09872e34226fac4fd008204c2683c39712d2264419c83311a0e36f26f9c6d90d6537c610681ff0dfd05d60ba81c09757) (ReplayFast.packedGroup 6 0x1a41c7814d1c5501de14c83af04ce07d403b838f029a0c5c4ab41f584ce09a40b883af053201a471a82bf057618ec32981fb0446389c4a58915088e23c203bc26704d20ebc14c80691c6a0b840cb807705ae0b0431d84670ca605fc4a589511206038c0fa8b6c85af065c17083b9075e0a640348e3503f6088c1c5817b02ee14dc2a780b1128e0b5c4718911122623dc1918bc685af1b7c47a83971b66303203bc19705c20ee41338171075e002414c80691c6a002c03b82c103f6088c07a86f102ee053418b407784d2194c03b82d684cf09a41d7829900d21a0c11182bb04ce07e216ac5411bf5099e16a82668d070ebc14c80691c6a1a0c4a7820f11e91a0e1d7829900d238d43ae82bf0c76246436e82f90d06301c1cb890112921e8e12483231bc2379a3aec919075e01a414c8e3502e20b8434182690cda389c4a78645088d1ca671883d10c8a2522378c9511206252c43688f08d0723b447788e10cbb19145b6462f875e07ec15d83051222083c47145d39b4e2f02242c98917b6241a224c949041e23ba1e8c6dd07a62f0422488ee86a316242c685690a1624cc4a98af7124d0d261a8869706910ae609b80ad175601a414c83af0572385c1e2c2bb03f20b5419042b9875e0a64034817108c6098409b8119015a2eac03a807307a20e3c233845f028e0ae470b82ba857301ec0f382b9012e024c0fc817f047e0f144834439808213dc1fb82850ef225e44fa8d7c879b010427b828515fe04ba1e2c0b10c8a0be436e85ef02a60f143d387ab0f5a26244bc89f513221c443b187bd0d8e0a14615867f0cf20f9c2b983cd016223d449980e30a7a22840d4865d0656124439443cd8246060c0e0875d0e32010c21c84331afa24ca1e2c93316860be42f783cd0d2e1a541e28348879b2d0c17c85ef06960d4434e83c591ea038c4508383020224f4479892707ee010427b89770f020a12130c3af053201a471a894e826f0ebc14c80691c6a04dc59a83af053201a471a894f075e0a640348e3502e2046409b8261078a0f34221863b088e17bc4ab4447888e1b744ab4447872e2ccc64f8a73133e0ce425388fa888701a414c83af058207cc24243cd879a0e5c4aa894d120a1b741918c9c879b0e5c3d186d91c42240c48086d9072e19147088caa878b02b448c42d98a46183c22a4261815a05c40348299075e381c1708317029a194c1c782c10772065c0fd81f302ee05ec34180b104c2245c023890a84c30e5c19c89730f820f8c36c8958826f2eac4684119975623441d7829900d238d44a783af05320f3c08c831712ae0ebc14c806904c207e408c82b9090a04dc1e7831703f602b46d386450bde0b6457785d30886111c23685370d8e21fc41889d90b521a4c5d98958826f04dc1d78299023209840fc82b900d238d45d588d1090a253a09bc3af05320f3c08c831700d238d45d5862f05b22bba08cc29904c207e411183af015a2eac0b880691c6a381c1e281a302320f3421181370c5e2bbc33482dd19de044c1c2413785320ebc15f863b175604da1e6c119078a068c14c8069075e0afc31d82611756381c0b88e35015a174431781378de20d9c4688137121624c449686dd180d04de5d583af053209840fc81fb04460afc37888d1026e2bd453d41379222226c4908397180104661d7829904c207e41118bab00d2381c1e780ad118204646f6838482330f14445829904c207e411183af079e05c40348009001604641e6838b00f205f40e880f48233002c67781370231222e14c83af0f350f1614c83af0f360f12378c299075e0afc13081f9044607ec5d588ed11e22bd445e43c5875e002414c826103f2088c0348171001605ec0bf80f5071604d467740ad82e201a414c8009075e002c18282bb044602b41e2835f01ea1bc21e2cbab11a2222c14c8069075e38d418282bb0446381c0fd83c511ea241c44a8958878b0a6403483af001205c418282bb04460f14056800b0dda08bc1bc80f5071605da44acbcf0f4628f2445c29900d20ebc18280ad01621bc63cd817e878b02b40b8800900160a641d78069060a0aec111879b02fe03d470382bf08be0f1459586f0878b0fcc4b28302815b0ebc0048299060a2eac03482bb0446381c0fd8e3502e20afc231863b1c3e2cbc0f381a303b6074c0b981d70ace117c02b82c5078a0e3c4478895113202b41a9888a913312f4463893f11d62324495889918ee22742f780c709ae133c4a280f709b22b22463c2bb03f60afc31d88a111ea24cc462c0c70a8213cc363888510fe27344018b40912b223c4a5893111e2233c4a1889f018e323441a8891127624944798954911f2f544ab488b89b6223c49a8895118a222c64688c6912b228449980c7139200d444a493589b624fc464892b11fe226449a80c702022d1c4e5c9cb02592f5636d8946912b15046468dfb11fa1d245ea488f912a223a595c009001605fc1bc80f495eb18ec14c83af079e0d846d388c115ea0d9c6038b2b1215301e2f78299072e1b2464e887f0d3620c47164af591c6239c4728af5106e1e046648367111d2306005860f0b9e1744210866905ba33bc1b38118890b05c41d7829900d2088c15f83050d06121447a829903f638d415f89571b4e17bc32282e1043a002416c8aef0c1e10541b388c1072e1b24603887f0d3620c42d448c19216)))) (q (q (ReplayFast.packedGroup 6 0x27a215dc0590d2a1a5c15d84d90d7e146400585231266249c5b188350f42253c4cc8a8d15ba194465342bb92321b044f782b18c12253c0cb873312ad08be2a6889883ef15041c5405980b20ddc5c2405980b202b61d088de80b3047419688c706fa0e4448383a30d521aac45c8953127a02b403481f716b208bc1f683eb07120c0c3cd8058845f1aac49e86a912a62d644938069015a2344158838d029e0c1470382bb057e08bc00642b1871e0a5c0b983f3194605dc15882ad12ae02c45f48893129d07de03480ad0d761bac1f783f103ee0aec15f879b0caa08f20fbc29703ee19a42e74059801a01640a7809908ba05ea117c22f03f600ac4ab894717c620ac499479b80d20aec3cd802b02fd231e1b08b84918303bc20884b4805b12cc01684b6917b1a5427b8e12913f04bc0998183010e0c0244ec5070d261a5c6a484b301620fd451148998a0a257244ac6970b6216cc1fa81fb08822c7419848938d261a5c10785ef0c8a260c19a488b8d26191c2f78bee90db1854694486b95f216aa410c60b090e112a3d6c6971bc20a1a3d5c697017e0e5466c89d48ebb1a5c60283e88e671a5c1cb8c9c8e5309c409846f18e7e042a341c3f715b9199e1c9895a8c5f021433e45d3837e0bf41f444db816a030c384444f861a013a224c10110b5111e2f58dea88871064261443983d21c021e8c103070d0f3e32486c8879b0e744ea416182c2056c2ba40c981920ce21e2cdf10fd50e2e1fb86450952299436342658b261cca0fbc1f704c90d460148056861f081c19c42df80860b6638c87028573030c09980150671099e11b8b7a84c30bb46a241f5837e1cba0ebc54114c1066e1248348827f13d41fb813f0d6d04f61078282826f02741a7411985e627a204bc5d9146e22fa03bc75705ca0bcc393406585da081c153405f865603e41a74051841e29ac5fa402386460cc2005c5230a1a108a004c00917562344004813711ea002400582610886117c32983af053201a40b884630c762eac056811904460aec0fc83c516f60b8411f809306e602c4011890b11ee245444985ef0872242430788f305b2113c26d890d121e105c2468b4d19a22582011c0090232241c111800b16f602c41d78373053201a415d8009175602b413084430ca60f1404981f9047e0b8422f8e3502e2118c31d80231262227c0288e2508722492028c89f126223cc16c893b1286040436f854115e237ec3a4402380d2002400582610886119c1d7829904460aec5d580ad0ca60f1404b817b028e2dec0588373012601ec0fc823f05c2117c0b88463053a079c0a985ef05720eec1de88a112661c9c38f805f00462d241c383cd014e124449387ff19060b644a34023842230ac1fe803500461dfa005c009023202b45d5806905320ebc005866d00a2088c15d82c1078a119c04b817f01c60e0a028c009026e23d2005c009026e0ebc14c806911ea088c160865312ad00261d7829900d238d40b88051067e0f3c1878da11c4e199c03b813d00ca0b840cb800904462dec160835b078a0d64058863b00f623444ab800b10e621a4437871713221d8c364867905a62464499895911422a741eb84f9026b0634096400b92a635544ac4009875e0a640288069079e3684333813d00ca0b8403b83b9071e38d4187817111a2002409a8537001503d61678a9c8017065c48c8e2703ce23d41cb86cb110a25ec4e6878107d20ce4198828705020614009832701020b3c380400985320ebc00480691c6a01441e7830f1b42019446881710cce04f40cb800b03f60b041e28467012e05fc07a8367075e07ec160863b0c5e11245338d5510d226445ca86c8826b389c468895705c2065c48c88f5072e0ee409a819b02fe02c45218339030a1e7c4b9871110fe0a1c14086c90d9633f404082cf0c8a27a429e892c833721ac54b4135832e002400580f5026a068c0bf4135923223d41cb8a4307d21efc4b489f513220cc436486cb0d3604d432285ab094e24c209ac92d018e226a032c3af053201a402883cf1b4201dc1dc8667027a0c3c0b88e3505761e6c0f9822311a20d4c16f807900ca04d40bf8ba10346258c14c82bb044607ec15f863b0336242c4718893118a243a0cdc2990576088c0fd82bf0c76075c17c819b03ea15044968c0711cd07d614c82bb04460afc31d893f180e23aa0cdc6c7195e21fc1cb88310335075e49888f1113e374c4a141358012002c09a80f480cb002400586d3111e01944b180f502fd01de1d78069053201441e7830f02e238d47138667027a01dc11182bb05820d6c170863b08ce117c379891903ae2f3c6d3895483af255c4a7893312b22b846f98a0b10d2068c4fa835105aa251a03bc8d100ee24640cb89570c8a1ca4476407791a201dc1e88956827b0f0c09e41979b4e255a03bc9130ba62452028c171075e002414c80691c6a002c03b8305175a0afc15d879b0c76194c22f81fb0446199c09e83b90606075c04c817f016203d4028890711a2389c0cb88ed12920c8c19a84850f31065e47a8b470f321e7c4c4897f17b616bc49783f7124504f614c83af00d20c1415d822303e60afc22f879b02e2002400582df104205cc04c817f027a03d203bc3af053201a403b81f504ce065c1c5821d061e0b040a68d94871701dc46842d7940625f2133cbad11a107d603b83af0532) (q (ReplayFast.packedGroup 6 0x60c60b48ed808217f434b8acf14d220441c8887301ee0fcc3c0835305c22ce246bc05912b21a8c49e850b149922f611788d7117a22e246bc05912b22b84351893d11ae249c020811d1096140c34b80bf07460ccc4b4886914d22dac5e781a31975235e3028421141922f602c89590d4624f411781db117908be02c895907a61a5c36986ef12ae17e41178933018e13e446b8acf117202b40ed83ef009d08be02c89590dde255c2fc86d3160a23b445c83c3045d23b602c895915c2047434b80bf0746243c4258ace845f1a8c49e8503160a08bc2a689e3124e00b405880dd1022209c601489f8d2a1a5c44f48bd8a0627ea44fc54707462e3a3e6c7cd124a13e40638695128e1b5c4488541190623b40fd880312f2253c43f88690d8e29a435c863b124e175445e482b8f5a0a0c163889e8f9b249408e8693128e217c4998d770dae22e43e6894f041e17cc47686b9016221a44fa85ab07ea154425d47cd9aee22e436b89330d4624f4570811d0d2e166c48b892714d221cc43489cd13221f344ab860110560cc436481fb0c762c1a415c82b01591f3636b8a6910e21d944398717008217f435186a108e2307c59f8441083e1f543e6892b0186100a495cbd91b1606ac54a492580b22562491c40f0caa16ea482c2f91209247e5678869018602d44c88d071abe36f248bc4090c0a14142108451089638746ed4913897214dc0588bb4921f1a5c3028a9313ee242e0fd863b192524162fc8a30870b047402c832d0709240e44a886891f7253c547895691ef142c2108405104123be2fc86b891db1a5c10785f3163d20d641a892691d7249c31388d0906b23444a788351265238e3738a1c91c3247c49948cf8dda2462466c18d026123261648b788ddb1bb44a348c783f60aea45ec4070b75225e36f83e48d0713dc341446d80d2153c23643ed81620fb244ac697111f25a44c88d0c8d7b1af446185db11991af62fa85dd12450fb629b8d48871715e42978562857718ec2d9405980b21a5c15d88df07161af44a3888f11a2081c4d8879f07da1c444bf890706c2246417688950baa1b0464a800b0a4624f449386a70082254c6e2827e912b1a4c64c8287129e01046078926911f0d9448386a90d56254c49e861119291af61c580590d2a1af44688365120e1aa43558cc312a624f4499861119a51af61c582bb11be016434b89b107da25cc48387c106c2098448c438b8576237c02c86970da60e2c1b28377120e246435e86e912ae192417a86c9110a25ec4e683e90cce2a7c0dc81a90776084c6a646bd87160d9448386ab127a1aa44a98377123209a435e86d30576237c02c8697128e06f46e98933197e108449384fd111e2a7c1998d0d0426080c05880b5110a220c6a486ff12f620a429b889507d10e2e36982bb11be016434b88d10716081c4d8891912e60bb443f875d037a251c37483cf12ad0aee15d836506ee241c48c86a90d56254c49e8611112e1b0464a8507128e22766e98932912f0aec1b289070d52254c30880590d2e1b4c35e88970dd2255c45e894f0c8a1b2444289cd16c60ccc49980b1017e227245ec22d0caa16ca44ec9e31171225e35e86d305760d9448386a912a61844355893d06ee246413480590d2e251c37b81bd1ba624cc65f8421124e13f4356894f111e0ccc1988d0d0162030c05a8205110a220c6a486ff12f620a429b8d45112b35a41f2488f89fa06f43d08973158a1f0443f8d4507ca0d1c3c8803d02611ab611689a08577234415d8361120e0e2c1f6c6ab127a1aa44a980590d260fb464a85d50c0618244a78957041e267c322898287db1aac49e86a912a6016434a8697128e330c49985070d8227bc304894f12ae223c64e438b86c2241c355893d0d52254c46880590d2a1a5c36986bb0dda1bac44b8947193a330c4a78933151632fc4938417008213f423885fb156e22543ef863b15590aee4688059023a0cb41be89190d5a22f415d89530d4e24f464a838b12a61a9c49e8c950baa143448c80590d2e0fb44a7820f00a22274322854d12ae22e45b98a71017e06c449384d5008203dc5bf43ed92a61a9c49e8c950a1a18541f688b90a9a230620784b2917b0cfc02c89470dbe06f46e98933117a253c10787331a0e1d744ab87bf0e920b9c17b8a4f07ca2a74493818d1be922f64a38dd3126606f436f8059117a1afc30186150c36254c2128957124e1a9c17c804109fa24f44d58b6e917b1b04283851d127a1a9c4a98dc7105719443d5c40f0b611ab608e832d06fa0cfc48c88d100b21abc34b86d30d7a1aec3d586e912ae0fb417c87331172253c4158933018e2d8c3d0879f12e6266438887c110fe315c1f48d8f0d921b2c67e81a90c7614f44f485b30b621fac16781fb07ea379c50786ac90571a5c2a689e3005a02c406e8333001a25cc112887f138e16ca3d5c6d312321a5c4a386f70f5622e405f899d07d51eae6e98933037a234419686970f56253c10783310eba25cc1708009075e21fc36480690aa2230411e8b208f571a5c32885b303f6089411c8331001a25cc06e887f07e333d425b43ed9232065c3d5895687d71b7c5c4438b92660e2c4a78cad106a255c5b9892687171a5c5b1897310fe1f043cf87110f42266456280c70baa24646078615124e065c4ab804115ca22f462b82f919fa06a429e8285048e) (ReplayFast.packedGroup 6 0x261c35c47398a8236ca399c38511ea1a5e5c28c7a8aff0fdc4fa89790eb62bb2250cb9f0e710e161b3895886a7180c546410f821e296a1a2c2ed17ed0ac61118263846a00320eec8f500b3077402c8ae08383107c21e413b8a6e15d202cc1dd00b22c1445088ed03ba2c1402c88a10d4624f41af813b0a1224cc28789471232144c49385fd0dca1ccc55c413b83ba070402c88a10d4624f41a28de504c6253c2f9820f05620fd409d893307ee1f9c493413b8d4624f4582811309a615fc09d84b484c7077402c88a103820d140ea88b9160a270413186a3127a2acc49383531266032c27a889e86a71a8c49e8b050226134c2bf813b096d0d161a981dd128e07040d186a3127a01644508b05068a255c250893302760e12250c1dd12321b942788b8512090e166f684b7070a249a0e0c1c103ba016449c88a083830774351893d00b22284582891906c623440e084d90a12144c2878933124e251c2fe86e5112907060ee81c1129e2464351893d00b2228458286a50d421a5c2f9820f170a0ac419886d907ea1e7c4b9896914e61c4443f88690c7e1b2c35c8537094224cc25a8ded01b203a40728927001a22e421a81e70a7e1eb414187eb05ce302a1a9c1dd00b22284582894711da077448c86e5129e016445086970be6083c5c282b106620fd44b9896910fe21a41a983eb0d962ae449988b90a6e367c49341c183ba07044ab891900b22284351893d160a18041b188d1068a251c54785fd170a1b6440a889d126520560ee84f5102a1ae21a2c60103ba246434a8697170a0d1449984f106a61504442887f1702273440188df06623414254434583ba1b941a28815124e243e2fe8ab88383077448c86a3127a016445086e30382136428485130a1e24cc49389470bee225639986b8838307041dc81dd00b2228458288ed03ba246437186970bf22e146c687bf0f8225a44c889d906661b2c35c84a3112a24ca476c36311a107060ee89190dc6016445086a3127a2c141b188d10bf2070426c85090a1e1ae449989470e6721a44c8835392322e1469f41c183ba246437181c10e66253a0e0c1dd0bf22c1402c88a10d4624f448c86e30d2e244c5c2890f124e07040fd820711be0d4c49984f50d722b3c43480bb132217266f888ec86a7044c6bd89230b920d4a48bc4131505244e0ee85f912320be4371805911421a8c49e8b0502261a8434b8b85121e249c27d8a6908e22b3c482887310e221bc05881ad037e25ec3b28763028a363c66d803305a62a5421f490f83ba1a8c49e80590fce2282419c8330d91240e034846102fd08ce20982390b7107761198958839707740e5807891ef11bc22042338466016402ec3791141006e00d805c81c3038462248ed8d9614f428a48d787760bac1f14893836e277c1f5475d9be2359a28accfd0fd507061cb82f900b21a5c19887ad0eba1e7c4b9803f0e221f0443f82811b1e33f416781850e5627a43af8d7303810d1634b895d0812244a158c6930d2e29b2119c23312b20164450837b1732246446883450c060ac21a2c90711a22e6448c8515172e32546948b850da6255c399894f1516249c2fd834503f62aec5f443458da61a5c6f18023068a25cc3e08d8e8a2b234428a89470c0618244a789570dce1cca28ac907128e234402c88a1172e145434b86c10da6235c5c288ed110a27344cf80231362253c0fd889311bd23b61f586cb117214dc2a08d9b1265235e02c88a1172e145437b86c0918f0d944ac42338466256245ec3e316e209fa449c65117d108ce02c81db86ce228202cc92500b2076c1ae8b0480b3016442f8059046620aa3f6c4f90fd9097636e895484672e1402c86950d2e256448c86d9046624cc06384f916c62b3c3d089730baa266443f8add0d920fd431d85a115a508ce02c89590d4624f40ed825d046604742818dd1124e212c449889d8a9622f2449c90314dd217e570895890572c144ac482183222a7240ac6970f9b21cc43489cd13220cc446386c88e1b02a425c460d930216b21c2c5371029023e0bc817d032a023c0f2423383b601644ac8b0506ba251c02c8959023a217c119894f12321a8c49e81db15c22c1412e83971492255c3068385140e249a1c2c919072e08cc4a7805912b21b9434b8a6f0be2247a19ac5051c4508ce48c889d00b2256457081db160a097430385cf123206f43728697170a08cc1a983b905ba0f9433487bf1ada1ab44b48991018602d446f8e0b066108ce02c89590d4624f45708b0503b6181c08a8233045f103c2db41db91a208bc3e6838507a6016408e869712b22b844a786a3041e17cc49e870d03b6153429b88b9017e0e8c449833512ae1e843cf870f11ee2b14388864b124e212c020882a8e1b01644ac86a3127a08bc4a785f3041e2b843e68933106a031c27c850b0842224c386895707ea20820edc05912b21a8c49e850311ae23b405880bf096a22e422d81db0b1923b602c89590d4624f4281820f15c2047434b8893066a255c3d08cbb11ee2b140d1892710962b8a46bc05912b21a8c49e8503041e1a9436986ef12ae191444980b1016a12d46d18405124d22f628188c0845f1f342b5838507a6016434b8959160a08bc45e8933018e13e4023889f1172076c1e188d7124e17f402088ed179e328c05688df16c62dac10387a10f5a2b1417182ef025e))) (q (q (ReplayFast.packedGroup 6 0x1a5c0cc88f50272251c4828a3d109d206e4c089fe827303ac1ce839b1172237c6588009046a00340a780af0272281c6d441998d2e24640528907170a06622b8c3af11bd094e205800c8333125c4a3857114a2253c44785370a8a14ec45c80e5149a22e446883230dbe047435a8ad710ce21cc434887113122a844bd89cd132220a46638023135a36040fd8217040a0b1c46f8d170eae03441dd82e10f22218c3b8881b0136028404e819912ae0d3c0048563047e094c00684c9009210641468625124d223e528894f0ae2251c48284d9109e13ec49386df0646297446f8ce511a2223c434896f12a62eac53f8a32911f0c8c4474a5d935a192c6eb4a518ae2234419189470dbe294456b8905016214dc3014a51928e245e26c84fb145a249a163c01d103e02741634571928e1b7c48b8571129e083c2f98e20922f125c4a3811d0a6e151445c80e5122e293626c84b6922f14ec2a283230dbe1ad456b898110ce21cc434897b139a09ac4c88cc700460eec0ff820d13d2034405089af0c661b222b8c9470ae2237c36f890509b213ec4938917081212e406c8db3001a21a41128df30baa16da482c6df0af915c619186df040e2874710897312d217542fe85f30f8221fc4348927129e24d44e784090b6215c45ba469792320294483894712661a5c482839118f5241636f8a5110d225e443384f10a82293446f890518f527fe17389e8920b23d41b788d1023a0e7445c80e300120cf45848235129e00342f9809b01aa241449e848d14ba27fc00f80cf0e7a00142c989ae949b0e6c63d4a4983f62dea521ccc7020a156c69b87bc903309246f3443994862ee2163c3e307ca206404382c7087125264bd89cd07d203244a44a438faa1072520c21d04b20a3251ec509130528de2ec8b18920b1a7419484ab09520ff44824a2383f6008a4efc0bb13bd28761c989b0941b01a40bb4a0b89c617a420c8d52940f118425c49fb836e0e741f249f78bde082c3238c4d182616ba4f1c4230389277e2488b8e939309242f385c51372105c67443cb84920f2a4e3c2231481252e1ca80cb05af0b5c1f240439856010a070c2350679012e02580e081ab03544a5499d819625f20fac1ad03e9180e20784ba84d70e5c13541c58c0607124a5c11114b52416002873d019d1cce1768cf085b717442e681f305b515b60448174838b325c2e881f315110666043894a814b0d8c1ac80a4822725b44a740f58756237a052c8f506ce234448c899d01ea256405281131172066401981c501ca251c3728a771af6249c20b84fb0bfa2ae44388765087a0fd45ae4113928e1b940db83950226213c35a8a5510e621c44bd89cd10520f9406485451ad1044e0db86e5022629dc49384d309f617f455c855510e220a44d94199933a03d40cc81c483a30c94193801f0f95071607a899d1232251c4ac86e5109e1ad4434899101ca256448c89470dca2e141f8419981ca044c0a284d3038a159a052c9591232251c37288d1133a03d44a98d5510e621c44bd89cd10520664427893d014a00cc0e889270e6624120e8c91912b2251c3728d5510e220a43b28873139a25ec4338aa10bce106470a843d087e271c45c81b7072a0fa41f280c905ce35a4381856d03a1271e1fa8947123225643728d5510d2267407a80e5096a2e1429b8db2814b24644ac89470dca254c6aa8871105221cc4e6897b014a10a44e38905917206dc1ca83e9120a03244c082e70fee1c0c2ad8c10938f0294399c9591232251c37289531aaa21cc4e6886913ea179c4ce849701ea04740a98b850e66253c1078a25162e0ce4192832719e51cce0728dd8833323444a386e512a6355443989cd12f6044c2698199117206dc1ca83e901920bdc17387030302159a0ccc0e50331029648c8959128e1b944a98d5510e21d9443989cd12f6219c55085e7133a249c21284fb1af624f420c8e15014a22e40db839507d20f9406482e70e06156c0e8c18d0995029619f89591232251c3728d5510ce2a844ce849701ea04740a980e5170a1ccc26184c90ab603dc05281450e8207140e8872b058a01e24cec93306ce267221bcb85086d2706004895511bd26764ce89a186b223d24cec9470d2e2562070c40d047203824c1c0eb196d260617b81bf14a9247e0a6891e819303241938d6292ef15146d949658b1e177464c495b8812185c225495587260c3a0ccc1130331254630b89f68333135421284d3097211142b381990289252e045857692930bdc381493587262052497c3870ee20942495cd6d07c524963288317058520e64b489791071247e0e28176922702040ba40658726019207ac35901e923b62f986b081af035c073800c913f0e746b98d47102a1fc40d381b50e5d22760db839d1b2122561ce8b88902b0bb41f440f586c603d448c47338d6a21cc4e6869d092a2b5c198820d03fe034207ac0f5128d05c60d381b50e0503266f880c8820f0c9c05c8ad681eb23d41c280f50a3e2e1463d8932814b33e408380a515ad03d61c2833f01ea23d437284d9170e1ad4439887112f620a44688927117217f40db89b30a8a2c341f281911b820b9c54e40c981920cc20a0c2010dfd03d647a873311a20e1437284d90d6a21cc4bd833f124e24cc5c285fd0aa2050446f82ed040e2c041f18d71035a06fc07a414181ca05c40a08de88f5b) (ReplayFast.packedGroup 6 0xc1c03583bd031a1e4c17f8a3114a723442f9870685ff02c43c984f9018a02dc0588c5311a21c1c2f982ff0d711e4e6298acf04520cf217fc87310d21c5c09882ff132229dc4fa8db30162314c25388d104ee09f412b870791be2c244a742ff932227d4058870714ee0bfc3c98645094e1b32383cc530e0e2b3a3c9cc630c8a17ac2d342ff84d2314c17f879311be1c1c6c087568e0f2c241ab8900860f0c1c38386a515391c1e18384f90d5e0f4c08e8a55153a0cfc383873584d20e0a383c4f90d6a21a44c88a77111e1ad4434899110c50c1e27c80b7060e234401d82f714aa295c5b786a30782042c38387b6860f02c418386a515122b3a183c4f914aa1ad417082fd010621cc4348717132204c453b807b14a626440588c5307721b24365863b0c66127439a8341060e2b3e1ab88d494a7031405b87570fe21ec438483c1065236cc4c8849d0d9231746318734914f2b3c551430784520b0c15e8357060e0a5c52988a684af318c2d541f984ae07e2622cc1f18c616ac69585a6860f0c1c1c74c3f81b62a5a576c0db14b50c1e159833c856f0adc1838aec987b30cc0668213067130ce37f884504062a7a60fc53d18b1306e256869d15ad304e6708866981b1a6c2d64c0b84520e0a118c4090c3e08c42db4c078a3a186c0134c05841e0ce2601cdad0aed009e20484510896025402b8027142904ee2aa813a95f30dc457c46118c221b02459c8ad114e37544594bf7817e2c6a5fac53b17c52fb627b8ae513022fae05b870897c7190c3f848b78a7a123c5b042b191ba22dc53282b0937b0eb44de447f8e261fcc23f42b196f6153c0348dbf05612f1e1cb8bc697bb16542df4bd5845a26925dac10113122a845da4bc79a1237c405a855285af06c405f839505ad2eb65d684b6978303bc0bf4bb59a5a2cc2016c02d1b512eb60168dcc9743141c68c44938a5e124c2614b978906194c61e4b958736192c63a4b898dd20d6c5cc8b970a1a21f2501c2f70369214e017800c8eeb280c06441dd8a4e077405241898eea214a051c189014637da5c3c8dd14ca2a261148b7a91ff2a2447f4115822a296a5c0c56d0cfd2dfe065839512f90cbe2478534858f0cbc1634b6d85ca2db24efc3a113bd27de17889f693931aa44e4413f8be204fa5bac6451c212dc61d08a2e91271b7c44943cb8d520f2a3f4c6130fd1111e371844696db0e6c08c4949872a252244fc6d9113d2aa62fa8aa88d8b13c43624b5d872e32b2521c6ab14852d3629d8d1294171a9c505410780b2041a1a2c3930689227636f889c91270e744494b41872a386a59fc0091bd12c5e02c8b1695af016456b49fb8dbe27ea1e5c5dd07951fa628987e888931aac22445d38dce174a04bc6a1012d1d862f48760967301645ee4b358dba363a42dc05910b5137635384dc965303740874a718d4e2ca2487c6e5121d271e1d589c687d70e741f546ad8c021ab240fc059103d002e0058a70966702ec597c32706652cae2fc8284836b06d41f44b2199660d3258fcc1b183227a258ec4f90d6922d64e188b49633105c6284a6f835229ba586c32316c521ae2c782ed041621ac555487793c614344f74141835206e469c8d2705ce21dc0a08aee90ef34e43938877050522f602084f7018e2a8c60087a10f3e25cc1ed8ac50e221f0445e4aff83f6269257cc52314e234ba556c23516f52a2645388d500122a2411a833b15592bd66ea89008e9f06c4060874f13852bc65a185c295df06a46244abb9b1a280c5514ab7988230fa46cc8b500122aea458c8b111b200246db8ab695db258c0bd4ae180820a12569c47b0cf52b3e0108844917b2fb445e4abb974e2ada55cc5e908350c8614b8320956f2dec11a8aad801a153c54bc0691b7d2a264538c8719162dea3a7c74f0259259e4c88cfd12cd2a0e1ce89d51327264c4e14a7f9322270e1ce89c294f713d435844dd891a13742214a778a7a1b2a299c48d09be12aa0a5c5330922052a537c1b90e4d29b611385b2811f053c04780ae8a231444310845494d71e9c3a487298e520d22533c63f0b51299646e8a07116d297645888d9001236ba4c0c0c51301249611c892494a301042fe8286947b362c23e48778eee1de44c4879710ed28ce5dc8beb025d228e45188bb140f00245d348779966312a2bfc5f50afd14e61768876878b13cc0638539179a0f124ffc4f3096215e40998085086611f402287fd8e361ff208ccd470231277e4c88d4712cd260601a813292df12444d7496792d236cc199853d1865223e4b382fe84d70c9c4ef4199908a0cc2052c19912b2213c0528907033225641358b85111e22144e6897d0162148465b488f970a251c4b78545111e22e24b7cd3d123101de6638076911f06644ac826b0a4203946858919170a34f44a3426b83322564135884f86e623d2135c933128e150448c86df170a2654135481b8c3616ca135c933128e02944838919170a06644ac881b110a2734011897d017609aa40dc9471a7e24623aec2f713fd09ae34b86df198e34543ae826a8d2f0dec468407780ee345a0ccc94712321b7c05289070d2e066447a80eb0272213c29b85450a7622e452686b510e621a4447897b1322253c6638d811a2e206c1b788d0911f0eb409c80eb06de234444789059612237a447c869132221cc4bd86df1a8e0bb468b484f9232)) (q (ReplayFast.packedGroup 6 0x26441e781eb07d21efc39c834102d207ac1f487bf132229dc0a583470803241c1ad8958868f0fa427087bd15420eec1de87bb0202157c5b7881d00761caa1a0c1eb07d21efc39c81eb07d21efc4c8814b00361b2449e894712ae2564325832f90da253a183c3bd0f7609e6314855e83db1a4c0f6834e83d7006c176816985fe052e00d814b00da0b2416683bb02320fa43e0874b09f2260458087bf13221b243258d4714ee1e245f187eb0e461f3c02d8401054a29640fe8bea829713e400d814b07d2295c52a8a310f7e17544c886c91a7e19243258119160223ec4a3414b80360bb4030811991a20d5c483406189f21a941de86b510d2264453b81188037018453f87bf00360b241f4401b80c2151c0608a7f0f7e0fa400d8279110a1d640b18169031601f454e401b877a01842a380c103d60bdc39587531386221443f87591006058c0b4814b003612ba0f5c06103d60bfe468827b86e2256213cc9c300c107ae0f582c904af264c1f441eb89f21d3c0c6854703d607c44ca83e883e3151c06083c10f6a36cc3a4813301061caa0f5c4f90a8e202a035c2ff11a1018603082c907760fa43df806b132236640f5406b87d21efc4c884f9146222e436485d50c7601ac05880ed14b20fd42d085b114b901ae629879314a50186035825700c105261ad890680c301ac0f884f303d601ac0f882ff11a2018413c8a65060e1274030806b03e209e4532830709e6138417f88d111be0cbc13d8341011a21e4442887f110625ec0a483e884f7185413d4341916224fa0a4c8310e2e262417084f311be0cbc0a4812b04ee09c413e8d31069e1a4c2d4863b138e2e24457432f91b2250a046ca7701190c1e27084f305fe234462b803b05ee1f043a5877b02560d0c142827f0baa07ec13d85ef157a253a13dc93d128e34a44ab427980d60bfc468806118a609ec24e806b03e213cc629806105fe234413d833f0e0e11e443c888510fe220c4c4897b0e2e0fa40a4812b04e234c41a7894710562e244ab414989c213cc395881d0ac21d4c092834706860d0407c8d21029209e4183853d065d0c1e41889e90c7e164434f84990b5909ee62b803b05ee1f043a5877b060e04aa0f8c06b05fe2344030849b03e22a72132c5550f7507c6030806b05fe2344251849b18a601c439787850fb611f40f88879110a21fc4c6897b0e2e20c41f4812d026626045728347068604041a0827d1692106c46f81e704ca36dc13d8599116e27a213dc1e70b862e346ad895683e301ac629806105fe2344251849b0e56207438987f3094a11f4532872f0fb629dc2af84ad07d21ef43e08aa1131a1d2c3dd812d0266260457288df068e0d0c1a08b49083627a40f38d8103e216646db86c903f609ec31d8be90b862e32256c72b103a29dc2af8a650e5e1f6c17f88d105c212b40968747154226343dd88df13d23604364863b138e36dc11b8be9171a09243548534895b0b8453b8a650e5e1f6c17f88d1068e0d0c080834111be12b43a3898d13d214d66c086c90c7618cc31889c71b6e08dc5f48b8d0b8e2ae42e044ad820229dc39787db02662604572827708362d244f481f183ce36042cc8db70d9208dc31d86310c6a2fa40f88b8d1082171a252c49b0a8235043a4882515ca3082251c49b093b0be41f487bf132229dc3b9447d893601c43c2847910f2221443f897b0e2e20c4096813313020d0c1a08b490e0e0fa4132c27704fa0994574863f052501ae0308c5309f201ac0c6812d15921d245628979132221c435a88b90d2a1b2425685a111be281c383406b89f20184035849b08fa2a7224dcc2f1586315a23ec06b04d21abc1e9811d05630cfc1c1406b80c201ac1e087b30f6a1ee43f182b10e56228c27c847d14aa0fa452c8a310d421efc3e088b713221d2c36481330fe2168401e8cfd0bfd11f627c82e1010604cc3a4899111721b2406d8acf0c7630b41ab8c8a85631e4c468406b89f21a9452b86b510e621a438b8991026629dc0418863111d0186035806104af0ef40c881eb09e615044ee41eb83d60ac44a241eb86b623fa030c06b00c22a740f584f309c2128c24d84a50d9621fc441883101620bfc46880b718a61c1c39587271a4620743a985930ac2052429a87271a4627a4100863f0b5907ae030806b05fe234405b8c530cde21e4442887f110625ec41883e90e561d4c0a487170e261fcc395881d0e4e2a044148781018a02dc12b8d391966348c24e85791a6611f40208131068e04042b1848f18fa217421881ea893b1c5c3938d23018a32cc05b8d3900e21e14395881d0162127434986950d560d1c38385610262080429a827d14ce27a224ec0b10e0e164c10081f1052618fc6d242578e4e031405b80b10a7a129c24e870718c632cc4d78347026209dc13e82568cdf01846298a770cdd1dce67e89e888f329dc23c466f816211e6383808d9b0227a2030c06b05fe234462b87bf1322018425186ca80c301ac05882ff11a2315c3e0877b0f7e26443de8aa10f860bdc01d80c5016e314c5b7830707821ecc3d887b50f6e1cfc3b9871f0fde1fe40858db30a822e1c03086a70d92023455b866f08f217d44a688dd06b623524a6cb09129a0d6c4804b878fde29dc2a080610abe33b404687050dfe33f4620842d08f10c1e1a1827f03f60cf217fc371170d01ae0588c5309f2) (ReplayFast.packedGroup 6 0xb8418b8d270aca33a2251c7bf13222c8a24ec9d70d6d126e3a48979093303046cb448189122b5223ec1b100321b6423e447f80320f944c38b1c88fb264c1f2446d8d562ed21efc4190bd2010427b856b035211b44bc8479048e0a143bb877f15421d941ef44798d4e106424684f708ae1cbc3ee882315421374264855f023e3062236c5e90ef21f7c142824708af11fc21f443194ee163c2ca8c5d0d91097636c825c882b153c61f43df83461234353841909ba132421f8555023e11bc52f85370b110f6636e8d8c86831d3421e431b85f217e43d683e2860f00646f742c58a9e30e2153c97b13220f8c147ca7716d9098e3138b5084af302c19e41f18dc606e417e8a5480c3123c255401b8bde082c1404019803623d46e98947018e0f4c5c2805907b20cfc18d893d091a1384131830712ae065c12b806116c236c445b82c505a60b2416685371172258c14781f10fd6006415388df16461b2400483af00d2253c31d83de86370f6419f801b11ea0f4c1a389591ba6251c5c2840112ae065c1a084f7124e0d9424088d116ba0c6c541894f11be22e432a840708d90d061e9801b11ea2e146e98947068e25641ec8401032e255c19f80c71a060d9429b854711a222e45ae831b0682253c46f81a30caa00241d7806907bf05ec1c6814f162208e400643d9803623d41a38959120e10541ec893c80330b24270848d00310c1e20a890709c2123400d88f507a60d1c4ac8dd3128e031c5c2849706ca234418383df085a253c41a8c05041e148c24386210f422c6c4cc803317622b72216c6e9018e303c30a892715ca30043a481fb040e29143ce88de860f006c47a80c71ba6251c1e9834712b21054483836511a2016424684e104c62e1424b8d03093614dc2a38a9d11720b1416482cd12c60c1c64888df124e20d457f88bc882b006c47a805907a6031c24684e104c6374c5c283bb06462c340808b8f0f321e8429e8aa1158a1eec096855f03722182200c50d018e125c08e886d0dd2253c1b288d1106a30142438d2f0c4210843cf8af312a50f6600d88f51ba6251c1e98b85023a241c1dd83bd161a25cc03f895707b20f76134837c87b31ba4468862319290d1e6e98947018e0f4c5c2805909f21b642c186b50a6e151c4398869117227344bc8aa3183600841fa896713be255c5cb88de80ff21fc03f4307872e340c2a3853d018e126c103830717c62a8c39187a10f3e26643c68bfb054901fe36e807e86830be436e839707d228e4197c7bf041a259a18dc6dd072e1924183c0c7068a0c1c0d481b919c50c1e10380650f162a8a030c39704ae2a7200cc649003233f403042638322098a03fca77072e1f0443f807e826b061409a42ff939a2f1a154ca7712e90a9e063888510fe27344018b63114e283a147ccfd0c7a21e44428639139a1a6c5b141f18dba031c0f84263830a063466742578dba031c0dc82fd03e30c6c1f489670f7d07b60638b0d09c204044e541eb8f322a843dd414b910a21fc4bd871713b20fa4098827d0d7104662ee89650416377c41b40ed81062d6a053c6d91a8e2db462a89e880ff33f44f4886318a9006e1e9811d00361b6436f82ff128e065c4ac8af9124e13dc053801b0dba1b7c36c82ff023a25644a383d3032e2be4493804109ee09a41ee83df07b21b4c24b83ad0a9e100419f83bb077a03b44a785f507ee317c3f2844108fe01fc08c88df01c210545cb411984161d0a076c86d13c61a1a053c8b90182151c647874912f2297c258893d07ee0cba00dc49707a6047400d839107aa0f5c1ce839b014e15ac27988df1172002403480e1001a036c0a78c8715da2c24047817703f603dc4a7845d08c206540f2809100d608a435788d1070617cc66581150d72249c49e852b10ce12343518b19089901ae07b811d00d62564200833f0236332c49388f30a22254c32e895681c303b407040ab8d4a1ad2053c01b07360e741c883b90156251c46f88b912c6002414b838f02d6053c131833c8037006c0d181b1037a02ac05384f900360f6c0de81b90352251c0f58a9d120e0b3c0a5887310d21e044c881190d9219243258957129e25b449385fd15c107ae1dd86a50e4e1ad4434899114ee351c3ab416981da08ec19e414b8d6a1ae42ea835711a217e453485f311f5029e00d81bd0362068c05380ab98a6251c46f88b90012153c0348b3f02f602ac61440a788020bfc00d83db037a06e40d481b103460ee41dd80a702d229dc397814797c61b22053c7130e061c9c38e89471172256449e83ad0a1a153c0a589570c921b2443c888510fe1e3c3c0883103d60a3c1c78147014e313c4fb85e30bf6253c4a98a8b124d052e3748cb880c30b3416987f114f21c1439187f3103a07ac2af87870f122a8442a84c30cf619e4216814a80330b3416984e1091a192443c888510fe2204550878f10061d8c15482a70cf619e400c805b0e3a1c7c3e487f500c2052c63e8a0f085a157c08f84c483d70aa4153801900b505a61dd81bd037206a443c8aa10f761cac40e855f08ae1aac08084e1091a0eec0de81b910f2221443f898915421c5c40187bb060e2c7c537853d018a348c65981ed10b9052e03682d315a5018603682d30cf619e4218847a8037052c12b814b00360b240b484f900c21d3c0c681f082d3006c17682fe8297006c0f583e90f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x5d206dc36501b514ae32d8bdc8a231b746b983e307ca069c43144dd8bd619144b844c5875e05cc14b8e0c895f06dc1cc83e8895b17ac57d44a58bb2291a251c4f31a8511fe0208b1a88fb1b8456b447981823332237c93308bb002c45044578a3a2b9a029c50100a5105632286d5082910b62838422882b01642f58970880317bc41889d911161aca00dc2f100350fb66a38d1c87d7037c5bd43e78a8a1b5c4a043c18be2140458b419f80b213fc55289ce82971b944388829037a13fc2ba819110e61c5c39587b5103a1c0c39d87190fae1c9c2bc88691322219c5508989014e002c2b186a30d960e5c1e08101025a04c40098cb301a60d3c24a8961085e10741248044814f1b941ce854514c2029c14e839d09fe0f7c6a282c90a8a06f437286b907d622744418191105215e40458675111e1c4c5348dac814f0e7427f83df1a8a0b240a582f3014e273c35288211139029e1ce84ff07be35140a586e5059221a44388991105235cc67d8191014d052e1ce83df1a8a0b242a286e514c235dc469839d09fe0f7c6a28545037a1b944e786b91ad61a941f588d5110a220c38b882906ae15e445d808b04fa052c0cf80b302650f7e3df899107d50d1e1248d7083bf1b6439941cb93a62a4a052c1df039602921a0c6a3083217942e1432f841e0a1a18fc18511990c6e6fe8660860f0ef462140af815e084c68442ff87760b9467842c587360f3a15bc6a507361b640de84ff14ae273c179887310d225ec4c88791056b06f444b426380ce104401840db8a0e098c30880da854f272c4be428f8c4a08b42048b7684f70fec01b8340845325a40f2c0bf12f906562078a868283293c08dc50710fa036e2128ba0815f211419980b5186502464b4899112fa0fb4366408f8406008a00cc3e51316207a005c00b07a60064046cb8511e901ae10b8d5e8033002c00c839d1171006603584f900160e4400c86d90736237c004808d067e023c4a381bd0a822e9c133894f06ae23442f986b910e621a4438897b0e2e25e44fa87971052335460e8bcd1a6a0b9c048863f1a2208a40cf81308123150436c8dfa811b002c1cd88df00d61b6427c86af07220064483882b0156219c439898912f61c5c0478947037a02344c0827b06520502046c06b09f21b6448380ab023a0f4c00583910736237c04780090d5e054c0468256811f002420a80e1001901ae4ac815300160e4400c83d3023a0e6c1b888df11a20024070800d01b6321c0a78415011e0d6c13381fb128e283429b8907129e06f427980af032a118422e81e502360244147895705f201aa147c0f709e62564288806b124e15fc535427b983a0f9c1738b490e5108a617384f90a822f3400c81bd134e34d40208c730fee1fd43f986ff0e262ba42ac863f0ead067e6378df68283006458e886710e626244bd8c1d18950236438882910e61c5c4bd8869003202c445781bd07ce15042bc8979096237ec09980170ce627fa03fc63b1bf501ce02c84f90be20fdc35b8a4510d1002e00584f900321b6403988d1011a253c03f88f500b2031c49586b508fe0b9c43982ff15dd023600586d909f200642f986b910e621a44bd899107ca0f8c62b81a905ce023203fc1410852006400584f90db201cc468831b12ae0c1c4a38617151e01fc0a4c9a311bd050600c800b09f21b6403988d10636255c23e88b9124e29a4439886912f626441f283e318ae1ccc0d482e105ce237c04683b7129e194411b8aca80e7002c039834711e901ce1ab807280ff002c36c84f900321ad423f887310d206a41534073801611f445c86d909f21abc00c8907105602ac23f887310d206a41d6897b13220f8c14788df045200240708c870019002e0058957003201cc4a386e7132d01ce005807311ea067c00c807f127a01cc47a8449118e241a039c00b12ae09ec468807f127a256400c83d3032e0f643de87bf0f8226443a5877b14ee33f43ab87f102921f544c484e10032040423680730336107203fc00b028223d403f819f91a2031c4ab801907a6065c1ec832f157501fe0a088c711ea002c4838b0d12e61f0400c885b01fa255c1e9807f032e235a0a0c95906b612f4005895712b2006448381410da60dc446883d90f7a1efc3e08989131a26443a5877b19fa29dc3ab87f10faa01cc493841b033e2a2c591894e833f241c4a98b990bc60924578407385f217ec0208c4100e60a120a0c959192a17541b888d1120e002c4ac8141124e303c4a7895700320f4c0cb84a307b105064ab82f900320f4c020819707b21efc3e089910e961dec67e8a77050a31043ab87f100e709145378bec80172564237814106b623d4200893d0dd219b424b83d306ca2dcc4688927106a10b40d181b111720f7c4a9800b00e615a4162400b8dd20b1430a800b0b9a199403c86e913c215ec0cf864f17d22ffc18f82b5056d0f7e0dc81a9008213842b585e908320f7c1738457190a11e20a0c46f0032241c0a088f5089224f424b886d0dd2337c6948623106905060a0846f860e251a0a0c90700322dcc3748b890016249c1b884f711a20104237893d091a04046ea89530c1221dc4a783f70bea2bf405b80c5028237143d2446f96e6249c02084f700161ba400c850d1a5221b443e85d5129e254c1fb8aa9049221ac3f288371082237c2208af7079611bc31d86590d1a) (q (ReplayFast.packedGroup 6 0x27e650c8609172223444ab85c9129d1fd65b5813316360c9c3a4806b0fe927de2bc8575011634424f7c0091759278e5c285c88ff31fe462e49df9aee22820e8cd610662074419c49dd8c021eaa4ebc31f0e01274e5ba8ba2939703cc556402990661e943f980290975172632285ef041e17fa2a9c39712d2264459985c9004506662a98df1019a06621c6c3a7038e05cc5938df8855b0ab4182424392f212ac34c8061096226442b083f7071a1d5c12187d5188d0cde5a98336934f0a6423549a38a8e298a163c32300b21acc710885b10ce21cc4c4897b058e0d3241ac3970046081400e8d81106a265e15480d0932b20b44b8499393220e94504498b989e0a1401d87028abf0ffc2af847a8d1b1b5434649878bd61b544b849678742192c10a85d90bfd258e3bc89f512c92586169866090730e8402c883892a7032c2a38b8e929b08fc2e842c58dba0b124a2c0590daa27e212fc39d0c8a097c4ea41cb8396037c6ec40e7846a039a32ec4210cb9250e2fe8ab49283280435b493f826604bc0d78b4891b3147c4ae486b8dc62cea2d6c2f10b590b1e43582c6903314a446c477d840e0e4c5e1877d10311dd649f888519fa35cc0da87750fd524fe1ca89cd129203240b840fb81f604ba32bc03d16c90b7e550898d18c90a7e12489cd0f022c34244839118690a6e124832300b20d3c5ed818d155604f4164808305bd098e124858f064601640638b39144e2fe45e5810101fa1e643cf841b131a1c443ed8d65027a00ec39741f9853607e2017c283053e0a12014c0ef082600bc01482630cad24ae2748ad8827f082c09f48ff972216da47dc4f90d6d23ce20d8c24861f0e7c187478b8f021c5c61b80410f1604ba1c6c9790f2e01845e6897482df0ebc0a6816f164e0e343cd441188222ff22dec6d90d6915fe36c839715ad0cde387833683ef150436d85ed07ee19140fb86990afd0b762de82dc812716f404948e395be254a0e5c1cb12a522ce2de88b28c2318444a9487d90fa254a46ecdc312a52366589895291ab372c4a948d39482254a16dc2db12a523364f1895286a70d4c4a941c5838a254a35ec5bd0d791ab6356895290bf16f442f47e98fd2254a464cbab12a523166ad8952917b2a344a9482f905e254a45dcb0712a522de66b89529163325c4a948af9912254a453cc0912a5228e5f48952913b2d644a948979516254a37ec6fd12a52236542895291172afc4a948839526254a43ccab312a521de4f7895284b7096c4a945cb8b96254a12cc25912a5108621089528ccb19944a9462b8b7a18aa303c60712a5184e30989528c1f183c4a946058c0a254a305c60b12a5173e2e789528ba317444a945cd8b9a254a213c5bd084d10962de84248c0318044a946098c12254a316c5bd0c5907de27786db03ed18a63148b3490db081c2f38d8880c314f4030486b83060f92430cd7101060a0a2c0c0410b012176191885b80b228fa0c4c1890cc520e635a8ad710e621a406680bb139a264440148378c961c3c5a989b0906b1b646c08d7312fa35e40114515819235cc28a466b8a8e137c44642dd85ba19aa419c069164e05343c948318746151c41c482d817e18fc36c80590d260ccc19c8325042e168c4ba8df30a7e298204cc09900f110fe040843e9047191446246f78ad61bda175ca6312f9045e17583db11c6045c29d819113d1208617c81b69017033460d80210671200e619867a8ff301ac3f5416b82d61312368c3a10c921b423fac9911b790f062f88a1707811fce0b984c5052e05b415f45098a1212da3f7c0c3016a34e23f2c4fd00822fda3f1c333064a0ce43728059037a04b409983e514aa063404180151191039e073833c8fbb0bfc44f425d90d22644439897b0cda0e7412e468d87361a323e4c53b0d8d1ee63248ad08f6f0bc440b47b581fa069409645338d561b542768c8087bf151c29940a7814e0f7c4fd47b38be61d3c5dd41b7836e0e541f447ad89fe273c4c382b48f4b019c5e0479d8c8a17fa3c9c3af098a05ea3c5caaf158d1e2630d8a148f0f1b2c5fa86c88eff1e044bd83e305020a1c0c282cf12251d4e36c89c28e9f2644517474d80d634223a3c6450bda169a3a1c2a105462942399c97913ea1e5c5e687328e7306ec01d857901160a1a399c3f718891ca654a82491bed1c7e2a884051b3d196e2fe86a3049210645058341174a17142ad859516860b4c32d471d880a12e2383cdcf0aa2180a34fc5f90daa01641d0868c8d2702d459742a996660aa2346c64912e11a1e0048b55167d19ee6a38a770fd519d60fe820912e919be17482fb0e55197608884d48af7151436d857a8cb738544f4414394e220b40a14639869e0d2c0c681088c6b037c65b428b8516112a12ec25d0a23235c0da83bd0a2106d667e8d7313d2218c0da462993162f6a313c00b023a24cc49e895901b623422ffcc930d3620ca2e3c2fb050916b610382808b5300f40dd81308b4302fc66645998bd229c45c982828b27185c50a449b820212344338aa109921eec439871713120d3c5988241049209140c88be7083a00ec69287d4818b031458544898bd22b82049c09300ea12246dc447f840e11fa23cc49b08f116464cd89ac8aff2bac363457b8c920e9436645618c7e1b1a2afc7cf0fed15660c289128a6b081c191824917922a7a17ec2fd05d6) (ReplayFast.packedGroup 6 0x24641b88a7906e22a2446f895914d224cc483836f114209a415b84471507153445c4447888e256253cc36f11422564534893301e222e4053854a888f1b64483836f114225644158a69126609a415b8a790f8227642de8df3109613b4118894f088e17645334a7984d2241c1b788a112b20adc1cc81b1105629a449983e9060e0bfc17a82f314f221fc4ec85bd1be6212c2768a67046217644a74a799a8e35cc4f44a6986de22840058369123129965e7895894bb18942438454946b1b6448c4a0f8a8e24ca18dc2d1063527b61f388b8934b269446f47478042007c19c45b58bee19142da874693d70eb45d449a1966630f2401c0d500191a1e00588a10db20f4c02c86b510e621a44e6897913222e14599880b128614dc2a388b903aa1a1c0588803130f2cfc46f468780b21ad443989cd10d225e440589910016228456b88450cf61a1c46f494380b215f23e8ccc71a2a1c0c17383bb07c5198e3108a0e87a317942d48419182507660ec8078838b02840e240818db20e6c35482ed0bce09246aa8a2b10ce21cc4348989131a25ec3c0899103be0bfc1428c2b189a351c1de808106361c9c1e889b8878f071c1e383f2839f073c2b2858a8abf0a045c98a70886732d4178820b0d4a17ac3238deb080210cc439886910ae1e044fa867f0cf20a1c63686410b5e11c400b866307fe1f4442844338bd61acc200887310d2215c3c089f50c8e082c17882870b5e19fc6ac80170866157a49cc39d1605078e0e781e300f1243e12e844691df08545a548ed890e114a1a8c249008216042448aaf04120b8c64d4093890e112c229809306a11f9e1d48b5707e504f6191805913da04f22cfc9eb17b50cce3128a0e863b29cc01140a18a461434211406b80b201ac2cf8327135e028419941f3863a1f9c0f9483786be2282413c0eb09710c764a785f303e7044c01388a106be24646f980591341044e0f9802711421abc483882b1766044c2f38d5514ba37cc26c831d129e209c493842515b616a4499893d130623d44d58760904f22843698957090e209c26c8a651265209e48c81e109b2163402386b986d623d218ec1f3004e2284357882b0226179c6f9891903c2297426c8d550da62ecc4ab86b9090e185c2c6858b063a29f42b2893d084e137c4ad89328d7307cc01388a10d5e20ac08985e71be6246452e84d91aaa1b4c5d98957124e2b6c49981e10d61044e357882b1766255c0f980271142044c49385fd137e37cc35989190da6249c0f084f512661364358c54b1469044e357882b1766255c0f980271142121c292860b02261b4c36c891903c2163429b831d062a237c4b6894f0be60dac47a80ad106d044e357882b0d6617cc08941f3804e228436b86b90d6213ec27884e5124e24cc49e8d550d66029421085d50be6236c4a7800d110607cc43c46b191da1ac44a787e78bf217f454189568d73009c45086a3127a1f9c493890f12722462013c269023a29a452e8a79104e273c36b86a30d72250c49e85d50be6249c2828421004e253a413c8ef14d229744c386b912861ad42f98927129e121c413498794f223bc53486d30db224645438987137e249c28b84871517152c2c64a87930e297435b89bf0baa249c24388ae950b0d545824a799266002c48c8a79129e17cc4c388fa90f7121c305850b084222bc43d858c950725b44934a7994d223bc499800b123225b449389bf130f0164582835511e923be5348957179e23ba457c6ef03c6073c4c348278c0a1a8c582893d0a1621e451888af081a209a535c54b113129a627c84ff09b20474499884b14cb152c53249e593ca2892533c84b127a28bc4ab4a65880a12ca517c60b145d297635785e710be1ada523c20705e2291a52cc95914a6295e1b9846e94a70db448c4a4797ae2ef459647d98fb2207241ec64f129d05f641e817c948b03ac51d4a418dc60e6c3248a98947f1b4c37387018a321b0224ac41908e21d943b38cf70992132c01b84950ab61c02445c081182d206640c888b119928d6241858c93d727ac2c047df8fbe110222ec0e308b9201e370847108821d94438880694631084285844a945f121c28b8421080a112a516c5170395283e2438690941b1b8c17c8a34930f01e453e86650d1d254e29281e10b1906d636e81b48aa71b742a949478c8a261a131c5dd04c520de103883692570f4c630444f87a6113a385c3a312a516062f485808cd70e8c335465d8a3e28b232bc4fd0cad110e35384428b531a9c495451389fa16a2130c39b04c10296289865c80eb01d405246f58c321c2a2b5c56b0de9159e2b585668b17162c4a345898b12251a2c3c587128d16362c6894683c7078c4a341c98392251a0e6c1cd128d073e0e7894683c307844a345038a06251a287c50f128d142e28589468a4b14944a345858b0a251a245c48b128d121e24389468acb15944a344838906251a2a5c54b128d153e2a789468a9b15344a341d583aa251a0ecc1d9128d1bbe37789468dd31ba44a3451b8a36251a293c527128d143628689468a3314644a345178a2e251a505c31907e5281e21085d091c708b447145238a46251a500c3a114e51c662808ad8822f346c6b44045872e1b7c02c84ff0d6a21cc4bd85d30a7606f443888290e2e21a44c88a550f5a1f8c68e811710c6030c38c8045063d10b645b842d0d81))) (q (q (ReplayFast.packedGroup 6 0x26344e68693070e1f543b8841b0b7e0b442e143ef8a9612ca168c2d104a10f16349892f064a352a1e0c2c900820bdc1d7c31f15390a36309828c875b121c28b8a2d084e256a0d0c42116be0684267438f8a3a37620d0c1a10acd0e36124828e87132e442d843818a9a12da1a5cb570a9a12cc22d858c81ff13ac20c84930992110c3ab80ff1a750cbe373882085bf1aac550898d05be2e942e18103169d0c862f4841904921aac24684a90ffe2014550898d05be1cdc5d285c3020610f42cb8595007225d218dc61f12450c4e3e383e4861b015429288ec860b0d04538859704310b0e192880b04310afe16f831b19cd0ace2c785db1b7505ae4ab86e112b101ae02c85f10d6625c4433887310d218fc4e6899102d601ac68e42af8a2e2572156c40f09690a7e2a681d501ca2cfa03cc0590d6621cc4e680791a010a764398869139a26444d0867a852713c42a08942812b0bcc172870280630ebc2098067006219542088b11159602541904079853a01e20f2c39503c90a3612c8a0684570a24146421f8a2e07be243858c83a707bc2a68b5703a629f40a6817901e203941c041d38dde15345ab83c703a60fca0f7c54d0dde2d5c18c81c7078e074e181848b0ad216220e3c6ef1415064e528804105c60bbc60b813082f70ca44ba417783d20a3a0b9c03f05ee0cba0b7c2f7195105b6096888b025d05ae2ff863f12d227d44c883311ac233ac68e41678c960eb20b2c6db176d053e10a864b078102b61d180ad000e22e204cc10101fa1c0c5a487d711e501fe0588b7a80c732cc590834b01f209041c3402b9322158422c87eb12ea1e1401581ef04820a4c166834a80571bfc631820106520904396402982ce059405e8127034a34e4141402592f212c41fa88c50b722f3c03f4007874e001c419802902d60024034817b029e0534006802b0f360094161829708be0262014c00700120e9c59f81d3098a2d5c0c9817302da22840a78297071a00346d08235047208ac4ab88f5129e234401486db0b8e24ca003c46702de13142a8893300120e9c1e98007136e0c0c565838f055e05dc10f8ba712b223d45aa88a1074e2b2c18688d1062a255c17085370a9e1b6c2e384a3129e071c451881b1bf6178c4938855176d001e1d382ad000e0c0c0318389057d001e0b783a7071e0acc1d382ad0fe60fcc230800682df00240a7816f0019001e00483d302ee087c19d802b12b200341bb86bb0b62001a0e3c00907a60e4431d82e1055a0c4c1868833060a2c9c18a830311a20abc0e3814d12ae087c0bb895901622e9c322863d11ea253c45185e306c2241c191824917960a7c5aa88a0853f154449988a30a6e206c2a7892707de0f1414f880887df002c48c81fb07de2b2a2e3c20f1045168e29b8a5f127915ae12285f305060a04164856b1312219c0f9456b80821a942f9805f06960d245a183290242049438486b7142e21a431f897913ea1fc42d580610f9512061088bd0888f12041b988a108de06c445c854d088d12060de845186e62282223c5191c522eb21d6c2150bfd0d5e5c885ce851f01645b342578076171a118c51908dd01d624381d50a4a1632026c04d00ea24620a8c0bf074601642a384f9100223ea088c517151501361d1804d04ae083c46880790bd617641ae8375120e228419180bf1aee2b5c27c84ed14ce24ca03cc3a300b225c2026c15107460164322863f009a168c14786b2809b19144ab815111be0164026407580b21b640a888df00f219144ab829d009b0444499835703e61acc35a88d10baa17c42ec8075124e0134118800c86af21cc43489cd1322340214ec63f0c8a0e8c02c85a31be60a3e43489911ae61fe419380b910b501e636c83a300b2095c1478927128e01e44ab428f874601642f8897080f3083c46881fb0db20f4c1d1829d06ae189414785d911420d8c48380791266268c5bf4151842a192c12b407980aa1abc18888c9051a194c28f805500f215ac24384530b961a2a03cc25b0d1212042e5807911b60544006428f801624cc147894f0bb2002c49986d9072a01640538a2f127a13b435a887310d227344c8882d0d910d5e36c839511be01646f98873139a0d5c450800b12660a3c4ca894e86af04741ab836f86c6241a1abc3950db201646f98869132221cc4e688df133a25f449980b9051e20d44a74231862208c2026c0590d6a1364026840b14ba11445258421127908c612c88d300aa281c45084ed127904461d180cb0a8e298c19c407584ae192c46f83a30462255c02c835712e625a43e088690d661ad42ec85f1124e01d445089df09da299a03ac3a300aa036402c86b509b205441ba891900ea0514088893d1ad60da62a584b680eb0c440d1807507ca01e41dc82970cca1bf21abc3a306ad095e1d185ff0be6234412b835786620ce419180bf120e0ade1b188a084af0e8c53942318bd61e7210fc00912320e9c0bb8793174e23d42a88047126505f636486330c620f42076c35706d20dc44ac8a691266241c1b78919056e05f4076884b149a08c419d80f101be03cc4a788b9001a243c223895711be0c444d3417d87560eb446f8447117103b6534893301da22e407889bd043e053c0be40ed92b2241c1b788a1123220ac2de88730e2e25ec36c826903620e7449c844704ba295418383bb11be223c0768256856f) (ReplayFast.packedGroup 6 0x17146a880fd0b2e105c26582c902421404092841b05061f543ed81fb070e1cbc007820900f6237c02b8403109615a62048b3c880713e426c87ed1262121c30b84528243179c124878109960b2407e87170242106c3ea87db070e1cbc01a84a118b5048616480fd0f021c5c12485e70b020d44045812106020f6c571408b8082021c0458ae3088212843848b9f0fa61da410d80c70805095e12485e70d4a1b545d9886710e621a443885691312263438b878113221d944dc84c91aa2095c35580fd0b2e1654280804109121604090813305d2305c24a8021088219cc4f4853f0d8d1c8647d89328d57179c12482570d4a26244c6805f099217144dc85970996106c07e82e91369182e2f386a51add15ce3ea87db070e1cbc2508bd88ad30be4124886710e615a43c08257185612522adc98d10ce1a9427686b6895f22842ad84c9131a12ba2b7c48100be106c3ea8cb3070e0d3c10081250505156e2c7894e89c3179c35286b3099b219c4c683cb129d132e2448c2b110d04863c08121023e128462f82c9169112be4338026893f2644221446d88da0c8c12485e70d4a159c359885b10ce21cc434809d131a27343c08991099226c4250859708620342236c3230492179c35286d51766159c42d886710e621a404e898d139a1e044c884c9094233f42cb899688d3128409b80d088cf04dc662443b890e182c45744398d4a127a216c691062b194446f429590fe06d213cc3a50e9d09963508a3680b7016c2f9894f00b617e4132895684eb0404691843884cb25b402d85fd124d06de18a8bd280bb092402d85fd047e17cc0d6405b92b2016c02e836d11e901760db805b00ba256413286d30dda24cc05684a284df0404270812e84cb06dc02d805d12b209bc2ea8249067e09a449980c7144e1e645508275038a253c2f785f512ae249c243887b0a4622bc2c58265127907160e2887684eb1e844cc8765158a06dc499805d12b209d4124824509e615bc6188bd9026604bc49e8a95162a227449380c507f215cc21d41b780b60f4c12489590baa08fc0db89270bf636ac21685d084e71bb438041b780b6256412488b70dda0db447a81b7082e1084191805900b60174137893d015a040427383310f321e84550846d158a132c0c88294836f09242ea894c80b7017408e824912b209d413985d5047e0cfc13481b71232255c237805b0bea249c527851d0da61ba42e8811d08de108449e82a5073a0e6c45c81cb91be15444f7405b923211bc4ab894f06ae1744216868100b60df20dbc05d023a09244ac833f04d217bc2fd894f1232249c237851d03960df202ec1b704f201744ab85ef0bf6253c45089270a96236202ec05d04f206dc4ac824908ce389437b88b688cf01744ac8279036e09242ea83530dee10b213cc1b70492256411f8957114224cc2f785fb129e06b432b837306a623d420b837912321bdc369826f072e09e4011899b14ed06de4ac827304de1754122805d123222841b988f503ba2e1401189730f8221fc36086d30dd20fa40db81a303ea22e400888df00122d5467a8b3e80bb01744ac4389890e254a1a1c64914022a7a13cc48d0d5609cc13783230662154c4b987bf101a21fc1f18cfd04f10a960de810109ce2dba112c22511bd0a5613a812f1bfe1fba13cc3bd068609e426641ad927a253c43c892680b725644a78389081e2962008c6df07361e1a001c00305da0e5c36f8d1507c612bc10382cd002222043cf8d4712aa0cc40098327064a3822008c2070f1a0a94008805b0e421c8c4228c150f0d000e17683970dbe0fa40d68d15040e1c9c381878300062114198897310fe1b7c1cb83e903ea1e1a001c3970006004c00883390f3e1e3414a422d845a237a1d5c3ab13960fac006829908ce11a416041858ab606142bb443f811210fa399c6d910e625ec17f886f0ec60e6c32482f50bee09741f4816517010296052800c8a7b219c6f5416d8f2e151c29e8975016e04d40b6470d8a1a1b02354cb7711bd1a9e283870c89ef17d427b87328caf0dec1b38818892b09243548989131a27444dc85971691093e20c87650cae1a9c4078101049a093c24a472d862a237a29cc9630a710e9e1d388de82330bb408c46fd8a6e15146cf88a48d77235c2b487bc8d171ce45f94689890e182c518467b943222f2332cb8b080518ce2d286c88c3f21a4309c9910c960e6c364452f8af214bc2bb41bf835a06fc3934251859e09422edc5170bb5181602c829d163907660e481d88bd7140c65b45db8a9a25722e7c5451451018e2f986a504920f2c5f2805f08361f54031838719660b4c100834f10c202622e5c6a51ae9171e20486050b6116fe29d857c8b730e743528a611495167628184b68ad326344c4895f049e0eec5a143ff877a0d32021c04316550f861f083db058d005e1ff801f002e04ca2b3c2491aaa263c14744c58356308a1a5c5030695074e1d481d28923124462244a1802600741414137865604da24fc49f003e167426289af019e0ca4250451585c20a12267cca71c05127635285e7093a132635285e713a11316195896e891729f41f9445f8bfa309a0d0c5050341116e3778b570a9a087a221c3a30a29104e2c785c11aca0b3c1f144118a0612ca165c66105a60b2c1f142d18b1e176428084ed00b21b641cb8df3094a219c4398217040a)) (q (ReplayFast.packedGroup 6 0xcfc55883b907e60e441eb807b86460f840ff833080eb013c02b81bf0002143c25e811d0492179c3528071011637ac1dc886710e626344e684c91392165c2b283e10722255c1cb891903c21bbc245404f80ae047412485e70d4a013c371886b01160084433886f077a26343b181370b89013e02b8001097a047412485e70d4a1b540388deb10ce21cc4c689cd0992165c12b83e0808710244be80b1097100862f386a50e2221bc359400180ea000436a808b00e209242f386a51766219c4c689b9031a21bc3b185c500ae04740df88730f022a0436a80210cfa10bc23d87fd0085008617d862e8003015c0df808503c2179c124811d00ea1b5404586a5176621cc3c0886f0ec6219c4c685c500e226e40c681370992165c34d89cd00f60a0c14282e105e20bec33782e911be1c0c3a0876d004218e4000809d043625f402783a312520a7c45641038a9a27ba010c6a50bce092403a8bb310ce26344398781050a0ba436a808b00e226e40c682fb0e060bc446f828303f60214264859710d225e403d80570576040c6f886ff09420084508894f124e15a41b588e6810b179c1248057023a01d436a808b0d4a2ecc439878110de1d8c433898d0b8a01c44dc818d026e13242cb81bf121a0aec081808515020a12042c6a5176621bc3b188730f021b54540867d185602140ce413787760be433e8285010a10bc16c804280eb0f9c03a8a3509c1020636c807a80eb0f9c49e807500ae179c352813711e2245436c8df310d2264404088df046e32c4133893101c622d209bc93d037e015c1e58525085a24f421381bf090e185c1d6844b07ea24cc12485e70d4a137c246860b0d6e12744a084a110ce21a44c48979026e307c5a7442d80ea23d21f3c07507cd0f6e1b5805682431b642f3839b05da2054142889f122501d619f829b084e01d409088df127606fc02b811d04921a944c4898d17b613241dc859707b60f841cb83a3121a22b40f086ef19450f86191833112fa083423343db867e0f5e4b4886902250e2624386170d21048619182490bce0e8429a89b105c60bb4177879913120a3c0908bda80eb0c8c12485e70d4a01d446f83a107ae21b203ac07512ae0e241e5c6a50bce092415d8926871306fc02b82490bce1a94292848712b60f6c4c4898d07120a3c5ed83cb031a0ee421689110dde0f82216c6a50bce1adc434899110e60c8c02b811d0db20e5c2bf83bb0d9611b40ae894887c306fc02b891113e606da1edc33f0537219c089407592ae1a942f382490576015c08e83db053601d41c4877687b7255c305849d0b1e01d21ebc9b10f320e264c4898d051e12fc2e2407587ae0e2449684df00e90f5e0df85e70da61bbc6f5886710d226344c884c912320f5c49943898d4a179c12482bb037e0e2426c84df1236121c30b845300660a0c142820705c210b21c4c6a50bce092415d81bf00ae0f6c46f865100ea246c29284870c2e114c24a869080eb0f6c46f86a50bce1adc433898917b60ee44348991093a1a641918249057606fc02b870b07ae011c03a81e10712328c45543db874221b21ebc6d9072e02042184075808e22a403a8908853709241e5820f108227343d7878105362d1a1eaca4911bd01ee2f3807b07950aee20c8d4f0b5106fe36b81be8537128414d41bf837e2634352803f09b201c415d82490bce26e440985c4857701c412485e7037e26344dc803f09ca132434d86a500ae047427d85c508361f6c3a28639013a37ac437876310e61e044e6808b031a0f2c27884d9126e24a448e8409104e23a451381fb0b260aec49d41bf8bce14f20b7c0eb1bb1022e03885e71aa201ee4c6853c80e3179c352898910ce1aca01fc2490bce1a943058bbf10ce21c44c48aa1131a1d9441489b9099217146a8818d0b2e022c37283bb007e196c08184c100e20be417b83db0e26300a038cc2b050a1bfc6ab8702807f2efc43389890bce26346a8808b07761b9426485950b2e1a6c12489b9031a1a942e283cb10e220a4439897b0c16015c08e803f00e20e6c03d403f87761b940c682490bce1a940b7803f0e561cbc40e87410fb60e2c31c841b013a10bc42e83d5050905be37286a507c20f5c61587d110b604dc37f40718776092403883db037e0a04615876b043501c6124803f0e5601c4397881d0e821dbc3ed838b0c72106c000842f18d500fe0b78085007e0e2c3ec841a87170e2c2bb42bb8dc2179c13486af08ee0b2417d872f0fb6106c21484710c5a0aec33b44778dc2336c33e841b08ee1f6c38d8042892b00cc28a440385920c02045c08b12320f9e35c80568117022c12bc0ad1231022e5df8867131a13242ca869b049226243528869132221cc4e6808b12fa0cc409b8df1024b1b5c68e408b81162efc433898d131221c43b2886913222a8402b85e70d4a1b5c63d83e70d96246429b836b11ce2294072850911d2196c47284090df904860c68a9a811713345df407b8dae16fc68a89e880af1a94450807b00ae13fc4e78867131a09242f3898913722284352807b00ae13fc30585c510e61c5c02f80fd0992165c6a884cb059215cc20d83510b0201044388765095e166c090808b100e008424a407b8492179c352810109da156c58789b880af228401388a104ae12bc2cd82490bce09a4352886710e621c44c4898d0f021d9402f89b90992) (ReplayFast.packedGroup 6 0x233419080cd0bd2092420c83f500060b7c354879914450776360837303b900e61bd82050072253c468862106f224641b988f50a5201d44cf89730f8221fc11286c0820b04141ff42258da61ba40facd81198e347c3ae8d1682e724d4008c2ff03ea004201cc20500721b4c37486eb1232253c49388d1109e17d45c2899f041e10dc0b3879f12e617fc49987110f8221fc31f8173198e08941dd8d1f13d108964cf89730f8227ec1f288b9034603942a88986842f01fc47a403986f2085c102894f11a224644938225126614841b9887d007223d2112c9190dbe10dc4274217840a149c1bc894f11a20dcc47a887d1232249c01cc4250ec203dc12485f5170a00e4592420586ce241a0e8c225134905866f887d08007081c1768a9f0f3e25cc38887c100060a1a03bcd4700ed050e47c8921123a04041248137133d033e055892080731064107858f00b229c42af81430b32210441d883f05ee0b9c31f8039139a27d43b383310b561a7442284350aba130a055c93715ea226a04fc20f04c5021e1078205042e163c2ec80590d66219c4c6887312f60c9c42283870f2a21343b8809f07c60c4c6b280871ab9027e4b082510b8101e602c85d90d6621a44c883971b02163c433898d13ea21cc38b89cd12f6259c71084a506720cc43a38325013e21141548079070e213406881d1059614041e8841304ca1704537842b078a0c4c098831f18ae1ca2015c48d09ca047419685410dae02ac433886910e226244bc8991105212ac254802b14ee1f242ab8161087100ae2a0848d09ca25e425483fd0dae26442b084ab0136047419687050e7a033c2dc802b13e102ae27280aa888f1b6c4ab407f86da01fa1d5c2f9154d01fe48c807f14ad0aee36d8dc880ff294c07688d106e622841ad89070576141c28e893d0846249c6ea844b00fe00341f586bf05b501fe15d8507127a0dcc45080ed11a20d6c483851d124e111c03f86df0082136408081310e9226441d6889511710aee23183ab0575118e22582230c6a003212fc8ab1166222203fc46306b60dc41b9836d14a6111c23788d1120e228428c846d0d8222e42ea825f124e11d44ab847b10ee01fc4a7447b914223444938907084a18ac6ea8b45127a02a416944759142241c30481411baa24f203fc39d00820be46d38645079a26143e087c303f608443a5877b0ec601fc142867f025611d458a425f94a6118c1b9846f0a3211b445c88a106e223441b68ae7149e253c4ab8da704bd118e376891908c6125c52b44638dd2255c499846d06e6118a23bc22310a511b62a680f108cb146425b44638da622e407688cf114224cc1ce88d1079a14643df89911646253c20783ee857712cc016846308ca03d414c82ba809f013c46f41b7836e237a1d5c3ab11bd0c6e18d88de800f001c46f4447888e237a012c02511bd01fe03f88de846708cc46f446b952e237a233c9ef11bd00c601888de88a7291446f444f9b0e237a073c0e711bd112e4e588de85570aac46f443191c6237a217c7f311bd10b649588de883b231446f441b8f4a237a1f5c3eb11bd0f9e51d88de87c31bd446f43db9c0a237a070c0e111bd0f5e5ea88de8797249446f404b8096237a1dfc92311bd0ede48188de876b1ab446f43b19b42237a004c00911bd099e13388de875b38a446f432b9b0a237a18bccbd11bd0c4665188de85f732c446f42d9936e237a169cb7b11bd0b0650288de857b11ac46f406780ce237a14cc29911bd0aee16088de80d301a446f429f8caa237a14dc2bd11bd0a5e32988de843b087446f42238446237a11ac23511bd08e611c88de84eb0c4446f426f876a237a12bc3b711bd08de1d888de843715044bc89f50eb6380a104c39b0f65080e35284f9137e21c43b288730e2e01041378ae3083e10fa0fec03b1875066e35282490bce23ec433898900be21cc3c08717131a2a8400084f9040607f4141886118da00d404c819b069e32cc10d41fd8492017c10481fd070e1f5411b8b430692170c080841a846f07f4124805f04120e1c169821b069e03f45a482ef1315086e16987b10faa002c34d85c308361eec0c883be84070924020858106a21224557820903360bbc17189d6833f0ee43f340b7816e2e6a0cec8730e2e219c550810109362ee4194832b083a09d43ea826f006a0e1a0a3c5f114c229ea09bc79913120a3a090c3a10539005627f8059139e21c4414886912f221cc38b86d7018e22442a089fd002a27fa081c3a10646016427f85cb033e16fc56b88690406264426d814681af20e4056c44f11bd022e14b88de80eb02b45c2407192661a942f3824909b213ec2748deb10ce21cc4e68989023a01c403a88e900f60e8c1d088ad0103040c46f407591ea136421484251356159a038c4d91305013e5938ca080430dac48c400180ea24640008081129d000603a8919009e015c0df80010a1e047412485e70d4a1b64038808b00420ef41dd8df310ce21cc434886f131a25ec4c887630b8a272409b85650242255c46f865104ce0c5c4e380d680eb0f6c027c8f500ea1b640278918810b1094268404f80ae06fc0f080750da6013c19180010a1e0924352833f12ae02142c58487084a134407b819d069d02160278957000206fc19f856514fa02140cec9890535021602b81bf03c201d43698323000212f408e82490d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x22840de846f11ea2e1404187bd0f7e26244b48693012a23441b28907004625f40fd80b101861e242a889271a9213f449e8109020205dc10c409581061efc4c88969001e246447a8b8501261b7c01c88a1178e0fb404a4083801e246447a8093007222840418261012b003c00c894f03a200e448c870708dd020e049800f12322e1401c88a1056a06f436f83e90032253c4688365120e0c1c1eb82f3012a1e444cd80ae8033024c336800f12321b7c01c88a1037a11bc00c893d0a0e020c468837106ca23d44838b85013e1efc15a83e901560bcc0e5409f92d21a4c04f40839142020c05a88f5172a01fa05acb85026d020e134846f127a22843df8749104a098403f88f506fa2e1419f82b5010613f419a8926810701fc47a820f010624f428386df037a02d413e85ff0c7e045c684897310fe1b2c29b8466816b1b7c0de87f50262077418f80b50de1006648c86df114206f42738019120e0d941ad88d111ea083c5c2808305ce04dc3df8749104a0bdc15a83af041e139c020827d0bfe18fc4fb853b027b34445f98576826f25a46c1809e81071b7c0de8d4514721efc05a809e8033246445084e70202006447a80ed00fe2e544684019867e1b7c45081bd065a2e1400c82a706fa02d4134809f0f7e1d241f48131010602ae1de83bb0646223c2c88790813f1b7c4b489910e9a36f2007c09300720f4c375836d06c223d408d800f013e050448388a1127a253c52784e7020201d4493899f0bea01043cc87a1027a2624562824514ea30c46ff8a9a813f0d84483803911421bac00780ab06ee115c211861506c20db447a8143023624f40808119116217440e8823f040e04dc54f400f813e22e4049836106da23d408d8933120e1bac11280c703de085c51387a11332003c30a84f3018e133a007c36d11ea24cc049822509e6031c1b0811b120e1bac0f78217144e1e845628bd90f3226240a1805906ee003c0cf864b129d003e1d4872d00120f1c217804f07720c0c62582d9001e08f210bc3a903f6081c16c872d060610bc1f941ef8c76067e499809306da23d41b0811b120e150400383a10e1e2f0a0a1c323120d027e1b688f506c2241c1918361120e024c01c836d11ea24cc45081b309e6364c08d86eb074611e45b5893d0082249c5f0889d013e253a08dc37711a102ae28389e081271ba404981ef0e5a02ac14b86628157024c0f786e90156185418b40ab828602ac46840cf818e151c1d184b1138a2c32055c94f044a024c03f88f511c207bc1b081430dd200e4118811b01561af406788ca8157050c4688927007207bc1b0823101261ba408d872d00fe23d411280ab041e067c2a58216833f0e8c483825f033e167a10bc09300fe23d410782310b1e146451041ef812601fc47a8143044a1ba401c891908de098c468894f0a3208c452785dd041e163c212892700820e5c0f7893d09d610646878bf111720fd42a684b283df135451080f70a9a22e40d880bf16f9046648388d11baa249a049c251028608943748093023223d41d08bc5046224cc0638aa30f4226644a78217124e22742d18039046211bc48c843b03dd08c6374851910f90466374803906da21f41188918812709440a1809311ea0d6c1b68919129e241c46882490231050e37480390c460ddc48c870108dd024e12882250dd200e404983611232253c23788d1149e249c0208538812709441d082250dd200e4049862104e624cc08d88d108ea050a139cbc507422a8c3cf897f055225fc38889651242160448040938dd21c3401c832d06fa0894128842701260a0c139893285072f141d08aa30f3e25fc14182a991860acc46542838742050c4b280aa84a31ba4131891906c20ddc0e2836d11ea0e84131891906ee094446842638dd200e4237851913c1094630a86e90e1a109c1348093044a0d84128891d11f204045e18249026d024e3748039012509461b083d3040e016437486150e1a08942f48041194a23f4275841904a224cc55180c7180228cc3d0879f03061d944cc8711087e12641418247182d094630a8272844b00e445040938a46024a0f7c6e90a4607ba10bc64b07ee031c10a82170d061a7434c860d1b69085e10a864b101220144e6897f181a36d2102c20703660e7c3f241dd87a607745c2839b042d077636f8dbd110a25ec38b8d45056a315c18f82e70e0505ce07b8a5a815f0e6c05741098f7e1f044b489910e961a4c68f8d471b3a30cc3f5403986f2246401c861503ba1ba4369836706f60dcc48388d111ea0c8c5c2810902e6008c50e81fb062a206a0b9c9730f8221fc0b98d9912661024112410986f2246401c861503ba0dcc47a8b8506ce241c191805906f6234437486d3023a249c10284bd04c61f041288cc71a2a1f44499873f0a8213bc13582eb021237c406680231a722162131c379123200e41b988f5170a0d9c483832300b20dec468811d12e61ea40118a1d00f607ec18a82491145094601c861506f224640ee837311ea0dec4688367120e1ba436987c110fe05cc128420586f2249c1bd8367007218540ee8423040a24cc13185cd05b61a042d94263807218541bc891903ba1ba41b3890706e623d4191837b11a217a40018251881e089618a85b0840b0de448c8927007218540ee86e9127a138c1b988f5170a0d9c483832306f62344369854105d6) (ReplayFast.packedGroup 6 0x23d411b802d0532088c15e402d802a23d4017844b014608dc07688d1001e2564013886913ea21cc38b866d001a037c1f5890503f6253c0848117020204c402089270a2e152c01641178bd624f2084c11d09b213b44f28a668147005447a80ed001e047448c82b1001e2564017811d014613b4425893d0a96101420840a3802a23d407688d1001e256436c802710e625ec01988b9073a0fa401780ed11a20b9c00789590db2009c439897b073a315c49c8a9d10e61c5c07688d1026a0f0405889270a2e0da2019c01511ea00bc007895901da23442a680f1004e21cc4bd8033120e0d5448c809f065612ec2358476813f1b641cd88148067005447a80ed11a2003c4ac802710e61c5c017854d01e2167449e84ed020204c402089270a2e12da017c00f12b2005447a80ed11a224cc00584f912321bbc013886710e6262438b8781130200cc45c835516ae2c14483803d010e17f40208ae3026202dc080802f013e0ca45578241173a0c4204fc0ed11a2010400789590bfa009c438876510d2264427c83870faa107c185843d129e0fd42538601135216c2017c00f12b2005447a80ed11a224cc01988b9001624641aa8b05120e021c2fe803d09f2009c439871713021e040038743005e04fc0fe894f03f6180455e4087801624643778b57007a003c4ac802709f206742a78c78805f17f40208131162a00ba01ec00f12b2002c48c80398336001a019c01511ea03b4468800f12b2009c43489f512f221cc3ac871710ce263427c80c10a8e0f7c5728c37026604b425584b1127a249c01986950d320fd428584870d12115422685e70c2e105c4a785c317ca091c13680a3048622fc3618162802b01d4007895900b200e401e8d77139e22e443989cd0e2e1a4c00a8919057201640078959139e21a44c88873139a001c36b8086802b003c4ac803900b200f44e78873139a1a4c438882910d2264438b897b0cda042400a89330dae234452a82b5013e1f8c4a780c3022e049620783e0822f351c6198116821300f401c800f12b219b402c89cf0dae21cc434887112f6273438b8991105202ac48c8a55056a0b9c17b8bc70e061fdc3e8819107823042055c6931aee22e436b80730186001c043cd4718660492039c087067100f601c800f12b200f4499800b018e246403988d1004e21cc43489cd10622a8c45c8087840e001a039c03d1266002c48c86ef001e256402c80ab129e01cc493810912d221a439085d910f60d74043893c8213002c48c80c7012902ae01e893300162464047c6ef0632022e30c8082810f07b4483408389062a4201ec08b12321bbc007803d016202fc45c854d16ae0ea42ce817903a605341e18a7d0fcd00f6047803d0106253c0438927007211fc46886190f55023e041883c811700f4041894f010e249c01c800f12b2016436c8a550d6a0bcc172887312f6273438b83e51b3a022c54e808f16f1022e007895900b21b6435a88730e2e02ac09a403d8106253c04389270072003c4ac80590cda022c48c86d914aa1ad4439897b0e2e0f9401e80ab816202fc45c854d0c05022e041894f062a021c49380390dde1cb400388b9017e02ac4be8339120e07ec1e181b703c60e9c045829a8157003c4ac80590f4225a4562886915c61c641da88d08107021c4938039001e256402c859b00a621cc4e680ab1232053c04180b5800e22e2041c0bf010502ae043800f12b20164493805310e625ec2f880390db229541f28d7f001e256402c805310e61c5c336803d016202fc45c854d0ae2261c0e481d9011601a41d8403d85922b8c0998135007a223a04ac97d01270d744834087880a145c1f740798a2e121c4ad8a6b084e193c4534039801e256408e84ff09da13e4425893d126629ac01c8019823a003c4ac884b09fe13e449984ed127a28bc4a7858f0bb2006424384d900f21b6448c81cf14fa020c3cc879f12d226344bf886903e6234431283330d1e18ec32c85a704ca0fd420b828a8107253c4be8339120e083c03ec35d11a101e600789590bb20164336804d0d66217442d88b910e621a422d89cd1322246419c8d81010d00e608e800f12b2212c27f84f91266136405880bf1172153420284b48033003c4ac84f9126613fc26c8019016202fc1c088b880331b4c007895909f224cc08e884b09fe0064013887310d227346d983390a6e083c157894e8033003c4ac84ff0dde2464369811d109613e449984ed127a28bc02c866d14d6253c2ec80791be6217443482d1132218ca007c6af0072024c0078919114206f400c88b9010623441b8836511ea241c1ca80bf03ca1e844b98ac50e2a1f0443f85a10c4e1b4c1f483e5142601f43c84083801e246400c88b9012600e445081bd010623d41ca80950156249c3f281fb041e26944a740ab8072003c134808306fa0cfc48c80191172228447a80bf072a024c0de846f149e1b4c4bb87bf0e92280c49c83e905922a740c6818b025621d413b875512e60ce204ac00f1232006445c80391142020c47a80bf012606f42378205068a249c3698a4e8107003c48c80191172024c011c07f05da224a00cc093001e246401c88a1037a11bc36f8019129e008c076807f06b603c446882ed0736241c1c78261124e1f1427e804110522dbc15280f7127a141c6a4813b09a5008e0078019129e024c48c86df0072)) (q (ReplayFast.packedGroup 6 0x25a443487190069017603a897d00e600f603e8906806b10a400589190dde125c00b80150346047400786010906020c2c6858914fa159429640338016246400b8015034603b41d9835511a2241c01e864f0c0222ec2d8833b18fd005e00a8537003e246400b88f50a9624cc01a8033007f003c4ac80ed11a217f402084f9004e21a44bc80c5179a219c4c688731232005433681a5035e1264060802d09561a5434c803f083a3594180403f8e2e010409782e30f1637da01ac035001e25642a58933002a007c48c801711ea03b4468802710d21bbc493803b071222e431d8993062900d62a58933001e256400a801f1232005c47a80ed11a2009c43489790dde29f401a8927090e00ec45c8499127a142c0e7403b81da2344007895906aa2c140438906806b005400f891914fa0604170800f12b2152c49984f90a6e005c47a80ed11a2009c4348979179a21cc06280410bfa00b40d780338a9e22e2016c78101da23441428d390255007e00581b1150624ca00bc00f12b20f4c023854b1265005600f800f12b2005c36b801511ea00cc499800f12b2005c01d8869132227d407688d1005a253c2f9863f18ce15841fa85370a8a1d4425d402d801e2564016801709fe005447a80ed11a2107401a885f0bce0e4412b89ec8067003c4ac801511ea005c27f802d007621a44c880ed11a2002c48c86d70a821584363894f0c62107401f812a803f19b40078959002a23d400b84ff005a00ec438882910d226444bc88730f021c5c07688d1003e00cc4c086d70a8215e45e6897500ba3174363405d8a821b5c27f85f309ee08043454033802e003c4ac86d7126619b40078959002a23d400b802d007621cc38b801f10d22644019894f18ba00d41c882570d9a151445c4035805a0c5400a88f5001e256400b803b10e61c5c07688d1006a08cc00683e7029202c430b8d8b124d00d606f8904806719b400a800f12b223d400b84ff005a00ec439871710e220a400f8933006a03dc02e8101120e00cc05388b904ae0eb40708aed001900d647a89330fd61cec07688d1025a37fc09880b1008200d44938bf30b9e15e445c80d30a6e0eb404d8253097501760078959002a23d407688d10be624cc336801709fe00ec4398717003e1c1440e87eb0e761f5c43888290eca21a44fa805d0162017c0208131013a01b44d980d3003a0fec51281c080db063c2b1405f927a249c282871c80bb1c1440e8bd91b1604b45f9838b031e15da01dc0ed005f07cc468401f805a003c4ac801709fe005447a80ed11a2007c48380270dae14ec4348871132220a468f85750aae24f40178933001600ce1aa8918805f0e4407688d112b2009c43886d709fe00bc058835507ce0cf448c8235014e003408a88b8805f362c5d78505124d007e0078959002e13fc00a88f501da234401386d70a76219c439886910e226244c6878112f226443b288290f9214bc26285750aaa155c298893d005e253c2f9803300822b8c2398131013a03dc00f843d082e135a00fc5a5003e34e422f4033927a00b40078959002e13fc00a88f501da23444938033034224cc0058543016a2462019c5f300c60924240402f805a005c0078959002a23d407688d10cda166c20e864d037e211c42487e10ff6099c33080b100da28f2016c00f12b2005c27f801511ea03b4468866d005a253c01780270dae21cc434887112f61e044c88829013e246401988b906aa2c144838133014600ec2df853b0f921d0c2ba863b0546249c2ab8617127a29b441785e7068d00ee07688d1004e21cc4bd809f12320d54582890710d2264409980a310e220a43c0886713121b5c27f87eb00be00ec6ff810101f219d4627805d04fd017e382881d120e2c1427f80ed11a20424037824500be19d4528827f17e600d41c5897502020ca41a7410988b221443f8890709fe03b4468872f0cc203f4618803f025a01040588927027a26ec49e8227105d028e01388691322219c4c484ff05de0b8c08480a282670d5458286d70c860f2436389330a6e03c430141098dae16fc15087c8814727a407e8c31006a09c402f817b069d00ce00b800f12b2005447a80ed11a2009c434854513221b5c1d286ca805f003c4ac801511ea03b44688ac510e207ca016c64b001e005447a801701da234410589590be6009c36b886904f20b544fa899111721b1c49985af01e233fa00bc01511ea03b4468802f001e2564013802d10e625ec04f891906aa241c084886913221e0438b803311720e9405180170a7e1b3c325894f00f2249c2fe804102620d444ee4017801e256400a88f501da234401988b9004e21cc38b802f005a25ec04f891906aa241c0848c710f02005c3258643129e01e449385fd00822b8c55780b312e9005e00a88f501da2344017800f12b2009c016887312f6027c48c8355120e0424434899113ea1c5c01988b9074a1b3c29b8017129e01e4493804115c604c4058859d127a040409540a3801e256400a88f501da2344016802710e621a44c889f50e2e00cc45c83a5005e18ec36785370a7e20f400bc4970be6082c3208bef0b5e1fac1fa87cf082224f42768c71002e318c0598ae2805b005447a80a3005a04ae1aa89068213003c4ac86a510e61e04433898d1312047433684ed0a02212c53380790bce09244a7856f17c900b6051872d002a) (ReplayFast.packedGroup 6 0x5a011c01706b2241c2f9861f1bd500663718432802f25642288959023a0064011894f14a611bc00b861b071e102419d85b6802f294c23688b900fe03b4468800f12ae249c03e835b084a047400b807a80fb01042fd839905e22e4451f89d50c921f043e1877b0ec60a1433c823f0cb20d5a03dc00f127a108c08c8352804725645298959001e255c07688d10bde01fc105801905e20f4c0cb861307361efc3bc885507b20fa41e686fb0f71006608e8959001e255c03f80ed11a201ec48c846f004622e403e8019129d01f6078807f01da2344007895705e20e3c49385fb0c9209846608164804701ec48c80ed11a2008c4ac407b86da256200dc20b0be6191c1788401012e215c33c81f30c8e082c43988690f0227d400d8c6d0c822ba40c4825480e719142a386c680db25f4124846880d311c427d844080c71a842ef868c80bf124c2a4405d82ea02bc3814013840e255450e8935050e004c193812701a1014e18a88ba808f17e4322867f15d2210c57d403b851a0292019cb3314ee33f40cc87ea80531b640eb40278db20a742de40018d4237c4000824917b6213403d89610c6e0d0200cc39b0c8a0eaa00bc40f0d4d005600a8017037a06cc48c88b9000e005400b81bd1232003c4ac803311a2006447a8029129e0d54483802710d21b5c27f803b126615040cd86011b6637ec468890703362c1443987810c761d0c5368927033a20bc49e403b801e256400b8015037a246401988d1003223d40d988b901e200a44a781a3137a08ec113800d0aa227aa019c029129e005400b81bd1232003c4ac86d701da23d403a84a31266049408180928053005400b81b3117206f448c800f12b21b5c27f802911a203b447a80590d6a21a44c88b71000d00a600a8017037a24640078959003223d4542800f12b2005c00a81ab037606f448c81b31172009c43489910dae00a43e4864b000d00a648c802710d2006447a89f50be613fc00f820b0c8227a41aa82e3120e09146b8401f800e246200cc02710d2264443989cd00ea02aa00bc00f12b2005400b894f003223442f9802710e621a44e689f5003e246401488f500ea083c37c83390c9602fc05a4029801e256400a80170032234400f89190dde009c434897910e61e04433898d1312253c2f980290a6e00cc49984f90f2e13dc493803b11720d5424c8907127a018c43d40338a9600a60078959002a005c00c88d1003e2464377802710e21d94439871710ce26244a785f30346047433680471172014c499821f124e212c020803f127a00cc080802902ba04ba019c12b123100a638b8033035e069448c87810eb20404097815b02b2055405e80291a7200b410584030691014e0078959002a005c00c88d1003e2464377802710d225e44a781a30a8e126427b8c78808f003c4ac8015002e0064468801f1232009c439871710d2253c2f98355160a241c0238933010e10a41fb80410fda27d44bc8797016e3112023c6ef06aa003c1a581d2803f009c43989cd129e068c00586d90362007c49988b900a601bc47a859d127a13b4104825700d205fa00cc017129e00540d1800f12b203b447a805900ea011c48c81b1003e014c2de81290031014e45c800b12661b64434899116e2261c004857108363732023c0ed11ea01d400b894f002a068c007895907a61bbc1ae890700a6071c02e8429090e044449980470b1231e401ac5550069014e07688f506ba241c1918075001e256402c8017129e00541dc805f124e014c4338873131227341a6811f0129017e1dc835d120e0c6437780ed11ea01d400a81a3090e189434782dd022224cc43d84491279017603a811d124e212c0a783a6802f017c483806d123201f403689190dde017c48380150346003c4ac802710e6273400b88b900ba23d405f830f078606da02ec06d1232017c0954033816603ea00bc00f12b200540d18017006624cc03c8927023a212c03689190dde01042fe802710e21d9401f893d0d4621cc3c08717139a219c550805f120e054c1aa88f500ea001c02e89b1040e047c34e8193030e131a036c00f12b200cc4998017002a06c445c806d11a2009c43989cd081e12ec037c0b101de03c406e88f513820032036c015036222e4007895900be241c08e8033126601e442580170cda03b447a805900ea16f443989cd00de07ec1108339175a02c428184bb07ea01b2037c619006608bc499406d823a212c07688f500b216f4438876510d226444338075035206e436c8927127a108c46a85e5083205f421e8123057d017e08e800f067e017c03688d101da0dfa036c33f023a1cd202fc00f12b20474019893300f2212c4938017002a068c377808f11a2009c02085fd10e21d9401f893d1baa18040ca403f8a0610442c683f511ed00ce0078959002a002c27c8919006606940d7854700be00fc47a807502a209ac2ea85fd11a20d744838323161a033c385879f12e60fd41fc8699091e21fc1f086cf0c76190c2dd897513d207ec148824b0e61017e019800b12321bbc00b80150346003c4ac892718f2121c24c85890ffe25e42aa8aa110d21eec0f9803c8067002c48c86ef002e00540d1800f12b222e4019892718f200ec24388f50b1201d40638555006a241c1ae88d1004e25ac039403583d62c32019c8b9001624640078959006623d402c80c700ba))) (q (q (ReplayFast.packedGroup 6 0x21a4090897b139a1e044c88933143a2dc4192894f0d92004c31d85fd12a2249a014c00511ea1a7c1c2401b8022241c48c801b004620da012c1f310d2264443989cd000a23d403a8121006610b44ab40239172001447a8959002a255c34f80068037006c4834021801e255c324800680230044483800511ea0e8c4ac800f12ae0d8448c80170f7e27540ed401b86c2246200cc5191181005e4b4849e8023001447a81f310e621a44e689910886001447a83a303e6255c4348991009a253c36585370a8a283c00a88a10a362302002c0ed11a2005c0f9887312f6001400889190db200644838359114200541e68956803300140088919002e1b6407688d103e621a44c8887312f60064357825d12ae00544508753126603ac3ee82668023001400b80ed11a207cc434899112f221cc38b801906d6228400a8957179e0d54483801b0022008449984f90a8e03043da8dfb186e0094030863d00ae197c4f4402181da234400b801903e621a44c8800506d6228400a8957179e006c008829f1599006e00b80ed11a20dac450801512ae2f3c00281f310d2264400c8b4500230e941e74005800a008400b80ed11a2006c48388b9000a038c08e801103e621cc3c0897b00321b6413389bb013e0e6c0ef82ff05da07ec2ac827f00b61dfa00dc359000b22e400b80ed11a207cc00c88a1002a255c00283551232002c4998a4107b5001600b80ed11a2228400a89570bf222e400881f310e61e0400c890700460ecc5ab80050162380400382f1137605a40fd800d14a20a044f589270492153400d89328047005c07686af070500164838017114200545e788b90022006407688d1000a008c2a6859d127a040440882af124d008e48388a1002a255c07688d1002e07cc4398781003224cc011801b124e26ec0fd8b4505e22942002c3d3120e005c07688d1114200544ab85f9179e22e400881f310e61e0438b80f1174e24cc0f384f90046006c493804110222b8c05b80fd000a1edc00340058e1200143ed875f0406070a00dc01709f22c14483801501da23440f980190852225c00d4023802e03b401c88d08023006400b8011123200bc450802d01620d5419d8b05004622e407880288047005c008891906aa2c14483802f1142008c07688d103e621cc38b802d01622f6400a89570bf21b5c433898d003206cc50d8ccd18e22b24493893d162a225c02b865f013100be0088020805b00b40088919002e1b5c07688d103e621a44c888730f02006400a89570bf219242bd82f1102e1f2445c89bb06aa04cc113823b120e1fc40068c4d1c1d00b613380188023005c07688d103e621cc4e6897b0032004445080a70016098445c8933168a095c037833c802303b4468801703e621a44c8887312f600641ac8907160a00445a2826705f602c4014c6c51265004636b8011013d008e00c801709b213c427d84ff1266249c0b788a08037067449e4019803222841ac8023120d006600b801b12321b6407688d103e621cc4bd8019124e00540058957126628341e681fb137a22e2011c01701da23440f98869129e006c48c86d9132221cc4bd86af067e008c4998383027207d428d807e804703b4468894f002e17cc0f988690032249c1fb84f50046006c48c86d90c2629fc02388b8804727d44bc8541043612a410884908037005c07688d10032249c4a7801b12660d54582802300e6253a011c64b027d006e1b5801700522f3c4ab849701da23440f9886913ea21cc38b8019124e253c450884b00360d544838b05004612b42da84dd03f60b4c05880f115c6057c45c4023929e125c01480ed11a2005c00d8019124e01040f9886913ea17cc4ab864515d22f3c439871707ea0fec01180b101e2204457188b901fa03e40d7893f05d200b200dc017179e255c07688d100fa006a011c01701da234425d853707aa274a00cc01912320d5400c8919129e00bc4838023005201f600b80ed11a2255c5e78432804703b44688017005e17cc32581f310d227d45f7869b041616bc5748641132221cc3c0871710ce26244838b0512320ff41e4836b114200540fe84f90ad6008c6258b4902d900be48c802f00e70dac499801701da23440f988691322228400a8957179e001c03988b8805f0d54483802f002e2c1411b808300fa03cc20584ba8107005c07688d103e621a44c889f50be6079c1d6845307ce22e445080b1002a255c5e78645128e020c28b84b307ea12b436385a718ce084429f81570d361a644ba80f90e49020e2a282ba80fb0d54017801701da23440f9886913ea17cc357800d06d6037c450844f097600540fd83f515f6255a017c537002e03b446881f310d226440118029802a0dac450402392ae2f3c6e44019929e008c00c8933005e21a44c8807d0052011c4e188b8808f002c450845d03aa00ae2a789868053005c00c8933001622841ac8907005e2c14014839d1172002407a801701ce003406a802b127900be076802f002d008e4a780170db203b446880191266002c01188a0803303b44688017092e020c450801512ae1b8c02380190035011e00b8083114200544ab86e301da234417c84970be607cc439886910de25ec3c089f50ec60f3445c83ad137a112c00681fb0136011c14340838a3e01fe00b80ed11a217cc1ac890700fa37ac434899101d604e41f8407d8db2) (ReplayFast.packedGroup 6 0x75403a805900aa149401f89570dde18941868919008a37cc2de85d9084224f426f893301ca15344c382150c960c72022c32300b2219c4398989139a0cc44be89ad03f602c413a822a807f009c357866d06ea1bca013c00511ea01d402c803f12ae2f3c01384dd129d009e01f8bcf12ae006408e859b0096009c02a8049124e17dc02b8933008a004400288f500b217dc35980750d5e0b1c12e83bd11721ccc0404057800a23d400880750646216c02c86b310e62734198801d10ce262405882690242032c05d88b90432079c0f4800d02e60a3a025c26912ae011c2cd8bcf000a23d403a801900220c8c02c84d90a4a146c28786b515ae249c499893d10ce21cc434886f0bee035c09080cd017626244c6897b13221d8c6c489190432041467e8a7711ae07a422c886313d20c144288a2b011231a2013c269007e255c023859b179e001447a80750032047400886af0646016401385f70d66216c4338873016226244e6814506620dd407b801d12320d34147825d077a07a445c87330432261c05d854d1265009e01f8045124e255c0238bcf009619744998027127a00ee01d840d0fd1009e00288f500ea0044191805909be19ac2bf8027117202c44c385370af9012e4ab8047179e001447a807500221abc1918059128a19742ef886704ba24cc42d898911720484058828900960b0400481450556043400640478b360064008800511ea1abc02c81d503c22e0c45c891904ba25146f985bd0c0e096c2fb84d9124e06b402a89e71266102446c858508a900fe00c800511ea00fc0f089190db2075445c804d129e0734184808a807f006401f80550a4a121c52e84610b1900fe00c803f09b2146c4998045000a1a1c47a403f924e19b400288f500ea00641ba89190db200b43588932806f001447a801100ea25f405886d900b2013447788b9130e14dc2a681471265006600288f500ea00dc00c8932806f1b5c1494019800a23d436b8037009a22e400c871f124d006600288f50dae006201bc6d7000a23d403a8011064601644a7803f0d6a16fc439886912f627344c8833103f600dc4ab829312660dd448c80770c320efa01bc037008b0dd448c403f89e213ec0188932806f253c00288f500ea016463d8933122e004a018c65d124d004e36b800511ea01d400880590b7a16fc439886912f626442e988d7198e1dca008c01111a2241c00988c6803301d40354013802223444838031056e001447a80191232004c36f80750022016400a81bd09fe1eb44ab85bd03e229542df8869059226440a58cfd008900c600980191232001447a801111a2241c02c896910d20d8c450836512b213fc50f402f8b9e25dc4124013800a23d403a802f12b200c4450801512ae004c20a894e8027001447a807500622284017895900b2004c023884b0d6a21cc4e6869310d225e4008859b006e24cc3028b6305862a8a01bc0571172011c00888d1120e153401b88d50846140c460403780ae22e42cd80110062228400a8957000a23d403a801300b200bc4ac804710961ad4434899119fa21cc4e688671542249c01f8037067100fe45c854d092e001447a807500b202c42ce893d0832017c36540378a9a00544ab800511ea01d402c89590d6a21a44c88cfd10e6273434988710eca1c5c4338aa10bee2b5c2c1869d064a1b2432480ff000e086449e86f31b3a00dc0d1803e80af004401888a1002a255c00288f500ea004c02c802f12b2011c42586b510d2264467e8873139a1a4c38b88671542249c46880bf1ae62b5c2c183390fd61a7439f88450d92084c6ce80370c7610c40d2812f01fe042a023c0110062228400a8957005e256400988d1120e011c02b835d1231015e45c88a1007a253c00288f5001624cc02b888300c60c6a02bc1fb045a0bd45a04047805e256401888a1002a255c01e894f0032246400585db126500f600288f500ea1052018c01106de2342017c01111a20d9448340138032004c48c4019807a004648380190021006e560800f088d006600c89190036228400a836114c9006e00c835f123100661e980138db2256400781968023001447a80110036004c450801512ae00641c9864900621b24442897b139a1e3c333893518ae01940d482cd00b9006600a8957000a23d41e9801913c6253a00cc8b9008e22e400288f5002a255c02b800b126600c4017896910d207cc00c8958808f001447a801512ae015c0058933006200bc03780390f8227640f9846512b100e6005893300de00bc02b801512ae0be41f481a3130d00c617c8d450f7e25a44c88bc719fa3472017c00b0aa224ca009c01b0022241c0098039129e0d9c45c8057005e001447a83d300b22564435887310d227344c880331266039402382390cda09a400288f5006200cc499405787a60014046404791720024087800c8073006c4838011002600bc00288f507a6278a017c11d000a23d41e98957001e25645c281f310e621a44e689f5132200bc4a7820f0be635846c0833906621d1c1928327132d00be45c895707a6001447a8b850052249c016893301ca15c40048b29001a019c48f83ca805b255c0078959000a23d414984f50d0d00a64ab831507a6001447a8b85001e2564025895112660a4c34384df0012200c49e4013800a23d400d8011120e0e4c176802912ae003c4ac81f310e6)) (q (ReplayFast.packedGroup 6 0x255c00288f500ea009c4b980251142235c1bd88d105f203240b883e8804f1f0443f8510804b079416b8973077a0eec3e08294804700044ac8015119e001447a800d126601d428c800f12ae00442a68081003a25cc4be80b1096d007643f82c4802b001447a800d126601d400089590a32003c00883230d82005446888eb06f60ddc30e80db114224640cb894f127a059c080801d010222e200ec0bf03622da200ac00112b2003449985190d82001447a8075001e255c008801506f224640cb89f90d761df431483bd01021dd445c401584d200044ac800d126614643608011002a0924011842908ae00744a740239142001447a80750002256428c8011067e0464212893d09aa02a407b859d051e15343d382291171005600288f500ea00044ac8519001e255c0088877129e1914107899f0e1e1e7c29b897f15f60fd4259400d801a22840008959002a007e1bc8918802b001447a8075002a0034450800112b2003c4ab80110dba00943df802311ae007c0d383bd129500960008959001e255c00288f50022154c34b4023917200044ac800f12ae1b7400288f500ea228400887bf0f4e008c01283bd0306207a011c1d500022564007895707d20bd401140258002256400789570dba001447a807500221efc46b8855114222e40ea82fd0ada19fc324802380122d54015401f96fe266c0da401d8002256400789570c8a001447a8075124e004419188eb00a2183a00ac00d114200044ac800f12ae001447a8075088e00544938019129e172434b401980022564294800f15ce0de437b40158002256400784470a82001447a8075001a22844ab801103ee13bc4a7826b002a234400c89190dee154c32b87bf02c21e8a00cc54100022564007844712ae11c400288f5001a228403a801105d6032c45c801511a21b44003401580020dec4ac400d802a002c000895912320ddc008800511ea01d4586879f12fe1c443d089990f32003445c800b12322d5c0008959119e031c007895711a200644a7864513b6083c5ef8337124e14dc44e8523127a00d42c3401991a226245ab800112b2003c4ab8011067e001447a81c5090a09241c683b90b5a03dc080804f127a15945f0850d01090036005800511ea031c0008959001e255c008833f001a253c00988d100ea151c00a8b0d119e1e843cf8973038a2664388887f0492297c49e8be1124e122453186710d9d00560008959001e001447a8075088e128a009c00b123200041bb8958801b001447a80c7001a25cc43f800112b2003c4ab800511ea01d43228a08801b001447a801100ea25f2000c001114200544ab803d0002228400a86af14ca00044508011000a23d4191800d018e13e403a8ad6801b253c00c89330002004400288f5067e0164006896910d2044c35986b511a21754425822d1429003600288f500ea253c00c89330026000445080110d5e0c8c02c833112fa1a4c00e80b1017e22e42a6859d127a040427686b510ce21cc4c4897b051e07a410c80390019006649980130002228400a89570022001447a83a10c9200644be80b1017e22e42a6859d0a6624f200cc001000a23d402c897312d221fc43486cd0d6a14dc26c895d1095004e00088a10022001447a801509fe255c191801900022284008800511ea1abc00a816b09fe255c05f88b90206004c00f401980ea11f2006c0231231000600688d1023a004400288f506460cfc02c811300ea219c4398989131a27343c0899f17860cc44be894f03f607fc00c86d3179e1b5436c86d7062a24643968389124e17f4012849700a601b405c8000804b001447a800d11a201d4008833f022621cc4e6899f129e006436986d7179e2f0c18a86d912321cb41c4892703c21b544be80b106460cc40fd8867131a262408e8933133a2ccc45c800104de18041db86a88033001447a800d11a201d4008833f022621cc4e6899f129e2f0c4348991003224cc0198293133a22e40ea8025123200b401489268033001447a800d11a201d4008833f022621cc4e6899f129e0064493851f0085006600288f5001a234403a8011067e044c43989cd133e253c24b8323066207fc0fd8bc30f02219c4c68989023a01642fe801912ae014c036800100e2041a00cc00d11a217f424b800511ea004403a833f022621cc4e6897d01620c8c19881ff041a267c4a788710eca21a44c8878110ce262408e8059002e33f445c846904da006468f866500d1006628d854d0559003600288f500b2009c3698037129e003400c893300761acc2fb80308077001447a807500220c8c43989cd004e00343368037129e012c00c893310d226443698d0c803300dc4a7800d0cda009c35786f3008e1b4c008800511ea0c8c06b80ad09be13d4090893d124e251401d400d806e253c01386d3000a23d403a801900b2255c3778919007e16f426c800d126600b44938055080e2972006c019004e255c3778919000a23d402c803f1be600dc4a7861900f2011449380d901d21794006822104b222343428864808b006401389570dde246400288f500b200fc2de8037129e01e449384e9022d00fe01b894f12ae186401386d3000a23d403a801106461f3201bc0270da6001447a80750032016402688b903aa00fc49385f10d6613744398957139a1bbc01b8918807f0064008800511ea009c369804d1172) (ReplayFast.packedGroup 5 0x18933000e00044ac801306f62282001c007000a23d403a800300022564007895700220c8c00489270bda253c00581fb045a0cc44b9801d06ee2462005c0030002256400789570012249c2f6894f0bc223fc00089590006003c4ab8009124e17b459b400980022564003800511ea01d400185d5001e255c00883230a3a0dec1bb86c1114224640cb86f7004a22e42a685db129e175c5d6800903f60d0c10e4009800e000c2ea800112b2003c46e81f90cd1001e00288f500ea000c0008959001e255c008832311a217bc2fd85e3129e249c00385c7110622dc31d81fb0da6324a003c00300022564007895711a217ec49385e30bde253c00885d5117a108449e805b000a23d403a832300b224cc00386c10da60034467846f05f2002c2a987bf0f4e1de41f488d7004e041414781a3122622e407b827f03f6081c47f8009088a2d540a2400d800a23d403a801119ba0064450400780022564008800511ea02842948cdd1141000e0008959001a24cc00a800309b214742908507124e228449e8423000e0044080800112b2003c4ab800511ea01d4223801b0d26005a00dc10108e20c8c3cc87a112e62624562882910fe0a3c598851319fa347c167818513d1005e0008959001e111c00288f500ea27e44ab801106460cc44a6828f0f4e264467e8d1d1be219ec468400780220034499800112b2000c29088a10a0e24f400a800f12ae147449384d9000a23d402c8419049e203c41f87a1049a14ac03a8447169a25f434980c312e9000e0028011067e000c00383d307ba234400188a1002a001c0de83d3003600044ac800f12ae004400288f500ea1bdc36086270c2223ac30e84e702021064127880f14861aec4a7827b1bba1e841268b78800f00044ac89190236001447a800112b200344998015000601d400d801104d2008c4a78007180e005c21388991bb214dc05882ea802f001447a807500220c8c441890b0b8d001e00a800112b2000c011894f000a23d403a89191142006c0078957124e11c427e802f1172005c1a98417148e001a00bc00511ea00044ac800d12660054001800f12ae249c23888a1003601d427e802f117201041348023129e004419f807b1232109401086a701220fd43ef4003802a00044ac800f12ae000c373801e80070034499800112b20dec46880171172005400288f500220c8c01489190006072a014c00106f2256200bc015000225640078957000a23d400b87bf065e007a011c00112b2003c4ab800511ea01d422385c8802b00044ac800f12ae001447a801100ea005436988cf004622e401288a1004e1efc00b8696804f00440008959001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1809497 : (runProg 6 (evenMask 217) (s1809497,get4 s1809497 0) p1809497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h63 h92 h93 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u62 := (R (R (R Z4167 u63 63) u126 126) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s1809497 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,Z868,(R (R Z1735 u33 33) u38 38),Z2674⟩,⟨⟨(R u7 Z339 7),Z3877,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z992 u28 28),(R u102 Z2048 102),Z2887⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,Z1206,Z2243,Z3322⟩,⟨Z705,(R u92 Z1444 92),Z2469,Z3515⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,Z1799,Z2690⟩,⟨⟨(R u1 Z396 1),(R (R Z3959 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1091,Z2128,(R u57 Z3001 57)⟩,⟨⟨Z548,Z4108,Z548,Z548⟩,Z1233,Z2265,Z3375⟩,⟨(R u71 Z749 71),(R u62 Z1518 62),Z2553,Z3569⟩⟩,⟨⟨⟨Z161,Z3792,Z161,Z161⟩,Z919,Z1844,Z2760⟩,⟨⟨Z453,Z3984,Z453,Z453⟩,Z1127,Z2188,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u92 Z591 92),Z4148,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1353,(R u62 Z2341 62),Z3427⟩,⟨Z780,(R (R Z1579 u29 29) u63 63),Z2616,Z3616⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3837,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z958,(R u102 (R u101 Z1936 101) 102),(R (R Z2830 u39 39) u63 63)⟩,⟨⟨Z477,Z4017,Z477,Z477⟩,Z1182,Z2227,Z3281⟩,⟨Z671,(R u92 Z1427 92),(R (R Z2407 u39 39) u63 63),Z3477⟩,⟨Z803,Z1620,Z2653,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,Z876,Z1752,Z2678⟩,⟨⟨(R u7 Z343 7),Z3939,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 Z1004 92),Z2056,Z2907⟩,⟨⟨(R Z515 u3 3),Z4067,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1215,Z2253,Z3327⟩,⟨(R u7 Z716 7),(R u125 (R u93 Z1488 93) 125),Z2485,Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,Z901,Z1818,Z2695⟩,⟨⟨(R u65 Z415 65),Z3965,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1100,(R Z2138 u58 58),(R u57 Z3014 57)⟩,⟨⟨Z559,Z4132,Z559,Z559⟩,(R u57 Z1250 57),Z2269,Z3385⟩,⟨Z764,(R u93 Z1529 93),(R Z2563 u58 58),Z3575⟩⟩,⟨⟨⟨Z181,Z3816,Z181,Z181⟩,Z926,Z1858,(R u62 Z2768 62)⟩,⟨⟨Z457,Z3992,Z457,Z457⟩,(R u7 Z1137 7),Z2194,(R u62 (R (R Z3180 u58 58) u61 61) 62)⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z4153,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R Z1362 u28 28),(R Z2351 u38 38),Z3433⟩,⟨Z788,Z1584,Z2630,Z3620⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3859,(R u102 Z293 102),(R u102 Z293 102)⟩,Z970,(R u102 (R u101 Z1940 101) 102),(R (R (R Z2856 u103 103) u117 117) u127 127)⟩,⟨⟨Z481,Z4026,Z481,Z481⟩,Z1189,Z2231,Z3307⟩,⟨Z678,(R u92 Z1431 92),(R (R (R Z2434 u103 103) u109 109) u127 127),Z3488⟩,⟨(R u1 Z814 1),(R Z1632 u28 28),Z2657,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,Z880,(R u102 Z1756 102),Z2682⟩,⟨⟨(R u71 Z365 71),Z3943,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1024,(R u57 Z2074 57),Z2911⟩,⟨⟨Z523,Z4073,Z523,Z523⟩,Z1221,Z2257,Z3335⟩,⟨(R u7 Z725 7),Z1500,(R u57 Z2493 57),Z3545⟩⟩,⟨⟨⟨Z87,Z3778,Z87,Z87⟩,Z905,Z1830,(R u37 Z2703 37)⟩,⟨⟨Z440,Z3974,Z440,Z440⟩,Z1106,(R Z2143 u58 58),(R Z3073 u58 58)⟩,⟨⟨(R Z571 u28 28),Z4136,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2287 37),Z3395⟩,⟨Z770,Z1537,(R (R Z2588 u113 113) u122 122),Z3608⟩⟩,⟨⟨⟨Z185,Z3824,Z185,Z185⟩,(R Z938 u3 3),Z1868,Z2792⟩,⟨⟨Z462,(R (R Z3998 u63 63) u127 127),Z462,Z462⟩,(R u7 Z1148 7),(R Z2218 u105 105),(R u62 (R Z3184 u58 58) 62)⟩,⟨⟨(R u93 Z637 93),Z4158,(R u93 Z637 93),(R u93 Z637 93)⟩,(R Z1366 u28 28),(R u102 Z2373 102),Z3439⟩,⟨Z795,(R Z1604 u127 127),(R (R Z2644 u113 113) u123 123),Z3639⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3863,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z976,Z2028,Z2874⟩,⟨⟨Z485,Z4030,Z485,Z485⟩,Z1195,Z2235,(R (R Z3311 u126 126) u127 127)⟩,⟨Z685,(R u92 Z1435 92),Z2448,Z3500⟩,⟨Z833,(R u92 Z1651 92),Z2661,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3750,(R u1 Z41 1),(R u1 Z41 1)⟩,Z887,Z1773,Z2686⟩,⟨⟨Z386,Z3953,Z386,Z386⟩,(R u93 Z1054 93),Z2119,(R u57 Z2926 57)⟩,⟨⟨(R Z541 u67 67),(R (R Z4078 u63 63) u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1226,Z2261,Z3353⟩,⟨(R u71 Z740 71),Z1514,(R u57 Z2506 57),Z3563⟩⟩,⟨⟨⟨Z157,Z3784,Z157,Z157⟩,Z909,Z1836,(R Z2722 u61 61)⟩,⟨⟨Z446,(R (R Z3979 u63 63) u127 127),Z446,Z446⟩,Z1115,(R (R Z2167 u105 105) u122 122),(R (R Z3078 u28 28) u58 58)⟩,⟨⟨(R u92 Z582 92),Z4142,(R u92 Z582 92),(R u92 Z582 92)⟩,(R (R Z1314 u28 28) u58 58),Z2330,Z3412⟩,⟨Z775,Z1553,(R (R Z2592 u113 113) u122 122),Z3612⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3829,(R Z191 u67 67),(R Z191 u67 67)⟩,Z947,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z2806⟩,⟨⟨Z470,Z4011,Z470,Z470⟩,(R u71 Z1165 71),Z2223,(R u62 Z3277 62)⟩,⟨⟨Z663,(R (R Z4166 u63 63) u127 127),Z663,Z663⟩,(R u92 Z1423 92),Z2386,Z3458⟩,⟨Z799,Z1610,Z2649,Z3647⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3873,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z983,(R (R Z2032 u38 38) u39 39),Z2881⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,Z1200,Z2239,Z3317⟩,⟨Z701,(R u92 Z1439 92),Z2461,Z3509⟩,⟨(R (R Z859 u89 89) u113 113),Z1727,Z2665,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R u1 Z6 1),(R u1 Z6 1)⟩,Z869,(R (R Z1737 u33 33) u38 38),Z2675⟩,⟨⟨(R u7 Z340 7),Z3878,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z994 u28 28),(R u102 Z2051 102),Z2894⟩,⟨⟨Z509,Z4046,Z509,Z509⟩,Z1209,Z2250,Z3323⟩,⟨(R u7 Z710 7),(R u92 Z1445 92),Z2472,Z3519⟩⟩,⟨⟨⟨Z61,Z3757,Z61,Z61⟩,Z895,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2691⟩,⟨⟨(R u1 Z398 1),Z3960,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1094,Z2130,(R u57 Z3002 57)⟩,⟨⟨Z551,Z4109,Z551,Z551⟩,(R u57 Z1239 57),Z2266,Z3380⟩,⟨Z758,(R u62 Z1519 62),Z2554,Z3570⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3795,(R Z163 u3 3),(R Z163 u3 3)⟩,Z921,Z1847,(R u62 Z2762 62)⟩,⟨⟨Z454,Z3987,Z454,Z454⟩,Z1128,Z2191,(R u62 Z3173 62)⟩,⟨⟨(R u92 Z592 92),Z4149,(R u92 Z592 92),(R u92 Z592 92)⟩,Z1358,Z2342,Z3428⟩,⟨Z782,(R u93 Z1580 93),Z2618,Z3617⟩⟩,⟨⟨⟨Z287,Z3853,Z287,Z287⟩,Z961,(R u102 (R u101 Z1937 101) 102),(R (R Z2832 u39 39) u63 63)⟩,⟨⟨Z478,Z4019,Z478,Z478⟩,Z1183,Z2228,Z3282⟩,⟨Z675,(R u92 Z1428 92),(R (R Z2408 u39 39) u63 63),Z3479⟩,⟨Z804,(R Z1628 u28 28),Z2654,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,Z877,Z1753,Z2679⟩,⟨⟨(R u7 Z344 7),Z3940,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1016 92),Z2057,Z2908⟩,⟨⟨(R Z519 u3 3),Z4070,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1217,Z2254,Z3328⟩,⟨(R u7 Z719 7),(R u125 (R u93 Z1489 93) 125),Z2486,Z3530⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,Z902,Z1822,Z2696⟩,⟨⟨(R u65 Z418 65),Z3968,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1102,(R Z2140 u58 58),(R u57 Z3015 57)⟩,⟨⟨(R Z567 u28 28),Z4133,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1251 57),Z2272,Z3386⟩,⟨Z765,(R u93 Z1531 93),(R Z2565 u58 58),Z3577⟩⟩,⟨⟨⟨Z182,Z3818,Z182,Z182⟩,Z928,Z1865,(R u62 Z2771 62)⟩,⟨⟨Z459,Z3993,Z459,Z459⟩,(R u7 Z1139 7),Z2195,(R u62 (R (R Z3181 u58 58) u61 61) 62)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4154,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R Z1363 u28 28),(R u102 Z2366 102),Z3434⟩,⟨Z790,Z1585,Z2639,Z3632⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3860,(R u7 Z304 7),(R u7 Z304 7)⟩,Z971,(R u102 (R u101 Z1941 101) 102),(R (R (R Z2858 u103 103) u117 117) u127 127)⟩,⟨⟨Z482,Z4027,Z482,Z482⟩,Z1191,Z2232,Z3308⟩,⟨Z679,(R u92 Z1432 92),Z2435,Z3489⟩,⟨(R u1 Z821 1),(R u92 Z1637 92),Z2658,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,Z881,Z1758,Z2683⟩,⟨⟨(R u71 Z366 71),Z3945,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1047 u5 5) u29 29),(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,Z1222,Z2258,Z3336⟩,⟨(R u71 Z733 71),Z1511,(R u57 Z2497 57),Z3546⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,Z906,Z1831,(R u37 Z2706 37)⟩,⟨⟨Z441,Z3975,Z441,Z441⟩,Z1108,(R (R Z2164 u105 105) u122 122),(R (R Z3074 u28 28) u58 58)⟩,⟨⟨(R Z572 u28 28),(R (R Z4139 u63 63) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2294 37),Z3401⟩,⟨Z771,Z1538,(R (R Z2589 u113 113) u122 122),Z3609⟩⟩,⟨⟨⟨Z186,Z3825,Z186,Z186⟩,(R Z940 u3 3),Z1869,(R u102 Z2795 102)⟩,⟨⟨Z465,Z3999,Z465,Z465⟩,(R u7 Z1149 7),(R (R Z2219 u105 105) u123 123),Z3264⟩,⟨⟨Z652,(R (R Z4161 u63 63) u127 127),Z652,Z652⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2378 u109 109) u126 126),Z3446⟩,⟨Z796,Z1606,(R (R Z2646 u113 113) u123 123),Z3641⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3864,(R u71 Z320 71),(R u71 Z320 71)⟩,Z977,Z2029,Z2875⟩,⟨⟨Z486,Z4031,Z486,Z486⟩,Z1196,Z2236,(R (R Z3312 u126 126) u127 127)⟩,⟨Z691,(R u92 Z1436 92),Z2450,Z3501⟩,⟨(R u65 Z840 65),Z1656,Z2662,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3752,(R u1 Z42 1),(R u1 Z42 1)⟩,Z889,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2687⟩,⟨⟨Z387,Z3954,Z387,Z387⟩,(R u93 Z1060 93),Z2121,(R u57 Z2927 57)⟩,⟨⟨(R Z544 u67 67),Z4105,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1227,Z2262,Z3359⟩,⟨(R u71 Z742 71),(R u62 Z1515 62),Z2541,Z3564⟩⟩,⟨⟨⟨Z158,Z3786,Z158,Z158⟩,Z910,Z1840,Z2753⟩,⟨⟨Z450,Z3980,Z450,Z450⟩,Z1123,(R (R Z2168 u105 105) u122 122),(R u92 Z3096 92)⟩,⟨⟨(R u92 Z584 92),Z4143,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u92 Z1328 92),(R u62 Z2332 62),Z3415⟩,⟨Z776,Z1558,(R Z2593 u122 122),Z3613⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z3830,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,Z950,(R u102 (R u101 Z1932 101) 102),Z2807⟩,⟨⟨Z472,Z4013,Z472,Z472⟩,(R u71 Z1174 71),Z2224,(R u62 Z3278 62)⟩,⟨Z664,(R u92 Z1424 92),Z2389,Z3469⟩,⟨Z800,Z1614,Z2650,Z3651⟩⟩,⟨⟨⟨Z334,Z3874,Z334,Z334⟩,Z986,(R (R Z2033 u38 38) u39 39),Z2883⟩,⟨⟨Z497,Z4041,Z497,Z497⟩,Z1201,Z2240,Z3318⟩,⟨Z702,(R u92 Z1440 92),Z2462,Z3510⟩,⟨Z864,Z1728,Z2666,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3712,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z873,(R u102 Z1749 102),Z2676⟩,⟨⟨(R u7 Z341 7),Z3879,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z995 u28 28),(R u102 Z2052 102),Z2900⟩,⟨⟨Z512,Z4047,Z512,Z512⟩,Z1210,Z2251,Z3324⟩,⟨(R u7 Z713 7),(R u92 Z1446 92),Z2476,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2692⟩,⟨⟨(R u1 Z401 1),Z3962,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1097,Z2132,(R u57 Z3003 57)⟩,⟨⟨Z555,Z4110,Z555,Z555⟩,(R u57 Z1244 57),Z2267,Z3382⟩,⟨Z759,(R u62 Z1520 62),Z2560,Z3572⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3801,(R Z164 u3 3),(R Z164 u3 3)⟩,Z922,Z1848,(R u62 Z2764 62)⟩,⟨⟨Z455,Z3990,Z455,Z455⟩,Z1129,Z2192,(R u62 Z3178 62)⟩,⟨⟨Z594,Z4150,Z594,Z594⟩,Z1359,(R u62 Z2345 62),Z3430⟩,⟨Z785,(R u93 Z1581 93),Z2619,Z3618⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3854,(R u102 Z288 102),(R u102 Z288 102)⟩,(R Z964 u67 67),(R u102 (R u101 Z1938 101) 102),Z2839⟩,⟨⟨Z479,Z4022,Z479,Z479⟩,Z1184,Z2229,Z3283⟩,⟨Z676,(R u92 Z1429 92),Z2415,Z3483⟩,⟨Z809,(R Z1629 u28 28),Z2655,Z3660⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3718,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z878,Z1754,Z2680⟩,⟨⟨Z360,Z3941,Z360,Z360⟩,Z1019,(R u57 Z2067 57),Z2909⟩,⟨⟨Z520,Z4071,Z520,Z520⟩,Z1219,Z2255,Z3331⟩,⟨(R u7 Z722 7),(R u125 (R u93 Z1493 93) 125),Z2487,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R u65 Z70 65),(R u65 Z70 65)⟩,Z903,Z1824,Z2698⟩,⟨⟨(R u65 Z424 65),Z3972,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1103,(R Z2141 u58 58),(R Z3024 u63 63)⟩,⟨⟨(R Z569 u28 28),Z4134,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1288,Z2273,Z3388⟩,⟨Z768,(R u93 Z1532 93),(R Z2566 u58 58),Z3578⟩⟩,⟨⟨⟨Z183,Z3821,Z183,Z183⟩,Z932,Z1866,(R Z2776 u38 38)⟩,⟨⟨Z460,Z3994,Z460,Z460⟩,(R u7 Z1143 7),Z2196,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u93 Z628 93),Z4155,(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1364 u28 28),Z2368,Z3436⟩,⟨Z791,(R u93 Z1590 93),(R (R Z2641 u113 113) u123 123),Z3633⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3861,(R u7 Z305 7),(R u7 Z305 7)⟩,Z973,(R u102 Z1957 102),Z2859⟩,⟨⟨Z483,Z4028,Z483,Z483⟩,Z1193,Z2233,Z3309⟩,⟨Z680,(R u92 Z1433 92),Z2437,Z3491⟩,⟨(R u1 Z827 1),(R u92 Z1638 92),Z2659,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,Z882,(R Z1762 u97 97),Z2684⟩,⟨⟨(R u71 Z367 71),Z3951,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1049 u5 5) u29 29),(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨⟨Z535,Z4075,Z535,Z535⟩,Z1223,Z2259,Z3337⟩,⟨(R u71 Z736 71),Z1512,(R u57 Z2499 57),Z3547⟩⟩,⟨⟨⟨Z155,Z3782,Z155,Z155⟩,Z907,Z1833,(R u37 Z2710 37)⟩,⟨⟨Z443,Z3976,Z443,Z443⟩,Z1113,(R Z2165 u105 105),(R (R Z3075 u28 28) u58 58)⟩,⟨⟨(R u92 Z575 92),Z4140,(R u92 Z575 92),(R u92 Z575 92)⟩,(R (R Z1312 u28 28) u58 58),(R Z2299 u61 61),Z3403⟩,⟨Z772,Z1540,(R Z2590 u113 113),Z3610⟩⟩,⟨⟨⟨Z187,Z3827,Z187,Z187⟩,(R Z943 u3 3),Z1870,(R u102 Z2798 102)⟩,⟨⟨Z467,Z4000,Z467,Z467⟩,(R u71 Z1161 71),(R (R Z2220 u105 105) u123 123),(R u62 Z3275 62)⟩,⟨⟨Z653,Z4162,Z653,Z653⟩,(R u92 Z1421 92),Z2382,Z3454⟩,⟨Z797,Z1608,Z2647,Z3644⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,Z980,Z2030,Z2878⟩,⟨⟨Z490,(R (R Z4033 u63 63) u127 127),Z490,Z490⟩,Z1197,Z2237,(R (R Z3313 u126 126) u127 127)⟩,⟨Z696,(R u92 Z1437 92),Z2458,Z3506⟩,⟨(R u65 Z843 65),Z1712,Z2663,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,Z891,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2688⟩,⟨⟨(R u1 Z389 1),Z3955,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1076,Z2124,(R u57 Z2928 57)⟩,⟨⟨Z546,Z4106,Z546,Z546⟩,Z1228,Z2263,Z3372⟩,⟨(R u71 Z745 71),(R u62 Z1516 62),Z2547,Z3566⟩⟩,⟨⟨⟨Z159,Z3789,Z159,Z159⟩,Z914,Z1842,(R u62 Z2755 62)⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,Z1124,Z2170,(R u92 Z3097 92)⟩,⟨⟨(R u92 Z586 92),(R (R Z4146 u63 63) u127 127),(R u92 Z586 92),(R u92 Z586 92)⟩,(R (R Z1339 u89 89) u122 122),(R u62 Z2335 62),Z3417⟩,⟨Z777,Z1559,Z2594,Z3614⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z3833,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z952,(R u102 (R u101 Z1933 101) 102),Z2810⟩,⟨⟨Z473,Z4014,Z473,Z473⟩,(R u71 Z1175 71),Z2225,(R u62 Z3279 62)⟩,⟨Z665,(R u92 Z1425 92),Z2395,Z3471⟩,⟨Z801,Z1615,Z2651,Z3652⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,Z989,(R (R Z2034 u38 38) u39 39),Z2884⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,Z1202,Z2241,Z3319⟩,⟨Z703,(R u92 Z1441 92),Z2463,Z3512⟩,⟨Z865,Z1732,Z2667,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,(R u102 Z1750 102),Z2677⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z996 u28 28),Z2054,Z2906⟩,⟨⟨(R Z514 u3 3),(R (R Z4049 u63 63) u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1212,Z2252,Z3326⟩,⟨(R u7 Z714 7),(R u93 Z1487 93),Z2484,Z3527⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,Z899,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2693⟩,⟨⟨Z410,Z3963,Z410,Z410⟩,Z1098,Z2135,(R u57 Z3013 57)⟩,⟨⟨Z557,(R (R Z4113 u63 63) u127 127),Z557,Z557⟩,(R u57 Z1245 57),Z2268,Z3384⟩,⟨Z761,(R u93 Z1528 93),(R Z2562 u58 58),Z3574⟩⟩,⟨⟨⟨Z178,Z3810,Z178,Z178⟩,Z924,Z1850,Z2766⟩,⟨⟨Z456,Z3991,Z456,Z456⟩,(R u7 Z1135 7),Z2193,(R u62 (R (R Z3179 u58 58) u61 61) 62)⟩,⟨⟨Z599,(R (R Z4152 u63 63) u127 127),Z599,Z599⟩,Z1360,(R u62 Z2348 62),Z3432⟩,⟨Z787,(R u93 Z1582 93),Z2620,Z3619⟩⟩,⟨⟨⟨Z290,Z3858,Z290,Z290⟩,(R Z968 u67 67),(R u102 (R u101 Z1939 101) 102),(R (R (R Z2853 u103 103) u117 117) u127 127)⟩,⟨⟨Z480,Z4025,Z480,Z480⟩,Z1187,Z2230,Z3284⟩,⟨Z677,(R u92 Z1430 92),(R (R (R Z2432 u103 103) u109 109) u127 127),Z3486⟩,⟨Z811,(R Z1631 u28 28),Z2656,Z3661⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,Z879,(R u102 Z1755 102),Z2681⟩,⟨⟨(R u71 Z362 71),Z3942,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,(R u57 Z2070 57),Z2910⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,Z1220,Z2256,Z3333⟩,⟨(R u7 Z723 7),(R u93 (R Z1494 u89 89) 93),(R u57 Z2490 57),Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,Z1825,Z2699⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3973,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1105,(R Z2142 u58 58),Z3052⟩,⟨⟨(R Z570 u28 28),Z4135,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1305,(R u37 Z2278 37),Z3390⟩,⟨Z769,(R u93 Z1534 93),(R Z2567 u58 58),Z3579⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,Z935,Z1867,(R u102 Z2791 102)⟩,⟨⟨Z461,Z3995,Z461,Z461⟩,(R u7 Z1146 7),(R (R Z2217 u105 105) u123 123),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R u93 Z631 93),(R (R Z4157 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,(R Z1365 u28 28),(R u102 Z2370 102),Z3437⟩,⟨Z794,(R u93 Z1591 93),(R (R Z2642 u113 113) u123 123),Z3635⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3862,(R u7 Z314 7),(R u7 Z314 7)⟩,Z974,Z2011,Z2871⟩,⟨⟨Z484,Z4029,Z484,Z484⟩,Z1194,Z2234,Z3310⟩,⟨Z682,(R u92 Z1434 92),Z2439,Z3495⟩,⟨(R u1 Z828 1),(R u92 Z1650 92),Z2660,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,Z884,Z1765,Z2685⟩,⟨⟨(R u71 Z368 71),Z3952,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u93 Z1051 93),Z2117,(R u57 Z2922 57)⟩,⟨⟨(R Z540 u67 67),Z4076,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1224,Z2260,Z3339⟩,⟨(R u71 Z739 71),(R u62 Z1513 62),(R u57 Z2503 57),Z3550⟩⟩,⟨⟨⟨Z156,Z3783,Z156,Z156⟩,Z908,Z1834,(R u37 Z2712 37)⟩,⟨⟨Z444,Z3977,Z444,Z444⟩,Z1114,(R (R Z2166 u105 105) u122 122),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R u92 Z578 92),Z4141,(R u92 Z578 92),(R u92 Z578 92)⟩,(R Z1313 u58 58),Z2329,Z3408⟩,⟨Z774,Z1543,(R (R Z2591 u113 113) u122 122),Z3611⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3828,(R Z188 u67 67),(R Z188 u67 67)⟩,Z944,(R u37 Z1885 37),(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z469,Z4010,Z469,Z469⟩,(R u71 Z1163 71),(R (R Z2222 u105 105) u123 123),(R u62 Z3276 62)⟩,⟨⟨Z662,(R (R Z4164 u63 63) u127 127),Z662,Z662⟩,(R u92 Z1422 92),Z2383,Z3456⟩,⟨Z798,Z1609,Z2648,Z3645⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,Z982,Z2031,Z2880⟩,⟨⟨Z493,Z4035,Z493,Z493⟩,Z1199,Z2238,(R (R Z3314 u126 126) u127 127)⟩,⟨Z699,(R u92 Z1438 92),Z2460,Z3508⟩,⟨(R u65 Z849 65),Z1726,Z2664,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3755,(R u1 Z44 1),(R u1 Z44 1)⟩,Z892,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2689⟩,⟨⟨(R u1 Z395 1),Z3956,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1087,Z2126,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z547,Z4107,Z547,Z547⟩,Z1229,Z2264,Z3373⟩,⟨(R u71 Z746 71),Z1517,Z2548,Z3568⟩⟩,⟨⟨⟨Z160,Z3791,Z160,Z160⟩,Z917,Z1843,(R u62 Z2758 62)⟩,⟨⟨Z452,Z3982,Z452,Z452⟩,Z1126,Z2179,(R u92 Z3098 92)⟩,⟨⟨Z587,Z4147,Z587,Z587⟩,Z1341,(R u62 Z2339 62),Z3425⟩,⟨Z778,(R (R Z1577 u29 29) u63 63),Z2615,Z3615⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z3835,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,Z956,(R u102 (R u101 Z1934 101) 102),Z2813⟩,⟨⟨Z476,(R (R Z4016 u63 63) u127 127),Z476,Z476⟩,Z1177,Z2226,(R u62 Z3280 62)⟩,⟨Z668,(R u92 Z1426 92),(R (R Z2406 u39 39) u63 63),Z3472⟩,⟨Z802,Z1616,Z2652,Z3653⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3876,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z991 u28 28),(R (R Z2035 u38 38) u39 39),Z2885⟩,⟨⟨Z500,Z4043,Z500,Z500⟩,Z1205,Z2242,Z3321⟩,⟨Z704,(R u92 Z1443 92),Z2465,Z3514⟩,⟨Z866,(R (R Z1734 u33 33) u38 38),Z2670,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1809497 ok1809497)
