import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369446043676) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 14564237449) (lf 9445818464107210014928)) (node (node (lf 253969) (lf 105565330604086) (lf 253969) (lf 253969)) (lf 90671650296583557193433100) (lf 121510599237781) (lf 3195139)) (node (node (lf 99516339626117) (lf 125358553464916) (lf 99516339626117) (lf 99516339626117)) (lf 3959840803) (lf 14832738461) (lf 3244351)) (node (lf 6375612447) (lf 35738356244511) (lf 130857387475110) (lf 3441009))) (node (node (node (lf 872488965) (lf 94569274638376) (lf 872488965) (lf 872488965)) (lf 6641602578041397330052) (lf 6241755205) (lf 13651122103079349665842)) (node (node (lf 5435957261) (lf 14362001466) (lf 5435957261) (lf 5435957261)) (lf 7449600047) (lf 118761685827734) (lf 3260687)) (node (node (lf 118208171548823) (lf 126459138850916) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730988573316399126) (lf 53332690018385) (lf 3195211)) (node (lf 35736342749213) (lf 4362477601) (lf 16712016101) (lf 3473791))) (node (node (node (lf 319495) (lf 11275321384) (lf 319495) (lf 319495)) (lf 100617059360931) (lf 1712335) (lf 140754200363224)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 16711885015) (lf 3178785)) (node (lf 119307817394327) (lf 4362412057) (lf 7181475939) (lf 3539287)) (node (lf 88521223381137) (lf 680003) (lf 59930162339885) (lf 14228185172))) (node (node (node (lf 10268844169) (lf 100067638165556) (lf 10268844169) (lf 10268844169)) (lf 1044931881915957412) (lf 16174948497) (lf 2105473)) (node (node (lf 29139004465157) (lf 14228774996) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833321) (lf 6107586587) (lf 3178801)) (node (lf 1286173) (lf 35738221977629) (lf 1062977070777794724) (lf 3457381)) (node (lf 3422871587) (lf 125908377247941) (lf 69826438324271) (lf 98966247473176)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469457948) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499043) (lf 972891882010476680) (lf 9445818464106941382832)) (node (node (lf 9961593105864873607174) (lf 116560447045686) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304007577765) (lf 118761551593620) (lf 3326211)) (node (node (lf 6641530511650192507012) (lf 14228111444) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094074917) (lf 69825498701915) (lf 3440961)) (node (lf 86441664369572614550798358) (lf 69823216705591) (lf 62129454243881) (lf 3359091))) (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 15906513101) (lf 8523800679)) (node (node (lf 5436088337) (lf 16107044922) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 53332287348821) (lf 3162391)) (node (node (lf 118209782210711) (lf 131956831289446) (lf 118209782210711) (lf 118209782210711)) (lf 12752183446) (lf 106390194929471084095471648) (lf 3211601)) (node (lf 53328528777241) (lf 141300197744817) (lf 136905372803241) (lf 10201653272))) (node (node (node (lf 1368199) (lf 105564659515436) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 1712209) (lf 1941725)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 136904298930389) (lf 3260711)) (node (lf 972865490711134356) (lf 34638576050203) (lf 1876069) (lf 3539291)) (node (lf 123708011454621) (lf 1613893) (lf 16175177901) (lf 15033491552))) (node (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (lf 1044931881915941000) (lf 6107603027) (lf 70926084087873)) (node (node (lf 86321931657363) (lf 15034081376) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 53332555816989) (lf 3473717)) (node (lf 85835946946058649289785356) (lf 106115557138589) (lf 108203214782563847118798918) (lf 3408231)) (node (lf 11476983971) (lf 12027664488512300269574) (lf 131957436039342) (lf 10201096216)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 1044953874766004360) (lf 958547)) (node (node (lf 1695889) (lf 126456051843126) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 48934106488855) (lf 3482023)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (lf 12617949348) (lf 69825364451415) (lf 3178821)) (node (lf 10671579287) (lf 69823216672799) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 10000375941) (lf 13892911144) (lf 10000375941) (lf 10000375941)) (lf 88858040197222780681601030) (lf 15906611405) (lf 7986798647)) (node (node (lf 10805715085) (lf 13087801408) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 1549291054346977304) (lf 3424537)) (node (node (lf 1253401) (lf 16107159664) (lf 1253401) (lf 1253401)) (lf 3691421737) (lf 141302345375905) (lf 3424597)) (node (lf 53328528744465) (lf 869299194305052832) (lf 13355938164705535475754) (lf 12080021511))) (node (node (node (lf 22541129293829) (lf 116559775957036) (lf 22541129293829) (lf 22541129293829)) (lf 89464347790445215167578120) (lf 12396644407632502292496) (lf 17248788669)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 91880723694654925561987088) (lf 136903762026649) (lf 3408169)) (node (lf 1269787) (lf 1548349) (lf 107598678058756990325784612) (lf 3408225)) (node (lf 123708011454609) (lf 11953868503918561476612) (lf 1080994217999302828) (lf 16107233392))) (node (node (node (lf 86321394720901) (lf 117659824472116) (lf 86321394720901) (lf 86321394720901)) (lf 58827831877675) (lf 1744981) (lf 17248952545)) (node (node (lf 117108525670547) (lf 16107044943) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 53332555702301) (lf 3424567)) (node (lf 103914386137229) (lf 12953559197) (lf 108203214782563297027211302) (lf 3539303)) (node (lf 55528357404707) (lf 14564253893) (lf 62129454063665) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 1679555) (lf 974899)) (node (node (lf 1695903) (lf 12885426234) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 103367511432038389123694614) (lf 3178761)) (node (node (lf 87421443301523) (lf 126458870415456) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 123160269275294) (lf 3260743)) (node (lf 14966579351) (lf 105565935485086) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 663631) (lf 17181909224)) (node (node (lf 14026940553) (lf 117660629778496) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 119311441764505) (lf 3391773)) (node (lf 88520954929301) (lf 3691323417) (lf 9445746397716005126304) (lf 3359063)) (node (lf 106113677910173) (lf 1153027620231053472) (lf 59930565189677) (lf 12885426183))) (node (node (node (lf 92919001325701) (lf 126455380754476) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824393) (lf 14027432081) (lf 14093889002893308969022)) (node (node (lf 46732801122323) (lf 2031811) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 16711884953) (lf 3440941)) (node (lf 10404224882845128286226) (lf 33539064504365) (lf 129757943210180) (lf 3539297)) (node (lf 8265006124671490523280) (lf 13758931077) (lf 69826572574823) (lf 1106046))) (node (node (node (lf 112711552966797) (lf 131953475846196) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318601250) (lf 102762974726248130400632852) (lf 141303956119745)) (node (node (lf 117108525703317) (lf 1032271) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 15101304989) (lf 3359035)) (node (lf 8117414157133615890572) (lf 864795044384964764) (lf 130857454854310) (lf 3285391)) (node (lf 55528894308389) (lf 15638077639) (lf 111225898279995991730552880) (lf 126454038577176))))) (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (lf 95119098552483) (lf 15637979273) (lf 9445818464107210014896)) (node (node (lf 385041) (lf 13087719478) (lf 385041) (lf 385041)) (lf 90673421238059478307651620) (lf 120960776315076) (lf 3219847)) (node (node (lf 117108525670533) (lf 126458065109076) (lf 117108525670533) (lf 117108525670533)) (lf 3959840787) (lf 1008927826794610844) (lf 3350935)) (node (lf 6375596059) (lf 69823350956091) (lf 1908841) (lf 3457393))) (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 8412490009117514285188) (lf 5167947789) (lf 7852564565)) (node (node (lf 2214731785) (lf 15033172026) (lf 2214731785) (lf 2214731785)) (lf 91277957943850287122169894) (lf 999917878962077846) (lf 3326223)) (node (node (lf 118209782161559) (lf 131956697071716) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 53332287299617) (lf 3244363)) (node (lf 53328528793625) (lf 96718788228421268288176160) (lf 136904835899561) (lf 3506559))) (node (node (node (lf 581639) (lf 98967589650476) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 1695943) (lf 2105581)) (node (node (lf 1204243) (lf 16644571200) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 14564384921) (lf 3359011)) (node (lf 119307280490633) (lf 1405152774043533336) (lf 6778806307) (lf 3178841)) (node (lf 106113677893785) (lf 811075) (lf 16175177957) (lf 14362001415))) (node (node (node (lf 11342585993) (lf 12080070708) (lf 11342585993) (lf 11342585993)) (lf 8560081976655523119240) (lf 132506252353681) (lf 70927023743073)) (node (node (lf 46731190509573) (lf 14362001487) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 12765570287955625000986) (lf 3260721)) (node (lf 18143888236557) (lf 35738221912093) (lf 1892455) (lf 3506533)) (node (lf 87650737709102135901454371) (lf 125908377182341) (lf 69826438291503) (lf 100065759117336)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 125905692565667) (lf 1044949476048404616) (lf 9445818463007429755056)) (node (node (lf 1187975) (lf 117659958689846) (lf 1187975) (lf 1187975)) (lf 130304812916909) (lf 120960574849172) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 123159664394326) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93091568025196665124454420) (lf 69825498701911) (lf 3506497)) (node (lf 10805829783) (lf 69823216705583) (lf 62129454227497) (lf 3391859))) (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 14832738501) (lf 8523800663)) (node (node (lf 5436219409) (lf 2031674) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 48934106603545) (lf 3211543)) (node (node (lf 6715326495144419672198) (lf 16644882534) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282282134) (lf 106390194929471083827036192) (lf 3244369)) (node (lf 35736342732817) (lf 141300197744801) (lf 16175145129) (lf 11274616839))) (node (node (node (lf 1630343) (lf 13087637548) (lf 1630343) (lf 1630343)) (lf 8486322024707295297670) (lf 62128917192781) (lf 1941693)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 123709622493337) (lf 3309863)) (node (lf 972861642219094152) (lf 11584834534455804051498) (lf 107598678076773038304280644) (lf 3277151)) (node (lf 106113677861009) (lf 55531042086981) (lf 15906676941) (lf 15301927012))) (node (node (node (lf 24740957921293) (lf 12080242740) (lf 24740957921293) (lf 24740957921293)) (lf 1400875) (lf 5704933395) (lf 17249018097)) (node (node (lf 99516071190675) (lf 15301640271) (lf 99516071190675) (lf 99516071190675)) (lf 132503030800529) (lf 51133398294557) (lf 3506485)) (node (lf 85837127663781805736280084) (lf 12953559221) (lf 108203214782563847118798886) (lf 3424615)) (node (lf 93469629776035) (lf 12027736546106338197510) (lf 131407076245678) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 876635) (lf 958515)) (node (node (lf 1302663) (lf 131953610063926) (lf 1302663) (lf 1302663)) (lf 8707709976289488486540) (lf 103367511432038939215151174) (lf 3514795)) (node (node (lf 47832447049751) (lf 16644751446) (lf 47832447049751) (lf 47832447049751)) (lf 12617949332) (lf 69825364418591) (lf 3227973)) (node (lf 12819095707) (lf 96114251522628260181950494) (lf 16175145191) (lf 3187075))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 14832738445) (lf 7986667575)) (node (node (lf 11879456909) (lf 12885549120) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 123709622509781) (lf 3473689)) (node (node (lf 1677910037) (lf 2031742) (lf 1677910037) (lf 1677910037)) (lf 3691421721) (lf 9445746397716005191888) (lf 3473749)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 1941613) (lf 12080701492))) (node (node (node (lf 22541666230281) (lf 117659287601196) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824421) (lf 12396716465226540220432) (lf 140753327849660)) (node (node (lf 46730922074131) (lf 16107044931) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 16711950553) (lf 3424553)) (node (lf 32437673631771) (lf 35738222026805) (lf 107598678076771388835266596) (lf 3440993)) (node (lf 8264866511433774596240) (lf 11953940561512599404548) (lf 1957999) (lf 2031623))) (node (node (node (lf 95117487743109) (lf 123157382692916) (lf 95117487743109) (lf 95117487743109)) (lf 58827831894059) (lf 51132995510293) (lf 17248952513)) (node (node (lf 117110136283283) (lf 16107823216) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497320592) (lf 51132995575837) (lf 3522871)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 128108608413863) (lf 3457387)) (node (lf 55528894275619) (lf 15637995717) (lf 111225898279995991999184976) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 131951865233436) (lf 1597603) (lf 1597603)) (lf 99517413499013) (lf 13826097346) (lf 811091)) (node (node (lf 1695919) (lf 1597498) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 122060287959238) (lf 3162383)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 4228309031) (lf 122609909481630) (lf 3293511)) (node (lf 14966841503) (lf 105015575691422) (lf 15638257833) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 647239) (lf 17181909208)) (node (node (lf 11879587985) (lf 123158187999296) (lf 11879587985) (lf 11879587985)) (lf 62125695688749) (lf 15101272279) (lf 3440925)) (node (lf 84122774184073) (lf 4362510377) (lf 9445746397715736690848) (lf 3408215)) (node (lf 106113677910169) (lf 1153027620096835744) (lf 62129722662989) (lf 12886007872))) (node (node (node (lf 10268778629) (lf 131952938975276) (lf 10268778629) (lf 10268778629)) (lf 128104984289447) (lf 132506252353741) (lf 14093889002893308837950)) (node (node (lf 29139004497941) (lf 1032259) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 9150593986187843240088) (lf 3457325)) (node (lf 10404368998033204142098) (lf 33539064504349) (lf 129757943210148) (lf 3375461)) (node (lf 1335331) (lf 15369674949) (lf 62129856897071) (lf 85772107743256))) (node (node (node (lf 774704907479523460) (lf 16644472884) (lf 774704907479523460) (lf 774704907479523460)) (lf 11678343330) (lf 102762974708232082422267924) (lf 1157561459784024256)) (node (node (lf 99516071190661) (lf 1695870) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 14832804045) (lf 3391803)) (node (lf 1302559) (lf 1564735) (lf 1071984270166769830) (lf 3342703)) (node (lf 55528088969221) (lf 15638143175) (lf 111225898279994892218925104) (lf 131951596797976))))) (node (node (node (node (node (lf 286725) (lf 98966515908636) (lf 286725) (lf 286725)) (lf 99517145063587) (lf 15638143185) (lf 8892402629997261095088)) (node (node (lf 647185) (lf 12214460470) (lf 647185) (lf 647185)) (lf 90673421238057828838834188) (lf 990910679573102740) (lf 3227907)) (node (node (lf 117110136348821) (lf 131955623329876) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 1826911) (lf 3375425)) (node (lf 6375596055) (lf 69823350956087) (lf 62129454243941) (lf 3482023))) (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 14027432133) (lf 7852564533)) (node (node (lf 3288473609) (lf 15301640250) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 122060220711062) (lf 3408145)) (node (node (lf 100615985488019) (lf 16644866148) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 106390194929471084095537232) (lf 3342667)) (node (lf 53330676293663) (lf 106115691421873) (lf 15638241449) (lf 3539327))) (node (node (node (lf 1122439) (lf 100067101294636) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 1827023) (lf 2105565)) (node (node (lf 1543675923) (lf 12885934144) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 136903762043033) (lf 3457315)) (node (lf 720660063086346376) (lf 1405158271735889944) (lf 7181492323) (lf 3342681)) (node (lf 123705863938201) (lf 1614019) (lf 132507057823949) (lf 14362402902))) (node (node (node (lf 11342651529) (lf 105565196386356) (lf 11342651529) (lf 11342651529)) (lf 1044928033423917192) (lf 8855446076609906966672) (lf 70927023743041)) (node (node (lf 46732801187861) (lf 14362992726) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 1810525) (lf 3375413)) (node (lf 15944730714125) (lf 33538661785629) (lf 57731273482311) (lf 3539301)) (node (lf 11208532131) (lf 8412670172895966150788) (lf 110620845065368920025317422) (lf 10201022488)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 125906229436579) (lf 1044953874094915720) (lf 974965)) (node (node (lf 1302673) (lf 123157516910646) (lf 1302673) (lf 1302673)) (lf 103915460010125) (lf 1761367) (lf 3416479)) (node (node (lf 7822230220957683957892) (lf 125358687682646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 53332690001951) (lf 3522881)) (node (lf 12819112095) (lf 69823216705567) (lf 136904835916005) (lf 3424627))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 15906480325) (lf 8523800631)) (node (node (lf 82209907429036952849055752) (lf 1032250) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226795) (lf 53332287348761) (lf 3227927)) (node (node (lf 7895918115861830975622) (lf 15436071014) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 106390194929469984315408416) (lf 3375445)) (node (lf 53328528777233) (lf 106115557105825) (lf 16712016041) (lf 11275395112))) (node (node (node (lf 1122313) (lf 11543371820) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 53331750395921) (lf 1810621)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 62125695639569) (lf 16711885013) (lf 3326247)) (node (lf 972865490711134344) (lf 11584834534455804051482) (lf 107598678076773038304280612) (lf 3318163)) (node (lf 123705863905425) (lf 46734412128261) (lf 15906676909) (lf 15436144742))) (node (node (node (lf 24740957888517) (lf 13893009460) (lf 24740957888517) (lf 24740957888517)) (lf 32438747504683) (lf 6107619411) (lf 17249018081)) (node (node (lf 117108257235091) (lf 15302516836) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607889) (lf 53332555767885) (lf 3522869)) (node (lf 85837127663781805736230924) (lf 106115557073053) (lf 108203214755541699262988326) (lf 3457383)) (node (lf 1351717) (lf 15503909063) (lf 1974385) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 12175328519692063703106) (lf 974947)) (node (node (lf 1433735) (lf 16644489270) (lf 1433735) (lf 1433735)) (lf 8707709976289488437388) (lf 103367511432038939215151126) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 14362329174) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148048020) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 14966579355) (lf 106115691372719) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 96218610196643) (lf 15906480269) (lf 141303956185305)) (node (node (lf 10805715081) (lf 13893107776) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 14564384981) (lf 3195163)) (node (lf 2214797335) (lf 4362526761) (lf 8302034753247350751392) (lf 3490133)) (node (lf 87045020344130017658339344) (lf 1153027620231151776) (lf 62129722712165) (lf 12214919222))) (node (node (node (lf 9740061023700435124228) (lf 123156845821996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 92919941079177) (lf 15101206733) (lf 70927023726655)) (node (node (lf 29139004465171) (lf 16107724912) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 15101272217) (lf 3195179)) (node (lf 32437539397651) (lf 35738222026797) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 8265006124671624773784) (lf 14295867589) (lf 62129856929895) (lf 2031751))) (node (node (node (lf 112710479126669) (lf 125356405981236) (lf 112710479126669) (lf 112710479126669)) (lf 58827831861283) (lf 102762974726248130400632900) (lf 17248821441)) (node (node (lf 86321931657349) (lf 2031695) (lf 86321931657349) (lf 86321931657349)) (lf 3691421747) (lf 15101305045) (lf 3178809)) (node (lf 8117414157133615939732) (lf 12685058221) (lf 131407143297191) (lf 3539307)) (node (lf 29140078370853) (lf 13356277897) (lf 111225898279995991999184944) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 16644276252) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229502117) (lf 5436448837) (lf 811059)) (node (node (lf 927837191354318982) (lf 1695802) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 999917878962077846) (lf 3211535)) (node (node (lf 118207768879251) (lf 16644833376) (lf 118207768879251) (lf 118207768879251)) (lf 4228309015) (lf 1843297) (lf 3342663)) (node (lf 1318945) (lf 1581121) (lf 16175145189) (lf 3408255))) (node (node (node (lf 73735) (lf 131952670539816) (lf 73735) (lf 73735)) (lf 127005338443943) (lf 778319) (lf 16712007896)) (node (node (lf 14027071633) (lf 125357211287616) (lf 14027071633) (lf 14027071633)) (lf 62125695688745) (lf 136904298930391) (lf 3522845)) (node (lf 119307280507029) (lf 4362510361) (lf 9445746396616225063072) (lf 3424599)) (node (lf 123705863954585) (lf 565315) (lf 62129722662957) (lf 1597575))) (node (node (node (lf 11342520453) (lf 16644407340) (lf 11342520453) (lf 11342520453)) (lf 128104984289445) (lf 16175079633) (lf 14093889002892771967038)) (node (node (lf 46731190542357) (lf 1597566) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 6376104027) (lf 3522861)) (node (lf 10404369013426501148690) (lf 33539064438813) (lf 127558718357668) (lf 3391845)) (node (lf 2617548835) (lf 14295801989) (lf 69826572574767) (lf 92369177608216))) (node (node (node (lf 918820095555379332) (lf 12080627764) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 102762974726246480931749908) (lf 3162371)) (node (node (lf 117108257235077) (lf 117661971955796) (lf 117108257235077) (lf 117108257235077)) (lf 3959873587) (lf 121510330736797) (lf 3440955)) (node (lf 2214846487) (lf 35738356244535) (lf 127558852591782) (lf 3375473)) (node (lf 55528894341157) (lf 14564253833) (lf 141303419363565) (lf 16644243480))))) (node (node (node (node (node (lf 548869) (lf 100066027552796) (lf 548869) (lf 548869)) (lf 125905424130211) (lf 1044953874766020804) (lf 9445818464107209818288)) (node (node (lf 647215) (lf 13893025846) (lf 647215) (lf 647215)) (lf 90673421238059478307602444) (lf 120960776315028) (lf 3252619)) (node (node (lf 117110136283269) (lf 16644735060) (lf 117110136283269) (lf 117110136283269)) (lf 3557187605) (lf 53332690034775) (lf 3408193)) (node (lf 6375858207) (lf 69823350956079) (lf 57731273498665) (lf 3506545))) (node (node (node (lf 4630585349) (lf 11274764328) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 14832771277) (lf 7852433461)) (node (node (lf 5435957257) (lf 15435874362) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 1777753) (lf 3490065)) (node (node (lf 118209782145171) (lf 15301853284) (lf 118209782145171) (lf 118209782145171)) (lf 12752183462) (lf 106390194929471084095537184) (lf 3178833)) (node (lf 35736342732825) (lf 106115691421857) (lf 16712081641) (lf 10200743943))) (node (node (node (lf 1237127) (lf 11543199788) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 1958095) (lf 2105533)) (node (node (lf 1812127763) (lf 1695939) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 15101272277) (lf 3211559)) (node (lf 7969714099905612644488) (lf 1405158271601672216) (lf 6913024035) (lf 3359067)) (node (lf 106113677893777) (lf 1630403) (lf 16175177933) (lf 15033171975))) (node (node (node (lf 6198790635083801870468) (lf 12080144436) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915957384) (lf 5839167571) (lf 70927023611969)) (node (node (lf 46732801122309) (lf 15033172047) (lf 46732801122309) (lf 46732801122309)) (lf 106114751733905) (lf 53332555817045) (lf 3424565)) (node (lf 51129237069845) (lf 106115557138605) (lf 61029808365639) (lf 3359079)) (node (lf 11476967587) (lf 1630279) (lf 132507192058031) (lf 105563317338136)))) (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 1044953874766020744) (lf 958563)) (node (node (lf 1433745) (lf 125356540198966) (lf 1433745) (lf 1433745)) (lf 6936768500368374268044) (lf 48934106587207) (lf 3449251)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 69825498701855) (lf 3547567)) (node (lf 14966595743) (lf 69823216672815) (lf 15638257893) (lf 3252619))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 13758931085) (lf 7986798679)) (node (node (lf 9731940489) (lf 12885450816) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 53332287332377) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 16644964464) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362526773) (lf 141302345490593) (lf 3391829)) (node (lf 53330676293661) (lf 141300197630113) (lf 7449976939) (lf 11543830572))) (node (node (node (lf 13745036271621) (lf 13892943916) (lf 13745036271621) (lf 13745036271621)) (lf 3288670245) (lf 62128917192721) (lf 17248919741)) (node (node (lf 84672462880915) (lf 15302418532) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446929) (lf 14564368537) (lf 3375401)) (node (lf 972865490711117960) (lf 11584825526706189451290) (lf 107598382910851810972958756) (lf 3375457)) (node (lf 123708011454617) (lf 55531042021381) (lf 15906480301) (lf 16107044871))) (node (node (node (lf 42334217805837) (lf 116560312827956) (lf 42334217805837) (lf 42334217805837)) (lf 32438613270563) (lf 5839151123) (lf 17249018049)) (node (node (lf 99516339626131) (lf 15436734566) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 53332555767837) (lf 3359031)) (node (lf 121506840682645) (lf 12953559213) (lf 108203214782563847118569510) (lf 3506535)) (node (lf 24741763391523) (lf 8486466157489704943750) (lf 62129856716849) (lf 13892780056)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 1695949) (lf 974931)) (node (node (lf 1433759) (lf 12214845494) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 103367511405016791359471638) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 125359358771296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241058964) (lf 123710025162911) (lf 3227975)) (node (lf 12819095703) (lf 106115691372703) (lf 16712016103) (lf 3416479))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 100616656707747) (lf 8707854109071898083468) (lf 140754200363224)) (node (node (lf 11879456905) (lf 116561118134336) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 136903762043093) (lf 3375389)) (node (lf 84628054144109948558278664) (lf 4362526745) (lf 9445746397716005191840) (lf 3539285)) (node (lf 88521357631641) (lf 9445602264933595480224) (lf 62129722712109) (lf 1105978))) (node (node (node (lf 92918464454789) (lf 125355869110316) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402149) (lf 16174948557) (lf 14093889002893308969054)) (node (node (lf 46731190509587) (lf 2031683) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 136904298930329) (lf 3391789)) (node (lf 50031738724379) (lf 35738222026781) (lf 130307766132901) (lf 3514795)) (node (lf 8265006124671624773776) (lf 15369609413) (lf 69826572574827) (lf 1032199))) (node (node (node (lf 112711552868493) (lf 126455917625396) (lf 112711552868493) (lf 112711552868493)) (lf 10994736874783114616866) (lf 102762089264516544363790356) (lf 141303956250817)) (node (node (lf 99516339658901) (lf 2031823) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 15101305037) (lf 3277113)) (node (lf 8117414157133615939724) (lf 12685058205) (lf 130857454854342) (lf 3211631)) (node (lf 55528357437477) (lf 14564335815) (lf 111225344864161882050265136) (lf 125354526933016)))) (node (node (node (node (lf 1089541) (lf 10470015004) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 7315529805) (lf 679987)) (node (node (lf 1187857) (lf 14227767354) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 122060287959190) (lf 3244303)) (node (node (lf 100615985504407) (lf 15033417824) (lf 100615985504407) (lf 100615985504407)) (lf 3691307031) (lf 53332690051161) (lf 3162443)) (node (lf 18144022470681) (lf 4362592305) (lf 132506789388457) (lf 3441023))) (node (node (node (lf 188423) (lf 16644374568) (lf 188423) (lf 188423)) (lf 127005875314855) (lf 909391) (lf 140754200363224)) (node (node (lf 14027202705) (lf 126456722931776) (lf 14027202705) (lf 14027202705)) (lf 62126769446959) (lf 123709622509721) (lf 3490079)) (node (lf 88520954929289) (lf 3557105689) (lf 6913040483) (lf 3490135)) (node (lf 123708011454623) (lf 581699) (lf 62129722466349) (lf 1695879))) (node (node (node (lf 92919001391241) (lf 11543756844) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 15101206673) (lf 14093884494345342271550)) (node (node (lf 46732801155093) (lf 14227767375) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 6241869851) (lf 3522863)) (node (lf 10604470418) (lf 35738221977645) (lf 129757741613220) (lf 3424613)) (node (lf 2886000675) (lf 15369543813) (lf 69826438324327) (lf 94568200896536))) (node (node (node (lf 918828892453707908) (lf 12214288438) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055131661) (lf 102762974726248130400518164) (lf 3187075)) (node (node (lf 117110136316053) (lf 123159530176596) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 14832803997) (lf 3522875)) (node (lf 4228128799) (lf 35738356244527) (lf 1071984270166769830) (lf 3408241)) (node (lf 55528357404677) (lf 15637995657) (lf 132507057856689) (lf 10201579544))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180e08782dd04fa09a413382030092180c50d89cb139a279e46c89e7120d286e4de8a07142f247452189e986b622aa301c6250c4e27a21d7c04d021e26f411282dd00a2013c04f8081004a008c013801f0006000450b826904ce084c101820f00920d1c434887310f621d437a801d09b20ebc33f89e514361aa443782b3047a045c277887708ce12a43018a2988f2287e3b087850e65285e2d6887b0faa236451f46038a7e154c2a885b30b0a21e433b86028db708ec36d49c5846e0c92112c151021e029404f8025004e0084026801f142e089442489c50b5a21724e2c84f0f5e28a442e4225803e01340108027004a027c052810f02a2285c112886506ca287c2d5859b0b4a230445f89c51179287e1128a1e94630a9c517c18d0139001635a8365014a028c04080250046009c0108003144a137c2798004945719b445d4225803e01340108027004a027c052810f02a2285c11285ab0b3616942d68280943b08dc19546db872a0c92140c925125621ec497836513890896026810f003e00840138023004a027c05180a502a2285c1408549144e089416b83af0db5089600a8049044a099236dc9bd14761b6c1b28a431396286e0a681bb148a027236dc86d145221ea1d7c625145d0a06026810f003e00840138023004a027c05180a502a2285c1d74005800a057414082f70db60c2c34886e8875f28ac1d78a4114350ebe02483ae943726f45188365143a28ec52189cb143628a4522c4410886103a521c4ef144928ee48e88e9145128960b686bb0d1e1b9c398830b0c3e11f250eca310c4e272c4e68a1b939605340dd88f7120e02744f282d7003a081c1344a17942e28ea35ec73702da1a5634a86bc942f286c50b8a1d0b56166c2d688d91449287650d8a17143a29061e283c711b213642064a3f86d611fa514c4d913d628a251ec2d7013928ee50a885c94730d4423f4a378efe28d63cb875c9467133c1ed814b0aba03b4103801c946327ac43d4a2f90f628b64dc89de94571f2c47688bd124a1364514c14d0376027416b8a2784d2099c0f28224944b289423f87d10f9a27141ae87b6944b0d441b588c1138a22fa23fc47f144708141884a21925e24ac4e2835d1155287650e80490f760ebe1d787d4943b27c450e49ef88f6247439884ef13dd28761328269062a0c440758351003a08e450e8a1f941e230a50eca1505d224bc4e2892a9437085c2d2855b0826169410b8269054a170c1798a1986d60c4250bc925142b1364509c5ad0c791b26028804f0106020418f86c8942320fc507c4d90c792836207840d084a0f92505c68f0ea528264a68652940f13644e64a0588ce11ea4f5c4d913d5280e188831301d62602500c84b0f5e210c4fb885c93ff172430549fd87da15f24fdc11702ba27e635587950d691b5e3cb86d693eb27d437343af875e099a4fbc94309b203ac0a543af89b219041d7814c93eb1e4436c499f933e1cba4f9c0eb0625258e4b1875c93e3250c07580ce93df1a3c4f6c6bb02d927ae2d0863c93d327a4109820710a2212c3d789e693cb133c4f249e990ae1f2c46789010406279e267801d13cb03b40a549e387b6157236ac7950da927861b38310936b0dd4188427990f626ec48340058106001436a82791369277e26c864093bb21ec209892493b713344ecc5ad0cd619024ebc9bb040a03ac464c8c90039275623386230c41274e22e840e93a3134c4e7c66d0c812736337864093971364267890693930f6c2ac49c58a7e16f42c28287138a153a4e3c2870aa6271636c89c38f221d7a44dc89b0f6e00724e0c217062126fe2d28558937b13540e7814c937703fc267814a93732194337887a936f136426189128827169410b826484f3104c0ab8278936b1c8435a80850102001c001815d04e21052364c0050006000408a82310d5e1de436449b392da0e8a4d8c7110f261aa24d7c657135b262c3a749ab896e18ea4d4c79b0ef9269e1c4865a934b022420a869d0f2a1c824d1c3270656065c09647558eae1d524d0c4d10c79267e3cb8750933b17d432b899b93161df24ccc0f3062525fe10b897e92db25b43cc476b8f221daa4cbc0ff132b0dac189499389ea132c24346f38d2a1bca4c8c4ef035e149a4c7c651062526360d783a293171e6c3cc498986220c4c0798942930f1dac3c8879e930b17642fa49838a16149a4c0c20d043e00724bfc55b0c9e0c424bec79f0de31e44378497b847e15f24bcc6430ab225de1f0841a92eb12544b9c79f12e31e4439e496f8c1e1834116856a92db1e6c38246ed8d2a1bb24b5c27b0dd525a6076848692cf073404e46998f12188202ac08900aa1a6c3c986988d471c74345c0890d161a8a4b2c1e9049509ee349873483cf0a5414981e704f5258e3cb870692c3134431d495f8eb625763cd87668ddf1e6c377495b803a0924064832a92b3003400b822292af16a431c495582da05ac036815502a6254e00480890d021e5434e468580121a1c34249518dd2253e3c287608e1b1a54386494d89f6106a4a5c7970e5d252600484150d0a1e3c39149478d1e1b9a370c69b0f261b824a2c20f0621250e1028215003925062ca823f04cd11fe1888313042a03ac00e447788ee184423f493f845e176c2b5493d889613c4296493b89d2141c293493987b6120a49bc32f10f524d619783370fc1) (q (ReplayFast.packedGroup 6 0x121a26fc4cf029603e4507881c88fb13540e2814c82b71d0c507876082b300140278081004a008c013800300020cbc08a86ab0d061ad40ad815909c2137c17b835308fa24864b5830a8ec300140278081004a008c0138003000221ec49b81150d561a0c35a815b02b2138426f82f706a60c2c3758757120e1cd423e4743941e1b2643d8627120d1a5e500886f0c4621d2301c20704c9001e1a988aa800b007c0268027004a014405280a7021e001402787dd0c06001c2d7c7ad105a160c41f84d90b4e165c2d089bb029620f441d8839106603ac29f8623003a15443ae868d0efe16bc2fd86918cc218ea2d7c5bd0b5d001e028804f000a1f744118007107e20a4320c4d91495001e0288005107e0d84301858300a20014051804f0102009401180270042000c00085970b4220ec41c853f0c4a15443af87610d1e1a4435d86e902da0c2c26f832f000d180e0288005009e28443ee45af904214c610489b489e71e5c35c4005809e001453184f28a5f172432942e185c227fa279c04f000a1ff40278005014e028c011802714b20a2e3f8863d094e134c3fa84ef08ee1cbc34687510a5a0896330863883d327443fa415d89ae273a002c22503d20d84051804f0102009401180270042000c00080050b06166c2d285ad1256249429f86250aa21d7c3b0868f0d221aec374816d0616137c17a800785ee05744fc8114800b00840138023004a028c0f4822506c227dc1ce8161021e027c02680050096024c3ea840f029a075c2988640800b013401080270046009405181e9044a0d844fb801f000a0e740b0810f013e0534523828b03ae06344e280068517007c026810f000a291c01080270046009405181e9044a0d844fb814d14760a2c5228305013e06f404e8a53046a289c1538325000f18f41978894800b013401080270046009405181e9044a0d844fb8a45021e027c0a68005000e084c1328269054a02740de863d13e2241a248ca45081a103c1eb8464800f0014087804d0042009c0118025014607a4112836113ee052c182801f02c2043400b814d14761b24027809f0102000c0008603141a0f9c50089c70a3a06f404e82d304ce124411e83ef091a045c35486ab0cfe1a0c3a186b50e4212c400389e7093e14bc31f40078146021404080250046009c01080070006289426f84f302ba105417b830b0dca1ba437586970d221a4c3b387610e6a11ec30b861b1242154c2da85af0ae224a2490c923124217542b849c794020d844fb814b060a05840868017138e278a500c6250c4e2402002c021004e008c01280a303d208941b0800513ef136426a89cb13e324743138a42800b013c0408003000227c450089f7000a273c42e4a01860a007c0b0810f009a052c086801713c527de1b080a3004a008c0138021138d27c6182801f02c2043c026814b021a005c31389e38c7a279a4e3ca430c7a2472002c32f000a286c08a47198d5e18163bc87188923283422e841107ca10b430282b30aea17aa1d7c3ed09410a2e26783db13c6081c00e80ed0911096e0de809c83d3089436480a7014a028c04f80250046009c010804d003e0a2c0f485ad0fa907a62c1810f0b56166c2d285ad125e24ac49288f710f609e429f86231442154442e875b0eba1d7c3b086970d1a1a3c34887670ea21aec39982f3029a07a412d82d3013a063c0c681bd064a247444a866909de18c4296856d09220f9c252891285e7129c50289b683d3083c12f88d911ee05840a6814b01d6007411a81e9013a0ebc0de8351123a13bc0b6428b844a1b2408780a7014600940118027009a007c4e3828b05e5257e10789b48517283c43d8279041e099413482e1125e0a2c492862312be129c26a89b7123a119c33484ef0a5a267c23d495f924a26ec46c814b141a03ac1f3801d046e08e444a892b0c6214fc2c2856d12be1542145c3110516156a4f7ca4f1419271e3de804900961ecc3ea84131376136450646bd8cd618e2179c10f02a20bcc50788d913e221ea179c01f009a00840138023013e028c08782250d7a0e74052804f010a020401280070006000413282a505e627dc2a48a0f10ba23dc46c887b04f20d8c4dd8623062a03ac00e88ab0472055c495853f138e17042dc84150e421a0c3558117091a119c1f78a0d094e13544f749f7941e24944ebc5c30ab51af6134826703ca01245008a4706c6275c5338a2713ee188c53484a709b213544db891d08ce13bc35e847a94d3099c0248269029603ac51d894294cf09a410b8a0f10f5299629881d693ef099c0248269144e233c4fb892493af272c43789d70295298e2d687fc844b013c1128a5694c329643f84a5f89a6273252bca570ff929762ec87fe94b719d41dd4a59899a18f252bc5ad14ab1f9c528c66f0c7108961128a5094a7080c169823504c5294650a88c2949f103c20683d508c929362688a4b8cde18ea524c1cf09ae0532523c4cf13ca290600e8a3b878a0f1c20649fb92a21542301c417118e110422183e508150ebe1478291086a01f2112c04d021e26f411282dd0146027c0128023004e008400f83af0c06160c2cd85a50b5a249447b87d5123a24ac312853f0aa21d84348873313f6272c4f3814d040606ec12f8235013927ee051804f0102009401180270042000c0008a4309de11f41ad84e108ce27ea50dc7950d55) (ReplayFast.packedGroup 6 0x237447d841b115a1f644bb89270c4624cc2d68a21148e18e431e80d1103e1984323866b0cda129c2608357062224c448f8915041e250c27781af08ce217c064847905920df439b870d074525de2e5821712ed295e11f83269487290c42089e31265290e4ea836b0fb223741268311062600d4499866f0c7218ec2cb84c109b21ffc19c889712b6007451fc1e51345256e00b80c912b60cac1588328947310a421386529467231433789328da71e4436949578cd6255a516c66d123d288631c86470625285e093832a8e471c8c20a4a15936a217a500ca350da1275643e8a0112651e2629f84670c5e11ec4ea87890e591ad631c85770afa19ac35a47898f361e22508c12309412806500866f118a0cec19e8841142a1ffa500c63b0c7213642d687ff067e21024ffc5830b2e27fc2a6437d86f60df419488968e63033439849ff8a7e24b24fbc53f0b7a15324f4c5510c3611ea4f3c66f118927761bd8326939f131431d49c78b4218da4e2c4d70c7526f61b7866f0ca525de2d2855a92d7048c194496781be11ea407c23f0e3d20361eb855880eb01d40bb479985d2182a09fc13f04bd00c61ec8031086d1ce611b83268e6b0f5425a84828e6306440af472f837a259a38fc123065505a60b4842b08351c063cd87388deb072c17383b88dcf25dc24146b984320f8c2ae46b5856617a2356c11f01391aa63cc879b0dc91a4e407880d08351a1e16c809c8cff03f4244461980b60f7420642db85da0b6c04e45af81760aa404e44e18cfe1c7c20a44df82460eba23ec5d90a1619721c9c53f0a9907663ca868083ab0b3c22785fa838b166c1f741698ca6171c20d40a583aa02340ec408388ce1252028c227047e24ac29f86290ad5013e30c865a804b21ec0fc892480471e4439840218316299200fc2dd010500160e78a5a8003014402780010fba001408780a7014a028c0128023004e0084026801f107e13640b488230b5e18f20b4c4d902d2292c414416989b218f42c185a70b2e168441e883b107214fc31285510eba1d7c346868f0efe1aec0b48801038a17e42ec884082d30d840b442798562099a000c04f000209e452b43438bb217ca18ec5b30ab10bce1f684a484f3013c0008023004a028c01380a704f21ff2145c72108290a0608284e084f316b413c8a610f521fac2d684710516291c3ed42798fc227fc2d68a610fc2189c50987430e6a1a4c37589c7061508d607b81b786ee0c4a0adc72f06f61a3438383a282b31bb418540838406097a003c50b0cb50006002810f014a028c04f80250046009c010804d003e00045088006810303dc1894007800e28543ea88d9147e230a003c10f14020c1450a87d511b209e404081690d761a3c3988083029a052c075801d000e05640de84de82b31f5446c8943003a0c1447b809d046a2774132825f0b56166c1698a2110b9020e25384d508ee13bc48e408191b21f5451c4007821e05a435c868d0e0e0e8c1bd831d02b5000e1bd83288003007c02680270046028c053815902c2273c0878001142a11f426f400182b2043c02686b502b2285443d86c9120e001c026810f08fa247405380a50146013c04f8083010200940118027003e000c000832f022a225435686870e0206dc25389b705e61cbc39a868d0d261c1c3a886eb074614ac185850b05ee0e4a0dbc8d90faa23dc0a6814b036e03a404e801d046a0caa0acc005021e028c01280230042013400f81590cc2096c40e887b13d220740b486bb0d1e1b9c43d88d90faa0a044b5830b0c4a24942d28a32850321ec364896b0615096e2d689de82b3029c05280a3013e009401180270042013400f8159139e043c12d834308e2133c0a68a1511ee1f5446189e70376027416b82351352097c2d5859b0b4a080c140885c8687043c50a86c9120e230c4de8a1684b721ec2d68a2c82b32804002810f014a028c028804f013e02040128023004e0084026801f000600040ac81690d721a3438383a306f60c7408a86a90cfe1bd41a189f7029a052c4e2810d0026005c50988f713ce1b2444a8a43064a247411d825a938b11c450987d513ce056e4e2889482b30d8450a887a800b043c028804f009a00140ad88010fba056441180f7107e13640a5415980a2056c0ac883e949f169c31b41c589b2293c0e28a62949f1984418882d149e298e41b86671081293e27c853d08aa106a0acc051009e056c3ee84d9000a2004087804d0296053407c81c3106605644144a1b86a6209a0adc04f1436056c0028a4f0fb5294e0778312949f1ea43f58a4786ee0c4c18880ef128528962d689d094370134087800502b62804508c0f70296136423fc8d90faa0ddc23f4a01942a20724ffc3530fc927e622e84d50a7927c61a9880882b7001405380a3009e008c013804d003e056c4e78a5693c716b452849cf821e285440e88c30faa23640e189bd029a051448e84a7099e272c4db80e90d920bcc00e872f0d1a1d444e7892f05d216ac4d449cf9266198c285852a9353099c0f282688ecf26a43b349c785ee1f924b5c2f711551d8611d809c82b7013c0ad87e10ffa16b431e84cd02b21fc23a1c4a7098211ec23387f282b70014087804d02b616942d68925103a21ec31287610d6b133c07c814a82b3189c0ac44df923a199c499415b800a043c02684df02b51a0e07c84e189fe))) (q (ReplayFast.packedGroup 6 0x18de260863693df082418848c991ba2322466c8dd1199256e529878a92a7112c4d248dd8ca6173c00848d98cd6164431c48d58032006c38d48d183da0c42467c6530b9e220a466c6530b9e232e00d80190f09232632985cf118f006c00c889a9163194c2e7879580361e52441c01b00321e0a434c66f1455212e1368952905b16cc2de8653117a0dac43a47eb858a17ea3e4c1f70c4627da3e0c335066e1f723dfc7bf10060d5440447bf86ae0d8c42347bd84de0d2a3d7c66b0b2218da3cdc36b0cde194c52883b5077617fc3cbc2a70736064604682f0819b0644066812e88630b741d8442f88622a5c149842f091510c6218842d0915015e02b80c08f2b00643c6479380321dca248c49113dd1e46009895a8f1f18cc53c401d8fa200723c5c7c90f151e163d487848f071f543c147758f6a1dd23b9c7bb0ee51db63d9876c8f1b1f0446447578f8a1d5a3a6c7cd0e991d263e587488e8f1f643a3473f8f5a1cfa38dc7af0e35071622181c488371efc20d43c780960f1a2fec2b50bf90aae02482aa87df110c1f747038f7e1c0a1f5c43b07d50fa621d83e887d70efc1f543e9877e0fa220dc7bd0835006e00d841a8023004420d40198032106a00ec8d500391e2e466801c8f0b1fac00e478391b200723bac88300391dce458801c8edb21a400e4757919600723a6c8d100391d26467801c8e8f237400e473f905a007238dc84b00391c0e463801c878f0f1c00e4419883200721e2c3c50039002638180088d9b1c0c36647178e9a1c6a387c78f0e2d0a2e3ca828a8d031e5434040898f260222151c70f05451b7638786dc8c431e4431046bf8f2e1afa37dc7970df506263ab81888d371d5c34d46df8eae1cfa353c7850d4d1a7e3c2869e8d8b1e143c146c38f0a1db2271c79b09c5078e3cd81e28c431e3431046bf8f1618822d8c7750b611a9e3b985b089c71d1c27146a58e92138a151c6df0545078e36181e28d3f1b140f141898d7e0622056c6a501591a6e35380ac81131a6c04446898d3e0222004c689001117f62fe85e892ab0d744aa49ef947627ba4adc01912b51e26311878893d3188c4f4474389b21d0a20ac43f082928361e18a6482d30f140b440559476283201ec03d00a929e62558a9e83ab19a40ea447d8cc611f249fc631127d25962d58a788c33133c30c41c5878e0712010c0bd0041104e0328412846301041184115807e0452119c0410465114e21c845287a70ef41e945e5887e179228ac43d0a290f461de83d087d7010c1f543e980860fa2228c43908a1045e01f81168b5f111c2d74067808a019a232c44108c904b6023812c825f011c097412b808e04aa155c2ab12c909260248248848f0124123424b8092092a28cc4450a3117a622385e88a37111428d43ef878e0fba2f5c4470bd52a8e2ec8aa18a7e15aa54fc46702221252350c6a10111076600481d90d551a063408008953b015c12f46ff8e1e1bfa37cc79b0df128c605d8a308eef18742a64721824e0ca234cc79b0d31105620a85e50e421e543bb4a9b8a0a126a54cc12906512a5e218843305252a56108825e94fb227453e4a9380ca053a3bcc7dd03f21fda213c4270862181a371c5130a222692360c7790dc506d604481b50d361e4c3604a91811e02341cd44a387da128a350c7790d412a3e45188ad0a1622821f2c3c507c92a3608e849e9517119c23c476186520c9c08f8760950f0f9c5434a89872e0e5404e4a878792101a542c1fd03ea20e251ec2e714792a0e091814c9503119c24b4a7f8b3a156253ec7b7013929ee282849e94f30bac53bc06304cd19f63c9867d00111c4e3c7871294170194133473d822206a424a852714161cf253ac92d0c62225a539c9150c66225a538c2dd076529be24389088e4b1c9420a4a6d86fa24224b3c62712cd28be1958329056228ba535c49f07fa1292534c23b064d299e26c85ad00ca1032532c5450a8e2522531c67914c312f431d4a5b846e268a171c2e305aa0272370c2d10dc202224eac1a90a59262633c863a92f31f6446e875d06fa2754323890901fe1ffc499866f118a26244a6c34110811ac63c886b08dcf1d7447d88dd06fa24244a689790dce18d44994a47899218ea3aec9330eba21042d68a4694130cf4462469d8d3a02223aec93311f623741be8909129a106c3ae842d099a120a3aec8dd11f60df44848a090eba1ffc19f887d06d60d044624a478c7224ca501c53f0ad127fe19d884092a303fc189475f92a20c2a346c10506250df64ea868d06fa0c420cac19502bd0df61be884114861d7c46249438b2e18da346c9d50d1a0ddc1be88411486231418980f7128525de269863a8d1b0df44208a43118a1a343afc64706821ffc3aec9330d1f136431d468d9486231440f837d108225dc49984c11286290c4628a29123e06bc27788ad06ae07b41be884113aa1f6446d87d711ba23e41898a030c7618f4068803501d6249c330866b003a188c49881db04120b2c42f85bd13fe1d743af868d0d1e1c1c3bf86bb07460dfc2c181d512a928a6336863a9303022439387930d3525de4ea8313122a119c40f81ed13aa11c446e87d901a200d44bb89810216007449382090c46217c49984d90c7618f4335866d1262247c2de84ef095228a44ff4977948623141be884113aa03ac4a1c3410ffd0df652188c513aa) (q (ReplayFast.packedGroup 6 0x19bc582882115a218ec31c82f713092a1631785d9159126162c1866f01be189c2d085970982134c542883b106a20dc185846713092c161b78ad4930b1bac4c2827b056e1ad458283ba95a320c43d6835106b20ed41dd8ad11041261637586e904f61b1435a8985160b0dc44004a01872e0b6a46aca0104a1031e2698ab280eb2354063807516092c2619f87fc960f17643148656960b1ff4581c33f10f52c06224852a8bdf14ac2f7865c95ff16d42a0854c95fb11a4273847895f7175c2da85f495f30e3432d4a7f91ee172c441407787ae29fa03ac7fd00ea0dac1a088c280eb1ff403b88f71106225432988cf0b960d044618313062200d41118075002e042a03bc89511ee2bd4461836b06260c4401a80770c86220c03a810b002e1e441118af787ae163c2ac40758faa23dc51581e5064e0cac544873100e926762c485d9133901de1b58313062200d43ea88f70a621e0c06486430f220cac1948883048a0ea4544807703cd2bd61a087fc95e718ac4894af18bb22ac44cdc99b0be92bbe15a85e88c9f193c2ad43938c86156a063c8d5018e1fc44448393067e21ba3cac0110f290e4e3f88393068222dc144c36b05110e4e3378341116d031e46a80c7067e0e4a56ac3bb076a2b461cb82e293ef211444789f7112128fe1bd8ab0930b194c2d989850eb9287e56a84a08bff124c32b83e70ba615da1f8c98b15610e4e46a83f1072617fc5668878905b14fc2c3854c8bff2b4451f863905120dac2d388c0851318e4144865306220c4c57785ff0b8e155c01a83bb044622d400d47938ca6171c571439387e223540638ad1147e2bc44328793108618ec31c839306e2201426084d310e2119c2c188730b2e168443b882d0d2e21d429f8a1e872718e42c1863b108617b432983bb076a16cc3ae82a705e20dec1cb8aed017e1a5c43a81f7098221c428d853910e6001c2cb879d10ee28d41c94af195a228fc2f680c7051218ec57784c106d60ddc4058289109218ec31c84d31172119c2c188bb0b2e168445f882d117a14fc3118a1f83ee1ad450f854c95df18e432983110626155c01a85d1044610d400b81e502160cac3988176947f2184440879b85121e6a464c6390f6e23243298311147e0c4a576c5cb14c92bae1c1800694cb21b45324ae983ee1532573c3270656065c096c0c902592b960d981a710292b8e443801b002200643ba43f191aa031c337866b07e20d044604ae18682226256fc94b08ed2b5e19582b1157f079412443f18cde23540638ad1110221a44f389b9095e0fc445f86290bb22b5c45c850b0cae1e8c36f8083021e0ca419582b1157d2b5e4f3866f117e17642c488cd117a188c29f8ad706ea21241628add83ee16f456dc54d15b328dc2fa4ad793ce17643378311062600d456b8ab106f60ca4193812703ca1dca56bc53f13ce18a433687a10d8615a42b583e7044e0cac2608ad58252146424d4ad3841a087c3b98127159d0fc643484af13ce19bc55a88b908ce18ac28583f1117a188c569800706f60ca4193810f0486125439d894b0d6a202c1bb8311062600d4064877295a7279c434850b0c56119c257866f0f3a1e8c4a586df0106043c194832b05620e6412181930d6a202c1bb817706220c4c0198ab781de1dca35ac4af01ba13bc23c43f193ce21a433788b90a1618ac2c6863d0d6a195c2e9857707e22ada35ac58d13ce21a4285862b08ce12bc33788b50f461b7c24983e70d692b461a080c6959f0ca41958ac38562092252ec3f10ab1003e00b800f021523362d084c10c791de62bb857d056617a2063c7e5018e297456187f315961fdc3bc88cd0ff62b362d38638919b119c17b86270b160cec3f388cd0fbe18e42de85970ff218bc29f854d0d321d6a565c5a10c712b2632b8ac792e6124a561ca5d15892b0627384ed0e492af64b68ab094bb19bc19d87e6818f1f840638a5c947f00d42ab8223002e28fa52ec6390b06169c2cb85a10ff61fe43fb8ac30c4614fc55e8ac10a9a28d43bf8a5d0be92b16260863a95870b1416582890fbd2b060f681f7136a1f7a55ec5b30b7a194c1ba87de818f1f8c3f2866f0cda1f9c3fa87ff07062af43f984670c5612a4285865b0f4a1e8c37f86df0106124c087832906560ac41cc817b018e158c55fc249002e003c0f28311062a0ddc08540c787061f8c3fc8243018e0454357860507d5031e0618303018e1e141a6835106aa0c4410d87de957b19bc3358abb0fce1fec16587ff0ac617642c48ab10f421b142fa84c10c7a16843fb85bd0fbe0dd44da82090626086c3c8878495772ad43fc4ab98bae0a2a55bc6430ab1001e3158006956b1304559c5970c792ac631485d90cb12abe344870f07d52ab6318822d0b0e14fc2b649c78982271a463c011118d235646a8aa6955723dc3298aa98b8e220a297c36f0a5d220e0088882919f23dc46e88ce954f0ce43fe4a3b8a12143c4d248d58f820ce451d41e384de151c0f142c3858601ac14348b191c20dbc46e88b0909f213c42d85c700222352552c0190e912a7e235847894f321b432985c714cb006c00c80110ed91e4e43289b910da0dbc4de88dd0b9e006c00c876c85130dd4329879307760a244da47938ca6173c45a88dd00361e4a51dc3190fce19bc466879b06621f82466c7ef06de2332515c10101de1e0a464c89d1191) (ReplayFast.packedGroup 6 0x53c064812e972b177432e4b9388ce124a1f8c3f10ef92e463b5879f15612e3e3b5879f0cad19fe1ee867e92a7113c4a945538c36154a154c60b0c020aa42f54b8d8b4e18da416c1f910592e2e2d389de856715f40f282b29707166431c48c9919217e2570cae1104e2dee2d6863896df16f42fa4b6d899a250a5a3c94b08f12b86570868f0fc92b8657088c7918e2b2e2668a4a91931d9c2b448c794a2231c2d68826918f29442d086410fca2dec32087e516da2294528866f170219042cb88a70a7e093444f8acb0fca22842c1839316de2324189831109ca00d45a08733129e2e0c2d988c7168d2b2e32087e506d6218c52885ad15952e264c58656970f1dac5c2c79f16a52e0e1c9854d15d207b40fc8847136a218a5c0c66f15890d0e3318342918f2274463865296df034406f8b6e918f14044634b7f89de2df623384790926252c39d4acb867e209a523c66d148d2886336897692ff168c31c4393944225fc44f8623114a22ac1c98aca8c9f16842ac43939156193c3f28393104e19bc5704a2190c60e4c413864f067e1f92327c64f14422df44318627113e03f4076889a96fb193c51080fb01d6226a5bdc33f10c525fe3278a2101e6041c44d464f9156193c1c98827144225fc337889916f6227c2d088a50c4a218c07f8b7c96f72dec327497f8c9e25fc44f8b7b8c462dea4bfc64f12fe218c3128b7b8b4222924bfc97f144203fc3f28393104e26ac31d848111922db619c887e92ff288407f87e50726209c1b58ae08c9f25fc3f28b6d1132193c5108393104e03fc19d88628c9f25fc3f288ab113e189c3118863114a0834188864f13bd2db64bf87e516da227c313862310c622941b58b77841a0c425b6c8ab09a227324bfc8ab0726209c1a086390cde22623dbc36b13810e4e45585ad0c7a0e4c4528623113e18944318a2101fe041c0798b7711360c441b588990fca1edc25b833714b621fa1c9c639144225fc4318627113e19bc44c8393006a081c44d80ed067a1f92510cb6d113e189c31188ab10c6229451088ab16f6283c5bf41698b8605a42ac4b7f8fca2db444f862710c626545704b7b96da227c3138863132a22645bd8b7d86821f925bdcb6d113e189c4318b7b132a22625bdcb6d113e188c45288ab0b1a09343138863066a21fc18a821f041a226c567c11b159d2b0e56183289443209c2d18a2096f3266c5a94b77842a081444d4b6d913a2db444e83d5118d2dd61898b738ca218ea5b8c33710fe25ec1a0882696db2db42454b6f932a218a5b6c4fb118d275e2cf89d696d7133c244437386e621225b4c4b709352d9e30b846708d615b4340871507d12d96532833b16152d8e22b84368d0f0bac3434b61806a042a5afc3c908112d7611389dc96b70fa4387872296b315ac2b4822b0d471a8c1f44ad795ae0ca25abc45d08211ab654483270652091435641858b7206125aac46d08de25225a9c62b0a16195a2ffc62b0e02262c2ff4b5185ca0d9c1dd4b4f86d20c4a159c57d0aee0acc1234b4d8a96186c23a4b4b8b4227424d7c9af0a492d26402836d10852d1e3c8810a8e37200c529871a968b20640808b3a967f201c0808774940b12ac502437386e62cfa5a1c339068222025a0c4ab1515067e0a9819f02d5287e1f68a1e967f0c44189803504122ada59ec59710ed25f64be8ab08303055c0c04b3b903203bc3a641858a822ba20bec17d030a149a59cc3010a861afa59bc7230a861a1259ac5931667090c2bc4b31843a2782597ca3512960f3c0fd89e8965b0e2432c45e18bc21962595c7d711b62692594c5d70cb12c9e1b4836710052c9640a80ef02021e2a591c5d50ad128061dd8a010769077657f81dd0b760a2a4c0c98108a12c862e7879591c21e52465c7ef0022232a552cb21154917262e485cf16252c862e185cb162723cc00d801116252a9649188ed0b8e006c0088aa4963f117429c4b1d95c6173c4224391858a0b2c424438f87220e3c34e4b1b81de040444d48cb8fde232a58cc1ad0a591e6e2fd879b089e1a7258bc1e5064d2c5607781010f092c4e00c801c9623139c2934af986d60ddc40544e3887210fc2fc44dd86ea0ddc401447b889613b4292442188f2108423d41b188d2055c27584e308d2137423c40538362014a0c0c46909ce1424271417f82fe060432d405380a60b34227869a9573143c57c479b8bf617d42258ab887170e2c2ee865883bb2bfc2aa83cb051501d603a883f03ba1e6c3e08824961720c4585479b83ba209458888290f361f741998822962319bc3e08828961f174c2bc49858c421e7a366c21b061d07760ee883d051319ac56641dd904e261441188330fba0774144898510461f74419863b094e13042698835106e06cc587884085130a2441441dd904e19bc3368829106e21040d984af161e07720f0c31106262084400803501de14c439f41dd906a209c4208829063220ac4178ab5119a20ec41c858515a2176431486230a7e1e743d08a350d8615a42b583e9044e1c74387832706561b340cb8399052e08c40f081dd0d7e153457f84690b761c8a587c46715d6142c31587a30dbe1d5424a8527021e13bc195880106ee0c4418981e5006a03bc39f498590661f744c2833d10512c362e185589617004400d80190e7d2b461c18ab0930b19bc31c89850b4e20f24c2c7ad1062)))) (q (q (ReplayFast.packedGroup 6 0x229c0bd820f042e2a3c5bd8661056e0ff433789cd10b22c045cd8bfd178221a4164885497fb22e416488529783119c5c24b9b90be0b244f34b858c5e142c60285d9044e25d2580c8b70592214242cc8bf059221624e6c8bd0592215a1cfcbdb16f62fb40bd82b7073e2ff409ac33d13ce0cf45478c0101be189c33085ad17f219bc31e88a710d227345f7850b0c56119c1fe88bf173617645e08b8506f611f43ce87a312961b7c3aa8a0501060f2409a8b0108152e16315850b0652043c0418971170930163158b86978318ac12a897487fb16b431e823f04ce0ff45e04bfd873e2f9e19e85ef8cde19ac460439f873e19ac43c439f951e21bc33085ad137219b41cf83a1059218f4453887d10e6210c25388710426142c315846710ea17bc24a810f0656089c11f8be710ed2f6e5f68bdb17bb2dec3378bdc97b72dec5f6817b041e2f6c5fe8b7b151e3002601c66f0ee5300633788b697ff1dcc33b801c97fb16b431e817b041e2dec5f684a709822adc5edc66b17b52ade434866f1172119c330866f13ce2204285862b156e1cf44054bdb866e2f6a5fdc8c5066e225a5fcc0450092099a5fbc74f0e02020a5f9c33d116d2ade5ee8205042a0ddc55b831297db1ffc0bd8b7b17da2fcc3f14bf58a7e16142a64bf38cde19ac3f387fb126a0b2410787de97db2fcc5f687f697e705ec5bd82130fbe19bc33587e705921fea5f6ca8f0fe22dec33085ad0cde19ac336863d114e1f9c3fd87f5094e1fcc1cf83a10c56119c28585ef092a043c1958227047e1fe45f3c5d917ce11f2454c8a90a4d2f664d4824a82f716b431c866f02f6284c26987f50b5a0adc1348401114e1fcc4ab87fb04c2089c3f3839f05921f7c5ec87f9047e1f8c4da893497b31fec3f382c90fbe18bc3fd87ff0bb211f43d086c317ca1fdc50ac5cd0ac12826314889a90cf230419e8878859f282443e417b82f616b431c82cf0f6319ac49842cf8b5a18e415b82690c7a134c453817b151e2f6402e82610cc219bc33588c11222241448d839f07420cf419b862b0a1621e44498237062a007407782bf103505ee5478bd90b5a0adc134805d04c2089c50a89e30c7a18e4269866102f6229c1888315136a0ddc1c9810b01920b3c45b88b910d22be4315850b17da06a427788810edb000c5a342cf873e0e84164885110a62154401862b0a160afe2778b4682f716b44f182b717aa09841348a150c72198431e84d308022a3c5ec805d0092089c5ee8beb046e08ec11f809d0eda05ec092832906f6229c1c98bef0c562fc443387b110d621bc439886510ee142c00383a1059e0afc2ec87a30f422d1c34587550d862b0429585450be215aa5f8c661067a22dc313855d0c560cf417b88b7117a22fc233853f130a2ac25f7c8b9067a21c25f6c62b02220e243788be897bf2a245ef4a1596f619bc462833d0592285443e4beb90da0cf445a4bdd97ba2f844404bdd867a2f723b6c76d067a1dca5efcbdf01391cf6277873c970f17645c38be497d30bf41c48320939b129c31f89cd10d212b445c4be7930e2f9629f85850ad52dc62538be316e222dc3f384ab11712f8e5f18be511fe12b447e4be5895e12ac4854be38fe21fd425487f297c3219419987e697bf04941944bdd926a21825edc8450592224a5ecc4a714252f5e032826897ab16b45e9c06304d12f463338006979f0dac455838311851c8e2bc83fb0b0109ce39182730d112f36121832a97970524016814c8eef1ddc1854bc9979220a419e87dc97930cec19f87e6978f2f14414832f10492f1619d8331110129764198837095220d22fec57d0af217f452e40b784c202dc1324aef8b3208fc2bc823f170619ac5778326978708fc2cc8578978308fc2cc857c977f166431e4aa991ee2aa22bfc59b07da15fa5dec35d06992eee08d832a966f150459b4bb98bb215aa5dbc2e705ae2a2404e832d823e0cb25dac11b13c92ece09184b9094127f62cd89fc800b0dbc16e80049763047c0a64baf829e062c0a54bad847e099c0a7814b03161a1a5d5c39311550b8633882e0975307e42aa4ba1838e2e825d3c21713ad2e96092832c97472a241934ba183720272051c0a7014614aa25bc4b70c792e7e15b8266973b12dc2434b718cf218fa5a3c65b135a149a4cdc99b0cb12c6e2ec8ae193162d4a56ec58d0c7922962ec88a48a0f143428389a495470bec3404a8f8b5a2962501c5dd0bae26924b1c02d006a0992463c963074522b615a839891532d1c3a848a78982284a452cab1130e15ba062c0c50229228624f832b0562066c1cc489f8b0a18a42ec8a0291371614551484785620e62413c0d1090d2026250849b0332032409545ef8e0225c43a7879f0bdd1bc6378879f000d0e4e404858315c219ac45488ad16e2229c2ec8661118e22641c985ad0b42209c45282cb06820cec29f87e510c6226c56e8846901318f42538ae1115a2dc445386290cd622a42ec8661118e226451088a30726136426084cd0fca2284547889f03660d0419b833d08ce209c43f886312ea08dc58d880909de1ad44cfc99f0a4d2c6e1bb8b1b062525d6193832b06f6043c4ba865c973713041f74b71918e22642cb863d09b21f941a0833716e2209c43f83fd047e099c193832b054e065c1cc4b99847e0caa5cbcb750909226e4da821b0a620dd44f9889a825f) (q (ReplayFast.packedGroup 6 0x1d9c2fa40038052009c5ee8029004e278c00188a717dd000e01481e9004e278c092886503661ecc0bd8b7b151e11ec00184af0cc216b4246862b0a16119c3358879026621d409a835f07de17645a987a30eaa14ac224831d04b225d218ec40b07ae299217cc05d07be102a099c125004e2dec01481e90cc22a3c4f1847b095e19ac43c84670a1604cc5e0835e824b05ec013802903d22dec4f18393151e11ec4538bef08ce142c315833d0bde189c25786610b5a0bdc09288bd026a0d7c2ec8a8516a61e743d0894b0d7e1b144b3856507920c742fa4135847e0e1a092c2f7151e11ec4538bef08ce142c19e8627095e19842d681350e5a259c1e78124826b18ac34c853f0bfe22fa092c33d11661ee44578a8f08f612bc33085ef114e2fbc2858467024a22fc099c23f1786174c1c0412588ce18ac31380df095e17645a9879d0f3e252c35f896708422bf429f82f880070e4c25786610b5a229c31e8bef0c56000c4328aeb0cd61e943d0870d07fa21e436184e106be0d542ec8843024a084c5e08132824b0984134822708022f9450a88748007229c5f785ad0c7a2fe45f58a8f067a17bc09a83fd04c22f54134823b046e027402e84010ee62fc4092800289c30e0c0d983a288f72fcc43743d380c62a221afc877060f0cf445f41e98052009c2d68a2510e60cf452888ba826721d419e88bc805316b40f487ff0052255c18387fb0fee04cc1af87f9047e2a3c3f881330a3a16b445387f317c6142c2338387961e0e06315897486bf2a3c3f8851d114e1fcc5f18bc0860f009c1c087e285f716142ec8b78857f1afc3ce8b52822b18a41c385e30cb100a64bf82bf0b5a16dc3f181330ffe2a3c3f888cd0fe6119c28e8be30c7a25fc2858115047e1fe42ec8b530f4a1e743d186ed12961d5401441158c5625d419385d90bfa1fe2014c5ad0c7219ac3fd87ff0bb2009c52887e7126a23343f9850b151e1fc43f081330a3a2f8c23d84670c4e18f431585490fd21e9c3f68b530f3a1e8c3cf86df0106045427383070e860f2417c802905f60c2c1af855d04261f7a17dc2f707250be61e9871109c2151431082fb05f219f2183c62701ce03641838a0d0d7d0456313847908ea05f407380d907a626c408a45b7804e0e0649a89e317c10d1e02e821904d10896214846482671ffc2d6866714a9009e2d68225114e009c3f9813302f616b43ff862b13a21fd42858381062627043fb8a23162a1f6c06887f50fe60c14126895f06221f7c0f682150b7a1e1407987f117c6119c31184ef073e11e45be83470e661bdc4a7860517ea0faa1cfc1af09de22a21c0c36b0fce0ddc59d80a7835e1f6a013c5ad004e18e44f385ad014e18f426984a70c72198454780270266229c4f188b9116e22ec1c083110eda081410a81a90ee6294c40543818a162be427781a915de149c45f8b1b0e9d029e2d68225004e16b40538a5111890dfe2d68a5e82d704043d840a7804e229c2d680a7151e18e45b88c0110d22adc3168a511172142c0b58af9062105ae233873c82b70e2400340a78b5a294444040278266229c0bd8337004e029c2d68a8f0c72284c4448661094e134c47f81b315de240c4848b3b0622083c42885d903da085c4808b850a7e16142de861115b5029e54788fc804f04cc453817b0b5a009c1cf863914261984269890b0366056c33080a71229056e1898311006a07b41028217041e1d5c48688530192294c31185bd0652204c577837b06c6056c48740a786a20e4c5778383033e243a013c337026605ec01380a70cca05ac1a88a1309a60ddc446839315de2b941c182739232067e55e83a282d7199450984d3111a0c4418981ed040a085410b820f164a1e2c48b8855034e0d8c06486230b7a2bbc194891906f6056e4638bf4814f289448f402788ce0e74099817b036619a442c8bfb004e0c441898205042a085c1078747124e217c07780c90c46207c19486b506c6056a013c7d711b623e433481b3095609341a8837706ea0e4c40f8aef10be0374277892d033e0dec1c0837f0652043c0b586bb09e61ac40118751026e11dc2968027014d05ae3eb88f902d605b40aa8157069201ac037806d165600f450685d50b6e1a9c3598136833f13bc06e86690366119c25583a30e0a1c1c38586f909e6252c3aa819f02da1ad423b893d127601ac03686130c460f4c1a5871304e521660998669036605ec42c876d16770d441c98aeb070626ca3b6c4ab06220c4c1028215042e1db45ed8bc115de2cea5edc74901de205a3b6c50b0c5612ac238816109de042c064876c90b318ac28581b309560cdc42c84ef168e2e6e1c1839290b3201c1bb83a08f63085418743a1900e294c1888313040a2cfa099c5ad0c7217bc3d88133057f19ac3fd41338b5a18f42d689d1139a06cc1d0850b0c56198425384cd120a19ac15f83110626081410a8217003a248c0778623103613bc09942bf86ee0e4c40d8383057d0e8645383a0814f029c01e439f866e06de453888a82f705ec5f68b7b073e229c42c81b7074319ac48841b7842e06dc3358922836f1ec454785ad0c7a134c4e684a7042a0814330862b0a1619ac2f78905003a0e84311813309de206c07781b68267149c3a787510e02252c041813316812c0621683e4920b19ac48249cd8cd6246a42cc5ad073e2f6c31e84d3094e) (ReplayFast.packedGroup 6 0x181c17783751279259e47b85c911e61104223866b0c011c0e104821b0e05254e1b5831116c20c4a49ac0f7169d172647b893511e617242d3866b049a026c0488441088e182452882ee927b0c4410d8209062615c43814935926a20c249dc065148924d647b895711e515de22184470aed24061cc8326918f0cac06487028287050c01680669163140400d48af840e080c2e848ab859222a62de85650b0a2b62441c8a917e9216612183268f2f0cc444a47938c5621c23bacbc510ca0cd443041d992ba262c44f8b0707ce2a6a06fc0df0ff9031607380d903b20312391c293051e16cc0f6854c87f30fe42bc815888231044204859702b11a3643c82cb104516be2e7801a874313ec57140d381a62a7a095c12b0d1a2222095c16114a60c4c59f8b77111e188c1d088250f26224c2c5831102021dd442285bd058a079407b87e303da1ed444388590f2e06e40e48ba10256223425788970cc6146444183b30b5e1c8c44889f71153176456c47238e4618ec44a48838cc60dec15a8af111220bcc2c0888b07ce119c285862b158e001a3cbc79302c20c4418983a102021dd442c83bb0f2e0ed242cc66f11291e4e33988590f2521fe32d82a10cad1dd607782090ee921662808ae290a30e141c1887e83d7065c19381eb055a0e62427c5a714b11ee602f81448f4f12a43dc43c187821e9a416c66318091ce610b8ad2877f0efc39c47e98c4a20b23cdc6630f351ee63318bc08f63198c55847a78c362d9a3c8c5951759077631181dc85f7198c17d476d887e280a21cc43912a5141e21e85068ebf18a44ce46e3887a1b8a3abc62b15911d0e21e8a3a8923291424840af843202ba39cc43d0ebd1c960098bde8d470f045aa45e3849a01d22e2c135145d078e18081e28ae300343c843478b4a0d1a2b0c62d17d101de2e280768a5f199c57543fb8cca2b421f7c5c9109d0f4e581883e87032c9c5a442f981ee2c52112c6730a5d084647b8882838b012c0e2415980960fba039c4d516ad0026234846b00121c7439283e91645018e1b5816880a303ec10a83148053178c45585e30eda1384581883f005224943ea833d1186198c28e85ed026201cc02889130c5612b42d2821112560fbc2ec8b070f3a1e8c4a5875505f2081c10c8783044a0564031840d0816136c22489af0a5613940d4848b01e220720acc219040e1e0c19e8159118508961e483db120e1b2411242f98b4a1f540988151015e0e040ac8782844b037c50241598faa23dc544832704762f7a057c5a507be0be4112856080a301cc2f1876d09c22c0c41f8029124a0cf446186630ece24ac02886290bb22c1c113823b046e1e943d086ed0dfe1b0c05788f70faa1694309815185ce2f4a057c2f703da0864109878310ba049c1ac832906f60d340a880cf01a20c2c30786c90ae20f9c25a84a080e71db417b85e309c22c0c41f8029124a0cf446186630a0a142c48987671256014411b807303da0864109878310ba049c1ac8329093e0dec25a8ab1120e1b243d280df02b101ce2f18b03107e1384331876d067a230c01489250a16244c3b38051047623dc3ea861309c2178c3b68b03107e00a4492833d11860b9c03185a504d1014649582f711ee1f540288739040e0dec54481eb15620b9c13587a504be1bfc057834b06a20d6442e85cd0529014650b88f70faa1e0c10c8ba305ce2a72014c33d1186198c0398211125618a42ec858517121d6c2b2885d00a2244c1e9832b0cc6084449585d90b0a04c43148b890eb6159442e8051122612b416e853f0c4a23dc3ea832713462f04544890700c6097c0f6855107921d5c01443d38cc618a41138b8680a324ac31483d3171e0142108c8f70faa08fc2cd83271512018c173826680e723d43e9850b0a1e244c108807307a621741fd876712550fee33185d90b0a1594359875b1386113c4ae8781113e1d0c35140738a16244c282862511ee1f543318227047e08dc49586290bb216145f2876912ba28d43be8bf50aca17d40f6885d056e0dbc1fd878300e6173c44143fb824e0d7c535849f07f609a2108c50b1226143c28488f70faa23d446b86630b6616f42dd85b510ba1d7c392836f0ece24ac44f876b07a608ec11b80730f3e1e0c31488f70faa23d43e98bdf013e22ac1c5868a80e708ec16e8211052a01cc30943d385ba23dc3ea8a1707a61e0c02e8a9487a71ce41e9801e8edb178c43d4767847e27f23afc50b0a122d6a3abc4fb00311d0e2de82bb0be91cf627d8b0a8e2322c442846b38b7a159451b83428cfb04d44d1461395122a6404e461186e2140432945e389c2198c2db85e310460d0430884a7099a13044378871137218e42d08b3d178221d2308c5b709c2178c41183410bff26e431d45e382622f2419f85e3107617f62cb8a508bc70cfc0988bc90bc620e42f5c5a114a1178e19f81311792198c337863b094e13342608833178220d22dbc1310005159631281fd0b7a2fd22a2c36f14e1138609883fd87fa000c23dc87b066622521fec3fd10c20ce441143fd86660cfc4124387900e0cdc4054381802e296a0c9c19307310d7e09384a4863b199c59d41978656065c19342cf8bd618220f4c88d066e22ea0bdc5bd03fa1d7c5fa4135808e01241954133842209a2014c0c90915009e439833d1175000e2d680270052000c52882ce824b))) (q (q (ReplayFast.packedGroup 6 0x11c433384a7136e142c542881d0656070411b8a5a9607199c32c81150bbe1d0a57ec4ef035e199c5a34a15846e1e0a1cfc39f160624cc1cfcb1509b2247458284d9142a0e7c11a8b1b120e2bf407f81af15a20c4a58dc9130972241a1cfc667142a129c11a881d035e26dc285846715a20c4c18880d115920e7c1068b198c46249258ac4d911852c3e28089a2960b136441f4b0389a229b257ec81d09a220424ffc04513fd2bce2e1859d0ab52bae4f8886295c708fc1958123032e0c9c1cc8adb856a071256cc0eb01f61dca545c4ef01ca2a2a4eec98b047e27740034717834206ac34446cb8e2e1b2a56ac50b17252abe21d8aae834b06942934a1b9436208a569c4450a4d2b461a88667179e0dd442e8bab058226cc2974ac981d603ec3c14ac78e9e262c2978392957f0c4c075878c888b1d3c4c58444957b25c43cf8444942b136450a4ab790e620dc19d88ba838305040e0496d92da14ba542c87b120e1b242338a84942b285443d41c18382171254ec205042a1e0a407ca230626203c1884a9b805e00e42054a9988ae084247ec9090c5623f24bbc01712ed2a5645c834110692a2657989328f270c1c3c9887c950b03941cf4a7589f6232a192c23f064923de11f88f6901f00d43c145fd8b7e01bc1434307860e17f43fe89330c56244c261880f060e17f43fe862d112a18ac489812314ea1f54194814d00c2238253ac7d50396238419442ed85da182a539c6291265216642c878294e314642524a6f92d6244a531c1cb037602722fec80f060e298c2fe8901139e24f2531c66f101d27464e8881c94c304740a542198432081c3c14a5f8022006400d874894b7051452cc0f501d21e0a52ac6871281180e121857c80e308dc301403b843201c401d4a45811e075a4ffc0610139203e40789ff126618b444a49ff947a289418389ff098a2efc5e34a3d94ea18a43168890947723143168880944b29cc316862b111527fe3ff862d0fc5203e18389ff144a24cc3fe86290c5624ac4078912946301645e5814b118e00d412f4a2f95de24f2512c307144a28bc2628a12945f0c1c5778900944b24f45068a1f89b22efa4ffc9ff142b230c500c33b107d12de50084b6941b1ffc31587f29407231431588b893ff280c506862913fd283641d833b117d280e5e489fd140618ac4ffc9ff1189280e41a833b117127f626281230c7a27f42504a01976627f62b9871e927b24f4314862b121d24063ff86290ff10c1e1838901126527de3908782838b16040e2857893e327dc1b089f093ef22641ad880a93a3140410849b1922618bc49549af89f6268e00c801100361e2a1f1c01104410f861f183e10837106c4cec01900360f124bcc371103925de121867c92eb0f7424249678b8e115c300493b808e012419249019276240249ec92d0c5e245249dc3071276242452c8635116124ee183837c92030c1c3ae48b186fa25e43228a6e8123024445848fb812228f2031c09100c516be04885ae91ef02445db472581221c92309c0910c251e46048879091df02445d048ed81222b520b4c09102d11ab604886ac8d0f024434348e981222802472c0911609004604880108033024400c48dd81222372171c09105c5006e048801a91c3024454448c7812228c23b0c0910ec1171604885c485b7024416d472f81221cba04ec091013922d61ec8406860f18b418388950c5224ac19f883f0c561d9c48947af890600dc24345a989f60842183c629116a1ebc315890f097a246419f883b060a0c1c01485a8860f18a445a8a51060d22d63d784d3116a166431c8be7116a16645288305067a00a445d48b5867e1ebc31584c110691ebe5148629067e1ebc41d88b513b224a245ac6290f5e22d448c48878cde22fa3d7c887067e1eba44ec0b9017e099a443c1310c5218ac19f8887113a2efc5318bc8916b0c14014489d860a0cfc5df8029106d1ebe5df87af1079221e41a8bbf121d20c627a86159062120a306c6150c1a221a44dc58b0a99221e2de858b15d121b627b821090630f5410847ef87be0f12381c92b1226287c44a46078096290227fc4ff09f61a4a2d4c92b0b5224a2048c09111ed15de2cc89a08123024400180910b5a136449d44438cda298220bc44f16310246418809111ed0bbe116889a8137070c1d8409993162c1a048c09110da15dc337833b116902462bb86610122105c30388b5059602641a8809b11de0ddc336869311d223ec44e81af0706067a04dc0990122181c45a82cb0aee105c1bb866d0d2623a447d81af063a2ad44724099849a026c04c82ef118e0c445bb8313043e1fba04cc4430c0e22d41268099110d11162978baa8133026c04c8311062600d411181e51201110e30388b50aee19842218445082e19b447488fb118e0c441898703043a0344079835f01d603bc47688e111ca2f8c349862311e7119c285839e918f181c45a8887866a221a3f7c249118d181e33785768b93165c55f458d86d60eea2bbc57712ee23a22bbc577110e0ce42c645778c7615dc26088e48aef23ec31d8639012213342d085970aee23822c6c68f0fdd15de47687a711dd111e17b8baa88830e0c5d542ef8b1a15da048c8f311ee111c22085c9012222d433b85a70c0102461ce88f711e6105c4b385a90b2220c45b28335110e23dc2e488f30136024422084470cd6) (ReplayFast.packedGroup 6 0x20fc262898d1069272648280af1276131433383351112201c445850b158e0fd24d9c913131b142c5a3493b815e22c2488c8bb015e223419a8836920b02bc5e388e7046a1dd2473c235104522c64618335112922ae10d873e9147199c461482b8a0229923f7c38911311f1e1e785508d8f2c6448340af815e00ec23786c7007624ca363c8b112c1181e458875c88df00ec484803b06f9051e2248b5e807702bc0a38a1300750c96032829907bd00ee461814700ca00ec0a380af05320f7c192891d053228041efc0ff02960c540288047040a0f1424443618532103402a841300e20f7c02483c4864b02bc0a3803b05320afc19281590c0e0d8448e891308de24aa247c4a9120d11be4928907088b1e9c49743618c0e16ac13b8055042a09a2192c1231622284450e89c885d709dc54e8268853303ac08d814a84ef1a1c175811f0b8a2ec201dc0af028e284c48e88c3053202bc0a3803b057e09dc43d881d13e206bc489823f0cce27743828327047e0cac08f837b07460adc192823f0b36099a192c05f15b6027214cc0af028e00ec15f8277047e0cac489810f05321a0c48342998a16119c2548a5a84ef08fc0918a11142e0c9450e8a31078d09d62ec88aa83bf01941ed85a50819059e3ea89250b4a103403887ee807721ec0578147007601940ef8277088a056415f86670c4a24ac489881d0a7e06bc1b087c70236059c5d5838305ee14bc3d2879d0f421c3435f86c30746123c15b889f125e16ac363416786c206bc285853f0fa6235c47a86250cce2eac1c182f70a5e2d1c3d2879d0f4613c4274870d0dda1bfc35f875507460d341a5846f0a56054c0b3829901562694185869d04ea080434047c780ca28740a589e50dab03f43c146c7957a26a452044458cce244c285890709522a1213bc147088a077e0a38065007602bc13b81df0d0621ec2a486971256244c483853f08ce2eac17b89850a5d00ee0a382bf015e00ec2228159124a181e03285a500e2103c20683df1482046c0a680bd0b891116057806502460534222896a8077051c15f80af007624920efc1231622284450e80f5078d00ee03282770b4a01c452081df01ea05645d7803a857f024c04a8399127509de08d80e90295077e5888a1101ea03a4303414783be22ec41b8147015e18ec31e8661139a09dc11a88151146165c1ab83830596160c3e388e7123217641fd8af10f4a1e8438686c30d8a0e8c2fc81ab0342107c2d08451122e1c9c5f2822b011109de55b81df828e02bc0ef863b0c7a08d41a982770bde22dc2cb85a1057e22fc346c8bd0f4e22e21a9c0ff16ea121a13bc147015e077c31d866b046a198431e83930706165c2d082bf04ee142c5e887a50f461c343aa8353035e0d5c1d183f510660b2c48243f5895226421a9c81110322bac40d427784ee20d215fc63d02462844194829d87fe11140a642778706243c488881307f60b2c0d783571365077e0a380af0c7a165c0ef80af028e09dc3df88b90a1618f42c1863b0bde19844328829117e168445e862503f214fc44c82f7160e1e943ce86ed146a15441e484890d0603444f8830a84ef051c057863d03be219445b862711320bdc2cb80af0c7617bc330863d117e17642d088bd0a7e09dc45c8467057d09de0918a1104630f9c44f876b0f3e29ec58341df828e2b4c4d08597028e2b4c4b0866b06a620f405787bf106a208c3d5882b1342160c3338319107616842ec88390c4a14fc1c98a1b07060bdc00387a50f3a1e8437f8a350d7e1b0c1a5856508de2f9414e81df04621b1c36a868104ee080457f4353815e051c56987bf12c219ac333833b0d1a0e4c1fa83830f4a1c34341880506a62632569c147015e18f456985970c7619ac41e88330c7a20ec58a88350b421e9c41c4b15907618ec335883d0c7a28441c983e707f616843d08b1510712b4e0a380af0c7a165c31d866b0c7a0cec43b886f10f22c8c5698870964718ec335887910ee18f4508839307ce0fec2d087a110ea2c56361889e95d71e9c40b4ad38b421e9c43a4147923a051c4614ad181d6272607d83c6828f051c057892b107e2c6c4318913140203fc4e44a0190c6244c2858667120e08d440e81af09de12a4569486382462c445e68ac887eb218c2978870828f247446183f5107e051c07f8b14828f02bc0a38913162a2726189823515a206bc40e48a186ae2baa3dfc12311420ca2369c5c313910fd65008667107e241c5d583f51226142c254852f0f461d544c8881d01ee2c521faca0117560e0c41f8667015e048c2508b1b159208d419583290a62207411381e5088a21743df81af029a0b0402683ff07ea0e8c2ae8709124a1b4c2c381f704a12c6e41f8b15867621ea500c0af140220fc43d823516220c4c40e8913035e2b42588c123029602d60a480b50b8927262ce89c8828f048c250849f09120fd428c818f028d2a16542881c960b142458842df8c421bf2057c4d9015e24ca169c20304be0b4c16f809c957b047c032868704ce09a41918a9b08c21d82057c4d9015d296e55e8494948b189c0728b7e888b0634522839886a70d5c1a988048383081410a878a815f070448e403b87be00ec0578687068d070646181c10cce129c4e589b70a1608d440e844513210e7e07d83148383230c4e584a70382043c4db850b157a020a0e0c39f00ca)) (q (ReplayFast.packedGroup 6 0x252c3aa816d08ee2644211806b160502fe1b184ef0cce0b1c05f87590ea21a544a5816d08ee108c5818b46817f0b1c164836309de199c58281a50a5a022403780bf13d91296529880f107d107e2b9841f14a6203a20fc4a5107d02fe20e841f017d022622987290e4e0a2c2f080888ae71a8443982f9094a208c2b989570d5700a443c45738d4221ea252c34105f300043fe855300021a843f087fd0e7a1fd4333824d066a1f8c25284a717c618ec31e866b0b06233455a87fb0fee1fe41658623110616f43ef83750a6226d417c8035021603245618a16894b00043fe86a10fc22e6c3fa8667094a0ddc05287db0bc62bf4328850b0de618ea252c0010d421f8419a87e30ffa093439e8b9b0fea199c188803505f202943ed810b15fa005c06485050a160ca419587f30562129412485730c7219142f142f986220be407786ab16ee079410487fb0fee19f43ef83910c4616f42c5888315751cf62a987f50cce0c4c1bb8375014a1f6c3ef85e3035e0b045ba831d0de713043f946af8cce23ca355c66b119614042b5c5c70ca50a7e14f856a8d43000405788bb0d071f9c18280291792219c4ab88c28aff19642bf865a8cff11ac34c40af867a02ba32ec3cb08ed183e276844b0a5915fe287876c815f0004057833b0aa7000c3ee43df8a02232a057c001067a1ff2000c001015e21f41ef842586fa24241a9c4d106a50f7e0008932865f03ac07d8746815f02bc0008897065e2312131c2030472098a1c2c4cf0cfd00060408385142600021c2c4d90003247400080810aa6230c00080810aa610940008667010202bc307865d0afe22541c283df0d06244c40e8487175606bc1ba852f10ba1e9438686f307460adc164892f00ca26ec2d5810f04ce1a6e113856087bf1a6c3508a8d00ca0f7a350c18f0a311a6e07f8a928cbb0d444a8868311422012307c4cf000115fe43d842580020204212855389a2284a212c32f131906260a5810f0ac102fe4e180230aa611d2000c57f0102000405789d9177e06240ac80650b5a299c207842508ca023c05f8bd9113915fe26c80008aab0b240cf4521859212262de8af0831302044538001920e000446140ad84ce0994343830d175d000624488a3031202041c2855508fe121c40e835106ea06bc5d5885d015a12a44898065079a11341d187050dde0002226c2b7059209a42d5892e879b2a741868a608003019448982fd035e1f4c46b88f5070a04c437c898b177a0d2c55c865b0cb20554136826f0a0a14842e98a8d153a0f341138561022e1aac35786810d4201b400082c70d361c2c1d143cd8afe099449585ab156224ba056c4ef035e121c1a88385168e14142858913151a2a741e686ef01590f3654e848706a21f4c46b88f50d6e1c141d182c7057201443c1831503b603444aa40ad89de0e140d78b470a16143c28482fd0fa6235c47a81310df22ef41a5815504da09bc138860f044e158408b86ab0d5e0a2c34086a100de0f340718001058e113456f80ac8c1f143c28487d311ae183c1d1870b0eaa14b421c892f00ca16ac132460f856e1796032825e8aab24dc0c441a58a1e0692244c907118606241c284a71146020449b847f103a06bc27784c31365121e511847d95920c4a224c43f087a19721edc5d9115106264c684d9142602064888081031217944148905090e22e44f8886507b6165c4d043db815e220444c838901fe122445f83db117a112423e898705dd153e2a7860f0aa9121e2f2848710511a463128ba88bcb1f1c3338081120a02bc4288825070a2f1c41180ff082a20d41c9852f0f4a1c343418801035e0d5c1d185e5104214c41ba830f133222aa2f2c2c913ca20f2294c42d0ba1121e3e38081120a02bc3ba841581fe18ec4c78b9c863f10e42f284150ef611343454189810227c4482893b104603fc39e8486810302bc0c488810fde1f1c48286910f8e062445b8829015e2204482808108920c7c28588b90c7a160c44c8529156a22fa294c505045a17644be8ab10ac21e8408786c3093a0f9c2b744498bde18ea18fc0af11020c7c45c8ab3095213bc45f85d908fa16243d187a10eaa1b0c177896f117a1684224431f8c7a196c3d086c30b2e233445f82ef117902060c4880b13e2219457c808083131f1c48280af10a2209447383850cce279441e81890a0a142c41a863d0b2e233441d883915621e84361889f07ce126a0c4c83313ca20f427781af070a1eac417866715fa2974254863d156a23342c1883b1072176429f865d0f461e843aa86c30a52227c5f283e90e3a24fc227831f0d1606240a9839294031db432c48e790a2200447389f1815e2f1a224c4670a4a112432d879d0f46252c36f8475150e2b524e6c62701b22a7a428c335139a1f1c48280af13e2142c44581af0c7619ac44982cb07260d5c428866707461c144c58ab1156a22424f8c0af120a21444f88ab3112127c64f889e5112527c60d786670596176432e87a50e1a0e8c1ab83928d9b03ec36649e58cd6293a415c66b105629e24e6c335139927762cb8a0e939b02bc40380af046a0cec43049c9845a2a823e3c93b107d103602a8039081907ee0fd87c6843f083410f8782931b02bc44a4905920a134441f80af120a134445849059222241441484d91275241648284a7015e199c4e48825106620041c284ef035e) (ReplayFast.packedGroup 6 0xa6400187fc853301441ce81eb0356093e458883e83d71f043f141a180be053a05ac2c916dd014605a824f073a2b8c0284167847e0712028c0b500a2093c220803d0122019401e84d508e21b24495887b0342048c08d891302b2059c23382b9125e14fc558879d088e1afa0d0c7d50656053411d872e8273167c58640b580a2093c01e809116350146127805102720e7401e80b5034208fc15f83270656065c08d81c5056a02740f88a9d0b3602da0d0c92b09ae284a09cc24f00a200f41ce813903d60afc14c81a1053208ac18a82451776087a14cc4d715b907ae5a5892a827311041278051007a04e425f82990122218a09cc03d073a0a6406382bf03d6119c04888d70fa623d449284d505d6217416081f7027208d4189822b103a0d445d58297048a0c9c19582b5021e046c181878303b62cd45998581125e0f9c1ff85bd029e058c0ce87410eca0e8c24c87070a22144c36b82a286070b0401e84d500b6053c0ce83a30e0a1c1c4c586d7146a196c28885130af20a8e0fb88f50fa6235c2c18593125e16f40ee82c30d3904e6175885d09aa23d43e988d7073a03dc07d80eb1592207442c81db179a090c08f813917560e6414b82b50b022cd41fc892f0b7a0a8c28281630f4a196a151c53b0c8a14d20b1c3630e1a1bfc36e83a3050e1c5c0b1806d0d0a0c0c1a64299812224aa13fc21b04121e0a115c4d50e5e05240a7811f13fd07ae41f859702b9031e0638912834303ac564821f048607aa028c24f088200f4238827300a102d625f812316220e4c50e8ad080a3158c17584d510ba02d413f838700ca0144164815905320d840b38583091102d641f841f05d6217411a881d09aa14740d08315043e046c05a829883430b041b188f50fa603ac10f8af3175624bc2ec8ab10b121e9457885bf034208ac13682a2883f0bac42e883f058208d440e836309aa1b1c4928587032624bc338845d07f6141432d87a50e1a0e8c0ce886d13f10fee338886d0a650e4e25f8a10870f12fc0918b11143a2b2217cc24107310bae1ba853108f90ae62d589d284ff1f5449784d500ca16ac14c82ea84e7093c0d5c091007906863d287a10e1a1b141d185f9034206ac4c0424f83d21ff20ffc965057e0c9c0cb8687013a0ad430441f189a62efa0f4ca210079064e0fb85bd110504de54e883e822b14fc2c38ae881a700b401b8b568123135c514403d807a02441ce86a110e60004069883706a21fd41ce81e9123a255c48d8665022a0b245cd837715ca2bbc139411586ea2152048c03d073a11c4350887311a20242069c39d007a00041a087f4819f08342ad40a186220ca41898327006a03240f2878a807b0e743508001007a0226067887a807b0be42208115032604dc25781b303da199c2388bab11ae1f4c47a883f12be0c54188885d01a20d441bb881d09de09fc5a38509007a24bc4eb86c7124a07fc0f880d307461c14383870b131613cc3aa816d0a5a01bc050808881a70ae4163869d12aa1a0435d802301a5064e08a839d00021ff209bc39d00022bd408ac24f08820be40f6839d00020e1c1888377014a12bc1ce8311022a2bf42848393087a0c5406889b5026e00f400184af073a11c408a8afd0a16199c0c94387849e0e740008552849f0be40f68667073a00042388341049e0c444da83770fbe1f6c05281f7035e178c3fb831d0ca2271c3f940cf819e1f821aaca2b10390be61ce84710121033e014834110f2255c411409185f215cc04880cf06aa069c5cd81e9068220dc4ab895f15de246c42a89190cca0b241b1819e855f2a5c2198427055e079a1aac0910ae60be440a837703c20d0441b41e1944605ac4ad40cf923a02462b982f90002199c25781b301220ddc1ba80a5019e0e4c1c1811501ba13bc5a3843d0a12142c1a08137007a000c0c9c075152a20f43288b8c826f000c410411587260e0c1bb83510366199c26e8341070e20044ab8aef1036155440c40cf8ae602441ba837706a20be40d984af0cce000440e80dd09de0cdc1a0889511ea2f3c5d5885d107e2d1c28285090a1600f4489892f017e0c34067802d0216032453540cf8faa1f4c46b88f5019e089c11f892b022a11341d141158e0a1c1c4c581e309e604544aa806b02d9033e0cb868704bd02fe18a8215040a2a744fb8127142e033c158819281230be42578573000202fc19b834108460c4c18880350122058408580c906520cac1bd82b115fa142c0f0403d86ae12bc0d984ef04fe199c16483a30e0a1c1c384870b131613cc4a586b10eaa0e2c0b684770c1e01b403583bd0afe00f401f813683c3005c0018249156a2a52048c34106260c4401a81e107260d5420f8801107a03bc335873f012215ac00d435586aa0e0c19b834108460c4c0d9866705920e8c382898b000e0fec30f8a2315de2d1230fc341152a2ad441d44238b6e20920f0c42303c1107e5118957083e00722f0c0ef02020072211c31314460c444af80350e35107e077881a84ff199c0d2c50f168d02fe22082f9036612bc3338573083e23d446b87d3103a037427783370682225441f895f101e0c4442e80c3042e0d8c36389250d5e244c50b8227047e24ac29f80bf0f4a1e743d187a10e1a1a544a58755074605b423c81a505720b1c036827f0c3e1a7434f8680817f0d8c2778667017e0e8c383870b09e6))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac34389a88207010c3fe806500a200bc43d8307073a000427a84cb12d203c43c1823701fa05a442e81eb0f7e24ac0b388ad10b103f60de8bb081e303f44ba40ad808600bc58d408180720f12028c02f008621ec1838051120d010e0178043010202b4183839d01e102b61ce80ad01e300043368960815b18a4316879310ee12dc430408180860204183839d014d0206017824510dd010e01780430fba284c3f08307006e13343f8404386761f8201dc0f102061e12017c305048a0e74017803b0086241c44a80ff0c5a093a021c03b005e0e740218081012200043168a3d0aee2092040c03b00861344017839d049a024404084151449010e1828245007600bc1ce88890c5a029a01dc02f0ffa02b42a9402f860a09141ce802f008606bc483883f064a12e42658a89007506be021802f060a09141ce83531066287c04889030c5211ba021c02f060a09143f887fd151e1f72017c305048a0e741268043035e241c3ea80ff05d60c54139892b04ea218c544800109ea25a4242821f007200bc42c819707320ad42c083f30af109d625c84cb15120202139c0ff073a18a4127c993000106be021824d060a09141ce81af012202041a9890313fa23f20d7c39d0c52029e048800080870c1412287f10ffa010c3fc88d90ff60b2c55a8a470fea1fcc4bb81af06260ddc053831c835f041c07987848087010c42787fa8087291c3fa82cb099a0a043ed81af018e1f92020c043008215b2122c245006d00b6016824f073a00dc014833d0f26009c221887a84cb0d0419e8822836f13945a040bf903a0ddc252402d805a02fc44a8337049d02fe13280370c5618b40db8824805b0994127813108e20e74139883f006e18a4544892b047e00b405f427384ca00dc314862b04e62ad4453883a84e728bc41a42658682093e01b8307048b18a43168245049e21ec430887713fa1e4a127c0370c5a093c51e8a25156a2252127c245006e18ac314824f151224ac4db8862849f00dc122862b0c52093a122c245006d093e048839d046a093c09184c512d618f414e84a0849f243c2cb8a0f122509164808a0d156a1ff2120c83f0ffa121c43d400988ce00220c9c2c5032507ee18381fa835718c40d5419f8952067a0cec4a90339018e33980628013185c004422b887e0c7a109c6291149081e2c288828327161c0c941ff87862cda0fdc4a9148907c62c286b283d7199413a41e98c4607ea0d5c5871391067e3138a8a833b18ac56a4169802a0b4a0b1c62905dd052e5a184228277010c5574139896a137a095c369025504a60e587b8823313d44d740d386d6288a067c04702520272056c3350fc501764718467087610fc21e8756807b0ef41e1854a806f00f41ce8051067a0d0419b81e910f620fc44a81190ce216ac22e8037047e07fa01bc67108ba20fc2d58037062a07fc11d8253059d00de33880cf06ee11c43ea8131061a02b401b80d3021500de01b805c81a7023433880c9065217140cd864d163d017622e85ab00ba034c20584bb02b104660f48051068220fc19e887b066e22544af885d11ea1f4c46b813108e20e74497866505920464495823f0b3625ec3b383270656065c01683e712260dec0878313062a119c2558bab07320ddc0f6821715020a5c40e89250d8e1d0439d85bd1672058a08cc341107e0cf443d895f10ba0b2408c8665124a161422085208233085c5d5831106ee20740d380c78cca0e0c1ab819e805b0c9c195819701922a7440783770732042c153802d04bd02b62d5868700e608ec13040738b561a1c5e9809c80a300f4028866504e61ff43ea892f018e07c444a8937090e01cc2ca84d500ca093c0564073807a01441398665125e031c0f88895126e2e9c3ea80730ff9031e028866504e624bc3ea87fd0cc200f41ce80c71636046409c84d500ca1e4209cc23f0faa0cac0cb813b14a90466139839d007a01443308665018e2c6c49787fd0232135403282b90296048c0ac411984e60e7401e80510cc219940638b1b125e1ff408c859f02d204e44eb80390426081c3c180e906f10466139839d007a01443308665018e2c6c49787d50ffa135403285ab08ba034c1708277144d031e49780c70ff900be12282430e5e088c017814e818f1f5426a845d07f6031c588822b012e146a063c0cf061a031a067c86d1555031e56484d508ba0fec06381230a2e0cac17c8328818f0c4456484d508ba0fec06381970a35031e3ea82410e5e19344fc4051807a110402880cf03d606ac13481f10faa00f4063824f0825031e44a87d311ae07c41ce88b10faa00f423889250d8e11fc243881d06a20dd45d5885d05fa13542cd8065049e099413381ed026e103418683cd056e0f9c08c814b029e031c14b82d9021e0674233892f0e0a1c1c2de87010d321b5c14384990a8201bc03586e2849f019426a823d04721cbc564814e82331cbc0a7814900be046404e419d833a1cbc1d1823d173d07c61ce824e83d707ac0f887fc819f01442208299054606ac49580cf04d324dc44a40cf819e09a45d3892e84d3033c49787d5007a01ce238806509aa16ac22e82b90ce201cc0ac8269042a2c0415442698b56019426a826504d20a94343872f057f04840a640cf80ca0afc20982170b4a09a4152824b16ee192c06742bf924a121c2c283750a4221720d5c1ab0547) (q (ReplayFast.packedGroup 6 0xd8e2f3813c847f08fc09e43618b2a04f21abc59902790d4e2cd813c8683165c09e433b8b1e04f2166c59302790aae2b182aa8493158c124424b8ac6092a163c58102790a2e2bd813c82b315f409e40958ac60562049c9410279011e0498047085210b43ea804b008a134c2044093808e10a421687d5026a012c02280150016004c3c58409081613042d685a70b2e16843e287ad0fa204f43e5822d105a1d1a023c00b0126011c3d6828b0faa022c02580450b5a124426c80028127011c3d687d5066e0dfc3dd4047802a002c00980470329012600a801300160652023c28b0fa2025402580490bd20cec16381350fb218b43ea80950126022c0258045002a002c0238013045a0cd43d48a490f16146433185a109b21f2c24e8a090f8a1dac285879f05990cee02587d5026a01140058047101a0cc419c87b30f5226ec26c8054866f009c3ec428b8faa012c024828b0f9a16442be428b8faa004c2f6801500161f640138bff0ac6169c1454335867204d2119c3eb0d9608ca166c9a714f90b1e2c087cc832b1dcc0138746826b04d43da40cb8196065209ec2c7117e04f416689190cea271449543258336146a09ec7f9027a21dc19f892b000620ea18fc06502460c0c36d8a6285df0bbc31d431d860e281c000414194c6050436d41df899e077a166c2cd12550c0e2618a8286030f5c4df42cd86021a3c166890301e2221a177c66f00010b3649582cd0cde0bbc4b087f886031fe4177c2ef125204f4014892c85df0b1c45f8673060220ec09e8877067e0bba180c95712550be6230808f0b560b3a09ec2cd05f204f4448830306010c36266863a860724ac2db82f886030ce441d42f9925619bc3fc868f12550bbe3fc8b8b12550b8651a860c85b313bc4ea41a787760ed41cb88fa8047008c0d3413d827a24aa169c017159d04f6166866f05b20b4c1888313006a18e431d813d05c2058408580c90656095c56b42e185a618ec09e8313062220645a28a5303ca130433e42d985a60c441898035133203fc3a681e50cfa26ac4968027110d013e1c6804e85a70dac166c2c7117d04f6188831313e600d409e874d14462b5a164c37b12d50b1e013892c857b141c24a42b98502230a15ac30705ee1a62154c1f5058a0c2c4fa8286823b047425042a38b522aaa14ec34d0696054c0aa884a853319dc5c5429787ba0f544ce428b88ae0aa20d3c753034d0a062f78acd118109de31289fb061509d607d87e70b6e2d0c4144273859a0af44d240fb81f602440008a031476131458840fb81d603ec3b98091118a00043148a03147622fc121871e84d31c4c3954183871a0d340c1865a807700ec24540518cda01444f3412d825a2b9a132c02701e22422130c6831189093e2d78652848b0c2c4e1861d113507be4ae898b14122d7455841eb804e2174337884883c7079433e41e1839a298c00041bd82021c6a017c4ed09ce11cc01740bf817e21ea0d9c33f106d05c6276865c82d316243e4412d825a0922078c02706f9031e0f7822903c502b621e843b1726238a050c0a1111902260f08836805f07fc2a8402780e200bc04480c7005e02b40788169004d031e038817100e202b4078816906a20ddc40e86d3018d05a627a84c7127103f60f28ae681e303f4017802700e203c440e80fd02e200bc1bb802681e301c4492802f01fa009c078807110ba0dd40b840f1836601c448e80ad01e205a20d3c4ad130505a62d4861481e301c405684b51226142c54484a706c617b4333802f034e23d446b834102d220fc5e781bd0b562eac15b82c70a5e03c45a387a30f420c3427284f109d21d54295848b08a610043948941051624ac2a085b904e2177c35341b3815a01c41ce867b048a01c41b18171018f01c448e892f073a19ec0f581b3005e069c18c81bd1756031c38141eb815a01c40f5824590ba0dd42d488ce83d701c405684b5122606cc01781a706c605c40dec66700e22f3c1d1896d175503f603880fd015906ce16582c9107e257c42e40fd898e20c2056c071005e022403880ad120d03c618a8261020e03cc50a40ad80e200bc1a080ad107d03b6529867c80e301c42db802e80e303c403880fd005e03b413284cd0c760c4c4cc81b3020e1cfa0d9c6450e6a006a038c02f04ca03c426680fd005e04c40388311062618f4573812d0b9106be3d7848307aa106a096cae7012e0ac4096832881fb06bc07e85ad0c8e18da07ec0fd1442009c01740fd97562884017837715ca0dd40d784c10c7a169c2cb83411042200441e80fd107506be0178131000603c4510802f073a0d041328a95106e0dd40d9884f10420c74164883c81e300bc1a080f1106505c60178337068205a444a883f015a241a027c1530a1e013c5de41698682059e05b883e82970c043de410387c210dc0b8848a81fb0b240634089866e2252013c131073a0cf4044802681e300b401b883d0c52236441d40ed868200ba067c10701e61e0a05bc999101d02b6016892f049a00bc19e803710f618a4544892b173208fc2ca80ad024e0b6409b8260815b09345cc823f0b2a049c0678137016d01c61ce83370295014618386a0803b041c079801c808703b436a402f80a2010c017826880a3010c3fe8051005e21ec183839d000213d426589690faa02b407880650f0603f40b3892f020624942d2807082cf) (ReplayFast.packedGroup 6 0x6c1f142698b5209a42e587951196133c49c42698ca619bc4838939099e1ff2080ca6510de13ec49c86530c6a133c1e987e0813b02741e2409181e2024407781010a621dca057c0270ffd0246078884880c70d0431e405d88a6194a001c00311ea09a45c088b28007000c21d85ad11e9000e18e800311c618bc21e88eb0a7e02bc4ae877d00c623c4262882f00ba22cc334809080bb238c18e862f098a000c21e88eb0a7e02bc3b786df00ba237c56588f4887b10ec2d088f4887723d447c802714a222ca031c8f50b4e1af447a405d887a10ec2548b92800723d42c180030d7a23c2001c8e3098a000c46f84a911f2198c02e400391ea0c7400188f10b122a3c41740038b0623d418e800311d6161c4ed882e800723d4335831d000621ac3ae8063097d131647a8269010e22cc0cdc2ef0c75063e28d818f033512fe01388b2863b0c7447a84bd8682294225dc463039e124223bc35d08ed040e27e810284c316ac13044858986121225bc62d165912ce31689a683c3023c0f040018ce60002256c51d09b5074e28e81d283af14740eb44a58a3a140a251c51d0cf5029628e80a48943147428c40378a7600da24ec539006d126629b8036892314f401b41cd839a00da0e8c1d1006d06fe0df8036839f073c01b447d896600da232c4bb006d118e26a803688bf118c01b445d88be00da22dc45d006d115622d803688a713dc01b445188aa00da224c4f9006d10fe3388036883b19e401b4357897a00da1a2c4c9006d07260e48036867b19b401b42ef8cea00da168c4c7006d0a6601b84c708f900063388000815b0de40ac40918596138a043c4d3006d02161ab800594a218e4336800080070c7447c8003067a23ac47a843b010a2214198882f053223c444f87690ed628d43cf8565109a021c0028036810f198c224866f06f61512042c003067a23ac29f88f5060e02144178587015e1dbc36f80870cde0bbc4e78961094e02b446f408791ea0244001408591ea0c641ce800302620cf44758087010a10ec1268299068a23c437b8585113e1b043b4895d146a1df42b282d109c6198c1e8c091006d000e47a87ed067e000c417433d91ea0c141e887ed067e0cf441788b312ae25fc47888f90cf200a401b43d193d623d218ec8b304d3009c47c415d8b5a057418e426185d2282a057c43b087e15a2000c001060e02ba000c037060e0004130415f86b22eaa05dc15f011602ec0bb424f86ce0c4a09fc42d047604fc36d409388a6024a0e0c2dd06ce0eca0d3c3791011068620e83d104d21142094c1cb03410226094828b065100de01b88bb004e247a01bc91d0cde1a3c48e85eb006e21cc48e81a701121fd40e089e3106e19bc562890b102a23fc06e84e506d6245c3118b410e66253c12783410b4e246c0b488550a620ce4446812d0625093e528891c8337066c1da41c18232069e044803710e624741b5866f0ca629444ca8311049e155c0d3888d08ca1fd4248899903820ce441b4491806a042c2d6895888cb190448e41a7923a19bc347803710e60dac48e866f0ca60c445288557049e02242d680a186d60c444ca80350cde2564111895303ca26ac33e4089806e21cc48e836b0cde05840448a5306222c3c3298935132a268c3fa8b25086a079419c888d0142065c1ca815f034d027623281bb0139122614b848a890b0de408e447f89722c4223ec119035d11de0a5804888e7017c0a6446f851604d2232c3c507660e54216445387f6017c145440985160ee201bc03712390ea61d4832d084d026e08f8371084e026a164c2c9156106ce08f808a806f0c1c20488ff036621a401b8a2c889b136421141b38d1e1fd45bd81b288870d6c18544418b960f5c3274409923e009c43489610812000c41b440992c20cfc3fa424f86de093c46e89bd0f16173c00c418b876a0a940c580bb0115069e20481768017002c0d3431f80160c7a0a0c00b0281078600581e0852f002c14b408180160202039c00b00e510560058414885b002c5314427801623ea20cc00b0c25102600588ee87cb002c476439980160e621e2c00b11d10cde00588e485c7002c171433580160f1216dc00b14810a7600584188517002c470417f8016231a09ac00b0ec1027600582da8117002c04e404b854a091a024c35d0539011e11c828a808b13440a440158a1e05fc29340139422048c25f8a708017002c3ea85ad009229443ea400b809604d400a8013001601143ea873f12c2109a022c00b002a004c0238044809700540058013008f1f5419b8c02808b0054005801300961e143ea8047001613644ef80450b420f92025c00b002a004c19a4045885a1f54023808b0096011431f84090b4e1192216c7d509a600540058013032a26243ea4335866a1cfa213c3390f090be62b182f885a7158c169413d93ba04f2096c56302590b3e2b182ce8847250c09e426384c604f2159c2b3027904e609c813c883f2f3409e441b90c604f220ac8f70279104e4bb813c87ff158c4d843fb94ae04f21fcc56312790fce42c813c87db180c09e43dd973204f20e2c1c502790f56251813c85e70bcc09e43cd8ef204f21e1cab502790ebe5b6813c87472e0c09e43998d5a04f21c9c5630e710e1e57b813c8707158c2b8437f875e04f211ec23d02790df62ba813c847308e409e4243848604f21bcc3ed0279))) (q (ReplayFast.packedGroup 6 0x159420a875a813704d40e180930016022410c8925063e244c032811b0926026c09fc28b064625942228932813704d4032809b023504d6126800b011204dc43d8219124a1894049853f063e244c0f6881d175604d4483846701ca017c15a86e4826b09340058089026e21ec17b8219124a18940498471026a03440e281e50406098442e817b125d04d626781b302520e5409a411b8db610b40a24089863e244c032800b03da02245da811b10f61b2448386db085a02640a280d101d220740cf873700ff1bb45d5805f85ee110a005c13f0282017c0a689b7027e0504005809880e701fc21983248093052c024405f82a204fc039805f04b2102204cc06508c60532005c09300e604fc005809904b607341dc82e9125d073614583a505f224ba0a0c151047601cc0a0415180e604fc00581cd084e0e941964141823e0c8c37a808a813301cc12d813f00e605041dc809905150506039813f00160b9c1d28134827f0b5c09f4099812624cc032807303960b9c37a815104be0c8c2d2814d124a1e9c4e54073873a28cc1778073028208dc11d81b3085a0d1c1d486610126142c50c86730cde21ec0e28a59125e20740cf80990e590ea63378912868f048c2398418836710b409481b3029105061d4825f00be11ba039c06500e60ea412f4073939626dc04984d9063e0ffc23184cf00ca05042538227047608dc22e811b023e1e0c0398427068e24bc492882d1265117611b84670cc2024c0a2893315922964364887b103a067c3968477082b0ad45d541c58086241a0bdc35902f5024e11f871f0732023c20a80930bd2071222ac92f0cc624ca0e6c25f027e017c2044037839a117401b4239847202b2192c455064a1272249c4631525122e05481b50a4d0b5e16b842c815302a4293447793161c04285861b0926159c5a941bf80ca133c0a740a981521492079c0f3020e0a720abc2ef0016055c0df842707651166430812b8256201a220c635000910f6216814e81d703ac4a64419851629a420c44058606048c0f085c481d703ac53643f1929628d45a640eb951e24ca044c0eb023602221f1c6c5129e153c0d085fa84170e5c5d2417f802602c2076c2270e3d02c61f180b102fe22dc1b58907062225644ca803507e2042c3f8822303ca20cc56280ed04150fc6347890687c72dec48343e18cc60fc41a143d78b5a021c31f415785160744005415582aa055c1c143ab87660ed40df8426871f066424c40b18162070645b817f804e2422058cb2106ce02c4419820f03820b741d583ba81630d9c4f7838f0fe20c4c590833911120f944f0821b0f1a032419485c502fe0e5405881e687570a5414880b1041b0634106438f86ce1b3455f431d837e0744045420d855a022a084c123039e0534080c061051625aa040c53110bd01c61b48a52805b18143a540138dce04040098071005a085c2d18005021100b60808081041a00b2105c33911110206080831d041600b6009802d020216841c785590032020218ec101071e0c721d3c3310fc50e3e2208012870f009c46140138026230c01386e68007000c23b4273800609ca024c003009100be001802e8707000c4a441ff800607fa0dac0030369002600180088677000c370430180062b02152c0030d450a360018b5884d3000c3cd421f80060e3a0eec0031349064600181dc81bf000c345407780061a22009c211043e06440098b08802f037c48340138322087c3cb8191005a004c02e86e700ee18a410f824d0202005c134810f0246241c48984670952142c24a873b12e2252c3cf819f103a18443308001160e24ba0c8c19110f509a61958329072a088203bc02d070e0842009c21f032221ec3cb819102020dbc10f824d063a00b41c3801703221b2443d8bab05ee04040f6835106e2207448380e506161bac13d86e512ba087c126836f063a1934323802d0dce09a418383d700ee156449785830bb20a3411382210ade025c1ca82a507ce004c1dc8913033e073a146c1970e3e0c9c489851b05160e9c0cf8459093909a60c8887b1612087a110c1e50491087e41f8211005a0c0202ec2ef00b9077e0e8828a832306441b58101042e087c41f89f306761ff419c889507060c4a0c8c36b0202083410b802d002e1564040801913e610ac329866100ea0eac18980c9065220fc3fe810386722252016c549154a1b9c08085570b960064008801b002e1e54016877302062bb4528821e820704042e58011003617343218305044225fc53f4101820604042e580190036004419a85a10ab90406080810280a319bc028410394fe040c1084109937225fc43d410387ae157a080c5a10ab500ee04b8190802f0f8400b85590b96192449c84cd0421005e0ef83e10abe0a3401d84710b3a168414c8269002e083400d84fb1272122c26784050212040c080428d806a004427d848a84d30a642d0859d07c2157c01d8471042213ec14e893909161014079843704420a34080c653094609a408041df8b4229fa01dc5a507c21b9c2a485590aba1ae42e585c3154a1924457821700320f1c21e81df053200a401d426987c20c1413483e2897f0f4c3fe42698b4209a221ec3e10b96192400c80111272122c267810884d311c418285a507a60f841f185a104d110ee44a8331107d09a63fe8269099e193449c43e38ab215742e585cd063b) (q (ReplayFast.packedGroup 6 0x4c3fb82190fc609643f9815b0ffa1e8c3d089bd0dbe1b0c53a81630fe20d040ce83e7079909663fe80af158908663fe80af0432095e1a08638815f19bc05742198ffa2b3410c87fd0c761fec26084cd04ae1fc207ec0fd0259095e3f982350f4e1ffa129c37500a9092e1628b6e847f039c597423b8b7a1faa11cc28b076508de17e8698846b1ff411480af815e1f9a114c0871495030617b80c0843b087402a421f8a62015210cc0130fed085e48989b706f22842109c931004e0a02105c927004e22f20f5c66f075d079622d84ba83c725cc32f41e188a608420ebc01b002200641e341258b1604920eac99f033d074629f8985160d07364d4824a838b03ec3f34195933206520dec45308921a4a0d9c2fd07120d2a0d7c54704522ee20cdc33700a904ce09988750b4221f401389b90c7104ce09984cd10de188c260887108ce021c43e850b03361f840138865035e21843c7873b12961ad4402837110561aaa0d7c87d004e26e409984cd10de130443880870c722cf42d387a710f1066e26c813282f70b9402a413382f604cc4324125824a06aa0ccc70f00ed062e340821e82f70e742ff416b8cc62d4a046c627011902a61b581cf015105a64f1881c82a30dbc02a413f86ae292a002c5ad0009002629f83cb001104f62848656826f11d42358469070504d6150829e824f0d745de814b02a9047e3768a350eed042626681ae81ff0c1425f40db860a034e23d87fc817f005c44a40bd8a0a043c1ea40b9847a282a05bc0ff00c210f205ac6530a52120a055c2ff0cfd02a617783b4806f073c2318109076a0e5c145851b006d02860c583b280e312d403840938bea17cc14d80ab067501ce1a98238802b1424582887f015200540da407186f20dfc038849a80c7133403140718332128202ac05510ba01c44f1882080e3093403880b91086217400980930262028419c884480e302e4421807300e22082039c16106d6034c0b5871a80e301cc42e8ac510a601c442280b70026215c52885a70682216c116882d10bd01c605c884300e2058404981311432078c05a40b9812602e419f88208173278c42e40b790ba021c02a819b10b902d64218803070206f45a74095868a18ea049c07310ba1a3c3ef407383d6217a02bc0870845015642f802710910126036806b008b0bf402440398bbe09c42d886ff0695005e41f803900ae05ec02b883f002e00e409a804500e602543db8a1906d6095412b8215016e12b402a407380ae0c1441f80170476089c01c8093026a01143fe8419017e1edc50c836b027a06a44928257016e1c84483837b09de01cc3308455016a1632039c7fd120e12bc0938a7312662d1c282849f06be0fdc1f38073125e161410940738ce60b3a02bc83f026a024c00b807300ad02d605e82ce80e721ec11d80010b562a641674057907e011409a80390ffa015c1b780b902ad015e497887b0ffa217405c815706e220745d580db00e5005e01c8135008a1ff441f80b510f6015c00b8327175604dc09f89250b4a047a09fc92f126621ec040885d06de00a40ab413792ca0a2a060c35903fa09da02bc0b5107e00e40498135008a1ff4193887b0516015c4b280b9926600a4497405797560a2c1cb815703a20bbc08c837106de207442e80db0172097c02b892f00e702040a8405788be1244060805708fa01ca05cc1190172124424e847d0a3502d641f8039026e02d44834137907e00e40b48137142e244c10b8925026a0c9c195813f02f70dac0ab4169943200e2049c039026a01143fe883f05d20b74497885d02d2094c50c887b02a2024c4994169907e011409a842705ba2174174892f0ffa082c499813d10f6024c0a8c013124904f609b8a1881270c142b281fd0eca1bb40498baa826b00e441f823f06a60fec08fc3970516109c53b40b586d602da049c87b06b2189417b830b0052036c4bc8156811b067c0728920810318940494045907e002c01cc13511850086022839d004225ac423871e804304f416980451082047c48489eb124e2454010832906560ac40a8808d0115008626c863b073a02043a3832f00b60e7c01c814f082208d40104081821e245450785a71262136431d89eb124e04f40bd8311062a0d4407b881f01020b2c33085870c46236c3eb816903ee16f405a87650ec617542ed86dd0eaa0a1c161806f145a141c1fa417b922a119c1fc82cb0cc2161c31188db0fae07b4104885f02d216f405a875b138617542ed87010f0217ec51684a903aa112c15e411f934203fc268811f029e100c5cb411f92c203fc23f8915073a0234516823503ad02360f0862f02790116046811f004e24cc2e2817b121203fc022417b804e24cc4f58927032e023408f85c5012e0546113884109b204f4507814d0492169c0268931059602042c3816903ee235205ac5bd17ea28dc05a4133804e21f208dc11b098604ca0a0c027103d04d60138932826704cc0138a13126504ce08d800b026621941838065080904ce0918a1d00162b642618b108237002c45c80271229016602c813280af00cc02b409b872e0cb2049c2f702f502260e7849280170224005809300ca0c7c2d68a8f13d6136404a840c811304d40e1808901f206fa044c135049a002c044813710f608644928625012614fc18f8913120e119c04d8a5903ca080c130885d125e) (ReplayFast.packedGroup 6 0x12f210ec21d002600840d58223006a0c4a10ec1ab0621083e0758027159620a208dc289017616f408d41ab86d6066609a8828816f02dc1cc413d86ee02c209ac02701d5046e009883880af0cf402b403d81d60a24013803d04ed042601380a7851209da028c289007a02cc053403d81d6009c01e80510cde03ec099403d807a1132049c2af161500f61e880eb041e029c004c6630c46009c0988009026600840e2836b0b7a19bc08482648013176429f86290c46009c004879d0f421e7c51a86c30aca00f423384470c4100f602889cf117204dc44581ab02ba20d2004c02700a217640b58009139e1f0a004c6630bb218a432c837b0cae04f40b5802700a200242da85bb0b7a2eac1c4838b007a07e4049875b12ba0efc44f40938a1e198c2ec85850a7e18a43118551077a0efc1398439119100f608d89cf064620d2004c6630bb218a432b850f0cb205ac01e87e9001100f62c2853f0c521d6c4e1895d0f02227c09a834307d2113c0cc40098bb2161429f86230aca2fd401e854b040207cc004877d012500262c2853f0c52188c4ae889f00120fa434c8aa30e2907360328a0b04c608f40e682da841f136452580130415029e0758027026208741078307014e0876075802718021a3a109c2cb02a20eea053ca4d014d083e0998997038903e607c80b081d7181c49980eb10fa11043ae41f5855a02c20ecc0650b560e1416a41cd885a0532065c0cb093906de16281f50bf905be0e480b081d724cc07584250ffd03ae52180eb118902de04780b682d303241ee40b1816220720a0c097026f05440cd842d072a0b4c1d940b18512206c09b88010162050440f816902de20440098817158a1a3c40987db06721e9c403416f903e009c565880a82d302c4109414184ae02c633780b0826f05a405840f183b21df2058c141101501560098137016203c414488c300aa084209bc253025b0a24151410983da07f450c8132814302841944107839a099a06bc957002d02ee147883c812311ac06b84788043008434780bb012e024205dc09105420cdc010810902622b1408380bb026e0a9c17c820f111e04b412b4137820e02ec04882a70672087a083c091004204dc14d810702fe0424331816f016502ee0838021026e087405d81b702fe188c04882a104420d0413281ed054d09965fa82070eb60adc4c58a3f076508865288090817702ec0bf421d80422b320dbc5b3020e00840bf8623036e02440108ac5026e04c41508337020e05fc08480d105360c1416b8a5109ca0c7c1a0812d111611640d48022836f16cc083802102fe188c09b80910212034414d821d0a161e3c39d82d7129606da10ec021158a0c7c13e421b8cc612bc4cd82690bae08ac3c3875505b105be17f822500aa05bc252413780421d72048c29b026e0714083802102fe0424048880b035213bc14080d1002622f4311875d0cc6008c56288b88043198408480d1020e0a6c15e802104ca0cec3378347118a07041b982530622003c405832d043a086c27781a904161dcc31180c906520cac158822106970f0c45c802380462d021a3c88101e22222010c31f02620af433781c5004e008444b433b8cde04dc0e242bd820e0af418cc1c1073a300215ec0f1063219bc13a421f843a083c41c4195879e002209bc10704c904261298312805f188c57f854f13d215442dd802f0a8604da083c10904a6087c0ca810704360c3a084c66f021218ec240824e854f0a84188429b867a084a13ec3391069084e043863a816724c4497828f004e084c2f7836b04fa206c14d80b301761fec0e183b504bf0eec54882a7057902ee497821304fa206c0598259112502ce1b58a5304be2d3c18885e1162e0a2c1ca8397038e0eec0598649017509f6238892f04260dac147816104fa224c31c83130d1e254c00780c906560ca41588249068109f649782590d1e1fea12cc28f067220f202ac25900a9016602c8054816b09f405a403b84fa00ea127c24f00a90cde4f7805484c7098c02a432f84fa2562196c94500a909fe13f805485d70bac02a43258e460152191c54500a90c7e4af8054862b0f9402a42ff96a2015217ccb3100a90bc613e839085cf10c402a42e385c60152112c22500a90b96467805485bb10bc02a42d7937a015200fc01f00a90b5613e8a2685a70b5402a42cf84fa1742165c2dd00a9088e13e822280f709f403d42bd84fa0bc2149c29300a901e603c8054855f173c02a42918522015214ac29500a9080e10180548413082402a421b84360152107c20f00a90ab61b6805485430d9c02a429f929628d423c861b15d10a3e147892e85370fbc12f428f84260e742db87fb04ef24bc2f7868f125d097e3088b1284b72e4450441d589de142c0ea41e7851e0152039c48506f201941a980730c320b6a08dc881023620a20a6c14d0192053a0dac17f10dd02be0da860e812f1ff412d87fb03ce1fc400987f7012e01542de82350ffe198c10c87e30fca0e240578b7b0fba162c1628af1075d096e14487fc83cf004c3fb8623012e01543ff82350cc61ff40578b7b0fba058e0c984bc812f232c2e782590ff6058c3ee82dd012e26f410c87dd12be036c3f040979196173c1b782350c8a0f7c2198a9703ce023c04b82ad03a60eda12cc5cf06de19cc17282af0449058e11a87ff0cc617b446585cf0fca)))) (q (q (ReplayFast.packedGroup 6 0x16e02d80fb823603ac01382b90176063c17480170ce60b6407d80d282f3080c0214177863e003a0b2c35317ad05660ff854c81ef0b0407b8312829301941a989cb037e2ebc213802a801f003c41f4143807a24ba09ec0f9037d04be1428165069d041e13c810681eb03d40748782824305f42868082823f0f2c1f8411d8986106a079c8950512224a065c1bd02f2032c0bb40a98152020a078c05d037a015c24e8a39059d03be1508166817300f43ee40b5804209dc3fe40af80ca118c097809881531d0408f873a800b0014461406783ea019a052c1a3034900ce10580330cde2492050c39d06f60a2c04f80af1401022e15780a480af06f402b403381d6249431d80870512248c31d8033005213643fb407d839e097c0544051862a077c028407b8386051439880b0806700cc4924075857e01e40bc4067862a06e40e382e3047101461d983b505a60c72019c289124604d445e80210cde00cc1628b7b107100ce09a88bd0cde2dec0288033026a22f41b58021002204d445e866f13562434144803300a201ec2d988390fee01d4033892301d6265419c850b14be223c3af841301e501ee337836b0042194c4ca80110902292a019c033057a297a019c135117a0dac188899501de00cc41c866f020a03dc3fb80670bc606e40e3808b0672223c1ca80a080eb019c09a88bd0cde0dac010803d009601ec00d816f037a294403a825d062101ee09a88bd0cde00841b5804b007a0f5c008406780ce04d411488bc80cf0a2409e892280970a2408c8345016900ce10a82050e9100c61498291006601f2015c0b90859006e0b782c10775003600680ea80332eac1ac81c8801b19cc166800d12ce0062006c00d08ae00661448210801b00343258289042219cc166800d02a20b6400d821d01e200c430583ad06c6022c1b5805d051217b400c804b005601ec5b18067081e130c0e4883f02170cfc13240678802019c08e8121021a0522015c3d9086e00ac205404b83320e6439283ed095a22d414e401986fa0062018c489052e120c0a1840b03ae10dc018807a803719340064019832e0662008c311132a0cbc01a810a801b0b34339801b00220034025801908ae171c4b3821d0ca603c41b1842b0816019c04e824702b1012e00d8011059a19cc00c84570b8e08740258600803719cc14482cd0036115c2e3821d053e03c4300804b07da101c20582b302860c5c0ccc83f112a016e19881c88097174c096867300ba0a241f38379033100460968673059a017414481c100b6012c00884570b8e087430085d302b20f9c0ccc199120e244c5d588950c56142c0ce838903c5012e02584570021012e166805d0ce60a2400885c707b203c4305860100960df404e84ad080d016e3398289059a0de400884570b8e0f64300840b153603c41b1805b015a091c50c83d3043107061448782825b19cc0964199851602820b9c67303920dac096415f85ea057c185416983920dac12040fb83860eea078c3610f31025616c82bd0ca5015e16c8652800b001402b8864800b004c00281c100c600140e084cd012a0cf433088bd004203ac140828901e205cc2de819905f503c614085d9000a070426680211172284c41480f104950256002830d0381015e00281c1007a1f9c182828100ae00a40754057867a0252002c005007a1f9a002c0051052015c19f8864800b015c0028864814b01e414a40578026029412b80fb15f222f431180a500ae071406e8661014a13bc0d4834b13cd03ee052802101f60c4c13a8311002605a41e1841282d300d411181690ee504f633180ea81fb0c4c07e8310814b03ac0e2829b095e0a042ec866303a6029445c850b027a13bc0d48527135a05aa052c1d305360a0433180fb08e213045098829027a02945b985e283a70a6c1408663004203ec13a83130622074c41480fd072622f4311819283a709d414d82811382229c3464173942620a20b0c16103a5042e0b0810a821b058408640a582c2029203ec16100f901ee0b0807a816305cc058417782ee02c20bac175016106e60dc80b081eb03d405841c7838e02c20e1c1c301610b661b880b085830da405840e981d202c2077c0ef016103de07b80b080f301e405842bf89fa02c215ec50101610a7e329842b0032004400d8334808b0d74022428d80820a320e8c623053d031631481d080930d7402440b5802602d201fc03f0189075625481d4844313bc11041b786ca06da11dc58b0475092e2c5824a835f18a40d742ad895e0b62153c33f01750a8e1448aaa84ff1c440e0427d804209fa13bc02105d5099e3e982890f9d09963fe82890ff5094e46b828911a508f61448b0881430284193422181ba06a40b641bb891a01944db8bd7084e06ec15f4073899e01ca0bcc1790161087e31982fd0c4102f625980bd0ac1087623082ec83cb017446040b7899e02da0c2c1850705072e0e5839881af09bc138838280bb03ac1448387087e0a24554821108a6079402e836b039208d4144833f01fe035c23d420f8a8216e42a641c9826621ea0d5c6dd0e81066616082f11181063e41f811b851202ea082c1050161003e0cc80eb007a087410781ab0626003c5bb828901760084337811b0cc604fc0c784490392194c24e8429059d046e337820f106606ac10e8b771072188c18881ed0042046c14480bb04ca) (q (ReplayFast.packedGroup 6 0x241c3638041060a0dac243816901ba012417783ab06f62eac17e835d005a00e448984670956044401d872d1682281421084eb079e203c06181ff05be027201dc62d0dde1be438085610366052c24b826d046500e61b5803a805b00641ae80bf05fa03ac06e87d311ae00cc00d85bd0a7e00e4016891308ce12ac10f87890dfa0f3c1e58126805b00cc1ae801b0b7a1234016875b11a22fd2016c0330a7e03ac2ec82fd0c5a1be44ae898b046e0d3444f865f08d2054c1f4802d0a29012606e80eb017e18b43e988d7003600cc33184ef035212bc0258bab07120d740528b470a12015c35b872d0e9e08840b8841700921db437d879d096d015e331862d035212bc2778389168e1424052835d0df2262c02484b707162ca4110822b09e61d44156404b89de02fc3e988d7175600cc00d85850a7e03ac331862d0b7a0e2417e835d00720f8412d8b47089e112c117874280831b1c4838017017e20fc00c80eb004e001400d8033039207f41b282f501ca0c2c37286e90dde253c2b283530082034c0e7846300ca124c04c814d17560434087869b12c5010641f801b0066072400c8365017e0bd40fe86c7120e039418586e9129e15941a980eb011a244c014801c80770d4c2328379034e02b41878255081900660758027000a006401d8087083a05bc00d85ed037a015c0538490807703ac0138005003205bc16c82ef00ae08442288435019500660758027000a0064063801901d6009c002803b03920c1c00d8663006607ac0f885d90a7e16141ed80410ac900ee01981c90c4a0064075801b0cc6009c002803b049a064c07f8471025a1e5a01dc0eb004e001400d8029107e1ff40e1813c80330064182803b00960c640da404b81d6009c002801b0cc6006401d804b001e00cc3118162809716b4075802714a2001201dc033003603ac01380050032012c33185bd0d8e00ec0c982c501ee1ff419c812b143226541aa841304862c5c1bc82c706f6174c125899b05c21dfa025c58b0b0a003c01d866f074500ee160800f14460d544ca401981d6006c01481c90076011c00c8219074d006600d80eb004e001401d80330096017402382c5039207f418386970b7a00f448380ab1226142c2478331112a02a4030801905b2070c0a2807b021e01a404181ab050d02a60e481fd060e034407a841f0032043c05440ab807a072424682170f2d012e2c58047817220fa01dc1c90096017401d81c9049a03ac0138005009601741a9801d006607f418386970036002c01e81c300ca1f4c48380bf1226123c16c82f5008e02ac00c830a815703ac285803303fa0c1c00d86630b7a034406c80e7028a043c066808302ea1cec380897109ca28d4060874f0f3e00540ac405d806607240fe83070d2e03ac00d86630b7a07c42ec853f17ea016e1ed8041889e1d6c15d895d1316227c020805b02d60fa202dc6630e3a037c2878b068097072400d80330b06161400e803b0066006c2c28583049a07240fe83070d2e03ac3318027000a16f4005803d0386019448380bf12260b6417a850b008e00642548307061603440a2810f019a020c0ba80b10e821c0427280690dba1d3c29285f1050d011e254850b004e00140e186630dca1c040ce808307ce043c57081450ba6011c07a401d86f2007401dc0850ff9007624680eb004e00144db81bb00ca103200dc01d01d6009c0f2805b06d60174177892f051e00f409f804b0022007402e828f00b60bbc1b5816f003600ec28d80f0813b0d7406b81b2803b027413280ab01d6009c15c805b125e0a3c18280b30bde0dac0da89ab04b203cc4ca80fd08260072063c105132902ae04e80eb004e0ae402d830506d605cc33980ab018e093400840c7804e0ae41b5867301560a240c7801705d216341d9818d0736023c0b040ab85460a244e8409d8286031c144826704a603ac01382b900b60c141b581730ce6003407d86c7013a2eac0798131060a05a411680eb07120bf41ae8629006614fc06a875b0dde1be44ae80ab0d320c841a68aad08ce054c1f48719022d0356075803302620c140b485870c5214fc0fb811503d2083c2e081270dfa26543b586211592076c1e040c780b603ac01380f70571030627685c1023d029e22882ce80ef070c16c86730789016e0e4805b0212046a02dc0a70392016c133825301d6009c15c892f001a2eac060823d066203cc01985870a7e241c0fe86251396042c02f80d101c201dc2e085b901aa15443ad80c7056a0a9423f891281ab0f245b5407781aa038417b80eb06ca00cc0fe87e90eb61d9437c80c70dba04bc34282c304da000c1c68076821700cc2c3853f03fa1894374894f0aa20f242d484828183029c483801701a603ac01382b9125e063c17481d8814f072407580270182046c053810a8183072402d826704a603ac01382b9125e0174006815f175600cc2c3853f01ca07f431280eb00be030437286e907960f3c06382b50302253c235818482bf00cc497805d0392016c0758027057203941b281fd0c4a063c05f801705ea057c04686e512261bbc0be83fd04c905f62d582e901d626dc032826103762eac16a8227006a0622096c90701f2070c4e5814f00c301841cc40fb925e04b4483405b80b603ec0e4810982160424075405b80b603cc075802705720b6407d824d039224bc339809d01fd) (ReplayFast.packedGroup 6 0x1f4c46b80a107620adc1718afb013607741138a0904a2085c28580a2802b000c23880b50392003400587970ffa03ac2388135000a01dc497800d00661da400a848f1226085c0768a08802b1ff400180eb026a00145d580b503920c1c006879d157201dc497838b0ea21f4c46b8015091602842858a6e801b04d40028003001a0084015802d09c208d2016c151006900ae01e800d826a0014001800d005a03fc01580da801b04d40028003039e09dc0e482ef0336003421d4035883a0142016c1c900420a8417781e105c900ae0a88156804f0b2c0b2401d854200841278337019d006644a8b1d05ad003e0138004801b0bbc109400b801603ac09a8005000600340c7883f001e20cc3ee8663039219bc00c81a903aa2b1441a401981260254585400d8006003401081c9010a003408d802d0016006200dc2bd0f2900660758135000a000c337832304260634010801902c2023c1cd802904310066001866f04260c8c1bd81510066161429f80eb0cc6008416581c7041a2ac43ce8a35064a01e401488ca801b000c00587fd017e0ccc0bb81c88017002c01e883e8017000c13b81c90032002c0758135000a0b2c0068663060e04c40328353007a0164505801d04c600ac05f822712261e0c17a81510a160ec41bd801b021e044c0a280e903aa067c0fd81ad0e5a04ec4c58b9480371bc4190401982ba241a005c0eb026a0014001800d0cc609dc34b81c90066002c26c89b7017e119c28582f50189002e0018277039205740758135000a006c277800304ee072407282cb001a198c00586970066235c3e980bf006a07b410081f30bca089c50487690ede1dac4a587550f3e024420b818b1561002e00182770392002c483815d1065002e09a84a7000609dc0e48005026212a400c800b06a600f400e89128033292c41f400b826a129c00182770392006c07284ef026a0014253801b0032000c00680350016000c1658277039203ac01981ed0bca089c155815114120a440f3877112ba16cc03486950efa0d0c184852302d900d60758135000a006c001800d0bb2198c13b81c90d2e00d42d680bf1756017c35484b6806b03ac09a800500060b2c13b8697039200cc5058227141201fc3b8401b800a002c00182cb03ea070c1738065029e041c2d680f50406022c10840198006003409880330b06161402382cb00b20732006c11b0176063c00b817b0b560544339800d00ca041c1d94011807a0cfc10c4003800600d401e8019002200dc00d8298806f00d40318002803703ac00d86630066162c16285bd0bb214fc314824b0efa1e1c17d875f15e225742828187113e0a341f3806b16d2014c3f9403580060a6c00180eb004e001400d8663002200cc0b1802d8066188c34b831902fd004600180eb004e0014114800301d6009c00284bd01d6000c0138005002203ac31480330036161429f85d90cc6159402d81f0802307244f1800e800703ac01380050006004414c8035005a22544ca80b7019e01c4209402d805a2a9c0758027000a000c4cb8010806b03ac00d80110532198c01682c5006616f42ec8125049622540f7877c802303ac0138005006a006c2f68003005a00641268011112a2a9c177836b00f90046177836b006e004201acbab006600b40fb801b0b7a03ac36382c50cc6081c483801909de009c002800306d6162c1268039112a28644ca832f006a004406883f3023a0dec489848f0076001a01cc0eb006600b40fb801b0b7a1b1c1628663040e241c00c84ef0b161f4c46b862d0712012c3fe80391226142c247815b00822d1c3d280e3035a1bfc022404b8cc6266c2ee84ef035212bc5a380a50a12086a01cc03900590106075801b0cc600cc2c585bd091e056c01dc1d10f3900e6075801b006616f431682c50b160e244cd85d303ee0de426182c7044e00e4367875b0efa09442a7823b009a051a01cc6ef131602f2001c02d0fa6235c00c81c9007211c402082d102322eac41382f706ca00cc312801b0b160b140fb85bd01d600ec02f82a90dfa1e04374806d00d6000c4a783e30d2219540d085f6808300b401c8bab0392093407f801b058a00cc075866307b6006446b87d3066222540138005099e018409c89130082012606881cb029d0106075850b05ee006c331836500661894183858b058a07dc2de803b00be0aa437e87810db21e7c376806d00de01ac027800315f60a0c1c581dd069213a423686a480730724016890700722eac00c88d70fa60394019801b0b7a07dc1b282c500761b64143806d05060b0c0db86fd0c4a03ac17b805f04da09c413780030dca1bac3768155071a09ec0ee80df08d213ac0d886a50e8a0cfc28884b08073006c01682c5006607dc2de801906ca18942c587d311ae03ac01c8baa807718944a382448073198c072830705ee017c37286e90df2262c0c086c503060e2c134402d81d6009c002802d00720dac0b34039805a005c05f883f01d6009c002801b0066072401c82ef02322eac01d833305a208d40e7807301320e3c057403b8102034c06880888073072405f8333107e02fc0e4801906ca00e4075801b0cc60bd401981fd0c4a11c401380050ffa01cc0a4891301a20c2c372898b02b62eaa01cc0eb003600cc2b2875b12ba262c504831b0f6100b607580bf0c5a005c41f87d311ae006401380050066))) (q (q (ReplayFast.packedGroup 5 0x6c0e4833100360724011803d066602143ee4023907e008c3fe80eb001e0004001814902f2009a011c01b0666072200dc0eb001e000c01080b5020603ba00ac0eb006612e4091823117650026075800f00060034075801b002a002400e80288013000c00a84ff044a07d400080fb0cde002200dc097002a000c0fa81c301f200f403a8210802b000400189070632006c13f4005912a00f43f140018006000414480210266001401e82a704c900261f780951625001600684710016000c000802102660cfc0008135000a000c004866f0281002600684710016000c000802102660cfc00a80eb026a0014000866f001a00cc3f18009089900560018001004204cc238800d0662002a000c00d08e2002c12680eb0006000400a86610cc624bc02a83d2802b0054000800d004a06a406e84ef01d600cc31180231226000c2388135000a002c126802b039228644ca827d0412032450b8721056209241cb84a105e500ae006800108e20cfc005402580020034238800b049a000c09a800507a628644ca820906a9005600684710016040c000c00d08e2002c09a800500061ff405a81c90002198409b87968003000c05a81c9002a03940068471001600943fe88d701d604d400280330c4600ac09b8bab0002017c49786e50dd2162c3808181129e064438a81ef006d00ae00180b50392003423887970015005600180b503920034238800b026a001400a866100ce1e5a00ac7fd08e204d40028003016a0724183800d001600943e988d70066188c3cb8077175624bc17b858b002a28d457f802d0056139c276830103221c5401787a30f421b7c36180370a7e00d42a840378ffa03ac006821707d60672017c0330b1603ac3fe8003016a072418387d311ae00341c58ab901be09cc21c809f073214fc2ec8b07077e2322016c1c3091e244c08083028057000c05a81c9001a11c400587d30066235c00a8a3512961ff409a80050f2e01dc497858b17560bdc1988307004a08fc4e6802f00561e8c3d086df0eaa1b0c01a8217024200b201ac0330b16188c075853f035e065435f402d929603ac18380330c460034233850b01062ce401f84788057000c05a81c9001a11c400587d311ae005407587fd026a00143cb8bab00ee24bc198830707162ae401589130592085a015c94b01d60c1c09a80330c460034233850b167211e4245803f17ed005600a879d01d61ff40018471026a001405a81c9001a002c3cb8077125e00ac247851f160e085a015c00d002a13b427387fd000603ac2388135000a02d40e4800b0f2e2eac183879d157201dc497838b0efe1d4436887690066162c0e1802502a2) (ReplayFast.packedGroup 3 0x18400387a50dda0124185400780060004075800f00c22ed4006815101f6198c09c8913000e0dec1c283f28037001400180eb001e00740e4833f002f005c00cc0eb1596003a002c001001a000c00289070016222401083310265001600280eb001e000c1d08018800b006c0e48005007a007c19988ca803f03ac0078003055e13ec16b40058036072419880230ffa03ac00780050006054400080fb0bb20034331801b039220fc16580330c4a00244e5806517560d6c1c484b704b61e943ce82270dfe28d42f2801f036607b4021826b17ea04a416e85b30061008e00d847a800b006c075800d0046001401480f28047)) (q (ReplayFast.packedGroup 2 0x3c0a8800101f6176400686630fa600cc00b8587003a07240fc862500122eac1ad82f7002a244c2858b53018a1e943ce87a10dda28d4361830b0fd22bfc0d780e10b760a92003c005002e000c075800f003a0724008800500361ff400180eb001e00740e4803300122eac17b835b002e07e431280011396) (ReplayFast.packedGroup 1 0x13000a0004003890701d6003c0018021026600340058319026e0cfc3f840078032001c0028017049a000c075800f003a072407f80eb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h60 h100 h125 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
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
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3960,(R u1 Z3 1),(R u1 Z3 1)⟩,Z884,(R u100 Z1859 100),Z2906⟩,⟨⟨(R u7 Z304 7),Z4035,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1097,Z2156,Z3319⟩,⟨⟨Z483,Z4134,Z483,Z483⟩,(R u57 Z1253 57),(R u126 Z2375 126),Z3609⟩,⟨(R u7 Z714 7),Z1556,(R (R Z2646 u113 113) u123 123),Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3980,(R u1 Z36 1),(R u1 Z36 1)⟩,Z911,(R u37 Z1910 37),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u7 Z338 7),(R Z4057 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1149 7),(R (R Z2220 u105 105) u123 123),Z3386⟩,⟨⟨Z526,Z4153,Z526,Z526⟩,Z1367,Z2440,Z3663⟩,⟨Z761,(R u28 Z1623 28),(R u100 Z2687 100),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3998 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z954,(R u101 (R u71 Z1988 71) 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z386,Z4075,Z386,Z386⟩,Z1193,(R u100 Z2257 100),Z3469⟩,⟨Z579,(R u28 Z1411 28),(R u57 Z2493 57),Z3724⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),Z2772,Z3922⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4017,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1018 u92 92),(R u100 Z2056 100),Z3264⟩,⟨⟨Z457,Z4115,Z457,Z457⟩,Z1221,(R u37 Z2294 37),Z3545⟩,⟨Z652,Z1512,(R Z2593 u122 122),Z3780⟩,⟨(R u1 Z825 1),Z1755,Z2821,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3964 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z895,(R u100 Z1866 100),Z2910⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4041,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1115,(R (R Z2167 u105 105) u122 122),Z3327⟩,⟨⟨Z487,(R Z4139 u127 127),Z487,Z487⟩,(R u28 Z1299 28),Z2385,Z3616⟩,⟨Z728,Z1566,Z2654,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,(R u101 Z1934 101),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z343 7),(R Z4061 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),Z2224,Z3422⟩,⟨⟨Z538,Z4158,Z538,Z538⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2459,Z3690⟩,⟨Z771,Z1641,Z2691,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4002,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z966,Z2011,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R u65 Z415 65),Z4086,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1197,Z2261,Z3503⟩,⟨(R Z595 u92 92),Z1461,Z2541,Z3741⟩,⟨Z800,Z1712,(R u126 Z2794 126),Z3926⟩⟩,⟨⟨⟨Z247,Z4021,Z247,Z247⟩,(R Z1022 u92 92),(R u57 Z2070 57),Z3284⟩,⟨⟨Z467,Z4119,Z467,Z467⟩,Z1226,Z2333,Z3568⟩,⟨Z673,Z1538,Z2615,Z3786⟩,⟨(R u65 Z849 65),(R Z1787 u36 36),(R (R Z2856 u117 117) u127 127),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,Z902,(R u100 Z1870 100),(R u57 Z2917 57)⟩,⟨⟨(R u71 Z322 71),Z4045,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1124,Z2179,Z3335⟩,⟨⟨Z503,Z4143,Z503,Z503⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2394,Z3632⟩,⟨(R u71 Z742 71),Z1572,Z2678,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3989,(R u65 Z66 65),(R u65 Z66 65)⟩,Z938,(R u101 Z1939 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z362 71),Z4066,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R (R Z2248 u36 36) u60 60),Z3434⟩,⟨⟨Z546,(R Z4164 u127 127),Z546,Z546⟩,(R u28 Z1396 28),Z2481,Z3710⟩,⟨Z776,(R Z1653 u92 92),(R Z2722 u61 61),Z3903⟩⟩,⟨⟨⟨Z153,Z4008,Z153,Z153⟩,Z993,(R Z2033 u36 36),(R u126 Z3200 126)⟩,⟨⟨Z440,Z4094,Z440,Z440⟩,Z1203,Z2265,Z3509⟩,⟨Z599,Z1500,Z2565,Z3759⟩,⟨Z804,(R Z1734 u36 36),(R Z2802 u117 117),Z3932⟩⟩,⟨⟨⟨Z284,Z4026,Z284,Z284⟩,Z1032,Z2117,(R u126 Z3304 126)⟩,⟨⟨Z473,Z4124,Z473,Z473⟩,Z1231,Z2344,Z3575⟩,⟨Z695,(R u126 Z1542 126),Z2620,Z3792⟩,⟨Z871,(R u100 Z1846 100),Z2878,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,Z906,(R u101 Z1890 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z331 71),(R Z4050 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1132 7),Z2196,Z3351⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,Z1341,(R (R Z2432 u109 109) u127 127),Z3647⟩,⟨(R u71 Z749 71),(R (R Z1603 u93 93) u127 127),Z2682,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3993,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z367 71),Z4071,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,Z2253,Z3452⟩,⟨Z573,(R u28 Z1402 28),Z2485,Z3716⟩,⟨Z787,(R Z1657 u92 92),Z2760,Z3909⟩⟩,⟨⟨⟨Z181,Z4012,Z181,Z181⟩,Z1002,(R u100 Z2050 100),(R Z3233 u61 61)⟩,⟨⟨Z450,(R Z4098 u60 60),Z450,Z450⟩,Z1215,(R u100 Z2269 100),Z3530⟩,⟨(R Z620 u5 5),Z1505,(R (R Z2588 u113 113) u122 122),Z3764⟩,⟨Z810,(R u100 Z1751 100),Z2811,(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z293,Z4030,Z293,Z293⟩,(R Z1049 u5 5),Z2140,Z3309⟩,⟨⟨Z479,(R Z4130 u127 127),Z479,Z479⟩,(R u57 Z1244 57),(R u126 Z2371 126),Z3589⟩,⟨Z704,(R Z1547 u93 93),(R (R Z2642 u113 113) u123 123),Z3823⟩,⟨Z879,(R u100 Z1850 100),Z2884,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3961,(R u1 Z5 1),(R u1 Z5 1)⟩,Z891,(R u100 Z1860 100),Z2907⟩,⟨⟨(R u7 Z305 7),Z4037,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1098,(R (R Z2164 u105 105) u122 122),Z3320⟩,⟨⟨Z484,Z4135,Z484,Z484⟩,(R u57 Z1254 57),(R Z2377 u109 109),Z3613⟩,⟨(R u7 Z720 7),Z1557,Z2647,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3981,(R u1 Z37 1),(R u1 Z37 1)⟩,Z913,(R u37 Z1912 37),(R u57 Z2954 57)⟩,⟨⟨(R u7 Z339 7),(R Z4058 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1151,(R Z2221 u123 123),Z3390⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,Z1384,Z2453,Z3665⟩,⟨Z765,Z1630,Z2688,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3999,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,(R u101 (R u71 Z1997 71) 101),(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨Z387,(R Z4076 u60 60),Z387,Z387⟩,Z1194,(R u100 Z2258 100),Z3477⟩,⟨Z587,(R (R u28 Z1418 28) u60 60),(R u57 Z2497 57),Z3725⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),(R u126 Z2790 126),Z3923⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4018 u93 93),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1019,Z2057,Z3272⟩,⟨⟨Z458,Z4116,Z458,Z458⟩,Z1222,(R Z2299 u61 61),Z3548⟩,⟨Z654,Z1514,Z2594,Z3782⟩,⟨Z833,Z1758,Z2824,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3965,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,(R u100 Z1867 100),Z2911⟩,⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1117,(R (R Z2168 u105 105) u122 122),Z3328⟩,⟨⟨Z488,Z4140,Z488,Z488⟩,Z1313,Z2388,Z3618⟩,⟨(R u71 Z736 71),Z1568,Z2660,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3985,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,(R u101 Z1936 101),(R u57 Z3011 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z4062 u60 60) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),Z2227,Z3424⟩,⟨⟨Z540,(R Z4159 u60 60),Z540,Z540⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2460,Z3691⟩,⟨Z772,Z1642,(R u100 Z2692 100),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4004,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z969,Z2025,(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨(R u65 Z418 65),Z4088,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1200,Z2262,Z3505⟩,⟨(R Z596 u92 92),(R Z1469 u61 61),Z2562,Z3754⟩,⟨Z801,Z1729,(R u126 Z2796 126),Z3928⟩⟩,⟨⟨⟨Z261,Z4023,Z261,Z261⟩,Z1023,(R u57 Z2074 57),(R u126 Z3301 126)⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,Z1227,Z2336,Z3569⟩,⟨Z675,(R u126 Z1539 126),Z2616,Z3787⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1788 u36 36),(R (R Z2858 u117 117) u127 127),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,(R u37 Z1885 37),(R u57 Z2918 57)⟩,⟨⟨(R u71 Z327 71),Z4046,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1126,Z2191,Z3337⟩,⟨⟨Z512,(R Z4144 u60 60),Z512,Z512⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2401,Z3635⟩,⟨(R u71 Z745 71),Z1579,(R u100 Z2679 100),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,Z940,(R u101 Z1940 101),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z363 71),Z4068,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),Z2250,Z3436⟩,⟨⟨(R u28 Z549 28),(R (R Z4166 u60 60) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1397 28),Z2482,Z3712⟩,⟨Z777,(R Z1654 u92 92),Z2753,Z3904⟩⟩,⟨⟨⟨Z158,Z4009,Z158,Z158⟩,Z997,(R Z2034 u36 36),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z444,Z4095,Z444,Z444⟩,Z1209,(R u100 Z2266 100),Z3510⟩,⟨Z602,Z1501,Z2566,Z3760⟩,⟨Z806,(R Z1735 u36 36),Z2806,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z285,Z4027,Z285,Z285⟩,Z1038,Z2135,(R u126 Z3305 126)⟩,⟨⟨Z476,Z4125,Z476,Z476⟩,Z1232,Z2347,Z3579⟩,⟨Z699,Z1543,Z2630,Z3806⟩,⟨Z873,(R u100 Z1847 100),Z2880,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3976,(R u65 Z33 65),(R u65 Z33 65)⟩,Z907,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z332 71),(R Z4052 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1137 7),(R (R Z2217 u105 105) u123 123),Z3382⟩,⟨⟨Z522,Z4149,Z522,Z522⟩,(R u28 Z1346 28),(R (R Z2434 u109 109) u127 127),Z3649⟩,⟨(R u71 Z751 71),(R (R Z1605 u93 93) u127 127),(R u100 Z2683 100),Z3881⟩⟩,⟨⟨⟨Z87,Z3994,Z87,Z87⟩,Z948,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z368 71),Z4072,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1186,(R u100 Z2254 100),Z3454⟩,⟨Z574,(R u28 Z1405 28),Z2486,Z3718⟩,⟨Z790,(R Z1658 u92 92),Z2765,Z3910⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4013,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1003,Z2051,(R Z3234 u61 61)⟩,⟨⟨Z452,(R Z4101 u127 127),Z452,Z452⟩,Z1217,Z2272,Z3531⟩,⟨(R Z621 u5 5),Z1506,(R (R Z2589 u113 113) u122 122),Z3775⟩,⟨Z811,(R u100 Z1752 100),Z2813,Z3939⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4031 u60 60),(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2141,(R Z3315 u127 127)⟩,⟨⟨Z480,(R Z4131 u127 127),Z480,Z480⟩,(R u57 Z1245 57),(R u126 Z2372 126),Z3591⟩,⟨Z705,Z1553,(R Z2643 u113 113),Z3825⟩,⟨Z880,(R u100 Z1852 100),Z2885,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3962,(R u1 Z6 1),(R u1 Z6 1)⟩,Z892,(R u100 Z1861 100),Z2908⟩,⟨⟨(R u7 Z306 7),Z4039,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1101,(R Z2165 u105 105),Z3321⟩,⟨⟨Z485,Z4136,Z485,Z485⟩,Z1288,Z2382,Z3614⟩,⟨(R u7 Z723 7),Z1560,Z2648,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3982,(R u1 Z38 1),(R u1 Z38 1)⟩,Z915,(R u101 Z1932 101),(R u57 Z2955 57)⟩,⟨⟨(R u7 Z340 7),(R Z4059 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R (R Z2222 u105 105) u123 123),Z3393⟩,⟨⟨Z531,(R Z4155 u60 60),Z531,Z531⟩,(R (R Z1388 u89 89) u92 92),Z2456,Z3670⟩,⟨Z768,Z1634,(R u100 Z2689 100),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4000,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,(R u101 (R u71 Z1999 71) 101),(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨(R u1 Z389 1),(R Z4078 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1195,Z2259,Z3483⟩,⟨(R Z593 u92 92),(R (R u28 Z1419 28) u60 60),(R u57 Z2499 57),Z3732⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2791,Z3924⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4019,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1020 u92 92),Z2061,Z3273⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,Z1223,Z2329,Z3563⟩,⟨Z657,Z1517,Z2597,Z3783⟩,⟨(R u65 Z840 65),Z1763,Z2829,(R Z3944 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,(R u100 Z1868 100),(R u57 Z2914 57)⟩,⟨⟨(R u71 Z320 71),Z4043,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1119,Z2170,Z3331⟩,⟨⟨Z491,Z4141,Z491,Z491⟩,Z1331,Z2389,Z3619⟩,⟨(R u71 Z739 71),Z1569,Z2675,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R u101 Z1937 101),(R u57 Z3012 57)⟩,⟨⟨Z360,(R (R Z4064 u93 93) u127 127),Z360,Z360⟩,(R u71 Z1169 71),Z2230,Z3425⟩,⟨⟨Z541,(R Z4161 u127 127),Z541,Z541⟩,(R (R Z1392 u92 92) u123 123),Z2461,Z3707⟩,⟨Z773,Z1646,(R u100 Z2693 100),Z3900⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z970,Z2026,(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨(R u65 Z424 65),Z4090,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1201,(R u100 Z2263 100),Z3506⟩,⟨(R Z597 u92 92),(R Z1470 u61 61),Z2563,Z3756⟩,⟨Z802,Z1730,(R u126 Z2797 126),Z3930⟩⟩,⟨⟨⟨Z264,Z4024,Z264,Z264⟩,Z1025,(R u57 Z2076 57),(R u126 Z3302 126)⟩,⟨⟨Z470,Z4121,Z470,Z470⟩,Z1228,Z2340,Z3570⟩,⟨Z678,Z1540,Z2618,Z3789⟩,⟨Z864,(R u100 Z1799 100),Z2859,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,Z904,(R u37 (R Z1888 u5 5) 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z328 71),(R Z4047 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1128,Z2193,Z3339⟩,⟨⟨Z514,(R Z4146 u127 127),Z514,Z514⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2404,Z3644⟩,⟨(R u71 Z746 71),Z1584,Z2680,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3991,(R u65 Z69 65),(R u65 Z69 65)⟩,Z944,(R u101 Z1941 101),Z3095⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),(R u100 Z2251 100),Z3443⟩,⟨(R u28 Z552 28),(R u28 Z1399 28),Z2483,Z3713⟩,⟨Z779,(R Z1655 u92 92),Z2754,Z3906⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4010,(R Z164 u36 36),(R Z164 u36 36)⟩,Z999,(R u100 Z2048 100),Z3220⟩,⟨⟨Z446,Z4096,Z446,Z446⟩,Z1210,(R u100 Z2267 100),Z3519⟩,⟨Z605,Z1502,Z2567,Z3762⟩,⟨Z807,(R u100 Z1749 100),Z2807,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z288,Z4028,Z288,Z288⟩,Z1041,Z2138,(R u126 Z3306 126)⟩,⟨⟨Z477,(R Z4126 u60 60),Z477,Z477⟩,(R u57 Z1239 57),(R u126 Z2367 126),Z3581⟩,⟨Z701,(R u126 Z1544 126),Z2639,Z3809⟩,⟨Z875,(R u100 Z1848 100),Z2881,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3977 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z908,(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4055 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1141 7),(R Z2218 u105 105),Z3384⟩,⟨⟨Z523,(R Z4150 u60 60),Z523,Z523⟩,(R u28 Z1347 28),Z2435,Z3651⟩,⟨Z758,Z1606,(R u100 Z2685 100),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3995,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z950,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z369 71),Z4073,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1189,Z2255,Z3458⟩,⟨Z576,(R u28 Z1406 28),Z2487,Z3719⟩,⟨Z791,(R u37 (R u1 Z1666 1) 37),Z2766,Z3914⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4014 u60 60),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1009,(R u100 Z2054 100),(R Z3235 u61 61)⟩,⟨⟨Z453,(R Z4102 u127 127),Z453,Z453⟩,Z1219,(R u37 Z2278 37),Z3534⟩,⟨(R Z625 u5 5),Z1508,(R (R Z2591 u113 113) u122 122),Z3776⟩,⟨(R u1 Z814 1),(R u100 Z1753 100),Z2815,Z3940⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4033 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,Z2142,Z3317⟩,⟨⟨Z481,Z4132,Z481,Z481⟩,(R u57 Z1248 57),Z2373,Z3593⟩,⟨(R u7 Z710 7),Z1554,(R (R Z2644 u113 113) u123 123),Z3826⟩,⟨Z882,(R u100 Z1853 100),Z2887,(R Z3957 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3963,(R u1 Z7 1),(R u1 Z7 1)⟩,Z894,(R u100 Z1865 100),Z2909⟩,⟨⟨(R u7 Z316 7),Z4040,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1102,(R (R Z2166 u105 105) u122 122),Z3322⟩,⟨⟨Z486,(R Z4137 u60 60),Z486,Z486⟩,(R u28 Z1291 28),Z2383,Z3615⟩,⟨(R u7 Z725 7),Z1562,Z2651,Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3983 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u101 Z1933 101),(R u57 Z2956 57)⟩,⟨⟨(R u7 Z341 7),(R Z4060 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),Z2223,Z3397⟩,⟨⟨Z535,(R Z4157 u127 127),Z535,Z535⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2458,Z3689⟩,⟨Z770,Z1635,(R u100 Z2690 100),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4001 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z964,(R u101 (R u71 Z2000 71) 101),(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨(R u1 Z398 1),Z4084,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1196,(R u100 Z2260 100),Z3500⟩,⟨Z594,(R (R u28 Z1420 28) u60 60),(R u57 Z2503 57),Z3733⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),(R u126 Z2793 126),Z3925⟩⟩,⟨⟨⟨Z188,Z4020,Z188,Z188⟩,(R Z1021 u92 92),(R u57 Z2067 57),Z3274⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,Z1225,Z2330,Z3566⟩,⟨Z659,Z1537,Z2606,Z3784⟩,⟨(R u65 Z843 65),Z1765,Z2839,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,Z901,(R u100 Z1869 100),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z321 71),Z4044,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1123,Z2172,Z3333⟩,⟨⟨Z493,Z4142,Z493,Z493⟩,(R (R Z1335 u89 89) u92 92),Z2392,Z3620⟩,⟨(R u71 Z740 71),Z1571,(R u100 Z2676 100),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R u101 Z1938 101),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z361 71),Z4065,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),Z2236,Z3427⟩,⟨⟨Z545,(R Z4162 u60 60),Z545,Z545⟩,(R u28 Z1395 28),Z2471,Z3708⟩,⟨Z774,Z1652,(R u37 Z2703 37),Z3902⟩⟩,⟨⟨⟨Z152,Z4007,Z152,Z152⟩,(R u28 Z981 28),Z2031,(R u126 Z3199 126)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4092,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1202,(R u100 Z2264 100),Z3508⟩,⟨(R Z598 u92 92),(R Z1472 u61 61),Z2564,Z3758⟩,⟨Z803,Z1732,(R u126 Z2799 126),Z3931⟩⟩,⟨⟨⟨Z267,Z4025,Z267,Z267⟩,Z1028,(R u57 Z2080 57),(R u126 Z3303 126)⟩,⟨⟨Z472,Z4123,Z472,Z472⟩,Z1229,Z2342,Z3572⟩,⟨Z691,(R u126 Z1541 126),Z2619,Z3791⟩,⟨Z865,Z1817,Z2869,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,(R u101 Z1889 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z330 71),(R Z4049 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1129,Z2194,Z3341⟩,⟨⟨Z515,Z4147,Z515,Z515⟩,(R (R Z1339 u89 89) u122 122),Z2415,Z3645⟩,⟨(R u71 Z748 71),Z1585,(R u100 Z2681 100),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,Z1957,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z366 71),Z4070,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,Z2252,Z3451⟩,⟨Z568,(R u28 Z1400 28),Z2484,Z3715⟩,⟨Z785,Z1656,Z2757,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z179,Z4011,Z179,Z179⟩,Z1000,(R u100 Z2049 100),(R Z3232 u61 61)⟩,⟨⟨Z447,(R Z4097 u60 60),Z447,Z447⟩,Z1213,Z2268,Z3528⟩,⟨Z609,Z1503,Z2580,Z3763⟩,⟨Z808,(R u100 Z1750 100),Z2808,(R Z3937 u127 127)⟩⟩,⟨⟨⟨Z289,Z4029,Z289,Z289⟩,(R Z1046 u5 5),Z2139,Z3308⟩,⟨⟨Z478,(R Z4127 u60 60),Z478,Z478⟩,(R u57 Z1242 57),(R u126 Z2369 126),Z3585⟩,⟨Z702,(R u126 Z1545 126),(R (R Z2641 u113 113) u123 123),Z3820⟩,⟨Z877,(R u100 Z1849 100),Z2882,Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3979 u127 127),Z35,Z35⟩,Z910,(R u37 Z1908 37),(R u57 Z2928 57)⟩,⟨⟨Z334,(R Z4056 u93 93),Z334,Z334⟩,(R u7 Z1146 7),(R (R Z2219 u105 105) u123 123),Z3385⟩,⟨⟨Z525,(R Z4152 u127 127),Z525,Z525⟩,(R u28 Z1349 28),Z2436,Z3661⟩,⟨Z759,(R u28 Z1611 28),Z2686,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3996 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z952,(R u37 (R u7 Z1974 7) 37),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u71 Z370 71),Z4074,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1191,Z2256,Z3465⟩,⟨Z577,(R u28 Z1408 28),(R u57 Z2490 57),Z3722⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2769,Z3920⟩⟩,⟨⟨⟨Z184,(R Z4016 u127 127),Z184,Z184⟩,(R Z1017 u92 92),(R u100 Z2055 100),(R Z3237 u61 61)⟩,⟨⟨Z456,Z4114,Z456,Z456⟩,Z1220,(R u37 Z2285 37),Z3543⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1511,(R (R Z2592 u113 113) u122 122),Z3778⟩,⟨(R u1 Z823 1),(R u100 Z1754 100),Z2817,Z3941⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4034 u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1079,Z2143,Z3318⟩,⟨⟨Z482,Z4133,Z482,Z482⟩,(R u57 Z1251 57),(R u126 Z2374 126),Z3596⟩,⟨(R u7 Z713 7),Z1555,(R Z2645 u123 123),Z3827⟩,⟨Z883,(R u100 Z1854 100),Z2898,(R Z3959 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
