import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2446876 : Store4 := (node (node (node (node (node (lf 1335443) (lf 9298154428528259072156) (lf 1335443) (lf 1335443)) (node (lf 14966841503) (lf 62129722712165) (lf 14966841503) (lf 14966841503)) (node (lf 68723570745373) (lf 2023639) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709085524113) (lf 3490145) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 11678236816) (lf 9445746397716005191888) (lf 11678236816) (lf 11678236816)) (node (lf 11611185315) (lf 1957999) (lf 11611185315) (lf 11611185315)) (node (lf 1564847) (lf 1711436586065690684) (lf 1564847) (lf 1564847)) (node (lf 8117540287063797563540) (lf 3473785) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1286293) (lf 9003056068993060733092) (lf 1286293) (lf 1286293)) (node (lf 90673421184014633310388236) (lf 9445818464107210014896) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1459221259950293061) (lf 9445881521099197104318) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 6510288981) (lf 1867876) (lf 6510288981) (lf 6510288981))) (node (node (lf 118757994430600) (lf 7584161893) (lf 118757994430600) (lf 118757994430600)) (node (lf 16174686381) (lf 16980549861) (lf 16174686381) (lf 16174686381)) (node (lf 1925339) (lf 3522861) (lf 1925339) (lf 1925339)) (node (lf 1810525) (lf 131954818023496) (lf 1810525) (lf 1810525)))) (node (node (node (lf 11074183301) (lf 140202833862875) (lf 11074183301) (lf 11074183301)) (node (lf 1319071) (lf 68727060930661) (lf 1319071) (lf 1319071)) (node (lf 12685107357) (lf 8389615707) (lf 12685107357) (lf 12685107357)) (node (lf 14430150867) (lf 3424613) (lf 14430150867) (lf 14430150867))) (node (node (lf 11879456905) (lf 6913040483) (lf 11879456905) (lf 11879456905)) (node (lf 15369281669) (lf 140203907735783) (lf 15369281669) (lf 15369281669)) (node (lf 17114325167) (lf 9445872513900345131196) (lf 17114325167) (lf 17114325167)) (node (lf 12618104422856315822162) (lf 3391869) (lf 12618104422856315822162) (lf 12618104422856315822162))) (node (node (lf 1745045) (lf 131407277777063) (lf 1745045) (lf 1745045)) (node (lf 8707709976289488437388) (lf 1007735) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1026932878649892996) (lf 17249067249) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101272279) (lf 2080894) (lf 15101272279) (lf 15101272279))) (node (node (lf 1286173) (lf 925801) (lf 1286173) (lf 1286173)) (node (lf 16376103076) (lf 2007269) (lf 16376103076) (lf 16376103076)) (node (lf 14832771277) (lf 3227973) (lf 14832771277) (lf 14832771277)) (node (lf 68725987057693) (lf 138552693194836) (lf 68725987057693) (lf 68725987057693)))) (node (node (node (lf 109960827576452) (lf 1144036915530088606) (lf 109960827576452) (lf 109960827576452)) (node (lf 1319057) (lf 68726792429613) (lf 1319057) (lf 1319057)) (node (lf 2072765) (lf 16980599019) (lf 2072765) (lf 2072765)) (node (lf 14698569875) (lf 3408241) (lf 14698569875) (lf 14698569875))) (node (node (lf 10403111059) (lf 15772475619) (lf 10403111059) (lf 10403111059)) (node (lf 126455515504802) (lf 1144045712696983726) (lf 126455515504802) (lf 126455515504802)) (node (lf 104466222547104) (lf 2089087) (lf 104466222547104) (lf 104466222547104)) (node (lf 9076798002144061571222) (lf 3359103) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1302679) (lf 62129454243941) (lf 1302679) (lf 1302679)) (node (lf 11745452199) (lf 1007699) (lf 11745452199) (lf 11745452199)) (node (lf 15436792007) (lf 17249050849) (lf 15436792007) (lf 15436792007)) (node (lf 15101272265) (lf 138550008840236) (lf 15101272265) (lf 15101272265))) (node (node (lf 8117414157133615890572) (lf 132506789404873) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16510337190) (lf 974935) (lf 16510337190) (lf 16510337190)) (node (lf 15906611405) (lf 3244363) (lf 15906611405) (lf 15906611405)) (node (lf 139103322218715) (lf 138554572243056) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 918828892453707908) (lf 12986944727638820388896) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11476967587) (lf 139104396091565) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 17114816731) (lf 1564735) (lf 1564735)) (node (lf 12544200349672429731908) (lf 3375481) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 1220755) (lf 13134550210374361710628) (lf 1220755) (lf 1220755)) (node (lf 102815948431523) (lf 13577312604388730732592) (lf 102815948431523) (lf 102815948431523)) (node (lf 140750106263712) (lf 141304358887647) (lf 140750106263712) (lf 140750106263712)) (node (lf 5973401685) (lf 1638472) (lf 5973401685) (lf 5973401685))) (node (node (lf 87970997764232) (lf 7584161895) (lf 87970997764232) (lf 87970997764232)) (node (lf 7583703085) (lf 2007251) (lf 7583703085) (lf 7583703085)) (node (lf 7969930299079227113608) (lf 3416479) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 14832853147) (lf 125356808634426) (lf 14832853147) (lf 14832853147))) (node (node (lf 10671579287) (lf 131957033566408) (lf 10671579287) (lf 10671579287)) (node (lf 1126004373065261210) (lf 17114783959) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 62128917192777) (lf 3391829) (lf 62128917192777) (lf 62128917192777)) (lf 123709890928797)))) (node (node (node (node (lf 10872832132) (lf 1826911) (lf 10872832132) (lf 10872832132)) (node (lf 8191210140627843104918) (lf 68726792478821) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548475) (lf 206716105719896) (lf 1548475) (lf 1548475)) (node (lf 132505178546321) (lf 3514795) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 9731940489) (lf 9445746397716005191840) (lf 9731940489) (lf 9731940489)) (node (lf 15369281699) (lf 69826572574823) (lf 15369281699) (lf 15369281699)) (node (lf 1564831) (lf 1711436586065559612) (lf 1564831) (lf 1564831)) (node (lf 9003002018649834406036) (lf 3506553) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 14295474325) (lf 1892455) (lf 14295474325) (lf 14295474325)) (node (lf 97318390243469) (lf 9445818464107209818288) (lf 97318390243469) (lf 97318390243469)) (node (lf 125907840344261) (lf 9445881518900173848766) (lf 125907840344261) (lf 125907840344261)) (node (lf 5973385289) (lf 1884262) (lf 5973385289) (lf 5973385289))) (node (node (lf 102815008776339) (lf 7047258185) (lf 102815008776339) (lf 102815008776339)) (node (lf 16174686353) (lf 16980549845) (lf 16174686353) (lf 16174686353)) (node (lf 15705260236) (lf 3350935) (lf 15705260236) (lf 15705260236)) (node (lf 68725987057755) (lf 138551887888456) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 13221798021) (lf 140202833862871) (lf 13221798021) (lf 13221798021)) (node (lf 15100813471) (lf 62129722662957) (lf 15100813471) (lf 15100813471)) (node (lf 139100906021037) (lf 8389615675) (lf 139100906021037) (lf 139100906021037)) (node (lf 14698586323) (lf 3457381) (lf 14698586323) (lf 14698586323))) (node (node (lf 11879587985) (lf 7181475939) (lf 11879587985) (lf 11879587985)) (node (lf 1026915284114751620) (lf 132507192058031) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325151) (lf 9445872513900345000124) (lf 17114325151) (lf 17114325151)) (node (lf 12618104422856315822162) (lf 3416479) (lf 12618104422856315822162) (lf 12618104422856315822162))) (node (node (lf 14295474325) (lf 9076870068535266394278) (lf 14295474325) (lf 14295474325)) (node (lf 11879702695) (lf 974947) (lf 11879702695) (lf 11879702695)) (node (lf 127008023060679) (lf 17249067233) (lf 127008023060679) (lf 127008023060679)) (node (lf 14564384969) (lf 109961632350236) (lf 14564384969) (lf 14564384969))) (node (node (lf 121508719730837) (lf 860233) (lf 121508719730837) (lf 121508719730837)) (node (lf 16376103060) (lf 2007253) (lf 16376103060) (lf 16376103060)) (node (lf 15906513101) (lf 3293509) (lf 15906513101) (lf 15906513101)) (node (lf 68725718556749) (lf 126458199326806) (lf 68725718556749) (lf 68725718556749)))) (node (node (node (lf 1155085) (lf 1843297) (lf 1155085) (lf 1155085)) (node (lf 1843361) (lf 68726792233005) (lf 1843361) (lf 1843361)) (node (lf 12684992669) (lf 16980599003) (lf 12684992669) (lf 12684992669)) (node (lf 1744981) (lf 3457393) (lf 1744981) (lf 1744981))) (node (node (lf 945840594210685075) (lf 15504007331) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 162734700625956) (lf 1974385) (lf 162734700625956) (lf 162734700625956)) (node (lf 140750240579760) (lf 14093884496544902529118) (lf 140750240579760) (lf 140750240579760)) (node (lf 9076770979996205891734) (lf 3383707) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 14429708439) (lf 7047274597) (lf 14429708439) (lf 14429708439)) (node (lf 16040452267) (lf 811091) (lf 16040452267) (lf 16040452267)) (node (lf 1646665) (lf 17248952545) (lf 1646665) (lf 1646665)) (node (lf 14967087323) (lf 109963645616186) (lf 14967087323) (lf 14967087323))) (node (node (lf 10805829783) (lf 132506789388489) (lf 10805829783) (lf 10805829783)) (node (lf 16510337174) (lf 8523800679) (lf 16510337174) (lf 16510337174)) (node (lf 14832738445) (lf 3293515) (lf 14832738445) (lf 14832738445)) (lf 123709890977949))) (node (node (node (lf 1302673) (lf 123710025212121) (lf 1302673) (lf 1302673)) (node (lf 11476983971) (lf 139104127393965) (lf 11476983971) (lf 11476983971)) (node (lf 1564859) (lf 17114816699) (lf 1564859) (lf 1564859)) (node (lf 12544200349672429731860) (lf 3408249) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 14295408787) (lf 13134568226422339960868) (lf 14295408787) (lf 14295408787)) (node (lf 1053937981860438178) (lf 141303419363561) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1613893) (lf 9445881521099734106334) (lf 1613893) (lf 1613893)) (node (lf 6510288983) (lf 1736788) (lf 6510288983) (lf 6510288983))) (node (node (lf 118757994446996) (lf 7047274569) (lf 118757994446996) (lf 118757994446996)) (node (lf 11879702701) (lf 2056439) (lf 11879702701) (lf 11879702701)) (node (lf 181426532859980) (lf 3326241) (lf 181426532859980) (lf 181426532859980)) (node (lf 14967070875) (lf 116561655005256) (lf 14967070875) (lf 14967070875))) (node (node (lf 14966579355) (lf 16040960235) (lf 14966579355) (lf 14966579355)) (node (lf 1548349) (lf 2089207) (lf 1548349) (lf 1548349)) (node (lf 1513271052884082760) (lf 3424597) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 139103322218701)))) (node (node (node (node (lf 10000343173) (lf 69825498701915) (lf 10000343173) (lf 10000343173)) (node (lf 1318945) (lf 59930565189677) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 8523849851) (lf 12685107373) (lf 12685107373)) (node (lf 132506252353681) (lf 3375461) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 11879456909) (lf 9445746397715736690848) (lf 11879456909) (lf 11879456909)) (node (lf 11611185285) (lf 1648386740300103782) (lf 11611185285) (lf 11611185285)) (node (lf 2089151) (lf 14020088513050138345532) (lf 2089151) (lf 2089151)) (node (lf 9002984002601856041108) (lf 3539321) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 1220741) (lf 13208400242012188368994) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 9445818464106941382832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377215173) (lf 9408965512754617893054) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510288969) (lf 1966192) (lf 6510288969) (lf 6510288969))) (node (node (lf 981886983952629915) (lf 860261) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1080961229026328720) (lf 2072821) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6241755205) (lf 3547567) (lf 6241755205) (lf 6241755205)) (node (lf 68725718605909) (lf 117661971955796) (lf 68725718605909) (lf 68725718605909)))) (node (node (node (lf 9731907717) (lf 123710025162911) (lf 9731907717) (lf 9731907717)) (node (lf 1319069) (lf 68727060930605) (lf 1319069) (lf 1319069)) (node (lf 1548461) (lf 8523833435) (lf 1548461) (lf 1548461)) (node (lf 14295916691) (lf 3359079) (lf 14295916691) (lf 14295916691))) (node (node (lf 14027202705) (lf 15504023779) (lf 14027202705) (lf 14027202705)) (node (lf 15503515811) (lf 140203907735727) (lf 15503515811) (lf 15503515811)) (node (lf 12819341489) (lf 9445872513899808129212) (lf 12819341489) (lf 12819341489)) (node (lf 1540295949653041234) (lf 3441021) (lf 1540295949653041234) (lf 1540295949653041234))) (node (node (lf 1237139) (lf 9076870067985174806694) (lf 1237139) (lf 1237139)) (node (lf 12819243183) (lf 974931) (lf 12819243183) (lf 12819243183)) (node (lf 14362935495) (lf 141304224686305) (lf 14362935495) (lf 14362935495)) (node (lf 15101272277) (lf 138548935098396) (lf 15101272277) (lf 15101272277))) (node (node (lf 6936696433977169445004) (lf 132506789404901) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16375906452) (lf 1040503) (lf 16375906452) (lf 16375906452)) (node (lf 14832738501) (lf 3490121) (lf 14832738501) (lf 14832738501)) (node (lf 68725718556701) (lf 131955757547606) (lf 68725718556701) (lf 68725718556701)))) (node (node (node (lf 95118293082253) (lf 12986944728738600517712) (lf 95118293082253) (lf 95118293082253)) (node (lf 15100813457) (lf 139104396091627) (lf 15100813457) (lf 15100813457)) (node (lf 16980091053) (lf 16980598971) (lf 16980091053) (lf 16980091053)) (node (lf 46734814781461) (lf 3482023) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 1220629) (lf 1876069) (lf 1220629) (lf 1220629)) (node (lf 163834346553387) (lf 62129856946257) (lf 163834346553387) (lf 163834346553387)) (node (lf 140750240579744) (lf 14093884496544902529086) (lf 140750240579744) (lf 140750240579744)) (node (lf 1777753) (lf 1277980) (lf 1777753) (lf 1777753))) (node (node (lf 1761431) (lf 7047274597) (lf 1761431) (lf 1761431)) (node (lf 12819226791) (lf 2023669) (lf 12819226791) (lf 12819226791)) (node (lf 1477237858288345156) (lf 1157564759124345056) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 14832853203) (lf 116560715481146) (lf 14832853203) (lf 14832853203))) (node (node (lf 12819112095) (lf 128108541542600) (lf 12819112095) (lf 12819112095)) (node (lf 16510140566) (lf 8523800663) (lf 16510140566) (lf 16510140566)) (node (lf 1712209) (lf 3342667) (lf 1712209) (lf 1712209)) (lf 139103053766869))) (node (node (node (lf 1433745) (lf 123710025212065) (lf 1433745) (lf 1433745)) (node (lf 1351717) (lf 8855504637150434525356) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 2072701) (lf 12819325103) (lf 12819325103)) (node (lf 12544200349672429617172) (lf 3424633) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 14295408787) (lf 130307766132901) (lf 14295408787) (lf 14295408787)) (node (lf 1053944579064422562) (lf 132507192074449) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 55531042054213) (lf 9445881521099734106302) (lf 55531042054213) (lf 55531042054213)) (node (lf 5973401673) (lf 1753174) (lf 5973401673) (lf 5973401673))) (node (node (lf 118757323341960) (lf 860263) (lf 118757323341960) (lf 118757323341960)) (node (lf 16174686383) (lf 2023635) (lf 16174686383) (lf 16174686383)) (node (lf 1794253) (lf 3408169) (lf 1794253) (lf 1794253)) (node (lf 14698569883) (lf 117661166649416) (lf 14698569883) (lf 14698569883))) (node (node (lf 12819095703) (lf 16040943787) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860077) (lf 16577781975) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506252353741) (lf 3359063) (lf 132506252353741) (lf 132506252353741)) (lf 139103053717709)))) (node (node (node (node (lf 11074084997) (lf 69825498701911) (lf 11074084997) (lf 11074084997)) (node (lf 19327623196) (lf 68726792478765) (lf 19327623196) (lf 19327623196)) (node (lf 12685107373) (lf 8389615723) (lf 12685107373) (lf 12685107373)) (node (lf 5839167571) (lf 3391845) (lf 5839167571) (lf 5839167571))) (node (node (lf 10805715081) (lf 9445746396616225063072) (lf 10805715081) (lf 10805715081)) (node (lf 15369347237) (lf 132507192090855) (lf 15369347237) (lf 15369347237)) (node (lf 17114325179) (lf 1711436585126035516) (lf 17114325179) (lf 17114325179)) (node (lf 9003002018649834291348) (lf 3375485) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 14295408773) (lf 1612353544764842082) (lf 14295408773) (lf 14295408773)) (node (lf 8707709976289488486540) (lf 9445818463007429755056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 954875284611965060) (lf 17249067261) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14564384981) (lf 2064508) (lf 14564384981) (lf 14564384981))) (node (node (lf 981886983952621714) (lf 7047258185) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12617810068) (lf 16443547861) (lf 12617810068) (lf 12617810068)) (node (lf 7315628109) (lf 3178821) (lf 7315628109) (lf 7315628109)) (node (lf 68725987057749) (lf 125358553464916) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 13490069641) (lf 1008928926708973726) (lf 13490069641) (lf 13490069641)) (node (lf 15100813469) (lf 68726792429645) (lf 15100813469) (lf 15100813469)) (node (lf 1548445) (lf 17114833147) (lf 1548445) (lf 1548445)) (node (lf 14430134419) (lf 3309935) (lf 14430134419) (lf 14430134419))) (node (node (lf 7674638256168252833928) (lf 15369789603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15503581351) (lf 1144046262788374702) (lf 15503581351) (lf 15503581351)) (node (lf 17248542909) (lf 9445872510601273245884) (lf 17248542909) (lf 17248542909)) (node (lf 9076798002144061571270) (lf 3473789) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 14429642899) (lf 1908841) (lf 14429642899) (lf 14429642899)) (node (lf 16040468655) (lf 1007715) (lf 16040468655) (lf 16040468655)) (node (lf 15436677319) (lf 17249050865) (lf 15436677319) (lf 15436677319)) (node (lf 14564368585) (lf 102266124582956) (lf 14564368585) (lf 14564368585))) (node (node (lf 8117414157133615939732) (lf 128108608659657) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12752044182) (lf 974951) (lf 12752044182) (lf 12752044182)) (node (lf 15906480325) (lf 3162443) (lf 15906480325) (lf 15906480325)) (node (lf 123709890978005) (lf 138552827412566) (lf 123709890978005) (lf 123709890978005)))) (node (node (node (lf 95118293049477) (lf 12986944728738600517664) (lf 95118293049477) (lf 95118293049477)) (node (lf 11208532131) (lf 139104396091597) (lf 11208532131) (lf 11208532131)) (node (lf 12684992669) (lf 17114816747) (lf 12684992669) (lf 12684992669)) (node (lf 51133264076869) (lf 3252619) (lf 51133264076869) (lf 51133264076869))) (node (node (lf 10537312403) (lf 13134568226422340206628) (lf 10537312403) (lf 10537312403)) (node (lf 102816082665643) (lf 13577312605488510992432) (lf 102816082665643) (lf 102816082665643)) (node (lf 140750240481440) (lf 14093884496544902398014) (lf 140750240481440) (lf 140750240481440)) (node (lf 53332287348821) (lf 1409068) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 14563844233) (lf 7584161895) (lf 14563844233) (lf 14563844233)) (node (lf 16040583343) (lf 2056437) (lf 16040583343) (lf 16040583343)) (node (lf 8560262142083443769540) (lf 3187075) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846135515) (lf 117660227125306) (lf 16846135515) (lf 16846135515))) (node (node (lf 14966595743) (lf 131957033582792) (lf 14966595743) (lf 14966595743)) (node (lf 1126004373065261226) (lf 17114783975) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 62128917192781) (lf 3178833) (lf 62128917192781) (lf 62128917192781)) (lf 123709890928845))) (node (node (node (lf 1433759) (lf 141302345474265) (lf 1433759) (lf 1433759)) (node (lf 6778363941) (lf 9298226494919463764140) (lf 6778363941) (lf 6778363941)) (node (lf 12819325087) (lf 1711436586065690716) (lf 12819325087) (lf 12819325087)) (node (lf 121510330785941) (lf 3449251) (lf 121510330785941) (lf 121510330785941))) (node (node (lf 10537312389) (lf 9003074085041039229092) (lf 10537312389) (lf 10537312389)) (node (lf 1417261) (lf 9445818464107210014928) (lf 1417261) (lf 1417261)) (node (lf 1459212463857270853) (lf 9445881521099733975230) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 53332287332425) (lf 1835104) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 118757994446984) (lf 7584161893) (lf 118757994446984) (lf 118757994446984)) (node (lf 11879686289) (lf 1126035163149254866) (lf 11879686289) (lf 11879686289)) (node (lf 1925325) (lf 3309867) (lf 1925325) (lf 1925325)) (node (lf 16846119067) (lf 126457259802696) (lf 16846119067) (lf 16846119067))) (node (node (lf 14966579351) (lf 1941613) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860061) (lf 2023655) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506252353737) (lf 3318163) (lf 132506252353737) (lf 132506252353737)) (lf 8265136760400524181660)))))
set_option maxRecDepth 524288 in
private def p2446876 : Prog := (q (q (ReplayFast.packedGroup 6 0xdc2027c18f009e06ca1cac1e9060d068e0d1805c86f704e40998091023d0cde002842e8657024409c426784ce068e14881a2860f0a34080832683070c1c141831e823b060c16240b785ae047405b429f84be0caa0aec15d02c20a7a133c26708610c6e0f48358861b0a441d9429786460c9c18583ce84fb025c078425586360f22084c1090769051e174814683d707ac12a40bb84fa02ea12ac293064d08161848204808f0a5c1e8400d808e00320acc045015203b2083c43502b101f606c807c81a70c0420a407d84aa034a008c07d0021031608380c485470c0421140d185320342126c1c3060500d604e8034840b0794191406380c600820b9c28d05460dea069c09f05160932063c22904aa0e5204cc0c702e60664069809882cf0c34102833682cb05940b3823a8873000c02280a901cd10a62038002806b00d407340758382098c03a400b8016000a207c045087d031605080c48293052400581a4872702a4051840f0005017611482550861009e180805500ba016c01383f486b30d6419141ad871a06b218ac39301e9042e175842881a30c54085409b81ee03c4068809a8867099418143cd81f6039a0c3c187077906fe17f843280eb04f420583fb032a06fa008c01b00ea0164003801082270f4408983cc81df0ffc05780ee882b015420a410b82160ca2006c00d00c110d6007802087d70bbc17883ea845f08bc16f43e784d609a41f042cb85960f9a212c261046d0f9e145826107290f66144825f06c50e0e02680f4842f0c04212404b80960bac2164085840e0e0c042821685830bac075424d85820932066c03501990e7e13283e687230e3405e432b851208ea15ac32902e20caa10ac30d040a0ccc15a821485830a8c1c8416b858a05ac160436383ce07041b34325823210e20cec1e7033903361fd83fd07b100a609c8135019a00a41cf429781420a5a0d5c1e7060a0c8c1d381b703550bd617380ec80cf0c0403342a7831e0d8a128c34f06fd026e04d80b0816f02dc07b424783a608420d1c38b064905b61c58326829306940d1816d029106b612381ac849b08a4128823683570bd4103837d035509161448305063e0bcc15183a7071a08a41288244846308c4153824c886702b407a442f8022017a002c05b000a017a210c3050869100e17480a301d10f66219831e838f015418081c708050e1e048839c850b0bfc1424321870e08da0fac2e303e90a1e183828706410f3e1e7829107b1021608c80850261105e2178326880b0b3c18f418d831a000a05ec25105e602f21d7c2cb059e0d9e1b38302852f029400141f5880a0a5414b81f5082d02ee068809b01750a161ce80f101e602bc210422b850a08aa1bdc37b08020ada0fec431052207f41d78320887b0384086813888630a441ca442d821e03aa125c28d01b210c2115c22b0729091e169824684670bfc11980ad0495029e17480a70859065e0cb831e86a70d4c1df41b185ca06c21a3c139087a04d210cc347079105ee0bd8218887f0294073443d8246107a213c22f00050a06140822b046d106e09c81350246103220bc41706550e5604f823687230e4415b439381aa02c21c1c2f508350dfe08a829906590dae05080e882ab099c0aa42b981b20ae2072c01b01c90d8e01d842686b70d8c1ad415b86fe056a1b2c37f06d50d861b2836086db0e0c1b64373872a0e4a0adc37302b50e5e0dd8396817b0a8c05e4155827a055221dc3a103fa08ea05cc0b901ed031e0b88173018d0ea6018805a86cf0fdc18f419982d205c41614195832a066211cc35706cd08060348200832b0b4c0ca823886b30d641d443df809a01621d5c11905420cd21cfc07d0041055e0b6816902ad0e76091812100410de613583de86870144079434180aa017a16dc34305b60d02168c39d07360e7c1d583ad06f20c8c1688198830f061c0d64439860a0cda1cbc2f106050da61cb8368886f0bc412f8302886b07a4191437586ea056a1fac0f501e603541fa41a785d603b20d0c1a105b2069a219c2d1033510c6190842f88020ae2206c0df01b600821c5c40d071510b608680e888570444214c04901d50c3e18783c8884f013c019441d86060e1c20e437186e2056a033c055036500c60188066837f06fc09e819c884b01540794079809a000a033c07900cd108e02a80f4876708dc167832086fb0ecc1be402b805600820d8c1110655014e02981b088430144010441f81c60374010436f852a0a5c0b140cf8056033c010435786ae0dbc0ad441d845208da1bdc305064106ae0c381aa865f0e7c1bd432d865a0b5c197411f823a047a20dc207066d106616a832a882f0c4c0b14415823603ca062c0b901890d661ac841387360c0a208c30505220c82207c18d034910361ca83ae823f047c01043f580ea0082077c12101dd0e1e1fa838687230e44205c3ab070d062e0c581a2880b0ca4197831103e900f601e840488130b9408880ea880f00e40754405831a00ca1c4c39f07110e061c18380880706240d9440187fa0e421d8c03d000509061d983b0847f0e7c1ce416f83720f720a3c241047e05bc0a343df84ba0f7a1ffc0890122008205ec2290489026606480c7013202f21fec3ab07510e361d9838c83fb0e541c541f583ea07f40b143fb87560de21fcc11106510fde1d483f587560e6a1f9c0390005) (q (ReplayFast.packedGroup 6 0xcf41e442bd85b60f2215dc34b079104a609483c8825704ac1e442ad855a0f22154c2a907910ae619c83c8824f049c1e442b786920f22155c2f707910a5618c83c884d30c5c1e4425985f20f220fcc2fb079103361fe80cc834b0af40fc412f825e06920b9c25902e508be06c8268842b098415c420d83a20852105c1c107990826174822e80bf074402f418183a20602027c2fd009d0776086836a82b30ba40ac411386ea044a0e7c209079100ae078802b01e5025610583c8801f0744007407180e20ed2007c00f012a01820d2c39d025a0614163404b80960ed20c8c04905e904160c882ff03ba0134019401d839e0072050c105014206920fdc1bf01de0ec20f8c103026906c61a681fb03e20c4c0d841fb83f60a541a6831106e1014e0e482d905aa083402941fb86de058c08881fa803b007414242278602089a143c41f07bd07e615482bb03f1091e19d83c8844f0efc1a041f9844e091c112404380860ed208bc117076903460fc83b4811f023c1da409985ca034404c4145828a0b9c0e78049050d0a761738287872603b20ffc265070d076e1318320803b00740ed40df81be04c20fac2ed060a0a84155833502320fda0dbc3fd081610c41488404833b0d4c15b4099836e06741ba82e506520c44189830901320a1c0ff829c836f0dd40fa40a587c606dc0f4804b0795028605280a103190416050800a813302641db40e5820a0eda068c0d1076d02fe05f80e485c70b8c1db437f87560eda1b5c40f076d0d5620d83b6864f0dac1db40b7816e0eda0aec0bf02b90a5e05f8296817702fc05d40b981720eda14ec43d076d029e05383b6853310341db4015802a0eda061c0c3076d036e06d83b6803302fc00c4279817e0a7200bc017076d02ae05f80aa819303241db419d85320eda050c0a1076d029605283b681bf037c1db4117822e0eda086c10d076d033620580cd064d06561cd83fb03ce0b440ca80fb006a06720cac1e707f6102c0ca819c846709e4119429b8386098c09e82d10499031606283b684a30edc1728111079d04560498355076d03860bf8273058d026614d8115069e038404c825085730a2c15c430986fe0eda11bc101046d08560bf8214860f07240c48148820b04142038131016e0ffa15bc17f039506de1ed81e707c505ce06c8172810b06dc042426984d20c1c200828d056d08561e1822483c70e8c1c0839b07fa0e6412081e3042a0c221fcc0e1076d02de08280b687a30444049835102690dd608a83b683b7012400783d080f7076c03d820e8307060c18f828f06e909ae135824c824b0d4c09a83f9026500b604981d100be04d409c812502460e740168181048e089a015c02b02650fe6045841e8443073411043f786a60f0c09b43f58392009a1f5c185044d096e09283c8837b024c0e6806080e706f412d82ef060601cc1cc42d383a6083a0c0c0950302089215fc17f057d06a616981a887bf0d4c04981368643071418140f985de0964114809f05160c82031c06301f10f461ff8060879f101c207836b00050e3e0e2826306b10d561a9843c86830d0402a835507e90c9e19381ea862b0b9418a436588060ba420384388677082419d42a5811608341124169844605a411241ff83fe024a09fc2a5027e0d941c743cd8376085c1f243c381160254010437b80360dea02fc0550126017c1dfc00f073a085a1d8c05b000a0ec20d3c04900b5052602482eb0292069a19dc2f706750d1e08880e6847308e409f40f581ea03cc09080b1812e02c20bec17d044d07ee1a881fa865b02541ce42e182220cb405180a905c210a2072c01f01c90cb61708315822203a216fc315068d07760ee81df05bd0c9e193809d07990886049805a83f707ec19640778442089c03b80950042107c15582c4839707440498226809f072c0274355803a0ffa109c21306a907fe10981fe841f084c1074225844a0efa111c223077d088611083be844f089c1df4095812a0efa045c08b077d07ce0f983be83e307c41df41ef83de0efa049c093077d07260e483be83a307441df4185830a0efa0c0c181077d05fe0bf83be843b08741df420d841a0efa104c209077d082e10583be82fb05f41df41f783ee0efa0fdc1fb077d07e60fc83be8437086c1df421f843e0efa0e6c1cd077d0d361a683be86970d2c1df408f811e0efa1a8c351077d0b8e08282e287570bac08680ea859f0b24167832186420c0a1c3c433046e0e6a1bdc051066d0c5618a80898112107a027c14b009d0cee154833a823f0bfc16f40f9823e03e218ac347070e04ca0d6c0ad04660eac078407386fa06b2015c135019601cc01542e3862a0dec044840c84870b8c2154001848600021bcc24306f1026e121809a837f06fc1e143b384860faa077c0ef078508c611883c2850b0a141e1423384660f0a057c0af078502b605683c28297052c1e142ab85560f0a124c24907850bde17b83c285fb0bf41e14275848609d217fc2ff078509be13783c284e309c41e140b1848602c2154c2a9078508b611683c282a3090c0a842b184860ac20a7c243029d09b613683c284ef090c13b437185ca0fe21a0c1cb06810c5609c813501be047a184c30903c60c7a186c03907bd0006000804d062a03ca143c2d7008210b211bc3fd0816027c186420587ee0c9a0f5c3af046d06ce14381eb040a) (ReplayFast.packedGroup 6 0xe400e83530126004402c805707760bac0e68049060e069c0a48121037a062c0a6802905ba00d407681630462001c04b818c80b30f0401c8025003a0d4c008810108220e9c120809305da0c140e8817f033a08940f0820306660a840d1807680af009417683c1007204040f6829b0771014609e843b049900e61e2801d00bd00c61f58336803b0f1401c803100a20f04080802508420eb411f81e905da0c141c7805700ba09940ff8397036a00741ee805503f5015e1cf83db072e089c1f24051806200fc028810b07d1014612183ba807f04441e34039821e01041608031077500d61e082530452009418280fb03f900c6012812507820bb40e081e7036d009601283c10062014401c826503d2043418e81dd007e0f141448059006a015c08583d504aa049c05c800300c6101a02bc0ff020a0bc402b403581f20b24166831f075a0cbc1c4819b006a07aa02cc10d038206ec02bc10b02460f9201fc2b700ad00e60188025078209940948289007204340208047011a0274167803f00e2078418f838b03d500fe00a80c3015d00e60968050803f008401f801f00b2042415e4031878e009410c811c80570774214402580a20f04063803900f6009406c82610516027c08081e9072a02ec20b822f075a05dc1c482cb050208ec07c813e804b031c15580510072096c079810f00560acc06d808d0082085c14282d7026201bc01282b900e201b403f803080f702dc1e3406f82620bd405f807b05a601ba06dc10f008203aa018c1d9006100e601c83c481770994148809f038a0b3c08081e9075e099a01cc3c100a2031c095803905560adc15480db0522099404f80bb020207a411b829707360eb41cb838903d6071409183dc80730aa401c80e3050904be1b183ba82570f14092c2bf078d048e12d821681b7095406d4109852a085c10740f983ce049204dc1090135031e1e08051018e02dc04f8123038a03e41e34123813e053c1f18291024602260e081bb07b6071c1ee405780ae04cc044813481f30a4409140dd81ba04da063c051078204ac14580c701f20e240dd83ad016e04b41ca822707dd04b6087804104b60b04105412b80a20f0409480b702560fc402ec291020207a40b6805c82570adc0fc825b044e008401f82c7057a007c14a820e816f0864088802a80af04ac05b8056825302ec1e2403f855a008612d81f907fe00fc1a18020824b0704066412384a60bbc20e408b86e60852028c0510222014412d830f057604d404582bd058e087420c40cf86520ad413d827880cf019c1e0408b826a04cc04580ce80a30f1c06f83c104b6048c09281f901e6014414383c4824b027c13280d9016708dc1ae80b28247096c04982bb021e04d206fc10d0576024c06f412183ee05f208ec10d0055044e09381f0820b097c1448026808f045c02340f783da03ba050c2eb014103be0dc82f10512033201cc2b704e204740b5803880ef05fc13881a1003201da06fc139026a04ac14c40db824e0b1a06ac05705b502060e7808081070d54196808281330d3c04c40b7883e0caa031c2d705c602dc10983ff00c6049c06f40d1835a000a011c093073a046c011806d00e207cc10f83a881770adc087808d026a04e4095841e815f015c098402b84b607e40154083826604d406d83c280ff042412a812705ee03dc05d80f080d70e0c18680af086901a604983530449016612d81f9058d00e6155805704d200e2023c04101cd00fe07182b7026d00e615482b7058d00de086804701cd005e12d82bb026d001607781bf02260d54002821f006e000c00b803f00e100de077803700b201c40118284800b016c00280688067000c01c818f020a0194019406784be0f12006c09306a6006416f805505460dec19b8067042e035420f8185001a096c09782c302be0ac4136406781260d4c00c837b083e0a1c006812f033209d412482a30349017e0d883c680af04ac0948020805f0c141b34027840a0c0a006c35305be024c0d8825b073a048c0c2822503a60844013806b0402067c006401986a6024c0b881b100320754017825b073a048c0c28011040207340c48211044900be16e8343050d0066049801903de03440e6800d050e01440d3400d839a024c1a9825b073a048c08d8185001a0194112821100be019c15182a7029e02b4001401986a60b7c0498171036200640e9821b040201ac02d807f00aa0a1c108825a80330d4c0b881b1022a0044100816103ae07640ae812502b2006408f802f050e0144041402f85d20d4c16f8093073a04b40908185005e08f4112805701d9020e0498083050d0826176830506b1047e174811e819b0334209411f845a047a0dbc265036e0e6c219412583f206c40eb81d502ba091c0ac82090002000a008c093021e049409c80dd0022107a090c39d024204b40c282b1058902060fc825b05b50046040820d008200440734269852a09a40b142bf82220d3c16f411d84e204720d0c271057d062e0f7818a8087010c06881a085ef095409382f480d300dc001401980d20062032c06900c901b603683b480df01bc1da41f383e60ed200ac0150769005e00b83b4807f00fc1da406b80d60ed2046c08d0769043e08783b4806f00dc1da404180820ed2109c33104250ac619882b0855f0cc415742118662084217ac34507910b6e19f83c8858f))) (q (q (ReplayFast.packedGroup 5 0x12029c1910009014614e8004809f0514002404781c20012021c0a7000901061708004807705640024039845a001201bc26f000900be2018004805b02a4002402981460012012c2730009001e003814080470ba4002401d8286001200ac2e70009004e15d82950101003e002810f06c900261b28004800f08d4002c0050776001c00940058012001400380990789001601282ed078200140e0825f06060e8c1b6839906fa061c0aa8227077100261e3800503ce009418283c105da07041ec826506b203ec00482df0789002601282ed078200140e0843307460e041cc8241060a079c132835901f600bc147828304fe0e6c18e800704260fe4042800f01fe07740048015023603140728002802b0f5c11383d2801f001401281c105da0c140f383c107fa0f64003808d026204641ce8167002a060c1ab80c906b60ddc04e808700ea05ea002c0230776001c014811701060d4c1e283c1000a0a24012830504ca0bb4023809d001e0e141cc83a70476065c219400f8782001c014811701060d4c1e280050512099401282ed008e0274028804103ba023c1c6801d005a0a140f0800f01de00e2002c11701060d44020804701d600dc16a804d01ea0012016c117008201c400a82848053008c1dd802505da0f04003811503ba0f140338029060a07b407b8289019a0c7c0da81c3074e090401c803b005a0ef201dc025048a0f02016c00703ba043404980250296013c17e802d000500e601283c107ba01541fa8391006b06fc1f94029800e00a2016c32705b2014c0d7829904060c94098402984a20f1a011c007039a0bac0868049080e0284073401380920dfa008c03b009a0882004c1c104c604f40ca81da800f00941e0801105da002404f8007086607fc1cd810108160a7c09d80130046073402140238026064c01282ed078200440038433001206dc04f82b300ce0e6c2058165053e08ac01681e30471004e012801105660f041458067001200d41768007086606dc04f839b0816059411583a506c207fc07e810101f6078406c8041011e01c400980c1016a0d7c0ad81e50775001e01c804b0072009400882b307820a2c0338009006a024c0da810f0082036c073805b00c20b5400380290156008c13e40398782004406c809f00120acc03380b2806b0c14176812e805b076c0bc808b0741007601280bd078100261e08011004a01f401a83c700220acc172811106a20f4407480eb005a00740048233015500d61e38035062a102400480ab012e0a8c1de403587820044012809f05da0a2c10381bb086e0e641cd837d081606a4212401d80220acc01280cf01ae0c441574011878a) (ReplayFast.packedGroup 4 0x92c0ba825b03f2004c00b81cb01e202fc0658201003a041a00cc015001e0064021810102e5006600a804f003100ae00382bb01260744007809504b2088c0b480450401006600c8151078a009600381d1001e06740bf802502ae01a40e982008033001c0e883c5033a05fc1a982a50032107c0234007878e005400782270766054c027801504ba00ac0f483bd03760e5c013839b07fa010c14983bb05a2001c0d9402d802a095c016402184b6008415b80dc802b010400a401b805e10a200ac00f00760bfc1e3801504b603c402680f2802b0bb400a8043050a00ec182810103da00dc19183a7075a090411f826b003600cc10481b907ba015401a83f48067093c1f3835301c606140fa82c4803700541768305008604040f68323075a08fc13583a7048200dc142801b0076008c17f803903820c6c0d5824f07ba06b402a80d3006500de0218101060a0a14048801b00760bfc01b806b002a07b4191803d074d01360568078808b0aec14a81cf03020352016c28d004d001e1b480068007101c0178003005a01141a3402b804603ec080802f0055005600a83ba809706ec1ee403d8482034200ac04b002a012401d810b050a03b4081801b0052063402b804d00ca00f2026c03b03be00f6001804d00790016213800480b3051c0024057823e)) (q (ReplayFast.packedGroup 3 0x85c009800300e6006a009c043001e04040f480090032096c10b8013038a00541d9801500e600b41f640138012096c10b8019000e012c00a82ef063a00240218007014a0f84016810101fa004c1e94009803e00fc004401b8076008c00383e30222006a00fc015000e0de4021800f02020c14179814f0636007c044400380460fbc0888002803f071418d400d86a6024c00381c900aa0034018401d838607b41044013802a07e412d80128033096c15b801e8027095404d400780820f1c00a804f003200ac1d98015000e037c027802b02a200941e2828d001e0aec1dd81ed0202024c08981d104ae009c0dc83d70616) (ReplayFast.packedGroup 2 0x1041e380150006001c01d80930012002c12d81f9002e00840788001019609dc00280b100b1002e00a8043001e040400581730789002e00a80090006001c1bc8043001e040400683bb03da00740b782088013000c0248053039a004402880290015000e00a800904b6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446876 : (runProg 5 (evenMask 217) (s2446876,get4 s2446876 0) p2446876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h3 h28 h58 h64 h84 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u20 := (R (R u3 Z3899 3) u84 84)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u27 := (R u60 (R u28 (R u20 Z1403 20) 28) 60)
  have u26 := (R u60 (R u28 (R u20 Z1409 20) 28) 60)
  have u32 := (R u60 (R u28 (R u20 Z1412 20) 28) 60)
  have u12 := (R u60 (R u28 (R u20 Z1414 20) 28) 60)
  have u76 := (R (R u3 Z3895 3) u12 12)
  have u90 := (R (R u3 Z3903 3) u26 26)
  have u91 := (R (R u3 Z3905 3) u27 27)
  have u96 := (R (R u3 Z3909 3) u32 32)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2446876 := ⟨⟨⟨⟨⟨(R u65 Z31 65),Z2380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z751 71),Z2754,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1520,(R u121 (R u91 Z3041 91) 121),Z1520,Z1520⟩,⟨Z2055,Z3762,Z2055,Z2055⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2482,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u90 Z895 90),Z2806,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z3180 u58 58) u64 64),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2165,Z3862,Z2165,Z2165⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z2591,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1099,Z2907,Z1099,Z1099⟩,⟨(R (R Z1735 u2 2) u33 33),Z3261,(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩,⟨(R u60 Z2235 60),(R u3 Z3927 3),(R u60 Z2235 60),(R u60 Z2235 60)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R u20 Z2660 20),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u96 Z1223 96),(R u121 Z2977 121),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u101 Z1901 101),Z3534,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2329,Z4110,Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2411,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u76 Z790 76) 96),Z2764,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u90 Z1532 90),(R u57 Z3111 57),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u121 Z2093 121),Z3778,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u71 Z366 71),(R u57 Z2490 57),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z910 90),Z2837,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u91 Z1597 91),Z3206,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2191 u35 35),Z3874,(R Z2191 u35 35),(R Z2191 u35 35)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z2627,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1128,(R u57 Z2919 57),Z1128,Z1128⟩,⟨(R Z1761 u97 97),(R u96 Z3299 96),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u76 Z2256 76),(R u3 Z3937 3),(R u76 Z2256 76),(R u76 Z2256 76)⟩⟩,⟨⟨Z652,(R u60 (R u20 Z2665 20) 60),Z652,Z652⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u92 92),(R u121 (R u90 Z2981 90) 121),(R (R u90 (R Z1336 u89 89) 90) u92 92),(R (R u90 (R Z1336 u89 89) 90) u92 92)⟩,⟨(R u101 Z1933 101),Z3635,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2345,Z4138,Z2345,Z2345⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z2434 u103 103),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u96 (R u76 Z801 76) 96),Z2771,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R u121 Z3136 121),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u121 Z2109 121),Z3827,(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z2525 121),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z2858 u103 103),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u96 (R Z1653 u92 92) 96),Z3211,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2219,Z3880,Z2219,Z2219⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z2648,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u71 Z1167 71),(R u57 Z2924 57),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u96 Z3306 96),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u76 Z2267 76),Z4015,(R u76 Z2267 76),(R u76 Z2267 76)⟩⟩,⟨⟨Z704,Z2679,Z704,Z704⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),(R u60 (R u57 Z3002 57) 60),(R (R u91 (R Z1389 u89 89) 91) u92 92),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩,⟨(R u101 Z1939 101),Z3665,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2358,Z4163,Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z2461 u64 64),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u65 Z843 65),Z2794,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,(R u121 Z3143 121),Z1553,Z1553⟩,⟨(R Z2138 u58 58),Z3858,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z2565 u58 58),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1054,(R Z2885 u64 64),Z1054,Z1054⟩,⟨(R u96 (R Z1658 u92 92) 96),Z3245,(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,⟨(R u60 Z2226 60),(R u3 Z3915 3),(R u60 Z2226 60),(R u60 Z2226 60)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R u20 Z2654 20),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u20 Z1195 20),(R u121 Z2933 121),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z1866,Z3331,Z1866,Z1866⟩,⟨(R u101 Z2311 101),Z4059,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z2699 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1496 u89 89),(R u121 Z3037 121),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2028,Z3708,Z2028,Z2028⟩,Z2368⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2382,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z754,Z2758,Z754,Z754⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2056,Z3763,Z2056,Z2056⟩⟩,⟨⟨(R u71 Z361 71),Z2484,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z899 90),Z2811,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R (R Z3181 u58 58) u64 64),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2166,Z3863,Z2166,Z2166⟩⟩,⟨⟨(R u76 Z479 76),Z2594,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1114,Z2909,Z1114,Z1114⟩,⟨Z1750,Z3262,Z1750,Z1750⟩,⟨(R u60 Z2237 60),(R u3 Z3929 3),(R u60 Z2237 60),(R u60 Z2237 60)⟩⟩,⟨⟨Z637,(R u60 Z2661 60),Z637,Z637⟩,⟨(R u96 Z1228 96),(R u121 Z2978 121),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3613,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨Z2332,Z4112,Z2332,Z2332⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2414,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z794 96),Z2766,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1535,(R u57 Z3112 57),Z1535,Z1535⟩,⟨(R u121 Z2096 121),Z3780,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z2493 57),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z913 u84 84),Z2839,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u91 Z1598 91),Z3207,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2193 u11 11),Z3875,(R Z2193 u11 11),(R Z2193 u11 11)⟩⟩,⟨⟨(R u90 Z485 90),Z2642,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u71 Z1161 71),(R u57 Z2920 57),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1799,(R u96 Z3300 96),Z1799,Z1799⟩,⟨(R u76 Z2258 76),Z3968,(R u76 Z2258 76),(R u76 Z2258 76)⟩⟩,⟨⟨Z697,(R u60 (R u20 Z2667 20) 60),Z697,Z697⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u92 92),(R u121 (R u90 Z2982 90) 121),(R (R u90 (R Z1337 u89 89) 90) u92 92),(R (R u90 (R Z1337 u89 89) 90) u92 92)⟩,⟨(R u101 Z1934 101),Z3639,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2346,Z4142,Z2346,Z2346⟩⟩⟩,⟨⟨⟨Z247,Z2435,Z247,Z247⟩,⟨(R u96 (R u76 Z803 76) 96),Z2773,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u96 Z1540 96),(R u121 Z3137 121),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2117,Z3829,Z2117,Z2117⟩⟩,⟨⟨(R Z436 u89 89),(R u121 Z2529 121),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u20 (R (R Z993 u4 4) u19 19) 20),Z2859,(R u20 (R (R Z993 u4 4) u19 19) 20),(R u20 (R (R Z993 u4 4) u19 19) 20)⟩,⟨(R u96 (R Z1654 u92 92) 96),(R Z3232 u64 64),(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨Z2220,Z3881,Z2220,Z2220⟩⟩,⟨⟨(R u76 Z526 76),(R u60 Z2649 60),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u71 Z1171 71),(R u57 Z2926 57),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1818,(R u96 Z3310 96),Z1818,Z1818⟩,⟨(R u101 Z2304 101),Z4053,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R u71 Z736 71),Z2685,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R u57 Z3010 57),(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨(R u101 Z1940 101),Z3668,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2359⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2462,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z849 65),Z2799,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R u121 Z3144 121),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2140 u58 58),Z3859,(R Z2140 u58 58),(R Z2140 u58 58)⟩⟩,⟨⟨(R u76 Z470 76),(R Z2567 u58 58),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1072 u69 69),Z2890,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1712,Z3258,Z1712,Z1712⟩,⟨(R u60 Z2229 60),(R u3 Z3921 3),(R u60 Z2229 60),(R u60 Z2229 60)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R u60 Z2655 60),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u96 Z1210 96),(R u121 Z2935 121),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3475,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨(R u101 Z2317 101),Z4105,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R u71 Z746 71),(R u101 Z2729 101),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1500,(R u121 (R u91 Z3038 91) 121),Z1500,Z1500⟩,⟨(R (R Z2034 u8 8) u39 39),Z3710,(R (R Z2034 u8 8) u39 39),(R (R Z2034 u8 8) u39 39)⟩,Z2369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z2385,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z758,Z2760,Z758,Z758⟩,⟨(R u96 Z1528 96),(R u57 Z3106 57),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2057,Z3775,Z2057,Z2057⟩⟩,⟨⟨(R u71 Z363 71),Z2486,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z907 90),(R (R Z2832 u23 23) u39 39),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z3183 u58 58),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2167,Z3864,Z2167,Z2167⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z2616 u19 19),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1124,Z2910,Z1124,Z1124⟩,⟨Z1752,Z3263,Z1752,Z1752⟩,⟨(R u60 Z2240 60),(R u3 Z3931 3),(R u60 Z2240 60),(R u60 Z2240 60)⟩⟩,⟨⟨(R Z649 u69 69),(R u60 (R u20 Z2662 20) 60),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1231 u84 84),(R u121 (R u90 Z2979 90) 121),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u37 Z1910 37),Z3620,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2335,Z4132,Z2335,Z2335⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z2415,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u96 (R u76 Z796 76) 96),Z2768,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u96 (R u90 Z1537 90) 96),(R u57 Z3117 57),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨(R u121 Z2100 121),Z3784,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2516 121),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z958 91),Z2841,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u96 Z1634 96),Z3208,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2194 u11 11) u35 35),Z3876,(R (R Z2194 u11 11) u35 35),(R (R Z2194 u11 11) u35 35)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z2646,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u71 Z1163 71),(R u57 Z2921 57),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3304,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u76 Z2262 76),Z3978,(R u76 Z2262 76),(R u76 Z2262 76)⟩⟩,⟨⟨Z699,Z2674,Z699,Z699⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u92 92),(R u60 (R u57 Z3000 57) 60),(R (R u90 (R Z1338 u89 89) 90) u92 92),(R (R u90 (R Z1338 u89 89) 90) u92 92)⟩,⟨(R u101 Z1936 101),Z3658,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2348,Z4143,Z2348,Z2348⟩⟩⟩,⟨⟨⟨Z287,(R Z2456 u64 64),Z287,Z287⟩,⟨(R u96 Z804 96),Z2781,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1541 96),(R u121 Z3138 121),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2126,Z3830,Z2126,Z2126⟩⟩,⟨⟨Z440,Z2541,Z440,Z440⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),Z2862,(R (R (R Z1049 u5 5) u17 17) u23 23),(R (R (R Z1049 u5 5) u17 17) u23 23)⟩,⟨(R u96 (R Z1655 u92 92) 96),(R Z3233 u64 64),(R u96 (R Z1655 u92 92) 96),(R u96 (R Z1655 u92 92) 96)⟩,⟨Z2223,(R u3 Z3897 3),Z2223,Z2223⟩⟩,⟨⟨(R u91 (R u76 Z529 76) 91),(R u20 Z2651 20),(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨(R u71 Z1172 71),(R u121 Z2930 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1842 u4 4) u35 35),(R Z3311 u124 124),(R (R Z1842 u4 4) u35 35),(R (R Z1842 u4 4) u35 35)⟩,⟨(R u101 Z2307 101),Z4056,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z2697 u84 84) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),(R u57 Z3011 57),(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,⟨Z2011,Z3670,Z2011,Z2011⟩,Z2361⟩⟩,⟨⟨⟨(R u71 Z321 71),Z2465,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z864,Z2802,Z864,Z864⟩,⟨(R u96 Z1581 96),Z3158,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2143 u58 58),Z3860,(R Z2143 u58 58),(R Z2143 u58 58)⟩⟩,⟨⟨(R u90 Z476 90),Z2580,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1075 u69 69),Z2891,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1726,Z3259,Z1726,Z1726⟩,⟨(R u60 Z2231 60),(R u3 Z3923 3),(R u60 Z2231 60),(R u60 Z2231 60)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R u60 (R u20 Z2656 20) 60),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u96 Z1217 96),(R u121 Z2937 121),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u101 Z1891 101),Z3509,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2320 101),Z4106,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u71 Z748 71),(R u101 Z2742 101),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1509,(R u121 Z3039 121),Z1509,Z1509⟩,⟨Z2051,Z3716,Z2051,Z2051⟩,Z2372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z2388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z779 u8 8) u12 12) u15 15) u32 32),Z2762,(R (R (R (R Z779 u8 8) u12 12) u15 15) u32 32),(R (R (R (R Z779 u8 8) u12 12) u15 15) u32 32)⟩,⟨(R u90 Z1531 90),(R u57 Z3110 57),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u57 Z2067 57),Z3776,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u71 Z365 71),Z2487,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z908 90),Z2833,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u91 Z1592 91),(R (R Z3184 u58 58) u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2169,Z3873,Z2169,Z2169⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z2618 u19 19) u35 35),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1126,Z2911,Z1126,Z1126⟩,⟨(R Z1760 u97 97),(R u96 Z3294 96),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u76 Z2253 76),(R u3 Z3935 3),(R u76 Z2253 76),(R u76 Z2253 76)⟩⟩,⟨⟨(R Z651 u69 69),(R u20 Z2663 20),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u121 Z2980 121),(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨(R u37 Z1913 37),Z3632,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2341,Z4134,Z2341,Z2341⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z2430 u103 103),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u96 Z800 96),Z2770,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u96 (R u90 Z1538 90) 96),(R u121 Z3132 121),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R u121 Z2106 121),Z3824,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z386,(R u121 Z2523 121),Z386,Z386⟩,⟨(R u91 Z961 91),(R Z2856 u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1636 96),Z3210,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2217,Z3877,Z2217,Z2217⟩⟩,⟨⟨(R u76 Z523 76),Z2647,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u71 Z1165 71),(R u57 Z2923 57),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R u96 Z3305 96),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u76 Z2264 76),Z4001,(R u76 Z2264 76),(R u76 Z2264 76)⟩⟩,⟨⟨Z701,Z2676,Z701,Z701⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u60 (R u57 Z3001 57) 60),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,⟨(R u101 Z1937 101),Z3661,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2356,Z4145,Z2356,Z2356⟩⟩⟩,⟨⟨⟨Z290,(R Z2458 u64 64),Z290,Z290⟩,⟨(R u65 Z840 65),Z2793,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u90 Z1543 90),(R u121 Z3142 121),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2128,Z3854,Z2128,Z2128⟩⟩,⟨⟨(R u76 Z467 76),(R Z2563 u58 58),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1051,(R Z2881 u64 64),Z1051,Z1051⟩,⟨(R u96 (R Z1657 u92 92) 96),(R Z3234 u64 64),(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨Z2224,(R u3 Z3901 3),Z2224,Z2224⟩⟩,⟨⟨(R u76 Z587 76),(R u60 Z2652 60),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u71 Z1175 71),(R u121 Z2931 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1865,Z3318,Z1865,Z1865⟩,⟨(R u101 Z2310 101),Z4057,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z2698 u84 84) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1495 u89 89),(R u121 Z3036 121),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2025,Z3689,Z2025,Z2025⟩,Z2366⟩⟩,⟨⟨⟨(R u71 Z330 71),Z2473,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z877 20),Z2804,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u96 Z1582 96),(R (R Z3179 u58 58) u64 64),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2150,Z3861,Z2150,Z2150⟩⟩,⟨⟨(R u76 Z477 76),Z2589,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1076,Z2906,Z1076,Z1076⟩,⟨(R (R Z1734 u2 2) u33 33),Z3260,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2234,(R u3 Z3925 3),Z2234,Z2234⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R u60 Z2658 60),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u96 Z1222 96),(R u121 (R Z2945 u89 89) 121),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u101 Z1892 101),Z3524,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2322 101),Z4109,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R u71 Z749 71),Z2753,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1510,(R u121 (R u91 Z3040 91) 121),Z1510,Z1510⟩,⟨Z2054,Z3756,Z2054,Z2054⟩,Z2377⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2446876 ok2446876)
