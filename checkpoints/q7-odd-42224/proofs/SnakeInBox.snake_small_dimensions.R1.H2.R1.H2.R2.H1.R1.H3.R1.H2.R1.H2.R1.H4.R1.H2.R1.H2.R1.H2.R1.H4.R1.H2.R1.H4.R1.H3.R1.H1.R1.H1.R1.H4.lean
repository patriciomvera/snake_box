import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2261709 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 13134568226422339960868) (lf 1015892) (lf 9518817198302440767492)) (node (lf 120957017759898) (lf 1007667) (lf 120957017759898) (lf 120957017759898)) (node (lf 62125695672361) (lf 3359035) (lf 62125695672361) (lf 62125695672361)) (node (lf 12175328519692063703106) (lf 688135) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 1630343) (lf 62129454227497) (lf 1630343) (lf 1630343)) (node (lf 35736342732817) (lf 1711436585126035516) (lf 35736342732817) (lf 35736342732817)) (node (lf 12550750362) (lf 3244363) (lf 12550750362) (lf 12550750362)) (node (lf 132506252353741) (lf 14362001432) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1433735) (lf 68727060930637) (lf 1433735) (lf 1433735)) (node (lf 15503515811) (lf 3285391) (lf 15503515811) (lf 15503515811)) (node (lf 17114325179) (lf 3359083) (lf 17114325179) (lf 17114325179)) (node (lf 8120868889) (lf 11543248940) (lf 8120868889) (lf 8120868889))) (node (node (lf 46730922074131) (lf 140203907735727) (lf 46730922074131) (lf 46730922074131)) (node (lf 1062946280693907596) (lf 3375389) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1613893) (lf 3539321) (lf 1613893) (lf 1613893)) (node (lf 105784551419033653416149022) (lf 16107044931) (lf 105784551419033653416149022) (lf 105784551419033653416149022)))) (node (node (node (lf 1335431) (lf 108203214755541699262988326) (lf 15033204832) (lf 1335431)) (node (lf 6375612447) (lf 8121147479) (lf 6375612447) (lf 6375612447)) (node (lf 62126769446929) (lf 3375425) (lf 62126769446929) (lf 62126769446929)) (node (lf 7315497029) (lf 1106040) (lf 7315497029) (lf 7315497029))) (node (node (lf 79791760605864921497911300) (lf 132506789404873) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 87046200935750735069642768) (lf 14093884496544902398014) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723570860061) (lf 3211601) (lf 68723570860061) (lf 68723570860061)) (node (lf 12544200348022960848916) (lf 16107044888) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 2214731785) (lf 68726792233005) (lf 2214731785) (lf 2214731785)) (node (lf 10920940892388331929608) (lf 3227913) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 17114325151) (lf 3375473) (lf 17114325151) (lf 17114325151)) (node (lf 6376087579) (lf 12483231802) (lf 6376087579) (lf 6376087579))) (node (node (lf 10256777031044682629126) (lf 13577312605488510795824) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228259887) (lf 3178785) (lf 4228259887) (lf 4228259887)) (node (lf 97926681079912863791333380) (lf 3391869) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 13422461000) (lf 1153045214564942032) (lf 1153045214564942032)))) (node (node (node (lf 4630585349) (lf 130857387475110) (lf 983140) (lf 4630585349)) (node (lf 10805829787) (lf 8523849851) (lf 10805829787) (lf 10805829787)) (node (lf 1564839) (lf 3522881) (lf 1564839) (lf 1564839)) (node (lf 663631) (lf 12482723864) (lf 663631) (lf 663631))) (node (node (lf 95118293082253) (lf 1941613) (lf 95118293082253) (lf 95118293082253)) (node (lf 11409866915) (lf 140203706269886) (lf 11409866915) (lf 11409866915)) (node (lf 35738356244527) (lf 3424597) (lf 35738356244527) (lf 35738356244527)) (node (lf 14430027926) (lf 10469670940) (lf 14430027926) (lf 14430027926))) (node (node (lf 10805715085) (lf 69826572574823) (lf 10805715085) (lf 10805715085)) (node (lf 10994736874783114616866) (lf 3244303) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1441187619047702560) (lf 3482023) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 68725718605909) (lf 819264) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1269787) (lf 141303419347177) (lf 1269787) (lf 1269787)) (node (lf 7449468967) (lf 3309863) (lf 7449468967) (lf 7449468967)) (node (lf 98530627489893313900199942) (lf 3539325) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564843680) (lf 983119) (lf 1153045214564843680) (lf 1153045214564843680)))) (node (node (node (lf 73735) (lf 66528037642343) (lf 16107110512) (lf 73735)) (node (lf 35736342749213) (lf 8523833403) (lf 35736342749213) (lf 35736342749213)) (node (lf 94905178124558541550600218) (lf 3227975) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1695943) (lf 13422362648) (lf 1695943) (lf 1695943))) (node (node (lf 385041) (lf 59930565189677) (lf 385041) (lf 385041)) (node (lf 1368103) (lf 17248944352) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 3424613) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120967253) (lf 819240) (lf 8120967253) (lf 8120967253))) (node (node (lf 7674638256168252833928) (lf 110621361574202983892762670) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 90673421238059478307651620) (lf 3358995) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 581699) (lf 3408249) (lf 581699) (lf 581699)) (node (lf 68725718556701) (lf 688195) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 85837127663781805736280084) (lf 1007735) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1450033) (lf 3522857) (lf 1450033) (lf 1450033)) (node (lf 44535120437257) (lf 196615) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778806307) (lf 819284) (lf 6778806307) (lf 6778806307))))) (node (node (node (node (lf 1106053) (lf 1892455) (lf 17046683732) (lf 1106053)) (node (lf 120956816408716) (lf 13651140118577370775602) (lf 120956816408716) (lf 120956816408716)) (node (lf 62126769446957) (lf 3277119) (lf 62126769446957) (lf 62126769446957)) (node (lf 1053962173398220994) (lf 1106004) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 22541666164741) (lf 66527500738601) (lf 22541666164741) (lf 22541666164741)) (node (lf 35736342700049) (lf 2089087) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738222026781) (lf 3260747) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506252353737) (lf 15033171992) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 927837191354318982) (lf 68727060930605) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26940786663433) (lf 3350935) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551866543) (lf 3211631) (lf 140200551866543) (lf 140200551866543)) (node (lf 8120967193) (lf 11543412780) (lf 8120967193) (lf 8120967193))) (node (node (lf 46731190542357) (lf 1974385) (lf 46731190542357) (lf 46731190542357)) (node (lf 129753983303820) (lf 3391773) (lf 129753983303820) (lf 129753983303820)) (node (lf 55531042086981) (lf 3187075) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862871) (lf 983107) (lf 140202833862871) (lf 140202833862871)))) (node (node (node (lf 1597587) (lf 130857454854342) (lf 15033368672) (lf 1597587)) (node (lf 2080595991) (lf 8523800679) (lf 2080595991) (lf 2080595991)) (node (lf 132503030849709) (lf 3408193) (lf 132503030849709) (lf 132503030849709)) (node (lf 7315628109) (lf 10469212184) (lf 7315628109) (lf 7315628109))) (node (node (lf 110510650499205) (lf 16108036296) (lf 110510650499205) (lf 110510650499205)) (node (lf 123705863954589) (lf 140754603065566) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311917) (lf 3244369) (lf 68723839311917) (lf 68723839311917)) (node (lf 1761367) (lf 983064) (lf 1761367) (lf 1761367))) (node (node (lf 3288473609) (lf 132507057627309) (lf 3288473609) (lf 3288473609)) (node (lf 10920940892388331913224) (lf 3326221) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 35738356260897) (lf 3408241) (lf 35738356260897) (lf 35738356260897)) (node (lf 14967070875) (lf 1597504) (lf 14967070875) (lf 14967070875))) (node (node (lf 14429642899) (lf 13577312605488242360368) (lf 14429642899) (lf 14429642899)) (node (lf 7449485359) (lf 3359011) (lf 7449485359) (lf 7449485359)) (node (lf 112713432342661) (lf 3416479) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714698912) (lf 13422755912) (lf 1013431976714698912) (lf 1013431976714698912)))) (node (node (node (lf 2483134469) (lf 62129454243941) (lf 17046683748) (lf 2483134469)) (node (lf 12819112095) (lf 8389615723) (lf 12819112095) (lf 12819112095)) (node (lf 1564823) (lf 3547567) (lf 1564823) (lf 1564823)) (node (lf 647239) (lf 524312) (lf 647239) (lf 647239))) (node (node (lf 95118293049477) (lf 62129722712165) (lf 95118293049477) (lf 95118293049477)) (node (lf 55528088969251) (lf 141304358904033) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356244511) (lf 3318163) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120885333) (lf 10469965852) (lf 8120885333) (lf 8120885333))) (node (node (lf 10805715081) (lf 69826572574767) (lf 10805715081) (lf 10805715081)) (node (lf 102816082665643) (lf 3260687) (lf 102816082665643) (lf 102816082665643)) (node (lf 1441187619047604256) (lf 3391859) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 68725718605853) (lf 15435874368) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 102815008792731) (lf 9445818464107210014928) (lf 102815008792731) (lf 102815008792731)) (node (lf 7449600047) (lf 3326247) (lf 7449600047) (lf 7449600047)) (node (lf 127008023060679) (lf 3359103) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214430625952) (lf 1695864) (lf 1153045214430625952) (lf 1153045214430625952)))) (node (node (node (lf 188423) (lf 62129454243881) (lf 1015928) (lf 188423)) (node (lf 35736342749209) (lf 1711436586065690716) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911211163) (lf 3342663) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827023) (lf 647192) (lf 1827023) (lf 1827023))) (node (node (lf 9961593105864873607174) (lf 68726792478765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 56627600613411) (lf 3195139) (lf 56627600613411) (lf 56627600613411)) (node (lf 11732696719070832476190) (lf 3457381) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510256153) (lf 15435874344) (lf 6510256153) (lf 6510256153))) (node (node (lf 1812127763) (lf 132507192090855) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651596) (lf 3277079) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 811075) (lf 3424633) (lf 811075) (lf 811075)) (node (lf 123709890977949) (lf 1597524) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 85837127663781805736230924) (lf 974947) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35737416622121) (lf 3195179) (lf 35737416622121) (lf 35737416622121)) (node (lf 128107132035271) (lf 1105944) (lf 128107132035271) (lf 128107132035271)) (node (lf 13134568226422340206660) (lf 15435874388) (lf 13134568226422340206660) (lf 13134568226422340206660))))) (node (node (node (node (lf 1597573) (lf 108203214782563847118798918) (lf 14362116182) (lf 1597573)) (node (lf 120957017759884) (lf 8523817079) (lf 120957017759884) (lf 120957017759884)) (node (lf 35737416572945) (lf 3326271) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436448837) (lf 819207) (lf 5436448837) (lf 5436448837))) (node (node (lf 22541666230281) (lf 66528037642281) (lf 22541666230281) (lf 22541666230281)) (node (lf 53330676293657) (lf 14093884496544902529118) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311931) (lf 3342667) (lf 68723839311931) (lf 68723839311931)) (node (lf 5704933395) (lf 819224) (lf 5704933395) (lf 5704933395))) (node (node (lf 1187857) (lf 68726792429645) (lf 1187857) (lf 1187857)) (node (lf 26940786647049) (lf 3482023) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866527) (lf 3285391) (lf 140200551866527) (lf 140200551866527)) (node (lf 8120770585) (lf 11543707692) (lf 8120770585) (lf 8120770585))) (node (node (lf 46730922074117) (lf 62129856946225) (lf 46730922074117) (lf 46730922074117)) (node (lf 129754184654988) (lf 3440925) (lf 129754184654988) (lf 129754184654988)) (node (lf 55531042021381) (lf 3219847) (lf 55531042021381) (lf 55531042021381)) (node (lf 9371954918371161129118) (lf 1597560) (lf 9371954918371161129118) (lf 9371954918371161129118)))) (node (node (node (lf 1597603) (lf 130857454854310) (lf 15435874404) (lf 1597603)) (node (lf 4228112411) (lf 8523800663) (lf 4228112411) (lf 4228112411)) (node (lf 132503030833297) (lf 3440961) (lf 132503030833297) (lf 132503030833297)) (node (lf 15906480325) (lf 327704) (lf 15906480325) (lf 15906480325))) (node (node (lf 24740957888517) (lf 7449976939) (lf 24740957888517) (lf 24740957888517)) (node (lf 123705863938193) (lf 140754603065534) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311901) (lf 3342673) (lf 68723839311901) (lf 68723839311901)) (node (lf 14899929286) (lf 1015832) (lf 14899929286) (lf 14899929286))) (node (node (lf 5435957257) (lf 1957999) (lf 5435957257) (lf 5435957257)) (node (lf 1400875) (lf 3162383) (lf 1400875) (lf 1400875)) (node (lf 35738356162593) (lf 3441009) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810525) (lf 647232) (lf 1810525) (lf 1810525))) (node (node (lf 2214797321) (lf 13577312604388730732592) (lf 2214797321) (lf 2214797321)) (node (lf 4228243499) (lf 3211559) (lf 4228243499) (lf 4228243499)) (node (lf 109964384813188) (lf 3441021) (lf 109964384813188) (lf 109964384813188)) (node (lf 1153045214564941984) (lf 688207) (lf 1153045214564941984) (lf 1153045214564941984)))) (node (node (node (lf 13221568645) (lf 66527500755045) (lf 131956831289446) (lf 13221568645)) (node (lf 14966579355) (lf 8389615707) (lf 14966579355) (lf 14966579355)) (node (lf 12752044182) (lf 3178821) (lf 12752044182) (lf 12752044182)) (node (lf 778319) (lf 548888) (lf 778319) (lf 778319))) (node (node (lf 112711552966797) (lf 68727060930667) (lf 112711552966797) (lf 112711552966797)) (node (lf 55528357437477) (lf 17249059056) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823350956091) (lf 3342687) (lf 69823350956091) (lf 69823350956091)) (node (lf 5839167513) (lf 524328) (lf 5839167513) (lf 5839167513))) (node (node (lf 11879587985) (lf 69826438324327) (lf 11879587985) (lf 11879587985)) (node (lf 102815948431523) (lf 3293455) (lf 102815948431523) (lf 102815948431523)) (node (lf 1441187618913386528) (lf 3252619) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 68725987057749) (lf 983104) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 102814874558611) (lf 9445818464107210014896) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819243183) (lf 3408169) (lf 12819243183) (lf 12819243183)) (node (lf 8486466157489704943750) (lf 3383707) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 14362001492) (lf 6913040483) (lf 6913040483)))) (node (node (node (lf 319495) (lf 66527500754985) (lf 17046683768) (lf 319495)) (node (lf 53330676293663) (lf 1711436586065690684) (lf 53330676293663) (lf 53330676293663)) (node (lf 12752216234) (lf 3162443) (lf 12752216234) (lf 12752216234)) (node (lf 1712209) (lf 1695768) (lf 1712209) (lf 1712209))) (node (node (lf 1187975) (lf 68727060930661) (lf 1187975) (lf 1187975)) (node (lf 56628003282983) (lf 3227907) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819325103) (lf 3539301) (lf 12819325103) (lf 12819325103)) (node (lf 8120868937) (lf 16107044904) (lf 8120868937) (lf 8120868937))) (node (node (lf 82814444134824463330082835) (lf 140203907735787) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130303739125901) (lf 3408153) (lf 130303739125901) (lf 130303739125901)) (node (lf 1614019) (lf 3449251) (lf 1614019) (lf 1614019)) (node (lf 123709890863261) (lf 14362001475) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 121506572230797) (lf 1007715) (lf 121506572230797) (lf 121506572230797)) (node (lf 62126769446959) (lf 3391789) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044949476249747652) (lf 327687) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13134568226422340206628) (lf 16107044948) (lf 13134568226422340206628) (lf 13134568226422340206628))))) (node (node (node (node (lf 1204359) (lf 108203214782563847118798886) (lf 14362280022) (lf 1204359)) (node (lf 4228128799) (lf 8121147495) (lf 4228128799) (lf 4228128799)) (node (lf 62126769446953) (lf 3350935) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436448781) (lf 983047) (lf 5436448781) (lf 5436448781))) (node (node (lf 40134926082057) (lf 62129453998121) (lf 40134926082057) (lf 40134926082057)) (node (lf 53330676293649) (lf 14093884496544902529086) (lf 53330676293649) (lf 53330676293649)) (node (lf 68723570860077) (lf 3178833) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820741) (lf 15435874328) (lf 6241820741) (lf 6241820741))) (node (node (lf 3288473613) (lf 68726792429613) (lf 3288473613) (lf 3288473613)) (node (lf 10920940892388331929636) (lf 3547567) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 17114325167) (lf 3342703) (lf 17114325167) (lf 17114325167)) (node (lf 6376104027) (lf 12482936890) (lf 6376104027) (lf 6376104027))) (node (node (lf 1237015) (lf 13577312605488510992432) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 3522845) (lf 1433647) (lf 1433647)) (node (lf 97926090784102505085681668) (lf 3375485) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 17046683715) (lf 1843297) (lf 1843297)))) (node (node (node (lf 873787397950718084) (lf 127558852591782) (lf 16107044964) (lf 873787397950718084)) (node (lf 4228112407) (lf 206716307161192) (lf 4228112407) (lf 4228112407)) (node (lf 3959840787) (lf 3473729) (lf 3959840787) (lf 3959840787)) (node (lf 8707854109071898083468) (lf 11543085080) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 9887797112474236461060) (lf 109412288176133265261609002) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 87650737709102135901454371) (lf 140754602934462) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564735) (lf 3391829) (lf 1564735) (lf 1564735)) (node (lf 14899929238) (lf 17046683672) (lf 14899929238) (lf 14899929238))) (node (node (lf 3288604689) (lf 69826572574827) (lf 3288604689) (lf 3288604689)) (node (lf 10994520702001000833058) (lf 3211535) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1441187619047702576) (lf 3457393) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 68725987057755) (lf 688192) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 10330320810210796666888) (lf 141303419363565) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4228243495) (lf 3227943) (lf 4228243495) (lf 4228243495)) (node (lf 112163408068740) (lf 3473789) (lf 112163408068740) (lf 112163408068740)) (node (lf 9445746397716005126304) (lf 1695828) (lf 9445746397716005126304) (lf 9445746397716005126304)))) (node (node (node (lf 107761535877253) (lf 57731273498665) (lf 15436021862) (lf 107761535877253)) (node (lf 1318945) (lf 8389615675) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 3227973) (lf 1531963) (lf 1531963)) (node (lf 909391) (lf 1597464) (lf 909391) (lf 909391))) (node (node (lf 253969) (lf 68726792478821) (lf 253969) (lf 253969)) (node (lf 55528088969221) (lf 17249059040) (lf 55528088969221) (lf 55528088969221)) (node (lf 69823350956079) (lf 3391845) (lf 69823350956079) (lf 69823350956079)) (node (lf 8120885273) (lf 688168) (lf 8120885273) (lf 8120885273))) (node (node (lf 14027202705) (lf 110620845065368920025317422) (lf 14027202705) (lf 14027202705)) (node (lf 129205167038635) (lf 3326223) (lf 129205167038635) (lf 129205167038635)) (node (lf 565315) (lf 3375481) (lf 565315) (lf 565315)) (node (lf 68725718556749) (lf 17046683712) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 120409073885339) (lf 9445818464107209818288) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226795) (lf 3424553) (lf 12819226795) (lf 12819226795)) (node (lf 1646665) (lf 3441023) (lf 1646665) (lf 1646665)) (node (lf 7181475939) (lf 15033172052) (lf 7181475939) (lf 7181475939)))) (node (node (node (lf 581639) (lf 66528037642341) (lf 581639) (lf 581639)) (node (lf 35736342732825) (lf 1711436586065559612) (lf 35736342732825) (lf 35736342732825)) (node (lf 12752216218) (lf 3195211) (lf 12752216218) (lf 12752216218)) (node (lf 101553310987325458780586000) (lf 688152) (lf 101553310987325458780586000) (lf 101553310987325458780586000))) (node (node (lf 1302663) (lf 62129722662957) (lf 1302663) (lf 1302663)) (node (lf 10847144907794593103878) (lf 3252619) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819325087) (lf 3359079) (lf 12819325087) (lf 12819325087)) (node (lf 5704851481) (lf 983080) (lf 5704851481) (lf 5704851481))) (node (node (lf 10335994003) (lf 140203907735783) (lf 10335994003) (lf 10335994003)) (node (lf 96768634470540) (lf 3522841) (lf 96768634470540) (lf 96768634470540)) (node (lf 1630403) (lf 3473785) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 15033172035) (lf 1826911) (lf 1826911))) (node (node (lf 87971467575436) (lf 1007699) (lf 87971467575436) (lf 87971467575436)) (node (lf 35737416605737) (lf 3522861) (lf 35737416605737) (lf 35737416605737)) (node (lf 1044949476249747592) (lf 1105984) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13134550210374361710628) (lf 983124) (lf 13134550210374361710628) (lf 13134550210374361710628))))))
set_option maxRecDepth 524288 in
private def p2261709 : Prog := (q (q (ReplayFast.packedGroup 6 0xf3c08183c282df0da42174015802a05ba048c09108a10b5e14982370539074e0e982d685d70bac0f0425b84b6082a025c04b009a09b21bdc287043a0a3a1a7c29304760a72032c34f054d0186030806500010d4e0e8843e85af0a5414f40a7820a029c0aa42d388be0a8211ac137027210fa07ec0fd046a10fc149829c8473094c127843e845f04ac0a740cf8166033a103c23f04cd027604e8150840b01d408f40bd840e081405e82d7003d075611c81d483fb10f415041f38876099a0f6c1ed048e10a41b7829c83db091c18941b180d606c20f5c107086906760ce822307f2067411181c1074907560fb8312833b0e5c1b581eb033a0e7c14b8393024a0dec1ab835908720da414f81d5074607f40f683af03be0a141a9419d838207ac1b583cf05a6049414b810707f208f422b846107ee06740f9410f821e069411740f181e203ac063418181d606020f5c1eb072f0e440e083c681f703ec09b814e84d70bec16741eb86d607ac1cf826b06f70a3c19dc1bd08d20e841428399075e0cec0f181ac84d70e4c092839b06f20e5414b835706c20d6421c842706d204c414e829f03aa062c0e883a304d60ea415983af050a04d41bd8151029e08b41528105087d09ae1c98125052e0d641b4829d047a0e920f5c36b03d607041fe839706b20da41b0842706ae10e41f683d907020a5c1e7812502620d541c1829d053e0b0c0c5826b064a073c0e383f70566100c142813506b909ae1e78125052e0e5c1ac8369053a0d5c21c822d06f6100c159826a872f0a3c0e1828507ee0acc2014383820a028c0aa437f881e1024159841286f70a1409a82a683d70dac0f581c1079d07160e283e88573079c15c41f983ae090414d40b383f202ca0f5c263052e041c09282b9056a07040db83f503c607ac0ce846106eb08f41fc4373804602dc065436b88360eb40e0840086cb009405f80c8831f00d40c74327864e05d2169c3fd038a070c1f4844107ed06661f7819884d7070c1fb41fd88d20b4c1d040b3816607f20c8c191032e09aa1aac09b02660542098c0fb0262053a152c08701120aa20cac197032a0a921a9c13505510d4617580be8467093c1198266851b0a34203434f8866099a1a1c1bf07d50d060dd840a866706d42034199800a066218fc24d05590c6609b813903c10c4e05a81fc860f0a6409a814f06e60c1a0f7c19d03dd0c1e1458251054d0c160028304833300340cc4305801a002c0c9423581fa08d421f404f85220d5c1b083590872109c1b4835d02a2053c14f8089038e05c402782c30669037606e801685ff050408e42f987de035406b80050333002c0af400f86f6003a0c9c38905fd060e1bf82f882bf0e0c1ed41598332057a00fc19302b2007a006c00d0305001600281828017002c0c1400f872e003a17fc3e5001d0be61e5800e85e70c1c18242ef860e0bca165c307059500ee199803a85d70d5417742d986aa0c6216ac365088d00061b2800085a30c4c17c428386260bfa117c36b045d09661a8834e83cb0dd40f240af86ea02ba02ec37500b908be1a9828283cb0d0411740af85d602ba02ec2d900b900ee16a803a83c30b4401d4181832e06020cfc215089d02fe00e80be8337065c12c4171832a07820b3c15702cd00a600c8028803f007c0b841758322067a034c01b00d105b60cd81e482bb05740b6415f82be05d2169c1e303d9082e0b9820a85770b4c01d400185760002180c223044a103a07ac3750601015602a80f482170434085804284af035408e41818302095c18f836506850e860d981c107410ac60f182b088db089418a436381ae0472174c291062a046c14d42cd80760b341b182e8868b0a4414f416982d20602169c34505a511ae118829a88d306e40e083a288cf00c403f416f82ba05ba0a4c1730359051e0a3814900851196112828e86bb0a44154431786aa0c5a1adc35b06ba0d32164c35505910c96192818088470494211446381760822230c29d08bf10ec13642df847a0a72163c2c705bd0b3e167803a864f00ec193836305990bde1ae82f686430c840c04323813e0542160c18105820c8a22ec03501c9116e215814e88b307f413e829c88af029421e829c88ab00ec09d82d3068a0c0a229c11b0539114602a8042863b0e2c0e083b0862b0a14147416982d20c741b18314889f07d40fe444d85220a72225c04b0092054a224c03108890cc61ae833085030a0414f4445888a010c039813f023d11160698444888f0c7c0c04445827a047207bc1e3055d024e08f8121012603dc02142e386d60b8a19dc28705120e9c0b983a0858b0cec14782c506bd06c60b981b0885f0a44123829c86230c440aa40f581ea024c02142e7858e0b9a19bc36b066d0c46188842f051d0bf61b582fc85f70d9417d43db87b6003a221c38307de010a220c1a303e50ce61ae8338887f00ec0c082cf06ca0c7a21ec42b02a910ee1b4834a886710e41a4437388660dca21cc37506e510de1ae835a886b027c0aa443386ea0c22218c1d9053d0b5e18d82c380760b0c16b442f858e0d82216c15108570c2c1b4c36b06d10cfe1ba833e857f05441ad835d06190af600082bf057910a61a8833a884f0b1c188432f86d60cba212c00103020af41aa832088470a5c14e4421853a0a3c08dc36906d60d62070c11b01c1107e05680ab0085) (q (ReplayFast.packedGroup 6 0x494024830906160cfc19b8369021e02dc06a834505ae074419082d9057a007c2314049824a085c0fa83ab070603ec0a7835500920d9c16b80ea809303240bb838707e20b0c18d801f066a0494145829101ea0cfc21c80bd04120d7412a80bb02e201ac0e48118802f03240d583ff000210640d18411025e04d409b83c9002a105c1df81f5051602e414883f1070e03240bb83ab042e0124026809f085e018c0ec836706e20cfc21382c705ce0e0c0aa81e100f20b6400b801f00de030c104401582e606c411480c102fa05fc0c9816b002901661e283b303460e241f980b107de02b40868059032e00ac0c940eb85220fc41c383e3075603540ae40d1880e06d41d540cf889a0d140c581c7030103261f583ab037e0ffa05cc12b025a01361e2804d076502a6122823481170684125818e80cb0414032406b81fe0414068405f86c60424107405b81fe08ba024c217086901161488285085e0db421b828f04460e9200dc2ef068d005e045805b003500061318021050a0efc1318021050a106c0838001079204d4092814f06160da40bd82ba8003098c0108285015209e420d842b0766041c1f18389070e0a8c139827b000201241e280b1082205ec110805f032600cc1f78045037e0fac015801702c207ec19e8339084e0db41a681530536099c04d81d103fd017e035805e800302a41318021050a106c145841102f606ec00040a981520a141d540a984c6008201dc0b100750226143819e803b079c20a4019803200741be8107044a0322032c0a102a9013e148835708720a9c1b084270746079c0d9814f01d6013a026c0b10712042408e820501a6035c0c983bd02b200cc21840498256040c22d83ca80770c1c16f40218042106c0e083ad00430084088402786ae0d8421c842701120aa2010c021022a008403281c1020e0a441d181e707c60e1c1f8841102f60884000803b004d0006110829108560ecc1f8838707c60e24083812f026a04dc09c81e5079204ac0a583c5000207e414d81d1019e01141f7402180420e32012c0190091008603283ab052211941ac836903f20f2c217835f04b20cdc1b082d1084e0d5c21c81070602064415182b50746079c01282a70552054c126825303be025c152804d047a0e1420680a90896032405c8211041a08ac0b9802103e10136174826d039a07ba012c107074a08cc09b8107052208f41748025016609b40e8832505de02fc0648019009a033a0aec38306a60d12033c12505190196032806702b7070420d406780ce070420c40d583ae091414d40678406086c03380d5022b07041df40d5847a07d41288291020e099c1a5833706d20dea033c1c1082101961d683a90406086c128838d020e0eac1d2828f047a0352030c15d0156000c085845c804f01940a982530136028c01381ff03a20a6a01dc10704420c3c12c826d06160cdc059830d05ee0a440328253004e0a6c0e881f9049e0e8c0f381bf064a0b54177832906ca05d2013c221020e0dc41b6842705a20ce40a980b30136028c036822d019100960ab815b03f50006110837106da00041638339017202cc08a80bf00ce0bb4178806100760094037400184420dc41b6836f05a20cc419c825906e60324059826d004a009c16781d702c6018400081a50351079611e810705220a741b8842702aa0e0c1b6833905a204dc11080b300da032400e82cc832f01d41758080819f04dc09c82cf05f604d40838235032e08cc0fb83490696079419b80ce832b05d41344027804a009c1934191832a10cc0c842eb83b607740b2408981f6054404482ea8633027c18c443583ea07b2215c12d03d610ac217443183ba0212103c103040d0f2e09583ca885f04b4218442d83a20a7a034c0970339006e00d806887470e8c20fc46908150e8e0dd83a3037306e41d5431983b20c6216fc2df010a00cc0074415838611a41cf440f82d6005a0b2c0750242002a05bc0b702c90c66096842d06890c1e039808083ff0a440fc819682cb05940ff428d820e0c1a0f0c0fb03c20544146815485d7053c0a881050151012602480a885bf001c03a8467008509ae07f815481a309ac068428d820a0c620f0c0990142078213ac03302bd09ce146841c80bf01d402f420f800a0034107422d803a0baa107c00b001d015e139805704e90306060820e83e707cc14e4181845a06020e2c1c103890b1613c82de81230b140484005858a0012005c2c500150036162800c80ab0b1402a4147858a051a085c2c502150fce162844881270b1404943ef858a1112021c2c500850ef6162841e862709ec11f82210625090612082a0877700cc04143b9820e053a1cec24305390bae17580be83db04ac0f642c5873a0fcc0e083ee833f0854162819e86f707ec0d3829a86b70a1c210435188a60dea117c12b045e10ac217430587fa044620c81c1075103561ad82668163095c06a811101610b6e1db83f904460ffa166c351063105ee2088419047a106a010c17b041a008210dc2cd05b6103410d840e85b7085c1108414859b0ee41de821307750aee13c829c8473107420582b30831042603b811e80d30aec16d806881530b3405440fd821203f20cbc1970471096e114825a82b30fcc182402180420562214c0d30239048606b812087cb01d4041416f82de0eb21edc14105590f2e121844c872f) (ReplayFast.packedGroup 6 0xd6421c836906ba009c1d88091000500ce1ff839f038606dc03c83f480430a141b68437003f0b6c14740038162008403a801f02be0eec019807300ee000c07280df031a034c06e80530085000e02a8429000501de0cc82f906c6015406f407581620204042807504e9009e09682d7004d008603b8020812301c403f80908147100c16d83148137041c0aa4093836e0fd2048c199039a0be4090807d01c60b6c048823105d2100a048c2f905fd019e0e08392804b019c012402780ce009a02cc06700b1003e033843e801b019c161400b838a0e7a002c00b001a00140074017802e0f52047c38f00260f02033c0670799013e148804e80c3048c030408d83ce0ada045c1e702d901760f8805c810f07a402e40838156017203fc1db00b901ee0d1805c80f3078c02e407183ba0172037c2b300b901ae056805c80cf0e6c00983ec80c70e5c1fe4037824a04d40338001006e11b202ec41f07ed0086010805d010100ee0c28167007605d2030c1330132054202bc2ad00ae0182001c00301210156001805480c3000c0a3405f8006042a02ec0030125010e0018042809b0dd41fe400f801e004c0af4045850a0002020c20b009900fe0b9804c807b08a4026400984be0132003c0130029000e00480070006060c020803f007a0114009844280b708641ad401b8036066a028c297024e0e72027c247084101361e983fb00260e9a012c2d1084e053c06380cb010e03bc012404986d20cdc05a8022808f046c150403b862e0caa01cc135024a00de1488001050a0d5c1b083590872109c1b4835d054e053c2268265019d00d62018013075d00b61108339086e0c4c1474029820200a2013c223050a0a3c1ac836906c2109c148812d00ca074c05484208047091c22c401783860e4a009c1c1002e10740e080128043020c02880808027004c20d812d025604941d983c50792050401140138382005c20e81c10666056c01681c103c6004c20b81490685004e013838707e20f8c20c802102f6104400981f5042607ec0d382a106e2109c1dc83be8043004c19e8339084e0db40104027805a0acc07b81e3004d00be11e81fc804f044c0d7402182a2053c04d8027004203f2016c1c1068100ae1a682068027004c0ad4029844202d406340138382005c20e8013025e0d041e48297024a0ccc0f38017035603dc1df803b0566041c0bd829d087606ac027824d04ce0efc11084108027004c0e083f0802706ec0094023823a035c12b82050212064c0ac838900660fbc0df83eb0056103a009c12f002604ac09681c10091004e0e08023014a027c09780490046053405280a30136027c00b83bf036a045c1c3845501da03cc09783e30816107401d8243005a00841a7802705aa0c9419482cb00260bf41a58267044e00a2016c36f04b20dc414180db005a099c1348227030e05d400982cb065900b601d840a8027036c06c8013005d00a601c80f30329008e0da81bb006e07640318023025e005c01a8155009a07f41858243048e08ec171832f06d201ec010842f005a09fc01481a9037e05a201bc023038200d40aa830b06d200841a7804d008e090c00b815506160bf4097811d019a036c06c8013022e0f8c19282cb05e600dc017404f88160ac42034047836a011a026c1d7049207f201bc039006e04ea023c1bb038204bc00b840b083a00ee11c80f7080d00d601180ff022900a61ef83e707ba00d41f04023825e013c014830b004603a40aa402980c6016a011c117009e07040ec8063025e005c1c3805b06160554011837105ce01e403d808d008e1152011c017025e013c0318117038206ec0da805b0616055416e8387037e07642178281054209f413f82930052041422a83e3011a023c03c806f023a0b8417280c50186008c066805d066201340c481a880530764150802100c6045c097811f007601c403c82e5066206a40ab82c106420c0c164813b006e023c03780110051016e0ec82e300f201c408f405980420b5c21f81d7048a0a82027c12f038206ec024404d80420a04057842480930134205403b804e0914202841306fe03dc2044035856603da013c1d70481008614a842c803f0f9401a8164802f07040004015873e0e941d6839b06f200041428015002e0e44092801f00920a3a00fc001050a013a00bc3a5002e0e2c1d6829100020a14010801500b2079c00f812b071e02c41c68223051e009c1ac813d027e0da4022810b077a010c01d8031039a01fc23580e0808b001c001800e804f0e2c1c780b1022e017c01a81dd01160f9402d8044803f005c1d6829107360de40008285071a088c013828e802b016400f839f074a0004097813507220eb40de839907420a1401080170716076c0ee820f00be096c1c783a70256005202cc3a3073d007e1d2801f026a04bc0008285073e0e441d6802100b204ac0968061071d01661cf8001050a008409a8391025e01641c7801700c30e2c02f80b1006a022c1f2805b82d6003a02cc3ad05220004142824708420126111838c808b0e441c7838b00be00d4045824b00c2021200fc39f000206f41cc401780020eb4022838c802b00041428215051e05bc1ac400187fe0e8c1ff841b01a2005c06481ab07fe000420c81a30822005420b83bf07560a2c18c81f503ce000420c829107e20e1c1f180c902ee016c10b80590792))) (q (q (ReplayFast.packedGroup 5 0x240378029003e0c14200800900de00a4148835906d20fe400a802f00ae04b4013829e805f000c03f8071005e0012013c02906b20da41b0842707b20e040e68003004d018e037802880c301e4014405f810a015a02cc1c1012500d61da8013076d00a601a83d6803708fc05a836106b20b4419b802901e20754059801b017d0126095804880af0c741d94055825609aa027c3ad00261002023c39900260fa2017c055009601f4039804f008d002e00583f8801f041c017400b801e0f42001c00300150156090800a80a30be4005404f80be002a025c363001500c6018800a808f0384005403d808e0a3a01dc0d3001500e602a800a801b05d4006832c806f025c022402d86760e7a015c02d005500ce1b48058801f004c1d2400b811e0f0a004c00907860fe400583ff08020f3c0088403073e0edc07f801d036e071400783f480230ffc09583f9050a0b6c027400f80f601e402e8087012e07342008247025607f2005c3ff001e0f1c1fe83f9043e00241e1823f079e018c1db802d069a099c12683db080600540e1800a801f0ff41fc800907860edc016836d00a21002005c21f062a00b41b08359069a0b4419b823f016a0404065820104da012c008817900750026200803704620f3c007804d00660f1c1ff80390016002401e805680730f6420180390145003e1ff800b07fe0a1c01983c7024a0a5c01b838107b20edc10e828f06c20d64213836902620a7c0c5800f0762018403280750101003e01983c707fe0a1c1db821d006e049414b828f06b20da414f818b00d201dc1b0842704620fe411b81cd078e0494098838107b20e7c0ce83550706025c007815102aa073c09a80f900d6020c201827704c2010a034c3c7024a0a5c10e8287051e0d641b4829f039a0d8421383fd00d2026a03bc125052e0a3c1ac8369053e0d84213813107020f6403d80a7039e01dc040c00f05ae0fe203bc133013901d609481d2806f0ffc01983c708020f3c03a83fd00ee00dc1db4075876e00cc1e38401052e0f3c092829d06da10dc1a8801f08060b6c004807480ef08941db4037852e049414e8371084e0f6401b81070772100c0f9812f063d01d6155807507ea0a242104075803a01e2019c3cf080200cc201800107020f641fc801505b60c541b08359084e0da403a80278762009c1db40758002000c00e809080ab000c1d840278002009c0968322806700cc0a082ae80a704b4022c2bf051d00ce01981df00a6100403a83cf080601541bb8437003f0f3c022801f000101d6097811e80ab01141ae4053806602540e5808b0802077c1e7840307fe0fe4142838107b20edc16d828f06ae) (ReplayFast.packedGroup 4 0xd641b4842307220044013802f00be004c1b5823d00760d641b48423072200a40158015000900ee111802d051d009601180670011008e01c8008804304ac05a80ff00420cf41b880228023006c00880428043109c0128154802b005402540118022008200dc01b00750086010811e807700ec08e40018026000200fc061003d00e61d5801307a900de1d080d08063020c02b402f80d6015a015c07100ad00a603f8056804f00c402b402180e6015a00fc2ab0051007615780288037050c0144011828a00a2006c25d0051001e0038000801300041e7400382c60032000c3ff000200a40018305001200740374003876e000c1fc823f043e000401580b50112006c232827904f607b42004003873e0ffc20083f9000200a40048011060a013415c8003078e0a5c092805b038a016401f80790359000e00482b9003e0474010810900060142010c305043e015c096809f076e041c0f5831106160da4162400380e2000a00fc001002b050401440118012000401481c300dd000600080110801000620080010546002415a8263011a00541e3813505320a140928021053e07341fc83b7044600dc0ce4015860a00240378029050a1004148801f046209bc13883f9002a009c1b68437051e071402c82150081009e14e829b025a073401c401f860a)) (q (ReplayFast.packedGroup 3 0x6e4001c00d004a002400983ab0742009400480130016001400183a907560eb411181bd008e01ec031806100ba025c0168053025e0072001c013075a00e409681d9044606f4083823d001e00f415082d30142026413c827b06e20db40f9842705a20ce41dc801903f603cc0014005800a003601a838c800b002c0028023004a013c07f8223016a0084024830b05ea015403680ca800b002c01180250012088c009839506f20dac002800d012e00c4017804301ce006c1c88125005a0a3c022831106b204cc0828032801b0674008802700bd001600980150752018c014802b000a003400f8036802b004c1b5823d0076) (ReplayFast.packedGroup 0 0x1000e0092000c0050002005c00140058012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261709 : (runProg 5 (evenMask 217) (s2261709,get4 s2261709 0) p2261709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h64 h90 h91 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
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
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2261709 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2567 u58 58),(R (R Z4138 u106 106) u126 126),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z701 u74 74) u94 94),(R u57 Z2925 57),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1195,Z3589,Z1195,Z1195⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3921 u106 106),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2660,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z772,(R (R Z3184 u58 58) u64 64),Z772,Z772⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3665,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2051,(R Z3952 u76 76),Z2051,Z2051⟩⟩,⟨⟨(R u71 Z328 71),Z2767,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z958 91),Z3324,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u91 Z1592 91),Z3801,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2239 44),(R Z4002 u96 96),(R u44 Z2239 44),(R u44 Z2239 44)⟩⟩,⟨⟨Z444,Z2841,Z444,Z444⟩,⟨(R Z1126 u94 94),Z3451,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1712,Z3864,Z1712,Z1712⟩,⟨Z2404,Z4095,Z2404,Z2404⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2618,(R Z4147 u114 114),(R u65 Z26 65)⟩,⟨(R u7 Z714 7),(R u57 Z3002 57),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1202,Z3614,Z1202,Z1202⟩,⟨(R u37 Z1911 37),(R Z3934 u124 124),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z164,Z2679,Z164,Z164⟩,⟨Z780,(R Z3234 u64 64),Z780,Z780⟩,⟨Z1510,Z3690,Z1510,Z1510⟩,⟨(R Z2142 u58 58),(R Z3956 u76 76),(R Z2142 u58 58),(R Z2142 u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z2773,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z995 u28 28),Z3353,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u91 Z1598 91),Z3826,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2291 37),(R Z4062 u124 124),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R Z519 u27 27),(R Z2883 u64 64),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u7 Z1137 7),Z3469,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1735,Z3874,Z1735,Z1735⟩,⟨(R Z2482 u108 108),(R Z4105 u106 106),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2646 u113 113) u123 123),(R (R Z4155 u114 114) u124 124),(R u1 Z39 1)⟩,⟨(R u71 Z733 71),(R u57 Z3106 57),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z3619,(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z3944 u76 76),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨Z287,Z2753,Z287,Z287⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R (R Z3263 u123 123) u125 125),(R (R (R Z859 u82 82) u89 89) u113 113),(R (R (R Z859 u82 82) u89 89) u113 113)⟩,⟨Z1555,Z3710,Z1555,Z1555⟩,⟨(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3971 u106 106),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z2220 u105 105) u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z362 71),Z2811,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1046 u5 5),Z3385,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3830,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2335,(R (R Z4073 u96 96) u114 114),Z2335,Z2335⟩⟩,⟨⟨Z599,Z2896,Z599,Z599⟩,⟨(R u7 Z1148 7),Z3505,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1787,Z3879,Z1787,Z1787⟩,⟨(R Z2486 u108 108),(R Z4126 u124 124),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2652,(R Z4162 u124 124),(R u7 (R u1 Z89 1) 7)⟩,⟨Z761,(R u57 Z3118 57),Z761,Z761⟩,⟨Z1471,Z3645,Z1471,Z1471⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z3948 u76 76),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R u7 Z305 7),Z2760,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z917,(R (R (R Z3316 u96 96) u124 124) u126 126),Z917,Z917⟩,⟨Z1563,Z3778,Z1563,Z1563⟩,⟨(R u44 Z2235 44),(R (R Z3993 u84 84) u114 114),(R u44 Z2235 44),(R u44 Z2235 44)⟩⟩,⟨⟨Z386,Z2832,Z386,Z386⟩,⟨Z1098,Z3401,Z1098,Z1098⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3859,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2348,(R Z4085 u106 106),Z2348,Z2348⟩⟩,⟨⟨Z675,(R u57 Z2919 57),Z675,Z675⟩,⟨Z1182,Z3515,Z1182,Z1182⟩,⟨Z1831,(R Z3895 u76 76),Z1831,Z1831⟩,⟨(R u57 Z2497 57),(R (R Z4134 u106 106) u114 114),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2594,(R Z4139 u106 106),(R u65 Z19 65)⟩,⟨(R (R Z703 u74 74) u94 94),(R (R u57 Z2929 57) u58 58),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1197,Z3610,Z1197,Z1197⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z3922 u106 106),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z155,Z2662,Z155,Z155⟩,⟨Z775,Z3211,Z775,Z775⟩,⟨Z1503,Z3666,Z1503,Z1503⟩,⟨Z2054,(R Z3953 u76 76),Z2054,Z2054⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2768,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z976,Z3328,Z976,Z976⟩,⟨Z1594,Z3820,Z1594,Z1594⟩,⟨(R u44 Z2242 44),(R Z4008 u106 106),(R u44 Z2242 44),(R u44 Z2242 44)⟩⟩,⟨⟨Z453,Z2859,Z453,Z453⟩,⟨(R (R Z1127 u82 82) u94 94),Z3452,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1729,Z3866,Z1729,Z1729⟩,⟨Z2414,(R Z4097 u124 124),Z2414,Z2414⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2641 u113 113) u123 123),(R Z4150 u124 124),(R u65 Z32 65)⟩,⟨(R u7 Z716 7),(R u57 Z3010 57),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1212,Z3615,Z1212,Z1212⟩,⟨(R u37 Z1913 37),(R Z3939 u76 76),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z180,(R (R (R Z2699 u84 84) u114 114) u124 124),Z180,Z180⟩,⟨Z788,(R (R Z3258 u123 123) u125 125),Z788,Z788⟩,⟨Z1515,Z3691,Z1515,Z1515⟩,⟨Z2170,(R (R Z3957 u76 76) u124 124),Z2170,Z2170⟩⟩,⟨⟨(R u7 Z340 7),Z2795,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z996 u28 28),Z3380,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1609,Z3827,Z1609,Z1609⟩,⟨(R u101 Z2317 101),(R Z4066 u96 96),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R u91 Z535 91),(R Z2884 u64 64),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u7 Z1139 7),Z3477,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1751,Z3875,Z1751,Z1751⟩,⟨(R Z2483 u108 108),(R Z4111 u124 124),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2648,(R Z4157 u114 114),(R u1 Z41 1)⟩,⟨(R u71 Z739 71),(R u57 Z3110 57),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z3620,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R (R Z3945 u76 76) u96 96),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨Z290,Z2754,Z290,Z290⟩,⟨Z868,Z3298,Z868,Z868⟩,⟨Z1556,Z3756,Z1556,Z1556⟩,⟨(R u44 Z2226 44),(R Z3977 u124 124),(R u44 Z2226 44),(R u44 Z2226 44)⟩⟩,⟨⟨(R u71 Z365 71),Z2815,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1051,Z3386,Z1051,Z1051⟩,⟨(R (R Z1631 u28 28) u64 64),Z3835,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2339,(R Z4074 u96 96),Z2339,Z2339⟩⟩,⟨⟨Z628,Z2906,Z628,Z628⟩,⟨(R u7 Z1149 7),Z3506,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1799,Z3880,Z1799,Z1799⟩,⟨(R Z2487 u108 108),(R Z4127 u124 124),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2654,(R (R Z4165 u124 124) u126 126),(R u7 (R u1 Z99 1) 7)⟩,⟨Z764,(R (R Z3179 u58 58) u64 64),Z764,Z764⟩,⟨Z1487,Z3651,Z1487,Z1487⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z3949 u76 76),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2762,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z921,Z3319,Z921,Z921⟩,⟨(R Z1579 u27 27),Z3780,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u44 Z2236 44),(R Z3994 u84 84),(R u44 Z2236 44),(R u44 Z2236 44)⟩⟩,⟨⟨(R u1 Z398 1),Z2833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1100,Z3427,Z1100,Z1100⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3860,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2359,(R Z4086 u106 106),Z2359,Z2359⟩⟩,⟨⟨Z678,(R u57 Z2920 57),Z678,Z678⟩,⟨Z1187,Z3519,Z1187,Z1187⟩,⟨Z1850,(R Z3896 u76 76),Z1850,Z1850⟩,⟨(R Z2562 u58 58),(R Z4135 u106 106),(R Z2562 u58 58),(R Z2562 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2615,(R Z4141 u114 114),(R u65 Z23 65)⟩,⟨(R (R Z704 u74 74) u94 94),(R u57 Z3000 57),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1199,Z3612,Z1199,Z1199⟩,⟨(R u37 Z1906 37),(R Z3927 u114 114),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z158,Z2665,Z158,Z158⟩,⟨Z777,(R Z3232 u64 64),Z777,Z777⟩,⟨Z1504,Z3670,Z1504,Z1504⟩,⟨(R u57 Z2074 57),(R (R Z3954 u76 76) u114 114),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z334,Z2770,Z334,Z334⟩,⟨Z982,Z3335,Z982,Z982⟩,⟨Z1595,Z3823,Z1595,Z1595⟩,⟨(R u44 Z2243 44),(R Z4014 u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z455,Z2863,Z455,Z455⟩,⟨(R (R Z1128 u82 82) u94 94),Z3454,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1732,Z3868,Z1732,Z1732⟩,⟨Z2432,(R Z4098 u124 124),Z2432,Z2432⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2642 u113 113) u123 123),(R Z4153 u114 114),(R u65 Z33 65)⟩,⟨(R u7 Z719 7),(R u57 Z3011 57),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1224,Z3616,Z1224,Z1224⟩,⟨(R u101 Z1937 101),(R (R Z3940 u76 76) u84 84),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z264,(R u37 Z2703 37),Z264,Z264⟩,⟨Z799,(R (R Z3259 u123 123) u125 125),Z799,Z799⟩,⟨Z1516,Z3696,Z1516,Z1516⟩,⟨(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3958 u76 76) u126 126),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z2217 u105 105) u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),Z2806,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1023,Z3382,Z1023,Z1023⟩,⟨Z1614,Z3828,Z1614,Z1614⟩,⟨Z2329,(R Z4068 u96 96),Z2329,Z2329⟩⟩,⟨⟨(R u44 Z564 44),(R Z2885 u64 64),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u7 Z1143 7),Z3500,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1762 u106 106) u114 114),Z3876,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R Z2484 u108 108),(R Z4114 u106 106),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2649,Z4158,(R u65 Z65 65)⟩,⟨(R u71 Z746 71),(R u57 Z3111 57),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3632,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z3946 u76 76),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨Z293,Z2755,Z293,Z293⟩,⟨Z877,(R (R (R Z3312 u96 96) u124 124) u126 126),Z877,Z877⟩,⟨Z1557,Z3757,Z1557,Z1557⟩,⟨(R u44 Z2227 44),(R (R Z3984 u84 84) u96 96),(R u44 Z2227 44),(R u44 Z2227 44)⟩⟩,⟨⟨(R u71 Z368 71),Z2817,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1054,Z3388,Z1054,Z1054⟩,⟨(R (R Z1632 u28 28) u64 64),Z3854,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2341,(R (R Z4076 u96 96) u124 124),Z2341,Z2341⟩⟩,⟨⟨Z631,Z2907,Z631,Z631⟩,⟨(R u71 Z1163 71),Z3509,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1817,Z3881,Z1817,Z1817⟩,⟨(R u57 Z2490 57),(R Z4132 u106 106),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2656,(R Z4166 u124 124),(R u7 (R u1 Z100 1) 7)⟩,⟨Z768,(R (R Z3180 u58 58) u64 64),Z768,Z768⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3661,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2011,(R Z3950 u76 76),Z2011,Z2011⟩⟩,⟨⟨(R u71 Z319 71),Z2764,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z924,Z3321,Z924,Z924⟩,⟨(R u91 Z1590 91),Z3783,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2237 44),(R Z3995 u84 84),(R u44 Z2237 44),(R u44 Z2237 44)⟩⟩,⟨⟨Z410,Z2834,Z410,Z410⟩,⟨Z1112,Z3433,Z1112,Z1112⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3861,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2370,Z4087,Z2370,Z2370⟩⟩,⟨⟨Z687,(R u57 Z2923 57),Z687,Z687⟩,⟨Z1191,Z3528,Z1191,Z1191⟩,⟨(R Z1865 u108 108),(R Z3899 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2563 u58 58),(R Z4136 u106 106),(R Z2563 u58 58),(R Z2563 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2616,(R Z4144 u124 124),(R u65 Z25 65)⟩,⟨(R u7 Z713 7),(R u57 Z3001 57),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1200,Z3613,Z1200,Z1200⟩,⟨(R u37 Z1909 37),(R Z3933 u124 124),(R u37 Z1909 37),(R u37 Z1909 37)⟩⟩,⟨⟨Z161,Z2666,Z161,Z161⟩,⟨Z778,(R Z3233 u64 64),Z778,Z778⟩,⟨Z1509,Z3689,Z1509,Z1509⟩,⟨(R u44 Z2128 44),(R Z3955 u76 76),(R u44 Z2128 44),(R u44 Z2128 44)⟩⟩,⟨⟨(R u7 Z337 7),Z2771,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z992 u28 28),Z3339,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u91 Z1597 91),Z3825,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2278 37),(R Z4056 u106 106),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z493,(R Z2881 u64 64),Z493,Z493⟩,⟨Z1129,Z3458,Z1129,Z1129⟩,⟨Z1734,Z3873,Z1734,Z1734⟩,⟨Z2435,Z4101,Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2644 u113 113) u123 123),(R Z4154 u114 114),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z722 7),(R (R (R Z3074 u28 28) u58 58) u64 64),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z1254 57),Z3617,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1957,(R Z3941 u76 76),Z1957,Z1957⟩⟩,⟨⟨(R Z269 u5 5),Z2722,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z833,(R (R Z3260 u123 123) u125 125),Z833,Z833⟩,⟨Z1553,Z3708,Z1553,Z1553⟩,⟨(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3959 u76 76),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R Z2219 u105 105) u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z342 7),Z2808,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1044 u5 5),Z3384,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3829,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2332,(R (R Z4070 u96 96) u106 106),Z2332,Z2332⟩⟩,⟨⟨(R Z567 u28 28),Z2887,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u7 Z1146 7),Z3501,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1763 u106 106) u114 114),Z3877,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2485,(R Z4115 u106 106),Z2485,Z2485⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z2651,(R Z4159 u124 124),(R (R Z87 u74 74) u82 82)⟩,⟨Z758,(R u57 Z3112 57),Z758,Z758⟩,⟨Z1447,Z3635,Z1447,Z1447⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z3947 u76 76),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨(R u7 Z304 7),Z2758,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z880,(R (R (R Z3313 u96 96) u124 124) u126 126),Z880,Z880⟩,⟨Z1562,Z3776,Z1562,Z1562⟩,⟨(R u44 Z2233 44),(R (R Z3990 u84 84) u106 106),(R u44 Z2233 44),(R u44 Z2233 44)⟩⟩,⟨⟨(R u71 Z370 71),Z2829,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1058,Z3390,Z1058,Z1058⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3858,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2346,(R Z4078 u96 96),Z2346,Z2346⟩⟩,⟨⟨Z635,Z2909,Z635,Z635⟩,⟨(R u71 Z1169 71),Z3510,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1818,Z3883,Z1818,Z1818⟩,⟨(R u57 Z2493 57),(R Z4133 u106 106),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2658,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z770,(R (R Z3181 u58 58) u64 64),Z770,Z770⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3663,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2033,(R (R Z3951 u76 76) u106 106),Z2033,Z2033⟩⟩,⟨⟨(R u71 Z327 71),Z2766,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z943 u27 27),Z3322,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u91 Z1591 91),Z3784,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2238 44),(R (R Z3996 u84 84) u124 124),(R u44 Z2238 44),(R u44 Z2238 44)⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z2837,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨(R (R Z1123 u82 82) u94 94),Z3439,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3862,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2382,Z4089,Z2382,Z2382⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R u57 Z2924 57),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1193,Z3534,Z1193,Z1193⟩,⟨(R Z1869 u108 108),(R Z3910 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2565 u58 58),(R (R Z4137 u106 106) u124 124),(R Z2565 u58 58),(R Z2565 u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2261709 ok2261709)
