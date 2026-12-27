import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2189393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12215091228) (lf 57349) (lf 57349)) (lf 1335331) (lf 141300197728433) (lf 13577312605488510992464)) (node (node (lf 95117487743109) (lf 13087752250) (lf 95117487743109) (lf 95117487743109)) (lf 129205167022243) (lf 7315529805) (lf 3162383)) (node (node (lf 10537312403) (lf 16107044943) (lf 10537312403) (lf 10537312403)) (lf 97318524526761) (lf 122060556427418) (lf 3342663)) (node (lf 88521223397517) (lf 103366643761306) (lf 7047258153) (lf 3391869))) (node (node (node (lf 873787397950718084) (lf 94569274638376) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 55531042021381) (lf 8892402629997261095088)) (node (node (lf 647215) (lf 13893107776) (lf 647215) (lf 647215)) (lf 95119232770189) (lf 778319) (lf 3195163)) (node (node (lf 118209782210711) (lf 16107880560) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827497320616) (lf 123160135155868) (lf 3424597)) (node (lf 4228112407) (lf 106115557187757) (lf 1630363545496281130) (lf 1491079))) (node (node (node (lf 188423) (lf 102266124582956) (lf 188423) (lf 188423)) (lf 100617059360931) (lf 12101532530700077023300) (lf 140754603065534)) (node (node (lf 3288604689) (lf 1753283) (lf 3288604689) (lf 3288604689)) (lf 4228243499) (lf 132506252353737) (lf 3309863)) (node (node (lf 119307817394327) (lf 17047617648) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168998) (lf 1585320401457348640) (lf 3424613)) (node (lf 53328528793625) (lf 106115691405487) (lf 68727060930605) (lf 15033491552))) (node (node (node (lf 92919001325701) (lf 12886392896) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 876611) (lf 3252619)) (node (node (lf 1812111379) (lf 123158724870216) (lf 1812111379) (lf 1812111379)) (lf 26941189365801) (lf 118761685827734) (lf 3211583)) (node (lf 120407194837147) (lf 12953526441) (lf 1603340847951945796) (lf 3408241)) (node (lf 123708011454623) (lf 1581121) (lf 1648379043718479918) (lf 105563317338136)))) (node (node (node (node (lf 286727) (lf 13087506460) (lf 286727) (lf 286727)) (lf 11208532131) (lf 9445602264933595480224) (lf 13577312604388730732592)) (node (node (lf 112711552868493) (lf 12482936890) (lf 112711552868493) (lf 112711552868493)) (lf 26941055131661) (lf 7315496973) (lf 3293455)) (node (node (lf 10537312389) (lf 2080847) (lf 10537312389) (lf 10537312389)) (lf 132503030849705) (lf 68725718605909) (lf 3162443)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 62129453998121) (lf 3506557))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 112163609419970) (lf 860217)) (node (node (lf 1433745) (lf 12885721152) (lf 1433745) (lf 1433745)) (lf 130303739076749) (lf 1827023) (lf 3522845)) (node (node (lf 7896026205551422750854) (lf 15436873824) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8855301943827363070096) (lf 53332690034719) (lf 3440987)) (node (lf 10805829783) (lf 103916399599773) (lf 130857723322538) (lf 12886007872))) (node (node (node (lf 1237127) (lf 109962706092076) (lf 1237127) (lf 1237127)) (lf 8486285992611741450374) (lf 119310502125765) (lf 141304358904033)) (node (node (lf 9731940489) (lf 1597540) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 8265082710607389065360) (lf 3309867)) (node (lf 7969714099905612644488) (lf 104465886920854) (lf 141302345490653) (lf 3228009)) (node (lf 35736342732817) (lf 106115691372703) (lf 59930162339885) (lf 1884295))) (node (node (node (lf 110511187435657) (lf 1491023) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 1679555) (lf 3350935)) (node (node (lf 10403094675) (lf 13422788680) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 123709622509721) (lf 3326271)) (node (lf 120409073901723) (lf 864792845495894168) (lf 131407277777063) (lf 3506545)) (node (lf 106113677893777) (lf 35738356228129) (lf 132507192090799) (lf 10201194520)))) (node (node (node (node (lf 1204357) (lf 10469670940) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 565315) (lf 132507191877809)) (node (node (lf 918828891648401540) (lf 15436562490) (lf 918828891648401540) (lf 918828891648401540)) (lf 90673421238059478307651620) (lf 15906480325) (lf 3227927)) (node (node (lf 1252017190627065862) (lf 819284) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 132503030833321) (lf 68725987057741) (lf 3293515)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 132506789404841) (lf 10201653272))) (node (node (node (lf 10000375941) (lf 14362673192) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 127008023060679) (lf 208915598770236)) (node (node (lf 1433759) (lf 17047224384) (lf 1433759) (lf 1433759)) (lf 8707709976289488486540) (lf 62128917192777) (lf 3359011)) (node (node (lf 18143619751945) (lf 1884260) (lf 18143619751945) (lf 18143619751945)) (lf 12684927125) (lf 140202833862815) (lf 3211615)) (node (lf 14966579355) (lf 12684992669) (lf 62129722712109) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 14362705964) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 8560262138234951729288) (lf 141304291786976)) (node (node (lf 10805715081) (lf 16107724912) (lf 10805715081) (lf 10805715081)) (lf 11745452199) (lf 186923151433748) (lf 3211569)) (node (lf 7969822190145161560200) (lf 4362543129) (lf 9445746397716005191888) (lf 3178861)) (node (lf 53330676293657) (lf 105015911309487) (lf 132507057873069) (lf 1106044))) (node (node (node (lf 7379454313395251101828) (lf 15033876576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 32438747488291) (lf 1925327) (lf 3547567)) (node (node (lf 15944596496403) (lf 1753167) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 123159866572952) (lf 3506497)) (node (lf 981886983952621714) (lf 1414164371881811994) (lf 1071984270166769830) (lf 3424633)) (node (lf 123705863905425) (lf 11806208975238779568160) (lf 140203773485287) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 15436316700) (lf 1335431) (lf 1335431)) (lf 24741763391493) (lf 1613893) (lf 132507057660081)) (node (node (lf 253959) (lf 12885450816) (lf 253959) (lf 253959)) (lf 97318390292645) (lf 8707854109071898083468) (lf 3408153)) (node (node (lf 118208171548823) (lf 2080852) (lf 118208171548823) (lf 118208171548823)) (lf 106114751733905) (lf 105181121531399715726917660) (lf 3244369)) (node (lf 2214846487) (lf 68723570745373) (lf 1925227) (lf 11275395112))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 100616656707747) (lf 57729796874309) (lf 141304358887647)) (node (node (lf 1187857) (lf 1695939) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 101553901350691461298487312) (lf 3178789)) (node (node (lf 10330428900450345582600) (lf 16108011632) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103366442385556) (lf 8265145767599913156766) (lf 3440993)) (node (lf 1318945) (lf 35738356244511) (lf 68727060930661) (lf 1106004))) (node (node (node (lf 79791760605864921497911300) (lf 131952938975276) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 89464347826477860678582280) (lf 745549) (lf 3162371)) (node (node (lf 14027071633) (lf 2080963) (lf 14027071633) (lf 14027071633)) (lf 16040452263) (lf 119311441649815) (lf 3359035)) (node (lf 50031738707987) (lf 12416639129) (lf 9445746397715736690848) (lf 3244399)) (node (lf 106113677910173) (lf 140200551866527) (lf 130307833036972) (lf 92369177608216))) (node (node (node (lf 24740957888517) (lf 1491068) (lf 24740957888517) (lf 24740957888517)) (lf 102816082665643) (lf 1053962173398220994) (lf 3178765)) (node (node (lf 46731190542357) (lf 819279) (lf 46731190542357) (lf 46731190542357)) (lf 62125695639569) (lf 1558297154291458074) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 105015911211163) (lf 7584161893) (lf 3539321)) (node (lf 8265006124671624773784) (lf 141300197744829) (lf 1974385) (lf 10201563160))))) (node (node (node (node (node (lf 155653) (lf 102265050841116) (lf 155653) (lf 155653)) (lf 2617548835) (lf 7121298999747529801888) (lf 13577312605488510992432)) (node (node (lf 112709673787525) (lf 109963645616186) (lf 112709673787525) (lf 112709673787525)) (lf 1053937981860438178) (lf 6241755205) (lf 3211535)) (node (node (lf 86321931657349) (lf 16107823216) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783085) (lf 1810525) (lf 3408201)) (node (lf 121506840682651) (lf 104466155389082) (lf 57731139051561) (lf 3416479))) (node (node (node (lf 1089541) (lf 12215189544) (lf 1089541) (lf 1089541)) (lf 11342749859) (lf 97926090784102505085681668) (lf 9445818464107209818288)) (node (node (lf 9961593105864873607174) (lf 12885590080) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125925) (lf 909391) (lf 3277083)) (node (node (lf 6715326495144419672198) (lf 1753212) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8855234388183685070992) (lf 121510666272924) (lf 3473749)) (node (lf 6375596055) (lf 106115557187741) (lf 16040960235) (lf 12482723847))) (node (node (node (lf 319495) (lf 105564659515436) (lf 319495) (lf 319495)) (lf 127005875298467) (lf 12101532526851584983048) (lf 140754602934462)) (node (node (lf 5436088337) (lf 15033172035) (lf 5436088337) (lf 5436088337)) (lf 7449468971) (lf 123709085524113) (lf 3326247)) (node (node (lf 88520954912905) (lf 2080892) (lf 88520954912905) (lf 88520954912905)) (lf 104465954168982) (lf 1585320401457250336) (lf 3457381)) (node (lf 18143888220177) (lf 106115691405471) (lf 62129722466349) (lf 819207))) (node (node (node (lf 110511187370117) (lf 1491011) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 876635) (lf 3285391)) (node (node (lf 1812127763) (lf 13422592072) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 999917878962077846) (lf 3244351)) (node (lf 102814874558611) (lf 12953526425) (lf 1603340847951945764) (lf 3441009)) (node (lf 88521223381137) (lf 35738356260921) (lf 1648378493627121710) (lf 10201096216)))) (node (node (node (node (lf 548883) (lf 109961632350236) (lf 548883) (lf 548883)) (lf 11476967587) (lf 9445602264933327044768) (lf 141303419363565)) (node (node (lf 95118293049477) (lf 14362820666) (lf 95118293049477) (lf 95118293049477)) (lf 59926403964965) (lf 14832771277) (lf 3326223)) (node (node (lf 702645114753925252) (lf 2080975) (lf 702645114753925252) (lf 702645114753925252)) (lf 132504104607919) (lf 53332555767885) (lf 3195211)) (node (lf 8117288054694580748428) (lf 68723839311931) (lf 7047028777) (lf 3539325))) (node (node (node (lf 4630814725) (lf 109962437656616) (lf 4630814725) (lf 4630814725)) (lf 11342749829) (lf 112163408068740) (lf 25233784888)) (node (node (lf 1695889) (lf 15436611648) (lf 1695889) (lf 1695889)) (lf 130304812884109) (lf 1958095) (lf 3178785)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 12416491669) (lf 1576312102422429726) (lf 3490139)) (node (lf 12819112095) (lf 12953559213) (lf 1941613) (lf 548871))) (node (node (node (lf 1368199) (lf 11543371820) (lf 1368199) (lf 1368199)) (lf 8486322024707362447494) (lf 128106595147913) (lf 141304358904001)) (node (node (lf 10805715085) (lf 1884227) (lf 10805715085) (lf 10805715085)) (lf 11879702695) (lf 8855378520966094717072) (lf 3326251)) (node (lf 7969822190145161576596) (lf 1515577) (lf 123710025179345) (lf 3309929)) (node (lf 53330676293661) (lf 140200686117047) (lf 68726792233005) (lf 16107044871))) (node (node (node (lf 110512261177481) (lf 1695926) (lf 110512261177481) (lf 110512261177481)) (lf 32438747504683) (lf 1794253) (lf 3416479)) (node (node (lf 10403111059) (lf 17047289928) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 119311441666201) (lf 3350935)) (node (lf 120409073868947) (lf 1531963) (lf 131407143297191) (lf 3252619)) (node (lf 123705863938193) (lf 35738356162593) (lf 140203907735783) (lf 13892780056)))) (node (node (node (node (lf 1335429) (lf 14362574876) (lf 1335429) (lf 1335429)) (lf 24741763391523) (lf 581699) (lf 141303419347177)) (node (node (lf 139271) (lf 131953878499386) (lf 139271) (lf 139271)) (lf 90673421238059478307651596) (lf 15906611405) (lf 3277079)) (node (node (lf 100615582834835) (lf 1884244) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766673) (lf 68725987057693) (lf 3342667)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 128108608430249) (lf 10469212167))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 25841275035683) (lf 7896134315035445444742) (lf 208915598639164)) (node (node (lf 1695903) (lf 13423370312) (lf 1695903) (lf 1695903)) (lf 8707709974640019669132) (lf 62128917192721) (lf 3391779)) (node (node (lf 10330428900450345598996) (lf 16107044964) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1548453) (lf 140202699612375) (lf 3277151)) (node (lf 12819095703) (lf 864795044787617948) (lf 68726792478821) (lf 1105999))) (node (node (node (lf 22541666230281) (lf 123156845821996) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128457) (lf 8560262142083443769480) (lf 141304291786944)) (node (node (lf 11879456905) (lf 1015875) (lf 11879456905) (lf 11879456905)) (lf 12819226795) (lf 186922681532436) (lf 3260721)) (node (lf 1269787) (lf 3825541145) (lf 8302034753247350751392) (lf 3195245)) (node (lf 87046200935750735069642768) (lf 105015911309471) (lf 132507057627309) (lf 2080775))) (node (node (node (lf 7379454317793297612932) (lf 1491044) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 58827831861283) (lf 1794243) (lf 3178761)) (node (node (lf 46730922074131) (lf 1753295) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446957) (lf 1794139) (lf 3522881)) (node (lf 1286173) (lf 11584834534455803985946) (lf 127558852591782) (lf 3449251)) (node (lf 123708011454617) (lf 11806208975238779502624) (lf 140203773452463) (lf 10201366552)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 55531042054213) (lf 141303419314353)) (node (node (lf 385031) (lf 13087801408) (lf 385031) (lf 385031)) (lf 97318390292621) (lf 1695823) (lf 3424537)) (node (node (lf 118209782161559) (lf 15034138720) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607913) (lf 123709890977949) (lf 3293521)) (node (lf 4228128799) (lf 11658900734477227884572) (lf 7449976939) (lf 11543085063))) (node (node (node (lf 7231862348606289805445) (lf 11275305000) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774371) (lf 44535120437257) (lf 141304358887615)) (node (node (lf 2214731785) (lf 688195) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 132506252353741) (lf 3227941)) (node (node (lf 88520954929301) (lf 1884284) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 1843297) (lf 3490145)) (node (lf 18144022470681) (lf 1432179870104141854) (lf 62129722662989) (lf 1753095))) (node (node (node (lf 84122371432581) (lf 11543740460) (lf 84122371432581) (lf 84122371432581)) (lf 89464347826477860678565896) (lf 876621) (lf 3187075)) (node (node (lf 14027202705) (lf 13422420040) (lf 14027202705) (lf 14027202705)) (lf 16040583343) (lf 122060287959238) (lf 3178813)) (node (lf 10404368998033204142098) (lf 106115288719529) (lf 9445746396616225063072) (lf 3285391)) (node (lf 123705863954589) (lf 140200551833775) (lf 131957301805228) (lf 94568200896536))) (node (node (node (lf 9887797112474236461060) (lf 2080950) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102815948431523) (lf 1679437) (lf 3195149)) (node (node (lf 46730922074117) (lf 1695844) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446929) (lf 14967087323) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 104466222637226) (lf 62129454227529) (lf 3187075)) (node (lf 8265006124671624773776) (lf 106115691389105) (lf 62129722695729) (lf 17046896664))))) (node (node (node (node (node (lf 548869) (lf 105563585773596) (lf 548869) (lf 548869)) (lf 2886000675) (lf 9445602264933595545776) (lf 13577312605488510795824)) (node (node (lf 95118293082253) (lf 12482895930) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064422562) (lf 5167947789) (lf 3244303)) (node (node (lf 10537345173) (lf 1015887) (lf 10537345173) (lf 10537345173)) (lf 132503030849709) (lf 53332555817045) (lf 3457353)) (node (lf 88521223348365) (lf 1548349) (lf 7584161865) (lf 3441021))) (node (node (node (lf 1409359877) (lf 102265856147496) (lf 1409359877) (lf 1409359877)) (lf 11611185315) (lf 97926681079912863791333380) (lf 9445818464106941382832)) (node (node (lf 1187975) (lf 14362869824) (lf 1187975) (lf 1187975)) (lf 130303739125901) (lf 1712335) (lf 3391773)) (node (node (lf 7895918115861830975622) (lf 2080982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8855301943827497320592) (lf 123160135041180) (lf 3490133)) (node (lf 6375858207) (lf 12685107373) (lf 15906726059) (lf 12483354682))) (node (node (node (lf 581639) (lf 11543273516) (lf 581639) (lf 581639)) (lf 127005875364007) (lf 12101532530700077023240) (lf 1153061708313116862)) (node (node (lf 5436219409) (lf 15033983072) (lf 5436219409) (lf 5436219409)) (lf 4228243495) (lf 132505178546321) (lf 3408169)) (node (lf 119309428072601) (lf 101167352037526) (lf 1585320401323032608) (lf 3506533)) (node (lf 35736342732825) (lf 140200686117051) (lf 68726792429645) (lf 1106020))) (node (node (node (lf 110512261111941) (lf 1597622) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 3318163)) (node (node (lf 1234000593027235859) (lf 15436677192) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737416622121) (lf 122060220711062) (lf 3277119)) (node (lf 120407060603027) (lf 12416524441) (lf 1603338648727093284) (lf 3457393)) (node (lf 106113677893785) (lf 35738356260913) (lf 132507192090855) (lf 13087473688)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469629980) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476983971) (lf 9445602263833815416992) (lf 141303419363561)) (node (node (lf 112711552835717) (lf 123157785346106) (lf 112711552835717) (lf 112711552835717)) (lf 59926672416805) (lf 15906513101) (lf 3490065)) (node (node (lf 1237015) (lf 1753172) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 68725987057749) (lf 3244363)) (node (lf 8117414157133615939732) (lf 33539064438813) (lf 13282160193960214593576) (lf 3383707))) (node (node (node (lf 10000343173) (lf 13892911144) (lf 10000343173) (lf 10000343173)) (lf 11611185285) (lf 1630279) (lf 68726792364093)) (node (node (lf 1302663) (lf 131954281152576) (lf 1302663) (lf 1302663)) (lf 6936768500368374268044) (lf 1712209) (lf 3211553)) (node (node (lf 18143619768341) (lf 15033401440) (lf 18143619768341) (lf 18143619768341)) (lf 1515685) (lf 140202833862875) (lf 3277149)) (node (lf 10671579287) (lf 12953559197) (lf 62129722712165) (lf 1597447))) (node (node (node (lf 1630343) (lf 13892943916) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 119310502109321) (lf 141304358772929)) (node (node (lf 11879456909) (lf 1884355) (lf 11879456909) (lf 11879456909)) (lf 12819243183) (lf 51132995510293) (lf 3522861)) (node (lf 7969822186296669536392) (lf 35737953443865) (lf 141302345490593) (lf 3359083)) (node (lf 35736342700049) (lf 140200686117039) (lf 110016382146554406048989228) (lf 16107233392))) (node (node (node (lf 110512261243017) (lf 1491028) (lf 110512261243017) (lf 110512261243017)) (lf 32438613270563) (lf 1925325) (lf 3449251)) (node (node (lf 84672462880915) (lf 688207) (lf 84672462880915) (lf 84672462880915)) (lf 26941055115281) (lf 123709622395033) (lf 3408193)) (node (lf 981871590655615122) (lf 34638710399019) (lf 130857454854342) (lf 3375481)) (node (lf 123708011454621) (lf 35738221944865) (lf 132507192058031) (lf 10201235480)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 55528088969251) (lf 1614019) (lf 132507057856721)) (node (node (lf 253969) (lf 12483264570) (lf 253969) (lf 253969)) (lf 90673421238057828838834188) (lf 14832738445) (lf 3293463)) (node (node (lf 118207768879251) (lf 16107044948) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 68725718556749) (lf 3178833)) (node (lf 1302559) (lf 68723839311917) (lf 132506789159081) (lf 10470088732))) (node (node (node (lf 11074183301) (lf 11275108392) (lf 11074183301) (lf 11074183301)) (lf 1324083581899038726) (lf 8486430125394151096454) (lf 1711436585126035516)) (node (node (lf 1695919) (lf 1695811) (lf 1695919) (lf 1695919)) (lf 8707709976289488437388) (lf 101553310987325458780586000) (lf 3424547)) (node (node (lf 10330428896601853558792) (lf 1015908) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548437) (lf 140202699612319) (lf 3318163)) (node (lf 14966579351) (lf 1564735) (lf 59930565189677) (lf 1695879))) (node (node (node (lf 40133852274697) (lf 11543543852) (lf 40133852274697) (lf 40133852274697)) (lf 89464347826477860678582308) (lf 8560262142083443753096) (lf 141304291655872)) (node (node (lf 14026940553) (lf 1597564) (lf 14026940553) (lf 14026940553)) (lf 16040452267) (lf 1531274456545656852) (lf 3309873)) (node (lf 32437673631771) (lf 12953526455) (lf 9445746397716005191840) (lf 3309933)) (node (lf 87046201075363972919820304) (lf 140200551866551) (lf 131957302051020) (lf 2080903))) (node (node (node (lf 1155085) (lf 1884342) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 1925315) (lf 3211529)) (node (node (lf 46731190509587) (lf 15033172047) (lf 46731190509587) (lf 46731190509587)) (lf 35737416572945) (lf 6376104027) (lf 3547567)) (node (lf 51131384569877) (lf 1414163272302936090) (lf 130857387475110) (lf 3473785)) (node (lf 123708011454609) (lf 11806208975238511067168) (lf 8855513644349823500462) (lf 15436283928)))) (node (node (node (node (lf 1597587) (lf 10469998620) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 46734143692805) (lf 9445818464107210014928)) (node (node (lf 385055) (lf 109964048269376) (lf 385055) (lf 385055)) (lf 130304007577771) (lf 663631) (lf 3490073)) (node (node (lf 100615985488019) (lf 1753188) (lf 100615985488019) (lf 100615985488019)) (lf 132503030800529) (lf 123709890863261) (lf 3342673)) (node (lf 2080595991) (lf 11658900736126696652828) (lf 7315742763) (lf 11543830572))) (node (node (node (lf 1105927) (lf 17047027752) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 57729259970569) (lf 140203773386943)) (node (node (lf 3288473609) (lf 1597524) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 123709085556881) (lf 3309861)) (node (node (lf 84122774184073) (lf 2080998) (lf 84122774184073) (lf 84122774184073)) (lf 105015642742935) (lf 53332555735073) (lf 3514795)) (node (lf 35736342749213) (lf 1432179320012783646) (lf 62129722662957) (lf 1753223))) (node (node (node (lf 92918464454789) (lf 17047060524) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402149) (lf 745551) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 13893173320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 3195197)) (node (lf 87421711769747) (lf 106115288719513) (lf 59930430971973) (lf 3309935)) (node (lf 106113677910169) (lf 140200551833759) (lf 1957999) (lf 12215058456))) (node (node (node (lf 9887797121270329483268) (lf 105565599039546) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129204227498147) (lf 5436448837) (lf 3244301)) (node (node (lf 86321931657363) (lf 1884239) (lf 86321931657363) (lf 86321931657363)) (lf 91882494582086001678942224) (lf 14832853147) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 104466222637210) (lf 62129454227497) (lf 3219847)) (node (lf 8265006124671624741008) (lf 141300197744817) (lf 62129722499121) (lf 92369446043676))))) (node (node (node (node (node (lf 155655) (lf 10469531676) (lf 155655) (lf 155655)) (lf 1306066984232058915) (lf 9445602264933595545760) (lf 13577312605488242360368)) (node (node (lf 112710479126669) (lf 13893058618) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 7315628109) (lf 3260687)) (node (node (lf 10268876933) (lf 1695868) (lf 10268876933) (lf 10268876933)) (lf 106114751783081) (lf 68725987057755) (lf 3490121)) (node (lf 121506572181645) (lf 35738222026797) (lf 7584161833) (lf 3473789))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 11611218085) (lf 112713432342661) (lf 9445818463007429755056)) (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 97318390243469) (lf 1695943) (lf 3490077)) (node (node (lf 7896026205551489900678) (lf 15033204832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8855301943827497287824) (lf 1826911) (lf 3391835)) (node (lf 10805829787) (lf 12685107357) (lf 16040943787) (lf 12885426183))) (node (node (node (lf 1122439) (lf 13087637548) (lf 1122439) (lf 1122439)) (lf 6715398561535624495238) (lf 12101532530700077006856) (lf 140203706269886)) (node (node (lf 82209907429036952849055752) (lf 819267) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 132506252353681) (lf 3522857)) (node (lf 6789122479188201341064) (lf 855785096552431766) (lf 123710025212113) (lf 3539301)) (node (lf 53328528777241) (lf 106115691372719) (lf 68726792429613) (lf 1884167))) (node (node (node (lf 92919001391241) (lf 13423263816) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 1695949) (lf 3326211)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 123709622509769) (lf 3309887)) (node (lf 120409073885339) (lf 106115288604825) (lf 13134568226422339960868) (lf 3482023)) (node (lf 123705863938201) (lf 35738356260897) (lf 140203907735787) (lf 109961363914776)))) (node (node (node (node (lf 1106053) (lf 13892812828) (lf 1106053) (lf 1106053)) (lf 93469629776035) (lf 1597507) (lf 141303419363505)) (node (node (lf 112711552966797) (lf 12483067962) (lf 112711552966797) (lf 112711552966797)) (lf 90671650296583557193433100) (lf 14832738501) (lf 3391763)) (node (node (lf 17044108140563) (lf 15033172052) (lf 17044108140563) (lf 17044108140563)) (lf 97318390276241) (lf 53332555767837) (lf 3260747)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 132506789404873) (lf 10200743943))) (node (node (node (lf 11074084997) (lf 11274977320) (lf 11074084997) (lf 11074084997)) (lf 774711505958748292) (lf 1468216364241534982) (lf 208915598770268)) (node (node (lf 1433735) (lf 12885917760) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 62128917192781) (lf 3326241)) (node (node (lf 18143619768329) (lf 17047486560) (lf 18143619768329) (lf 18143619768329)) (lf 1515669) (lf 140202833862871) (lf 3162463)) (node (lf 12819095707) (lf 106115557073053) (lf 68727060930667) (lf 1105987))) (node (node (node (lf 1122313) (lf 11543412780) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 8560226109437932765320) (lf 141303419248833)) (node (node (lf 14026940557) (lf 16107044931) (lf 14026940557) (lf 14026940557)) (lf 16040468655) (lf 186923151433796) (lf 3178801)) (node (lf 7969822190145161576584) (lf 4362543145) (lf 123709890896033) (lf 3457387)) (node (lf 53328528744465) (lf 140200686117023) (lf 110016824881924623630434348) (lf 1015815))) (node (node (node (lf 6198790635083801870468) (lf 1753270) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827831877675) (lf 1794255) (lf 3514795)) (node (node (lf 1220629) (lf 1695828) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 119311374549144) (lf 3440961)) (node (lf 981886983952629915) (lf 1414164371881812010) (lf 130857454854310) (lf 3408249)) (node (lf 106113677861009) (lf 11806208975238779568176) (lf 140203907735727) (lf 14362542104)))) (node (node (node (node (lf 1204359) (lf 10469802012) (lf 1204359) (lf 1204359)) (lf 55528357404707) (lf 1630403) (lf 132507057856689)) (node (node (lf 647185) (lf 17047175226) (lf 647185) (lf 647185)) (lf 90673421238059478307602444) (lf 15906480269) (lf 3375385)) (node (node (lf 100615985504407) (lf 1015892) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833297) (lf 68725718556701) (lf 3211601)) (node (lf 2214846491) (lf 68723839311901) (lf 131957033337000) (lf 11274616839))) (node (node (node (lf 13221666949) (lf 15436415016) (lf 13221666949) (lf 13221666949)) (lf 1324083581831888902) (lf 8486466157489704943750) (lf 1711436585126035516)) (node (node (lf 927837191354318982) (lf 1597519) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 101553901283135817486237712) (lf 3457315)) (node (node (lf 10330428900450345598984) (lf 2080868) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1351829) (lf 140202699579551) (lf 3408225)) (node (lf 14966841503) (lf 35738356244527) (lf 68726792478765) (lf 688135))) (node (node (node (lf 40134926082057) (lf 15436447788) (lf 40134926082057) (lf 40134926082057)) (lf 89464347826474012186542088) (lf 647245) (lf 141303352131776)) (node (node (lf 11879587985) (lf 2080835) (lf 11879587985) (lf 11879587985)) (lf 12819226791) (lf 122610110881943) (lf 3326257)) (node (lf 32437539397651) (lf 12416639145) (lf 9445746397716005126304) (lf 3211631)) (node (lf 88521357631641) (lf 140200551866543) (lf 131957302050988) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 16107618416) (lf 24740957921293) (lf 24740957921293)) (lf 96218878664867) (lf 1925339) (lf 3326217)) (node (node (lf 15944596496389) (lf 15034081376) (lf 15944596496389) (lf 15944596496389)) (lf 62126769446953) (lf 6376087579) (lf 3178821)) (node (lf 85837127537679366701088780) (lf 1414164371814563866) (lf 1908841) (lf 3506553)) (node (lf 8264866511433774596240) (lf 11806208974138999439392) (lf 9372026984762365821102) (lf 131951596797976)))) (node (node (node (node (lf 1597603) (lf 17046929436) (lf 1597603) (lf 1597603)) (lf 10773348923200854310916) (lf 55531042086981) (lf 9445818464107210014896)) (node (node (lf 647199) (lf 12885549120) (lf 647199) (lf 647199)) (lf 103915460059301) (lf 647239) (lf 3522841)) (node (node (lf 118209782145171) (lf 1884374) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607889) (lf 123160135155916) (lf 3391829)) (node (lf 4228112411) (lf 12953559227) (lf 7449960491) (lf 1490951))) (node (node (node (lf 73735) (lf 12215222316) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 57729796874249) (lf 140754603065566)) (node (node (lf 5435957257) (lf 1753155) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 132505178579089) (lf 3211559)) (node (node (lf 101715631349911) (lf 16107143280) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552431766) (lf 1585320401457348688) (lf 3391845)) (node (lf 35736342749209) (lf 106115691405495) (lf 68727060930637) (lf 15033171975))) (node (node (node (lf 110510650499205) (lf 12483739706) (lf 110510650499205) (lf 110510650499205)) (lf 6789194545579406164104) (lf 876623) (lf 3227907)) (node (node (lf 1204243) (lf 14362935368) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 122060287959190) (lf 3326269)) (node (lf 102815008792731) (lf 101717107875993) (lf 59930162274341) (lf 3342703)) (node (lf 123705863954585) (lf 9371810785588483047582) (lf 62129856929839) (lf 102264782405656))) (node (node (node (lf 86321394720901) (lf 12482797626) (lf 86321394720901) (lf 86321394720901)) (lf 129205167038635) (lf 6241787981) (lf 3326221)) (node (node (lf 10268876947) (lf 1884367) (lf 10268876947) (lf 10268876947)) (lf 91882494649641645491191824) (lf 14967070875) (lf 3227975)) (node (lf 88521223397525) (lf 855787295844155546) (lf 7047258185) (lf 3375485)) (node (lf 8265006124671490523280) (lf 141300197744801) (lf 62129454063665) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p2189393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2256fc48d01b92b7618b8305016d2b6e13d837a95b317a42d4497380d225ca56bc27d041d2b56090834295a7124c24a82b095a301240258348959f16044544acd94ba18ca565c11b09b92b2605b833f8092012c19f4a87910e2a1a563c06d02a12b161d48ac384fe0dea4abc9570c5d2b063288406957f122c24986229573034c01d497d87462ae44be4abd82da0df255dca2102912ae61e283a312ee0c2a3adc64b0bd6187a355c6ab01451b4e3ad86d28d571a043bd86aa956f17c43204ab5895a17743034ab38b0e20c2271c43109c52ac632d86f68d0f1d6c3434aaf8926147a556c4fd06f92aae233846f0a3d25ce2628972955302140c44aa78ba6188a215c41508552a961d0897d878a1022440c88112fa200a551c58f0bd61892291c1730a452a862f385d10c452a7e4e980b70606102254ec43109b52a6e08a84de939f0d0c1a08117139d2a660898146952f06cc05b4a9587920f1c05b4a93905225f43fe49a9863226a2548c3db07ba02da547c11b029d18a63148562951b15e42b147718ee21dcc3c286329517171c2e08932951311dc28f4525809e095a290c52508d61482543c7a5016d2a162d382829507088413d82ac950309ec1074a7f863a01ac1324a7d8bd6163c2b74a7b810a078c0c946598ef6196400646fb8ed61bea53cc7710ee61d8a0a1c5eb0ad901be068802d028601ba53bc5130c6529d61b083388e271c4c2324a738b0224da538c13702ae0fda4d5c34506860b5c4d54a0d8af216e4506862a94df08f41a04a6d94c627bc3194a6b871618c234fc5ab0b8e1a7a534c5c7126d19b6258862b0cda1dc2533c3ad067129963a1856288a301b42284a638a1a1342530c41b0ac1297e31a8a5d93de134252dc6311312182252cc2391321295e1898303016d254e4a980a2937b15843a1c9bd0e8529562dc86308d371dcc34d469f856a2172338c6710d3d294e179835113811a0e34180a294a30d441798a48949f12dc526c0a30e2a1dec3404a4b847e0d02524c1cb138327043154a3381f228ca523c4b10a8929162b289b109a5290e08f8344948315dc315470d8e1a11924bdc26906dd1c7e4bd871e8d8b26943624a3f883615ec2b34a3d83a204ca510c0eb144128ee2de85629473106c2694a378836135251ac11b068528ce0e38a3180ae04e2517c1e5032528b60478192945724f44fe887a945308e41a04a278432096a387c38707dd198e23286630e1d289604782b494470b441068284944306b40b84a1f80ae18ac50c8134943b18ac50dc13314331ddc34ec73d0d39055e0ab869a942f181c22085dd085a15d250ac4b10889284e08d834494230efc1be4a0f81460ef4343875b0dc928364ab86309417035c05b4a09822e02da503c1b907e10c2618480b69407281c501881a940f18ac2bc8816940718ac501880b0afe205a502c5eb047e15ba501c62b0aee207c40c8813140317ac4ffc4310ad90c2e18f830b016d1c2626280b6859f035c16780b68cb7196c384846493fb046c4e149fb886e164c21941ff86fa13fc32341f983f2029c0ff49f98b3615824fbc62b0afe24da4fac08513d927ce2c5862a93e318cc4b383f293df1e14390c7730e4127b635380b707a7057c1e9837c8d4f09e435349af86c226ba4f5c43109c91c2e385846493d30e941be46a787a20dea337c66f0d4d279e1c3889493cb24b41ca88528cd70fdc376866b0e3e134a4f1c52f09bd27861eb83d9016d277e297864293bb09ec1c049b3878226ca4edc1a7139b0df41c081ab1399276618080b693af0f541a149d5876a0d0a4e9c3cd079e02da4e8c3bf0685273e11e80b6939b0b4c05b49cb906e10c441849c9844e0c4413349c787ba0d0a4e2c5ef016d270e21884e0938305f41fb49bf8b8e18c22b5c56b0c8d26f63b38786937708e41a249b9879619024dbc021082a105c22849b5881a100c1e5865093670f0c05b49b18e861d9c39149af861a089c13349ad859a26ae0d580b692ab0f1c19f46a98ce21aa239fc9550e7d26a618380b6934f1d844d2c7830e7d1a561e2837c8ccb199434a466d8a8a19b439c49a382fa0fd24d0c4310ae51a863be86a09317262c38f496d92da13524cfc30d044e0d8412f496d92b61dba352c96d0d4922f645e8020933b1ee447780b68e831dcc3a0499b91021e9401049999222171c48b499786c60d944134995836205b24c9c0a308ca1a0c3be870a93230d041a281b30249263e4b383f68e771cf439d498d8a821e063c0898b8f061cda4c4c9650ec1261e28781cb0a8126161a683f493071dcc3b84981838a0fda4bfc23f0ae525f628e851b08f125ee3c1869892f3145c319497782be0df24bac5030c5d1c0604282b48d171c04334c0a30cd21a2a4b9c08501b91c96337872484170ad4158820b050925c60e8896a92df259c1f8496d8f061bb24b5c3f112d318cc4b3c6ed12cb1e0c3c04963898e155a4b0c3610809257e008801b045d05f63b881578ee61bba03cc17d02f201e40ab81550cc30034051865d0efa1a0a32fc00d0cc2197a4aec7670e851bce33886f292b71e0c38f4959801a119432f876b0e19255e3c089558f061dba4a9c6810ef61b3a4a8c3a906f20ac24a7c1eb03b602da4a6c58111ca08fc415494b8b2208fc13249498836133a23ac4750041251e498857912712516439857910ed) (q (ReplayFast.packedGroup 6 0x11f426a45198a321cb434385df0cc5285637d84249347161c17b89a30c551bd64c1862a8de307441a986f50d3a1a6c37887770e7227cc50a46f583a20d4c5188139169e18ac2c08253000610941db86f70df20fd437a87170de210bc25b873b0a852d3e3bc87770de61cec50acb4f0d021a1c38a8733096e10bc2a1439d96361a0405186830d161b6c37b86e707760e74212805714290e7658d8b290b5a085410d865d073a0dbc1b8859f01c6180c128813496af0b9c16282c904aa157c3014b5585ce181c30482c70abe09525a9c4b70e321c5c32f870b16a309cc1bb4b4f85ca2d361db83f496971274250854296930b9c3ba86b70ef21b1c02b84b104b22d1e163860680570144015825a8907134424184d2840b09b410282ff04a92d1620884d2968706fc1dc83f080072c6c34086870dee1a4c212800300a2044409a4b4185ca0edc1f74b3f85ea07341fa4b3d837e068c09940c7839e031a59dc25b04ae0bbc102839d06e92ce634086f709a2134c2418424966f1aac0ea40c780a60be425980c6966b084c12d4b339652159c20f870a965f20b45974b31845a0ce2597c015003e007439a4b2d87920c2a595c4b70a852ca62d68562964f14142684b258162029c1934809802a2022591c3b50bba1902590c40d080e0f2452b4b1f84622c76086834895e7228457949db802a276a58dc041007e04d258ac4b70cb61c52519c0f90a1e2c545194b198886159458bc9a50e052c5634c895b146d2c4e510818e9623086c2b14b0f86820d140d980e702492c360e881c510292c2e435801f002a00743b34b098e761da2583c0f90a1e1342582c2d704912c0e35b8afe96031414285871295ff17743014afd8b06106c2b24afb81f220724f6c01513d92be602981cf02712bde02b858904b52bd6028825680ef0bb403b8296945700545154af3803e007400a876495e304240c94aef895e264a573c58315cd2a4e0c9818f020205c2515c01d003e1cba50fc0570b1212c45188447099a1512387c2eb0e1d27b600f801d1335276e00f801d0e99202600f880892fb149c2a0468b893e1a2c022494d843628ea46cc0a7064523564938581106523461d480850559233617485af132523261d487008cc317c42d4440f881e1c9c33048c5877e0e841ae840314ae045c1a148c18baa0ad245ec3150c9e102245ccac3003922de1ea8382916701a426280dc854b0a94151803a913724f4121873c908f0f541bd430387420c0c189884690cb20d42dc8838908f26cc05b815f06fd05ae0b58472905323bc13d827f002a202600e877c8fcb09e413d8479016d1ec61d48aac8f5b192c4be479d875227b23cac58b143d1e362758a2a8f0702b44ed40218f9a00823bdc7c10ef51dce3e887728ed71e443b547678f421d9a3b2c7a90ec91df63dc88bc8ea71ef43a9474f8f921d3a3a6c7950e991d263e287488e7b1f5439e47358f321cd2397c79d0e5d1cae3d8872a8e53129c4a647278f661c9a375c03d0dd5105e0268416881f1ebc2074437894e10da219c4a7086510d6253843488f31ed43944045893e104c022401f803e11e200ac01508f1007600e847880432344010477b918a00823b9c8d500411dae3f280208ecf21940104765913600823a9c8c100411d3e46680208e9b202401047499192008239ec8d900411cd641480208e5f211c010472b91660082394c8b900411c9e45b80208dd71eb4010447388e6008220bc4170041103e207802088d311a40104415882a0082006c6eb00191ba637586e88dbf1bac36f46d78dd61b5a365c6eb0d951b0e37586c28d5f1bac357467f8dd619fa33bc6eb0ced119639a846481471cd4051471b8e6a1c6a388c76b0e911aee3b586ba8d231dac34846ff8ed61bfa385c77d0e1519763be865c8e0f1df43a946f98efa1be236ec77d0db919ee3be867a8d031dec34046f58ef61cba363c6f50d8d1b3637a86cc8d1b1dcc346468f8f061a3a342c7830d0903963c180e48d631cf435840c78e7a031a382c73d0e0d1ace3b386b28d131d9c34446b78ece1d9235ac7670e0916863c685a0840f1e3410345a18e9a1682359c74f0b4113e639484f88d631cac27c468f8e4e13e2232c71108c9081e35882068d1b1ad410346898d6e081a342c6b3040d039634780e4818f1a3406340a38d12028a340c6810145199e34280a2801b199c0064079871a01e24e7c35f139d19b62c2866c94a30e4c52849f5875227d250fc353143d276e05989da94ff165453f49fb905a2a4a440c8871101253620b89fa8bc3128c2f045e38afe253211bc043046d08d60218234896f127425b442588221092295c4a30bc510be250852a884710442114059807e0162022c045085d12d624e84b48973127425c411180820442265c3d50c8d0b3e25582ce80e3011c03844a5894a132a264c4a50991049602481248253012409441238092048a093c049024d092e025824a8493012c12445f5895617d2123c04b048d10a620a84288bef12ac2fb4539895214e221bc417086d10ce20b8432886b105c21a4073808e01ca542c2d5150901be023806e956b191455a855695db0f2c325840a95d71934297855488a310c422846878d0e028a32ec65d00192ba602e825e95cf106c2214ae58b02161c4994ae384fa0aba36cc78d0db126b606b89ac95c3047c1a1456b8ad6) (ReplayFast.packedGroup 6 0x269458f88af07560e7442d4b1f86a618ac3bc83850d8e1bcc48288d30f9e0bdc5a08b87138220740e683b10cce21e442d815901e603ec0988b1d8cbe13e612d820304b101f648b889500fa24fc27c86f1915e192c4a144f98ff213e437880ef01f220740c681530326065449f83530c561de4379876d0db21f4448383b90b761c3c16f885b05bb021416e80b68ebb107c20d84cd16b90b763e8890706ee250c43c893b04d22a442f7824505b91bc604a893f06a618ac3bb873b0ede256c3bc86710eda1b6448288d30f9e250c324864b125a22bc0e08b2716e628f459e8b9d146204e40ce85410a86014423f8b528b770ee40df83f489f31fe41a9862b0ede16ec27c80ef01f203cc07d881d031a064c49a881d127e26943e88907120a234c3e7894310f2192c45782eb05ea0b9442d86810cce021404587510cbe2a4410a85c30ac61b6e2b282730cfb107c2e744f9927e16c427c89348b7724d449f87f90b7616c407787f901f220740c6819301f603cc1a9862b0ede1de436386f30cf91afe0e88b4c8cfb0d4c48288d30f9e250c43c864b115e07441fb83f5070e0ed41db836d10b6022c2e1865f0cba199c35f8053046e09622e1c201042a1a143b9823101d60d222ddc93f09f216c64968649128513e61a9862b0ede256c3bc867115f2125a257c8e90b1e27fa24bcb27127e24143e7848309a6250c21086f10c9622ba03ec7f900fa216c1a9862b0ede26941cec94d126905de2ef860282b30d4c31587790d9a0e1c1778b87138207343798b4116b21a0433c81770ede26943ba86b701461d740ac86f70cd21c3c1da8b7d12b61b1c1ce87131726134c10c842500ae1e5422dcb1f04b10e762e18b4e82ef0bbc22d85b104de0a44149821900f5056617785bd0436180c594852a80fb1fe41a9891702b222bc03e8943120e1f440ca8a570c9a194c49681c1143a03bc07c881d171a064a03ec943126a22bc1a9862b0eee1cec3b789a50ef21b1c3b686d9112a241446987cf0c9a24b403e82e705f21a0433386830db605dc07780f901e603ec40e865f031a08540a981550ac614142fe8b3b026215120bbc3530c561dd435b87770e0a1dbc4d2895b0ef219c43b686d9164e05540bb821d08b62c1c1ce84d280fb193449683530c561dbc4ad89830fa2241c03e84af09e614145938b8b160e03bc40e818d0326054c04284f913a6149c32385f1127505de3b7895b0e16107c28584ce82ab2ca459985bb0e150276071837480fb11ec23582870bf20d4c31587750d6e1dbc4d2895b0ef21aa444a890511a61f3c29d8651163a05dc25785ab092e027404a819503822e6c5ce821d042a197c33e807d1526055440e4b1d964e2c1c0778a2d103905de2fc83530c561de435487d1120e14ec32884af032a070452b8b1d04222e5415a881d00ea055607c850f02aa05da58ec3530c561de43638b1c973b03cc0878a1c97372ca43018b3317331d5c2954b95920e1f440ca8a5704220ad45c6c08513a6100c5a3c35510f112be1a9862b0ef21b1c2578b1d84aa08c443c8af786aa0f2c1a044af86a618ac3ba86b70ede256c48288d30f9e087410a8b950c1212cc1a9862b0eea1adc3b7895b120a234c3e786030c1212bc5b380f309a214f450e865390f2043428cc35508c70f2c1a14159926a1fe444a891706a60bdc5c3881d0bf20f8432b853b0ca62d6431587750d6e1dbc4d2895b0ef21b1c379890511a61f3c5c681590b32118c5948b8b0a32023c2988a9282b317e41f086570a7622543fc8b5905ee0d4c31587750d6e1dbc4d287790d8e1bcc48288d30f9e056457b825504b6014c5c98b4682b31f3c46989050ff20d4c31587790de61b1c3b7895b134a1dd435b889516b217e41f086570ca60bdc5c38b8d103a14ec3e889070422087410a8b9902b2157c26980ef01e60ce40c9818d0cbe0da40428a2115220d24118825900a604c45a6866682b32d6417b83530c561dd435b87790ce21b1c379876d0db2241446987cf0c0618240ac825904622e4459f81cd076a04dc58e887882b3116402b8053096a1c6438a865f0d0205641db82c306ed2e662fc83e10cae14ec32983530c561dd435b876f12b61de436386f3120a234c3e78519172f14bc4914b8d8a760bdc279852d171a146610e82150a322e562dd85ad0abe1c4c00680f309a5146617b86030bba191c1da8b3f07ea146407981310cbe096416386669727118c22c82f706a62bdc12a825b00a2014c5c88607096a1c6438a8681076e08cc1fa8b650cbe04bc0ac80e497230b1c051875d0a552e3e52684b4971b2ca457b825504b6014c5a3cb8d0b761c2c38b8683096a2d1a5c6c60316660b1c34145198c061824396851909a12e2e483801f002a00743b94b8787122e1a5c4c1d107e120264778808970f07144e04b8585da096a5c1c4bb0aad070e02981c302712e06481801f002a00740104aeb89ce2baa5bfc52d0aad2df62c3835305ee2dee0e889c096f30bbc17b884296ef08542b14b75820204244cd4b738382068450e4b7180a6073409c4b6f8712072c1f84b6d844a289400f4b6b871229225b4c10102121daa5b3c65d0cbe1a0c2ef870c96cb096c09883f496c7015c12b4b61808200fc09b429784360a5a5afc5290a812d7625b854496b71274251860696b30d4c1dc81bf13452d3e304872d88fe))) (q (ReplayFast.packedGroup 6 0x19444e98b3b17230d5443645198a3224425b3c05708851466451851916ab243c32689188b3f100c56a8a568a3316e445188ed11761edc2fc83530a76194431587790ede1dd433889650d6e2be431785110a0e167c28c81c10a7a264c17386088b3f0d4c315876f134a2ddc3bc867115f21dd435b86c70eda1b6445188ed11761edc594821d0ac214640e0853d0c0218245aa859f16ce094405181350dce038c558c3bb06ed14661a98a1d021a14644364a1f86a618ac3b7896515622834319850d143d2e1e1d683ab0ffd2ce60288b4516712cb640a810102121dea558c385071e0e445588b87165a16e450f4b2d86a618ac3b78965134a18bc2668b8d0ac22cb25c6c5611151287e50f88a8970f0e441a9862b0ede256c5c3862d09a12e1e5be83530c561dbc4b28b590eea1adc3178ab50a121acc3788b2c8d670d4c315876f12ca18bc28487750d6e2ad44ad8b4516b21d743594b7d86a618ac3b7896516b2227c45485b90eba18bc28486f095630d4c315876f12ca2d642fc853b0a1a194432b862f0b7216bc47d87c5102e215455880ef032602144e98b3b16b70d544394b3b94ce0a9c2014ab18eee1cec5a4876f12b61de43388af91562070459d4b598a2a2d4e2df862e969f0be40618608969b21ec3268870929b0d4c31587750d6e2ad43bc867116361db436c8603129a167c0cd819706ed2cee3bb873b16921dbc4ad8b1f0ef219c458d84d5164e2cea5a4c49d094214fa59dc7790d8e264c32d82e716921bdc5994b1f8822133a558cb45164e2ac458f4aeb90de21ec4388aeb10cd1ace1a9862b0ef219c409c805114621dbc4ad86b31673196c59d46b386a618ac3bc86710272014c50e8a3116c21dd435b876d0db22ce413986b30bbe2d343408715096a1824128824f040d2d360d0819d06ed2ce61a9862b0ef219c409c805300a228745188b610eea1adc3b7895b021e0b9c59c8b9d0cb22cee37b8b35884a134a599c02b08492cb6317850d143f249c32689368de30d4c315876f134a2ddc4ad87790ce22c6c5a28a1f05ce0be459b81990de204d258fca3102721354028842495f71c5425a475d86a618ac3ba86b70ede25942dc862f0a1a142428a875d156b127425186008ebb0d4c315876f134a1d74513c4cd0ac11d761a9862b0ede26945bb87790ce22d844ad8b450eb9287e1a9862b0eea1adc3bc86710ede182430180c3129a06640cb8795026a12d4028871901ca197a4a6c1d5166e1ab42ef870a8ebb0d4c31587750d6e1dbc4d287790ce228c450e813900a2014c08786f184a2158a087c6090c0612d438c87170e2a197c385810f0bbe1a0235fc5b912211aee10186b987160d4c506891084070e2c17b83530c5628345ac89c10ef21dbc3ba81cd0de61b1c338895b12ca1adc5a086310c6617042df85af0a122d6c32980fb0262096412d80430406199c35d821e8ca72c6c5a2899285bb212c3cd88451325056647c88c70f86264a063c83b00fb06ec03e80c705ba05622e1c701152916ee1aa840d165a101a16ec8af05ba250a2d8c051144d0b763e88907124621e41e5835505ba166e56a830a895f1ae410f4159927e22bc3fc891702b2250a244c3cb0911056643c83cb05ba0b7c0ac448986aa101a16ec3550815056643c83cb12460d4c31587750d6e0564496852f1569056643c83530c561dbc4ad8b07103a0d541d68406818f1fe41a989170c561de4379876d0db201f43e88895120e031c0ac80ef01f220742448195077206fc2dd870f07e20b7c42d8385031a064c0a982dc891312244a144a588b604da244c7f901f603cc2fc83530c561de43bb873b0ede269437987d1120e241446987cf124621e449d85eb06da24b40e8848905ea0b9434086670e2a197c49a82150eba1592244c3f5076a1902147c52f0aad056648b807d018e1fe41a981590c55084e109826d05220a3c244807a873b14c429680b7010a2a4a0acc7790ce20d4c3e889071286248c43c893b0bd6056451881d1125a0db62978963152219120acc9430bd612bc49140c78ff20d4c3158779112a1b1c379890511a61f3c49f8b5905ee2e1c40e80c7070a0ec45a083f710b60734333815901e603ec0988b350cbd031e3fc889506a624fc17b8b87103a0e7407780f301f606340c9893506a618ac43c8923128601d449f82f7170e20743b789a50fa2241c4a6885b011e02140458a91018e24b429785570aaa139c25240c785ee2d643bc86f30eee1dbc1a9890511a61f3c06381d116fa1afc4d1836d0cce170c32f439d8ff222541ce893e82b3241446987cf02b221e224bc051043a096a1cec94306a618ac3bc867116e20bdc5ac87750d6e1b1c48287cf12460e74496852f0aae155425684e70c0e1824474859b00ae2e4412c439d8f9e234c482887906a618ac3bc815910b61dbc4ad84d3083224ec241867116e20bdc5c3881d16b21ddc39d8705134a1bcc0e88a1f0d7e2c9c51e89a302721a1c341800302aa04341da804f0d2608441a481110486037c3b98109011600ea03ec07d0377160449a407d8ff20d4c48b88950c561de4379807d070a0e740dd8b43115d06ee1d6881d01f206ec50e865312850e761ce893f0de20e7449f83530c560e1458f82eb10b60ec457d893f0ede256c3bc867106a62dc42d8849712692c7e4e081d10b610e761a9862b0ede) (q (ReplayFast.packedGroup 6 0x18b410183530c561ddc382876f12b61de433886f30eda1b645cd8b4116860a3c02183b1101a1e4c0018652851f1454284850d0a2e18b436c884b0f360b74001c6870b3a16cc351800301e6056c1ba404386a618ac3b686d90ede256c31687790de62e6c5a08b4309de1454284851704061ddc38289a50ce21b1c2ef828f01de1334021849d093e126c3d98901101a11041b9819311b60a9c2608aa311f9010e0ac87cb0086194e3c988071325010e0c68153008622d43d7856504220dce0c9808506720da454886430c8217bc1ce404393261c4c01f804300122d84365825904ea0fac1b9428f86a618ac3b7895b0ef219c4329890102b20d4c315828f0edd25f62f5836c851f256c269841b11b6130414788f08bbf145428685170c5a1b6422f859d0b66000c0778817031a054c1ba40038db2000a277c5150a12143447a8b9f0b66249a101c203088b16e4454410f86a618ac3b78965134a031c03a86310c5e0e141c5838f072214344218805114e2e3408788ad11620c163d488a106a618ac3bb8705088a0c1425684c1113a015c223841b11510c162ab8aa1060a0e72222c3530c561ddc38285df0aae155425684c109de227402b8795088a10b6086842d09c9177e296853115e6023c549410f86a618ac3b789a512ca18c41c5862f171a14341c88b7c80eb01d43ef8889018e043c2ef897d1125177e2ef8ad98b72223a4bec64b112d177e1a9862b0ede2594317850d111a193444b410f80ea1f7c44483530c561dbc4b287790de6031c43e810f12fa0e143198ad90bbe224a56cc38505ee17041fb8841038a0ec4401497d821e01d43ef8889018e25f456c888e96b307441fb4ad986a618ac3b789650b72224c2ef863292fb043c2d5807510fa1f7c44483530c561dbc0638397072a18b44018841111e16e42d985c511262d540778193031a02144be836906720a8411283bb0802057456c8a8692fb03bc0c9808f031a054c042888901f603cc43e83530c561ddc39d876f13f208041dd840102ba2a1c2f48897110e1e943248a91111a191c0e8897c93f3221443f87a3110e1e94006871309e627b43478527112e179c5488646821f01d406388890fbe0d4c315876f021e224c4b2862f0bbf14344468649112d10065ba899b0116064a1fcc58f052d0eee4438b7503260634045808f133605944f64297848615ba087c5f90cae1f7c1a9862b0ede25943178b590a121f7c43e853b110a21fc3d1888f06a618ac3ba86b705ee180c3b789a50ef21b1c24b8b77021e03cc266800d13f21c4a087c3530c561dbc4d28b770ef21b1c17b84970eea1adc301860912b619c45b88a39021e12d450e87170e3a06fc38585df0cd101d606383bb0fda2e8c5d48baf0fee2da451b8baf0fee18ac3ee834b0c621e2c3668bb708020fe41d587db05de296c2568baf0fee0bbc3f587910fea0d0c1a087fb0fde090c08f8121048a19343b580b70fe212c43f3805f01ba01d414b87f2976f18c43c287410e4218ac1a587fb0c9a1fc453180ef06722ed610885630fe52da61c28ba90c561f741a5838f0fb60e443eb87910fd62e945b487fb07960d0412187f48b87170c2014bb3934a2ec6210821d0ac92ea65d487f7175f192c3fd4bad8b661fca5d4ca370ede2594317850d0fe219343fd4ba38fc20d3c31587e107161dbc4b286330a1a1fc45d187f70c921fea5d1c7e107161dbc4b28631146f16e43f94655822204da28cc05305f213e21ddc0c70a320eec48a86550c96246232ac3530c561dbc4b287790de623b445d87b711460e2c5a08b43173618c43198669090e19543898507121e192448c465591460e2c315876f12ca18c42d9891087770d4c315876f12ca0eec51b86550c6528de51b862d17522e8a2e6c5cd175711943aa4ba981de0e441c783850f9a192c5d3c87b0faa242c40f885d174b2cec0c947cd81de1f34481881b10b2064c59d887697470d4c5c9c62b0ede2d564ad84d095f324cc3258936946f0d4c315876f12ca18bc32ac50d0caa193c32689408cab24ac325892e87770d4c315876f12ca2d5445683bb174618ca1ddc8ad070a0e3c1c88843100a2e9431688a90b6617145c985ab0f5222843d38899113e22b41a9862b0eee1cec3b7895b0ef21b1c29d86550e6203bc0c9818d010a022c0478153146e02dc15b83bb00a6073c2a280c504b6157c26743bb8e6203ec07983530c561ddc39d87790ce21b1c3b683bb038215042a281a30a5204dc38580570e2e12da51bc16102ba2bcc3b285e704fa16a21ddc6d90d06028c32e86d50dce08541dd820506ed1cc61a9862b0eee1cec3b7895b0ef219c45938af9146e1c2c38b8731096e151429f81c1085d2e9645683530c561dbc4b2862f174714345c9c8a70c9222c25c6c4cd17192d563b789650ef21bcc1a9838b168218c4319850d090e14245aa8b4317262e6c5cf87cb0c922e863e988d713251f2e3e588cf13252e7e3df88c313252e6e17a8b95839a0fda5c9c8f5120219244844b558b661aea50fc81b07622162345c8150762214a001c35316e22c6c1b784d307721a04001868b0e2a015c25c84448d7724cc4938649126d14661a980c70d76287c28c862b0ede259435f86308a33228c1c2838f0722204428c80ef0326213c40880ef17262d5259dc08506aa2a5459d4b93810a1ee447785f90a76) (ReplayFast.packedGroup 6 0x1fdc0d1876f12ca11843eb83ad0b761f720d1c7eb0f2218ac1a587dd0ff61fbc1e5859b15d9066651b87eb0f2218c43c287210e82260c315834b0fea1f743fd87ef09120f2c56a8341075a102c1a18243048a1f5c08f876b016e145c06680d314be133c0778419176a00ea0cbc7eb0f220e141c787db021e1f720adc19903461502015c7ed0fc20e2c1a7862b0ede259431985150a12143431887790d8e1bcc3b686d900561fdc5d6834f01261fa43f187f1069e2d043c7899301720bd41fb83ef01760ed412c87fb04621f743f5879106921fbc1b681211389024e1dc819707e100ae3f0834f071628343f9400380ea031c001809302b6245401583530c561dbc4b281d5070a0eb431985131021075648a87b911de16ec436415b8d7e23bc3dc83530c561dbc4b28631070a0e3c427886d021f0d545904093800601d406388a30d720d4c451838b122a18ac3bc86f316862e6c5a0876f12ca18c431980931221027608481010ef9024e3db88ed090e22ec2d989930a0e00ae48787b911de2464486886d12fa244a001c353018e01d4315876f12ca000c087802b08c2056c04e80ef012618cc1c78424812703ec07983530c561dbc4b2846107c2256c3bc86710d8e1b343b686d90c5a14342848515040616dc0ea88f90125075640383ad0409024e1a9870d03aa024c02982ed1639075638586ad06a6075424d8212840b21cc2448936818323e42e6409d86a618ac3b7895b09a2056c1a9862b0ede2594230810f07c218b428685090a2a080c2db88f906a618ac3b7895b168a1de43388b1b0d8e1db436c870d06e60814060805309f2096c09a828b0432027432f4203970e09c20adc3530c561dbc4b28461021e16ac3bb870512b61db42e38b87040603bc10f815b0f990c1616382bf04a9056e5c38ba7099e056c43a841b10ce20fc2f5858f062a187a10fc0ef0b8e2e1c2e285b30db218b42868509099a087c480880d109623d40c688bd02a60ed41b8421f970e03bc182821e83ab02640ea8b6088c30e444bc420386a618ac3b7895b09a2043c2e3850d170e080a015c5b90b8211840154425970e1092230c0f9170e03bc212cba7091221ca10fc70b0dfa2e1c5d3804509122d9c575402b86a618ac3b7895b09a20d4c315876f12b62d142df85c10b7216bc1f087790ce21b1c28b850d0a1223e423282050d7a014c17c802a840b134c5a2870b0d5a0d4c1b9820500a207540cc8134840b2d14385865b06e61ab437b81d5040a1092087c3530c561dbc4b289a50c6218bc1c2838f0a1a043c230820304e100ae27c825b043e00ac269420386a618ac3b7895b1472080a230c4cd0ac209c60ad8872840b0d4c3ca81991461080e575815b86aa1224206885d062a2502087c3530c561dbc4b2862f0a2a14243188391071e0e141f087750d6e26943bc86c7156a043c10180ef01e603ec26685610f860c14389800d0a321dd435b8ab50e26003433186a30eda1b64102899302b60b9c138860305920dda182c8b50f5e21144038ba510c50816077830484070d4c31587750d6e2ad43b789650c5e1454284850d0c620e444ad87790ce22d14359870b0cb61bc45a786ad0dee07540cc8795026a014459a410f86a618ac3ba86b7156a1dbc4b2862f0a1218c41c8838f070a0f843bc86c70eda1184087820301de03cc07d87c302ee081402982f909f2096c32c84ae840b0f84102830590aa205c0ca8193010a23ec3e28a9f174d05de1738176840b118436c868301461a8432e86e702b609cc558420388c20d4c31587750d6e2ad43b789650c5e1454284850d0c620e441c283e10ef219c458d86b3169e253416f82e7081a2cdc1aa81990f2a2baa087c3530c561dd435b8ab50ede259431785150a1214343188391134a1d7451386f080070d4c315876f12ca256c0638075021e080c0018633070a0e2c1c78391115a201442188a90b66171410284f309a203bc0c9818d011e054c579868f0a4e22c4147c5e70c7d08163d3889f06a618ac3b7895b163e1de433886c70eda1c34348828f040a0254029830501e603ec32f84f901821952182c05309aa04e42af80c104b508161a9862b0ede256c58f889f0e261b5c38688430f4e1de4363876d0db20bfc24b830501de03cc0c9818d0cbe022c0a98201042a081410383770eca08c41da80eb06922182182c8ad113e0d4c315876f12b62c7c4588731060a229a147c95b163e2d5407980fb0cbe08541198271040d000e063810f06a618ac3b7895b0ef219c436386cd0eda1b6431685170a1a142428a80030b8e16dc147889f11321e9c389849b0426014c17684f904b60a2c10c800d01e60dd4071813489371c3424d80f301f6197c1368375033e0dba24dc3730336065e0cb837084271c4c357867f0e1a19a40ea82e106e603cc07d82130cbd0dce1a9813914622ce2147c3530c561de43798b9b16822d0c0ac4043820204243934003818e043c00188b10a2e18b410183530c561ddc382876f12b61de433886f30eda2e6c5a08b43051e010c1d8881e80870d4c315876d12121de4338876f12b61ddc38282030c5a1bcc5a085df06a618ac3bc86f316862d045cd85150a122e82001c0c70a1a145c087820306a618ac3b789a500ea000c45087a9115a2014453884307620c1407784cd06e622a4108856480071454284850d0a2e)))) (q (q (ReplayFast.packedGroup 6 0x2e9c4c84433809a10ca5e2ca9515aa02da1e8c23d07a20d02189c313099d0c1e2028407060e12525e1c3850f21296600d8a589783259431a4bbf823e13925dec3a902c606425ddc34503660d025dcc81702122da25dbc3d50c812ed62068405079a12525d7c9bd0c692ea65d48a608f03144c0e58780975b25943194ba98e8618da5d3c04900960d123c0c5450f0218da192c26113b60c925d2c23d07b60d025d1c30f00ba08a41334ba1847e0d125a7c5c10c612c5e0758b16835b0efc1d18343068208f45a78319016e06b45084b9f823a271a3c7c1cb0a1e1e3a5c6ca850c8d297e07c851714bd2df607c851715992da63a48101102d2d9e1ca89be96ab228c179884e969f0e8c24a840296730efc202498d879a26323c7c78f0a812cde08e876a966b0ec419c4b21895612a431f4b1f838e1e4258ec06b04cd2c5e0d681249613090c1a24aef829600b40a74aeb8a1a18ca505c51709a1276e13080d304c5203e28987908de3203c4ed453f8de214fa0d3c1a714152b8e44b8391103d2ad616982d7041d2ac625384a909c92a9e00e801f082e1d4c29784e509b613a40914a9f8ba22b8a536c64b0796101252ec5b30c610d1e1b38319060e2a5405b8117068d293620d8a44944f15e417e4667857a15142a080c5034a199a504c2b5055a1744142449583d212524e2c8911116217c44b89c5112617ac2bb89ff0ade220c11f858b104927e61888a24938b15e4447449583b202da048c18d0312125404847099546269c38449c38796101c20287cb059d26c629786490c7d269e2f5863f036e19020b0c1610a01263e08b89c6931b17bc320498b92b6133a4c4c3110c3d26162db86309303256c531497d83a225c62868540929b16cc10a8958919b223c45ec5b90c0522d607980fb0cb91f8e2b08b1708811f3628386328f8b1bcc36387c48f9706a41a146f783d2076454a86f68f8b09645cd83f707de0b140df8a0e8f73140c26845af8b5e18c23d7c8cd0c611e962868a6c8f23263431943138626111a3c7cb550e6d1d7631787810a7d1cc620c85608e3f0e541f746f794ae1012215c48f08551bc64c584ce8daf269c2b046cb809e0b7c12f46bd89662bba2c4c4b10b12181a35cc5bd0c051ad60e889848d6707a4357c31908191ab62b089b1099d1a8e0e284d10e3e04ca347c50f0962072c34746a186ae2962347c545161218221f9c2f30b820fcc4b386308cab0b4432a46698cb22b6c3b9465982c60df232ac20d05050c2618e83088ca728cc49a40f780a203dc09c45e986ba2a541a08343048a28222efc5b5162117361ac83448b370c5c25f8aa68a33263c31b44f3875a200a277c6311312180a257c4250b8e25743c386308937143431984978f0a1c844a44487862a0eac20644258b8e2c42200c41b0b0615821ddc509051618ca015c3ab00550e7642983af1029084e40c810904250dce400837182121d9a1b6c11f1385081628682050c5d0c4e35a872285db0bdc4c041d58e82158203ac50d12e1000e0018581111e000c2c089110006160403a87f2832f03e428b8a5d08c101d6063800300ea16042c585871266065c35d81d4840b1e1439084d4832f0d4c1c2850d0c661e143908983160e280c1d688a90a1a18cc3c4873b16921e14390878b0ce21bcc5a0819680eb000c2c08911000601d42c082050b02161c57c428b8f0a09c639084ce80eb000c2c080750fe5087e1da864484332384218891a83ab23ec3e2893111aa24dc48e897d10e501d606380750005065e5cd8b4303a2043c5b08a4c80eb16042c5858700ea065c31986310a1a16ac49986bb03aa24da109c81902021d3a0eac57711c624c446a84c10bd618720cbc3530b02162c2c380750f161e143c486f30e421cec45488f9126623ec3e287c3126224dc48e887317362d045a185eb0d021c5408788d50c920db2087c1d10a1a1514267847d096d01d61c588a88007000c3ef8353111218ac3b7896500ea031c0cb81d5021e0eb44bc8802821f043c42087a5110e0d4c315876f12ca18c42e0821284070c4c38041d580061f7c1a98197111218ac3bc86f310fa2e6c3b7896512b61b1c442887f0f46031c31986310a2e142428a880303aa0ec442082eb0b6e171c4e083ef0cb606fc37b8993058a096402b81310405075600180c70fbe0d4c315876f12ca065c31881d504322102101cb3309a5075600180c711121f7c1a9862b0ede25940cb86330a1a223428b889703aa224c506888e832f000c03a8197070a080a10cc5c7111d084e44985bb10bd080e44b848910bd043e44387a5021e217a0d1c0850325065e00181971126031c43e8395072e0e144448075034622340018841112e0756001880300ea217c44387a503aa2dd41dd81930bce0214548864083ab221c3d281d512c62a4432141d58036221c3d2852f0a620e7409283db04820d220d1c87d072a21041cb8803070a1f7c1a9862b0eee1cec3b78965110e1e940e8850d0a8a18bc25684810b56223c2d98b5501de03cc07d8193031a023c042815303460eec200815d150e2b742f486228347080411289f903330da419c41978006031c56c80030fbe0d4c444862b0eea1adc43e82f70c1212b43b7896500ea031c317850d111a155c44688970a5e222a015c407081a0c4c4e94003818e01d4001802b0fd61fb43c881970332) (q (ReplayFast.packedGroup 6 0x2b7230dc0ab13550c2e055830a895702ac4fa44a981562732253c0ab0f3911fe05589b2816f02ac05b44718156253a237c50d0c35119e0c4819309fa05c2132c08f055a2b4c01a819281b7035406d826487bf15f42b143a38b7a15f458843278a8211fc2a1427583a2294a055c86b11fe02ac41684a7095608fc2ba413f8b7e18da05ac10901160642059c27506e902ae43589070fd604fc12685f9016a02ac47d84a911420c9c50683a307be241c237847108ce0e141cb838b072a1bc4443884d07022fdc05944a9921612a425583cb0c8d1fae43583530fd62fd447947e585ee0fba1d1c4a709520e8c43543df88e211bc23387e507be221a3f2c46f06d628843f248c18a2e2ed23f2cab111e51ed62e083950c6102ce09f85f90f6a02cc055847108ce1f9404588c08c37106c2dc84cf08f327bc317413f827e11e22b6c113068911e625384ab0ada23fa09fc13f120d0e8e5df88f2827f240c09f88f707461924485413f956a2a0c481853b1216186c5ff813f11fe23ec2c788dd093623ba09fc3e108de11c4254846709560e141ca838b072e213444386f109962aac09f8225045a11e40808163177a0a841c0413f8f6a02cc05582b5055e022c3f2810102c60ce4076818d027e0da25ffcbff12052c8628687708c37186c5904bff8b2223fa5f3c22917cd2ff61138a7493bb192c4ee4ab5956a22825fbc225045a11e25fac4a709522fd255ac903156a0e8a5fac11b09c92a0e4818a830c260e8a592c2870bb12ad6325890a9507240c253890b028623fa540c9670e3d27761e586448d670bc44c943df90d612ac25484cb12150e8e590890a869b0e8c35989b3060d0aa61ca850d0a31092e5fb8bfd0752006413d82a904960f7c1bd83d912ae21dc1d4827b17ee2a045418bfd06f6208c1da834d10c10f7e5fb8bfd15062a0412583a904f60aa411282ad0566083c2e982cb164a0f7a4eccae51071255e56e85d30561092e1d4827b05522fd4154827b0752006411282ad060609ec1d4824b10c2211c458424b8752277413d801f0ba2092c4ab88471281255e4ee801f0ba221dc125c3a9055209ec1c0815f13b22b6c4ab824b17fa208a125c22504f6083c55a824b108e20f24abc95717ef0ea4154827b0702057c4ec8adb04f60ea4112820f156a092c42380130036226a4abc3a915b60ed41a6c5f91802006413d83a906f6278405c82a917ee2ffc2dc857d17fa21b411282ad041e035c118834f069a064c2818bb4869b0d3c431879f10d204143ee834d0c5614544ab434d869a0bdc31589a30ef21dbc3ba81d1037e1b1c5f186b704b214243048057096a1c5c38a870b02ee1a02600ca8315020aa413d83a918020894156820f05960c9a600c3a917fa2a0c05480a707bf0f7c56d4bff90e62ff613d8243044a083a5fdc82f0b0224425fcc9a50ac52fde4a1827b0752211c43c4bf5844a0aca57dc65b15f52a0e1d4801904f60aa4181822505590aa61d482a915b52a0611d8a8093b30064541830f13b116a641982f712550aa613d801913ba0ea40478085003e26cc4f08381035e1e741ef8ab505b60aa42d44bf38b72159a544c46d151127761d4816713b92f8607984d0976b255c3154b7f8b0e1d042b1466190da21ec43c887307f6251443b85b916fe19844384b7f8a1a18bc3c287210e82298c2b180ef0422299a330c87907f621dc43985b90f4221ac0f6864d176a101c01583b513a60f141e7883f0652033406d885f16fe0e3c5f086310efe21d436c897b0cc12fc61e2837a97d70f041bf4b7f96fe2a4a5f4c27705591eb6312848d0c3d0fee1fd87a110d612544c6887a87f70fec3d0886b10f62fa43d68bea97df05cc080837297db143426a4beb86c2208c1b1800287f721ec1fd8be10bce26c443743fb8f4221ac43d864b17d20fec5f585eb10e92fae55f851f09f618fa1fdc64b0f4221ac18583fb10de21d429b85eb0c892fa63258bb517ca07641854be781160ad25f2c40d080e0c7c4e94ba98b8e2ea25f1c9650c5d2f8628d851d16152f7e31787850e42298a5eec27905592f6e0b3837c97b316941bd4a97885200ea166c047081a101c16680d3152d1a4e343869302212f5e2e285110c6d2f561a7862a8d570d741a141d38d56074a5e9c225045a1dca540c22115011a8e2e985d11715179613f85d10bca16a2280c1670a011a861b38067028d176e07c86a287e70e541f945d780321a82194c5d708da176a190c32101520ca23d7c2fb0f5d1f161a687c48ccf2d2c3334b3b87562cea5abc57d16ad1bde1d786f68d7b127435e4b6d87622db2207c6eb081d06b61ad81ac8f030e5c3c04bc786b62f1a350c01b0d4119a61d4866893470d3c4d1407d849a01f24d5cba7135527f627589fc94b3006452c4bd1872229da5cdc3dd0f9527e62e989f896e30d345cd4ae9869a2dc2515c30f15d12636325898c84070ebc101489b913621ea3c1c0a70f0527b64268a2a910f221c4f64729809a1ca221bc04d086d10d60268434979f0ea40c9818d0116058c39e42ed921600541764bcd841a0922351c5170d45107613c837a801b10740064bcb84fe0e02176c90b003e007439e42a3869a0bb214fc081002200e4017829f05320a8c1be80dd0932060c0b645c3875e170a5e4c3bf06812ba61148ae8934308fc2c989a0978f0c1c3598a949323) (ReplayFast.packedGroup 6 0x270a228c59308a11ace1ca86b2853f029c14f4c099696306a5c7c03f171d167e3258c08867f0cfc2cf4cab875232aa5d5c49d17552aa61d48aa8982b06cc60a4bcf84962f3a001c24d000532961d48ca498ff0d6463f4c438032310a416c35f105911462758450920f192c4834c9d8752327263ec35918f905361ac814c98b70ea462d4a77872e29da5ffc35d17fd02d61d880b48cc30eb433046a183de1a825fec3ab17f93326033825e896b180c30384810969331e0248121016d33160e483f69987324449a4cc19616022c64c4cbf874a089c1ab833914522ee2646c3651919323e1b28c8e997b15e43f94cbb98fe31f46404cb9903a0e9c1258ac318e63284516c51d145932ae1258caa80b3016409b4cb789f222d205dc03f017532d628a85c50c5d309e6138b1713d132ce4bc881a93ab0d6408d89d4996316ac30e4c7b883615ee2bd85608cfb06fc63d459d8aca167433e4caf86f20622656c9ff11d131ce40e810118e532ae0c6819302c6022c0104ca990c61c2a653c4110ac11cb601f81310e5a2e3a652c163193a0632651c0ef189132865ed8b8a971f014c02b8b8e993f02142544c9d8a36147462d496792ce25e264dc015193314740c9415d8b2a0c2458e823d04c1047608e815d01d92c762ca8309163a02da64bc23904c132561f08c511045324e033815099230bcc35c4c8f902e2154646c227166925e61cb8978991708446334c898a1218ca643cac313f52af623b8abc990b088c3b94c838fbe0e943ed4c819902089c111822b0e5d3206410822d044a1cd263fcc7d067e0ce4082810706860d041be837b022e0834239816c98fb044c1a14c7b839a1a0a33bc1d101f2143c33b4c7398e6207263cc87906ae20ea63bc3510ff11a4e020869296d3205c42a824b16d1014607d805098eb047c26f4a3d86ae0d0c514810d023e28f43b980ef01f208ac40e83a7067131ce08487728e3b040408480208d4b1ff4410824b0202042439a467787260fdc3528178887713542a28139017e1cb421d84b700b219dc38e46b3930a1aca638c4a7062e2322637c4bf0c410146028813892a7254c17e46758cba19d402c46cb82721b2c1fa4b35820a2cd2636c081007531ae07f81070e7931a6213803a98cf03bc19c4c65844e0ce2110c22904421d9a631c22304561d9a630c1cb07260fc262fcc23067106be1bd81af070131760e5839707e125ae0e5851312d5210642d838b10812eae2408baa835f06bc0b644dd820e2cc208cc11909b9316e0b18bcb0039316608684de98af08b43a44c55934624fa5d5cbab0b9d314e175839307dd25ae1cb896a98a30d3c4304c4f85d61c7a601c08b0326062401d84fd1805053607f8113029931362bb826698970e9442d4c2b82be30aa624c11b188f05340a580d10c3531161c98c209887088412f830118830c3c05b4c3f844608ac3bd4c3d820603f43bd4c3b844608ac3b24c39844608ac3be4c37844608ac3a94c358e761dda619c8e50afe24c2618c06703c6051a5f2c1d717c92c1658285cc985f1e7415a4c2d86f60d045e6c2d1179930ae0eb8188817702ec0e94add9852309a023c04715b92aa600b8163155202da614c349041a0dea613c34906f60b441244c2581fe041c3b24c23845a1dea407c1cb072e203a610c34f05d60fda60fc397128530761c28338828b05040a24c1b8a820c9c282870a96af2d5c5074c1981161df20bec17d0c55305e20d898a982b029c0d5814700e300bc0384145828a078c30d4c13845a1cf201cc02f0072113a4c8c01b132130463b8862a97eb005400f8bf4981f17cc1ed8646981b057c05b495586ba300412289549817162c5ea4c0988160c2c29b8644868f08fc1a34c07863e189a602c5330c8d300e247851e980307bc0ee80b697ff046c4e849898b2226225fbc5330c7d2fd600e876a97cb078c05b4bdf802a007400f87488a031ec42804903802a240a362c6c515f92f1e184894a93c7046c27489e292e70c5c0f18972978b00543b54b6d816e221c56a482d974e221c4164b3b8b72205a588cba7110e0d041a18245022e02da56ec069016d162617b85888e5315d4394856e959316442f58570956b17c42ba4ab187aa277a555c577143906b61ad81ad00962f22553c8e3126615fc4734a9d87aa0d22471c5850af2238a54ac4e70ab12a4600a801d003e1d4a541c01d002a007c3bd4a578b16160447149b98c9617ac4dc4a53803a007c00a874e93eb17c44dc49ef8bd626c24f0c4e71539274e324893e9323090c4c849cf8bd6163c30e49c385ee270a0a1c58f028527363b7862a9387161c4e049b38a1a2f7a026c049009a13824d6c5ef016d26ae21a84da9353270c4dc4957962e0df21a6c5eb0add02ae055834c849702ac125494f8156255a166c0ab0599242e05589a8920f02ac5f245c38156170a0d3c0ab034d0d1e0558346860f02ac183490381562a9a0d6c0ab035923fe0558bc491f702ac5e346f781561bda384c0ab0e1112560558494805702ac01545e9815617a2184c0ab061123de0558b6c8b3f02ac2cf48f381562cea2ddc0ab0b7500560558014803b02ac00e48b9815622e2477c0ab14ad0c0e0558302803f02ac00f48c58156231246ec0ab1529228605589ac910f02ac548486b81562782426c0ab13a520b605589ce8fd702ac564479d8156))) (q (ReplayFast.packedGroup 6 0x26140068216805300041f483eb039a07141da837b04d2055c46b887b046a1de43b786cd12ca32244c2800d0e2619fc5348028846b18ac49e8ccd14e620f20abc3b506f609a400083e907d607440e681bf038a06e40ab8b0d100e204c50189df0ef21dbc32486cd12ca206c6448985001a170410bc7130cfe00a20abc3b506f60df4143836b025619640af815710de1eec48d8b1715a2283c61482b7150a1d4c05b84cb0c82042403f85490325055e1da837b04d2055c4618871033e1de43b786cd12ca32244c2800d0e2619fc01481a18b8e249a0cfc62b1252333446a415786fa057c5ed837b04d20a1c29789df0c8e192416a85a7150a006400f80b708f6147404384bd0326154c07784e7154e18ac3bc876f0d9a256c4b28b4519122614389867f151600a2072c8bf0f76264a006c5150019026e497885d103e2b6c13f8bdb0cb20bb439e807b8a3a023c578402985260a44014807a80030d44000409981f21e9204aca850c8101062d386548003000417e800106d60af42ed81a1012900962868bac801b172c31b400180020ed4006809b057a0fdc4e086ed0dde256c4b2869b0c6218cc57585c10b96171c4c28c890cca166409c84d30e1a009c21e8a14801b000400683f70dda1bbc4b2869b0c6218cc57585c116c232241b583b50b32335c37483bd03421994099400d80020dac1da82f305e20bac006877f0f161e143c486710d9a1c844c1873b16c2280c3158a0f074e067c0d081a5008204dc099897d004a03bc0798599013214542e584cf090a10f410b867481330dec13480990b6e0a3466b89590d1a1b0c11a409986f609a422c85a10bc21d643ab865f0cf6103a006c633130a32241b583b50a2a055c04c819f03421454286898519120a542cc837b08ca1c4c13486c10e9619940998a1d0d2e1a644ad863101ca134c11a85c7051a081c006858c8ccb14542868c8901e603ec4c28287052a0dec2cc870d0cbe080454286310b8e24dc2e38a8b124e198e32486408b33230c46b88bf19e6233a22cc70d0cb6197c33c840f80f6085a14ac36b074e337440f881b19e6205210bc37b04d20a541088217067221cc1ab883482af0ef450787ab0dc100061b5800106a2055c15e82fd92ce0fda0abc3510bb6068428b809512d20fda04ac51701f20ef43728bad0d322d8409c80bd0d0d00061a883b500020af41fb86ef13061bb44b2812b1382280c57586310c66140c04a80ef021219ac2ae8b68812b0f844fc86d080ab322452e89930a2a171431b40418a121ac201fccd50906264a004c42f08b212da000c095076a00040d08133143a1a6434d895b12ca260437783f70c62134c2fd855d19ed000604a836b0002001c5078041194a2872003cae902ae2dc2000c09506d60ed41de86e30dca1ba4388803f00aa1a1c000800700121e6c3c981010212092c20740558d4a0bf41fb866b13821bb4377841119aa2b344b2869b0a2a18c409c87130aba01542d7858c85fb336416f80bd02721a6434e895b12ca2eb43bb8b451912145450186630c622f6c080859914ba33bc2d588f7197e0dca01fc6d305fa1a1c020803f0f361e5c50e8a71144e303217ec3e1025602e44fc8cf0812b03bc1da83e10256199404a81a1034a27e417e83f713821bb44b28aeb0c66140c368c6d11386160467b42fd81de27e466c83e102560bf431987910f161e143388983026e18ac12988211066321c36842fd81de0f8409585030a1a1b444e18cf70b0218ac3bc876f0ce20bf409b49f999b232a46778a0d044e0ce41ab837b15b6200443b827f0cb22f6c4fc80150ecd0bf617e89a5175a03bc1f08503099a1b4412882530aca270c67bc91d126e1aec4ef89268da333643fe8cf1106607ac59742fd92ca269417e851517590bf60778ca919120bf436885b9099a18da654cc0d10a91b462dc85790ac10bf61268cd905fa1b4467a8227181a0ce452e8357195133d642e885310b22144679c64913bd303665f88728ccb0dac1da8665141e2d843cf87c70d3a33343e187770f2e1b9e2c0862a827f145409f466581e603bc1b583b507c204ac05c8c0d19e2014c17a8a71077a044433286e699e333643fe88210f3219642538c810331303605c80ef19b20ed4677822706720d5c1be8c0d06f533be41f8ccd10ad33b61d383390cb23212673c2270622339c19c88c906ae2002673c22706720abc1ab89e9181b09e440087a1181932962c087c2965f1ff44108bdb158a064c0478b2e993f32e442d416986ae0572046c00f0102023405b81690de125366738565129a15825dec01702022ef464f8ca499d72ef40478c5a985f003c045822d185d210642089e7872a279a3d5c7ab0e1527261b28595139133a628e8bde99cf14242674ce58b2a1892671c017001e1daa670cccd1225272603689c899bf2244666882499bb222c1d3881299b70d6451a478f81f21e3a66cc3a7074a1ffa071c0e30265335e2e585b70e25116e33886c708b604d266ac509159932be0428caf11a1334e1ca883e99a314343c84afd97a6216a221c55f08852576108895d15f9331617a8cc4999f147400a4c53876a314a642c22b19091d7e361875e833b06740718692999b0d5c5254ba186ae2e82665c357068531ee2738434983716e463d46b385c61aca14fc46b053d2e3e24e8b8e96ff16e45bf49c3869e) (q (ReplayFast.packedGroup 6 0x4441c58ad106a204ac00283f713821bb4377800b12ca260c0cb852f0c6618c4501850300b2270c1de886480b324e46668c0f107211c4001400582220e2c002800b923e248466689c310610016088838b06a2277c16e87790ede19c44b284610c6618c428a8b61000a240450688f8800b16ac3bb87050ede25943bc867106a20f8c17d826d138617ec2fe86810826001400584110ce61a4c220805887c7322416f853b119e206c3598a1f07c620e417a80550d750f8e42c824d06ae28a46658be70e3a0bf608f82fc85bb0e2c1a8862b05ba270c2bc8835077b33344a342dd927233344ec41118c92277c32085eb123d02fe1a88001076a0f8405f888d138a18ac3bb873b12fa149c32186470cae17ac448402586a22d6401286ec817f0ed40008111017e0b2415e83bd11260d4416e43bd8c92277c4454111842e0d4400083b50336222c4ef852f0c92191c44985dd02220f9416ec9c50c561dd435b88cc82230b7444940bf800222143d18217076a2b441a88a0f077a02e40e686e30d2209bc44982fb05ba271431587790ede1dd4338895b0d6e222c29786470bba181c30180bf0c5a04dc5f0811085bb270c66f426f8c92190c32085311359085e1da83e104de085c1c5887103a214343c888750a4e190c32385eb0cad09be137886e856f0d444c286b3172a264a137c351076a277c3248217071621dc506887284db0d443bc876f0de6259464485af027e264c3d78b94842f000442f403f84de09b445a803e82f3047c66540438a3a021c54940018002242422f845d08ae028404f8097076a0d4402188f503a22d2c39b896515d629dc1c283e5072a20341f482dc80872424478845f08ba115c050809f012e128c24e852f13be191c3248901042e0b7402189e9101a054c0e2839701f2145c0bc866f0f1225e2021c7b3074e2f6c32c837d06f6057c16a85a7016e11c456d80850086326c3934217872a0bcc2e086050ec22594318407b89fe2652000c07b0a1a00041ca839707ce0f8c1c283b506fa0dec10b87d510ba207c56d827f04f22f6c32c815f0e7a0bb405b8109011608b414989410cda0adc4754217876a00041c2837b06fa01ec29d8395072e0f9c1f183e1042e1ffc56d827f04f2200450187770e7625c429384cb0c86195c2f5860b0c1e02343a680e901d6339c56e408d845a023415a421780f600041ca839707ce0f941f18385076a085c1f4c37b04fe2b6c1be815f0cb22f6c286853b07c20b041f4822d002a0ce414986570c86149c4be87370e7225944c1862b128a2b94317835710c90fa656d865917b614ec3b384170e922b442538469082a021428f819301a2036417e85810c561de43bb86710d8e1cec252897100ae149c39584cb0c86113c306865685fb320439a835706710b06077810906e62b441978bb913ae0d0419b810d143a16042bc85e30e6a05a438e42b780be31a2149c5d3185d085e1da8001070a0df40af8bdb06f601ec286839507ce0f8c1b5879b108a20fc568809b016e02e40ab8201041a0a04614801f0682043423d8357104221542c0862b143a1de43b787770eea03cc07d88b50ce21b1c4ad89a50e761adc38b8137129a25c42a28057034a2d5c25b415786fa057c568809b016e19641bd853b07c22a14397828309961904084807f17b22a24293819312fa195c0d380d90e7218844c18a4081370dec16a82d109960d04293835710aa25f441087390b021bd203dc001072a0e5c1c283b506f6026c3ea892f10ba207c56d827f04f22f6c32c873d05da11c403d409b876a00041c2837b072a0e5c1f383e507c6026c3ff8801102a09fc13c881314061dd435b852f13be132c32485dd0bea206c66682c10ff9026e1c2837b06fa0e541cb8bdb0cb2057c04d88530f8221c456d827f04f202dc596877b15060214116833906ae20cc46a862b0ef219c436384a5009e015c01d842711c1026e1c2865917b60dec1ca839707c204ac0068adb04fe09e40148ad1094e021401ecad108e22f6c14681570a5e177426540298f4211c4149400d907e0e145ed837b06fa0f840068851007a14bc16a84ca801b2794428852f0c8e0b54542801908e100061da8001037207140e8800d19b20dec04d83b5000206e40e281d1001a0fa41f581cd037e0dac0148a0f056e0b2410b42c18b0e2cec3014295899607fc4ca429390e20dcc6608766842f06e40e281d1005233641bd81cd06d60f840958157161a201c3ff88011026280c13f852f13be1de43b78775099619244b286b7103617d464485af027e333438587fd0e2e161c3e280570969055e66c837b06fa2f6c32c815f007a2b6c13f815715a2129c0428217165a1dec0c9822d155e300c06988c8842f33645ed865906fa057c56d837b04fe055c56884a7010a0a344ef82170c9218ac3ba86b70526180c2dc8bb919d2064a149c71d0042333c655428d8ea62a440848c98842f336429789df099619242fa8ccd13b2161c4fd86a5165d055e438890306e628b201ec15f10a633d4428883f0bf214bc5688647016e01042d38a85068227b400983570a3a12f404383210aa603742738072805333641bd803d0f361e4c3cf87bf15b609fc2538bdb0cb21bac04281091935003600083e907d607440e681bf038a0dac1da8029074e0a5440387931406170450787790ede0b0436689651912) (ReplayFast.packedGroup 6 0x47608e828f14a5039600080e485f71924260852f152903963bc876f0de62594072426f910e09ba17ac163193a2ef216ec3d5068100fe000877f0f161e1436c86f30e420fc41f78b4305c619f401f836e856f25bc31842358a36258a10bc51b15422e2a021c46b008504be17b858702fa0fba096cba706ae1e62072c3f107de06fc0724075800201d208ec51d1705044623889630a3600142f3890281cb04fc64487ae800300044a180078256000463b800681bf10bc2418b2a80ff1d8c64840078002248c1da83e100fe207408880070cae21e406f811d05ba191a003c001126a001c491807f103a04441c9885b071222541c283b506f609e413f80f907ce039429786490af2191c2fa8a1d021a13942b58878823b149c29789871259044600083b513be190c49685270f1d01fe00089230fa2001c1f383e5070a0ed41f0812f126a044403f85dd025a225442083b70772085c32b860b0c1e17bc2f3820b010a2db466380b7065e0cb41a4811d05f9085e29d89d304da15e441d862b0ef21dd433886c70d6e1294303860309022e3a096c0010fa20ed41f0837b07a6169c16a8ca1016e021c10b812d0cad085e2d38ca105aa05cc3e884710a3a064c65c832f00820d0203fc1110002001c491812f126a05cc48287d10f9e0f9c1f28385076a0f843238c05033e149c29785370c5624b432b87790ede1ddc2fc86710d8e269439d83270a86085c44a8841076e0ee4351879d00fe129402b8053149d01fe41d8c79199601fc1138ba5198e032c15a421787ce150c193800111a60f941da836b147a20ec252805700a612dc38b86dd1812177c1cd419f8aee15fc656893a825f05cc000892311a624143e7800707ce0f941da89df0c86190449685270bba24d4096893f0af218ac3bb87750e761adc2a085431922180c28285ad16021b7c1cd83b707721af2096c00105b90486097812d08b5037e39b873912b6260c5018b07033d028e2be821b04a9001e000800707720edc1b583b5042e074415b836b076e0ee410b81d10a76000443c83b507c204ac49f826d107608d4175885b01be0ec405182fa81bf07e429080c68147000441d893f10f2248c46989050f9e0ee41db836b076a0b7c17a82eb01461a0c42d87550242037c08f8693069224d411885810c5628743b788b5134a2ddc10a859d0d09048641d88d30f9e2f4c49a85810c561dbc4d282fd069204340908a1d116a08045bb87730b5630ba17ec2fd0116023c3b98a9f041a2e2c157860b18090bf615a82ad0ba2288a17dc64105bb17ac49d42178002248c43c88d3120a1f3c1da812b125a277c29789d30c8e177410b82b7037207140e683eb0cfa207434083b10e2a216c136883b018e161c281862b0ef21dbc3ba86c712b61adc2d88be1096a197402b84f8856f0adc43c4217876a0004491892d0a5e191c2ee89df0c92274c43c88d3120a1f3c0958217037207140e683eb0cfa1a0438a807f1076031c2c385030c561de43b787750d8e256c35b8be1096a1a4c02b8cb70f2901fe40e87d119960d5c5148ba50242047c3b98c7316da01fc233421790f2270c41d8c7919963334086811f128e28746428c66800f000444a80070222085c00083b5125a074417d8c4b074e0bcc40e867702a60b7445b42fb86f60b762fc83e10cae270c320883b0b4e0b5466685f4842f00041da89230a5e04443238217074e20740e282b7938620ec136cccd1275085e2ee85f906f6169c16a85f5199a20ec2c389c30c5606e40e28775193e1adc6614007876a00040728111127e0004491889500020ed400380ef01f224b40e8881d074e2f6c1e98935042e20ec2c089c105d6216c3518c2f0cd1085e1ab8cec800f000449681d1076a2b440008007107631e41e88ccb14522b543f5810d023e1dcc1848a1d190a01746264007920a1f3c0e88007042e283c15e82358376270210bc1bb16e50446000887881cb274c4ef8922817f021c25f87c104960ea418b894f0ba61964512829f0ef5009647880e480170d443c587850de619c44c183f7026e094c315400588e214744b1400180020ed41a88005112e0edc1dc887b046a225c1c588d712121f4c1a8812b0ef21dbc13686f312ca250464486330a2a0adc42e8925112e0e2c31885ab0c66140c230881f004a0fdc0dc8003107a0c440054025912e118440f838b0c6216ac46b89090fa60b7c005883d05ea015449b400b87620d5c5148ccb17ce047c39e400586a200041da83e1042e02fc1c583b70772001400586570c86149c01288f511861efc495826d033d00960e88cd080170e2c2fc802500161dbc4b286330a1a246a02cc3571452089c5968338804b17e41c583510256002c3bc876f0de625942308c890c6618c4281850d0a2a16ac47a88c30f7e0adc429805907ee06e400188330622009202cc7bf118623d416f802510660bd402a8926804b1a2c4298815049a0d5c5148ccb17ce2cb417e400b86a218ac0cf8aeb03a21434012878b0f0a1e243c886710e421cec2508b61099e151423e8439018a293a002c38b06a2044400281cd0016248450682fb06a218ac02c8ab2801700140e681c502220e2c5688351025614bc0058a0d05ba0bee3b78965191216bc09f815885bb0d441c58a0d0c56161c41a805986a20ef4315400b9036191c49c80590be2146c28e8b80800b))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c3d1887f110a271431587790ede1ddc379867112b6269439d8073104a016459f888d03a2143435a805117c20b944478087810e017409b408785ca14345f0800103a2268c4be8057021e133c38c87170e2a107c32f868116ee14a42d9870a80bb056c3494059807e0e2c0068385108200a44e2862b0ef219c403988250ede04ac02c81b90006140c5f18ad900b901ce1138357067203bc5ba823913762eec0868c43009e04d202cc03f001a0e2c4e2862b0ef219c43798029108200040958059104a268c02ec893111619240b9852f1362277c14785ef07ba220454381eb0005016601f83850002089c1ab833901de2dd411c86ca8053003443c803f0716217a006c03f070a0004006802907aa0f4c5688bdb00e62b1402c805d107624b43348ca103a20a4c62a405d87c200fc1c283d515a22f6c03980590136149c2538ac507a601740438c3512f9026e1ea84cb0c86195c3058c710bd60cb4616408783a205cc1ea803f070a0a1c1f482df0a1a092c32c862b010e1cdc4ad8965099e18bc2d5855d18ae2322043c50d03a2092c01f838507aa19641e9897d0a8a149c2ff84cb0c8627642f5860b185e1d3a02ec3e1124e2354541862b017e1dd432b85a912561adc32085b915fd01661ea8173007e0e1402c81d100b901ce01f800113ca074402e807310b620ec49a82eb0b0205f435a407383a200fc1c283d3108e0f540008395013614343cd8845109621540ab8821016e16041008c290502268c05c862b021a007c3b78777143a11ec4ad89a517661cec07988b5129a151438b841b096d017601f838507aa19641e9817306ae086451482c1067100a60068229005221e4125800100ba0f5c1238871104621cc0e8850d1346160443b862b0ede305c4338a7d10e901761258173007e0e141f0812b0cb227a40af805d03a20b04039405d965a1dec1168198805308a4006802910f20f641eb8227049600fc1c2812b10e21e8428680b7061e021446488d10b5616941bc8bef03222abc24984fb0baa0174076810d024e2f8c0e886990e6e1dbc09b85450c5615dc21f88751402219a02ec1230ece015421480e510dd00f62f585910add00a601f838506f609fc13c89e902be2f6c32c824b02e61e841b98767161602dc045805509220172006c173007e0e14014800d050e092c17a80870d4e0f545628ad117b611c42558cb9007a064c28e89fb002a2f7c2c0862b0eea1adc08884cb0c861774324802105ee22f2088c3d5158a00fc1c282f5049614bc146403d807e0e141e983d50a7605cc1f0812b05820fb401e4087807e0e1417a824b07c204ac1b88073833208b43b3400d805214ec01f838507c204ac088822907aa00340398395172d01ce08e847106f62f6c1be82350c860a040af80130c92007c05b83210652147404384bd0aa6037424c844d00e500a60b9803f070a0494125822700520d5c1ea8a4b04260ce2014c125044e00fc1c282e900520f5c1ec87a105f50bf6297832685f702dc238830f195d00a6092803f070a0bd4125853b02e60dec5ed827904fe00a2174c03f070a0bd4125837085ab2c742ea4125807e0e14095822906ae275c1ea83d30cb228a4092852f046908a6114803e846b2e341bd41918322032c0c6422999a621e210cc24d190a0e54640419f92ee02da08ec3d706f60b543234111802e003c00c87d1072a1cba072c4df0892139202ec24b0cb20dec1be846904f2057c6208be680ab0174114803a807f0d4401f88d712121f4c000894300aa250409780e5107a18ac43d893d124a16140884055807e250c2fc803f126e00fc02a883d11ae242449e887b124a0474088c9a111d5015601f88d712121f4c00085810c561de43b786f312ca0fc41f78b71037e0b9402a403f86a200fa03aca550f0a1d0460d404d89e226aa01fc04d0f7623c445f8923123a00fc10c8920807f013445f88f10f76247c03a891b0f7a04442fc864904de17ac08e89a7017202a4263866311be273c1ea87090b56222c3ce8851007e18c2088c86f009b000402681110fa224d40cf893f025e15e441d8c790c562e945b68779014e1bcc1f883ef037207140e882df05e62074496885b076202141138339055a0ad463985a50baa09ec021419f822224d400081b3125a07441f886ef1276260c2f5819f0c5506ce4f7893a822304440d980751256230c47a87bf124e08662bc82188367044429781b3046a278450688cf1202047447342359272251c47e87c711960866072862a836724cc3e188c711f20394315893113c2238a09fc6ed12ca2952088c5f9022201d446188f5124e24a408e88e10432050a08ec0750002106c2bf862b07761dc43bc876f0eee145437989650e0a0fc452e81cd0e1a196c37f8715008a12e42204111809a14bc4f7832705fa19244d885ef0a5e27bc0248cc7103211c411a811c809b044443888790a5e013400081b313c22a9c09f41b3809a251c000813f8c561de43b786f312ca0fc41f78c89037e073443b85af027e0ba45068158809b044443889ef127627bc17e804c822301d443c404d8c9226c44ef85ef0222139c17d804d08e22002088c5ef0a5e192421a84e5009206cc05b811110010f8e329883a87a3256c1dec0f914150e6e376895b160d0dae05b88870be6190217ec1c500020bf2193c4e518f6137a17ec96707e1) (q (ReplayFast.packedGroup 6 0x22b445485b30046171409840238b02228c011821d01f625cc0e640fb88421f8407d8a44826322b444e88b10b5614ec09889730376073643087a906b2221c0df8b35010e1d920dfc88718f906ee08283b100c608b461781d7180504c614388a3115e09343d3889f11321f8406f88a90a1a160431587790ede1ddc363895b134a1cec5f0894d0abe03140dd81cd05fe096c0df84b7162a1c54593868102622d7a0e6c6cf0daa1a0438d81c116b906ee286862b0ef21b1c3bb873b018a1dbc4ad8be10eea06ec15c82bb04ae06fc25b87190d12197a0dfc7770e761dbc4ad8545026213420ddc0c517c2095412d823312b2197c593871902622d72062c1cf00a61514062825a836732d420d894c834701b42c98262822b0454270419d8796336a0ccc51302ad06560f7840c82fb1cfc2b0417b8bd62eda0b0c805072202620adc3a71009055e2e083990c6d04de2d9862e825b1314312412787821072092c3a9092a09e45f541238af22fca03cc741074501de1c685c70c6a1e2c35486cd00ee01e413582e1052103c623584770bb1028e17780a280bb08e4621400b8b222812004c3970a261dc4005828706a20e5c0918b59057a144c0e8862b14ee203c3c5878909420694338873b16c2151406285ff12a61a1c34089f30e661c54004400b86a20e5c0918b59057a144c0e8800b05e229dc407877f0f1612840d286d90ce21aa45b08687141e1ccc21784f706ea0a240bd400b86a20e5c0918b59057a144c1da877110960d441cb812316b2144c0e8862b14ee215c41f878b0f1219c439d8ccd0a8a2084062825300160174078813882471bb44b28a76824322a445789bf108504762e38562822315cc2ba85eb0b2d043e1d881a281cb21044578843071e21f206fc095104e0d4c3f0409586a20d3c3ec408784120d0201fc35506810016000884f122e00144368087121e000448b8395007d021e000886d0c92000442789150b820f845aa83950c621e2c37980870e3d00160008005121901f604a88b6800b01f40008917109e0e540968005121e00fe06f803e800b000448b884f072a0f842978005122a190c5aa85c1076a2a0431840df80021e2c3798b89010f0ed4670400580020f840958005121900fe4cc8630800b0d5c5d2852f16da0a3c18e8ab1000a0ecc01f8c390672042c01689ef13be097c19e82fc807f047c63a8bbf174231ea002c1eb000a00fc4b1407d800221b2039c5d1002900fe28d8808801b08fc564400186a2003401f8001112e0e2c4a14001801a00fc0008c1f103d00060068943001a235c48487d3007e0e14000839510ba092c039807d125e0744286808d126e026c41e85810c561de43b787770de619c44ad89a517661cec35a8b3f17c20b9404340bf8a1a2f8a04dc35718c9023608481010e7901f612587d505ea1cf4116808b02120ce449b8357094e20f40f5858103122f3c31581670a3a1dbc17689a504fe0acc15685ab01a61cc401d407390f600361a8800c80b3082c04280b6805314d40b0400d807e00340148043112a0e2440e4043872e0e2c4014029807e00341c28001025600a440e81c50726216c02183d50d4e27a4039883b134624fc02c892d07360fd416f893b07aa20743e885eb07c6132c14a81ff11d206c445c86a30b1e31bc05b407387aa09b2021c00d10f200a601f838500020e5c1ca8a030ffe1de43bb86f30e7600a41ea86a7158627a456d80430ffa01cc586881507ea268c4be82df1036149c26586430bd6182c56e808d01d61d32039c001007e0e5c50187790de60e141ca87ff00861ff459f87750d6e1b1c4068793100e04ac29d80591036268c2c382f7037e01cc098825909f2205c45a85b90d060b1c3014073807e0e5c501877907aa010c3fe80011036268c2c382f702421bcc59f87750d6e1dbc4ad86c7101a1e4c403845b0f2a01cc40b85b917c605dc30485150a122bea039c1bf05ee00fc33e872d0df2182431685b90b7e2ccc26a405987aa2b6c32489df0c8217ac613404387aa333440c4029807e0e5c400400d801a016444a87cf11a6241401f802910820a1c0b9838500020f840958043125a0744039883b134606ec315876d0ef21dbc3bb87750de619c44ad89a50e760fd459f805105be0b9403e80f3126a02fc04d8136817f03cc128824f00ae02fc06f85410a8a133c294847d096e158c38c8bab0cbe09cc34440df899a159205fc6810d061d4432e8b770db6081a04dc05d0d26140c2668195018e15842b281fd0b560844380407d83a2287431587790ce228c400086f307ea0b940288b3f0eee1cec3b686d91346067403e8b9d02b62cf42858543096e1c6438b865f16a2302203ec62b0ede256c59387790ce228c43bb873b0d0e1a04399871501bd01ce3e8812b044e0d5c5d2833901de31cc11c85d713762db40868aab13b5010e0068059007e00a44208385000204ac039883b0086268c0dc807d0a06161c31587750d6e1ddc38287790d8e1bcc00089a3039a06fc17b853b0f9e234c4828b9302622d9427c8259126a22d437e87170d060b1c30184b5008a110a021c7d1127e274c13780a703d60c5c263807d0086085a039c0590fa200fc0068029108205cc1c2812b044e0d5c5d2833908e231cc11c85d7041e2eec5b681b304fa010c042830f0baa082a02cc03f001a00a442083850002) (ReplayFast.packedGroup 6 0x3c60042e9801e0ba2172c00f05c910c6007859e885f003c4d440ab801e02aa214c00f121510860078906883f003c2e141a7801e069a183c00f060d105600788fe8827003c47d440f801e1bda148c00f0521100600784948057003c0154285801e0a12184c00f06110fee00788f287f3003c2dd416b801e05aa1fac00f11dd0fb6007847287d7003c4db43e9801e11d2181c00f06050f9e007846887cb003c46243e3801e23721d9c00f11410e6e0078886871b003c4354375801e21321b9c00f0f390b3e00782ce8617003c1854371801e12a21b6c00f08fd02de00780b686d71afc48a429f801e0ea424584930116057c0c188ef04ca0ad44a88279053e02da1a6c86110020fec43b434780021df20bdc2ef0c05001e0bd80068223044400341a38346001a005c00b000d00f601e8006866f0d34003433586d6001a006c00d000d0c9e5d0800686433334003431d9496001a17fcb09000d0bf61a3800685f7264400342f99622001a17ac989000d0ba65e3800685cb255400342e1956e001a16cc9f5000d0b5655a80068287050c00342c79372001a162c451000d0b063948006857b138c00342bb9342001a15cc5e5000d0a5e4f58006852b27f400342918e12001a146c9ff000d0a264d38006850b17a4003428186da001a138c75b000d09be1fc800684db0a5c003426b9546001a131c97f000d097650b8006848b0914003423b8476001a121c243000d096e218800684b317b400342578ad2001a129c5f3000d09462f88006847f08fc003424f8b22001a124c593000d08ce2c78006843315d400342178ae2001a057c56f000d02b62b98006814b17ac003404b9296001a024c39f0d29006628484d0802f2f443a6400f8f4202bc05680a5009600640078049002e17345d38ce306aa1d94000899c8427007c14242018ebe14aa03dc6410c8601ec542837a80f7006c03d837c83fb0efc1bd41d789660be430441cd84820d020dfc3af061a26d20cfc06d06ce099a0cdc4eb151d05fe0bf812480fb0ebc23f8127033d01de24a812504f20604158404d8a0e18ba017c02f01b900c61c78b4e800f21d448f800706aa01f43fa893b037e2b8401880870e9e08ac41b835303ad00c60038355037e0d0c01f893b126201f43fa8031106e0d4c0268241198e01dc40c83ad03d20cfc114885680ef24ec0df8931000e00fc0188bcd00fa20dc02681cd1122080400987f506a60d5456a8ae1122623f446587c90f8e05cc07c85170722042c5068339127a24e41d5830b15da215c0dc821b00ed013603e87f5006220dc1a98007037e00fc5e6893b1262092416c819b009a0734448419b800e0d5440c821314cd01361c88a0d127a24e432586408063001c1aa81bf15c200fc49d807d0f9228a411e874f03fa0cd410981090062066c1a18cc715aa242c20181f514522b84508837b157a05b403d828308d6013416a82b483fb001c1aa893b14ce29d440c839f0337066c44841bf800e0f2c49e419b922601f40cb87f480fb001c0ce893c800f22ac0038929127a244c00087f5123e046c17e405581fe2a62003c93d115607f449d88ab06b2001c40c810500aa20dc10c834f03ae08cc19c4055820a0d644168c310236247a003c93b11560e5c2898007106e20b403380550422089c111822b1262215c3a789130b8e044c0a686370f0217343c284ad04ba1d041388563083230cc0cd844e80ab22ac49d8007106e20b40538359174a05cc0df805501fe044c19c89d701da244c1d9816f08ee13fc12785f50c7d0156455893b06b2072c1cb8513000e20dc4168173042e24c40df874f020e0ce4489807d17460204127857700aa24e420c85b9175d01f61d983d500fa01ec32142179452085c1da82df13e106fe0df8912846b0d44004c00912d506fe49d8235115600043fa882d014e0d645d281bf070a14ec28686571262093c42b85c70c6e1e1439083330f922c744a488e4849f24c428683a507622724448881911ca125c2304235837e22ac41b893b04670d3c4988007045220641d8885683af075c42b8931045316040dd89cc84330d6400d8113160a0d0a0dfc8ab00021fd41ac853b0f9224c449d86570a1a086440c8105067208441148837069e1604315876f134a305c2b188e50b8e215c0eb8973037d08a608281ff044608ac3a74219927624c400087f506b205cc0038837105a029c18e821901360ce442b82230456171c3a78781022631f407684ad13ae173431d816f04ba03c43104219866e041c07f874f042f0d7c11c8cc9105907fe1af8113186220b20fec91300021fd20ebc22d044a1d3a0e6c39f06f507161d48125031d066e275843681771b1c37983ef04aa096c0cd82c5017506ee4d28424800f07341cb834f0f161bcc49e891f10ea06ec1f883b519b61fd40038912837707140e587f5037624a20e6c979122504762c0821b188a1bb44d2811c837724f448f89e310e904c62dc857a804722a40dd8105004622bc451850d0c5e04c43c2834b18a21d044528401189213ac44e41bb804622bc451824d01be04c6286862f0f0a260c567862a804722bc01188430b8e22a2011c8af1146143412687a7113e2264011858b115203ec3f080df0c561dbc4ad89a512ca2ecc5f081b281f7162c2868c170ede18ac4a4834b0e46257459a4023915e111444e88b1115e))) (q (ReplayFast.packedGroup 6 0x151c00d430f8a9a006a183c53100350c0e296801a860314bc00d42c78976006a14ec51d003507b6324801a83cf079c00d41eb83d6006a0eec64f003506ce326801a82ff07b400d4155803e007400a87268277096c05640ab8a1a2d22024cb551229006e4878049114e00043f8892d02aa223449780ab0036140c28b881504960ea461e8a7b071a19643bd808b1856110a00dc01b125901f64e685b917c50126496890f00fa205428b801b809224ac00d876f02fe2f8a00dc01b106601244958587027618aa03ec155111a02ac0ee81b3040601f20d9c155111a02ac49783a1078a2b6c32c877b01160774155827904fe0a6414e81b30f622aba155c3a106060ab214cc3a103b210041fa8bdc83bb0554446892f01560e841e28adb0cb2308a0dfc299060506ce055808b0742064c0e2802d02be059c05b8adf150505fe2dc892682ab24bc43880ab02aa229c1d5801b106601244958587125a04ec1e5810b007e249c12285b90c5628343b7839112ca2054596862f0802140c1fd819282ab006c41980491256161c496890f027616a44388155102a118437a878482ab00043f883590276006c41980ab020a2cd4493821108ce246a024c0ab125a05fc40a81b30092229c4978105037e22341c5887106b20be40f18973021e140c0aa41bf836605fc40a892f020a02ac143868b049606fc1ec83d7071a10f4554877b045a016c6014049836602ac1f0831506c6012443841bf8156092c32c89e917b62b143bd815f05262a0a0d9c17f121e1fc400088a7102a06fc20081dd125d03ce0288a3101e606ca0eec001131a229a0dfc90f01560a1c0bf87f10002229c1ce8315125e192c20483cb10e105fe496817f07220e5c44688a7125e0f14325847882ff05fc4874185814a0a320bfc13b003605fc3b788d50c5505fe496851717590556496813b003620cc470858b182104ee1a5801b106602ac1a9834f0fe2229c43883ab00920fd418a81dd022e0f244e38ac08093229c05583ab009226d40f7843507c6101463e865108c600fc09d824118bd012645380ab075629b4497401b815601241a5801b102a0b1c3f8815506a221c445382270762299c183830d082609840c281bf0c26107a0aac2c70fe2006c024835110e2229c11c8306809f0c3c18080b680370b1c00d404b8892012a00dc8710fe205cc02480ab06a2229c11383ab17fa006c027802d0ef6039c193404f815601243f88351114e08fc4cf4049925a0554495804f102a0124446839109490556055822702aa229c1b0817f01520dc44978155114e192c024804f01560c3415583ab0056006c0658a088557192c186842103de019c15582670c2a03721b8c92f02aa229c32580ab061a05fc1d58361056a032c015417f925e0554453864b01560dd4093c30d07562582024c155114e02ac1d0804f102a0c34496822717fa0d84077890f024e249c28b817f014e01242068403078a194421c88e1083625b44fb404982aa229c055830d07420d84113812702fe029c0278bfd01a2032c4d782b5055a09fc4978049078a03a4202816d0c2611ac2ea430781562cb45fe404f8156055445383af009e0dc41b0830686e312a40aa88a701560ebc027830d05a610041b0840c809f0dc43f880ab02aa229c0b9830d044e2ff41b080ef165a12a4106899f04c2013c2bb862b0ef219c409a810d13762d32254c0ab02aa229c1138bfd02e62cb4107823910e106161d78401030a2fa21b8cc8d015506460c88371031905560aa82c70fe1129e08989d68907019c41642c7923621c40d0c11b064d02ae0d087f10156229c0aac001121d02ae43880ab058e24ba01ec23b0079042e1218af68157243c085892d10a606843f88001114e120c1c78399111a2054055883302aa249a055cc3f06c202ac0b180490ca105564958579125a214c2e0810b03421fc410888f511860d4c17780790c561e143b187790ede18bc30186c7134a142418285df02aa2e62241c92b090624b4252ca0d124d120e0858211125a24ac42985c1124e18c43c287410c51042e0d087f102160d4c1a8883310e2229c2418320821724ac252810b125a24ac42985c11182243a252c579124d042e0858815165a243c0d087f10002229c533835510e1042e0d087f1125e21c4121890f00022bdc453401b8026006c0858a74892f0d4c114448583de324a210c421080a07bc1ba4291931a0a241858290834321c41ac81a1092e0d120d0c23f1066214c49681a1090a229c1a7892d10a60e54318878b0de6246c4ea8c4e890b121424bc11b123512561ac86a107c60d0a242c3590686120e1e5892e88ff0d7c00682e900da10ca23dc23f06b629fc1f1831c88f30294320447586060fd414d815f038911ce28b8479077911c628b8ba8889b1134234c1dd0615045612d811488cf160408d8c49068a13ac11888e10d8a095222dc0a50c7d1166127821688a30ee40de83f0889f0db41be444d888a10141e3843488930c7403383e2888b0d74203840d063e0f8a221c37b04f202da21fc407059606a406b80b6835f006c13d824b035d0ca6143832882ff0db405b87830805003e007817e80fb003c03e4077801e01da0e2c00f038904960078124887b003c5f24059801e016219ac00f066905a600781688873003c58e415d801e057217ec00f05f910de0078b6c886b) (q (ReplayFast.packedGroup 6 0xed404f89170756022444486310efe1b6423580cb06ea2462235c97b05610f260828a2e85a72e6c48c41ab83560b4a04fc91712320f24451809f10d9119604b886c87930224444838b0792245431887851306117e488845d90da15e45068bd506960d44417890d0fda08fc50943c9879224640528bf71219025e1d88355012d022648c80890c86115e1ea886c889b0dcc311432d83c207d405b40899232113431e808881d316e45bf87850c5d02261d2837d15b618e4044822d0efa03ac1964089874a0df427f837b04fe20240d88279016e022456d80e902da1df405a809d08ba123c55c40e9874a0df40d8891708ae228c0748163067220441a5886d18fe1fb4004830112190cb6436832d068511761d280b50cb2124c3be822d0569115e1d283f5078a2e44202444d976e21b220ec4970fd90f262e985d110110b4e16980b6854b165426a41a78602190a0c8c3090c4902d612583a9013a06441728ceb0efa08b405a808b02be0f240d382b5055a124413c82a501a202da0d3c3b3083a069a1e4c3a9101220a456283b3055901ce1498073185d0b96125818d0326058c60c419182ce0642117c22f124a07c41ac811b0c3503ee07d84450ff624dc2c08bd5116207cc117c92508ce113207dc4450ff621ec492835902361e344758c0b11620a1417280fb020e059602d814681f7249443d811b12320d6451a83c917fe1e3447582ff1426093444d80ff01da05940b78a67045e03ec49b416582ca2b8c24d8936889b21ec1ac8a130236312457780ff113511161a986e7126d11061d6817f07f110de122803e884707740fa81e10991107e24085ce84d3108c37d8268843f07b416f837307de0c1c10f440f90f621bc147c30103da0a3a05dc6f9084502e605c80bb111102e648b829d094a140c0b980b9083e213a05dc7ed081e0e9c48b834f0fda041414e84a50a0605cc1268339042224445fd841f109e0bac1ca85c70a3218dc05d878a8173245c3f6840f072a0bac3db834f0c661e2c379871f18422d041dc886d1232074c05c82f8883f140c126841f11120e2c5fd834f1821107e1258c5b0efa08b43f68b35081f0d6443640f382261732012c02501e502ee01280ba87ef009458a436f804a25620e9c02503a50bee0128992856700942324277804a1a0a134c0250e19084e0128a0e841b07d41f14187816223620c2c44d088905c6042836c809f092c20f840307920f8c04282ad04fa17542358493009d025e207803d880e10341e483f480530404084810500521d9401e8827065e22a406f80230b022734077886112b6134c45882fb08360c0404b889c809f05c40c7403d820a00a40aa810102121d941d8803d0bf2092c112823b15ae083c13b88b1114a21841ab8327177610dc027805d00b2021406885d508d6124c589403d915a00f44584029820a055400087f9005216ac0828001021204043b5824b0fbe08943ee8243041e09a40c283b5042506161c586310efe1b641b74029820a000408481010ed61fec0148185009e0cbc3ee83dd1451061600081050ff21f7400081050fb20d3c01482df021204043b5824b0fbe08941d8838b030a0fbc1fb83b50372000c0c382b3041a084e1978340830b000412587df07161bb44b2863315d6140c1218003041e035c0ed8277016d00a60828001021204043b5824b044a1fec1d882af056a289413b827d030e084c014805882ab1f6c0008842828718dc1088c1c815710541f1823d007d02861ab8223047228a45dd83e3085201ac12f409f86aa0eac217402591da241447c80251202128c2bc87690e7623c405584cd09c6106c04b88da804b242447c802511b623b420d88f10142027c16380a502860c045fb828f02a9028605088f9028623b424f849d004a242446d80a50afe106c65887e2814323e40a188ed093e12742bb823311b6106c220809f0e06256c26687e3099e24242d58503014a12d431183b30c89027e48288ed09421274286853e812f096c22484da804b08cc22f845d08ae028404f8097121206140124159934a15920a1c15911b6241447684a1093a2424265850d0eba050c32589010b7223e20a1c4cb08be025c050809f08ae1174012825b1212050c25f44cb88be025c050809f08ae1174012825b10d224244768449099a06cc56584ca82b323b422f845d08ae028404f809702b21334484802510d206cc44f80010fd2119c1ac811b1536312417f81070e4d0566476890501561cdc4ad850d08be117422b80a1013e025c4a4815889c724142dc86d709472414251849d0b7215e430044cd88be117422b80a1013e025c266890889c30d4c51844df8966036425544d5873a189a266c3010049132e44f80010fd1132605b830b04b21892002c24d00090486072812086cf0d6465d404b86ce012a226c35d089911461c48450898f06ac3e5448586ce121208ac4eb0229130e29d865083ef14ec0fb41fb8a7607ea260c53b0a3d12fe29d8656897b14ec26441f98a7607e225dc53b0a71006e2ac801a896f154c00d44b58aae006a259c555003512ae2a8801a8953156c00d41f183e2006a0fac1f50035076e0ed801a83bf077c00d41e183c2006a252c51b003507ce0f9801a88cf13a400d444989ce006a221c4ed003510f62a5801a8873153c00d4421898e006a1d7c4c300350e76260801a86e3) (ReplayFast.packedGroup 6 0xe141908341104209141a9885d04d6216432580a504ca191411d8527163d09ae2c38c1084cb029418581b50c8908ae214822a84bf07b4135415582aa213a09dc249027505560aa825e829f110c0a7426399b621420aac155052a214212fc1551086212412f882104c6302c3b7885b10aa143460b426390a20d640ea8a13020e03fc121872e84bf02a40aa422b836608aa11dc1dd04570cb420542138b8e297a102c4c50071080e2ee84ee83bf15dc19b8ae4838b24640e2893683ab0d642338c48825f0d3c097414f867a0b5c05b8047029d071641e81c511d60754275892483ab0d640ea82ff18d606fa0eac11b124907161178c0b0ede305c2868942837f0d6462341ad86b2263c48c8359022e0d0c1ac898f022e06b417f892518d60a5460a88eb06720e1449b849b128506b61ac898f045d068e118856c83430a2c57540a9834202a20a7c1f1029d02a605481a3049e24820d1c04b03462144452891d015215dc492835f047e0b7444585bd05821774648876112ca016449141a3847e24941af856d090620b45dd8a2b00ba1d4a054c0a90866098a054c35f047e068c2b68c36813f13ec25d4017802e266a025c35f047e0bf4025825f00ce0a12025c2fd009608fc1af828501520c8404f82230456284c1e583e90bee0b020cbc35f047e284c490418f83e2077c05b418187aa2f6a07ec3a901fa19641c683d707b2078c554413b847604ea0b8c39d0951056e2218ac6824b295440b411d873a1872011c023100902ae055839f02b502ae279887c8143265c3f083610fb1023e0ee81f3081501de40f83cb064100b63308800801f092c007846d08ee09fc62d873d011608b4155400f874201dc23a80a1001e00b41768167038a0214227402d8496023c0c7816302be1cf401a8265005a0ad413c848d01ba02da050c07704962f3c092818102c6304c14c40778742065c092807709260bb427d80a10a0205c40c440a18496023203bc197024a092c1d0807704060db408e837f0536028203bc3e10156065c1d0837f054201da0cbc167035a0bb203bc3a1037e01dc0cb8402835b092c0b1829f0e79065e1958188823b092c15a808b0cb21cf206bc0fb1285032610e8af48157092c458836d010a0f0420083c307ea0e84055837902c6059c39e826505d902ae12588b1074202860468188809f035c3fd804f00022462027c87b06ae035c4588197075a246420981ad128624dc44b811d14ce03bc046810114b202845148239015623ac1fe83ff04be106c2bf80c90d3e08140ea81dd0f0a013c109411d916221ec0cb81ad112e246449b894306ae0844113885d0b8e01643c287210e82047454688eb08f625020cbc8b11286065c43d827186ae0efc18e4197903e225c06b87fb032e2462109c05910b9050e0a1856283ff08fc5dd82e883ef171c4a141c98afe298208ec57f0836171c1c78a390ace11c4077821114ce207a06bc36510f608fc5098924813f03fc089849480930c0c22d403d807a213c4888049122e047445180d71232027c3f68005092e20ba04fc911023a228c48b803d109e012406b8229105e0d9404f886c823b047448c41bd83761dba08ec11d122e0124488803d109e06f418d841d105d06f60528911109e1074417824f04e21eb42ec82d910d90476436836300920a1418f81ef15da246206bc34b069e0d4441787ed10da2464067c98f064e046c23f4059871e18c2024c86d00b2222401e8049019e0efc1aa8b39080e131c06b842906460b2c1a040cf922a244401e884f1146047441780790f0a033a08ec059023a2222067cb67122d012602c8889122a244401e884f0f6e0e9c1cf89171022228c02480cf105e047619083d51231033e2bc85bd037604741a786ed0ec206f40e48c4f0c060b241094059922a244401e884f00b207dc1c28579019d07de4368915105e01641c28911007a213c190891700621e144c1845d11460f2c48c409f847e284c486409d8662099a02cc911122a016404f809c819f12bc48b409f813e24641e5886c813f00f4427809f105e086c48b803116fe1e1204fc361080a101c0f08428813b2454451803d109e0e1c488891700621e144c1845c80b324544888579007a213c2de8059013a228c02483871232027c0e5891709de2c8c1f9409f9022027c417834f00f2243443686ef19b60ed4387409f820a0d9419c8c3903fe21b204ec05901132464436819d1219016648a89110af200f442787ed00b2204404e88a312320224436409d870e09d2044c489079610dc20040598fda24544888579007a213c0b98a5111462464436835509120f2c5cd840501ae07da01ec91710da01641d58355007a0abc48c405991460b1c1d8886d013e16ac044836b12320294144847906e60cd422683db019e166c21080d900b20ac423b827d098202740c942c79022027c1b5886d013e16ac48c80a50c7e149c4078303060e113421082c710120e6c1704375844e0d5c11f824f06220982169c1e103ea0fd41ba8404855f0f2c5cd83f50809027e0448889122e0b4c451838b0c621e144c1809f08be245204fc2af105e027c48c80a505e90abe0448889122e0b4c451838b0c621e144c1824d069e2fec31541ab856a0abc06581aa85a70eac5c8846507ea21b4169803c88cb245c5c883ab01122224202840d08d60e44232881088d7)))) (q (q (ReplayFast.packedGroup 6 0xa1c4af405d80ba0552087c10f02a9039614380e482430a1c090409b8136055219fcbcb02a90a4e149815480830a1c020433d93920552110c22102a90cde4b981548497092c0aa433595b60552198ca2b02a90cbe4f48154864b0a1c192432b850e1952191c48702a90c761fd8154862f0a1c5bc431590520552189c3f502a90c465698154861b0f940aa42fd954a0552176c37302a90ba6561815485bb1a9c0aa42d5933e0552042c08502a902060408154854f0a9c0aa42bd862e055213ec27d02a9022e045815484f709ec0aa42b5861a0552141c2870505082e105815485630ac40aa42ad856a0552150c5d102a90a061d28154844b08940aa422d845a0552117c31102a9089e113815482170ea40aa402187620552008c9150022008449f87f7045e1dbc14088ad10ee259408581d5124108be150822f11590a860cb883915ca2f52117c877045e06744904021804222b4140c2810fed0a5e01d876e8503248443b819d128100ee286898a804324fc28687f7032e20e44a0809117aa1dbc4ad8965021624cc13c815516420e5c1c5881b1126092c07e8021045a022c2678419083600ec03188e684f30d3c114410b820a32ca048c19713b10046008893e80a7014c5c24011832e20e41a98ae50c5624543b7895b00220ef440d4011922a0004456887704f205544a083ab06aa0f2c2318af702160914150871d080200445cf80eb0122100a13cc1971072125c499425787aa0c72109c399042508ae0d9835b07962e941158642832f25040cb87f7122a00044568257079621da12bc32110ed065e0cb8876841f09e40aa416d855a05520b5c8610152209a015c3630055036e1d58154812b05ac0b6407585de1ae2009c39d0466108a006c23f0492276a005c7f90ff6004c3fb80a50fde1fb400587e107960d5401f864b13ba0d0c218806f0a4e09940dc850d1785002e3f687ef00261fdc3fd80a500721f9c00587d9001a02545ea87790ede1bcc4ad8075051e07b40378bb717ee0ed41cd87df17ea1c3c041c59b02a901d628689490fe501be0f683010c8900e6119828c80271fbc3fd80130fce00e418087f90fda11bc3f940398ff200e43fd83d50fbe0f2c3f0838b00261f9c3f680750fe500e63fd864706421f6400987e70fde1fec00685dd04a600e425880830fc20d5420a87f901b61d844b2806f02aa1704317811f8a1a1fb2037c7ef06aa2b843fd810b0ed60c843ec800d075608b419f833900de047a06dca370c01020e6058a790b1100e63fd85dd06421f6400680390c85017e2818c10807306cc3fc87e117aa0bdc3ba86b7146e180a009c0db0026020c12287fb0fde00e43ec800d0502017c14b820f198d017e122825b08920af419e8cc70c8e017c1d7825708a50a0606d8013010609143fd87ef00721f6400683010a6e02dc107c05f023f1fe43f687f30a1a16e431787850e421d0453184cf0746158c077841902aa084463640db8fe61fbc06d84490fda1fec01c800d041e1dac08f87f90a1a16e43178785130618ac1a5846301bd083e3f787fb00721f6412d800d0216090c3f080df04320bdc31585dd0eea1adc107860281b71fec3f780390fb2096c00682810ed6042c12182190fc2177417b87f3041e180c06d8760841f16e43fc40db801a1fec3f780390fb20a043b5810b0fc2096c12182190bba1fcc03f8155044a083c13d87df12ca1fe41c58a5480ff01e403f408381b61fec3f780390fb22bdc3f980df001a1dac041822d02aa09ae1d189a51399036e3fd87ef00722bdc3f080df001a047c1408a9d08921f7c16e862a81071fbc12d82190ff61fbc01c87d915ee1f8412d82d50bf2094c04183b507aa1f7c3fc838b025d020e57b83410692331c041864309b612fc224408380be14cc5fa8083084e0cbc01d403984b60d5c11f813b049209ac06d8a4313b600e43b5400d801a32f43fb400d8fde003412d87e70afe1fca006c7fb001a1fcc2c087d885c3259465a42dd8fda1dbc4b282dd15d61fe216ec38b0ff10b6625885b90f010afe30482bf0c010b2e262806908a90a661ce8298812306241fa80cd01210a463258290858f007c00a801d082d0b0600087f2855f1fbc000890c85570f9c1f684c085431c745988020853f0e6452f429b8b82180a0b2c11b020a059214cc18f00350a2e2888b5285131434317427f80ae160c20d831284570c1c1154275862a0552135c39b0681031606283f680ef01dc40042638b8e016211dc54509ea150a0d8c44303e605420d3c4ff036212ea0aac83f02aa0d5442e81550796069c13187da834f05541e5846304d606cc01f8265170e213c07c8855034e212411d8211109e15fc526426b834e2124427815510ba0f2c01f846310b609ac13288550c9611bc42c426b82aa21741e58463021a09ac3ed81a71092213c5c380f90f2a0c74410426b90ba05541e58262840b162c1a98b62834f214413581a7047608444278ae1010e1cbc12d82bb10420d041a18245198e215442d850d01d2216411982048337011c0cd41a7834e09ae1358154834f21440aa885d0366069a0f0c1dd080e0784202423b82aa08ec135c3cb10b9099621f8404835306a405b41e183c20c2a11dc85b0476215419c80ef10ba213c0aa842f0366192c42c85b9136508ee11d87db146a214211dc34302aa216c4278b870a2e) (q (ReplayFast.packedGroup 6 0x9140d440fb84621492079c467096d035e17583171159008e0118826812b025441340c5818a209c1aa8822819f0e3c57540c5812a1f62037c06f105d028e4ea883080df028c00087d910620314009810510460d640378c48818b20c4051883b0a2e03143c28978818b1c8400087d9104613441ac806f1945028e1c28827075a20ec0098b7d0fb2209c03dc07b001d025e185808e80f720c40ce882280df20bc018800f00de004c0a2807b10620be4509816504861cd203dc83b00aa15b417c8069105620d441885e30836119c14b862a806320c441a83e101be325441d80310696119c275811b105e1434415841b001e275c412838b034101be418846709d6046c417850f1056003c4eb8825071220d420d807a806f084451d8c80806332541f080df035a0d2c018806f006e011c12280f306821cd416d826d0896086201bc06f192a0f8406f834b029a00da037c34b192a0f8403780de80f7068441d4031992a0f8406f834b0062053401b806f820e312441840378e6a0bfc08d8830806332541f080df069600c417c800e806332541f080df0696016c01881bf1892044c219873504860444007403181fe04f417f8734800f0f842bb85790afe0dd4415839d104620ec00781ed000e00c403d882505be098c3c586f300de0d2c06f82f9088607c406982cb095200dc0a8406f90761c7c1da806f10610256000882e80f70e7412f40498092003a03bc2c510dd01860f3801280a30b340a5401789d60182007c0171162003c43d404f82fe004a007c04f107a003c48c4017809e246400087fb038a21ea007c937128603ec3b7896506aa16040de80db001e250413a80510ff60db40c281dd04fa07941ff8435007e31f416e8241002d003e4a180fb0b0206f43b785f90b72003c009851717c5003e06d894301f61dbc4b28097001e130c0bf862f0a06000c1e481050639010e2de821b0ef21dbc36389a501460c142ef8b77040208da018c579014a0dd2015c3910c65004e4088013069600ac4018031100a0d3c40f87fd04ae2002018c0310fae00ac4018013069620041cf83bf179227441428c7d048a090c08b837b03de2af4141830c806300ac401801300020d4c40287fd04e22002015c013103a010c01887d702aa0d4c015403180622002021c801103e004c01887d700020d4c402822b0ff900c640f8013006220141a780a90ff900c60ce8812805701dc3fe40138062207c015880500021f5c0098803012a2002009c02b100a280c3b78965103a004c1c5812480572074501876f12ca010c062862f0a0600c4067802b03662e1c03b87fd000601ec169402b836607cc01540c5903a2cec009404380622e1c501876f103a004c5f8820f018a010a067ca030ede207400980c5967602fa021c3c503660cb4321804305f901ee1aa88008063280c3b789650026207440f87b5100a207400989650062200c2e0839f078a01ec05f81b280c30924036813b022a0faa021c3070625004e021880500021f5c40d80130ffa0d9440f80cf1001010e40d881f0c9611e41e58800804b041c03081508027206c009834b069e0d4c40287d710020a1418f81ef15da207a009c8170b02010c501876f12ca26944ad87790ce2206c40e88070f26031406b81b903e6004c3eb80251015035e0ee80d701b60fe440040d78b02280c3b781bb1039031650180430ede206c40f881d0a1a0a4460b880a8087201440b881d14061dbc2c081bb01ae010c00087d7018a200206bc81d14061dbc40d88170b0206ec40f80a500021f5c3bc86f3164207b410f881317ee0a3c06b8abf0de1035e0f6806f08ce0c041da8a07096501561ac8054818b025440f40c186b202a40d68cdb029e284a04ac3d519b20d641978c7d066a0db44c78094811b16e452a874307bd014649b820b00a20e6c0e888b1128606e42c084450ede269443d842506aa09d4046405192860304028839b01ae1ddc39d876f12ca14442a284810c5d030648c839b01ae1dbc4b289430a1a04dc49b40518bf20e6c0fb80d70eee1cec3b7896512b61de43638671009e20f41a988d70fa60e8448c8051128614342a28be106de0314060862e818b14341a98581182e085406240d7809e035c41e43a183ee0e6c027883d10f6250c222876f12b6249448c800100322c1c45880ef103e09d41aa8a67012e0234112822d07fe2b8439e41f7926e07dc1cd8943009e20f4222876f017e24621cdc919000222c40ee839b103e110443d439b809e20f44a1844507a21dba1c3c39908e10dfe054886e86f31fe4158c001122d09f657681dd011a082e027883c811b250c07d876f12ca0de420183c707c60efc44b8bd1103e2464575850d071e18bc04285ab04160ac4236847704fa1304046819286f303ec3b78965070a18cc28983ad103d0dd60cb8838802b007c00a4037806e10aa1a3c579050e004207ac0f509a10b06430886d02c300043ee41558002058200ec1551221005600e8015068e1daa0aac2c1115100a62308029100900ae015815485a70b4c0aa400f801e055205ac0b502a90dce226815481fb03f40aa42e585ca055204bc09702a901ce0398154850f0dd40aa421f843e05520d5c1ab02a900161438004830f0a1c0c3436d89ba05520d7c1af02a9049e093815485730ae40aa42f585ea055203dc28700f503c614380f08693) (ReplayFast.packedGroup 6 0x295c02f41ed87c200744398359126a0e141cb838b06da0b5c4478225032607b216dc16d0aee295c1ce80a50c49083e107887285af008416a8338841f0f8400e8935041e223c1c582d7076a0b6c647812f10690b6e1f083b507160074002851700561e2c37980a900621f9441a42d787c2007466d891c841f0f8400e828110e60d640c9836d066a07b663e874882bf07b40af41ef83de083a16ac1050039057e66c815f06f907760f981dd00350b4e0d58200859b054415042cb815221e208cc46703ee04620a0c14103c6186a163c105067103de07b8a190c550a8e43c838f10bd020600f8328805f0204249848b005e0ab2150c0a5030a080214ec0db15fa0ce214cc1ab0366102a149c0310c550a460d5828f99b6248a107c20f06f509b623e817e83f7088c64b4191803e006c0d08622829f059400d40b1814a05b4057c10f1245007e052816d021e05b41478191073a05b4249892315220a8400f88a5072a02c40fd80af106102c60b680b103ee053c157425f83fe07dc1854191814a06440b6810f123906460b6825f0afe295c05281911055097e12f816d014a043c46f425f82da16ac281813d827a00f210cc8e9126a245c2bf813d88361ab2087c165041902be2498b250b4605b42d58503041a08040b283b517821bb400f810f1149007e057824f03ba0294249813d164a0a4400f804903e30b1c10c413d827a02bc127861703ba0294249847703e2148c100801f0676078209ec1dd014a0e74119825f0c4902be052813d06aa0a4c00f80ae827b07741f080a5092617e4136862504ea03c42918217027a0d32136c1dd0926186421c81e104da0c8a149c1dd014a124c1b0831b03c21894291843908ee2c94191408f86c6023a148c0db02790a3e27d820c83c3013c10b840c82a3079c0f080b6828f05440a3846702510a0e05a87dc8323093c106820106e206dc0c8427d82da0832138cc77115d0986127823f04c1005600a8af284db03c42914269820a09960ea88a484c706ac105425f814a061412f401f814a061400f8abf04bf0c2c0f38200803f02940c28201041a078427d8247003e13ec260840e825b08cc0964257915216e4237841b04ae0d2c452813110c21d143a087250f0a28e431880ef070a075419c80df187608fc52142579152106c2dc857f02fa18aa129c237010a053208ec233023909460c98200835f336413d81af02ce0e02125c1a7041509060c9800e839b058c19f410383be0732031c063020605420f8c1f1041a08640b2843281bb021406e4237821204043b2409987320262115c4b309be076c05b41fb861233920fcc2a106e505ce0b981fa831305cc0fc416f82e605ba009c1890025062e0c58012831b063400940218042004a0edc1db002507ae0f5801284530a74009421f894a004a0ecc1d90025021604280128207040c00941098212004a0f4c1e90025078e0f1801283cb07940094217875a004a080c10100250416082801282cf059c00941838306004a0afc15f0025058e0b18012801f191c007420d8c7e003a105c643001d0806320800e83ff191400741f7860e003a0d9c1b3001d07c6128800e83df0f5c00741ed87b2003a0f3c3cf001d07861e6800e83bf0f6c00741d187ba003a0e2c253001d06f61e2800e83570f2c00741a98bce003a052c0a5001d068631e800e833b18e4007419387aa003a0c2c64b001d05ee2c3817a83030d445bd417f882209a2003c581000d01d62be8074829f110c14c413f86ae07fa087c34f189d042e140836681fb089c0a7402586ca009205ec1df001d02e61d981aa816b0d444304031869e00c2053c0051145022e181800e80cf0d5401f8265068500261d38012800b00244888005105e0d3c1148916800b21b4004800f0152001202dc96516cd00163f68351000900261f080090fda019c417805b0022029c009891706d600f408284bf03ce02e4085838b011621b2053c05b0022019c41780090fda003c48b836b072e21b41ac808b11120a041ea84a7066a0db43be408b869e29ac3c586f3121a27543f2405b80ce20bc1a78bfb001e016c009803d03da245c039c3970a26304202dc067105e2fec00487ed001e016c1a7800f1112245c1c5886d020a0d6417c81e300be043a02dc03d03da008408280fd049605fc3be838d07b2016c045822d066e0a4c54b406780121fb4007886d06be08fc416856d014e019c198805d0ef9002648b835112220024008807311120e2c5064073807a0f8425f828100e60dec05e8bdb016a0c5205ec01100260e5c4368321105e04fc15140b5853a02d2039c457001d002601e8351001e07b40048013017a2224039886c82ff092c05a80210cb22ab41be877d0982057c1494073849600841ea818107a61964039877c817b00f400781ed03a20d441c580bd07e21bbc436898302fd02f61c5891106a200f400781ed0012004c01081d111761edc1dc83b710da05fc3bc876f0de619c44b28b5914ba1f345eb82fb16e202f4417813901de026a0bfc62b050e2fea0b6c1ed001d042e444810b05c90596180800e82ab003c48e819d10e5053e06d82b502d901a62218068829b064c009406980d207c40a8414b87162baa0a2c25905ae085a09ec35503ba0fe410681e082771314603412582261d2208ac2d5056a288c0b6411186f222ba083c3410686))) (q (q (ReplayFast.packedGroup 6 0xc406f826918a1001e0038015008b02543ec4015800e001400a804504f21fe4029c001014d011645780070fc2001400a80b102da17e405380a5008a2274119828d114901162e385810436015c20d8567027a1d1c3a28b190a2a1b1c382804500a6111c37f8719097102c606b88ad0b02086c5bf87630536010e021862a802b001c00a80af814e000404940ad92ca25d2049c00b0581005600388af012600540b680a5015a076c0f580b7114a21840b281df03fd00560b6821f045200540d4810f1149024e0038005115a029c01085b90b0218ac3b7896517c6140c0498211015a076c0f580b703de21f4014833906d2077c0e28201061e003a056c021000606bc12980c2812716042dc8047812618aa003c0071076001c058804680ff05944914047808e001c457893f000a160403f80430525011e003883b000e029c058804680b702940574047800e22bc0088047009321e40608922808f008408282f7000a1604030859711d20a4c3bc876f0eee1dd4363895b0e0a1adc023821106720d6443c40478836160412a8231099e02b412e8503086612b40b280f2800f00140a78047000e18ac02d876e808f029c023804900c20084082882306b206b419c80ed1901024e5fc876e8093011c0a78005105615fc315876f134a024c0b681c90b56041402488250716208c3b881ad0a060294100820d06e610f40694093800a106c4d281310021011e0a78061012605b40598443073a12a400d801f03ee0bb41b98259008e037405b40b3800a16040308105004203a4108821506720d6409485b30b8a157c024886310be0e2c5ea877107761db43bc850305661b64379818d0d922d040a980b2825300142c08bd50ede2594535804910bd03a6082800501d2160420d8bd502b21dba074c86703aa237a024c0a5004205b40f781af04a20ae406182470092020c0f84093800a16040a7806100220bdc2dc81550886041401080e904220ce41ac8093029a0214061885f0716296c256886f02ca12da061c02102ad024e082802106720d643cf85b905ee16040958503043e08a4585812910be29ac1c58a5b0efe1e2c28c86d90de6030c5a0809303a504a6082802106720d64221806103de057c0e68047029204a40b2825b09b503a601085b905ee16040748b7f0a061e143b1814d14d6182404284ad096e07dc0b280b703de222a0aac005020a00840aa821106720d6443385b90b02106c0be8bd482ab00842dc80e916fe140c3c2814d14d602140aa888302af07bc0af80b682ab16e42c08a3f0e7e2f520a7c10504ca2182096c185025a0b320a0c1ab06b629bc1964103803e12aa019c1b3009e06ac1ad840b006610a207fc31b049e06cc08140eb83260ba2017c085029a004c0b3816309820c44017827b0555039e206840703ce0c4a069c1b700c2022c0ef80b7010a035455d818a800b001449a40cf86160652038c0d300e101460f9844300a206c2043c191095100760c281ff03ee025a002c005115200740aa87f2806b12d400f8622806707dc105401d800a22a45ad8005115200740d98033003a00144548185006a0ce406d821715160a7c488403590e6001445481ab007e090c4398005115206ac1a180ef021a2ee40e3803506a603fa01aca1b019d00ce4398005115200cc01a81ab0686021c0738748806721cc0198353106a001445480bd83560c82019c0bd10e6007409580cf0ede2594019822d0e9221cc00288a903562b8448e40cf90e6007400288a90c5606140d5832115ca20d2019c0051152050410b8911019e223c0fe8bc913a2284419582d1162e03ac0b3846d07d21054260803303d2053205ec873000a22a41128223041220d405e83530c561dbc4b28911019e2f244474141800a22a4289815715f104960a88402820702943128421059900764398005115206ac00e80ff864220d2033c20303fd007600288a90356019c00e80db070a03fc00288a9035600fc122832d05320b7c08181ff0bba02944998a8b09dd040e0b2891c81ff2b9416d80a504bd019e00288a9003a085c1c28513038e1e44293826310e5018e0d58066803b0074439402b83ea1aba00ec0051152019c00281ab115100160158063000a24d428b83930c661e2c379887307c2007448e80a919b620d40188c5280d3064c1a1406387c2007403180a910e5018e41a806314ae0f8416a802b10e624d41ca8031000a041c0ea891c80c724441f082d5005621cc0d6806301fe24d41ca8031020d018e1ac806900c6040c05b411383be0d02031c0610886018a083c50d18210026004819304820dec020c041068103fe41a83e110e606b41ac82d515ca0294137805f00c613ac48e40ed86b215b402a8245008d018e1ac81bf00c6049202fc1e3016e077c083402b926a0f84002801d041e24cc439805f00420a0428b888f00561e2c3798287006206b448e8cdb076a077c5b780b702da063c2108467029d017e1f0801d10e60d64002893500be03b419c80ef01fe1e14230888f032631fa07fc721141503b6002893500be145c1f0801d10e60d641b6820f1266089c1128031035a1d2407f8c7d02260ed40c980a501da223c0b7802b09fe1e2c13e86f318b9017e1f0801d10e60d641b681ed041e24cc49a82d5191e0b5c0188835035a0894176874918fa044c0ef81bf016e050404288b3029a) (ReplayFast.packedGroup 6 0x64c66d88a4805f11841c8878509361c8444e8a63114a03bc08d84eb037d006e4308c95000a0004430801b104621e400880a70b0209e4315876f12ca00bc019ca77005500be3b789650296217a015c021018606bc15e802f02020424082876a80370014000882310c2029c43c800d8afa16e414980bf0edd000e00285790121000600081b30006006c1ad814105320034214401b90f2000c000801b00660d6c0a08299056a0c6c01581968037006c00081b300e100ae1cc80050b7215e400d8003000206cc20582df085207dc033401b8006000400d80ff032d006e02c802b073200142e38035000205440fa81ab036615e4437801b08ce112401e829f070e1f9a00dc4df0036140c25686370f0e1adc30085dd041900d60278000805700040a881b3000600d40154059800206cc001803503ce10a40f0403580020d84001402b81b600aa001c0010366000c01a826310f100d603f8003800206cc0018007904601bc0314003800600040d9805904c6000c0028001006a001c0b282a1124101660008005036601c401ac0070366079c0a881f5009e004421080a5061600d2027c1ab009d001e10d81b316fe1d8c03a85dd0402171c10d8b7f0f0a01640de81ab10bd000e00180010366005c4114003800206cc0018017000206cc00380718416013e0b2886e800f00040d981e702a20c4c0fa88770842001c0528034800f108404581a1010607e45854003800a16e400380010366000c0388353000a160400081b3009e0b7c18981f70c5607fc58187748007001c1a980050b0204ac00189cc80e300f4030c3530b02145c03e4003800a16e4000815103ea06f40568002800f000400380518ff201261488878800f001c00ec00b0fb9001e00081b303e6001c41181ab06ba01bc20340078002014400285810092001c038801d06ba1aac08b8097002100760d9887700c20d8c0478097003a07dc30881dc80e316042e381b305de06ec3b086030bba07fc0b282d310dd001e0248051000207cc0d9800706aa085c2034049800a014410d8581000206cc0de81ab0546001c0308049011a21da030c443007a0e1c4334051800206cc02880170fb9013e0278b870811014602880008093079c185804880a3036c0d981f306c6039a024c1f3036605442108086802f036c031400d83ee098a003c217009e04141b1833903c201442038349182a01c40a34001801a029c000800700160582003c049014e001c1658005001a01a4003806108ce059454d80a910ce318c00b4069872a171c2bf841b137a18c2030c37f000d0176052824f0c49012600680a7000201240058161014d01260028007001a0b2c02e80a902ca119c54d80a7009205b40cb85b9004a0e5c28b86370f0a1d0411081c900c10126054846702ca029c0348197045e0204012851710ce15fc09e85ab009102061ce8103054901a605385790b7201a40128517027901a60b28467153602a4110806190ce005e1b2801680bb0dfc1574025844e0d9400ac021058d003600680b3002a001405388af04261f82006c0a710c200540038005115e00940b681970af2095c44e88a502ca112463a805d069630ec020805b001a02da02ec62b0ede0d5c4b28009024101160c983570156255c034404183a22b52012c0a7008222b44578861002a001c00288a502ca011444e8595073a112401284aa808b05942e3857f027a08fc1938321014a140c22c84d903be08aa020c8af10c2005400385f904ae2274020834b114a05942248c751876092411f832103be0c92020c0050af221840598015000e18ac3b7835712ca04840348041008a0022012c015043e08a40408af30352187200bc06d0886092400b825b051a099c0128119059d005600a88ae80b708f4089404582ca2c5a00ac007008a005445680b3050e0a0a00ac005000e029c00a824d00ae05ac3f040578b7211ca022c007008a029c00a8517000a15e403e4029849a05aa00ac0a7000e093400280150696089c0108339005203bc11b828304720d041a28b0f1776007c0ef8cc700ba1e14035872114722272024c0a505e900560038015008b22b41438860805304144cb8338802b029c003800504ae15e4010862b0ede259400f809b0029007e11b8029035e21f200ac89d058209340308105132e056a003c015008a005441d8015104e001c0538005003e05b40248374803f145c1cb8005006201241ba80570afe007c415405780623042024c3970062283200ac015014e00040498015069e029c00a800700b605b400280b10022015c024800500ae15f4149876f12b6030409783b519b621e2060c8e90836133c0ba8a388163015c491405b802a001c05880c100b60042060c9230182059409783b5041503061c48165112a082c0c9887881630014053801500ae001a00fc39d014a08cc08e86250b56007c16f8519037202c202bc3970a2e1604608404184a2064c0208382802b015c1a58c5101be2294233801480af22bc002800701661f8405385810a2e03e403e88ad02da22940b28057113a1124060405782ca015c60b86990e0604d42168ae68183160403e88ad114a030444e839d003606e431587790ce2316409940c184fe305c2568699003606e427040b3914a119c4308359002b284c62482431849001e00380150062209a00ac015000d02c62218170802b)) (q (ReplayFast.packedGroup 6 0x340528185000221e40d5806306aa0d0c0ff8217036a143c185812d043100c6024800c803f0614119813b0599001e0068001000a007c41d85c7000e0dd40018031018a20bc0378831051226cc411878501de06ac3a0833915c200da018c00d003e01ea003c185000d009e00d87d8803f001401383750b7a00c400680bd003e00bc436829f0fb900be05e8878804f00bc006401f8062003405e80050002009c1ba80030b7a0b2c1cc851310da11bc00f8bae804f00341b08185014a093c18d801b0c4a0b3406c80d5013a009a018c00d017a0d84016402f86c20614052824f0636189416680d901aa10341998266805716042e380790ec6010c0bd4029905e012c4364027801a00040c2824f014a0c6c02e87ad025a187c20584bd01e2079c3508485041a135c25d4025842e0d840128319085205440ec8406804b085c010c405081a07a40a8401b8036101423484068037079c0678150801b0084012801b000200343f088af0132029a006c00d00520086012801b001a00040028027004215e4528802b0fce0b643fc402b85e615e42de80a910ce1a3c0534021804e0004012801b0726072c0068005032e00ac017857f049e029401085ab0b92171c2da87cf11a609c43158a490ef21ddc16f82e305e21bcc39d862118c212b42a1823b034a0bea010c02106a200c2010c57f0c561de43b786f312ca318401083b5064221e2017c8e9046a1f9a015c0050036003401780a7004a00042878005001a006c013821900d200ca013c001000a009400d80270af20bcc528803500561fe201ac027004a006c0068001000a029c2bc85bd0a1e1ab420c80a900ed009e0578027001900be2e382ca804f01b40cb80a5005d009601380af004a0b2c0064025801a001400d8025032e009c05380690066029401c837e806702a4433402f807204fc4374027801a00940cb801b0002001401388af0b8e029c286802f0c6e1e14390874110c20d5c02d80330afe04fc11f889d00d62eec05b4033814e21841ab850d0ac625244528211113a01040ae402f915e0e141c780e510c20d5c022819302f228a461d82370671009e014800c804b001400d8001004a009c1bc857905e600ae1ca81810125009e00688af0056029a012c0010036001400680290596029c2bc85bd072a01a42868baf0152007e4378419005d006e00d8053001a007c16587f8803f006c0068001000a009c00f40218a260e5c31b401f832e029c00f85ab004a00842bf834700650096113822f0696009401a82830fce05a42ca81d103f6099c1a18065166d00d619e828710cd00961a582270a1a08bc4a482610e421f743c28a77004900861138197045e18ac3b78965029601cc01280210fbe0ab404280c2803f007c2bf8347032e00ce3ee833d10cd007e11380a70a1a065c117801f06961ab4130886f0832106c141802f858a219a013c01b00020034002802f004e00c60058282805f009405385b906fe02a4237878110ce12b412d806d049213ac22940278af216e400fc0a70a1a2ed200dc00d115e006c0008005001a0934053802b032e007c0e380f9005e00c4286862b0ef21dbc3bb867112b61cec09c843b004e2fb200fc01f00630d1c430401f832e007c017c2870169007e05380210c561dbc4b2801f01362182015c257113a218415d88a4803700a43f0400d801a025400d800d056222ba00dc00d00a6006a011c04d0a8a04dc136856080370014006812b0002226401180df014e006628981c70b0218ac3bb873b0a8a1dbc4b2813712b61de433880f914660184170801903860fda006c001000a029c00d81b9001a209c41d87d9104600c401a85c7072a028c15b400d80b200bc0188059005e006c0dc8001000a00340888359035a160431587790de600ac622805e80571604053862b0eee1cec3b789a512b61de4379876d022206b41ac88d30f9e06e401985f90056225401d850f07122dbc07a8bb1198a11442a28a4916820ed433382770682197c3838231042a2ddc1038273083d00ee1ac805e8057064c0278c7d15f900360dc80a70a1a00ac0068581002218ac3b7877712ca1cec0a585450a8212b4293805503121f7c64180c3035e00ec0c9824101d60df404284190416182c0c1816302ce12645e240558372143431587770e76150429381ad00aa02dc0ef8259001d0166628887910c2006c00280a700020b040dc850d0b0218ac3b78965029600ac02a885f0502030c3c1817280ab078c1cb8c1080570bac2e382a88037006c0178031003600bc0538001000a00ac41d87d906b206b401a839500d220ac4e58107106215dc0018cdb028a066a01ac035104a0e2c08388310afe0a5441540358326042a015c01b005e029c00080050b0218ac3bc86f30d8e00ac0888359006a0bac10d825504620d041da819313ce0fba01ac3590b0218ac3bc86c70de600d400a804f112a2dbc1da828e809f064c1408c7e806b0d641088afd00aa03ec2b6403382220d6431587790d8e004425f82f70066225401a8b6b002900d61ac821115fa068c12a40338326336c125832e80571604315876f12ca003413c814b002200cc3ef8b21072e00aa019c00d0b0218ac3b78965029609e41ac81ad052e106c019888316420e141cb836d020a0ce411280ed133500ce0198010805f029c0008005004622bc3f0802f10fa) (ReplayFast.packedGroup 5 0xa000400680070026002400183530b0218ac3b78777134a259439d800b0a26071c07b800f0b7201845238022801f0d4c0088185002e00f44318018801700240008003000a160400983530c561dbc006800701b600bc2dc80bf001621b42c083530c561dbc4b285b9009a26943bc86c703560d5401f8143067208c428882110192048c594820502fd002e2c083530c561dbc2dc80bf134a329c3bc867101de04040848b1b10da1df40d58355068606bc08688890f2a28740e0802080070024006800700260014001800b06ea015c41780bd10d9002e0c28017001e208a001c001001a004c004812b002a001c06d80050016000c1ba85b9003600b405e882e8037143400d401586c20312005c185003e00940624009801a001c00280130002002c004801d0b02144c06d8363002a00442dc8089003718bc3c287210e8213446458562802b061400d4009802600040038005001a00541ba801d005211bc03d82b5044e012c0048866802b0f8405080db030a003c013400b8002004c003800d000a00ac2c0802f0b720054005811f0061002e1a5800b005900c62dc85811769005606d8363020a00540f28211006205342818a650c5d00c604282a7024900be0068011030a00ca015c00d07c20284016800b017a01ea010c57906a618ac3b789650b7218bc14587750d6e075c02689a516ee02fc3bc86710eda1b64010821d005e00ac17381770c060dbc16182c906ee0384071402f839e14f415f802b84ee02ec2b040218b7215e4023401f970e061413a80208027001c0068001000a004c2c0801f06a62d1c43c81ab0686043401581c7143a03e448b402b922e21e40d58b4706860434015829d15c2248a015c3530b0218ac3bc876f12b619c4095824d01de31cc09981af03721ee4063401f80a20032009c00d005e20ea007c227056a0d8406d8127081a06f40a880b90196034407e85a502290026124819e800f00040028007003e00d4004819900f21e12004c007000a007c01a802b06a60d2c006802d001600140008007003e00d4015834b001a00b40d58343042e018c2fc824d03ca041466d82850806003c066819d029a004c0048030806b00d4000801f000e00142be800d122e143c02487f906a603e45c94035803e0014003857d006a1fe41a9826a806b00341b182910059003e201800f030e069c04f818c806313f4510401f8022000400f80050b8e001c2c0821b001a0614018803387c2085c031834c80630e642898a650c65007e49f8917000e003401887f906a606140028001006616ac00f88e91466085c03188788067))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2189393 : (runProg 6 (evenMask 217) (s2189393,get4 s2189393 0) p2189393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h44 h59 h60 h64 h90 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2189393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3963 u27 27),(R u1 Z3 1),(R u1 Z3 1)⟩,Z811,Z1647,(R Z2880 u64 64)⟩,⟨⟨Z285,Z4052,Z285,Z285⟩,Z1067,(R u37 Z1908 37),Z3382⟩,⟨⟨(R u90 Z472 90),Z4124,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1209,(R (R Z2325 u105 105) u125 125),Z3651⟩,⟨Z680,(R (R Z1498 u89 89) u125 125),(R u60 Z2662 60),Z3874⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3980,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,Z1732,Z2908⟩,⟨⟨(R u7 Z316 7),Z4069,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1108,(R u37 (R u7 Z1973 7) 37),Z3443⟩,⟨⟨Z538,(R Z4143 u43 43),Z538,Z538⟩,Z1230,(R (R Z2378 u106 106) u126 126),Z3710⟩,⟨(R u7 Z722 7),Z1528,(R (R Z2722 u49 49) u61 61),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4001,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z954,(R Z1839 u44 44),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z342 7),(R Z4088 u43 43),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1143 7),Z2054,Z3505⟩,⟨⟨Z579,(R Z4164 u63 63),Z579,Z579⟩,(R (R Z1389 u89 89) u123 123),(R (R Z2458 u44 44) u64 64),Z3778⟩,⟨Z765,Z1581,Z2768,Z3926⟩⟩,⟨⟨⟨Z181,(R Z4035 u27 27),Z181,Z181⟩,Z1018,(R u37 Z1883 37),Z3322⟩,⟨⟨(R u1 Z392 1),Z4107,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1183,(R (R Z2220 u105 105) u123 123),Z3608⟩,⟨Z629,(R u90 Z1431 90),(R (R Z2562 u49 49) u58 58),Z3827⟩,⟨Z794,Z1606,(R (R Z2831 u51 51) u63 63),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3967,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u65 Z840 65),Z1656,(R Z2885 u64 64)⟩,⟨⟨Z289,(R Z4056 u106 106),Z289,Z289⟩,Z1079,(R u37 Z1915 37),Z3388⟩,⟨⟨(R u90 Z483 90),(R Z4130 u63 63),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1215,Z2335,Z3661⟩,⟨Z699,Z1503,Z2666,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3986,(R u1 Z41 1),(R u1 Z41 1)⟩,Z902,(R (R Z1759 u106 106) u114 114),(R u60 (R u59 Z3061 59) 60)⟩,⟨⟨(R u71 Z321 71),(R Z4073 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1121,(R u101 (R u71 Z1999 71) 101),Z3458⟩,⟨⟨Z545,(R Z4148 u51 51),Z545,Z545⟩,Z1234,Z2386,Z3737⟩,⟨(R u71 Z736 71),Z1534,(R (R Z2748 u113 113) u125 125),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4005,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z966,Z1846,Z3298⟩,⟨⟨(R u71 Z361 71),(R Z4092 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),Z2059,Z3524⟩,⟨Z594,(R (R Z1393 u89 89) u123 123),Z2464,Z3795⟩,⟨Z772,Z1585,Z2772,(R Z3930 u51 51)⟩⟩,⟨⟨⟨Z185,(R Z4039 u27 27),Z185,Z185⟩,Z1023,(R u101 Z1890 101),Z3328⟩,⟨⟨(R u65 Z418 65),(R Z4112 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1191,Z2256,Z3612⟩,⟨Z641,(R Z1445 u124 124),Z2627,Z3831⟩,⟨Z798,Z1612,Z2836,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3971 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,(R u37 (R u1 Z1666 1) 37),Z2895⟩,⟨⟨(R Z296 u69 69),(R Z4060 u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1098,(R u101 Z1937 101),Z3425⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4134 u106 106) u114 114),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1221,Z2343,Z3668⟩,⟨Z703,Z1510,Z2680,Z3896⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3991 u43 43),(R u65 Z66 65),(R u65 Z66 65)⟩,Z917,Z1799,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4078 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1126,Z2028,Z3477⟩,⟨⟨Z557,(R (R Z4153 u51 51) u114 114),Z557,Z557⟩,(R u90 Z1331 90),Z2418,Z3752⟩,⟨(R u71 Z746 71),(R u90 Z1543 90),Z2757,Z3916⟩⟩,⟨⟨⟨Z155,(R Z4009 u43 43),Z155,Z155⟩,Z982,Z1868,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u71 Z365 71),Z4096,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1167 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3546⟩,⟨Z598,(R u60 Z1413 60),Z2482,Z3810⟩,⟨Z777,Z1590,Z2783,(R Z3936 u126 126)⟩⟩,⟨⟨⟨Z190,(R Z4043 u27 27),Z190,Z190⟩,Z1034,(R u101 Z1896 101),Z3339⟩,⟨⟨Z441,(R Z4116 u43 43),Z441,Z441⟩,Z1196,(R (R Z2275 u106 106) u124 124),Z3618⟩,⟨(R Z651 u69 69),(R (R Z1470 u25 25) u61 61),(R Z2643 u113 113),Z3860⟩,⟨Z802,(R Z1629 u64 64),Z2843,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,Z876,Z1712,Z2901⟩,⟨⟨(R u7 Z311 7),Z4065,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1103,Z1957,Z3433⟩,⟨⟨Z526,(R (R Z4139 u63 63) u106 106),Z526,Z526⟩,Z1225,Z2353,Z3691⟩,⟨(R u7 Z710 7),Z1520,Z2700,Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3995,(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,Z1830,Z3245⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,(R u7 Z1132 7),Z2035,Z3488⟩,⟨⟨(R Z572 u44 44),(R Z4158 u51 51),(R Z572 u44 44),(R Z572 u44 44)⟩,(R u90 (R Z1335 u89 89) 90),Z2430,Z3760⟩,⟨Z758,Z1556,Z2764,(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z164,Z4013,Z164,Z164⟩,Z995,(R u37 Z1875 37),Z3317⟩,⟨⟨(R u71 Z369 71),(R Z4102 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1174 71),Z2205,Z3589⟩,⟨Z618,(R u90 Z1423 90),Z2486,Z3821⟩,⟨Z787,Z1595,(R (R Z2804 u114 114) u126 126),Z3940⟩⟩,⟨⟨⟨Z264,(R (R Z4048 u27 27) u126 126),Z264,Z264⟩,Z1051,(R u101 (R Z1904 u69 69) 101),Z3372⟩,⟨⟨Z453,(R Z4120 u114 114),Z453,Z453⟩,Z1201,(R (R Z2299 u41 41) u61 61),Z3633⟩,⟨Z675,Z1487,(R u60 Z2658 60),Z3864⟩,⟨Z807,Z1636,Z2859,(R Z3958 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3964,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z814 1),Z1653,(R Z2881 u64 64)⟩,⟨⟨Z286,Z4053,Z286,Z286⟩,(R Z1072 u69 69),(R u37 Z1910 37),Z3384⟩,⟨⟨Z477,Z4125,Z477,Z477⟩,Z1210,Z2329,Z3653⟩,⟨Z682,(R (R Z1499 u89 89) u125 125),Z2663,Z3875⟩⟩,⟨⟨⟨Z35,(R Z3982 u27 27),Z35,Z35⟩,(R u90 Z892 90),Z1734,Z2909⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4070 u106 106),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1109,(R u37 (R u7 Z1974 7) 37),Z3446⟩,⟨⟨Z540,(R (R Z4145 u43 43) u126 126),Z540,Z540⟩,Z1231,(R (R Z2380 u106 106) u126 126),Z3712⟩,⟨(R u7 Z723 7),Z1529,(R u101 Z2729 101),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4002,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z958,(R Z1842 u44 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4089,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1145 7),Z2055,Z3506⟩,⟨⟨Z583,(R (R Z4167 u63 63) u126 126),Z583,Z583⟩,(R (R Z1390 u89 89) u123 123),(R (R Z2460 u44 44) u64 64),Z3780⟩,⟨Z769,Z1582,Z2769,(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z182,(R Z4036 u27 27),Z182,Z182⟩,Z1020,(R u37 Z1885 37),Z3324⟩,⟨⟨(R u1 Z398 1),(R Z4108 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R Z2221 u123 123),Z3609⟩,⟨Z631,(R u90 Z1432 90),(R (R Z2563 u49 49) u58 58),Z3828⟩,⟨Z795,Z1607,(R (R Z2832 u51 51) u63 63),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3968,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z843 65),Z1657,Z2887⟩,⟨⟨Z290,(R Z4057 u43 43),Z290,Z290⟩,Z1083,(R u101 Z1933 101),Z3390⟩,⟨⟨(R Z488 u106 106),(R Z4131 u63 63),(R Z488 u106 106),(R Z488 u106 106)⟩,Z1217,Z2340,Z3663⟩,⟨Z700,Z1504,(R u60 Z2667 60),Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3987,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z904 90),(R (R Z1763 u106 106) u114 114),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4074 u51 51),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1122,(R u101 (R u71 Z2000 71) 101),Z3469⟩,⟨⟨Z546,Z4149,Z546,Z546⟩,(R u90 Z1328 90),(R (R Z2408 u43 43) u63 63),Z3739⟩,⟨(R u71 Z739 71),(R u90 Z1537 90),Z2753,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z968,Z1854,Z3299⟩,⟨⟨(R u71 Z362 71),(R Z4093 u51 51),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1161 71),Z2060,Z3525⟩,⟨Z595,Z1394,Z2466,Z3799⟩,⟨Z774,Z1586,Z2773,Z3931⟩⟩,⟨⟨⟨Z186,(R Z4040 u27 27),Z186,Z186⟩,Z1025,(R u101 Z1891 101),Z3331⟩,⟨⟨(R u65 Z424 65),(R Z4113 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1193,Z2258,Z3613⟩,⟨Z644,Z1447,Z2639,Z3854⟩,⟨Z799,Z1614,Z2837,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3972 u43 43),(R u65 Z22 65),(R u65 Z22 65)⟩,Z865,(R u37 (R u1 Z1672 1) 37),Z2896⟩,⟨⟨(R u7 Z303 7),Z4061,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1100,(R u101 Z1939 101),Z3427⟩,⟨⟨Z522,(R (R Z4135 u51 51) u106 106),Z522,Z522⟩,Z1222,Z2345,Z3670⟩,⟨Z704,Z1514,Z2683,Z3897⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,Z918,Z1813,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4080,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1127,Z2031,Z3479⟩,⟨⟨(R Z569 u44 44),(R Z4154 u114 114),(R Z569 u44 44),(R Z569 u44 44)⟩,(R u122 (R u90 Z1332 90) 122),Z2420,Z3754⟩,⟨(R u71 Z748 71),(R Z1550 u126 126),Z2758,Z3919⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,Z989,Z1869,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u71 Z366 71),(R Z4099 u126 126),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1169 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3548⟩,⟨Z599,(R u60 Z1414 60),Z2483,Z3811⟩,⟨Z780,Z1591,Z2795,(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z191,(R (R Z4044 u27 27) u114 114),Z191,Z191⟩,Z1041,(R u101 Z1898 101),Z3351⟩,⟨⟨Z444,(R Z4117 u43 43),Z444,Z444⟩,Z1197,Z2276,Z3619⟩,⟨Z652,(R Z1471 u61 61),(R (R Z2644 u113 113) u123 123),Z3861⟩,⟨Z803,(R Z1630 u64 64),Z2850,(R Z3954 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,Z877,Z1726,Z2903⟩,⟨⟨(R u7 Z312 7),Z4066,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1105,Z1958,Z3434⟩,⟨⟨Z529,(R Z4140 u43 43),Z529,Z529⟩,Z1226,Z2359,Z3694⟩,⟨(R u7 Z713 7),(R Z1525 u26 26),(R u37 Z2703 37),Z3901⟩⟩,⟨⟨⟨Z87,(R Z3997 u126 126),Z87,Z87⟩,Z947,Z1831,Z3246⟩,⟨⟨(R u7 Z339 7),(R Z4085 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),Z2051,Z3491⟩,⟨⟨Z573,(R (R Z4160 u51 51) u126 126),Z573,Z573⟩,Z1372,Z2435,Z3762⟩,⟨Z759,(R (R Z1578 u27 27) u63 63),Z2765,(R Z3923 u43 43)⟩⟩,⟨⟨⟨Z178,(R Z4015 u126 126),Z178,Z178⟩,Z996,(R u37 Z1876 37),Z3318⟩,⟨⟨(R u71 Z370 71),Z4103,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1175 71),(R (R Z2217 u105 105) u123 123),Z3598⟩,⟨(R Z621 u5 5),Z1425,Z2487,Z3823⟩,⟨Z788,Z1597,(R (R Z2805 u114 114) u126 126),Z3941⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4049 u27 27) u63 63),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1054,Z1905,Z3373⟩,⟨⟨Z455,(R Z4121 u114 114),Z455,Z455⟩,Z1202,(R u101 Z2304 101),Z3635⟩,⟨Z676,(R (R Z1495 u89 89) u125 125),Z2659,Z3866⟩,⟨Z808,Z1637,Z2872,(R Z3959 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3965,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z823 1),Z1654,(R Z2883 u64 64)⟩,⟨⟨Z287,Z4054,Z287,Z287⟩,(R Z1075 u69 69),(R u37 Z1912 37),Z3385⟩,⟨⟨(R u90 Z478 90),(R Z4128 u126 126),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1212,Z2330,Z3656⟩,⟨Z689,Z1500,(R u60 Z2664 60),Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 Z895 90),Z1735,Z2910⟩,⟨⟨(R u71 Z319 71),(R Z4071 u43 43),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1112,(R u101 (R u71 Z1988 71) 101),Z3452⟩,⟨⟨Z541,(R (R Z4146 u43 43) u63 63),Z541,Z541⟩,Z1232,(R (R Z2381 u106 106) u126 126),Z3713⟩,⟨(R u7 Z725 7),(R u90 Z1531 90),(R u101 Z2736 101),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4003,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z961,(R Z1843 u44 44),(R Z3262 u123 123)⟩,⟨⟨(R u7 Z344 7),Z4090,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1146 7),Z2056,Z3509⟩,⟨Z591,(R (R Z1391 u89 89) u123 123),(R (R Z2461 u44 44) u64 64),Z3782⟩,⟨Z770,Z1583,Z2770,(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z183,(R Z4037 u27 27),Z183,Z183⟩,Z1021,(R u37 (R Z1888 u5 5) 37),Z3326⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z4109 u51 51),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1187,(R (R Z2222 u105 105) u123 123),Z3610⟩,⟨Z632,(R u90 Z1434 90),(R (R Z2565 u49 49) u58 58),Z3829⟩,⟨Z796,Z1608,Z2833,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3969,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z849 65),Z1658,Z2890⟩,⟨⟨Z292,Z4058,Z292,Z292⟩,Z1089,(R u101 Z1934 101),Z3397⟩,⟨⟨Z493,(R (R Z4132 u43 43) u106 106),Z493,Z493⟩,Z1219,Z2341,Z3665⟩,⟨Z701,Z1508,(R Z2670 u51 51),Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3989,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z907 90),Z1765,Z3178⟩,⟨⟨(R u71 Z327 71),Z4075,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1123,Z2011,Z3470⟩,⟨⟨Z547,(R Z4151 u126 126),Z547,Z547⟩,(R u122 (R u90 Z1329 90) 122),Z2411,Z3746⟩,⟨(R u71 Z742 71),(R u90 Z1538 90),Z2754,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,Z1859,Z3300⟩,⟨⟨(R u71 Z363 71),(R Z4094 u51 51),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1163 71),Z2135,Z3534⟩,⟨Z596,Z1411,Z2471,Z3801⟩,⟨Z775,Z1588,Z2776,Z3932⟩⟩,⟨⟨⟨Z187,(R (R Z4041 u27 27) u106 106),Z187,Z187⟩,Z1028,(R u101 Z1892 101),Z3333⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4114 u106 106),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1194,Z2267,Z3615⟩,⟨(R Z647 u69 69),Z1449,(R (R Z2641 u113 113) u123 123),Z3858⟩,⟨Z800,Z1620,Z2839,(R Z3951 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3973,(R u65 Z23 65),(R u65 Z23 65)⟩,Z868,(R u101 (R u65 Z1692 65) 101),Z2897⟩,⟨⟨(R u7 Z304 7),(R Z4063 u126 126),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1101,(R u101 Z1940 101),Z3428⟩,⟨⟨Z523,(R Z4136 u106 106),Z523,Z523⟩,Z1223,Z2346,Z3689⟩,⟨Z705,Z1515,Z2692,Z3898⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3993 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z942 u27 27) u51 51),Z1814,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z332 71),Z4082,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1128,Z2033,Z3481⟩,⟨⟨(R Z570 u44 44),(R (R Z4156 u114 114) u126 126),(R Z570 u44 44),(R Z570 u44 44)⟩,(R u122 (R u90 Z1333 90) 122),Z2424,Z3756⟩,⟨(R u71 Z749 71),Z1553,Z2760,Z3920⟩⟩,⟨⟨⟨Z159,(R Z4011 u114 114),Z159,Z159⟩,Z992,Z1870,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u71 Z367 71),(R Z4100 u126 126),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1171 71),(R (R Z2143 u44 44) u58 58),Z3550⟩,⟨Z602,(R u90 Z1421 90),Z2484,Z3816⟩,⟨Z782,Z1592,(R (R Z2800 u114 114) u126 126),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z247,(R (R Z4045 u27 27) u51 51),Z247,Z247⟩,(R Z1046 u5 5),(R u101 Z1899 101),Z3352⟩,⟨⟨Z447,Z4118,Z447,Z447⟩,Z1199,(R u37 Z2278 37),Z3620⟩,⟨Z671,(R (R Z1472 u25 25) u61 61),(R (R Z2646 u113 113) u123 123),Z3862⟩,⟨Z804,(R Z1631 u64 64),Z2855,(R Z3955 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3978 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z880,Z1727,Z2906⟩,⟨⟨(R u7 Z314 7),Z4067,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1106,(R u37 (R u7 Z1962 7) 37),Z3437⟩,⟨⟨Z531,(R (R Z4141 u43 43) u114 114),Z531,Z531⟩,Z1227,Z2370,Z3696⟩,⟨(R u7 Z716 7),(R Z1526 u26 26),(R u37 Z2710 37),Z3902⟩⟩,⟨⟨⟨Z88,(R Z3998 u63 63),Z88,Z88⟩,Z948,Z1834,Z3257⟩,⟨⟨(R u7 Z340 7),(R Z4086 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),Z2052,Z3495⟩,⟨⟨Z574,(R (R Z4161 u51 51) u63 63),Z574,Z574⟩,Z1384,Z2450,Z3763⟩,⟨Z761,(R (R Z1579 u27 27) u63 63),Z2766,(R Z3924 u43 43)⟩⟩,⟨⟨⟨Z179,(R Z4016 u63 63),Z179,Z179⟩,Z1000,(R u37 Z1879 37),Z3319⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,Z1177,(R Z2218 u105 105),Z3599⟩,⟨Z626,Z1426,Z2553,Z3824⟩,⟨Z790,Z1598,Z2806,(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4050,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1056,(R u37 Z1906 37),Z3375⟩,⟨⟨Z467,(R Z4122 u51 51),Z467,Z467⟩,Z1205,(R u101 Z2311 101),Z3644⟩,⟨Z678,(R (R Z1496 u89 89) u125 125),Z2660,Z3868⟩,⟨Z809,Z1641,Z2875,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3966,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z833 u25 25) u49 49),Z1655,(R Z2884 u64 64)⟩,⟨⟨Z288,Z4055,Z288,Z288⟩,Z1076,(R u37 Z1913 37),Z3386⟩,⟨⟨(R u90 Z480 90),(R Z4129 u126 126),(R u90 Z480 90),(R u90 Z480 90)⟩,Z1213,Z2332,Z3658⟩,⟨Z696,Z1502,(R u60 Z2665 60),Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u90 Z901 90),Z1751,Z2911⟩,⟨⟨(R u71 Z320 71),Z4072,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1114,(R u101 (R u71 Z1997 71) 101),Z3456⟩,⟨⟨Z544,(R Z4147 u114 114),Z544,Z544⟩,Z1233,Z2382,Z3735⟩,⟨(R u71 Z733 71),(R u90 Z1532 90),(R u101 Z2742 101),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4004,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z964,(R Z1844 u44 44),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z360,(R Z4091 u114 114),Z360,Z360⟩,(R u7 Z1148 7),Z2057,Z3515⟩,⟨Z593,(R Z1392 u123 123),Z2463,Z3783⟩,⟨Z771,Z1584,Z2771,(R Z3929 u51 51)⟩⟩,⟨⟨⟨Z184,(R Z4038 u27 27),Z184,Z184⟩,Z1022,(R u101 Z1889 101),Z3327⟩,⟨⟨(R u65 Z415 65),Z4110,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1189,Z2254,Z3611⟩,⟨Z635,Z1437,(R Z2567 u58 58),Z3830⟩,⟨Z797,Z1609,Z2834,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3970,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z859 u89 89) u113 113),Z1659,Z2894⟩,⟨⟨Z293,(R Z4059 u114 114),Z293,Z293⟩,Z1097,(R u101 Z1936 101),Z3403⟩,⟨⟨Z494,(R Z4133 u106 106),Z494,Z494⟩,Z1220,Z2342,Z3666⟩,⟨Z702,Z1509,Z2679,Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3990 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z913 u114 114),(R (R Z1791 u43 43) u51 51),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4077 u126 126),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1124,Z2025,Z3475⟩,⟨⟨Z551,(R Z4152 u63 63),Z551,Z551⟩,(R u122 (R u90 Z1330 90) 122),Z2414,Z3750⟩,⟨(R u71 Z745 71),Z1540,Z2755,Z3913⟩⟩,⟨⟨⟨Z141,(R Z4008 u106 106),Z141,Z141⟩,Z976,Z1867,Z3310⟩,⟨⟨(R u71 Z364 71),Z4095,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1165 71),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3545⟩,⟨Z597,(R u60 Z1412 60),Z2476,Z3806⟩,⟨Z776,Z1589,Z2777,(R Z3935 u126 126)⟩⟩,⟨⟨⟨Z188,(R (R Z4042 u27 27) u43 43),Z188,Z188⟩,Z1032,(R u101 Z1895 101),Z3337⟩,⟨⟨Z440,(R Z4115 u106 106),Z440,Z440⟩,Z1195,(R (R Z2273 u106 106) u124 124),Z3616⟩,⟨(R Z649 u69 69),(R (R Z1469 u25 25) u61 61),(R (R Z2642 u113 113) u123 123),Z3859⟩,⟨Z801,(R Z1628 u64 64),Z2841,(R Z3952 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z871,(R u101 (R u65 Z1698 65) 101),Z2898⟩,⟨⟨(R u7 Z306 7),(R Z4064 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1102,(R u101 Z1941 101),Z3432⟩,⟨⟨Z525,(R (R Z4138 u106 106) u126 126),Z525,Z525⟩,Z1224,Z2348,Z3690⟩,⟨(R u7 Z707 7),Z1516,(R (R Z2699 u114 114) u124 124),Z3899⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u51 51),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z943 u27 27) u51 51),Z1817,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4083,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,Z2034,Z3483⟩,⟨⟨(R Z571 u44 44),(R (R Z4157 u63 63) u114 114),(R Z571 u44 44),(R Z571 u44 44)⟩,(R u122 (R u90 Z1334 90) 122),Z2427,Z3759⟩,⟨(R u71 Z751 71),Z1555,Z2762,(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z161,(R Z4012 u51 51),Z161,Z161⟩,Z994,(R u37 Z1873 37),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u71 Z368 71),(R Z4101 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1172 71),Z2203,Z3551⟩,⟨Z605,(R u90 Z1422 90),Z2485,Z3820⟩,⟨Z785,Z1594,(R (R Z2801 u114 114) u126 126),Z3939⟩⟩,⟨⟨⟨Z261,(R Z4046 u27 27),Z261,Z261⟩,Z1050,(R u101 Z1901 101),Z3359⟩,⟨⟨Z451,Z4119,Z451,Z451⟩,Z1200,(R u37 Z2291 37),Z3632⟩,⟨Z674,(R (R Z1473 u25 25) u61 61),Z2647,Z3863⟩,⟨Z806,(R Z1632 u64 64),Z2856,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3979 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z889 u26 26),Z1729,Z2907⟩,⟨⟨(R u7 Z315 7),Z4068,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1107,(R u37 (R u7 Z1971 7) 37),Z3439⟩,⟨⟨Z535,(R (R Z4142 u43 43) u51 51),Z535,Z535⟩,Z1228,(R (R Z2376 u106 106) u126 126),Z3708⟩,⟨(R u7 Z719 7),(R u90 Z1527 90),(R u37 Z2716 37),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4000 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,Z1837,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z341 7),(R Z4087 u43 43),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),Z2053,Z3500⟩,⟨⟨Z578,(R Z4163 u126 126),Z578,Z578⟩,(R Z1388 u89 89),(R (R Z2456 u44 44) u64 64),Z3776⟩,⟨Z764,Z1580,Z2767,Z3925⟩⟩,⟨⟨⟨Z180,(R Z4034 u27 27),Z180,Z180⟩,Z1017,(R u37 Z1880 37),Z3321⟩,⟨⟨Z387,(R Z4106 u43 43),Z387,Z387⟩,Z1182,(R (R Z2219 u105 105) u123 123),Z3604⟩,⟨Z628,Z1428,Z2560,Z3825⟩,⟨Z791,Z1604,Z2810,Z3944⟩⟩,⟨⟨⟨Z284,Z4051,Z284,Z284⟩,Z1058,(R u37 Z1907 37),Z3380⟩,⟨⟨(R u90 Z469 90),(R Z4123 u51 51),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1206,(R u101 Z2317 101),Z3645⟩,⟨Z679,(R Z1497 u125 125),(R u60 Z2661 60),Z3873⟩,⟨Z810,Z1642,Z2878,Z3961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2189393 ok2189393)
