import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2266286 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1409068) (lf 286725) (lf 286725)) (lf 3020201989) (lf 7084410014100092207262) (lf 13503584177088541573166)) (node (lf 1140957193) (lf 102815948431523) (lf 1679437) (lf 2089087)) (node (lf 963870386419851410) (lf 132503030849709) (lf 6376087579) (lf 3227927)) (node (lf 6375858207) (lf 105016045559979) (lf 1603338648525766692) (lf 3293515))) (node (node (lf 10000343173) (lf 10847144907794660253730) (lf 106115691389105) (lf 70926084202605)) (node (lf 14027202705) (lf 130304812884139) (lf 8707854109071898083468) (lf 140754602934462)) (node (lf 1269787) (lf 8855301943827497287824) (lf 123709890977949) (lf 3326247)) (node (lf 35736342749209) (lf 35738221912093) (lf 7047274569) (lf 3514795))) (node (node (lf 40134926016521) (lf 10920940892388331929636) (lf 4899512325) (lf 9445818464106941382832)) (node (lf 1946361877) (lf 7449468967) (lf 1080978823225868432) (lf 141303419248833)) (node (lf 981886983952629915) (lf 1499191) (lf 140202833862871) (lf 3391797)) (node (lf 88521223381137) (lf 35738356244527) (lf 1925227) (lf 3285391))) (node (node (lf 9887797121270329483268) (lf 8560118009301034123428) (lf 40136939708425) (lf 7986798647)) (node (lf 30238650327059) (lf 35737416622121) (lf 122609976533143) (lf 3178761)) (node (lf 6936696433977169445004) (lf 106115288719529) (lf 8657838113) (lf 3350935)) (node (lf 11208532131) (lf 106115691405495) (lf 16175177963) (lf 3277179)))) (node (node (node (node (lf 1335429) (lf 1523770) (lf 1335429) (lf 1335429)) (lf 94569275629730) (lf 35738356162593) (lf 132507192090799)) (node (lf 3288473609) (lf 129205167055019) (lf 5167947789) (lf 115457138711704186634747998)) (node (lf 84122774184073) (lf 106114751766697) (lf 14967087323) (lf 3244315)) (node (lf 12819112095) (lf 104466222637210) (lf 61029808136231) (lf 3342673))) (node (node (lf 11074117765) (lf 100617059377319) (lf 141300197744801) (lf 111225898279995991999184976)) (node (lf 82814444134824463330082835) (lf 8707709976289488486564) (lf 62128917192721) (lf 70927023743041)) (node (lf 50029859659795) (lf 417811) (lf 15101304989) (lf 3457321)) (node (lf 53328528777233) (lf 106115557187741) (lf 7584161865) (lf 3457381))) (node (node (lf 92919001325701) (lf 10920940892388331913224) (lf 112713432342661) (lf 974931)) (node (lf 237589) (lf 12819243183) (lf 680005) (lf 3227907)) (node (lf 51129505521691) (lf 11437512784544503578646) (lf 122610245099679) (lf 3522869)) (node (lf 123705863938193) (lf 35738356211743) (lf 16040960235) (lf 3408241))) (node (node (lf 112710479093893) (lf 8560118009301034107016) (lf 128107132035271) (lf 8523833435)) (node (lf 10256777044239291973655) (lf 26941055115281) (lf 14430027926) (lf 3178765)) (node (lf 8117414155484147122316) (lf 105565532897448) (lf 1153045214564942032) (lf 3473729)) (node (lf 24741763391523) (lf 106115691372719) (lf 16175177901) (lf 3408255)))) (node (node (node (node (lf 872488965) (lf 1753174) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 11806492703664705601584) (lf 140203773485287)) (node (lf 10805715085) (lf 1417261) (lf 14027432133) (lf 115457138711701987074490430)) (node (lf 101715094462601) (lf 132504104607917) (lf 1810525) (lf 3522845)) (node (lf 14966579355) (lf 1548349) (lf 108203214755541699262988326) (lf 3359063))) (node (node (lf 13221798021) (lf 127005875298467) (lf 9445602264933595545776) (lf 111225898279994892218925104)) (node (lf 84672462880915) (lf 1433647) (lf 114912724066449) (lf 17249067233)) (node (lf 87421711769747) (lf 3959840803) (lf 69825498701915) (lf 3309867)) (node (lf 53330676293649) (lf 12685107357) (lf 132506789404873) (lf 3424615))) (node (node (lf 110512261177481) (lf 128104447402149) (lf 56630687899719) (lf 1007667)) (node (lf 85772108734610) (lf 16040452267) (lf 565269) (lf 3326211)) (node (lf 85837127537679366701088780) (lf 105015777091735) (lf 1144037465621479582) (lf 3473719)) (node (lf 123708011454617) (lf 34638576148527) (lf 1941613) (lf 3539313))) (node (node (lf 253969) (lf 58827831877675) (lf 1044945627757707400) (lf 13946306040904549089338)) (node (lf 100615985504407) (lf 35737416572945) (lf 712729) (lf 3162383)) (node (lf 2214846487) (lf 1531963) (lf 1153045214564843680) (lf 3227975)) (node (lf 303139) (lf 140200686117023) (lf 1957999) (lf 94568469331996)))) (node (node (node (node (lf 4630618117) (lf 1966192) (lf 4630618117) (lf 4630618117)) (lf 56628003282983) (lf 11806492703664571285536) (lf 1144046262788374702)) (node (lf 11879456905) (lf 90673421238059478307651620) (lf 14832738501) (lf 141304358756543)) (node (lf 828750302635278484) (lf 132503030800529) (lf 6510321741) (lf 3211559)) (node (lf 1318945) (lf 4094124061) (lf 127558852591782) (lf 3277151))) (node (node (lf 22541666164741) (lf 1035927981531652258) (lf 9445602263833815416992) (lf 132507191877809)) (node (lf 1946329107) (lf 7449485359) (lf 123709085524113) (lf 141304358772929)) (node (lf 120409073885339) (lf 169328817618964) (lf 12913288357932669026334) (lf 3359023)) (node (lf 123705863954589) (lf 12684992669) (lf 131957033582792) (lf 3178861))) (node (node (lf 24740957921293) (lf 128105521160357) (lf 14362935495) (lf 8523800679)) (node (lf 1237015) (lf 1450033) (lf 6376054807) (lf 3482023)) (node (lf 103914386186381) (lf 104465954168982) (lf 6510338081) (lf 3440955)) (node (lf 2885984291) (lf 69823216705567) (lf 7584194605) (lf 3277175))) (node (node (lf 1433745) (lf 10994736874783114616866) (lf 1794253) (lf 1941725)) (node (lf 118209782145171) (lf 91882494582086001678942224) (lf 598041) (lf 3293455)) (node (lf 4228112411) (lf 94905178124558541550665754) (lf 811043) (lf 3162443)) (node (lf 335909) (lf 140200551866543) (lf 62129856897071) (lf 139648446742556))))) (node (node (node (node (node (lf 286739) (lf 102266795671606) (lf 286739) (lf 286739)) (lf 303109) (lf 9371810785588483047582) (lf 13503584176538450182190)) (node (lf 2214731789) (lf 129204227498147) (lf 7315529805) (lf 70927023824959)) (node (lf 1253401) (lf 106114751783081) (lf 6107586587) (lf 3277079)) (node (lf 86441664369572614550798358) (lf 105015911211163) (lf 1603340847549022244) (lf 3342667))) (node (node (lf 11074084997) (lf 10847144912193109418018) (lf 106115691389089) (lf 62129856946225)) (node (lf 7674638256168252833928) (lf 130303739125901) (lf 1712209) (lf 1153061708313116862)) (node (lf 32437673631771) (lf 450611) (lf 14832853149) (lf 3375401)) (node (lf 53330676293663) (lf 4094009373) (lf 7047274537) (lf 3375461))) (node (node (lf 9740205143287027277828) (lf 89464347790445215167578120) (lf 630853) (lf 9445818463007429755056)) (node (lf 204821) (lf 7449600047) (lf 712787) (lf 1157564758318907584)) (node (lf 981886983952621714) (lf 65425170161703) (lf 123710025162911) (lf 3424565)) (node (lf 106113677893785) (lf 35738356244511) (lf 7315742763) (lf 3309935))) (node (node (lf 95117487743109) (lf 8560081976655523119240) (lf 4899512329) (lf 7986667575)) (node (lf 47832446984211) (lf 62125695688745) (lf 14899929286) (lf 3211529)) (node (lf 8117288054694580748428) (lf 106115288719513) (lf 106390194929471084095471648) (lf 3375425)) (node (lf 11476983971) (lf 106115691405487) (lf 132507057873069) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 1572928) (lf 1335443) (lf 1335443)) (lf 92370051022980) (lf 70922862583857) (lf 140203907735783)) (node (lf 5435957257) (lf 837765199746654370) (lf 7315628109) (lf 115457138711704186634747966)) (node (lf 101715094462613) (lf 97318390276241) (lf 14832853147) (lf 3277083)) (node (lf 14966595743) (lf 855787295844155546) (lf 108203214782563847118798918) (lf 3391829))) (node (node (lf 13221601413) (lf 127005338443943) (lf 106115557171377) (lf 111225898279995991999184944)) (node (lf 10134659219) (lf 8707709976289488486540) (lf 12396644407632368042000) (lf 70927023611969)) (node (lf 50031738740763) (lf 3959873587) (lf 14832738461) (lf 3522857)) (node (lf 53330676293661) (lf 12953559227) (lf 7584161833) (lf 3539301))) (node (node (lf 110511187370117) (lf 97318121824421) (lf 13423386756) (lf 974899)) (node (lf 172037) (lf 16040468655) (lf 5570600981) (lf 3252619)) (node (lf 15944730714125) (lf 11437512780695877238806) (lf 140202699612319) (lf 3359031)) (node (lf 123708011454621) (lf 69823350956087) (lf 15906726059) (lf 3441009))) (node (node (lf 112711552966797) (lf 1400875) (lf 1044949476249747652) (lf 8523833403)) (node (lf 10256777044239291965458) (lf 62125695672361) (lf 122060220711062) (lf 3195149)) (node (lf 8117414157133615890572) (lf 105565532897432) (lf 1013431976714698912) (lf 3522881)) (node (lf 2751766563) (lf 106115691372703) (lf 132507057627309) (lf 3441023)))) (node (node (node (node (lf 1409359877) (lf 1835104) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 11806492703664705601568) (lf 140203773485231)) (node (lf 11879456909) (lf 59926672416811) (lf 14832771277) (lf 115457101795695841518534718)) (node (lf 88520954912905) (lf 132503030833297) (lf 6510321755) (lf 3440927)) (node (lf 12819095703) (lf 4362575931) (lf 131407277777095) (lf 3227993))) (node (node (lf 7231862348606289805445) (lf 127005875364007) (lf 9445602264933595545760) (lf 132507192107241)) (node (lf 1220629) (lf 3288719403) (lf 132506252353741) (lf 17249067201)) (node (lf 102815008792731) (lf 3959840787) (lf 69825498701911) (lf 3440941)) (node (lf 87046200935750735069642768) (lf 106115557073053) (lf 132506789404841) (lf 3457383))) (node (node (lf 110512261243017) (lf 101716705222823) (lf 179226167279687) (lf 811091)) (node (lf 83572884127876) (lf 12819226791) (lf 6241689621) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 105015642742935) (lf 1144036915530088606) (lf 3522871)) (node (lf 123708011454609) (lf 34638576148511) (lf 7584194667) (lf 3359091))) (node (node (lf 385041) (lf 32438747488291) (lf 1044949476249747592) (lf 2105581)) (node (lf 118208171548823) (lf 62126769446953) (lf 5839069209) (lf 3211535)) (node (lf 4228128799) (lf 67624193450027) (lf 1153045214430625952) (lf 3260743)) (node (lf 3020234789) (lf 105015911309487) (lf 62129856929895) (lf 102265050841116)))) (node (node (node (node (lf 2483200005) (lf 2080894) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 106115691421881) (lf 1144046262788341934)) (node (lf 14026940553) (lf 90673421238057828838834188) (lf 15906480325) (lf 140203773386943)) (node (lf 828746454143238280) (lf 132504104607889) (lf 6510321693) (lf 3227943)) (node (lf 18144022470681) (lf 33539064438813) (lf 130857387475110) (lf 3318163))) (node (node (lf 40133852209157) (lf 1384489) (lf 1613893) (lf 9445818464107210014928)) (node (lf 172051) (lf 3154468903) (lf 132505178546321) (lf 17248952545)) (node (lf 102815008776339) (lf 169328146415636) (lf 123710025195735) (lf 3178801)) (node (lf 106113677910169) (lf 864795044787617948) (lf 131957033582760) (lf 3195245))) (node (node (lf 24740957888517) (lf 128105521225897) (lf 15436677319) (lf 8523800663)) (node (lf 30238247673875) (lf 26941189365801) (lf 5839052823) (lf 3514795)) (node (lf 121506572230797) (lf 101167352037526) (lf 6510321697) (lf 3522875)) (node (lf 2886000675) (lf 69823216672815) (lf 62129722466349) (lf 3449251))) (node (node (lf 1433759) (lf 10994736881380318601250) (lf 1925325) (lf 1941693)) (node (lf 118209782210711) (lf 91882494649641645491191824) (lf 1549291054145536024) (lf 3326223)) (node (lf 6375596059) (lf 94905178124558541550600218) (lf 6913024035) (lf 3195211)) (node (lf 2751766533) (lf 140200551866527) (lf 69826572574767) (lf 1376296))))) (node (node (node (node (node (lf 141839281831940) (lf 1490998) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552483) (lf 9371806279240076607646) (lf 132507192090855)) (node (lf 3288473613) (lf 129205167038635) (lf 6241755205) (lf 70927023726655)) (node (lf 2214797321) (lf 132503030849705) (lf 8255135771) (lf 3490073)) (node (lf 10805829787) (lf 855787295844155546) (lf 1603340847951675428) (lf 3490125))) (node (node (lf 13221568645) (lf 100616656707747) (lf 141300197744825) (lf 62129856913457)) (node (lf 1204243) (lf 130303739076749) (lf 62128917192781) (lf 2105473)) (node (lf 32437539397651) (lf 483379) (lf 15101305037) (lf 3408169)) (node (lf 35736342732825) (lf 11658630518499585654812) (lf 62129454243881) (lf 3391845))) (node (node (lf 92918464454789) (lf 10920940888539839889416) (lf 5167947781) (lf 1007735)) (node (lf 1946329093) (lf 91277957943850287122169894) (lf 745555) (lf 3187075)) (node (lf 1286173) (lf 11437260579116744491030) (lf 140202833862815) (lf 3473717)) (node (lf 123705863938201) (lf 69823350956091) (lf 7449960491) (lf 3342703))) (node (node (lf 95118293082253) (lf 8560118005452542083208) (lf 99135754491495030974873608) (lf 13798732086115580952630)) (node (lf 47832447049751) (lf 62126769446959) (lf 122060220711062) (lf 3227913)) (node (lf 8117414157133615939732) (lf 101717107875993) (lf 123710025212113) (lf 3408193)) (node (lf 93469629776035) (lf 106115691405471) (lf 15906726061) (lf 3359103)))) (node (node (node (node (lf 10872832132) (lf 117661166649416) (lf 10872832132) (lf 10872832132)) (lf 94569074278532) (lf 70922862567473) (lf 132507192058031)) (node (lf 3288604689) (lf 1053937981860438178) (lf 7315496973) (lf 115457138711704186634616894)) (node (lf 88520954929289) (lf 132503030833321) (lf 14967070875) (lf 3391773)) (node (lf 10671579287) (lf 103366643761306) (lf 108203214782563847118798886) (lf 3490133))) (node (node (lf 11074183301) (lf 127005875314855) (lf 106115557105825) (lf 111225344864161882050265136)) (node (lf 10403094675) (lf 8707709974640019669132) (lf 123709085556937) (lf 70926084087873)) (node (lf 10404368998033204142098) (lf 3691405347) (lf 1008927827197264028) (lf 3195179)) (node (lf 35736342700049) (lf 103916399599773) (lf 7047028777) (lf 3359079))) (node (node (lf 92919001391241) (lf 101716168335525) (lf 13691822212) (lf 1007715)) (node (lf 86321931657363) (lf 11745452199) (lf 761925) (lf 3285391)) (node (lf 51129237069837) (lf 11437512784544503480342) (lf 140202699579551) (lf 3408183)) (node (lf 106113677861009) (lf 69823350956079) (lf 16040943787) (lf 3457393))) (node (node (lf 918820095555379332) (lf 32438747504683) (lf 936859236700815496) (lf 8255266875)) (node (lf 100615582834835) (lf 35737416605713) (lf 794711) (lf 3244301)) (node (lf 1302559) (lf 101717040758936) (lf 1153045214564941984) (lf 3547567)) (node (lf 2751766563) (lf 140200686117047) (lf 15906480301) (lf 3539327)))) (node (node (node (node (lf 2483101701) (lf 139653010145376) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 96718788228421268288176160) (lf 140203773452463)) (node (lf 14026940557) (lf 59927477755949) (lf 15906513101) (lf 141304358887647)) (node (lf 6789122479188201341064) (lf 106114751733905) (lf 53332555816989) (lf 3178785)) (node (lf 14966579351) (lf 35738222026797) (lf 130857454854342) (lf 3359067))) (node (node (lf 1122313) (lf 819750800968704162) (lf 9445602264933595480224) (lf 132507192107217)) (node (lf 1677893651) (lf 3288719399) (lf 132505178579089) (lf 141304358904033)) (node (lf 120407194837147) (lf 1387141673934684180) (lf 69825498701855) (lf 3457325)) (node (lf 88521357631641) (lf 12953559213) (lf 128108608430249) (lf 3539303))) (node (node (lf 756688309946753156) (lf 128104984289447) (lf 179227241021511) (lf 811059)) (node (lf 85771907383428) (lf 16040452263) (lf 1531274456344330260) (lf 3449251)) (node (lf 85837127663780156267462668) (lf 855785096552431766) (lf 1843297) (lf 3359035)) (node (lf 7084274890716363292816) (lf 69823216705591) (lf 7315742765) (lf 3539315))) (node (node (lf 148437157003280) (lf 58827831894059) (lf 1044949476249731208) (lf 2105565)) (node (lf 118209782161559) (lf 62125695639569) (lf 794697) (lf 3244303)) (node (lf 6375612447) (lf 94902964506261946789871642) (lf 843875) (lf 3342663)) (node (lf 3020234789) (lf 105015911309471) (lf 69826572574827) (lf 105563585773596)))) (node (node (node (lf 78582687194285503361908741) (lf 56628540137507) (lf 106115691421873) (lf 1144045712696983726)) (node (lf 11879587985) (lf 90673421238059478307602444) (lf 14832738445) (lf 140754603065566)) (node (lf 828750302635278472) (lf 7084346957107568115856) (lf 6241755165) (lf 3260711)) (node (lf 35736342749213) (lf 4362575917) (lf 1908841) (lf 3342687))) (node (node (lf 40134925950981) (lf 26940786663433) (lf 5167980613) (lf 9445818464107210014896)) (node (lf 15944596496389) (lf 7449468971) (lf 132506252353681) (lf 17248952513)) (node (lf 120409073868947) (lf 1387141673934684180) (lf 140202833862875) (lf 3211569)) (node (lf 123705863954585) (lf 1564735) (lf 128108541313192) (lf 3309933))) (node (node (lf 42334217805837) (lf 128105521160329) (lf 15436792007) (lf 8523800631)) (node (lf 30238650343447) (lf 35737416622125) (lf 52232641372183) (lf 3522821)) (node (lf 121506840682637) (lf 855785096552431766) (lf 8657838161) (lf 3244349)) (node (lf 6644097059) (lf 69823216672799) (lf 7315497005) (lf 3187075))) (node (node (lf 11678236816) (lf 102816082665643) (lf 1925339) (lf 1810621)) (node (lf 963857191877664914) (lf 97318524526761) (lf 1794139) (lf 3358995)) (node (lf 4228112407) (lf 94905178115550791936065562) (lf 1603340847951921220) (lf 3244363)) (node (lf 3020201989) (lf 140200551833775) (lf 69826438291503) (lf 102266124582956))))) (node (node (node (node (node (lf 1204357) (lf 105565599039546) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 1581121) (lf 140203907735787)) (node (lf 2214731785) (lf 102816082649251) (lf 7315497029) (lf 69827243663455)) (node (lf 10330320810210796666888) (lf 132504104607919) (lf 104576584825608357357961242) (lf 3195163)) (node (lf 10805829783) (lf 104466222637226) (lf 1892455) (lf 3178833))) (node (node (lf 10000375941) (lf 127004935774371) (lf 141300197744817) (lf 62129856716849)) (node (lf 1812127763) (lf 6936768500368374268044) (lf 62128917192777) (lf 70927023743073)) (node (lf 50031738724379) (lf 417827) (lf 123709890863261) (lf 3424553)) (node (lf 35736342732817) (lf 106115557187757) (lf 57731273269289) (lf 3424613))) (node (node (lf 110510650499205) (lf 10920940892388331929608) (lf 565253) (lf 974947)) (node (lf 1946329093) (lf 11879702699) (lf 679955) (lf 3195139)) (node (lf 18143888236557) (lf 11437512784544503578662) (lf 140202699612375) (lf 3506485)) (node (lf 106113677893777) (lf 35738356211759) (lf 109412288176133265261609002) (lf 3375473))) (node (node (lf 95118293049477) (lf 8560118009301034123400) (lf 128106595147973) (lf 8523833451)) (node (lf 10256777031044749778962) (lf 35737416605737) (lf 14899929238) (lf 3293449)) (node (lf 8117414157133615939724) (lf 106115288604825) (lf 123710025212065) (lf 3440961)) (node (lf 1351717) (lf 140200686117051) (lf 16175177933) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 1638472) (lf 1089541) (lf 1089541)) (lf 94569275629700) (lf 11806208975238779502624) (lf 140203907735727)) (node (lf 9731940489) (lf 1053944579064430763) (lf 100344827939109294114897932) (lf 115457138711704186097745982)) (node (lf 101715631349911) (lf 106114751766673) (lf 122060556427418) (lf 3490077)) (node (lf 12819095707) (lf 104466155389082) (lf 108202919607636519910162470) (lf 3539285))) (node (node (lf 13221666949) (lf 100617059360931) (lf 7121298999747529801888) (lf 111225898279995991730552880)) (node (lf 10403111059) (lf 8707709976289488437388) (lf 132505178579145) (lf 17249067249)) (node (lf 10404369013426501148690) (lf 3691405331) (lf 1826911) (lf 3244331)) (node (lf 53330676293657) (lf 12685107373) (lf 62129453998121) (lf 3408231))) (node (node (lf 110511187435657) (lf 92919941079177) (lf 1630279) (lf 1007699)) (node (lf 86321931657349) (lf 12819226795) (lf 761877) (lf 3293443)) (node (lf 85835946946058649289785356) (lf 93696104730988573316399126) (lf 1008928926708973726) (lf 3424567)) (node (lf 123705863905425) (lf 69823350956063) (lf 130857723322538) (lf 3482023))) (node (node (lf 918828892453707908) (lf 32438613270563) (lf 8560226109437932765320) (lf 8255135803)) (node (lf 118207768879251) (lf 62126769446957) (lf 712777) (lf 3293453)) (node (lf 2214846491) (lf 105565532782744) (lf 9445746397716005126304) (lf 3211591)) (node (lf 3020202019) (lf 140200686117039) (lf 1080994218401956012) (lf 1245208)))) (node (node (node (node (lf 2483134469) (lf 1884262) (lf 2483134469) (lf 2483134469)) (lf 30239724216359) (lf 11806492703664705503264) (lf 1080995317913796782)) (node (lf 10805715081) (lf 90671650296583557193433100) (lf 14027432077) (lf 141304358887615)) (node (lf 720660063086346376) (lf 132504104607913) (lf 6241869853) (lf 3359011)) (node (lf 14966841503) (lf 4094124077) (lf 130857454854310) (lf 3391835))) (node (node (lf 22541129293829) (lf 1035923583082487970) (lf 9445602264933327044768) (lf 132507192107185)) (node (lf 1677893651) (lf 4228259887) (lf 132506252353737) (lf 141304358904001)) (node (lf 102814874558611) (lf 169328817618980) (lf 12913153249393756520478) (lf 3522861)) (node (lf 106113677910173) (lf 12953559197) (lf 132506789159081) (lf 3539307))) (node (node (lf 1155085) (lf 128105521160359) (lf 127008023060679) (lf 13651140118577370775602)) (node (lf 85772108734596) (lf 16040583343) (lf 1761367) (lf 3457285)) (node (lf 85837127663781805736230924) (lf 104465954168998) (lf 6510338129) (lf 3391803)) (node (lf 2617548835) (lf 69823216705583) (lf 7584194637) (lf 3252619))) (node (node (lf 1302673) (lf 58827831861283) (lf 181426532859980) (lf 2105533)) (node (lf 100615985488019) (lf 62126769446929) (lf 794649) (lf 3260687)) (node (lf 2080595991) (lf 94905178124558541550665770) (lf 876643) (lf 3490121)) (node (lf 2751766533) (lf 140200551866551) (lf 69826572574823) (lf 1277980)))) (node (node (node (lf 9463472261) (lf 56628540203047) (lf 106115691421857) (lf 1974385)) (node (lf 14027071633) (lf 130304007577771) (lf 15906480269) (lf 140754603065534)) (node (lf 828750302635262088) (lf 8855234388183685070992) (lf 15101305051) (lf 3309863)) (node (lf 53328528793629) (lf 4362575901) (lf 7584161895) (lf 3490145))) (node (node (lf 22541666230281) (lf 10920688686960707141640) (lf 598085) (lf 9445818464107209818288)) (node (lf 1946361877) (lf 4228243495) (lf 1008921229187940496) (lf 17248821441)) (node (lf 981871590655615122) (lf 169328817504276) (lf 123710025195679) (lf 3375413)) (node (lf 123708011454623) (lf 35738356244535) (lf 131957033337000) (lf 3211631))) (node (node (lf 9887797112474236461060) (lf 6789194545579406164104) (lf 1646665) (lf 7986798679)) (node (lf 47832447000599) (lf 62125695688749) (lf 103367511432038389123694614) (lf 3547567)) (node (lf 103914386137229) (lf 104465886920854) (lf 6510223393) (lf 3277119)) (node (lf 87650737709102135901454371) (lf 96114251522628260181950494) (lf 13429734148749316948012) (lf 3219847))) (node (node (lf 1187857) (lf 129204361732267) (lf 15705260236) (lf 140753327849660)) (node (lf 963870386419859607) (lf 106114751783085) (lf 8255168603) (lf 3211543)) (node (lf 6375596055) (lf 94905178124557991190806554) (lf 1603340847951921188) (lf 3260747)) (node (lf 368677) (lf 140200551833759) (lf 13503521126143666995246) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p2266286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25a2466c3ad1199127e295849e903f198440f494f87c2253a4a2c5b7128924062f2890091d71abc47548c58656231241bc2cd106d267e25c807c933b0fb435b8436933717dc4ccc5750b19265e2a0856c9257115c49549958e061bde37b807493270ca419381f70d951b1e36380049323011412f47578eae1f8c3f4475b8eda1d6a3aac7e70ea921c604e8870931f19542bf498d81f20d624c5c53d0d41262632a833a930f150425b85688fa71f9c3e9430186260c0403e4985817620b24a8c281070d20ee027883a8e5b0a0c0f246c9825a00143648708893b12e42b5406f809a254408f849d004e01ba383c52f09c5000e3ef87070e5a04b40018278930703ec1ac49818c1e18fa4bfc0f509c925f6029811e92f70eb44bcc285070d1c5638a80748f8317c42cd47158de21f7438a425d84ba11b237bc7c10ded25de19188fa92eb142c1c4483b897620ea4b9c06502c125c62f5863e92df115c271496d86761c4412044cb8ca6132c2c0496b81de139a4b4c35906ae03c444c496784520d5a4b2c02d01a9258e0c9807c92c31424271495f8932124c235486b886610e40c9886a92bb0fac1f4807c92b70c8c41e4959862a21aa4abc3fd07fe01f24aac4b90ae1254e07a811c92a30134051494b9296160a4a7c3a90711253606c84e6929710ec23a49498a5e139a4a3c20505020a9a4a2c31912870144133493f80ca24fa4a0c8c3119a24fe0e0816a927b014c13346e58fae1b92436c36110d924ee18484309273127403647838f0611da49bc82f082524d60fc85ab049124ce108835e871f0a341c749318aea168c47c891d0afd24be1928393067124b6191834a90df0d6c1ac82d310dd24ae02984709253037406d882c923707e443e4729887e246a388c7110e510e160998384924f11442c84925861e0bfc03e473b8e7601d2379c6f300e9248e2ba858a924320ac19e41918322050a36cc6d90e511f6e11683568e4f1f6c393491f81f20d6a3bec77d08ed24763d28724923715d42be491981ea13a248bc43f0b52161248ac0350491240e05789029227052426a491181ea0d62487c3bd06ad243607a890b86ca0d6224fc3b7038619fc24f816a92130c5c321410d821a097a483c5b70c851dfe11283568d9b11dc366877e920b01ac15743d1842e0f441a34903831a050a382c7a10e0923fe1cb88fe92030ebc14282ac91ff0c9441e483f837a20fa47ec0f506b523ee330821b068d23e62d1821b04812106328864b108123de10d85a7048923d6061833e8f231f9c3c8420f87c20e22104c2090012083a479c50b027d1d7e0e6831506ce10da1efc07507be1bdc3e0875e91e3062c477c09d00f923b607984e691d7181c474c5e10c75239e29d84e291cb03c403e47e58fca1f9c39f4305860a01f2471c4570b29238618d830700f9237e1f686a08ef30274165807c8d8b1b143bc847691bb03d444248db864a0e4c19b48d98aea15fa46bc349068e038c10f88d5843a20b2469c45d0b6a1162348c1910a1a1542347c6910c8a1a3a468c66b06ed233e32586510d19233603288c29197193432888c98b02231e4158336918b19741ea834891871c3c03e88c182660fd41c4470f84fa1c3a45fc2d304cd22f62fb86289177115c275477b8ef611da387c3f3070d1b6e36d870e91730e4c44348b787f20fec03e48b58d6222ce2a086a09163081412f48af85020e32439c3e310e522b613e83e3070d22ae299868c91530e241c6889183122242453c60f0d3d22961fc8386914712b42b948a1896e071429485728ffb0e741c987fc913f0fbc1f8807c913b099c0f0826891370f841ac4899845201f244bc3b1071122561fb835891270ef41c44891859e01f2386c7e30e19223e20c888d90b60cfa430c30d10c107562b4857303160752445c60b0d3d22260c586a08ee71f043b94887877e103a442c45709d1220e418859091030fb41ac487f844a0d6a43ec323067521ee1f6869e90f320ac2c0487786460d1a43ac2a70552127c036487387ca01f2436c22910d921c6164886f831201f2436c3e906a91c4636c87448dbf1b7c38847358f9e1cd2435c30300f921a631885850f931f243d2c7e30f49219e134826703c20832432c47308e2124422648638a82139a430c5e90c85217e22b859890bb1bfc42cc7df0e0d1d0e3a187db0e650cd61cf8859066a216e3a0876490b30e7c20748578fbe1cb242ac4b708e5214e1b3880a90a312dc2b947a78fb61e9a427c3170c811c763e0871c90832104208484d8e961c8a425c3d50d19212603a84770de61f7c3bd484781b202c23cfc7a10f3d210634588410fc91ec63ed87b08ea71b7c3a948458fce1f92421c1a508311d3e3f587db0e9d21063f387628e931b7c3a4483f839e01f23e9c7d30cad1bee03282ae8da701d436986fa907b07cc19b483b80ca028a41cc1ff066d20de0f18238906b0c640268266906707e419b478d8db61e323dcc7b90bbd20c63d187ad8fce1eb2417c7630e971f9c3a5482d800a01d436387df0de51bb60ab815300c2049437686cb800a1b2636586c890571d143d4c7cf0f5120a619183388ed71b7c3b5478b8fc61e2a413c07700f21002412c00508ee1b243eb877c8dab1b543a147418fc61d0239dc6f10fba1cea411c1c9037201f2410c5b3045a099a40fc21f0bf2163240ec2ef0821) (ReplayFast.packedGroup 6 0x1eb452c4ab587c210c2453c3ef114d2ace32e89f30de614d43464ab18aea167c2bf4aaf8cb2266a556c4891091222603e889f111210da555c5c90c390d3e19583d5069d2aa62ba859f0b192a9e0288268881306c4204837703b20acc4164aa5831a03f213ac77d04ea1b5a012c02508992a8e2a9856a9543001c005820a91df0bcc208484f8d7a213a0c2c18511dd2a7e2f385e108fd2a7616782d303c92a6e1cd8378953302b428740b583f20ca405a833a952f194c2be4a95845a0d6a549c0ed06b5283e2bb8a0e952317dc2c64a8f86ce0c54181895d00fa0d76078835c951b1acc350498993121602545c61507de1a7a544c36501e20472543c365045a099c08f811b030e0c12542c71b0dad2a0e15c82b50b192a06116836511f9222e357888a94ff07c410187930d8e29f605c833894f707c43654a7983f21612539c1c714e529de30288e294eb18142cb4a73836e01f2530c3ed086610c4530877894e3182c34e81970d3d29be191833694db0c3431e4a6b84220992534c217042620b2533c54109c50cb6196834a94cb0bc40d8841894c7263c19b4a61830e0d6252fc5ab03f2090252ec5fb0bea21224c9c33f13260ce252dc021005a099252cc59f0cb217dc491499b8b3e266a52bc0d90332047252ac23106bd294e24c844c94a326d4326858a949f1b74374805e9493199c5244a4d879a0b9420b4a4b8bee26d43478667134929263348848948f19a4344485d89522172522c6530b05290e321863b059618724e2c1f9138929060d580c9083228fe42d8338917b17643154833864620ca06bc6a711790346068800701ad28f60e38a3b862a10e251cc0c30f3528de3e9873e946b1354329858094670f24518c1a3082528be08e811b03820352516c2d305aa1a7a515c4af09410a36166828c9453080c19d4a27826e0e22512c65d01922892146c1e305190c1618c8304944b0e7c1e5879a94470c8c1e583489443054c0ab817900c21bac379490f8422243a50fc4b708e9267e2b685730a8a267a472c6510d1508ce1b1895d06ae0d6411988e4942b175450a4a1d83ea0bac2ec8930865b0cb419786c692e30c4c25a89709437184c34f4a1985aa08d207cc0f91109210e1798842942f048c0cd815293770cac1ea88fb0e9e26ea4f4c12713d128562bb89c082df0f0c0b7841285830b0415c8240942712ac317416f82de0de21e8c32b07a12846303869c941f1df42bc86ca93cb1cdc4f989e51091283617083cd0821282e42b86f2941316c4503c2310b2d28161ea868a83db15e40f64a0383d2084c1204a01835a1b5a01cc03903f609224ffc24903ae091a4fec223048d278e4ec89e30bae1cda4fdc223048127e61e282f3072610424fbc2e9049127d6192892893e70f741ed86f283db07b42bf4933877a24ca4f8c6cb138d00561208015048d205635986bf10291dee3c186d106621dea4f7c6c70e3127b617083c1082127ae061892e93d3131428985310a0d275e335853513ad279e33583d713cb17ec34549e393b216142218736939b030c1c989cc93c30ed44e749df8e36088a4eec5f70cb21a224edc4f70fdd27662e985770afd275e1ec868c93ab1ac440949d390b60cda4e8c12506f9273e21c843307d624924e6c92f078a216c20947398e721e4c229833b0b16272e37a8744939307cc44749c7879a0f3c36b49c58aea168c2bf49c38f561602455c66b078a22aa4e0c1f50afd26fe3e4862a937b0b4c11b49bb8cd626d24dcc43b0b0121a617585d9094e21a24dbc43f0b0126160d881eb03ee2612455c65b115526d632c85f70d1526ce27888109363063c0cb850e935f0ed44d6c5e90cfd26ae3cb833a9353174433f49a789ee204a4d2c5310a6a21220efc26f0af6077a4d1c4c701b602a24d0c2e900b20a72096c5010259253e3b28741107924a606183388b8b176448b42bd8cd61a2c1bf82bd0b8a01d43e185fe91870364462485d894a2122002c0050e6209e23f3c12d10ba039a3f0c2170fc11b2628086c88fc709b441647e1842624a2318c2eb0c611f7e17786308fbb17442bf47d980ee0c7a3ebc1f504911f5632e83468f9f063405781008f9b0eb403282a68df70eb437d47bb8c22173a3dbc30b05fa01f23d9c281040a08940f2442f87c20e9c1b1842f124a03c41ac47a186120d9c217479b86461ddc19c87978e821d323cac139129d1e4e19383290d951e161fb8386870b0e9c17f830f07091e062bb87d28ef715e43e9438590e60e1403e477786460d2209ec13d00191dc615585e308fd1d861d688c28da31d8436847218ec21c8223bc79b08ed01d63cd8074800b1e6c00246ef8f361bba373c79b0dcd1db63eb87928e371f5c38d47018fae1c0239cc7d70ee11cde3ef877a8d8f1f7c363472b8fbe1eea375c7df0dd51b763ee86dc803b1db400e47178eda1caa389c76d0e6d1bc63f186f0891f1e8424746fd8f421dda367c7cf0d9d1be63e787cc8deb1f3c3d945078fce141a162c7e70589077e3f381de81531f9c05446718fc219c2332c7d90cc9195e3ea86568b8f1edc2e345078f2a141a378c7970a0d123e3c2848e88ef1e0423b42c58e720b120efc71703bd060e389818281531bf405440758df201d236ec6f100e91b5e37a8074803b1b7400e46cf8dae0072002c6cf00091b46368800491af197c46b496986ca)) (q (ReplayFast.packedGroup 6 0x50a597c9910019011e02387fb0cba201432c88170cb6204442fc85f1659026e04d80a104cd2cae3238b2e808f2cac02389a69147191c33f85d10acf16ac2bf404781861974402865b1022196440b8047101608ec08186470c961afc5998801076a07e419d84f90e8a203c3d484571146221427188190b5615fc2e8867f0ace10d41a889e09667030c3258b329657030c32e88050cb6204432c8817008e202c32584f710262cac4008b3383e60cec023880b0d7e196c4088659102e1d143d4823b0206191c27c880f11462064597c5d90b562702595c4f9101e221407d89249147115c2d889af096e239c597847f08e6112424c88a3147f025c02a46c396262022023c65d100a196c4088659102e13dc4098a3f0d860e441cf8393073a1fdc40488010e1e0c8427c8823101e1d8407c845709720194006816b008e00bc23646c38cb6204432c881709ee204c11d81030c9624a43a286d50db21d9c59584f9101e115c4738b3310321aec4d78a9f0b6212dc23f84730c8611243614b3385e61aa420c8b31820a24d2595c64b12521b543b387450db2197440281030476101c1b7865b1022196440b84f7102613e44078457165e2cac40c4b2f8b6212dc2354b2b85e61aa452f890f11dd28fe4d385250a3e14a451f86a90cb6196440b8811165611fa596c4f9101d28fe32d8659102e204423f87f7147e2cae40c84f9135e203a56cc64b15b2092251fc64b017e0e7c51f884293a7192c4e9841896530f141c98412964f0324497481d873a2072592c1b105ee1062591c1c30f412c861d58386963f0d841ab4b1d81be28e258dc06702d1266e10d899a95eb2bd419f4a85950a088a58cc6e500852c5e0f1823490830e74420894f08212c561ce85db15e12bce36385fb15e52c4e29483b10cfd2c460218b0f8dca1b5a586c5370d112c261038027055d2bde1958af6960f0f84219488383f20912228c57508a2220c39447d586460f2c3ea4b03918e15fa57ec74305312bc617381f305312ade0fc89c51056236a551c1f9118e271252ac2ef137d281e1ce8323159207fc46349bf8bb22b242cf89be93132b14566807c915f18ac40b85f7103521365788ab08bd7216c414434d843625b21a2c84d11f1043e1a6864b068903f6118800b14aa0d5c08780fc864317ac457877106411e163d289c48d87026402a44678caa191c1a3444b8cb215d41248039007e1ce44e3438587962c12190c28115fa0eb415583851032202c1d6828115fa0aac1c28b03055a08141c382c90642028404c838d031e21c41de8009115e0b640f081e700162c240b5867f0166034c3fd85ab08ce100c361881b0f0a16ec30d88170b9e15d423f84a10876112c2c084730f46113c55b478590361e142df880f140e166421f85f108b203d4273852f0d1e1fb43f487490f4a26223c2c8dd1545119e1de80090f0a1a5c583880508fe0c8c250896d0896086c40b859708ce166a584c3ad05022bf4155838516060ab4102838705b2079c45785290a5611fc2e785f1077a1fec40985ab160e206c58487630f8e105c2afc55f0c5d2c262d588450d1e2c243b486f90aae18ba585c0c30fdd2c262ac8416960f1e143dd8805102e2c1647c884d12ed2c0e352867f0a52206440586ad1025277e4ef89c696030c8c4024afd875a2bf44a84aff88d2165c22e45eb85020eb41c3838d031e2bf445783010bd52bf614088af075a01ac032847f10e622dc1c6818f0ec2100c54e82d7054a173a3b8c5ed0bca11fa2f5c2ab0bd61dc2447c0bf034a223a57dc41110b620ca57cc81b10261ad440c4af787aa1f5257ac0c50f2522be1d68139115d2bce38c822295e317dc4df432f887e0cba577c641092a18f20fec1fd0f252bb609c816695d7178433f4ae980ce0aba3e1c0750f850f8e1f18289070d2b9e09c838892c7172c1c34703887210cc164809912c503ae37b870301d52b960fb81eb0d951c561b1835883671c540d947d78b5a1f5a48ac5a30aea07e436c87a9138a16042e8843b0c8611d416c89149397168c4e54a878ea61eaa511c65d1445272e2ba86610436246c4e5859094ef0a142f186050b9d279609c850e90d319744f2432f83ea21a205bc0b7065d292e3538a4a949b16cc5434a41873e2902434c5af10d128f61b08a3c93f31aa44fc49e98d5229324d1c66f13d1077e19881de865f0cbc4d1499186162642394c5a10e510d3e32e834e914f1adc45348ab8d5622aa4d7c5b114ed0dfe35e89ae82b704840ad837f04d60aaa1e0c41108320f040d886d695c7078c11b4ae18b4a0bcc12049ab8646030c4d5834a95bf1d4c32b4add8a12154a56dc24115b31c4419b4ad7850a0e3256ac393077e1e6a49bc93710ed040603b804d0202047229cc79d0a712b4e3b3841695a315d42d0857e959f0ee42f2867e957b0f841ab4991840e2642539cabd04c20814006485f845a16d442f4a3d94e628f44ae47c98bb22b243e480d6930725744c1807c959b08a41f9835695970edc295867e959307fc2ec8ab092770ed449d4045862a01141344a73886210cc1818a72958f089c2cb49278b4215d4493443d887a11044124ac586b6064c1ab4ac387ee1a7a560c5d903fe24845584abf84520ff41ab4abd84c2008c1334abb86160114552c20704d102be0578aa4957319641e685fd0d15126e24d844c956f) (ReplayFast.packedGroup 6 0x2740e087f7014a079c134859d0b6e206448c851b089e24bc32486470e7e1d1c3d686db0f1a163c0a9815709aa17e42f9812702462ab2052c0470fde0d9407a8053023a07043fb809d013e01fc0cc811b0166089410886490c8e1914325833d0e7e1d1c3a287550f5a1b6c3c687a90e3a003408280a5077a0de41bb851b024e048c26a81570912006413a86cb04e609dc424471d8166014c016802f04d211b428d859d0b6e113c0a988190b1e049c09185f913c61bca370ca951026011c3f78b5d008e1fbc1b28b4f0dc203c45b3804d0dde206411680ed096a20040e780790e3a192c08f80b3067a1d143d487bd0b8a203a3dec6b10b6a267c52d852901a91c76116836506b608b41b280ed16ce013425a81ff10011bbe18288208dc3285c5a7466586ca0d6a2c9c4890032293a25ac991061622c40064313901623342c984b5008e1fbc07a87fb0cca218c18988130a8222cc27283fd12ae116c41f89548627205c02387ef01ea192c0fc85a311922a8c19b871d0876121c39f87470e8a20643aa87ad0db61b643d48b3900fe1ae4223880f0976013c236844f0dc21fdc0d5851b0192054c189880105ce2cd41208335008608640bc8b0e8627055c03f85d10c8e191432582910626018431f86ef0be21ef42c785df042208642e18b4d14420ddc40446e1808e1fbc407807f0c960cdc36a87670e8a1b6438e8819107620041738b350482010c10882190dc20d7c36e83bd0346103a41dc313038220ea38ec6ad0e39218e02387ef01ea199440b87fb0d4a1abc40c81f90e3b192c19b87450daa1b643b3893315c119961c8839f073a0e4c3fb880110120c843878237169912d62c987fb101623345b580470fde03d425a8863102512d602387ef16ba135c1a086810b0e199438e86450c9607e44e9833710321cfc3a2860b11162ce43aa86d90d3a0ef41fb854710122a7c1bb826b0f7611fc4b884b5100218ec173826d04de16744fd47dd8c76028431e4593901623345b587fb03f22d3c02387ef0c8e192c54a881316ba0cdc3a287a90b261ae440c880f096e2d0c3ee8b448b27192c02387ef16ba0cdc3a287a90e7e1d54323864505e616ac4648ad9087610fc01a880f0afe17444c5846d08ea164c5ad869f0a7a0ef41fb83fd101220fc4cf83770a4a09ac5ac498b895a12e44ab898a96bb0e7c5ae87f6952b13b440849d383f2011c3f7864b05e616ac3568a950fee274c5aec391073a0e4c5ae880110122d541fb897896b31eec23f498b93162d6434f4b6b90161fec46681f90d4a011c3f7864b0d621abc409881905e616ac54a87f70cea274c5aec39d072625044008809019e0334190800c93a70cdc46489d315b21d1436a8447087e068c0d88b5c92830e441ce8393100225044044b69846216625b3c95712d12d9622d891896c710fc464c6470c962322406c4ed09ea20325afc04f16bd10260d1840896c3013c03e4b5f8382047a5aec6d90ece010c52f88ef0dc20afc36e48cd919a206c32e8804952b0e7c0d589d2919b011c466881b0fde196432d8365102e204411688fc942f0d9454a48cd90161fec50b80470fde206c32d881101ea196440b864b119a07e419b87450f521bea35cc6470d7123361c8839f073a0e4c3fb8801101223340e285290642059c0b5813714cf033c00646fb8c8e221437d4933926623ba50bc813008e1fbc40d865b102203d432c881713cb13a44c6c45711bf13d440746fb901e1ae62d689b684170e441cf839d07261fdc4008809064217a43b0831300ca1bec155828516aa24fc067820a85671acc40d4105931a0032023c2b3134e011c40d86b9020a2d3c40b85410cc2237c40242b3820a205c33088051016269c023881b169e15044f286490c8a192c35888b3077a0fdc1fe8957018624a4404807f0e7e1d1c36a87550db61e343b3837906ee13e440784b90ae215a40cc88230a22149428f840f0fee135423f82b3142e049c22185c11091041608289a7100a198c4088047103613e4533880e96b71ac434e48d38b36234c2cb4b598c2211fa082c10510bf217c4d94acf8c22166a4f2c9a713ca011c40d8b5902092796023881b0d62202c402839f073a0e4c33187f7100220244088529159e2c4c2a085ed13ca11fa3fac7f50fe70e7c1c987f296b32d6440547f5900e0e643fa4a3d876e28f25acc391073e0e741c987f7100220241fb897906421d8451383890616003409c820708fe17b437d4b578d6629825aac52316a714ac23f4b518bda11fa5a7c8110cbe205a5a6c3f706bd2cee0ff82ef13a504163fd89a7020a2cec35c81f9169a204445983ed09f22014407866114ce205a5a6c6b90c96197c3318817100a0fb443d8b4b1316184440c847f0a4a030c19d87450f522cac40083b511452d2e1f6888a94cf115c5334b49896611fa082c80b0ff6269c59d86b103f2030c27c880f09e220442a088b30d3a0ef40828819096e181c2b48b478a4a2d0628f847e820b192c19d86d50ece1d143d486d905e624d40828335081e1fdc2948b40968b182c2d8863a96871ac42ce85a3102e182c34e863b0a7a2a7a5a0c391073a19fc40085e91146206259fc60b0b62238a59ec5e7095e18ea59dc04710352ce64ab86a10d3e1534307807c94c3298443d4b379046267a59ac1f305ce2b62599c60b0b2d142e0b0816b0a16))) (q (q (ReplayFast.packedGroup 6 0xfcc209807d0ec61d9403f88450e1a1d040ab8339067e005c32888cf0f262ae429a86d6808f1fec276881101ea1d6c4048047046d1d6e27688110d5619ac1e2875a846f161c11b404789da204407a84f5101e1aac1de8047101219ac3adc4090fda2522204c393064a1dac3a4875b0812104a4a4c66b0d5619164a4868c808f0fd41f9807d16c2011a2f9c6ab072622ac3f6876b0e922ca450686450be6236a3dcc6c50f71078e1d781e292e3190440c46fb873a1bea258c4b11651255610287b704bd2416024890505fa081c499c22904bd241602480cf119a04540da807c919b01340e0811491930ef4486489991320d52459ca3711b522c61ad89bd06b1228e1668ae2810f021c0d9489b8cd60c941c98b2913da05bc0d983c5011a104211bc3b110c608da0f1c1e3046d222e1ce8af090c70ec40f1485b826e25cc03e41e386be078c1c3483b8a46059238ec39d05ce104211bc35f070e0b3411b46fb85ce106235cca0b04f1196e17889c68c9706740d386d68c8f2b942fc4645879e28c22fccaf5066d102646d892f082207dc20445f3930a24ba2edc06902d5142e0ee822289c327e4258c85b11b5127e17389c8881302ec2044243873e0cfa011c023006211ba052c1370161011e0e08116808b011c05287ef008a2d3c40b86590cc2206c38e880482b708b45474045814a011c3f785f904862a2c13b883b100a198c0ad88110be6204c24f83f1113e12c407784e10ff625642c78439076e035401680450b6a237a270c0a5008e1fbc12185f9151609dc41d88050cc620442f9881302b6127c44f84b101b2192c0fc84e1066e0cec1c880b30e06047a270c3bd0cc6204439f87450e961ea408786b90422203c22b859b0d36138a258c0470fde047402788de893f056c41d88050cc6204405280470fde090c2fc8a8b04ee10cc21b888b0d42176c1da88190a9a047c400895901661fec32d891a82b7029402387ef048617e45458277080e214c3fd81f91076201433188110be6191c24f83f107ce227c20d815b0d72138440780ef0216044459f8457103216ac2c0843b09c6228c236854709620254285852c82b70294121849f07ce2024210841b113e0ef402387ef0bf22a2c13b840710a61fec0fc86450c961e8c3d587550e920cdc19d88ff073202cc40087f700ca24fc0b0867902b5138637d87fa893f029402387ef048617e4545840710a61fec0fc883b100a198c40886470d3e222c35086111032151c2a685ab08fe01f424f891b0e8a1ea435c85810df6203c21d811109c212c4236449f8166032424f87f69077029402387ef048617e4545827706c6278440081ff14c20edc3fb8391169620641f684370c961c54078895901921fec19e865b90562caa2edc4370d4202642a6807c8527176c02e829c848717e402387ef014a206c32e865b100a20441b180f51076278440081ff014a011c3f7865d100a0d8c32d881104aa20241cb80f51076191c3258715023a04641de895d006a0134059804f0ff60d6c19e880f04221cfc3a285ad0eaa1b643d4857f11a20a4c121483b839a257438a47bd8636190a2fcc0a50bf2205c32c82b28bf3029435985f88f7708b454782668e3b0fb407a87148c93003411883568bf3029435f8813008e1fbc40d865d100a196c40880f513c909de0e681bb00f9095607a889a814b095405288050cc620443308817008e1fbc4668277102617ce2a08b5b0c22185441f8b47132d164e2d98a6c84ef09dc12a80a5100a198c4088661102e23342c988190c1629c434e8547153e17cc2cb863b0c7a28b4050807c8be702944028661102e16742d985b10ff6203c0fc8b628b2709dc12a80a5100a198c4088661102e202c46686ad0b26200432485f30bf21fdc1dc8b550cfd19de5aa87f68be718442f287bb06261a7c34e827f032e100213bc255014a201433188110cc2205c40588cd07220e7c1ce83930fee200440485f90be619fa12ac8cd04aa275213ac44908fd095635280a5100a202c46686af10320954400839d0b25095646686af103219cc33b82750d4a029440286631022198440b880b008e1fbc14887bd0c921fdc38e84e909c609dc07786950b36089c12a825115d200323dec8cd0ce619dc13a80a5100a198c4088661102e202c02387ef073e0e4c3fb880906420c4c38e84e909c609dc07785470d2a003423f859b04aa081c482471d814a201433188110cc21b864c688168b27191c32581ff0bb22cec1778337034606c40d587450daa1cd43d48767053a160c1a185928c93192432581ab1482032428d82f705ca0ce43a386d50db61e343b3815709aa104c2448019144117e62f685e508fe151c4c684e28be70c4c5aa427584ea203c46686b109ea204a13ac5f30ff61a94052880510162334357881905e609d22f9c0a5100a198440b86631022115c40588cd07220e741c988011012138c34c8695070e166c13e8b168b1f046408f80f3009a01f21a1c3c705ca104213bc2770b290c4e14287ba84eb2bec1a1827484ef1a5427142758c9607e417985ab15b5029646680470fde202c18983650dc203d4052835a84e7033c066800c814b011c3f786e101ea0d945b3804d023a0294082c1cf1025029602387ef0dc22d9c5408b65008e1fbc1b286e101ea014c08e8199023602cc1088a81102e2254404839300fe) (ReplayFast.packedGroup 6 0x1b640f1871b0dca10242d58000802b1c6c372879300861f4c285823e80030f3c1e686dd0f0e0bcc1e582470bd6010c00082230029091e3e882f30d521a042c385f7115e1374241862e81531db406487ef102213ec07a85af06be08441238241002a118c5728793098e244c05449978eca1d044cac1f9067d13763e882f30d5222a42aa85a509de284a176c68f05da1944334834909ba14da125c32115ce0e1c513827d050a0034411847f00ce092a494c16b00ce00320d6c1a10359193e1918928869f03241a7878f0fda26d4328864f0cce19a419c86d50ece104420982f705ca067442484430a3a13521a7c76b0e92104420982f705ca0d3a19dc5250bda19fa0b8c43f05ce1f5c2ee840f008205c40d9884901920cea391c529077219fa19dc51709a905d60ba81b2816b07e42d580c305e61c8c3928727108a1d043d280b50676194432a83270d1607ec36585fb15a60684500498d89721d822f5c9ff13f9149e1bb81db0441148609b81650a42149c2f548c98b4a232230ec2f3141a23bc20c83cf0365092e293816a840308a4125803b8c82190c2f0861c803b016c100803b003a270a098c5b7060a1bbc114826081ef03dc09880b08ddf16dc1828aa700f90426116835b158a0424377485580a6215408d80f508b9027604e886693172a5c26a498581e604724b9c04d023d253e2d088169293128c23648e5907e046408f80f116c121562db8854919307d42ec884c916715d42d189c0804300840178a1e8a07140c263812e835b06b437948a98d02101c245488d8022293a0a8c06102a1219615f858c8fcf1d8c3b288450e82233c19d47df85ce07cc446840e8e771aa44f583c50daa1d9c40e41fd925207f447a46f78bca0a1415446ab8a462bb217cc73b05f116a60f982ef079a0f3c4e3879310ca1d1439a8297162a293a245c033134e1fba242c4850915156e43c8a6e8ab3086c57044cf808229a21a2c34511f500ce019881a869f067415a42ed8bee1eb44228a5084c708141138262806700cc40942e1850a0aaa15ac6f30dae29fc2fc41ef823603641a740a585b21042023c5a90bb2129c3ef403390162a5445986ab079622a426b803310020e740f784cf0ab60b82019c4f5101e1fdc19183cb0d5602940238103006620241c982ed0e7e1d8c537882904ea10442098a3303e202ec36381b10ab21bcc15a86f685db0e4c335832307961d2c3aa884514460de44eb868d014e14043f341ef87960e74176873f0ec620a451980bb03dd0bb61ce83cb02061d2c4228a2303fe29bc3a386d50f1a1d9c20884131466232417682dd0ab202ec263868d09aa110c52448c9882228cc17682dd132a039a13ac0cb145100ce1dc805306421a44006820700ce24045aa88c90272033c13a8032915306ac1f941ef873a1cfc3b1882914de104406581ef05da0b74416483b876220ea44dc5f7137d21961ce883c814b029440947eb8a1225aa385c3870e160e323dcc4830f711f0626184c701cd1d3e1dc89ac8e17063c09f46f78cd62bdc3a7868c8d230ec40668137144e0e34142827d113605840b2806b0a4611fa2f5c13715ae11fa052c0a51015138610d8998896323941a340a58d5602940d588b307960fce1cf80c905c317ac20940a5814a1fda15ec865006211c20fdc1fb0fd5029654a87fb1166011c1b483cb0d56043c27a83b9101e07e4052812d8b4625dc2ba874d0e821e9448d84d10b01043e40083231155029640b8457021e20240528321001a033c02584e316be047c34888a8821f0c8c1e5866b0726236c25884e107e62bec39f81a303621fb4170874b0eaa1bdc15e810f0d1a1c2c053812c821f043c1a482110ca21f0434548c9819e2c6a459c0471009029606680a49163032441440a581de0292355c6ab101522ae1ce894f0e39226e0c484028917122c2c2483b827220ea431c5990b2a078450c47eb888e16023e3c6e5088e010a243c1ff067d011e023881a813b0d94182831901e221bc54440479026202c023809d15022a5204ec0470f8e1fdc54a80c90a360e7c0d588170aea0d9407a82371232139c464835906b6113c22d81970aa20844114805300fa11e408e807f013e0274243826908ea00b422647c7952a0d9411b87b1819a218a322c5f714a9155e2db8644890f1aac2ce85b70b2220643da87af0f5a1ec42fb876b0f161f1c3f5868b0d1e105432786670aae0b9426a89a5090e035a431c36501ea08dc43f8a668eb7236c39f86d50eaa1d9c44d465b864a22ca323c6510c9a2c0a322c4bb08e5011e023881288131dac3a4822e87e71aac1f94047808e102440b45f3873a07cc446871c8813237c46e8a9487e70f142044047808e204a117c39f03c6191c1948a7c83c7283432584130cb61062023c80b03c6011c0598809045e204445587ed0e9224ba117c1e3101203d43ad87fa83c7078c2c38a9501ea13a4458835b06b2116c0058009045e0fd403e8b61145d08de07a811b0232025c43741e39016011c08586ab0ff6078c404866b078a17cc20488110fda19120f1c7fb0d56011c08580b30b0e08dc3fb81ab073e078a11bc6ab0166033c066800d064220041ce81f3067e1b543b3871d077a218a023c80b0b0e1aac27687fb102203d43ad8809008e1fdc0d5839f0192078e28d8237093e078c4004237873e06ac35583bd07ea)) (q (ReplayFast.packedGroup 6 0x51c0068067025e0c2c17e807d104604cc0b34147826e289c1c682cf050a208c20181670a42065c0358a9908fd04be1d8820700ce176c15382af04fa17b441185eb08fd03ae29483b10ec203ac0e480650616059c0b581370706034c01687cc816b22a400b87f70a52000406180af0d521fec17985f3100207e427c880f016a105c3b287e70e8214bc43e88050ec226340e4856a816b000405786a90ff60bcc05a8b30815f01141e583bd002e000408188a90fee201406183b11182289c1c3826b015e04bc0758801073a07fc2ec8afd067d03ae1d88ae7144e1d84190824b12f20c2c075412f87622b9c51382d905de2004190824b12f203ae0068b51161102be1e58805077a101c3fd836f05e607e42d583570422228c166896d0c9201f41938329001e01fc4f840a982ee029c0754017815e000406086a9073e02a43b18765108a1d0419c88290ca2201400b89b510be205a00bc00101820e7c05487650e820ce419386550ca208bc47a870d0ed606941b883bd025e20041d78387071209ac090814f02a6005c28e85170da21e0c2fa85d30b8d04be1e7839f045e03040d281fd0e12271c02c814f02ae145c09740a9873e00040d286a9082601141e783bd000206944f480c10d5222a42aa839f08320bdc17789c70da620043ce83af0712048405487ed056a1d1c36d815309e2147428b8a4914ba2c32057c24700021aa40a487650e82051c1e583bd000203040d281030d52101c1b787fb100a02341cf89930e1e271c1c4835900fe03a405741498ff60e7c4214147800203040d286a9075e02363fd849f1001000602286a900020524100808d0ec61d943aa88450e8220241c981d8811b08040a481471152155400086a9100a20241c98b2908220d0c046816e840305240a3800111521aa43408407100a1fbc3fb81c50a520804400834f903a1d943a082ed873a07fc537420187620802087c4070fde1fdc0e285290762043c100c691064207de139892883bb0cac335852715ed05260a487650e82051c40281d781920e7c414419d908a1d2c2fd8217096105ee422874b02f605dc467834882930004354839f0822104c477819d05ca0bdc1cf80c9028e22a42aa80010d5220141918a251052192c37986d30e7e1d143a487010e361e743a588450f521f043ea81490c4a1a3c345866909b214da0a4c845029208840eb81dd13c619a432b41758886175c4c541498e9617dc17689b4828f00040a3814902ea1d8c3b28755108a1d040fb86a903b308bc404866b064a24bc46d868d06ee0de406581d9040105d60a4817503ef0e4c40441758d5200040a481471152155420882f705ca05be209816f101105263f78149028e00040ba88a883d70ec41d787f082eb1aa43fb81c50a520ec424e8801073a0a2440e80b30eca05ac3d281751592205a0bac365045a2b344c488e5009a024c407825f03ce17120b7c1b302ea19ac192868d0eae05ba0a4c149028e22a42aa80010d5220243fd866b072627e43ad83250ec61d940f581f70eaa21143a083790d1a08bc100c17b0d9105262318482828f0d3c0a387650e822c9c40441478d520d3c2d480010822104c0ce808d101219ac19280c906721cfc3a38755108a0de43458149024e051c311862714ba110c2474175882610440468174817b0944100401d817a007232fc2eb1191114632f845089c3198427047398b6a24aa2d4c4070b51125624984950cfd112e2d1844a8883011439c424b875a092a100c22d04010076220801c8fbf167c42647d1873a1f7a32dc0450cb51eee1b087ba8f93011449b410986ca04223d9c0811119127e1ce849e8f370eb442d44518b4211423c9c39f111d0e160fc83848f1f167c3e44787808a1e6a290c3ad0a4113862d184e08eef198c58e476d8d5a2c92393c1f912611bde32c899a8d57011456a4645808a26aa30ecaff08b117e60228a388bd70ec435545db875e1bda2abc0510aad16be32f89268b5305143fa425586c60952285c0450eed13ee022887689bb0b3458b4483869e000445487ef06821fec3fb852907621274400839d09051276190876104e624fa241c2f30d5210443b28741045e1d9c39381f30be622ac420824101960c9c2fb8af288c716ac3fd434f873e00043f7834f048d102632984d4869f1aa40648289100210241a7881688131ecc1b2822d06b626240768b2e85131aa440e87650e82121a123c39f0d521fec17984110eca1d040648994845f02ec19483388033006403040e981f601f2000c3cb078a0ef435488a90fde202440280010ff60d943ed881701d21fdc1d8822f04961ecc13940e98ff60f1440483cb100a0ef407488a8847f0bdc0d3841881d305141b287db102e243440886a909de203c074822f8c8a2002074c05306ca0ebc3878389107e239454480ad027e01f4479850d093902a63a486df0bf20ce40a780170f2500063f783c510120f2c40283bd0d5222a42aa80010fee14a444b81c5076204dc0998139070e09ac054807d00fe271c074861d0eca1d044c980b3019624fc2d4880081d30e744a0880112a209ca054c287051209cc00685db08fd00061cf80c9132e1aa41e5839f079e078c38080a9000203a2054c3cb100a1aa411787450db20bcc1cf84190e7e078c204878f077a22a42aa80a9000313bc17986a9073e10640d3822f0e8a) (ReplayFast.packedGroup 6 0xe06482428003000440c80410006023440283cb0cba22a435d84b701521fdc294874f1002051c0a4877714de204436a87670ae615a40cc853b081e2a7c04e40a98002206402088050cba22a425b86bb0796000c0818407028a0694060836b028e0c8c0a48a6f066a1cfc16c874b0f5a0d1c10880a9100217a4321863f0b6e16c42f887fb09c2205a054c4b70d76040c20387d1013a1fec54f89450a3e0752046c001103201040018681080e0234022848b02921aec25b814711ea1b543b380a90fee14a43a785730ad220040cc840f013a2a7c29d89b28153000c02284070d02122c00088190292010435d84b7028e23d436a87670e8a1ea43a386db0e0a1cfc3d680c3011a0d040d2840f05b203f440880af102e15d4084810701b204bc40085e90c8616742db8a830b021fec26682f10152054a097c4b70d76027454f853b09cd04262ba82d9008a00d408488010bd2190c31f859d0b6e17c42c6823d0ff504263e8809d0ff617442db894a81fb13c4001409d85b20b9c32185b70ff5023600088190082000c3408407008a122c35d84b7028e02340a488f4811b000c020800110320ef41e28809008a101c340848b01861aec25b8147013a1fdc04686850816069422f81030e8e1d1438286d90f5213c440880af01fa205c06c80fb0aea112c08387fb006a16dc18284750c8610ec2e8858281fb02bc1ac835f06de095c11482530075027635d812e811b042425b86bb0206101c0a281a50f26023416c85b70c862a7c2f0851f0ad202742b981d50a76143429f845d01fa01e41c7414783f207fc3fd88010b6e2182097c3b116262b9c54f41098d7617a41d78979067619fc4ba847e81f3089400640af88ae03e42d88b6908d611cc00684490049029e4dc8470813b12dc2ab81d48083203c27c8002802f07e446d4015808a122a001c0011032011434084070fde00cc0018817002a1fec2d986bb002e12dc020863b0c822a7c182851f037a214200bc0450d02101c3f780330002206435d8003102e00543fd85b3002e07fc40085e910c2164c25e84b30c0a183403e847f107e147c29f856c802f1fbc0228681080e00cc00088190292051c39f874b000600543fd8017100a288c06c83cb09f6084440b85b3007a204453a859709ce010429d8b48807b13bc4074017902e16cc084822d149a199402480f501da11645b4800c802b000c40b80011032011434084070fde00cc0fc86bb0292051c39f87450daa1b6439a8767002e203c25b85b1007a010431d85d1153e17a428f880110a215a414e8199038a20fc29d840f0df61fdc15888110d06268402d84c3138e0f2c00a40418d761814306883f168e15ca01ec2d905ce190c010c5e91001005e3f780450d02101c0198001103207e40a481470daa1d9c3a287a90db21d1c3c6873f0eaa1d2c00188170aaa16b421f88cb0b0a02bc2e886550ca615dc2bc8017100a0f2c27d8a23042e05c4400802110120de41bb80a702ee04ba00bc7ef008a1a042038033000220642d681f9029210fc05785790aee194c32a81470e8a1ea42c285d111961b543b386d90e8e1e3437e873f108a1d5435d8003102e0d0408780f5002e20040108809078a0de448c844f02de15dc329843f03f216b42c280c9024e049426a87b9090a119401e8a0e80431aec53b83af06762d0433f4017887e16b400082e70fae090401a80410042103c0cc81170166135428885730ada12f4297854300fa1a4c15885ff002e088a010c3cd13bd000e0008819008a1a0420387ef0066161c2ba80030d7602744028149029e014c2db84b7143e218421d880103fe29bc39f87450e961ea4511858301b2174431d8a4308f61824226883f0042045a0a7c6810fde011400088190b0e15d4203803302921aec407845b129e10fc277855b102207fc40085e9029e1cfc41480c902df1c8c3fb414f8e96288c06c84e882931aec1c9839d073e202440087f70bd22c4a04ec0011032011434084070fde00cc35d80030b0e0d940a480530b6e12dc42a8861004202720a4c7ef0b0e203c22d8919021f13bc40840af8b0220ac0a34003808a1a0420387ef00661fec0018805079603ac1c28393073e1034087880880071fbc0228681080e00cc3fd81f90b4615d42c3800110321aec10581470e7e1d1436a87ad0db21ea43b381fb138a16042e8843b087e203c25b89150292135c05788a10fde011434084070066000440c880f096e174435d87f71232113c00185f10d0a17f431f82d90492103c0d38b190c9502be0228681080e1fbc01980011032203c25b81470daa1d9c3a286d90d76155405787f70eb61b0a057c0c903c61b9422085f10c7e0b6405784188293011434084070fde00cc0008819096e1aec408845d098611b401a804b009e092416c82e7100205244048b13075e19fc19d851f12720b8423f41498cd6196a0a3c6bb11b60cfc40480b301921fdc0e28b1310762a7a097c12f04920b9c17886b8825f00f426740eb90661e5c4bb40b58aea2b7c47d40af8492069c02140178e421f12001c59d1245000602280af002e0004354880913d6273433583930e760c9439f81a503421d5442288d106f2279c345868d0a0206b42fa8002815f005c1e28808802f011405780170002040c340840711521fdc06180b501d620041ce828881d714a41d8832101d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a12358c1d312b9182603d87d88bfb18242fe46a9897211b2348c1bf00f91a3e22b846a8d1b12f444f468b8ada027c2b446898a822842342c5250cfd1a0e25b8642892311cc238849108fd199603e88e10a42190232dc1d10ae518a61cd804081bb168c06e41dd87aa077205ac6610169067632e819c82f719740bd412d83f204b2086c367021911861b384608c130d8c30441a58bb20692023c6ad008d169e2db85a68b0f0d9c31442b58cba0ad219cc65d06710f3e1b183ce866b0d8419a45558d6e161a0e7c079039d005635e80148a5b155429644bf8aaa12fa2a8c5550aa1153e2aa854e8ae315c4409456b8ad6204a2b7c56f102515b62b688128ad315a440945738ae6204a0e9c1d3102506e60dc8812837b06f440941bf837e204a29dc53b1025147e28f881283a3074440944bd897a204a25cc4b9102512de25b88128acb159440945438a86204a2a2c545102514fe29f88128a7b14f440945418a82204a259c4b3102514962928812895b12b4409464f8d6a204a0e2c1c5102514a629488128c971b0440946498d76204a0e5c1cb1025191635f88128c03140447440158d5e1aec00a435987561af418b83588be7115c24545a7862e1892189c5e506250b8e1d382e28ab720cc3a286d90e7e1d2c0fc85750b4e168c2f9855a8b4f15d40fc85a7087e156a086c2770452043443644618c02118231dc0ed112918a60e689728b37134c029859a893308b41b08945092725742d944758932124c23a4627914e01f2312c367127917160fa85c48c1318240dd88e08c37115c178418586c2061230bc44f0b150b8628085ce8443136435e83170bc2140431e404180820b8206dcaf7118a088406d89ee8c2b0c941cc83368c23064c0c384348c1b21cc1c4418587560f841c3820f066a2ad416381848c17013408e46098bfa10c41f482768c0b0eac1ac46018b6601344ae45ff92ba10da243c3a3090d17f61b1843308720c6c4ae45fb81b2149a2fac211091517ce22380de8bbf010c02f86eb0dc5171e1b3842706ba25622dec3650b650f2e1ce83ca8b770d9411682648ab31c442ac434b87320cf215bc72b0bbd037e10d8323008a0d2c4bb817d11f2220c15b80891621037610d857506460114061864510fa272c4b680df01ba1cfc3a284530f5a1b643ba8a83110600fc36942e386de0b8c0dd89248503002c14083210e150b861cd82e082df16dc25d816e8b0f183c1f786a28677161c19d42cd859a205a132c265102d16e659988168077161c01d45b5958e205a2d9c7db102d098e13188168b63218c40b415b82b6205a189c313102d164e2c988168b5f2b3c40b45a98e72205a2cdc7bb102d166646988168b2f22ec40b459591ba205a2c6c8e3102d16264d78816846708cc40b45579412205a293c885102d08ae1158816844f089c40b42318462205a22bc457102d148630688168a33185440b45138c22205a280c605102d08b6116881689b316cc40b44d38b6a205a267c5870b7913062d888168963161c41b449d8b0e185a11cc5870471125e2cd8816891f165c40b448b8b32205a244c595102d121630588168907161c30d445d8b0e117223dc5870b7511962c385b888b7161c22d44619042205a225c43508660c241b64441873222c2212c49709811036056819088170d9c1d582e308660c54439440386c62c1a1edc43f14690f3e02980f512a621b413b43cd87da2a321e5c83903fe17644c743c587c20e1a1c7c04d16cd0cc61798330870b014c1b3826886df10e4219830f10e50dae2198439063621ca1acc36705c50cee25d80790b6e190455581c8833b0f6c0ce43398cd6212a05bc125016d0cd621c843307d62562198c1ab073e1062132c0530b6a0992019c04509c6239c2a380328653042c27441918a1a0642193c045064a19ac3e942f583e60bac19e874305390bc607784e885c710e421881cd10e50b86335837911a2048c09287e285a716bc4188ad084bb097423542cd8412078446942c58bba0a742448584856b19ac50242b18d3e0b3c2e7428f92361d143d486d90b5a07e42ba89cb11ee11842c0428990f20cf212bc0ad0711092e17a82e31091091e25d864082e70a3c0f2408782e6021a121c32503fe0e5c19b423d85a6109412f420b87020b3c1454201867a1e9c32a856683fb11e423e85ee820f0bac08341e98d121a3c15b8a4883c708944aa41df923a16120bfc17f0a15073e0e78277006507660fc824883ab1f0c30041ad8b1218a20a7c413105e142a084c0010212206a097c20314f5023628c851309a60232084c109025e0e7c3fb412f936613e440789a70a821ac45ad88b50a520b5c59b41098002206c4d9814f09ae04bc0ea81ad0eca1d0432789eb100a20241fb8108835b20640d6881283ab053c097854103aa07644b78b2c83b3150402288b516b60fdc40c88170be220242ba859f13d61cfc3d6858b089e138a0eac541100a25342fc414f934e150435a8a11168e053c59641c98976241a0d7c871012e099a0d6c1af0d5a104a0d2c1ff122d06861918325100505de13682c482e30624200416f80a211ba0a7c6b5130d05261fb8356825f04bc0a3c001103504be27883bd021313dc40888b51025041e2d581f5048103f60f4821503bd02be28d8152815300d44a4409d948a1352046ca0f0b010106198826f11a1) (ReplayFast.packedGroup 6 0x434405800110360d9457c803c808f0434405800110360d9441a8b66807b2d9c18c806e804712ec0114031826220043fd810d1016000440d800f09ae0d9401e81e7008e052407c8211045a093c128803108ba17641698471101d011e098803d008e002c003820c808f1fec086880b0002206c5b3804d02622004404803d06ca026c006802d023e0434405800110362d9c1ca82ef06ca066408286ad02e608b42de81af077a134c20a880f0ed21be40234173838209cc3fb409b90021764086880b0002206c5b3804d10120e540f382ef06ca1dfc1de809b1562056c3d580b30ed6047c0cc81050d5a105204dc10d1016000440d8225001e135c5b3859906ca1dfc34b85130d361dcc26981af013605cc5aa84ed0add05ce4b2897c807b04c43fd810d1016000440d800f09ae0d9401e8abf01f206241168265152611640b9800c8313003c400810d101603e4404800110362d9c02683650466062207cc10d1016000440d83650c7603e40a4423382b602cc0648b5f0fed05ce2d781728313203c30f84650bb229ac228403d8ff600f4024810d1016000440d800f09ae0d942dd845d03122d9c08286a9005e047a01ec03d001d04c63fd810d1016000440d8b67026204140c4c4ed001d04c60c4810d1016000440d8365026203b43058b6683130434405800110360d941c7823282630034098800d101e0434405804909ea0622098c10d1016000440d8b67001e081c2dd8365009213b409842338016089423041f18a7a147c2b741e38b72121426081cf88b2125a0c4c189020a06f41b28001039e22644ab881a831306240008b671035073e1b280ed01e201f40f182fd040e00320c4c36506ba03b403b81e3031208b4597418986ca0d74076807703c60034098c30b1576018c05184b9046504560b780310ddd044e0938123109103de1ba865106f5003e40889191022003c1b280f510fe00344b583cf046e23f4116886f013e070403f80b304220dc40c4887103320fd40e780f70002206c3fb88950d321a6c28d8809022616742cf8970822715d4192804508b6113c2c887b50f5e1d2436f878b0f4a0cf40f381ff03e2080c09886ed02ea2062007c81112320dc41e7887106ca204411b8113005a09a42ce800f11fa08b407a886f038201fc0598211031206641fa81cf01ee113c22d81310002206c3fb88190aea011444a851b0b2220243da87af064a056c08a43cf86e2204407a8365023a014c02688fd045208b41e7807c87eb0dc440880f506ca23f4114822d06ba21bc03e8335079f065c22d897e86bb01341ae4371921a204208ac7490dbe1e2c3d2833d02ea04520e7c10d101504560f886ec81ef045407a810d06ca011407b8807121a225456683f500fa01341e740f7822a0d9407a887f021a0dc41cb87f501ee1ffa08ac36501ea21fc08a87fd0fe603de07b8905001904561cf836501ea24341fa8acd00fa013444a8045039e04543d880010ff111865b38ac51322078c00640f786ca23f411480f6879f073c08e435d820a047217ec2fd126501be08284bd0ae614a4037435380922a92139c0c902b508ce25e846483c3191421b415b864a08ca087c5530ad504361a9810d02b615d4087880f079e2044261846104e6078410285a71002206456487a306ba0fb41f0881b064e2022230c3530386043c407836512f90d4e086815b0aea043c40783cf1022014c0f387f708c2202426180c906961cfc193881b09da0fb41a9446187c20d76087880f079e2044276805306a707441ae434b864a0d2a087c365021e03d41a9441d8aea16844db435d8c8a171a1a9c86d04ee118219ac0530239043619a810d06ca0d4c305895c86a7242c19ac3350452166c1a943358b36043419a83650bfe256420e835c86a703c41a9875f00f90436181810c8b8f0d9439c84368b3719142cd822904ee171c54a4739951225622e3c36501ea182c39c446188c204722cdc3650b8e097c230c04d12ba25a2166c5090a9d08ce1cb8ac082b70d94116815b059a08cc12f42cd859a08ce0268232859b08cc0e6807700f2056c230822d06ca16f447e83ed0f060814166861908fa154c2cd880d0f2619f43864793901a19142b64783845a0d941ad80ed04660734006802d023d1dce087880e8bff0d9412f810d009a17fa3b2c105037a01f21ddc291077505c6345856d0d3a1a844ab88b705ae05c22b8c105097215c23b0c4b90ae50eb61d680cd144e22dc1fc83fb03821e6a113c2270be51d6e2f98597042203643a14303860609da386c3610c8a0cd438681bf12b210c23abc361045a2af2204c6030c5904ee306813b00f9031e0638447081207ea3a7c87308691d0e022892c8e7712dc0e285728e7325744b389828e57254c07a81cf10dd03de07680cd119a03dc03e47238422123a390c873070d1c6e0df85430ae10cee18c833a8e230b2450d470d92ba074c19a470b8eaa18a2384c125024e2092382c45909111c061e18a3081230abc154809111211bf622b85be8df70c0431f46d1837e074c03e45698a7615a2364c75311891a0e2db86828ab3156453746c3874e0dbc21881d310e51b0628f86bf8a4a11fa35dc0f506c6074408e804f12ba2442347c4b70982115c332868f0ae611cc4af80248ccb192c0e981bf0cc91ae63b9879885070a0c2f282a88d6b12cc2b946858c8a)) (q (ReplayFast.packedGroup 6 0x2ac08044b5861208a421c421984321fda24fc51f06a9127619087f6893709dc055440d881a15ba24cc1ab093d0a4e17581f30525072e0e587f6850720240fc861484cf16dc12340bd8c96099c05e42538506094c20a4047808e186c00643b583a20ed2249c66d0f01123e38d88e087d30d8c114826504ee0fa417f8430865f1a9c197448d85ae1d921e5c7410f4a0f2a1b5c2850555099e43981d306d505260728148816b0f5433580b48027168c00942398b9e09fc03e416f8472099a06ec1f901b9045603b81c902de045424d402f805e294a1a9ca871165009e013880085930b24400429186a620020fec29103f9119e37d8800875b0eb440044658d862002141c28310011186148860886270c4c40042e385c62002140c2811001116e3db880088a3273c400426384c62002225c593100110be225880086df0dbc400422d845a2002105c29104151056396880088171dc440043f595ae20020fbc1f710010fae2ed880086430c8440043cf961220021e6c93b10010a36148828c87831e8440043b9924a20021bfc37f10010ed621788008767251c4004301860220021d7c97910010e9e4bd8800872b2404400438f8e1e20021c0c86110010dee148886680cb0194400406380c6200213fc27f10010a8e1518800853f0a7c40042ff85fe2002142c28510010a961528800863f1794400431d852217ba033c06710010c3e1dc880086130c24400430d85220c7216dc291063d0a2e148828a855b0ab440042ab85562002035c06b10010b062f6880084130a4410442a985522002157c2af10010a9e2f18800850f0ebc4004207840e2002102c205100109f6186880084c30c3c40042198766200201fc03f13ed05de3d682c105b608640f0817684bf0b5c24e407b86ce01ec0dd858e830f09f4400411b87560a1c3904049830e1812013c2a706ce13ec3a183bd01b22c8c3d081cd10ea0124013811a8303097c130805308c905fe0c0817e85d30a9c40041d585d60ba40ea40ab823a02ac08f4013843613840fc87b50e921d4c38b891b0026037a1bac2eb11790dc62ec863085cb0f0417286d686cb2574218435d88ae125a1adc32b0fa50d5629d856c8513128c2b940418ca6132426384c500820a221a1c1a51056090a198c4b70982199207cc32501f1026e2ba843f01350cb6260858c86231b1c106430b8d5a2902150c80f05422042181c5e10b92125c37e848e85fb12dc32d42cf8b5a203c2ce821b04220b3c2f98810859f0b3c40d8001101616ac40c821b0b3a16b440782d30d7a13b425b81d10c021b042b942d389e21fba167c21b0b3a08442d585b91031004614b8299002212342ef4239913a08e2164c5e50b9e0b3c1428400854303d41b1871511021cac027895c84e70cac1ea88d084d315ec10a8a9084cb278440042518cba0f744f98a690659093e1888800848b0e9c4004237868605cc3b1423385921a7a116c3a7115908a61da8800844f17542ee8736844b14c4523420d834606c437941e1858621920e7c2310aae073a0d7c2110e8506360078804831307fc2c241878606102a0c2c64f0d1105ce3d6874b103e087c1e3846682930f241a441318c0e173c1c0869e8037191433f40138026006c12240bd8c9610cc05e84308187074435d843308720fb41f5895d014215c456e8572817b06fc47040918b7e1c12037c6b70aaa1b442b7404789a6089a020c12f0ef900ee10d874280471ab4198401d8656010200ac6bd0075003e3fd800f004601bc023813104520d843f78149002a024440080bd011e0fb400e40bd818600540c288090122200405e822906c205cc4ce83cd1112027c3218a9f0a8e2a520b9c0c3002a06144048091100202f41148361003a00ec21b809f00fa061c0c584ed09ce204205ec3250b3a16dc4078575087e03e200ec81b002a06144048a3d0fee0e641de895d00fe0cec00e880e81230d841da893b0bd227845ab895d0122027c05e41498fde08a41b0814910120f8427b808e82931fbc0618148811f19140478691086d04c6023806f0046003c3f787fb16162c7c1f088090262052640c815b10020ed427b870c82630f84404832512ba0d8400a8945147a203c2ba85a1087e1fdc07c839910020a244f083b50bd2079c04841058a76143a07cc397013707fc144408f83a6078200ec0bf064a15d40ff85a1067a0074385873e80df003c3f7803105b2008c3fd831706122064400808f042201140378ac910361e8c35987ad10f617c45544097831a143a047c7fb004625641f5830910020c5c40c836105b20d540ca83cd103601be2fb89bf15921a943d581850e92090c4044047801e00f601887ee8047003c3f780230063042440540238ff600c4011880e80630d8411684d30b660d841f5895d12b2250a011c00f0ff6008c01888010eae202419281ff072e2c2c49081a480630d84249830906c208b44c8835b0062247c00684b5040a025c04781e5007a0a843398702807b0ed415740318062134c1da880d0e1900c61848361045a29cc133891f06ae257402884590915008e3fd800f10321fbc084880b09322cb2007c7fb00622064007822d09b2011a007c1310ff6043440580311032000440d800f09ae0d9422e803d101e014c2db80470452008c03b8b66804716dc18286ef00fa008c433403d8ff604c401884f51032) (ReplayFast.packedGroup 6 0x12e02580cf023d109630b84e484bf0fbc12f83ec837315b434581b900f90a9e1538466882f0cec1f34145828a14b206ac14501a901b60a2806c827f051409f4141828a0502068c14501a105860b087f682cf059c3fb416982d21fda0b2c1650fed0c3e18787f6837306e43fb44058a521fda0dac1b50fed06de0db87f680cb01943fb415d82ba1fda033c0670fed033e06787f682bf057c3fb41c7838e1fda0e0c1c10fed070e0e187f687630ec43fb43a987521fda1dbc3b70fed033606687f680d701ac3fb406980d21fda1ffc52b0fed04e609c87f682b305643fb4135826a1fda099c1330fed04de09b87f687fb1a0420243fb8d0215421fcc68109050fde340861887e31a042a943ef8d3a206a1f6c6a110350f9e34f881a87b71a8c40d43d78a8a206a1e1c51310350eee2a5881a875b184c40d43a787f2206a1cfc3fb10350e761f8881a87270fbc40d439187fa206a1c2c3ff10350dd62a3881a86e3153440d436f8a32206a1acc3e710350d361f6881a8677183c40d43338c0e206a198c48510350c8634a881a86330fdc40d43138d6e206a183c6af103501be1cd806e81bf07e406f401d8736007208ac3190229043e0878572816b0cac05a42b98212156a129c20504a5075615c81d485fb051c2ac42fb828e2bea110c32b04410526331814885270e8c14940dd89f20372170c5ab06e10b4e2d5837484d3196413440c386c6030a11ec4270479053e0a3814e82f70f740bd42d1828e1f2215bc14711dd099e18c8266856309141b741c98632072208dc14714dd01e603c811a8517025421241f38b4a201406481f284c70aec11141e38a7a206a07dc0fb0a86139a0a3c147039f04243f74147873e1fdc1c9839d0722078c03b80651012051c142831f072a0e9c15581e7077a0b6422d800110360c4c0e781f7900a2c143fd4147828e0e741c9839f0fee078c40481c100ca17ac5a9839d07260e7c3fb81e310120eb40e08321072207da0f1c39303c620220f8c9d51035078e1cf87f7073a0e440f1813303e201f20f1c39f03c61fda119c2fb056e1cf20efc80f016210fc0ef824083e70c8c0f982eb069906ee0298853070a25640dd898484630e4c3804221877e0d1a105c1a30786105a031c07708b6018c10382ae83e300040c3c1871035078e44b8001116e206a0c3c1871149073e1fb83ae830b150440d410f93aa043a0b8c6d710921b2c138833313a1017e375805e82d718d4319846a82c705ac3fb40ed872e03b20a6caf70f2e1102098c245070d044e25d87bc81db20cc3cb8af681a713742e740b18b5a203a04dc0ed0161010629187f6806f2854412402f830e1b44217401586ee0de413c812704c5002e04d800b103601043f7802f0c92147c01b837f002a20241cb89f50e7e12dc2b983310aea0c9c261856910210056017851f006e0104585837f03fe0054243887d0fee1e5440240158c9200bc28f8037075619fc2e8809b096e0dfc0ff800b0e8a1ea406988d9075616742d187fb062e0cec427801505a21c82069c649006e026c02087ef0d1e26ca04dc041165a1fba04cc3ab0e9d0106324802f0a3e00dc0e882fd093e1dca017c02f006f002c2aa881a805f1924017859d153e00dc18b80410c86203c259847f0b42088201bc02f0c921fec2d185ad101e0264347847f1022149417e82d2805f00bc04d80370fed02663248098817b150c476409b8c9214a41db8aea806f192401785e1019200dc00787fb100a0c5c11080410646203c27c87ef03a20d641b3880908720e6404d8228806f178406480450b82002c40d81f9017a2024335832507320d2c39f87470e8a1d543c687a901a6194c2ba857905c209ac1bb837d07ae0f6409381250226135428e814d0e12212401b86ce8227110c223877a81a70c9c2648580817b08ec32483ab017a0f8c36880d30fde0db427c84f107c2203c4088435096e123a069c6490bc219fc28881f90192040c2fe880512361cfc3a387450e961e3436c87a9018e034c1ed880e81a707e4324845f01be026625b84c10c01010618b8682805f192454f847f0a4a00bc32486850756202456587f707221fbc05f852506fe19240ff8325067a1d143d480990e7e1204005881b09f2010435a880f064e15d419840998aee17542bf406f86ee2a6c1368112805f074435a400b801602642f3802f0a7a11fa017c0d3005e1924037868d0d41034e33c8099805e192404c84bd113e1a842a28626813300bc005864901321b440f886bf0ae502661838980805f192404c802f0a4a12cc35a80d30eca00f2069c60f046618fa017c00b08fe192401740998c922a7c017c53d0a3e05c2005c6490c0e1a742f086070b9e151432486070bc20ac431f83050e22119c0c2800b03c613741188ac30515002e00586490c0e1784158863f0a8a1c4403e809911e20c1447088eb08ce061422e84cf08da00bc529800905162b0c1b4811f0079002e32486070bc20ac431f85450e2201f404988f1060a238423388eb030a2bac2e7869f0262082c20083bb001600240e78191099e058c39d80d2856315142f08649097a0ac403e455789a61632174c45b040e0ba22aac001101514ee02985b70b12124622b80330921121e064848689371d241a5426388ee1cc2115c0530c4a098c115849b001900162e18004838b07143fb4101809a))) (q (q (ReplayFast.packedGroup 6 0x7c412e86a9095a01f423f83ad05920f9a00cc1d70e7e011419184c30aea1f4c2cf81730e9605240a380c909de1b543b387450df21ea43a3878d0db61e4411f86d30dba1b5c3c486e9035a174c2eb88490a2e14140aa801909a906b62cf8575098601142bf857d025e110c07184ab09be06b43a1418783e2134c0c383ef007a0f0c0de86c10ad9061e4028323008a07c41eb803d07ce0ef43918346826b002c0f8830f080a19fc18f82c108fe078c2878139026a0fbc1f6825f06de1002093c33109b21902087c23b001d02f60f582e9030e01f2030c331089500d63fd880b021200d43f7403d86de0f0c3b2807d0d821d8201ac1f1006a202c01e800b049201840c2857101e60fb416b80bd00f9018640780030e8a1ea40fc87470f1a032421f85810ca6135428882be800707e40014035901600f40fc8003001609243a286d90f5220442778735028e042401a82e703b20904030834110322b242ec888b134207b453c82bb0446111c38f80a78dce010a030c1f900061d1436c82e703b2090427787350e7e1d2c0a38109103220142ec83230292085c0c789a10f8e1b5a01ac80b007a07e400187470f1a002c12487450db21ea440884ef09861b6c39f87910eaa051c084833f101e206417981d9048200d4030851713c61dbc38c810f0aea117423d80a6821f14441088341098601141b484550a5e078c26f840b099a036433f88cb0b020d7c14386550af20ef4404826306ed018601a8819019207e4063817509aa10ec030845d08f611c2030c36907ae078c0e280c90eca01f403f84b90086043c37186c10cfa1bac4f1842d00c22024093815486d30fbc1f6857106de0e1403e433f801620640fc80030e8a1b64064873f0e961b543b3814705e6076401a880506d2022c40486ab14ae221a045c287030e1d9408e80d90f9e224c28540738dc61efc02180730116102215fc1f1030a03cc2b6848d07d907161b780fe810f0eb407f403d810e00f2069c45701a5021e3fd880b0016021c0e282498b5620620e2c2e703ea071412481f10776202412187450db21ea437c8241042220642ec82be849307142028819028e0b9c0fa85d902261ccc14e805704921eac0d2880e8493051c0fa8749067e236c05988090762058a043c7fb0016202c40c85ab03f20bcc0e282490e8a1b6412082110206021c35286f90f520afc2e88405061e19fa15fc5ab138a10142b9856d094606141cf862c849307e446d824903d62022124c1f9028e0cfc46d80b31012061c174807d00ca10140b1408785e6051c3a286d50db21d9c1248241056e106415f808685530ba40c382a902c50e9e1d38416885b0c641d7442b8cde21221ddc40503e20ec433f81c5001615b42b983d7092a12e418e807d074e258a1c5c5c90b190a8e09c83f502ce21cc151838a81330d6404bc1390711014628f83090e1a08b4368842f013226c404a84b900a2025a1d9c35907cd0e7e2f8861d092d0d5628f81d106a90e461dd850d07720fd40748434827b101409e438d88a21ac418d43658c1a04cc03e41b788a206dc0e383b906c90c6e218843305fe1b4218ac1d314750bc618a80e885d30e7c0f5813307110aa6032807c80db0ef41f3402985560aa4014806c848f12ec31f4235869a0f9a0cac3d712b105ae0c283ec82630cc41f340d38786034c24b411986360c4c21b4115869a205421b401d87aa0074222806e82271b543d38a6281ff0e441f340f3830a0fba074c39d072601f2051c34d07d9025e15180a280ab002c00486bd06620f9c1ce88e1072601f409888de803f0e5c40440098012091c260848509110026123800b076600242908247097601f42578501001611fc00f85491529007e03b8521048e002425d807d095e140423f801f08d6002a00fc195012d0026004867b048e1304005801f0766009200fc6bd048e130400483b700ee044c1748643085a10ac290807d00160ecc54a801f08e6015417880f301aa046200fc4490942007c237407780120edc12384c1001601dc22b896112be0512004c2470906002203bca95001500262478479048e1af4260848b0912084429080e900ee03fc1b384dd0b6208d4004844d02d6044c1c6872100da03b415640ff848e1304244852100ee09dc24784790d7a10e431c802480ef091c260848f08f2122407f82470982122c247848901d2045429086bd001619fc284807708d713ac54a41158a4211e435e84c1046a0db4004844d022a044c02a8470822b18dc31a8439147e11ba074c2470982122424784790d7a03a433f80ff8c6a0096235802508e503a635e824709821224290848f001619e42848113152a03a42cb4077862e258403b861100f901de03b811506ce03fa259c431086a09dc1b6448f848e002c1d982470982122412384c10d7a140423f85e712be19fa076c7fb101203b44024485848e120e00583b388ae2a521c6c3b7008219fa1c0c367038610e2174c4d91211091e40784f5001504f61db867e826313041234095871a14342b7809507660ba409e402f8a3e08ec2aa800f0756012433f81fd005e04c2133c39f074e01f418c84bb04ce07241c083310ba207fc2ba80510976201417687450f52252a1fac06502cd063e0fc88c714f104fe142847d07ea0e1c0c7813e89030c641f34215842a1c22220c4e9032a0fea213c13707e9) (ReplayFast.packedGroup 6 0x1cfc3a2807f0fba1d5436c87350b3a0ddc0ec88cb087e0042045c1470032174433d8a9f012e20241928ab701160cc4260858d1529028e0a382e71602201441e82b90daa0cc43b383e7077a1c742b0840e80c7051c0fa82e70d5a16ac2ec81130ece1f2c399871d08320b84169829d0346129416187b303b20f2c392402390160064022806300061cfc36a87ad0ece13d42768023101e1fbc05e80a31032204401080f50b2a246427385750b46113c1b8858b060217c431e846908cd028e0a388051032204415c83310659018e00c880b014602fc03187ee817f0c3c0fc8147017a2064010867f00820ffc23f842d0666021c40483e70b9e0c9400b83bd070a09ac39f8301054e01f43aa863d09760ddc2ce880f087e232a031c341061e00640fc81470d5a16ac17980bf01a219d403184fd012e202400b87450daa1d9c3b6820b13da1bcc3d489e2812f0c6404b406385e616ac0fc814701ca202400b87450daa1b643b3824100c60adc20c8211077a06641af810b12060592072c49d06320e2401e8137019e0032068c2f30b561ab418781f90cfe01041ff847f085a202400b87450daa1b643b38241056e08441de835f07da03c407a82cc817f0bcc2d586ad03f2051c2e8840b022613f43b387cb0eda0adc20c862b0586068c10683df13c620ac00b40a3861e051c05180bd100a2064010867f00820ffc23f82b906620f9c1f78197059102f61838818814707e405182fd1009028e17985ab0d5a07e40a3880510660bec3a286d5078e0f243d486f90ece276453284190da61f14301855e807b00f4154408f8df20b82031c241121e104201ec1c10179006600c88150016018c01e8819011e0edc05f82290756202405186d1083e0504060815a81470064031803d0146034405f40a3902a028c0ca811481a32054072808f077a0edc06083ab101208a40058819102a06bc0c280f301a215b205fc019007a1fbc031881503a202fc072c0e5086d02fe00c8063007a03a43f7808f035a07440868100811f205418a80e9034d00f600c8815007a08d40b581a107560edc404822900c6002c0ff832503661fbc05f835704220b5404782d90ff609244b641b3902a028c1eb823503a20454165807d0142002c40c8815046a202406480d10cb505061b783e6807b006401e87ef102a05ac0a0403d82d600f20d6c67d057d05ae00c80e900fe0d341de81a107560edc0b582288343018c00c81a1034f20540c383e68343006440a835901d2074c03184390142024c071826100fe0d341de816b801620241cd87fb103209240d0806e81c710140b1840d02cd018e00c881500c6106c071414182d626ca072c1a712b1018e00c881500c6038e0b581ad01c5018e00c80e3102a018c1b387ef06c2002c1de83590846050433f81af030a03cc2b785c901c906be4088805003e1dda0a0c01906b2038c40a806306ce1fbc0058819080a202406089b301e60346360815b0785018e00c80e3102a06b40c2816b01d21a2c40a81ad02d603a41ce8359077a08a41b387ef06c2101428f880901a2050433c8063080a1b044028253073217e4423800c835b0d9c0d640e380322054071834d06c605ac0d6c9b30fdd038e1b680e3007b00640e881ad001620543fd8819100a07e417585d90e4e00f41f685bf030a11642fa81de835b006440a8229086a0ee40d3c3d707d9043e0058405027a15bc072c4950639038e1b68019021e0d644048815083603a403f83bd00161fec40c880504920a0c19580c9008a0e6439f87470e8a01bc3c380eb0e961e343d4834701c60fbc2b883c301161b044d440e3830a078c408840b01ca038c33f8a690a22031a087c35910122054074800b080a0db440c810f068604d44074191861211920c3c433086206fc3bc417383960ea421a410186ce04020aac0f10e2901be2ec81f50226191c3ac873306ee0a4c138806e82930f0c1f341358972196a087c219039620541ac80e9072601940b183f5019a06440dc40b19022203c2df8459087a122c07181ae8117203c058843f031d020e10c8805006b0d8c0db4019803200d440581090fde002c40c81f10476003c402808301e60afc3608a070785020e01a880b0476003c402801900162064408866305de176408487ef028e07fc50382ed06461cfc3a2874b0e6a1ea40a48299053a0694407808300b6016401e83bd068e0d2415d81db01c620b201ec1f107da0f9c1eb803c81070bb436a87670fde0eec40488b904da020c0d94019806a202c08487ef001620640f8810f008a051c09a80c9100a075c39f87ad0032061407983ed057e17c41de86c10f0e0f0c06c85750b3e109200cc1f102121fbc0878135100a075c36a87670e7e1d2c064800b1032204426184ef101e014c0c3845d003206b421d8443088e11c40d388090116055412d825902e5069e02283230aea1f4c3a586ab0926088433780e3043a20920b9c32302920fb412f83bd07d6235c40482f7034e22e200cc1d70e7e011419184c30aea1f4c2cf81730e96052436a8767028e08fc00c86d309fe14e20aac1090fde043c402813503ae1cfc3a5881109de203c0c3845d00a6002c40c852f003206b421d8154835b075c39f80450646130c2ba87d30b3e1d143d487470f1a1eb4064857d09aa174c2eb86210a2e162c36684db0d5619c20aac1e307ae)) (q (ReplayFast.packedGroup 6 0x17640ff83a312b61d143d485670ca61b6408382170b5628541758a030e7e0c8c0898733053a016c14989a10eb2191c0378709077a0f4c1f681710a5e1454283403b800600c402a82b300b2006440c8063007620244ed83250206017a031c01913b6000c1b188050646070c081803100aa20641db82b300b208ec00c805f10120d640a483ed028212cc33b846105b60264049854f02c61b84194405f8b560bac2ec81ff072e090c1a18113031e1d143e587330886111c36c87a9053a076450a808100be01ca02cc05900c31fbc27b801880b31fec0188003080e006427a84ed101e204402984d308ae0af40dd404d86ce1fea023c39d059a0fba020c4310872071c074403b86b20ea41d983ed086610c40c587788063006401889da80670634585887c805700ac3fd40318062237c00c40318062000c00c803b006500f61ce80e911c2091a01dc03b0bb2167c56487a70f961fec1758a1d100a0acc11a85f1137e1574316403b8746117c08187fb0076201440c8313007a0cec11a403d86c60d3413b811902aa01f201dc1ff064620cc00980eb0e7e1d14551874b0db2175401d88f902fa0752019c031000600cc0e1803d100a28743fd403d869a0d8c15983b7086500ce001803108be20643fd831302060edc2fe8805002617c41f383bd06b2007c075403180622064001810d100a00ac0ff83a315920c8c3d5874901920cf2018c00300a60d9c08683170b6e001c0b7800306260cec1ed83170b6e18f401980188057070c1b382b3076e10cc1788380802f0a6c0a5837c8007000c4054007917e05ba001c1090fde005c0038003003208ec015818d064613d4276880f102214ec40c82ef061500ae11d818d0192146c0ff8045074206ac503811b103202f439f87470daa13d4276874b0db61d9c4078811015e055c02d80590056202445c82210246049416e88d4805716dc13383a700820fb200bc80b02121fbc00380030032005c405823b031a0bb439f874b0062142c06c87450f520c1c0ff802b0b6e13b4408803d0676139c020c30706ea0dc454f81c900f900f618383e707de065c182863d00672a7c1ba8a9480630c1c1de83bf10120ec403683330cee19fc1c48139153d00ae11d818d101e107426c8331026216d41f783bd00ba065c285830501b2049c57784bf013e013408b4017800608ec0c6880b000e206417780190d5a17640ff8147069e0bb41de83bf0e8a202439a83b1053209ac1c34007800600644058007002e2064010830700c208ec0c6802b050e20240a386610356146c0eb80c90e7e1d1c36a874b0db61d9c11080af02ae22e410f8123010a0be2015c1090fde08ec0c681470356206413e80210cfe14440eb80c909da1d1c40886db02ae13d402b880f055e014c2db8205040e11d400687eb0289005e40c827d060e008411d830f0cfe0ffc020847f001e0ccc043863d0c7e0f9c2db8827097d001e00380110005001e4058019000e005c1438809077e06ac35683f2802f202c0e7880b0032001c3568147002e167c11b8323028e06ac356851b01920fcc0eb8a41077e0f243a3874505ee1b6c3c687a9015e05d43798a2110b2111c28184d4802f0c8c4058019000e1ab400184ed09ea2904408880f05b2011c22b85a9040e00ac019840b055d001e4058031039e000c2cf830f101600643568147046e001c33b8063007a20241df801709da0874408808b01b2025c035847f06ea139a04bc147012e02cc02e892f040a1b5415787670149025e0b18169033206d4090841308b61d8c155875504d603da01ec49d00ba00f2031c6770b3e1ab40a38237061e0b0423f80631012005c10e84ed10220dd44a6808b877e1aac0a780cb01760c42031c49d00c5001e00c830f063e021c4048017042213d44078053011619fc04d847d00ba001c00684ed102203bc4b581170642062c0e08238800f001c033816302d206d40a1408b80320c3c18f80871012005c27a880f00a6084427688110cea025c045809b840a1052045c05d0115025e0338207055a0abc2e6845b06e20fba045c00d09da2044077896b022e062c0e0815d08b601f413f82aa810f0c3c24e8087084e0032043c067040e0e5201ec30f007901a61ba85968063202c0e78019000600c400c83c300d1005e1df8147008a1ab4168822103621d343a587410ec6046c117801680d313d4276880f0aae2042031c03d00bb033c066800c806313d4276880f1022014c26984908047019c00640178462051c09782e4802308ec0c640038ff600c44058023002200641d081ab05ce000c064851b0e8e1b5424c86db0ece1a9435680af02ae103c02d805900ba0ef4031801707cd018e0bc80030e8a1ea436c873f0f5a01141d081f505ce15d42d182b903c2090450a821507bd005e198881880230064405802300c602f43f78147008a08240fa82e71032028c04580110cee19fc1d88809064a005c39f87450daa1d2436c87350f521d9c034847f09fa237c22f80870aea168c45980fd02ee07ec0ec8a15058a089c41286e3041a131c021840f0cae02041b98296810f0cc426080ff0fba0c3431e40698cfe07d400c88df010e15d42d18581048210ec1088a2b00ae01a40af8159052e09ac0f2809b0019021e19884c1167900460a381f505ce021c19985cf09020f9c1358809077a0e14192801700fa) (q (ReplayFast.packedGroup 6 0xf5419e83790166032409083b7080a059200ec8df002f00e41d18013004a0bac0fa845f0006000440585d9019200d4399829904d6005c00e88050076117c01c80c9003a004c2ec81f507460bac01a8733053a016c14c89a10eb2000c192834b04da09bc314874507b21b645428a5e803b004c2ec81f507460bac01a8733053a016c14c89a105261d642d5800312b60c8c4b68647031e1cfc3a2821704261d2c36c87a9126a285400e827b0e5e1cc442b86e50d9601d423b89f300860384094819b02fe060a00bc01305d607d42ec83a3019200d4399829904d6000c000880b03e6005c01dc80907560f1201ac6d5040100b62ba80030bee0cac335865d0eaa1eb4422802d06f2296434984c50246114c35c8536804b063401c801303fe0e8c19180c9067a1cfc3a2874b0f522b2401280350006000440586450ff6134c0c6803f0fde13c4408803b10120eac18a858d10e6061a01fc001101619140e88049066a230c40440358ff6004c01c83a3031a0c8c0ff80c9067a1d143d48ac909a613b440884f7006d00963fd801300720e8c0c6832303fe032419e87450f522b24269873f0e96000c000880b0c3e00d427b864509e2204422b803b10120eac02f875b0d0a19fc2b28024807717ec46240398076013c00985ab05d607d411d861f000600044058645027a07f420283b70396176403080630fde2c2c01c880500ca202400f832511fe044c17a896d0e8a1ccc02b86d90f520a640b18167007e07b413680ad028605b45424065876e004c30f8645027a07f40e5800307c2083c1e2817312c604cc163810f051a0fdc1ae83f0807308ec0fa8341064621f41b6896d0e7e1d14219874b0db20ef4285803f00721f82031c0130c3e000c000880b0c8a030c09a865b095a0c742e585c90e4203b4108849706061872030c0130b560bac00185d90bee27143d387cb051218b2027c0030002202c01d8645027a10141db81cb0026187c3fd81ff009e1fbc01987450f522b2426989b300bf16341c585f300b30b541fb404f9016214c09a886b0669012e0388ab2807713dc3f780130076117c23180590ff62a54001800110160edc0e1801305d607fc02286a708be135c22b861b05422014191805f003e0184025800d00f20d94027811f0166246c4b6874504221be424b85f105a5018600980030d4e115c000880b08be01140e184d70542201402f801f076e0184031867700ca044427440658646070c00180130d4e176408b80d907c60d9403f806503121e8c3d5874b0e92142c48d827501760942032c43b09a211b448d84a3011e1d12031c45700060594099813907f6138a030c4570651017e19182eb03fe17644ad818f02261d1421d87cb0db20b84054893480b3000c00986a70cbe016201dc45f04760164269803a80b307fc022800300261a9c2ec878f0bee2ac444d84a9094a1e8c16f87ad108a29641128a4b008e114c29981e907ba0632023c6a70ede1dd439b86d30cce14d44ee403b952a00de22b87ef0006000440581bb00a60af2016c66b06b5007600e8002802f07fc4e2801709361eaa00bc0b9018a0c94001866b074607fc4e287a30f561d5407e8713002e1b2c4d0826d0c520f6436b40138026000c000880b1032002c02a851b005a00dc40484ed1022276c08182550076201201bc5a30aea03240ff8003069603e439f87450886111c07e832713461ea42638036805b206400580130006000440584f5101e03240ff87fb031a21f4276873f10221d2c4ed85b7062e1af4001800106ce012402985a7037620241bd8211005a07ba009c8190016004c40280030002202c1db88190d7a17f44ed403d80162062009c03d0682000c000880b076e08ec0ff88190d7a0154009821b038603b402383bd01d625dc0fb829506a5011e21a83890266238201ec0030002202c40c87fb062e002c35e83b70702276a011c21904c20ee417f81330276008c0b04035809a1fba018c21b0aea0c8c2d581f9123625b439f87450f5a1ea427086230acd000e001806080330e640fc804509f60f441678213031e15fc32384430aee0052009c80501ba1fba001c0030062004c00c8035007a0acc1f4880500aa20642d5851b019207e4159822912361cfc3a387450e961d5436d878d0f5213b4063817513b2011c0a083ed04ee10d41dc83711021011e191851b01920ef41ac80e909f6202403f8213042e0e643768015033e10aa01ec0350206006401e80418a3600ea01ec003056600c41f48804807703242d1891b051e1cfc3a387450e961e3436c87a9018e037a01ac031000601343fd82b3096a0f340e680e88057086401a402184320c241c0401380060acc015801913b6000c00980310032237c1f4823b004219e433b80d302920f0c02340218386086433f840b07220fb41ce80e9077201940208163021601a454a40138032276c11d80310006006408180830042206401d84f5002500ee19181f90be20f9c1de8977068a1d3431187848043000c0e1803104320084127837f086a19dc07483330fba00f4267402b800600ac03040318032276c08180590062000c02a88190b560bac2ec82b300760e8c0ff801902261f2c39989a1053a0a6402d826b00c62024141832504de09b4037805f0e8a0ef436c83e7020e24d42f882230c5a1c7c25380a680c7000c1ac8b2080bf) (ReplayFast.packedGroup 6 0xa13dc00280070006000440580130fde002c00486a50d4e0fa440c880506fe010403b4009800a002427a800c8013004c00580c9000a146c00381f90006000440588050082246c004873f0e8e1d1440c819d0db61e343cf87a90df216ac06389d902ea003c33486c50dd20044038819f02f60542008c0030cd216ac0028a49049621740d4862f0d0e158a007c005000e002c064880512361cfc3a3878d000600044058041001220642d5851b0e8a1ea40ba81f913b2004440784ed1022115c3cf819d108a003c4f1804b000a000c434885d03521c1c2b1400f800a000c27e800e8017004c00280070fde000c000880b0452070c00586a50d4e00ac40c8805049e0dfc03b8435077a04b2005c00509ea002c402800d8fde000c000880b008a001427682a080171fbc00180011016070c0098045000a001c0fc82290646002c40c824f06fe01dc35e86770aea168c10d84350b820ef41a289770e9a1d443d286d90dea27142c088831506110c04482328017004c19187ef0006000440581c3000a001c0fc82290b5600440068511002a20244dd800b0e821e9448d80bb04ea0232005c0030fd2002c19c4015893a017400a400d800a001c00980110b560c8c0fc80030002202c2768811001a1d043d2827512360cdc05d84cb09a229e42c085d70c9a15e450786cb0d8e14c4378875d0dfe0e9419c812b0fda039c364400d901e1fbc0e180130452000c3d787e90dee186c00583391012127402e800d002a008c0338677063e0daa008c4f50009002e4078005000614bc299881108ae138a002c013000a000c000880b03a2005c00582450c8a101409e82a30815002e0088013000a000c000880b002e0ed440280c912361d143d481f904760914005864510320924171803113b2006400f86c08033000c000880b0c8a002c3a287a90e7e1d2c00981f904760ed4402824503a2006c2e8840b0b0a07b427e8355016204d42b6850d0c19005e00980050006000440581d1003a004c00180011016006410c8809002208ec00281d100161914202813d08160c7c1aa8811098602d400b81350ada143429f816502ce0ee403e805d054a2a7421a4017800616fc0488459002d0066009800510120044001800110160744141873f0e8a1d2c3aa87a90032007600e880480330044009832500060f5400c80270079004600980050006000440581d1009a00443fd401582c60594033813702720a040064005800a1fbc00980030002202c0e58645027a102c24f89b2800b000c000880b0026001400a8245100a19141c783e1078a1b4421a83af053e1b0400d40158026000c000880b000a005411d8341048a0db43228465063621c41584015802a004c001800110161fbc12287fb08160c2400586450a3e00bc0288465084621cc1f2880f012a13cc1c181051021005600580130006000440587ef048a1fec18486450036064411686c113660a141f585cf049a09641fc85f31659001640480210006000440580130fde07e4141839909f20c9439f87470e8a1d543d686db0f1a1ea4002822900161914124818f0afe07b422184470aee005401284f100522062012c447088603040cc84cd0e12054a002c0130006000440583250f5a1d5427c83990ba208a4005864500361a1412485110a3e031c2788005004a20642eb85d30053000c33580011016004c4078811100a0e3407d83b9086a0ef41a883790a4e09a43844025800600044058013037e1b440e983b9005209fc23f4005808a000c3aa874b0732004c0a680b707a209cc10980048043000c3f780c1073227d439f87470e8a1d2c3aa878d0f52002c40c80250a2213c40c6814d04e60aec0ed80270042036c10184470139009e2eb85d3002b0c941cc80030cd6004c1ea814d04e60aec00a40258016206400980030002202c114839913ea1d143d4873f0eaa1d2c00d818d0ba20f540a682730eee008415d81db03ba036c38c8203088e215c2c1857704f1008600183d50e5200b200fc285027e0e1c550842107d500761b1864504c9005e02c848a802b076c00a40118c8a12d2007c44109c5001e4ed84f5101e040c27687fb000e134c01b8810800f13b40018001101e202c02680170192000c000880b009a004c0038011001e2042008c10d00260c2430f800303ce00440c08211096208a455787b50ea6009a007c05300060004405804d002e004c00385f7001e1a9c022801d0ba20634114801f1012008403d8587045a01f2010c2e306120f3c06a8257085202aa00fc34b0fca0ad200ec575000617dc3538ab10fbe1e8c3d387ad108a1f2c52c8a83044a035c22984a50952011a00bc80b021a004c0018219038600841e0880f00a6047c08e819300ba081411e849d07f9003e0098007009a16742cf87fb06120a44115880e800f013440c87fb101e003c12785b704521af402a8053000e10c2009c017101e004c00e85c50f561d2427c87ef090e005c407801300060cbc000880b03a219141db801f100a0d8c201843308722574050809301c5007e00b880f0026000c19784050002202c1db85c50f561d24322861f123602cc0b1828b0ae5007600e80030002202c322818d0ff6005c407801303fe069419187a30f561d543a4803303a20124404801f0cd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2266286 : (runProg 6 (evenMask 217) (s2266286,get4 s2266286 0) p2266286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h60 h122 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have good : Claims4 f s2266286 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4014 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 Z883 50),Z1600,(R Z2830 u39 39)⟩,⟨(R u7 Z335 7),Z1054,Z1905,Z3211⟩,⟨(R Z545 u67 67),Z1212,(R u37 Z2291 37),Z3425⟩,⟨(R u7 Z725 7),Z1475,(R (R u50 Z2565 50) u58 58),Z3668⟩⟩,⟨⟨(R u65 Z63 65),(R Z940 u3 3),Z1637,Z2861⟩,⟨(R u71 Z370 71),Z1111,Z1957,(R (R Z3260 u123 123) u125 125)⟩,⟨Z599,Z1233,Z2359,Z3506⟩,⟨Z764,Z1514,(R u50 Z2650 50),Z3763⟩⟩,⟨⟨Z160,(R Z992 u28 28),(R u50 Z1728 50),Z2910⟩,⟨(R u42 Z453 42),(R u7 Z1148 7),(R Z2060 u103 103),Z3310⟩,⟨(R Z649 u69 69),Z1341,Z2414,Z3564⟩,⟨Z795,Z1555,Z2700,Z3823⟩⟩,⟨⟨(R Z270 u5 5),Z1018,Z1822,(R u57 Z3014 57)⟩,⟨Z505,Z1187,Z2214,Z3351⟩,⟨Z699,Z1425,(R u44 Z2454 44),Z3613⟩,⟨(R u65 Z840 65),Z1580,(R u126 Z2781 126),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4062 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z912 u90 90) u114 114),Z1614,Z2836⟩,⟨(R u7 Z340 7),Z1064,(R u37 Z1912 37),Z3232⟩,⟨Z574,Z1219,(R u101 Z2304 101),Z3445⟩,⟨(R u71 Z739 71),(R (R Z1496 u89 89) u125 125),Z2613,Z3696⟩⟩,⟨⟨(R u65 Z67 65),Z948,Z1642,Z2880⟩,⟨Z410,Z1124,Z2031,Z3273⟩,⟨Z612,(R u57 (R u26 Z1245 26) 57),(R u126 Z2371 126),Z3512⟩,⟨Z773,Z1529,(R u50 Z2659 50),Z3780⟩⟩,⟨⟨Z181,(R Z996 u28 28),Z1751,(R u57 Z2921 57)⟩,⟨(R u42 (R u26 Z459 26) 42),(R u71 Z1163 71),(R u44 (R u42 Z2119 42) 44),Z3321⟩,⟨Z656,(R Z1364 u28 28),Z2421,Z3570⟩,⟨Z799,Z1559,(R u101 Z2729 101),Z3827⟩⟩,⟨⟨Z291,Z1022,Z1850,(R u57 Z3117 57)⟩,⟨(R Z518 u3 3),Z1194,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3372⟩,⟨Z703,(R (R Z1442 u90 90) u124 124),(R Z2482 u108 108),Z3617⟩,⟨Z865,Z1584,(R u126 Z2794 126),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4144 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,(R Z1628 u28 28),Z2843⟩,⟨(R u71 Z362 71),Z1076,(R u101 Z1932 101),Z3236⟩,⟨Z580,Z1223,Z2329,Z3458⟩,⟨(R u71 Z746 71),Z1500,Z2618,Z3716⟩⟩,⟨⟨(R u65 Z71 65),Z958,Z1654,Z2885⟩,⟨(R (R Z436 u89 89) u105 105),Z1129,Z2050,(R u126 Z3293 126)⟩,⟨Z626,(R u57 Z1253 57),Z2385,Z3524⟩,⟨Z778,(R u126 Z1536 126),Z2679,Z3787⟩⟩,⟨⟨Z186,Z1000,Z1773,(R u57 Z2925 57)⟩,⟨(R (R Z489 u90 90) u106 106),(R u71 Z1171 71),(R u44 (R u42 Z2132 42) 44),Z3327⟩,⟨Z674,Z1373,(R Z2432 u103 103),Z3577⟩,⟨Z803,Z1564,Z2753,Z3832⟩⟩,⟨⟨(R u7 Z304 7),Z1032,(R Z1868 u108 108),(R Z3129 u62 62)⟩,⟨Z525,Z1199,(R u44 (R u42 Z2227 42) 44),Z3382⟩,⟨(R u7 Z710 7),Z1447,(R Z2486 u108 108),Z3645⟩,⟨(R u50 (R u26 Z873 26) 50),Z1589,Z2806,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4162 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z924,(R Z1632 u28 28),(R Z2856 u103 103)⟩,⟨(R u71 Z366 71),Z1098,(R u101 Z1936 101),Z3247⟩,⟨(R Z595 u108 108),Z1227,(R u42 Z2340 42),Z3500⟩,⟨Z758,(R u26 Z1506 26),(R (R Z2644 u113 113) u123 123),Z3754⟩⟩,⟨⟨Z155,(R Z969 u67 67),Z1658,Z2895⟩,⟨(R u26 Z446 26),(R u7 Z1139 7),Z2055,Z3300⟩,⟨Z635,(R (R (R u26 Z1311 26) u28 28) u58 58),(R Z2406 u39 39),Z3536⟩,⟨Z788,(R u126 Z1546 126),(R (R Z2694 u114 114) u124 124),Z3810⟩⟩,⟨⟨Z261,Z1011,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3010 57)⟩,⟨Z493,Z1182,(R u44 Z2177 44),Z3335⟩,⟨Z686,(R (R Z1390 u89 89) u123 123),(R u44 Z2442 44),Z3593⟩,⟨(R u1 Z817 1),Z1569,(R u50 Z2766 50),Z3855⟩⟩,⟨⟨(R u71 Z321 71),(R Z1046 u5 5),(R u101 Z1891 101),(R u126 (R u122 Z3201 122) 126)⟩,⟨Z535,Z1205,(R u44 (R u42 Z2238 42) 44),Z3388⟩,⟨(R u7 Z719 7),Z1470,(R u57 (R u50 Z2497 50) 57),Z3661⟩,⟨(R u50 (R u26 Z879 26) 50),Z1594,Z2813,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4034,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u50 (R u26 Z884 26) 50),Z1604,(R Z2832 u39 39)⟩,⟨(R u7 Z336 7),Z1056,(R u37 Z1908 37),Z3215⟩,⟨Z546,Z1213,(R u37 Z2294 37),Z3427⟩,⟨Z728,Z1487,(R (R u50 Z2566 50) u58 58),Z3670⟩⟩,⟨⟨(R u65 Z64 65),(R Z943 u3 3),Z1638,Z2863⟩,⟨Z386,Z1112,Z2011,(R Z3262 u123 123)⟩,⟨Z602,(R u57 (R u26 Z1239 26) 57),(R u126 Z2365 126),Z3508⟩,⟨Z768,(R u26 Z1517 26),(R u50 Z2651 50),Z3775⟩⟩,⟨⟨(R Z163 u3 3),Z993,(R u50 (R u42 Z1729 42) 50),Z2911⟩,⟨(R u42 (R u26 Z456 26) 42),(R u7 Z1149 7),(R u57 (R u42 Z2067 42) 57),(R Z3315 u124 124)⟩,⟨(R Z651 u69 69),Z1359,Z2415,Z3566⟩,⟨Z796,Z1556,(R u37 Z2710 37),Z3824⟩⟩,⟨⟨Z285,Z1019,(R u44 Z1833 44),(R u57 Z3015 57)⟩,⟨Z509,Z1189,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3352⟩,⟨Z700,Z1426,Z2459,Z3614⟩,⟨(R u65 Z849 65),Z1581,Z2783,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4076 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z914 u90 90) u114 114),Z1615,Z2837⟩,⟨(R u7 Z341 7),(R Z1070 u69 69),(R u37 Z1913 37),Z3233⟩,⟨Z575,Z1220,(R u101 Z2311 101),Z3446⟩,⟨(R u71 Z740 71),(R Z1497 u125 125),Z2615,Z3708⟩⟩,⟨⟨(R u65 Z68 65),Z950,Z1643,Z2881⟩,⟨(R u65 Z415 65),Z1126,(R Z2033 u39 39),Z3274⟩,⟨Z615,(R u57 Z1248 57),(R u126 Z2375 126),Z3515⟩,⟨Z774,(R u126 Z1530 126),(R u50 Z2660 50),Z3783⟩⟩,⟨⟨Z182,Z997,(R (R (R Z1762 u97 97) u106 106) u114 114),(R u57 Z2922 57)⟩,⟨(R u42 (R u26 Z460 26) 42),(R u71 Z1165 71),(R u42 Z2126 42),Z3322⟩,⟨Z657,(R Z1365 u28 28),Z2424,Z3572⟩,⟨Z800,Z1560,(R u101 Z2736 101),Z3828⟩⟩,⟨⟨Z293,Z1023,(R Z1865 u108 108),(R u57 Z3118 57)⟩,⟨(R Z519 u3 3),Z1195,(R (R Z2222 u105 105) u123 123),Z3373⟩,⟨Z704,(R (R Z1443 u90 90) u124 124),(R Z2483 u108 108),Z3619⟩,⟨(R u26 Z866 26),Z1585,Z2795,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4150 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,(R Z1629 u28 28),Z2847⟩,⟨(R u71 Z363 71),Z1080,(R u101 Z1933 101),Z3237⟩,⟨Z583,Z1224,(R u42 Z2330 42),Z3463⟩,⟨(R u71 Z748 71),(R u26 Z1501 26),Z2626,Z3727⟩⟩,⟨⟨Z87,Z961,Z1655,Z2886⟩,⟨Z440,(R u7 Z1132 7),Z2051,(R u126 Z3294 126)⟩,⟨Z628,(R u57 Z1254 57),Z2388,Z3530⟩,⟨Z780,Z1540,Z2680,Z3789⟩⟩,⟨⟨Z187,Z1001,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2926 57)⟩,⟨(R (R Z490 u90 90) u106 106),(R u71 Z1172 71),(R u42 Z2135 42),Z3328⟩,⟨Z675,Z1384,(R Z2434 u103 103),Z3579⟩,⟨Z804,Z1565,(R u50 Z2754 50),Z3833⟩⟩,⟨⟨(R u7 Z305 7),Z1034,(R Z1869 u108 108),(R u126 (R u122 Z3195 122) 126)⟩,⟨Z526,Z1200,(R u44 Z2232 44),Z3384⟩,⟨(R u7 Z713 7),Z1462,(R Z2487 u108 108),Z3647⟩,⟨(R u26 Z875 26),Z1590,Z2807,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4166 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,Z1633,(R Z2857 u103 103)⟩,⟨(R u71 Z367 71),Z1101,(R u101 Z1937 101),Z3257⟩,⟨(R Z596 u108 108),Z1228,(R u42 Z2342 42),Z3501⟩,⟨Z759,Z1508,(R (R Z2646 u113 113) u123 123),Z3756⟩⟩,⟨⟨Z156,Z970,Z1712,Z2906⟩,⟨(R u42 (R u26 Z450 26) 42),(R u7 Z1141 7),Z2056,(R u126 Z3304 126)⟩,⟨Z637,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2409,Z3545⟩,⟨Z790,(R Z1547 u90 90),(R (R Z2695 u114 114) u124 124),Z3811⟩⟩,⟨⟨Z264,Z1014,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3011 57)⟩,⟨Z496,Z1183,(R u44 Z2179 44),Z3337⟩,⟨Z687,(R (R Z1391 u89 89) u123 123),(R u44 Z2448 44),Z3596⟩,⟨(R u1 Z823 1),Z1571,Z2769,Z3861⟩⟩,⟨⟨(R u71 Z330 71),(R Z1049 u5 5),(R u101 Z1892 101),(R u126 (R u122 Z3202 122) 126)⟩,⟨Z538,Z1206,(R (R u44 Z2248 44) u60 60),Z3390⟩,⟨(R u7 Z720 7),Z1471,(R u57 Z2503 57),Z3663⟩,⟨(R u50 Z880 50),Z1595,Z2815,(R (R Z3996 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4047 u60 60) u124 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z891,Z1605,Z2833⟩,⟨(R u7 Z337 7),Z1058,(R u37 Z1910 37),Z3220⟩,⟨(R u44 Z564 44),Z1215,(R u37 Z2296 37),Z3437⟩,⟨(R u71 Z733 71),(R Z1494 u89 89),(R (R u50 Z2567 50) u58 58),Z3677⟩⟩,⟨⟨(R u65 Z65 65),Z945,Z1639,Z2866⟩,⟨Z387,Z1121,Z2025,Z3264⟩,⟨Z605,(R u57 (R u26 Z1242 26) 57),(R u126 Z2369 126),Z3509⟩,⟨Z770,(R Z1524 u62 62),Z2654,Z3776⟩⟩,⟨⟨Z179,(R Z994 u28 28),(R u50 Z1731 50),(R u57 Z2919 57)⟩,⟨(R u26 Z457 26),Z1151,(R u57 (R u42 Z2070 42) 57),Z3318⟩,⟨Z652,(R Z1362 u28 28),Z2418,Z3568⟩,⟨Z797,Z1557,(R u37 Z2716 37),Z3825⟩⟩,⟨⟨Z287,Z1020,Z1841,(R Z3024 u60 60)⟩,⟨Z512,Z1191,(R (R Z2218 u105 105) u108 108),Z3353⟩,⟨Z701,Z1428,Z2463,Z3615⟩,⟨(R (R Z859 u89 89) u113 113),Z1582,(R u126 Z2788 126),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4106,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R (R Z915 u90 90) u114 114),Z1621,Z2839⟩,⟨(R u7 Z342 7),(R Z1072 u69 69),(R u37 Z1915 37),Z3234⟩,⟨Z577,Z1221,(R u101 Z2317 101),Z3452⟩,⟨(R u71 Z742 71),(R (R Z1498 u89 89) u125 125),Z2616,Z3713⟩⟩,⟨⟨(R u65 Z69 65),Z952,Z1646,Z2882⟩,⟨(R u65 Z418 65),Z1127,Z2048,Z3284⟩,⟨(R Z621 u5 5),(R u57 Z1250 57),(R Z2377 u106 106),Z3519⟩,⟨Z775,Z1534,(R u50 Z2663 50),Z3784⟩⟩,⟨⟨Z184,Z998,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z2923 57)⟩,⟨Z467,(R u71 Z1167 71),(R u44 (R u42 Z2128 42) 44),Z3324⟩,⟨Z661,(R Z1366 u28 28),Z2427,Z3574⟩,⟨Z801,Z1562,(R u101 Z2742 101),Z3829⟩⟩,⟨⟨(R Z295 u69 69),Z1025,(R Z1866 u108 108),(R u57 Z3123 57)⟩,⟨Z522,Z1196,(R u44 (R u42 Z2224 42) 44),Z3375⟩,⟨Z705,(R (R Z1444 u90 90) u124 124),(R Z2484 u108 108),Z3620⟩,⟨(R u50 Z868 50),Z1586,(R u126 Z2799 126),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4152,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,Z1630,Z2850⟩,⟨(R u71 Z364 71),Z1091,(R u101 Z1934 101),Z3245⟩,⟨Z593,Z1225,Z2333,Z3469⟩,⟨(R u71 Z749 71),Z1502,(R (R Z2641 u113 113) u123 123),Z3733⟩⟩,⟨⟨Z141,(R Z964 u67 67),Z1656,Z2888⟩,⟨(R u26 Z443 26),(R u7 Z1135 7),Z2053,Z3298⟩,⟨Z629,(R (R u26 Z1309 26) u28 28),Z2392,Z3531⟩,⟨Z785,(R u126 Z1541 126),Z2683,Z3792⟩⟩,⟨⟨(R Z188 u67 67),Z1003,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2927 57)⟩,⟨(R (R Z491 u90 90) u106 106),(R u71 Z1174 71),(R (R u42 Z2142 42) u58 58),Z3333⟩,⟨Z677,(R Z1388 u89 89),Z2435,Z3589⟩,⟨Z805,Z1566,(R u50 Z2760 50),Z3841⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1038,(R Z1870 u108 108),(R u126 (R u122 Z3196 122) 126)⟩,⟨Z529,Z1201,(R u44 (R u42 Z2234 42) 44),Z3385⟩,⟨(R u7 Z714 7),Z1468,(R u57 (R u50 Z2490 50) 57),Z3651⟩,⟨(R u50 Z877 50),Z1591,Z2808,Z3965⟩⟩⟩,⟨⟨⟨Z61,Z932,Z1634,(R Z2858 u103 103)⟩,⟨(R u71 Z368 71),Z1102,(R u101 Z1940 101),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z597 u108 108),Z1229,(R u42 Z2347 42),Z3503⟩,⟨Z761,(R u26 Z1511 26),Z2647,Z3757⟩⟩,⟨⟨Z157,Z976,(R u50 Z1724 50),Z2907⟩,⟨Z451,(R u7 Z1145 7),Z2057,(R u126 Z3305 126)⟩,⟨Z644,(R (R u26 Z1313 26) u58 58),Z2411,Z3546⟩,⟨Z791,Z1553,(R (R Z2697 u114 114) u124 124),Z3816⟩⟩,⟨⟨Z267,Z1016,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3012 57)⟩,⟨Z499,Z1184,Z2188,Z3338⟩,⟨Z693,(R Z1392 u123 123),(R u44 Z2452 44),Z3601⟩,⟨(R u1 Z827 1),Z1572,(R u50 Z2772 50),Z3866⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1051,(R u101 Z1901 101),(R u126 (R u122 Z3203 122) 126)⟩,⟨(R Z541 u67 67),Z1209,Z2276,Z3401⟩,⟨(R u7 Z722 7),Z1472,(R (R u50 Z2562 50) u58 58),Z3665⟩,⟨(R u26 Z881 26),Z1597,Z2824,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,Z1606,Z2834⟩,⟨(R u7 Z339 7),Z1060,(R u37 Z1911 37),Z3225⟩,⟨(R Z567 u28 28),Z1217,Z2299,Z3443⟩,⟨(R u71 Z736 71),(R (R Z1495 u89 89) u125 125),Z2594,Z3689⟩⟩,⟨⟨(R u65 Z66 65),Z947,Z1641,Z2869⟩,⟨(R u1 Z398 1),Z1123,Z2028,Z3272⟩,⟨Z609,(R u57 (R u26 Z1244 26) 57),Z2370,Z3510⟩,⟨Z772,Z1528,Z2657,Z3778⟩⟩,⟨⟨Z180,(R Z995 u28 28),(R u50 (R u42 Z1732 42) 50),(R u57 Z2920 57)⟩,⟨(R u42 Z458 42),(R u71 Z1158 71),(R u57 (R u42 Z2074 42) 57),Z3319⟩,⟨Z654,(R Z1363 u28 28),Z2420,Z3569⟩,⟨Z798,Z1558,Z2722,Z3826⟩⟩,⟨⟨Z290,Z1021,Z1847,(R u57 Z3116 57)⟩,⟨(R Z515 u3 3),Z1193,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3357⟩,⟨Z702,Z1437,Z2465,Z3616⟩,⟨Z864,Z1583,(R u126 Z2793 126),Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4111 u60 60) u124 124),Z35,Z35⟩,(R (R Z916 u90 90) u114 114),(R Z1627 u28 28),Z2841⟩,⟨(R u71 Z361 71),(R Z1073 u69 69),Z1931,Z3235⟩,⟨Z578,Z1222,(R (R Z2325 u105 105) u125 125),Z3456⟩,⟨(R u71 Z745 71),(R (R Z1499 u89 89) u125 125),Z2617,Z3715⟩⟩,⟨⟨(R u65 Z70 65),Z954,Z1653,Z2884⟩,⟨(R u65 Z424 65),Z1128,Z2049,(R u126 Z3292 126)⟩,⟨(R Z625 u5 5),(R u57 Z1251 57),Z2382,Z3521⟩,⟨Z777,(R u126 Z1535 126),Z2666,Z3786⟩⟩,⟨⟨Z185,Z999,Z1765,(R u57 Z2924 57)⟩,⟨Z477,(R u71 Z1169 71),(R u44 (R u42 Z2130 42) 44),Z3325⟩,⟨Z673,Z1367,(R Z2430 u103 103),Z3575⟩,⟨Z802,Z1563,(R (R Z2748 u113 113) u125 125),Z3830⟩⟩,⟨⟨(R Z298 u69 69),Z1028,Z1867,(R u57 Z3124 57)⟩,⟨Z523,Z1197,(R u44 (R u42 Z2225 42) 44),Z3378⟩,⟨(R u7 Z707 7),(R (R Z1446 u90 90) u124 124),Z2485,Z3644⟩,⟨(R u26 Z869 26),Z1588,(R Z2802 u114 114),(R (R Z3957 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4159 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,Z922,(R Z1631 u28 28),(R Z2855 u103 103)⟩,⟨(R u71 Z365 71),Z1097,(R u101 Z1935 101),Z3246⟩,⟨(R Z594 u108 108),Z1226,(R u42 Z2336 42),Z3477⟩,⟨(R u71 Z751 71),(R u26 Z1505 26),(R (R Z2642 u113 113) u123 123),Z3735⟩⟩,⟨⟨Z153,(R Z966 u67 67),Z1657,Z2889⟩,⟨(R u42 Z444 42),(R u7 Z1137 7),Z2054,Z3299⟩,⟨Z631,(R (R (R u26 Z1310 26) u28 28) u58 58),(R Z2404 u39 39),Z3534⟩,⟨Z787,(R u126 Z1542 126),Z2692,Z3809⟩⟩,⟨⟨Z247,Z1005,Z1799,(R (R u57 Z2929 57) u58 58)⟩,⟨(R (R Z492 u90 90) u106 106),(R u71 Z1175 71),Z2170,Z3334⟩,⟨Z678,(R (R Z1389 u89 89) u123 123),(R u44 Z2440 44),Z3591⟩,⟨(R u1 Z814 1),Z1568,(R u50 Z2765 50),Z3854⟩⟩,⟨⟨(R u71 Z320 71),Z1041,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u126 (R u122 Z3197 122) 126)⟩,⟨Z531,Z1202,(R u44 (R u42 Z2236 42) 44),Z3386⟩,⟨(R u7 Z716 7),Z1469,(R u57 (R u50 Z2493 50) 57),Z3658⟩,⟨(R u26 Z878 26),Z1592,Z2811,(R (R Z3977 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z935,Z1635,Z2859⟩,⟨(R u71 Z369 71),Z1106,(R u101 Z1941 101),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z598 u108 108),Z1231,(R u126 Z2358 126),Z3505⟩,⟨Z762,(R u26 Z1512 26),(R u50 Z2648 50),Z3762⟩⟩,⟨⟨Z158,(R Z991 u28 28),(R u50 (R u42 Z1726 42) 50),Z2909⟩,⟨(R u26 Z452 26),(R u7 Z1146 7),(R Z2059 u103 103),(R u126 Z3306 126)⟩,⟨(R Z647 u69 69),(R (R (R u26 Z1314 26) u28 28) u58 58),Z2412,Z3563⟩,⟨Z794,Z1554,(R (R Z2699 u114 114) u124 124),Z3820⟩⟩,⟨⟨(R Z269 u5 5),Z1017,Z1818,(R u57 Z3013 57)⟩,⟨Z503,Z1186,Z2196,Z3339⟩,⟨Z695,(R (R Z1393 u89 89) u123 123),(R u44 Z2453 44),Z3610⟩,⟨Z833,Z1579,(R Z2777 u62 62),Z3868⟩⟩,⟨⟨Z334,Z1053,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u126 (R Z3208 u125 125) 126)⟩,⟨(R Z544 u67 67),Z1210,(R u37 Z2290 37),Z3424⟩,⟨(R u7 Z723 7),Z1473,(R (R u50 Z2563 50) u58 58),Z3666⟩,⟨(R u50 (R u26 Z882 26) 50),Z1598,(R Z2829 u39 39),Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2266286 ok2266286)
