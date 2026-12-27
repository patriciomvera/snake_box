import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2197784 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 17046683748) (lf 53330676293657) (lf 53330676293657)) (lf 11806492703664705503264) (lf 66527500738601)) (node (node (lf 15944059559941) (lf 14227767303) (lf 15944059559941) (lf 15944059559941)) (lf 127005875314855) (lf 1794243) (lf 16712130775)) (node (node (lf 117108257235091) (lf 136350717116456) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 66526426882121) (lf 17249018049)) (node (node (lf 972865490711117960) (lf 116561118134336) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738222026781) (lf 1008927827197329564) (lf 3375401))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (lf 123708011454617) (lf 1859779) (lf 199018987479082)) (node (node (lf 1302663) (lf 100065759117336) (lf 1302663) (lf 1302663)) (lf 10920940892388331929608) (lf 53331750395921) (lf 140754200363224)) (node (node (lf 7822230220957683957892) (lf 17046683692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388643) (lf 123709622509769) (lf 3416479)) (node (node (lf 981886983952629915) (lf 15033983072) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953559197) (lf 9371954918370892693662) (lf 3408183))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (lf 15235080355) (lf 127008023060679) (lf 17248936169)) (node (node (lf 82209907429036952849055752) (lf 10469343260) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58827831877675) (lf 12544200349672429617172) (lf 69826438225983)) (node (node (lf 118208171548823) (lf 102266795671606) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 9150593986187843240136) (lf 3326223)) (node (node (lf 8117288054694580748428) (lf 139651399532616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705567) (lf 8302034753247350751392) (lf 3506497))) (node (node (node (lf 79791760533807327459983364) (lf 360455) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 92370051022980) (lf 128106595131529) (lf 2023603)) (node (node (lf 12013756563) (lf 139648446742556) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 122610110881991) (lf 70927023808609)) (node (node (lf 10330573011789929414664) (lf 13087752250) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 3277083)) (node (node (lf 14966579355) (lf 123159530176596) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 128108608413863) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (lf 106113677910173) (lf 141300197728417) (lf 13282128667113555558440)) (node (node (lf 42334217805837) (lf 15033171975) (lf 42334217805837) (lf 42334217805837)) (lf 6715398561535624495238) (lf 5436448781) (lf 17114783927)) (node (node (lf 86321931657349) (lf 12482723884) (lf 86321931657349) (lf 86321931657349)) (lf 11879702697) (lf 66526963769429) (lf 17249018081)) (node (node (lf 50031738724379) (lf 126456722931776) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977629) (lf 69825498701911) (lf 3506473))) (node (node (node (lf 78582687194285503361908741) (lf 3260783) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8265006124671624773784) (lf 55531042054213) (lf 69826438324271)) (node (node (lf 1695919) (lf 13087473688) (lf 1695919) (lf 1695919)) (lf 128104447402149) (lf 15101206729) (lf 17114816731)) (node (node (lf 30238650343447) (lf 12080144436) (lf 30238650343447) (lf 30238650343447)) (lf 6863008549520194945170) (lf 119311441666201) (lf 3514795)) (node (node (lf 51129237069845) (lf 15436636262) (lf 51129237069845) (lf 51129237069845)) (lf 35738356244535) (lf 70925010214945) (lf 3522871))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 1351717) (lf 1646665) (lf 2105577)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (lf 102816082649251) (lf 121510330671253) (lf 14093889002892771967038)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036613654) (lf 1794139) (lf 3211543)) (node (node (lf 8117414157133615890572) (lf 14362992726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691405495) (lf 9445746396616225063072) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 12214255623) (lf 92919001325701) (lf 92919001325701)) (lf 56627600613411) (lf 8560262138234951729288) (lf 1859795)) (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 9076798002144061571222) (lf 1729453183866962016)) (node (node (lf 119307280507029) (lf 116560715481146) (lf 119307280507029) (lf 119307280507029)) (lf 1414164371881811994) (lf 53332555767885) (lf 3440925)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 9371810785588751483038) (lf 8781695141208057757862) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 123708011454623) (lf 1153027620231053472) (lf 136904835915977)) (node (node (lf 139271) (lf 15436144742) (lf 139271) (lf 139271)) (lf 57727112241189) (lf 778319) (lf 2039929)) (node (node (lf 117108257235077) (lf 13422362668) (lf 117108257235077) (lf 117108257235077)) (lf 11879653521) (lf 66526963769417) (lf 3195139)) (node (node (lf 120407194837147) (lf 13423370312) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 123710025195735) (lf 3391789))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (lf 1335331) (lf 97926681079912863791333380) (lf 17114718439)) (node (node (lf 2214731789) (lf 116558433779736) (lf 2214731789) (lf 2214731789)) (lf 1044931881915957412) (lf 14430150867) (lf 2105533)) (node (node (lf 47832447049751) (lf 13893009460) (lf 47832447049751) (lf 47832447049751)) (lf 103915996995733) (lf 123709622493337) (lf 3178761)) (node (node (lf 85837127663781805736280084) (lf 13422420040) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356211759) (lf 106390194929471083827036192) (lf 3522875))) (node (node (node (lf 40133315338245) (lf 3539327) (lf 40133315338245) (lf 40133315338245)) (lf 24741763391493) (lf 99135754527527676485877828) (lf 1712305)) (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 33538393350181) (lf 990909030104334484) (lf 140203773386943)) (node (node (lf 7896026205551422750854) (lf 117659958689846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 100617327796375) (lf 14832853203) (lf 3375385)) (node (node (lf 6375596055) (lf 1695844) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 1892455) (lf 3342663))) (node (node (node (lf 110511187435657) (lf 12885426183) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137507) (lf 630851) (lf 991333)) (node (node (lf 46731190542357) (lf 109962437656616) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 1777753) (lf 17249067201)) (node (node (lf 88520954912905) (lf 126456320278586) (lf 88520954912905) (lf 88520954912905)) (lf 105016045559963) (lf 15101305051) (lf 3440927)) (node (node (lf 18143888220177) (lf 136353804124246) (lf 18143888220177) (lf 18143888220177)) (lf 70922862583869) (lf 1908841) (lf 3539285)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893777) (lf 581699) (lf 16712016041)) (node (node (lf 9961593105864873607174) (lf 85772107743256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920688686960707141640) (lf 1827023) (lf 1153058410315186392)) (node (node (lf 117110136348821) (lf 15033172012) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 123709622509781) (lf 3326211)) (node (node (lf 120407194820755) (lf 14228676692) (lf 120407194820755) (lf 120407194820755)) (lf 12685107381) (lf 140202699612319) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 11476967587) (lf 1630279) (lf 1144045712428351662)) (node (node (lf 5435957257) (lf 126454038577176) (lf 5435957257) (lf 5435957257)) (lf 1044931881915941000) (lf 14430134419) (lf 2089087)) (node (node (lf 87421443301523) (lf 12080414772) (lf 87421443301523) (lf 87421443301523)) (lf 99517749035156) (lf 136904298930377) (lf 3211535)) (node (node (lf 103914386186389) (lf 123158724870216) (lf 103914386186389) (lf 103914386186389)) (lf 69823350956063) (lf 123709890961617) (lf 3375425))) (node (node (node (lf 22541666230281) (lf 10469212167) (lf 22541666230281) (lf 22541666230281)) (lf 55528894341157) (lf 119310502125765) (lf 1153052362061512880)) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 1540282755513507862) (lf 9445881521099197104318)) (node (node (lf 18143619768329) (lf 136351656640566) (lf 18143619768329) (lf 18143619768329)) (lf 1107989974220161190) (lf 16846151899) (lf 3490073)) (node (node (lf 12819112095) (lf 16644694136) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 1612349146718330950) (lf 3490121))) (node (node (node (lf 7379382255801213173892) (lf 13422362631) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 100616656707747) (lf 876611) (lf 827445)) (node (node (lf 46731190509573) (lf 117659019165736) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622121) (lf 48934106603545) (lf 17249067233)) (node (node (lf 7969714099905612644488) (lf 13087801408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9224227823600260169882) (lf 15101305045) (lf 3391779)) (node (node (lf 53328528777233) (lf 136354475212896) (lf 53328528777233) (lf 53328528777233)) (lf 11806208975238779502624) (lf 66527500755017) (lf 3490135))))) (node (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 53330676293649) (lf 136354877866086) (lf 53330676293649) (lf 53330676293649)) (lf 11806492703664571285536) (lf 57731139051561)) (node (node (lf 42332338626565) (lf 14228185172) (lf 42332338626565) (lf 42332338626565)) (lf 100617059360931) (lf 14631420098) (lf 16712130743)) (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 48934106505241) (lf 2105569)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 1826911) (lf 3408169))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (lf 123708011454609) (lf 1613893) (lf 1957999)) (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (lf 10920940892388331913224) (lf 53331750363153) (lf 2089211)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 136904298930391) (lf 3449251)) (node (node (lf 981886983952621714) (lf 819267) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685058205) (lf 9371950412022486253726) (lf 3424567))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 12013887651) (lf 7896134315035445444742) (lf 16040927441)) (node (node (lf 9731940489) (lf 98966515908636) (lf 9731940489) (lf 9731940489)) (lf 32438747488291) (lf 119311307530389) (lf 1720445434923434078)) (node (node (lf 118209782161559) (lf 105565330604086) (lf 118209782161559) (lf 118209782161559)) (lf 170428463505446) (lf 8265118743802991411352) (lf 3457297)) (node (node (lf 8117414157133615939732) (lf 14227767375) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672815) (lf 9445746397716005191840) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 1105964) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 98967120789636) (lf 119311039013001) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 11274649640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 122610110881943) (lf 70927023808577)) (node (node (lf 10330573015638421454856) (lf 109963645616186) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1531963) (lf 1810525) (lf 3326235)) (node (node (lf 12819095703) (lf 14227898452) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 131407143526599) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (lf 123705863954589) (lf 141300197630113) (lf 16712016103)) (node (node (lf 86321394720901) (lf 15033491552) (lf 86321394720901) (lf 86321394720901)) (lf 8486285992611741450374) (lf 6241755205) (lf 16577781975)) (node (node (lf 99516339658901) (lf 12885426220) (lf 99516339658901) (lf 99516339658901)) (lf 12953460911) (lf 53332287332377) (lf 17249018049)) (node (node (lf 10404368998033204142098) (lf 136352327729216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221912093) (lf 53332690001951) (lf 3522857))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624773776) (lf 46734143692805) (lf 69826438291503)) (node (node (lf 927837191354318982) (lf 109961363914776) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121824393) (lf 14027399313) (lf 17114816699)) (node (node (lf 47830836387863) (lf 13087703092) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 136903762043033) (lf 3522821)) (node (node (lf 33537319477269) (lf 16643981379) (lf 33537319477269) (lf 33537319477269)) (lf 35738356244527) (lf 106390194929471084095537232) (lf 3359035))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 24741763391523) (lf 57729796874311) (lf 1908945)) (node (node (lf 14026940553) (lf 10469531676) (lf 14026940553) (lf 14026940553)) (lf 11678343330) (lf 990910679573217476) (lf 1720444884026638398)) (node (node (lf 6715326495144419672198) (lf 12214460470) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396149973036613654) (lf 6376087579) (lf 3227927)) (node (node (lf 1302559) (lf 15033172047) (lf 1302559) (lf 1302559)) (lf 106115691405487) (lf 15504007331) (lf 3162439))) (node (node (node (lf 110511187370117) (lf 12214919222) (lf 110511187370117) (lf 110511187370117)) (lf 30239724216359) (lf 8560262142083443769480) (lf 1859763)) (node (node (lf 46731190509587) (lf 105564391079976) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 9076770979996205891734) (lf 17249067257)) (node (node (lf 88520954929289) (lf 117660227125306) (lf 88520954929289) (lf 88520954929289)) (lf 11584834534455803985946) (lf 53332555767837) (lf 3473693)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 9371810785588483047582) (lf 9076843046387410583718) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 1153027620096835744) (lf 136904835915945)) (node (node (lf 647185) (lf 16643981319) (lf 647185) (lf 647185)) (lf 57727649128487) (lf 909391) (lf 1693423836756508760)) (node (node (lf 117110136316053) (lf 1695788) (lf 117110136316053) (lf 117110136316053)) (lf 12953460881) (lf 53332287234073) (lf 3227907)) (node (node (lf 102814874558611) (lf 1597519) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187741) (lf 140202833862875) (lf 3440941))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 2886000675) (lf 117111478853765) (lf 16040911023)) (node (node (lf 5435957261) (lf 117657945423896) (lf 5435957261) (lf 5435957261)) (lf 8560081976655523119240) (lf 14698586323) (lf 17248788669)) (node (node (lf 84022336846697872777953286) (lf 116560312827956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996881045) (lf 136903762026697) (lf 3227913)) (node (node (lf 85837127663781805736230924) (lf 13893173320) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356211743) (lf 106390194929469984315408416) (lf 3277117))) (node (node (node (lf 22541666164741) (lf 3244417) (lf 22541666164741) (lf 22541666164741)) (lf 55528357437477) (lf 99135754527523827993837576) (lf 17248886961)) (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068316686594672508964) (lf 990910679573102740) (lf 9445881521099734106334)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 16846135515) (lf 3408153)) (node (node (lf 86441664369572614550798358) (lf 15435874383) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117047) (lf 61029942616103) (lf 3375433))) (node (node (node (lf 110512261177481) (lf 12886007872) (lf 110512261177481) (lf 110512261177481)) (lf 56628540203047) (lf 745549) (lf 991317)) (node (node (lf 29138736029701) (lf 11274936360) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 53332287348821) (lf 17249067257)) (node (node (lf 119307817394325) (lf 136351925076026) (lf 119307817394325) (lf 119307817394325)) (lf 9224227824150620029098) (lf 14832853205) (lf 3490079)) (node (node (lf 35736342732825) (lf 139652339056726) (lf 35736342732825) (lf 35736342732825)) (lf 70922862583857) (lf 66527500755045) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 123705863938193) (lf 1614019) (lf 15638012073)) (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 10920940892388331929636) (lf 1958095) (lf 140754200477928)) (node (node (lf 117110136283269) (lf 819244) (lf 117110136283269) (lf 117110136283269)) (lf 12148170915) (lf 119311441764553) (lf 3350935)) (node (node (lf 120409073868947) (lf 14362001475) (lf 120409073868947) (lf 120409073868947)) (lf 12685107357) (lf 140202699579551) (lf 3391797))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (lf 12013838499) (lf 56630687899719) (lf 1958121)) (node (node (lf 3288604689) (lf 136349643374616) (lf 3288604689) (lf 3288604689)) (lf 1400875) (lf 8043744303020015894674) (lf 70927023726687)) (node (node (lf 100615582834835) (lf 126455917625396) (lf 100615582834835) (lf 100615582834835)) (lf 846776247694688404) (lf 123709622395033) (lf 3244303)) (node (node (lf 121506572230805) (lf 13422592072) (lf 121506572230805) (lf 121506572230805)) (lf 34638576148527) (lf 123709890961569) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 10470088732) (lf 40133852274697) (lf 40133852274697)) (lf 88255274414894044026257412) (lf 128106595147973) (lf 2056439)) (node (node (lf 10134659219) (lf 10469802012) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 1540279456911376406) (lf 9445881518900173848766)) (node (node (lf 48929945346057) (lf 139650191573046) (lf 48929945346057) (lf 48929945346057)) (lf 1107989974220161174) (lf 14967070875) (lf 3522841)) (node (node (lf 14966595743) (lf 17046683727) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 1612349146718330918) (lf 3539273))) (node (node (node (lf 7379454313395251101828) (lf 13422878792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127004935774371) (lf 876635) (lf 696373)) (node (node (lf 83418980840616371656237074) (lf 123156577386536) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 35737416605737) (lf 53332287348809) (lf 17249067201)) (node (node (lf 972865490711134356) (lf 109964048269376) (lf 972865490711134356) (lf 972865490711134356)) (lf 1548349) (lf 123709890928797) (lf 3195173)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (lf 11806492703664705601584) (lf 66527500754985) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87045020344130017658339344) (lf 139653412798566) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691421873) (lf 66527500509225)) (node (node (lf 24740957921293) (lf 14362001415) (lf 24740957921293) (lf 24740957921293)) (lf 127005875298467) (lf 5436448837) (lf 17114783975)) (node (node (lf 117108525670547) (lf 12080021548) (lf 117108525670547) (lf 117108525670547)) (lf 11215908654132681342992) (lf 66526426882073) (lf 2105537)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 33539064438813) (lf 53332690034775) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (lf 7084274890716363292816) (lf 46734412161093) (lf 69826438324327)) (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (lf 97318121824421) (lf 12396576851988690042896) (lf 2056411)) (node (node (lf 30238247673875) (lf 102266661453876) (lf 30238247673875) (lf 30238247673875)) (lf 12550824099) (lf 123709622509721) (lf 3457285)) (node (node (lf 1286173) (lf 1597540) (lf 1286173) (lf 1286173)) (lf 864795044787683484) (lf 1843297) (lf 3473719))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 15235113123) (lf 8486430125394151096454) (lf 16040927409)) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (lf 10994520702001000833058) (lf 121510599237829) (lf 1720445434923434046)) (node (node (lf 100615985488019) (lf 12214362166) (lf 100615985488019) (lf 100615985488019)) (lf 170428463505430) (lf 9150562459341049888920) (lf 3490065)) (node (node (lf 8117414157133615939724) (lf 14228774996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216672799) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 12080021511) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 8560262142083443769540) (lf 2056403)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 9076798002144061571270) (lf 70927023611969)) (node (node (lf 10330573015638421438472) (lf 12482895930) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11584834534455803985946) (lf 53332555817045) (lf 3375389)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 9076870068535266394310) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 1153027620231151792) (lf 15638257865)) (node (node (lf 9664831620) (lf 819207) (lf 9664831620) (lf 9664831620)) (lf 8486322024707295297670) (lf 663631) (lf 16577781943)) (node (node (lf 117108525703317) (lf 548908) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 48933972287513) (lf 141303956119745)) (node (node (lf 87421711769747) (lf 139650862661696) (lf 87421711769747) (lf 87421711769747)) (lf 33538661785629) (lf 69825498701855) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624741008) (lf 55530236715013) (lf 13503516619794991923246)) (node (node (lf 1187857) (lf 10201194520) (lf 1187857) (lf 1187857)) (lf 97318121808009) (lf 15101206673) (lf 16846119099)) (node (node (lf 47832447000599) (lf 109963242962996) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136010772) (lf 123709622493385) (lf 3547567)) (node (node (lf 51131384569877) (lf 16644595832) (lf 51131384569877) (lf 51131384569877)) (lf 35738356244511) (lf 106389051217826615441096736) (lf 3391803))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (lf 55528357404707) (lf 57729796874309) (lf 1908913)) (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 12483674283) (lf 990910679573217428) (lf 141304358985919)) (node (node (lf 7895918115861830975622) (lf 13893025846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642841255) (lf 1558297154291458074) (lf 3277079)) (node (node (lf 2214846491) (lf 15034081376) (lf 2214846491) (lf 2214846491)) (lf 106115691405471) (lf 126459072495778) (lf 3211591))) (node (node (node (lf 110512261111941) (lf 12482723847) (lf 110512261111941) (lf 110512261111941)) (lf 56628003282983) (lf 8560262142083443753096) (lf 1728691)) (node (node (lf 15944596496389) (lf 11274838056) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 9076798002144061472918) (lf 2105599)) (node (node (lf 119307817394327) (lf 123157785346106) (lf 119307817394327) (lf 119307817394327)) (lf 1414163272302936090) (lf 53332555702301) (lf 3490077)) (node (node (lf 53328528793625) (lf 14362116182) (lf 53328528793625) (lf 53328528793625)) (lf 9371806279240076607646) (lf 9076870068535266164902) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 106113677893785) (lf 1597507) (lf 128108608430249)) (node (node (lf 647199) (lf 16644104312) (lf 647199) (lf 647199)) (lf 57727112241161) (lf 1712335) (lf 141303956299993)) (node (node (lf 99516339626117) (lf 14227767340) (lf 99516339626117) (lf 99516339626117)) (lf 864788446912512144) (lf 66526963769369) (lf 3252619)) (node (node (lf 120409073885339) (lf 1695939) (lf 120409073885339) (lf 120409073885339)) (lf 12953559227) (lf 140202833862871) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (lf 1306066984232058915) (lf 109964384813188) (lf 17114718383)) (node (node (lf 2214731785) (lf 123155503644696) (lf 2214731785) (lf 2214731785)) (lf 1044928033423917192) (lf 14295916691) (lf 1810621)) (node (node (lf 84023517438318590189256710) (lf 117659824472116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241173668) (lf 119311307448473) (lf 3326217)) (node (node (lf 88521223397525) (lf 116561655005256) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956087) (lf 123710025212121) (lf 3277119))) (node (node (node (lf 40133852209157) (lf 10200743943) (lf 40133852209157) (lf 40133852209157)) (lf 55528894308389) (lf 99135754527527676485877768) (lf 15638077617)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (lf 11068316686594672508940) (lf 1761367) (lf 9445881521099734106302)) (node (node (lf 18143619768341) (lf 12214632502) (lf 18143619768341) (lf 18143619768341)) (lf 135802505322663) (lf 14832853147) (lf 3424537)) (node (node (lf 10805829787) (lf 15436734566) (lf 10805829787) (lf 10805829787)) (lf 140200686117039) (lf 57731273252903) (lf 3424585))) (node (node (node (lf 110512261243017) (lf 1105987) (lf 110512261243017) (lf 110512261243017)) (lf 88859811084653856798556166) (lf 745551) (lf 991285)) (node (node (lf 46730922074117) (lf 13892911144) (lf 46730922074117) (lf 46730922074117)) (lf 26941189365801) (lf 48934106603593) (lf 141304358969569)) (node (node (lf 119307817394313) (lf 139650460008506) (lf 119307817394313) (lf 119307817394313)) (lf 9224227824150620029082) (lf 121510733455517) (lf 3522847)) (node (node (lf 53328528777241) (lf 15033204832) (lf 53328528777241) (lf 53328528777241)) (lf 70922862583841) (lf 57731273498697) (lf 3424599)))) (node (node (node (node (lf 872488965) (lf 3506535) (lf 872488965) (lf 872488965)) (lf 106113677861009) (lf 1630403) (lf 136904835670185)) (node (node (lf 1433745) (lf 10200907800) (lf 1433745) (lf 1433745)) (lf 89464347790445215167578120) (lf 1712209) (lf 140754200477912)) (node (node (lf 6641530511650192507012) (lf 15435874348) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 136903762043093) (lf 3375365)) (node (node (lf 837756402579759250) (lf 14362894422) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138589) (lf 8265145767599913156766) (lf 3424565))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (lf 15235063971) (lf 98530627489893313900199942) (lf 2105583)) (node (node (lf 5436088337) (lf 139648178307096) (lf 5436088337) (lf 5436088337)) (lf 32438747504683) (lf 1744981) (lf 70927023726655)) (node (node (lf 118207768879251) (lf 136351522422836) (lf 118207768879251) (lf 118207768879251)) (lf 103366241058964) (lf 136904298930329) (lf 3260687)) (node (node (lf 103914654638229) (lf 126457259802696) (lf 103914654638229) (lf 103914654638229)) (lf 34638576148511) (lf 123709622460577) (lf 3440961))) (node (node (node (lf 40134926016521) (lf 11274616839) (lf 40134926016521) (lf 40134926016521)) (lf 99517145063587) (lf 110514274869385) (lf 2023651)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 12617996333166656798742) (lf 9408965512754617893054)) (node (node (lf 84628054144109948558278664) (lf 105565599039546) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1107986125593821334) (lf 14698569883) (lf 3195163)) (node (node (lf 10671579287) (lf 17047347326) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 1612345848116068390) (lf 3195211))) (node (node (node (lf 7379454317793297612932) (lf 1105999) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 100617059377319) (lf 12175328519692063703106) (lf 17114800375)) (node (node (lf 86321931657363) (lf 11275108392) (lf 86321931657363) (lf 86321931657363)) (lf 26941055115281) (lf 66526963769431) (lf 2105593)) (node (node (lf 972861642219094152) (lf 12885549120) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738222026805) (lf 15101304989) (lf 3227943)) (node (node (lf 35736342700049) (lf 15435874404) (lf 35736342700049) (lf 35736342700049)) (lf 11806492703664705601568) (lf 57731273269289) (lf 3359067))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 88521357631641) (lf 139654620758136) (lf 88521357631641) (lf 88521357631641)) (lf 141300197728433) (lf 13282196222757368004680)) (node (node (lf 24740957888517) (lf 14362402902) (lf 24740957888517) (lf 24740957888517)) (lf 127005875364007) (lf 6241787981) (lf 17114783959)) (node (node (lf 117110136283283) (lf 12214255660) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 53332287332425) (lf 17248821441)) (node (node (lf 32437539397651) (lf 12885721152) (lf 32437539397651) (lf 32437539397651)) (lf 35738221977645) (lf 69825498701915) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 8264866511433774596240) (lf 55530505183301) (lf 61030076833839)) (node (node (lf 1695903) (lf 10201096216) (lf 1695903) (lf 1695903)) (lf 92919941079177) (lf 12396644407632502292496) (lf 2056379)) (node (node (lf 47830433718291) (lf 105565196386356) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 136903762043081) (lf 3482023)) (node (node (lf 51129505521691) (lf 15435874371) (lf 51129505521691) (lf 51129505521691)) (lf 1564735) (lf 53332690051161) (lf 3506487))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 8338730055520019054755) (lf 8486466157489704943750) (lf 17248936113)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (lf 10994736874783114616866) (lf 121510599237781) (lf 1720445434923302974)) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (lf 170427993604118) (lf 9150593986187843141784) (lf 3195157)) (node (node (lf 8117414155484147122316) (lf 14362001487) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 96114251522628260181950494) (lf 9445746397715736690848) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 12080701492) (lf 92918464454789) (lf 92918464454789)) (lf 30239321546787) (lf 8560226109437932765320) (lf 2056371)) (node (node (lf 15944596496403) (lf 100066832859176) (lf 15944596496403) (lf 15944596496403)) (lf 11745452199) (lf 8191327264458147414166) (lf 70926620958785)) (node (node (lf 88520954929301) (lf 13893058618) (lf 88520954929301) (lf 88520954929301)) (lf 1414164371881812010) (lf 53332555816989) (lf 3391773)) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (lf 7084410014100092207262) (lf 9076870068535266394278) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 1153027620231151776) (lf 15638257833)) (node (node (lf 10470137988) (lf 1106020) (lf 10470137988) (lf 10470137988)) (lf 1384489) (lf 647239) (lf 16577650871)) (node (node (lf 99516071190661) (lf 1597484) (lf 99516071190661) (lf 99516071190661)) (lf 12953460905) (lf 66526426865689) (lf 3162371)) (node (node (lf 102815008792731) (lf 13422362691) (lf 102815008792731) (lf 102815008792731)) (lf 11658617006051033448476) (lf 105785658223678075989245982) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 8265006124671490523280) (lf 97926681115943860034904130) (lf 13503584176538449985582)) (node (node (lf 1140957193) (lf 13892780056) (lf 1140957193) (lf 1140957193)) (lf 792726454291169416) (lf 1008921229322158224) (lf 2056381)) (node (node (lf 47832446984211) (lf 12080242740) (lf 47832446984211) (lf 47832446984211)) (lf 103915996995749) (lf 136904298930389) (lf 3383707)) (node (node (lf 85835946946058649289785356) (lf 17047249022) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823350956091) (lf 106390194929471084095537184) (lf 3440955))) (node (node (node (lf 22541129293829) (lf 3506559) (lf 22541129293829) (lf 22541129293829)) (lf 29140078370853) (lf 44535120437257) (lf 2105521)) (node (node (lf 14027071633) (lf 109961632350236) (lf 14027071633) (lf 14027071633)) (lf 26941055131661) (lf 972894631594852500) (lf 141304358756543)) (node (node (lf 7896026205551489900678) (lf 116560447045686) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642841239) (lf 14967087323) (lf 3326231)) (node (node (lf 2080595991) (lf 819279) (lf 2080595991) (lf 2080595991)) (lf 106115691372719) (lf 1603338648727093284) (lf 3227975))) (node (node (node (lf 92919001391241) (lf 12483354682) (lf 92919001391241) (lf 92919001391241)) (lf 56628540153895) (lf 647245) (lf 1126035161941164210)) (node (node (lf 29139004497941) (lf 13087604776) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 9076798001593970114710) (lf 17249067233)) (node (node (lf 119307280507017) (lf 12483067962) (lf 119307280507017) (lf 119307280507017)) (lf 1414164371814563866) (lf 12839352759550854397980) (lf 3522845)) (node (node (lf 53330676293663) (lf 126458199326806) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 9076870067985174806694) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (lf 123705863938201) (lf 565315) (lf 16712016073)) (node (node (lf 647215) (lf 17046757502) (lf 647215) (lf 647215)) (lf 26940786647049) (lf 1695943) (lf 136905775456473)) (node (node (lf 117108525670533) (lf 14362001452) (lf 117108525670533) (lf 117108525670533)) (lf 12282405043) (lf 66526426767385) (lf 3260675)) (node (node (lf 102815008776339) (lf 14227767363) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 140202699612375) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (lf 11208532131) (lf 116561454579844) (lf 140203773452463)) (node (node (lf 3288473609) (lf 10201366552) (lf 3288473609) (lf 3288473609)) (lf 1044931881915957384) (lf 14698602707) (lf 140754267373756)) (node (node (lf 84023517546408279781031942) (lf 123157382692916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103366241173652) (lf 136903762026649) (lf 3162383)) (node (node (lf 103914654638235) (lf 117661166649416) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956079) (lf 123710025179297) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 10201653272) (lf 40134925950981) (lf 40134925950981)) (lf 55528088969221) (lf 114912455614661) (lf 17248690353)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 11068316686594672459788) (lf 1540282755513507910) (lf 9445881521099733975230)) (node (node (lf 13745439023113) (lf 126456051843126) (lf 13745439023113) (lf 13745439023113)) (lf 855784546461073558) (lf 14967070931) (lf 3473689)) (node (node (lf 10805829783) (lf 16643981391) (lf 10805829783) (lf 10805829783)) (lf 140200686117023) (lf 61029808136231) (lf 3457353))) (node (node (node (lf 6198790635083801870468) (lf 1597575) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 96218610196643) (lf 876623) (lf 827477)) (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 66526426882133) (lf 141304358969537)) (node (node (lf 720660063086346376) (lf 12885450816) (lf 720660063086346376) (lf 720660063086346376)) (lf 9224218816401005428890) (lf 14832853149) (lf 3178785)) (node (node (lf 35736342732817) (lf 126458870415456) (lf 35736342732817) (lf 35736342732817)) (lf 70922862469153) (lf 57731273498665) (lf 3473751)))) (node (node (node (node (lf 1409359877) (lf 3539303) (lf 1409359877) (lf 1409359877)) (lf 123705863905425) (lf 1728707) (lf 7449960491)) (node (node (lf 1695889) (lf 98966247473176) (lf 1695889) (lf 1695889)) (lf 10920940888539839889416) (lf 53331750395977) (lf 136905708339416)) (node (node (lf 7822122132367603810436) (lf 16643981356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550856883) (lf 119311441764505) (lf 3391749)) (node (node (lf 981871590655615122) (lf 15033172035) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953559221) (lf 9371954918371161129118) (lf 3359031))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (lf 11476983971) (lf 98531217785703672605851654) (lf 1958097)) (node (node (lf 5436219409) (lf 92369446043676) (lf 5436219409) (lf 5436219409)) (lf 32438613270563) (lf 6241820693) (lf 70927023595583)) (node (node (lf 100615985504407) (lf 139650057355316) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 136903761928345) (lf 3293455)) (node (node (lf 103914386137229) (lf 136352864600136) (lf 103914386137229) (lf 103914386137229)) (lf 69823216705591) (lf 9445746397716005191888) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 11275395112) (lf 40134926082057) (lf 40134926082057)) (lf 99517145063557) (lf 119310502109321) (lf 2023635)) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 119311441748119) (lf 2105473)) (node (node (lf 10330573015638421454868) (lf 12482797626) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1107989974220062870) (lf 16846119067) (lf 3244315)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 13208364209916567142438) (lf 3244363))) (node (node (node (lf 1155085) (lf 1695879) (lf 1155085) (lf 1155085)) (lf 127005338443943) (lf 1794255) (lf 16712130791)) (node (node (lf 99516071190675) (lf 126455112319016) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 53332287348761) (lf 17249018081)) (node (node (lf 972865490711134344) (lf 13893107776) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738222026797) (lf 14832803997) (lf 3326247)) (node (node (lf 53328528744465) (lf 16643981412) (lf 53328528744465) (lf 53328528744465)) (lf 96718788228421268288176160) (lf 66527500738633) (lf 3195229))))))
set_option maxRecDepth 524288 in
private def p2197784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb4597c019165b106c20e8468932b265424a8497086e119a595c671158319cc560893895df26b457789e696530f340554b1b84fa2c6c1e78b278cc20d7a592c27906420d5a57bc87b13220cac53e8af685c70b8c591c1d901552c864938b1f8cf2261a58ec30901552b36350869f0cae19fc3408acc96370f3c1ab4b19892a125c235476f8e5a1dba204c051003610244c8887b12f624443c9892d141729f45054af7932221ec4968a0b873e2822204c12300a2012c00d8a0b1216102430d8af716212bce18380aa8813218c487832b08122bcc58bc673123d2c561bd8a089417048c025801b14161e4c493830f0c362c42409c84310251e4e05b8021003e00743c94b138a7e05fc10680ab060e2c4615c82b7046e098a505c61b14152be612e833494172afc0d28a0b08361074240897908d214ec2c0839f0e0a1adc18784130cce05cc19b4a0b941619c4588804710e62be444a4b118cee2afc1958af50812279a505cabf111e26944c389e3081219cc4ff44098a7e1874350869f02fe10245054b0f89661332586c67f0d02111c585c43708d12c263918808899313242e44b078b2a2c1634384e8960714d40bf4b018e921d76420875c95ff210c3c84af995f20ada57ec31d01fe0cda57dca1d0a7e03fc0be4af98a7e1a84205817e95e72bcc4884af7861e242a57ac927157e2602579c905157e2452575c38915d62bc61968a1f0f752bb629a8aec95df14d400c8aed820205f2575c38907f11e36420878c95d3186c15a4a5994b21d9a573c93d157e279a572c53f0d412b8e3dd8721158d2b86299861d15bf1bf43504add957e097407f8adb9332006256cc4a908d52b5e37f86a095ab1c043504ad38a7e14d44f34ad1910627140554acf89521722566c44708d52b2e25a80e292c325844378018959326343778984958f1e4416b4ac58ed61c9c3ca82d695870c3c15b4ac193c62afe089853502f92af6493870112792aee4f089e90dea279a4d9c9b3137d2ae629f852913e12ade18786588f3b1adc4c1839f12691e4e1c6832d0f3a1c8c3c982d6956b1a0c34e4a7f908a0ffa528c3a9149d26ce4d98a5094ab2a244024a3794961e024d9c991136628dc52a8a7e956707840cf4a7f94fe26cc4c886b715631a942414aaf8d02147434e4a9585f6244252aca7f14aa039408981191156233c54a867d0cfe1a0434189c1137a26dc4a48aaf137214bc350839f12f607cc1bd83b50c32244452788f0955f04b40fa858909fe1cbe26c87f30e5e1d440af4aad877e1b1a54ac991152a21ec52a811b00320464467811311560cc4072837b14fe1a74278852f0a3a130c4dc89b703ea0e7c1cc897b12c62a644e086a30cde0904543894907522aae0968aa9868a057c54fc79f108e1d4254cc3af0dca162436388510f86296a549c09908fa1ce442087dc94ab2a641bd8a9514fe21ec4c88a5512920c5c34183390d361a745158249143a2a4c2f8851d11e2244417d839912c62a1c132829b0f0a1c8c3de83f9074e0ebc1ad89c1029a1a8c0f286d6950f0d641ae81e3029929561bd8a7f150e1984333866d14aa1a7451584f10a5e147445589b9136e2a7c09683450f3e1e9c39787290f721fe41fe84d90dca160c51489c0950f2a1c549ca7f0746233c54981f30cbe28ac4554a8792220dec54a8a7f10f6264419c8a1d11e20bec1cc89630752293c1fc89bd0f7219fc397869d14561e7c28e88ab150e0d12553c67f154b182c34c4aa38846133a550c3fd149a0d1254fc1f30402233c4dc852f0af715ec2664a9d8a5e2a4254dc57f0d6d2a661cf897a952f19f434d4a95952a26444d98a36952b041c25a8009132210d42684a9383e607ec45589b90a6e2a462bc84cc901b203c4064a8f8a6e1a7a546c4b109d529a618e8107066d21165348844903320e440c4a55862e0c6452a89488f531cb43d44a8b8ad607ec2d74a89908e2112543c12d136d2a1619a8337020e2872541c31706b52a06353866e94ff26ec33886fd137d20de41c883694fb0c7418d801894f7077406f814a94f316242d7479b8e421e6c1964a77896213a253ac3b5025a1b1c1a28a7390961e8e41c87a294e31364537c84b14db20e43fa4a6b84de176a534c8470f71299e28289b694cb12c42724a638c7e1712530c79b10861d4a52fc101096a1332398c09900c61cdc41f87308e83046419d471b81321c6c3a04a5d862201bc15b4a5b84020ff252cc8430f7528ae29b869c945328a45154a578cea24b252ac3a912c5294e1cf840c945728ac31d8a250d3626fa528c9b50cee26ea40ac8471029293e17d826f07f20d0c526c7b91497211c3cf4a498012004c1304a47847a1732522c6190d35290e41b8a4190721ef251fc1b30362021c0c38185147b001404c871110821ce238ac0050e271c543894a3b925a28e633c89ba8f871cb43e14a378ae6120a51ac123068928ce1e983dd074928c642187ec945f17cc4dd4a2d813602741f347df800a11f438988330fbd28ae3698a298cfa289e4df8a258ce226ea511c7230f39288625683110cb1287e421879a943b097412f80189437183c14082b6943308e41654a17825a13fc26d4a158262162c26c4a138ace16142d74a11942213f428889b6942327ac28089b8941f13f428a88b2941b277c27e89e094171984504c335066e03fc087825d0031) (ReplayFast.packedGroup 6 0x241213bc407024602dc05a8051015a007c011801d0096006c2058b95024609dc39189b395ee25ea391ca23112a26b4505898a84ef26cc0918b910656288c44a89ad15ce29f456681af0ed21c8c3f78b0d02fe05f407f8a090dbe09dc10781db03b227e4372856b140e130435186d709e61a1c4f84277912a26b450e801913b202ac13b8ae8961b13c429d84c10ad627e2566c9ad112a2c52511cabf065614fc30e8b2d16322b34586440b82460144025840b144624b458989be96d318643504b1396e62de2585c39b0d6d2bbe1ee835a9447102c09180ad0096006c5b6853f0c3a05f45968b19021a2da459680491615102e20380b500a2008400f801d1476102c36f865711be24f45cf893d1446237a4cac27d07b20d5a32bc61d15c9102e056804b003626540918b13097a14d40bf840b13b222544c58aef041a02ac1838b82881714d40bf861d15ca195c023887308160ada32bc5350c3a2c645968aed0cad2c4e5898b62973f0e3448f4b13824614fc30e817d163204840078b131641288e0d7832d14461da24cacb9f11be18744ca4b9f880e02dc05a801f003a2d3c50446578032195c5bf4b4f87160e244824a09969e06ba203c04b009e048c504805111e2013444d8b9f11ca101c45f810b15c6240429f817c974314d40868178973f013c5048b9a973b185c34c4b9b8cf223f25b7c61715c928260268a0900362dbc2038b9711312e6633484cc972f215c4548a7d17270e8c19b833502062872504cb6f00a2006c5cc8b930246012c5b78b99157e006c0288407172e19cc4cc888314112e6600d804b00a2048c2038b6f172e233c55f867311a92e5e5c88b95821605f45c9853f112a26b45044b93932221ec504ca7d074628225c8c8cd10b6234c46788df0a7e187455f8b0c971f15fc1d086b6971b19d444f4b6f96de2e2e33a8b898ce224e25c3c6df0dce24dc2be8217095214ec2e44b858cea2cf25c1c61b16fd2e061ea83d701552dfe15b823705712df613e80aa96df01445b7892d16fa26fa5b9c53716e52df602680511156101c467812300962df40be810d15812df60268051115614dc5bcc67b13692dbe0268b6f16f2227a5bdc5330dbe1a644578857115219f456e88bd08d61b9425488b496f301345bbc679116d2dbe5b7861d16d92dd633c893c96e704340be4b718d061a7a5b7c99516db2d4449e4b6b870e247a5b4c17d02fe03f41038019015609dc5b3c309056d2d96193832500312d8e49e867b13cd2d865608b5f92662d6e33b8938969b0ba40554ac780922d323c9c6731201101e3c9804f080e01444788ac715c719c447e4ac78c2e24023c9c04f009a101c44d805111e2048c0258ac715c61e4c55f8b318ce623da571c8eb120214fc56a4ac7809e0134203889b00a223c447a88ef0096006c563879315c61b9c47d853b095211b459881130af21334259848295c7013c2038ae28f27101c027879311c92cc6477843695c72b8c47147938f26238a3b3c8430ecd2bae33e86f30d312b1e48089958a7e2b7a203c051009a2654455861b009a265402888ab080e02dc05a80ad0042007457588bb16b62274598838b07de069429684a9158e1c843dd84030dbe15e45ab4b31966222d25aec671116d2d6e026899515d622ec33988b096af16fc2e481db04492cde34483e506b52bae0268995115e215c45480511156101c0c18123017202d400f80230096006c575889f14fa1fb42998a85166e195c15c47ed915e215c45488b1161a13c429c88b50ad613043f68721100e16cc36f86e50d3619f445e4b0d961a1a7a575c04d00a226544558407016e02d4010801f07122d5c2998aeb0d321b7c5accaf108052bae33e8683117a2bac4504b57809a2d5633d88b095d70ed45754b538c621b525a8c67913fd2d3e52c8402969b2b7434f4ac18cf219ec4f14995932a19e43c9891a932b2654091805100962b04433887b157e2d1e3398882958326540c1812300a2006c5608991125a29f45a38b4b82262a1459b833896930ea41fc4b478ce626d25a2c6ab06f12d0e220868b09d52d06521840296630e2c05b80b5004200745984ae3871602dc05a8021003a2b8a59fc535167b19cc4994ac1932a19c45604b318dce2b8e571840295832654091804b15812bee33989e2932b01444ca861b0c3226fa4cac12300a2012c00d8acd13292b7633f8681088d2b3643b804910ce21ec44a8abf0a7e2c2a4cac05115f6006c025805102462b7456689950cee2b9a4cac53f132a24c432b49958a7e2afc4ca86578d421a7c32b867f0d0211b4235841b088d2b364ff853f13a226945664add95ba2bee4d9892c95bb0ae415b8237008e2cc456e8677056e011c15c8b11134a2bec4ff4add95a624cc56e817c88130d6c32d8374880f006c02580ad009a014409181830812101c3c9889c967714cc56a4407914a215c454889f14fa101c45d8b3990ae22a433988b1073e2a1259bca1d06662b2a203c8571152227c53e88a51156101c59b88b0880f18742998a850d421a7c203865f0572287419980e2966f22ac30e88571152227c53e88a5115e069425e8b3701562ce459d82a5073e1c0420981d908192cee15c83350672101c08f869b002619fc341828c967322ac30e8ac311492cde18382b705da1c045294b3584f20c841ae4b3387a61a2436a4b318a6a)) (q (ReplayFast.packedGroup 6 0x1dde0a184e6840b02641028737107e1dda276c09d01360fb2273c4e70cbe13b23bdc8410ef531d6132834298e71a2c22084ec98e3012c0bc473d90561cf2596c631165a3122637c255123513de28484f713d531b62a9855506e931ae4b689750b1225aa62fcc5f090510de20d843698d31834318865898cf012c2354c658936125c2f64b7d86b60d6409f8b7c98c715442a784e498c30f441e780aa84b3096412788fc98bb317430285f911fd317e20d841d08c9317647885fb13792bce1868af298b70f8c1f280aa8db701bc06946d98db6196c36c4c598936125432c4c57824613a262ac6310da5314e091858309d13146347866e989f0c4403982b68b0b161426b470f907e1c3c0024c4d80ea0ada625c12309b51cce419873298931a1431885e49613135c5c187d28feb04b40fa84d90b5e2c243fa4c4789d613b425b859e988b031c015817100ed310e33c8a00986f30dc49f4c4197f62a7c0b14c3f82c61fce3a888470fe6136a61ecc0d13d130ee40a87809873186456f4c339866238261bc387124130d61c6892098670e2c49047e18fc211f2618cbfb185f29341fe4c2d84ca0d825f7c67f0d062fba615c67f14091e7e137879e985319ec4f44c278ea21e7e423879f068d309637e8698984715fc2664c218ce627a260fc675127d3076258851b0999306e1bd8be905f6248260cc5730ac1305e251845496470d741ad82ed164530563388a0098270d5c153833898230bec5a04c0f901216ca606c6771401302e1d483f9181329345fd4c078c2e14e43504c058252049451e4c038a461a72600c65b17ff1c2c5224bfd84f22a1a5fdc12d06892ee621d85dc8eb7144c5dc475590721d52396c72d0eb51ce639c809894c30cb4530816497f30e7c5fbc113066d2fd608c833697e71ef43d18b9497e3184434c4bef97de256a3c3c50917d11c9e393878697df29445024bed894a02643f1883f0e6d2fae140835897d31b9c0fd8b4196821a4a5f3c65b17cb1c0434d4be3846e2a1a5f0ca4105451e1641c878497bf03c45dc4bdd875209bc5ca8a3705412f6e37e8a4497b31bfc4fd4bd785461004520ca410f092f560a3835c97a70e040f983fc97a305945e7c78710621d5a5e6c8130f052f2e37e869a9793199432d8bc7828613aa5e2c53f0d3d2f0e285820102bd2f062b58bbf8a0e10a42604bbd82860d6a5ddc52b0d392ee60fa8bb4976f14345dac05f02c92ece29e869c976305ac1574ab18d4626bc4ee8ab0975f0dfc1fd43bb84d60eec1a14bad8d26057c41d8759901e1d625d5c60114012ea61ae835902460e9c0af8ba787f22e965208754974714443494ba182860d725cfc5170d252e5e33f8611045d2e561378342972700f401f8346972317dc137829a971b09bc2fe829e969715cc5a54b878af214bc2694b83908e1fca5bdc0dd16f315540cf4b73843a0c342084b6587221ed618c8334878f02641e3873d10561ed25a9c1db019a02aa5a6c67111b52d2e25984d0968f0e7c35b4b3f827e02aa59dc4b30995174e1a185d30d892ce608884ce88d301ac2198468965b198c36a4b2b87a61b52594c6a316a5234e46988cd09052c66189830b01552bd625580aa85cb033417280aa95cf050c22084ea950b077c0ce422f88822d0c33485ea845308a404d822e816b02dc05a840083c307842ad859e94fb114c05c845094171c0c4f047ef85de0b9415b404f90721fba026c3bf06890076027801d15c601320c7c67511c901460c783db06e90136027804d003a226c02888f1120214fc4ccc61715bd06d625485c6803b01340da801b00a200744cc88bb114a215c4548a0b14fa2ce2505c04d036a014400e8999171a22ea4d9c68f06b5266645288ab0c3a2cec394c8b1080f19dc45b401d809a06d400d804b003a007c05a80b7080e0144455802301721ca43f6cb5d11751db63ee847c8e53215c454861d04ee29f43f688b10a662dec542869f0cfa1a0c45e88a1076a2e5c1bd83ff11321f040d787290ed91fb642b88a914fa187425e87ed172622623c8c6eb0d6d09de5bb889e836b048c028804b003609dc0da879113662afc5a38abf065619cc57a899914151e460da827702460144056804b00361e4443d899114fa0b2443d899114fa0fbc33989b502262d2c0bb817d03aa14c41154791836a09dc091804b06562caa164c10b07460cda10ac68906b506d613b805114ae09dc091804b059206d45738927042a1e4258ac30f08252c4e1ef83e101552c363778a238b2a1a1c36b4721877e26320dac2770cea2cfc13b82c90036012c05681230cea1c84492892b10ce2d9449881b48f232e8459e47218e4209dc33a837f120906d61cd81b48e43007401080b5016e09dc1648675170e100c3dd87210f22288a57bc10d158b15fc25884cc8ed70e6c1ba4409863e063c1ed8408836b05fc0be81b50d4e1c8a164c277143a006c025801d003e008405680b5016e048c20382770ed62b9c495893110ce249c4828af7158a0dec3538b3f16ca05fc0be820d0e4602ac06e83cb00320b241b94ac5803a007c05a8905080e02dc0108ac495ef24941c28ac5958a06ba574c3cb16512b9e33a8276959b1624363476b8ed628723cac1d50e451dae33a840b0cea06bc3b587270f2a288e16b8904943b19d44614a09870e2302391c37506ee07645a6440b8716) (ReplayFast.packedGroup 6 0x1ef43aa816500b2014c0af87c1101a1eec51887b9149629444c88bef025a325409481251926222437f86990c22274c4d38c04992b19fc34089ee992703c42b585b30982123420b8c04990f321c46088c711be22fc17d837f07520fec3dc8a4b172a324655288dc990f321c647c38107162422643cc8711c623a447988ed11e2226c1d48bd301e207cc3dc87bd0f561d540af816500aa016c646cc8919170afc1b34c89980a0af41b34c87990632165a288ba990703c40f98c5f98be0ea4484896305f6017c2018ba502c9317e1fe87b90f7a292c3aa815f02ca014c02f8059131e26c4603c991180a2fbe1338342968b227445182fb07520fec3dc8a4b172a22e4552c67f0dfa2a9256dc67f0dfe2a924c9c969126622c447b89e7129e235448a899313962604563c39f0e02299e35b8be7141b193420949cb89e20e144e1899707522f4c0f982fb0f721ef43e08c0b14961d543c289df1322149c29189b513c2017c3ad816301da1cdc4ce8c048e6f021425187369327245446a88f71162264c4d08981135f0e7c4d6c70113531adc32d869c93430e141d48bd303e60bec3dc87bd149e302c525878513ca277c33f89a1136a184434c86eb13d226960268343024609945cb49a18cfe017c28989e10dfe1a642f889e3133f094c1514993922a235447b88b11326004c18e899f13020e7c1308334933f0e141d48bd303e60bec3dc87bd0f82293c6058a4b0eaa1e144f289df132219fc25c899f136a18445a1869902461bac02689e8933f017c4bc899d84ce092c14c499391aa0e14458811f107e08c418d894713020ea45e981f305f61ee43de87c1149e302c525875513ca277c33f85cb132225e44da8611088231d42f549799386265c02f816502c625e40768c04932309ac1a14979810a1cdc24e84a313c2282c2e44947873e0cda495c8f311da28f2487c665099922264cf89cb111228f243ec101027621f40bb899500de02aa477c6ad0ac123364fd84fd13e522a64548a67115522a628085171165222e27384e90d161112441c31f07ba2d1243ac6ad10ea0dd243fc06701a521f619384b50272065c07148778cda13422f4c5e90cba17b243ac19b090121ce00a883e908f106c268484386fe2fba3cac0a10f29210624b8ac68033222c00c483190ae20c2415c895105520a64358828904b21cc412481b90ce206a41fc88315b5203e443880e9007224440147ff90b61ffa3fec88f0ff91fe644b87f88fb3217c3ec47d790c61f5a3eac87b0fa920e63528c06890721fc24147b790fa1eda20ec0490839105643a84149067125c5064447892e111a221c4970885111624b8444887f123c21f443d891e10f221fc419087d10f620c843c890721dc2414017802e120a006c00d0905005600a84828033268400c483191520062415c9ad003120a64a38018904b25e400c481b92560062407c99d0031200e4d480188fff233400c47fd934a00623fcc9af00311f6647780188faf243c00c47d5932200623dbc993003112062408018883b107400c4415882a006220fc41f0031106e20d80188843108400c47198f6e1c623bfc7b70efd1d8e3db87628e9f1edc3a747358f6e1cd204cc8030131001641580048f9f20ac414477d90661df23a5c8330e951f2e41987ce8edb21043b6471190821c423e4c8410ffd1f1642087c88e8f21043a3472b907e1caa3d6c83f0f95074e3e281d280531f14014478b8f8a1e2a3cbc7c50f2d1de641c87d4846b210c11a471d90861c723bac8430f591cee407873a8e6f203c39b4773901e1fe23b8c80f0fb118864188620818320c4060471f90621c7a3a2c83110351d0e41887d68a9b211c2a64621904a18822a6c7fd0a9908d63bc823483a71dd40e9473f8ee2074a39dc77303a503063a180c08e6f1d1406040998e7e0262395c73701311c9639d809880531cac014471f8e4a00a238ec71f00511c5e38e8028800b1c5c00247198e32001251fc385147d313e62c8c5e97df19f45f74c05807a301223ec49308f92f7e2838bde8f2b029c3ca4a5186fe2942398c03b0e61311627c8c7c845f1a2c1174ac7883a2b1a60cc61b189d301e2598c18972f149c5cb44698a6a11a24cac31f132904ce01e813284eb00fc13a462f892618ba252c48d094910be20b842e8863105c218462d892618b22c7c4910b1d018e01d806280c300ec030443f808210fa21ec0410879129e24684a6826f00f409b4135807a04d25a9c709180d2a0e3418a8285cb126c1724add89322d4a506c41d15b901ee021807a80ef010c03b4079808601e2257c495095d0536022814c82a301140a8414b808a052a0a7c045029d0a2e023828a8513011c144428d808e0a3227bc4f71419167e24c859e8977107c25d4435883610d2523c421148d173621085cc8b4712642d1459d893216722d0c4990b41111e20e8446888710742214639893618e2222c41d088901f6021807c85d70bac1654b7b808631120ddc1bb16f5078624c81e094f7011453d4c8187a61bec2084c7f8d1611042f24c7d825a136239ec73d01311c463888004904f09bc14f47b18f8a1ec23d5c8470f550b8e06682e28fbb051c1ad471383160014389875e88fb11f431687dd1082209a63dca89106900c603786db030200c40474c798d1e05241ad45538aa6153c36b4c77808a011c44b868906c1))) (q (q (ReplayFast.packedGroup 6 0x3e4043842b00ae094438e4a67810a0b5c12988b688fb22e41d48385114e15ac0fd85b30b5e127c2c1847d141b22f45588c5488fb0d9c3628587058211f23fac4f113262674226898b1356224c4eb897311be24f40788385073e1fd43788707140e27e41df856b03ea32a40b2815f00a601644d783430f421dd464649af84d632823fac6b70d4a32b2226c849089a0e1446487010f39113642484f1089a1c0465586eb119215ac64d898d0a4e1fd44c1444d909213c43ce844d0a72149c50689af14ce196c33e86b7073e24dc49f856b0feb16243fa4a67825a03c464b856b03ea1fd40af85830b121d445588a4b0d6e2fec1cf83a70dae24fa4d7c12d01e221c44bb897d130a15ac0fa87f502be160c2c48ca9156226341d3867d0dad1e76461879d119121264ae8ac712491e761cf8a66889b1bf407884f1089a04b4652879d0cb619f435b839f125a24fc02f88488f3b32944d7812d1092058455887510d6e292c5c1839f17f631143ce893e994b04b44bd805f10920584558898d0ea219f45258b8317f631143cec3a70b061b5a226c4f10f3a28342918c97193611344d7c05f135e24b2226c1f50ad603c40b287510ea61d5c3aa8a4b0ece28c43938809036613042d785b3010a021c20b8491194a24b4432844c994b0e7c34d86b7081e17c455883a7049621244c88c04993707d42b580f110e225dc4be897b00be1d6c3a887530eae1d54525876714621c9c40481b3098216cc042844d889a092c1dd8a3e992f26144d78936941b1e744c18935135f0e7c506869a933b13c464382fb100226ac4eb897311be0ea407881f307f61ee43de875502ca328c0af480185f6321c27888010a72149c4ce88c711b2235c1008c0a933b0bec07881f308061ee43de875502ca057c096896b1336271c1d48ca290030bec64384f11906231c42c88d11196233c1d4805f07f61ee43de87c114961eac54487550f0a20345fd899111ae148c46c820118be058c07480f5025226b44ce858f8252301438a84a3100216cc2d885650b1d26b61b383690d8e0afc2a5871283e3264c5f78c9b135a32940f8892312b226bc4a141f183e213e42858c97131627c44fc87070b861644656c017002a20aa64bcc9719571c0437f8984994b239447589af120126b648f8905135e242a0f8c9ad03e1326e44f88a5135e22ea4d6c9ad12e60e1446f49ad86f6326c1c289ad119107c60f88999131625cc46f893d073e03c43828ca499531d443a98a4b0ece0d0c4c881b304ce021451f4ca593ae224c4d586b70cca196c55883bf194a2124026805300b21e843d387750eb20da41b3815f039a061c15f8ca7857a28f2652c123025a27c42748b430b06280c3638a73172911b61df804b08da292c651804c88db1fac40284c10b66108c24e846c994701640298a4b180d32861338c04993f185c3504c8f8be20a841378c8e83e332744c5897311be24f41cf870501e226fc02f89d713561adc3328ab1109204b40f889f09093058454f804c83e30efc078805f0246222c2c186c710a221243d487b10e5a28c41a1899106d2059413381a703e2301421584c0993b326c4d488c3135e232264dc95d135e2492615c7a70ee6136a4d4c0f10dfa325c0968c2b0ea2058402f897b125a0e7c4d44c2b825a292c026834704de1a7433e8c2a981f1d546074c978f3a1a72125c26704960a7a649c64b0b911e7632d86810f392fbe4c98c8717de241c4ac88e7114225044628c970a1a13e4285894912a2324c4a94c9785f607cc20187c1101a1ef43aa87bb0ece1ee454480f102be0594029805f1292325c53c8b9d19320ebc4214a798dfe1bac4a9895b0ad629e264ccb9d10861b1c2c185890b86254a64bc12310d225144a88681173a1bfc375895312b615ac2d781b10b06163406c84e9026e12e420f874904621c425f7cc8717de325c46088c711be226445f82fb0752143427c850b07f6233c46b88d90f721a0437f8a4b0d322e5430888dc992f269444d89010a1a13e428588f111f223ec649c6810dfe2e724d2c9a5123e242444e83a917a6143427c850b0f72244448b891914961a0437f8b9519131a64308891c934b0bec64488a311760ea41fd87b914962e5445c867f15b622d428384f3115622cc30886990dd6269445e4c8985f607cc28684f90a16100c3de878502b625cc4b1896b12da1a0437f86990c2225bc4b882531721056e17d81f308061ef43c287b91512292c28584f90a1a0ea45288c8902b627c44fc8a03088231d42e184e70dde048c0268a0698eb160c2ca86c7140d056e27c850b068a3254091815b191e1a6437f89eb13ee31d41174c8f8be21844151825313f932264df8aa51379321e64788c106fe231a5f7cc8717de230446388df113222fc17d83a907f61ee45258bfb172a235c46e8c950c221a6437589a511c12fbe5f78c858cee23f25f7cc8517de247c48483a917a61ee45258b95154a24725f7c1f301e20bec20187b90f7a1eac3aa816502be014c02c8123025a274c4d589d712e627c41d48a511912280c1188b43097220aa4e9c0f103e60bec20187bd0eaa057c096816500b2014c3c289d307520ed41d8834112be25944b58975180a1a04375824b0d3217c414d49d381e207cc17d84030f7a1d540af8889025a25ac34081f3149e25c43088c24911307cc07882fb0806) (ReplayFast.packedGroup 6 0xd641ae81e31943036c0a64c9d840207cc46c4c9b929a005c00680151051325e14d8c9384ca2ea2647ca41053532362858bc309b232265c1875099070d7463ac2ed046e0a2a62fc2ed05153156009800b023d301e4dd825312212f8e18b8334975f2b344a84b558d8629be53784d68fc315942b487e0968b00d4130801317c52b1e30b85429093128c24f89ca8e3b094c44e415b8e4a1f2c21f40e181c2056c4b989690cf621221b7c00d0e39056e070815b13160dbc53c839f16c529e64ec878f14cf1a9435b49d383be079c2b0478f801a32b21b7c70513150b1e04c873d0f1e1d84163818b06dd272e2c3858d1525113602c81ff02c9056e070815b158211324d6c053053d26a617e808505ad268655289f6933b244c0068bae8f3b00543fe446d8cf62602226c46d077e269455886b70f3a2b1c1d08933120a24fc461844d0cfa26823cec9a515621adc4c0890b124e26341d1867d0f3a11345ce899d12f5269638086eb131911b637e87cf158e24cc482846d127e2ac433e86b70742230c22689a1973a2682236cac7120a24cc37e846d126e264c1d088c3089a172425489a1925a267628689a888db2b1c4828933125e24a443286fd0a16264c1bd83a11186113464e80f103ea15ac30b8ca908da05924c9c9310d6e1a943edc017002a003440d47cf930207c633b89868393005c00a800d1049068e3c587da82b722945638b55113d03860d189e70cf6068c4b983a913ae22ec4f389ab127a247c1bf88570f721ef45258a890eaa2fec5ca89f1140603844ce88df03e603c40ad8c5f02be264c220812313f231d427340e18752215c3de87550f722a243d58a4b13ae26ac1d181f10f9e281c37789f91326039419b833d03860724070831b006620aa4c9c50b04020ea45e18ca302c9264608a81031055068e56081a292f3148c55248898a4e1a62431c6630da52006362836f05ba187c04c882d0c5907160e281648e1f0064215c31d02060cda0e2c7570e86114a0d1c1a3038a10ac38789248857299c21589050e1f0e8c08a81c900660cec333858f8dfa1ada215c6fd0752215c3dc8a4b172a2fec64a81f107462f3449d41f18752215c3dc8a890f56292c35b87cf1561071664381c5118e24244b488a303e6267407889a513a6317a0e2c6fd190e068c00d81c5113a22c444c842b1689074633f8bf0838b0ea464381c5118224540f98bd30e1e03c44d287b918be292c5fd8b95192a32220e2c1c51002272c46a41c583e20ea442b87b914962e545fd8c95190e1a6464981c50c22279446e89f70a1622220e2c1c504020ea442b87b9149626445fd87c1101a1ef43aa8b9306860d14133812510c6074446888cb119e142c2c741f18752215c3dc8a890f56292c6438367009a2e4c36286c7057e049409484930b0607c44bc8801139525e61d488570f72292c5ca8bfb192a1ef43c282fb0b861a644318611191e269c651486383e60ea442b87b9190e292c4c887bd0eaa1f040e281d10a16320a0f8c8cb1359074617d88d5136a26844bc41c5990e278446c815b1905068e0f881d1013e029c23f8931011a0e8c0e481c50206068a0e8c1d1124a1bf41d186b70d4a1c720e8c1a5075229e444e889f114e215442b83a30f72292c54488630dfe1bac0e888b490c70ea442b87b915121eac525837f034a1adc5588863009a264c06c81cf04a226b253cc3a914f20e8c48288570f72292c5fd8b95192a24ec5f7c6fd179b182c34d4a798dfa29e23e7c3a913222e5402686c50d8e049409487ce94f30ea435b86630cb61a945588a7914961ee442b8baf802a005c3eb4a7987522e540268343024a04a4132826b14f2247430585eb002a005c20e4a7990ae1ee43d58a890d8a1f3c3634a67913a228c44f83a90746299a0e8c8bd009a1b1c43181d10b12161c06c818b160204d2533c8b704a6264a3e7c1a506fe218c1b3854b0582062c3b087cf0c5928365e682a293270bec1bf886307f6060c3dd81c515fe01fc16b486385f60dfc1fd83690eea1eea42dca4b1729215e17d8bae83e30cfc4c9885703e22fbc45788011225215e643886310de216c42b83a9133a056c4448c8292972e5451b829a90e70efc603804c8feb149c46747c7802e0054418471d802e00544b0447d802e21ca0f8c99303e211f447288e911ce22fc480871d158e23aa38ec89b01e213c41d481f317a61ee43dd87bd0f82292c5188755101a2fec0b288f90a4e148c47888fb0ad616cc22784c088fb07c44c9847d123e241444e89070e1e2b1c485470f918203c448484f1190e0ea46418bd30a72149c3de8919122e1d540968bc288fb07c44c9847d124625644508941118a0b0c218cac712850b0e1c280f1129621a44a284f105f607cc20187b90f761ef43e087ab0ece28c43aa880d02ca057c029805f00b2252429c852712a625442b58a79024e04ac2d985af036613042c18589091219dc4218ab112b610c436b87c7074e1cac38782c306cd11f60f889930fea228c44f8899117610ac56388a488571bf41d4838505f60fec3dc8a4b172a22e433f87c1101a13c421585390a4e22d4459856b03f616bc2c18589141910ae1d4838505f60fec3dc8a4b172a22e433f87ab13221f0440687bb15fe2a244568855114e13c4455847d116a148c4598345068604c4097826708561c5453387248857)) (q (ReplayFast.packedGroup 6 0x25ca53ac31b17f9285e30c84c512de19e433b892512d2044c083811b1146285c4b0831b066a0e7c4ae8d690d3e1a845b88ad70cfa1a0436f894112ea31ac53a896a9ad325bc33b89690cf2249426281130236041c50b89611ad20c6c19a839f12ba228c437851d098614bc4b58d6712da25d463586e514ea25043418bfc9ad31974120869f05620ad429980c900f128364b38a0c9acf19f4351866e9acb07d40af44c5898a358e4b4867712dd35865448acc9a5310ec6944d5f8ee620726aec6eb0da9356e3de83f89ab315e437f86b6898b13142598c989aaf180c02f8d5585462f3c0b14a7d8dfa1a7250bc25f04ba2582262c967098a2d2c1b744c59a9e25cc4b384c50a661334506c57306dd2596330869c92bf1a0c18b83370d661a72436c6eb0d3913166a7897310da1314552480b8e86202a262cd4f12e621b433f8963084625bc33c89250a6e1314451895f19321a945a3895d1212291447482530c060bec02f8a0d0b9d257e6a786fd12e521b64b88c9912c625bc2fa84231a9e25cc54e896d0cf22494436895f12ca15cc3528435099a006c01c84f10a6e147468988a312d6250421d812d142e1bf43fd87f70d6e2d1c39687a90e861d141d1895d14fa17742ec88c704020b7c138815f17f6039c1d98a3c9aa709bc6a8c43b1a39290652082a097c32f842014d4f8ce225ba6a6c51117d131f64b58c6b18f9352e0f783fc824305fc0be82130241352630e869e9a8f1a0428e8a649a8b0bb417786d49a870b9c11f82ca963b0c4458e4d418e121a6430586170889296e3728a5a9a7f015451e4d3d876a0d1269dc035023d320e6418a829a73075c0a54d37899634d62668037086934ce02980ed02c92cfe630835906b60a1c59f4d31862e0d72697c68f02862a32696c12b024e28f2695c2531722216c3c04d298bfa09bc2ee881f0f522e52677c26f0bb6188c67783429a4f1d544044d258b121b0a691c31702c6059409180e506ba344c13282490531348634085230d31347e38484a90a7217225dbc0f103e62eda68ecc2b068d346e3b987a69a33230421587d6875b237408a83ac9a2f231408a88289a2b051c25c8b429a270c5c19c4d11863a0c6c4154d0f877e2b345398bfa9a1b1bdc54b454d831215321d6c8dd0206200a0e6c3ad039a0ff267ec115020620fa0e6c1cd06d104a60948cfc86830d041504d0b85f20edc1fd4d098c1a1a342e582850bcd341e18e88308c5318a43624d058a2e26d2681c3d304292e4e18e882890d32e4c4344d01939e268c4468a9299871c146614cbd8f8632f41fe4cff896e19ba661ccc3168d32de2098cb7081d26be1a189af068932b60b18cad054133f61de834499c31a2418b83d306b103860708ce119f133ee33a893299f319c44f1447d938a11f23e3c6a5115e00343e34cf78d4a072267ac6a50f3b274400b800d0f3933ce66f890499e31a943ed4cef874e1b52676c3c507861ce2616c3a7185933ae17d890899d301640fe81648f8f22bc35287c699cf0e04672c1fb07f9008614d80210541338e08181151061338633980e099bf0ebc42b4cdd8aca16ba66dc03d0076058a66cc39f0746232266bc317066d3356378870713f5334e376870313f5334624384850981333e1d188c0999b107c210866e9997123424885b099932e544004cc78eb20592662c7050dda26322a6c5650b0e15321e0c58d078103860708cbe99871a9465cc8f51971300e3408c02998321343a285d89787013454f8bc2991b04b42c48c8c997f321447b4cbd86fe238a65dc3af0d8d32e60068017002a1f6265bc3d1163103860708cb487830f043634cb593ce32ce33b89fe85ab060c2c1856085870aec16a41c5940e1bbc4fc40e181c207144a782c316c111f6006847c99630ebc5e942c38d0622c44b486fd0d3617c448a8617136a278c02f8253196226041cf82c29963245417d837f05461c9c3df840307f607cc1d788d5156232be1d186b6838b19ec0e24cad84ca048c1b04c6f8d061a6a0e4c97f0391301e33b891a977f19f4341895a9753093c6374ac7849e2d6243dc3b707721c920e2c0e10dfa07145b0443181e215ac5df8bde838b071421882c3073e07c2161c6830d360c5c35b8be3066e19343528035082609844bf8016838b101c16186830d3a1a6c27885f1175221ec1bd83a3158e14e43058c0705f6246c488891711822474214805f03e603c421d81c4980f32b40f98b458cee236a43dcba90d061a6c2f8869d09e20c5c35b8be3168a0cdc3528ab104920ebc5638539195e21ec17d899c90f70c5c34183fb0f7a1e14151829b00be0994603887b02062a1a657c37f13392ea6341869d09e21a6c291852717520dec1d18c9d195a0bec48c891111822f7c078856b12362efe3a98a31177d32b62f883170d06100c3de87550f0a325c02f8c0697531a0c34e852309e20c5c35b8be3066e1a940728035175232664b3836e97531a0c4ce826105f60dfc11b8017175208044e642c3928232b41bd83a3120e231417d82c303e603c420187b90f7a2a243aa8bb712922e74340884312a20ebc64c4cad8d6e32ae3528c9a886310c44914b458d060c5c4378be3168a0cda654c03504c132961d78acc8fb724c43ed4c5598aa0ce264bc31705460a84124826506720d74072812302c1301e34188cf180e07cc0788c969947) (ReplayFast.packedGroup 6 0x32403c82b49cb30c7c13e83d906b1395e26584cd006e036c2104e558cda1392729c5f50bb92ff60098bfc9ca310d42684e4f948e19ba726cb8309ad392e0ef83e89c9312e40a384ee9c8f128c10185b29c8b128c2d84bb98bea2ee2216c427085a1f7a711c6e51c4538561ae81e306b138360f384ee9b9b373432c84af013a032c70a4dcd8c7e18e4706809d0fde37341584e438cb2033c257424d8c72196211ac271057e09342ee8235102d390601782ae9aa7188c6a94e3f887604b46c185d89c7b13843694e3b896a38e433683389c73097412f841e9c6f10d42674e35808a011c1ae4e339abe136a718c2b1005a0ada5fec32117f903ce140835c81bf037c0794e2f8dfa367a716c3b70c561b12715c53915ad38a60fd88989a0f0cf419b825d04be341a57cc31b15f1389e08a8dfe9c4b0e5c19b4e2386f60e640da8ca5075e29fa705c6a706320e641ba4dff84be0cf26ebc67712a901b630e869b0cfa1a8429c8d6318de2634187806d04ba37fc15b8c1908c6196431c80a505e2375a6ffce0d051a12ac05282ed1baf1044206839d044d01b6187861d0d36198435085390a66358c6378dd71bfe0ae40368e0a9c431c2c4c44e1f8e16209270ec4cd0996041c20d42e985d20b2a70dc043008e0ada70cc3c90819385e1ea86350da9385615b8b7f0519384e2c48e118ad62952707c49b09321b4a706c65905de18e2705c33506720e7408f8013051a0294176822708210d2e1df834a9c0f381c70489e109fe277a704c50b09f227aa703c8b1116a13cc4594e058c8e1192701c4f1187138061cc83349bff18746fec073057137ee3728acc92e70e641cf8973075e262a6fcc2011bdd03ce0ee814c80ab03cc02a8164952314645484df78b261aa436b4df586420a141ae4df380f605fa015c17b005605fa632c00b0515191e01784368bc70c8420e40c98562032415a40679ac60a0430985e300ce191a5eac32317a9191e32382b680cf010c140861318ca36442f586630cd6172c1ae8359199a078c178806701552c9e37e8d6286af2c9c1ab4a67887613ec2c48a66956f1c1455b4df1896214646c0478f93b21e3a6f7c05f0a2605921f6c0a701520fb267fc6a90d0e33fa6f6c38506d137ae2418015002e107c20e880f0b2a1a1c27784e50a4a052a6f2c0171bc937a600a800d0239379e1378d509bcb0054006848306523332567c52d159d0dbe4b3836e9bc7159c2c385ae86bf0c341838c61015604fc1af4de182762bb26efc1430d1e147c54646378d0a18da59fc68d167d18de31b83d50da937760c081d702f9376e55886b68efb1df43924dd985b60b642ed4b298dda1a145944209843208226ebc30f0561082610480aa95eb31a46e88af49a5f11046974dd58b2a374e37c86d29ba318c434286d303ce1b520c8c1910ac1373e258851d0999373601680789b97027403c4dc98c4a2a4a6e3c84514b5371621d84dc9b8709ac1338a3c9b8307940a54d51825a140c6a84dbf8cfa182c2f64dbd8b2a139427386650972052c0f186d69b770c6c18e8960989f1f0c3fd40778a721c24254846508d600bc03b80c70192347c2e3854f189d36e61008acd02c61cb442845ed8c622cb462485ed0b960bb4144436f8b2e0dba52ac6c714aa16ba6dbc12d0876136a2bdc1190af536d607480f50e210d06396878b0682058a6d9c0e70e2936c608684d29b5f1a046c74dad8cfa1bcc34d4dab8cfa1bcc5224da98cfa1bd45d94ad58c322b526d3c67d0dee28aa6d2c1e502a1368e33e86f70d3936863418a2a9b3f1a0c5224b9d8a662e72595c3d31632191459586d90cce079459b4d9d8db21aa42ce4c0f981e05926cdc3b915253666299869e9b2f0ff45d281629b2b00ac01a82b49b2700bc01c82b49b23184c2f64d8f8a4e35226c6c143178e139c33686cf06b5362e274835d05da079c1f44d8982321332264c6170991361e190868d050a0d826c2c6490d6d360e6af84dc9b0315e469b4d7f89d613940f280db029535f63d3877309b131e627384eb188e19b40f38c789af711442ec88150fa535e6091817e9aef12c42654d75840610026b9c10b066d35c62b984cc967310cc59c4d6f874e0fe26b6c617111135ae27f8a5b0f7235a65c184d89ac719fc309869a9aa7160c3694c7d8d4a15cc35b4bf18cfe14cc5f84c6b840210025e8c63b0da52dee31186d294cf176450bc81d0ee6135a444c681111128361a38a9f02c121be17d8d2a898b076c2d141b59ac621bc0da84c5020e046c4b041b5836a31aa4b1c52f0d3906d637e81b50be2285c47484c501ca185c4b789630cf219dc49289690232044c46388a300be28341cf890912ba2abc12981f305f625ac151850317a128364b38a0d14ce005a0dac4c5036a228c6b1811310dd06d60da8c6a899314e434c41b58992285c47481b50dfa1a6c33e86830cfe1a044a0897112d604b41378d53068e258c3d385390ee631f2437c9250cf225ba0dac4c916e225046128a1711d21314072867d0cfe1a044b8896b04de04b41a38d530f4e258c3ac877302be136463e81e90b061c240da44c9942e131443784f11ad6258c6a789731ad225a46b68681106625ac27f896d0e1212a4235846516f613226b6cd4f184a25ca6b4c50b09f235a26b5c5170a26140c4b98d6992da25ac690c6ff1a41285e50b8c6b9a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac609d835c8d5f093c196449b8d1e2ef224cc65d048d125e1d48ce6892b0e24672447f87320cda030c0610e661c921f6c26f06910fae2c48dc4862b1bec47a4243873e2f8c69d8cd681531a1c6de409f939a027c4e840a7989e135a04fc6b1051e090c23f80a9014e1bf404f864d0c16126c18a86831d4e0c5c34e83eb07da0e7c35783e915060d641458013048208dc337833909be130c25d43ed8d061a7418b828f092e029c24c8be3066e00d4130823706ba05a46508d4713890fae35383991b0a3acc1bb43158c1627541f58ea70dfa244c18a82fb14a625fa1f5c49b0152029c1f583ed092a3a9a24dc67d115d12561cf86a7063236141bb81bb128d0c564a686fd1226126424d831512fe34ac1d383b512cd0c564a686fd12260e7c20683a71a55027e37e828f0152027c24a849b0cb20c545f386a10d36198433c8931168e27244a349dd8e1631ba47ac3d30db11ac635888f493b319c43ce49cd93b219c44e846b18d62244a4b3c6d913b91ac6121847f0f3a3ab435889670cc2196c75886b70ce227647538c39066e272626389c58cee27124b3cbdb1d5122be35186ed1c1d1ac64b38ab712fe0dfc35886af0cf224c4754847f0746234c74e86191b3e291462c894d0d020bcc4e48eab115e39bc4e681fb1c453aae0f98c0a956f125424d8eab156d3ab605386a71d5a19e4498831906ee3abc3828b471d6706ec19b4eaf8d4e19e4498831906e619c44ec86fd0152029c74e8d9f0d720faa121c47f01521e7416682cb048608e47568eae9d631bf47544eaf8cf20cd44984bbb8d022eea756c3991d4d3aae30c8ea98ce22762753c67912613a9617d824f05a53a8e09283469d4315dc00b4e9f8dfe15f435b4e9d872e126c24c89dd0dd61b4a74dc5390a46110a74cc93911ca180449e40f793c603dc45b4e979306379c4bd4e9591ee278c30089e6975b048c5d64c5394962a2469e8c530d8d3a4e3538a9a975f2ebc4a94b5981de07cc5ac4e918a5614fc221405d80ba305a747c1c3038e03140464e8d877e0d0a745c319066d3a262b98c9a9bb715f46ed4d17867a0cd418d8d1697270c6c5c94e8783fe01640b1482d813220b2742c05f12913a0e209840f06262e02740cc9b1cff15dc35b4e7d8e7a1d3409b4e7b94020ed44aa4e798c2e3662144c6850bd2179433185cb166618dc1444e77953e0d126adc7851ab539b61d383a91cda1b5a4cfc603133d39d60b18a9f0691052e2588a651afe079471b8009029539ce0ca81c69cdf14f473848ef832a23ba6a0c3970d312cae0378176934b1a24595406d934a01b243ec00f10f929d60088a7495cf1a3c5734833906635020cdc00f03352a462588a909cdb1aac3548c989cd3011c02485e89a471a0c6914b2b8ca62caa6b5c5891ad501b632b806c885b105c2164e3f8a0638fa424c4911091370e01f8dc29a5b00f469649cb8922272a72bc6691cad17b634285ec94eb004c53a492b851e038239bc1f90e6d217642e892a964738d45914ae78a522b9a5fec01117f936de27a8db6965b1a145964e678de636fa03bc61700ed35060248d4083371ab40cd4e178df6385a6eac6871ba92f1e3478bc69c931c242644d918cfe3642652c6e519491e5604d879497ab1a3c5ea4cfd8d1e3922671c11919f933560858ce2959333545644dbb863236ea419c0491065111e0248446888b01242224e6193ba00347334e53847e0a2a0d1c1a308a935e60258d789b9b09947294d6585720b841464c23821e2efe12f8338872f19f41cb8c3c954737740a843978cfa28047368aa3072e198408d833895470e5c33e868113e619fc5028bbf0cbe00e401a84cf1aca097c7378902872f19f41cb8a009087043461143978cfa0e5c736469581ca2a8a1cbc843023219f41cb89030d0227cc33f8a05177e197c7378c22872f210c33e8a010d2a39e41cb8e608d2b19f44218a0112ea1a54739867d108637342248e75117a19fc502868113e62efc32f8e370d2e39a234ac67d108637342248e75117a280432f8e770ff2041471b852f13f639e4730837b073a24844c682010d2939e633e8e6c9cef19f4500825d1cd939d632f8537021a38da6e6c67d108637345008e73823239b26e6c67d138214cc421865f1845359633e8ad6986b14dc61c4c2f825a13fc6b248438cfa210c56bcc43127d28f66178342908730d433e88e115ae28f44fd839f073224844c6897503f6210c4818c390d2b19f442189030d0227cc5df867f0d061a5c34a85330a6e22f460582f31b9939be29985371382379c45e4ba5974a057a61ac6fd0cfa196c35b85731ccd2b5e33e837b186a24fc56b8a690ff130d633e8c3495af0dec33e865b0cc20cdc19a823912420e2c1c2898d036a269435b837706e60f340dd4a3d8cfa39bc49f852f0cfa197c51e89030af22b5c265861d086939c630c8ad6947b19f432f8a3d117a044c54e4a3d8cfa19fc502868113e62efc6f38b531381015e02b8a3c9cdf19f46214e6d8cf224fa735c65f15391fce21d85030fe6057a734cd5104ca01e2733c9dd002e00543fc4e658d0618745e54e638f7a1002730c42b15f2389c3fc487593ce12c44f843cb83ce155c2cf4327879628641bb419b83360c9c009800910ea0ba617483769cbf0c8c4154e5d8d1e037a72dc117020a206a543ce35150d110e024844280f3) (ReplayFast.packedGroup 6 0x21442b587c311ee14d47ae4f658dce13c45a6869303f6181433989610f722a246fd89b70a6a277a7b1c0671ec23d645c4883d0f8620d454486e71eca05a466b837b07323d2c7a681fb1ec63d9e17d84029ecb20f43e1883515121b9c18b868d06b637d41d38f5b1e9a07ec4b04f6391f23294474496192c20ff41bd8cd69ec3019c28f8c210d1a2e240a18d31050e37d42948f5900ce3d847868f649ec31b8c0a18f611ec63d9618b835b1eb63d0c1f44f6381fe043c3ea8f1f0fb13d863718143107a1f0c7ae4f5f87f60ff417d81fb11813d7618b835b074e3d6c1f489611e873d0c19c496181fe043c3ff8ce712c13d6e18b8e3507321a9c66b80ff021e33327acc97f17113d2666f896c9713019c7a48b889eaf042440d4f558cea249a722c1f91c893d4e33a89368acb16bc24385650ed92fb624385b106022fb26a5c3b91a953d462c484d682b7123c0ad4f4f951237ec4cd4a43875e1a4c5218ce69e9b235c65288c69a9b0bec6a6487b8e4a21ec17c840094130e245044f4b922e32944844f498cea019a7a3c195133937d63468df49e8b1a3418f8be70d4e38d41428ccc9de33bc440d4f3d83de16ba765c57719712ae676588e480cf1a3479e831715720a040338d31027605a479fcf2b06712ae679e83170d1a13c479489f91316281c3728f3f11be07ec7a28ab915a616242b585af100a2e0c54484d9194a048c0da8d31050a3d0423f4f459e7a3ca44fc898b1e7e237c0fd8a0712020c5c7a289e70a3e044c19b89f114ff0dec37289730732247c0da82fb14fe32927a2c3170d1a12f42a081431a620d6c14382851e820cdc19c8f4307320fa27a1c09b03b205dc016807a9e8303fc087882a9e7f25fc79e4f0d8d1a03fc087816900320a146984e919c2a3c32033c2810d1a3a4430980669e7b1a345f78b6c9e5f05b47974f3b99ce21146524f398afe0c7c35380510b421e3c25988ee9e6f14ac28f8b629e6b247c563c2fb158d3cce346828707b20d82798c09f03853cbe1098b229e5b12e40a380e303c233f2795c25d04be20aa757c3230972051c75780e29e372be419b8f1b06692b1608c8ac49daf004c76b4f298c161bf46374f27820e046c6664f2585f624720c9c19301c53c4600680171e213c8e2cb8ee49e43084c0bc4f1f8c0a2e8a78ec28106ad31a62558c68966f04fc59b435f85020d7a78dc03510553c6610e820d0155179636984e10bc93c5e35485970da53c561d383fc9e27147c57b4f11802a20c2787c213015537ae0068dea9abb1a8c6ae4f0d82de3c2e58e8a1a9e1312cc3c74f07912a0d741ab8eff1cbd36c62bf8db096fb38d462d8b7c9e0b027411545079e0a13cc28389b69e0b277c27d89b49e0701c40554f018aee39826cac06905020d5c1ae8eed1b2a0b8c0bb4eff80d200ac0be82e3006a0aba77ec6130c3a1112033c5eb0bd219ac1ae813b00cd30b61fd8c2d05313bee25b878e9df30e6c0da8ef799be247a3eece5f0fba20aa6e9c6a31ba534162878d049deb183c31885e887070e0c1c4837d118d3bce1c389189de30df44b0438392ba0e0c4644ee98dda3ba2777c5770f1d3bb633582810bd638c42f14ee99dd21b5a22cc4cd08b21342775c27d01553ba62cb878e845b070c0e381d7018a08b22f1c3230bc5148629085c69dcf003400a8017101d3b9600a800d002e0062771c6050c0226ea770c4831dbf005400b841a9dbb005400b800d10053b6e37d84410c6218341444ed99cba1ada6eac6311ba92bbe18f8aee960b1bbc3518595096214642bc8a91160a3a7435b85c301b606f408e4ed7850a2a1a76ac5710f1d3b4e35186ed0d6d3b463558ecc9d9f005c3ea4ecd863e19ba72fc3211cbd3b2e1be88e89d93011402484ea8b37316c36b86d50b3618d40554ec3808a3b0a763c3d30dae138c1ad835706423b166a2828a9d87011c1ab4ec18c762cca75fc67713d13af65588a9a9d7719dc4fa4eb98d6e18ec4ce854f0da52f663758bd89d6f18c42f34eb59d6a23c42fa88fe9d6b180c2fb89bc9d67185c6a04ea1896632e20a5c4b1029613aa6e0cdc109c9027e04f8ea095e7027c5794e83813e3a0a1afc09f06bd37a604f8de89bd7027c6f54de5813e379257ac09f15e931e604f8c78934b027c4d24209813e082259fc09f167d2c7604f8b1c996f027c65b400d813e003200ac09f002921f604f887c802f027c00b4c61813e3182171c09f05c5316e04f8c5a9627027c5894b81813e2e025bec09f16f92c8e04f8b22988f027c6234b19813e2c62391c09f0e452ba604f8ae88157027c0554eb18aee0722757c1e109d13ab604f8c6d002a00342418ccc9d531adc74f88d38ae2234a753c39b1d253a762658037099939762b9878e9c1f142c28689b881a3032c06882b69b8b1104532854f0f1d15662ac866e9b7b12dc4774d7d81b2062c58081369a77277c33b89ec9a571a943c74ce5954a279262ccaa513dd313e4f3857f11bd121e2d784870b6130262bf857311a52ef61d78bbc97cf0c7c1ae4bbd86fa0ff255bc5891af9275637f869c92ff0e8c4bf49d187520fea4e6c03908691c6638c87d09393097c4a643278876135a0d6c32706e906ae0d681ab0b5d27161ac8e5d06ad25fe0858cd692cf12d420f494d821e0cf2498cc0918d5244e5258bfa91eb21146fd48af82461372399cd610f71)) (q (ReplayFast.packedGroup 6 0x3cdc0fd84d716aa2e0c53686250c5620144258de31c8a121c6cd86c68b0b162421d8a6f0b1210ec26b81fb0b121b943fd8b830f8620141fe8d4b1bc6391424383b71526189469244098b120184278833f02a6069420481b5075e32941be8851109e1ec43b9836909ba161406c81cf03162c040994f0f887629ba204c10d1dd61022423c41f108d10264ca86a707362a6c20480ab0c9e192470d4eeb80de084c0bb4e11840e3c3a706c3231e5935367618eeb06ad31d625e867316c530f637286c51c5a18944e5496182861a3c71a835b06ba3cbc796827905da05dc034806f083e3834055406192c2018429b8c3c80c3019c4b08a05120626344fd8061062e281c2fd8c7513d214d4089833713820dec4bf88e11a9a248263ac96118bf19cc503496192c2317c4c585370f9d317e4b08f489487317c698496192c2290c29b8c5d9d7627824b0ca4311f6019c4fb806109e227e437185fb0d2620f43e1831712fe258446c80ff021e05a400c891907160bec66f83fb12da0e9c1cc8f7106ad290e030806709e2290c47f8c5d120214ac341853f11f223c42c4843b09ae29b44258ca508da06d262ec067148623fc03084f10ce623dc28f8535022623e44788cd70b1210ec5378ca5073223a2521c06100ce290c348852b0d0614dc62e8e531efe25fc46a891503f60bec7114c5d8a7e1a0c37284f112fe11b40da83af18ba1624652884f0ee63d447bd81fb1c213176341846d036a0ebc4bf853f0a561b942788c75110a266c4f789b711ae07ec2b58a55122e0bec1ff87b90f822a244068e2d0d8a16cc3128848948701840338f6d12fe290c26a8c5d13ce3cdc08981fb14fe335a62ec31712fe3df437284f11f063e1466b83991f0214d462e869317d23d2e41a82fb1e953e160898f809f0725fc5a64f8193ca24542fd8f749eff0c5c19b833501fe043c0898169107e08dc6984f7d86f60cdc08988d507162452521ca4313e2147c4f34a4398ea25fc2788a430d1e27bc46b85fb17d20bec48b4a4398ea25fc37284f108da3df44f788d712d617ec5214f7d92fe13c428f852911aa31745f48f7785f624527b8c23706693db63398cb29ed707ec7b3891688db0c5c1cc8337066a05a42364c7592fe0c5c1bd8337066a05a4614868f1a6231d41ad4c2991ae0e2c48b446d9a6208dc7ad406180c230a4493898b0a6e11b2614c061185224dc4fc85370cf62782614c061185224f47acc53716c13d4e18f8be718be0d6a77cc49f0b5530a60308ef9140e14dc6144ef980c23be44808537197d3be6030806709e23be433d8ad31e6e3d6429585371ca627944da843b1ea624527accad309e2280c4f389bf0a3e27c421d891f1ea716241c481fb0dca0bec05384029e6f237c29b88d49df31b940308f531e6e19ec7298f6b036a0ebc65288510f861ec45de836903d2060c7ac8ad3034a15046278ef9021a070a7b5cad31e723d6629b8ac09e730e6c79c85409ca727c429b89de85cf0b9c7294f3780c23cda143c6a7063e0a1a7a9c38716d619ec29b89149d4b10647a8899a80c301847aa4c1f8e9a04ca030c0611ea50a1e7b6828680c3018460f423f847e0a1a030c0671eb2018418f8ea5031d3d8e37381ef107a1f0c7b54ea58dce13c47b1853518ba1a4c41a883d15121f0c7524f638dce3dc27a5ca891e9501860c7806100ce13c47b1853518ba3dda7bdc8dd0876233a7bcc67512693dde33a890511860e2c7bac2fb17d13dce01e804109b93d8e27886e703de20f43e18f631266235448a81fb07123d9a7b1c6751276241446185fb07160bec3c340619eb21b9c03384f100c214d462e8693031e20f43e1883515121b9c6fd8ea58dce3d8c7a54dfb907a1e5c353839b1bf60e9c3b58373032a0aec4ce8ea50fb537ee41e87c3106a2a246fd40619eb201840c786e700ce3dc627881ef106a2a247a586e703de20f43e18f6399be3d8a7b6c6a71eda1daa030c061031d37ee6fd8f709e07010c7814f71926a2e2448b40619eb213c403386a70d221504030876b032a1f6c37381ef0d4e0e6c1b982bb0ed6065441e8797133a3a961c38ea480c31b9c0f7883d0f86054c1d3806083df1a4c33985fb13c9018622486e70f1619d4432892f1276241449a85fb05f616243498401106a07bc1018b831512135c36485d70c56008403082a09edf28740fd8f670cea241211fc361047e0dca798c39b1e623db60ca80169ed71b9c50e8383075e3d8e33a8924870707ec67383fd070624927afcf5f1ec63da6482838b11853d8e5c48f61871223027acc51f17093a4633a881a97130e1c17d83fa850f0d841b982e70515019e3468b89062e38d403382811d2234c2033c067050e3d2633889869e1b0e9c566428780ce13c414389fb11f61b8c78686930c0a19cc4dc853513c13c3603389fb0dc62e24786883d0f862582538c2fb1231258666b83991e922462143cf591712019c27886e7050e240c4b086930c0a19cc4e0853513d1258641e87c311c207ec373896102d2335c1bd8f671241258618b868d06b637d41d38f5b12c10a1e0338f611eb22e247b184f1050e048c0b48cd707323da447c88e90b1229c46524f698dce13c45a686930c023d960da83af19ce1ee47aeca891bf627b2143c6e7062e1a342788d3106b637d414383a71eb63d9447c88bf11d2162465281fb14aa) (ReplayFast.packedGroup 6 0x1940338061171603fc085810f0226048433989e5143a0f2e346814318f237d420e4121862e1b941cc81210ce63c7c5a689e51efa26d41e589151d2a13dc7ba41218dca20d441e883b17061f0c40681211e8a048c0a184f70bc623a62c484d882431b9446e89e502421424545858913dd0196033806100ca23fc57383171dee23e427e83171dee23e42c4868d1c6a1b9423f897f11d20ce445f83af194a07ec4278a550ee6158c2b588f709a6133401c84b5083613640918df495cf063c032c06100ca2e2c18b8ef70dca3e0c3388f64943b1b944b489df122a32944228cde94270ebc0da4585924a329449a4065863e11fc372806700c201942c28675127619cc4998f1f125a34bc49a84fd1d321a4a2c2c1fb0dca20f43e1867508162fb2103c42912710196372820700ca13f434986751d3101960328b4c879711045e483ca840f287410384d5063e1b946fd4207907a0c7c372806700c2019446e88c311ae1a340a188c1070e081a1e5c143063e2b9c63981e107960dd2032c0610cea019449a42078f161f0c10342878c0227b2032c39b063e1a9c028868f02863abc1438c471e660124055821302f20194798841c80cf019c79c43838ce62602033c067081107be2438a131525019e03086e500ce16140f78901036a0ebc1c1810d0222237c59e8f3b13e10e0e2e880611f1a27c41c183170d5f0cdc4bf8a7f03f6237a1c1c0610ba212f41c141ef8b0a019c03086af022604440f78b3d8d1e050c2588c651b160d6a3c3ccdf122d1abe2c28067097a17440308f8d03de0c5c4bf8f7d15c61b942fd8b4d03f6372427e8c7b19d62d020f7c675126a24940f788e48b0b019c37285850226043435789011e6a24f2357c0670b0a044c0c786e50b0a03940338113021a04440808787167a13f42fd8693107a1f0c3578f6e97db3d9c4824b3d91f224d446b8f7f03f62b1c48b47878d4e0c7c347814309622f9c71a8ccd04822a022c2c31f0b0a11fc5b64585863e11fc0c7831f08fe018477b858509fa3de22c2c5fb063e11fc0308ef70dca1a4c41a883d107637ec5c187c3101a3de475285891ee61e1c6858d4b0cea24bc461858503f62fb45f44787863e11fc0308ef70bf61b943498dfb0d5f19d47b440678d5e019c3728b5513ce06d43c389f10b1213cc652884f101a2a2c46f810b18e91e1e3578b55036a0ebc4f389010dca0184347814318ea0c5c4bf8d3106b6237c1328f05123e321c0fd817f05f6012c1ff87bd13fe1e142fb825305391abe65a80610ba2048418f806709ee19cc47b8675126625fc7c18f7d1f09178e46b8c291ed50a0e1c386ae82430c7c347814318f238d47a98be706b61114009800b050608dc1ed80ab1e06380409041ef8bf631ea033c06119f6178c0338901127a0c5c4bf8ef7066e237c4f881fb14fd019e2e8806100ce0c5c4bf8ef7066e13dc1bd81ef11ee3e0446a41ef8dca07bc47488bf11f20ebc0fd8e1283df1b942e885fb03de2d347a5878680cf174403088e5126624942fd850918f63d8c03389348bc70c7c23f893d063e11fc59e40678d1e050c0338c791dee05f403585e299f70cac7c78cfb13cd3e3e1958c749def1a3c0a1817d02f6031c5914383836a0ebc4f386e51dee06941c187b9151232947c689f09def279c37288df15ee27c465288510f863bda79ac8df03f60e2449e80e51e69161627d85849f1b050c7c64c7b8dca13f46528c7b0d253e363478a8d0962111427484cd099e153c22e859f03b605e2790c38b1ecd31c605f85b0985b302446a420785f6093c1038c2d03d231c2143c39b063e1a9c028868f00ce311c14380491e4108fe18f823e850f0e6c1434f2187b60f640558f031e4133762c38cdc98cb19b42f18bc6840f0e1c7b3406782861a3c2228bc7188e139c33680a50136081c1e5817906c2319403d406180c238bc0338c15982a281a7c5c675140d3e2630d8b1d16fd3e1e30c8b1d056d019e0338e2f00c13c160ec8f0507d13dfe49a838911ad019e0338f389ee32d544fc4f3f84ba097c00c4f3993f23cbe33889f49e5b2c74157406780ce10267a4898a80cf102418b806100ce04ec0b48f3f062e19c419c825d04be1ff2706c25d04be20fa4b0c25d04be203a033c40900c2019c4b08e0d19662b4a706c6e5062e111470689f10a8212f4089833706723cac48f8acb030625fc79b839912e606d456688510f6237b2706c3170d1e2cd47a08e0d1e7d25864b0853516ab19cc67c4961881225840338d9b16aa16246e4c67113d9366e33889fc96ab10244b08541062e044c19b84f10ce226ec4f683991e1e32940da4a2f8bf228ba4b0c31700c2019c347851f0a522cd471a835d06b6111413282ed12c22d542c184ef19fa38e420f8d25821e0ce25aac3a70dca13c433989e5138622044cb89b511aa17e40fd86c714aa3dfc428884f109a15b42b3837b08da1f0c406874507fe0fa472285db1bb2072c6e44961862e042c4b044098812249c580c6751315042603481091dd605dc10380aa8813019c2788c75171624f44eb89ab1126280c4f38ad30a3e26fc729843b0b12102409184dd14da212c65281b516023ce446f4b018876162426e8a6d10962e0c40286e503f6378c72284871a4a1b1c71686251b3510264f3851f1ca616240338a0315a626fc21d88931356275c37284f10812))) (q (q (ReplayFast.packedGroup 6 0x35d27a5c01704c13d160308c1a946b28d45a14f358ae632e2765c02d040a12c41c18ecb0ce224e408984cd1e0b15cc3ce4ecb896224f40898e819cba1332712c60112a900b601687ce997f2adc1a2402d805a32fa694c56b03f61b9452a402d95f608140168d291d0134ee33c89e29a530ed437e869d0d421a0430b85071a7533960ef819e960308e4414402d805a3a0457d82051d96235c64883b51a52266446746bd9d1a29cc363402d9d020ed43728afb040a00b471281b519ca21443638ca50b06277c5b0868102160e8c6b986bd149a2c02672c3b50f522e546724e25805a2bec1cd86a70dfa259635b857708f900b657d8205005a162433d8ecb126a0e8c6b986fd12c900b657d8e81076a1b941028e25036a1b1c42887c30f52337c0268b95024619ec7988f3302163c1419e842b066e05f4109831b005a01ec33088030c222f12799caa512753cc61d189049e0b042c0bd4e2595f60e6c353867b1c4a3c0e37e86b70aee1f6a740c0611d02253a765c68114f93abe08583a3066e199c72a4e8180c2375a712c10b1c49395637e8e809c4b0c647124e1384de3a32181c0990f320c0a68dc67311bd315e3398cb497131984580c66d18ae0d1247acb8912351e4e05c85b28797198472a420580c208143c985370a6a0f2c4a988fb11b227e44dc8605130a27e437184f10d2620f43e183b51a3519262b98ee487971e4c28f8535088614dc27880610aca23d44a188eb1316260c4bd86050d2620d46b083a7077e25745808927063215944c584f10c0a1a4c41a88151306250c353839906e6261c63d898907961adc324863d1a8617a263dc26f177123d63c9853711ea289e571890091eb01843c985370a3e14d410284bd0aca384c60d8a27076a15947578c7b0aca0ed447a8c79123d3abe1da856513e23c7c41e87c318f2245a709c8c51e6e22fc46b88cf076a31ee63d8f1e8f271e4c62e4d1b923231e617d838b07f51e4e3e7820509e201843728d1b11ce23dc45f83b50ad607ec3c9852b18f223e268dc20500c22bec29584f11a3634ec1da8dd7129d34ee3728dfb13be23d469d4dfb83f61b942b5867714aa16244f64d3b83f63ddc2004d1b8d222d1479b4c798b122952603c03d007e0d225e4c06118f10816102810d180e2f220c7c18f1201301e2bf83a317ea0cf418d8877007209825e4c2050a6e2cc238ccbc912710e0e33a8b50840b01841028985070614fc4dc852b13d6254c47d83b5108a34a44fb43839ee208161c1853f0a5613c4030820511d6239c1da88451d5d08161c1853f00c21c64295894302a608125d1ceb1195d08164bd8983130221c44bb897d034a13c44228989040a346a38cc719076a1b9429f852b1bf6042c1d18337063206d469d8ba3194a21443e18857180d37ee1da8dfb13be26d4694884513c937ee1da8e130cf624b46948bef9276211633f8bee8e33253c38c8941073619ec491810b1d151c6629589510dca1c6408583a3066e0c640da8ca5108a241a38cc94f0cf6248a1c1c7930e320e0a676cd8b12b91c6667687189b170c6423f4ced80c2362a38cc565167a32d408587190a5219cc4ef8ba387461af419b87b906322a2465289688e33042c33989b50c0a2e8c41e87c30d7b0e8c19b83191bf625a22b2c6e50dc2262a1e2c719087d0f0e18c8a80840b0f0c1e2858904de10ec2fe8f510fee2e0c3a18745100a01742ef820519da1af431285649a3710ec5ca8d1b1ea13abe47888f90dca23fc21d8f5114da212c5664e999d961ada709c67b126931c605d8c70908b211442b4dfb90ae24526c5c3b518f131ee3728d61106925061da83af12810e0e1c1898a8f271e4c47b4c7992b219cc4a74c1b92b22eae33889548bc70dfc48f41938972064a030cc5f0bc60184547c683151d233671b8039099d0186032806118be178c6c18f8b127d178e62f8065131a018448185e3119a118450348cd862e044c19b8ef713f623344bf88e11756306a2f1c065127e178c0328f8a98bf01944f485e318be0196030806518f631e26c1c31712ce342c6a54c7998f20c5c03280611b062bec4b3c07500d2010c089833904ba259c71b4d8398f20c5c03280611a162bec6a5c11302fa0ce4611804504ba38e420d84ce95f72bec33b867113cd34be33887fc9a1703fc09d817c99f7366c5014ceb8ce227c257dcafb13fd31ee30c8b70951f18645474c7980ca38bc5984aed95da044420e4c7387363bbc35b4c478c361aba614c11110552fb600b8ccc96632cc433c8bc98ce224f25b1cf7913e12cf65c28b628147011402380a101463b0c5f383e8966327fc573c6751271257e18b868315060d640918265143911864bf8683062e38d45b8811312be11fc19c84d3099a00e425a841f046e38541ac83e91e0a02740c0846100f52a2e7bd8f50943b2ee427d843b1b05030e37e8da0811b030c04646af895611aa032c0650bc71a0c0308a7c80cb019479c44f78cea27e2032c06508110f2e2b981c8824312cc0e440678ce6262a032c06700c20194501890102420c5c27b89f10796044c35743cb89ee27c42c486e513ce25fc46f81fb0ad613cc2d78805151232941e581b489ef0c5c0a18ef71bea3d021e5c3170d1a3d6c1cc86a7066a004c00585cb04720f2c33783770aba12ea090cb6d00cb019409084f702262cc227bc18f0243) (ReplayFast.packedGroup 6 0x334422784a500c61cd43f445ff8d4e2c2a2f0c7b90f7a292c3aa834302ca099402582b28b0b014c0b245658e8a1d5a2a6c6a70736259227bc12d197d139e3538e550d4e0c7c7a3876a879731b42c043838dfa1adc0b5c5771e21007600e816b072e30344f486fd145505ae60a801d803a00b40b58383186a27e21c1c01d1e5d069e0918aa082d7007462e4061863a03fc19c401d805a00741c1816b142a0dec0898061128633646c5895d12160efc1e5887112ee25f427885370a3e14d42b2898312f616245668851109e1ec44068ded06ce39140c28189057a0b040f78a93034e3be21c1c16b0706249a1e5c1c902f312cc6b8416b803a00b461a85ff003a044c01684e700c20e0c2c28c1b076a1b940b58075157e060409181e9154105ae2ff801d022600b46c584e702d601841c1858518360ed42a6874902f227c479d81b482f31b941da81fb07fa1ef441b87b91512292c2218a110d261d342f889b70d8a0d0c2fc862304ca17a44f7416b822612c457b84cf099a15cc39987bf09ee210c330831b079613a4764841b02d6097c59c8179055e11142f082b89087259c6a544f7801e13da3dfc1db0b3d1d265a688de8e67044c0c0817b008601a44b3813d1d9516161bd858502260cdc33683191086321a2c2cf69108612cc3ed44e78706007437284bd005a018428f853518360ed4273873303f61d242c2474d83f616123a4c733034a00b400e84bd07060dec1c0840b02263df419e825f1b751cce00e84bd0e662d3479b4733805a007429a85ff0a9b15fc08683a30a9917fe1c187188b0b0ed4372873307f9153619e833704be10d443b44e789e2394c49a89b710b6235c0fd84e707fa1ef441b86930bfe27b2273c8d71efa0e0418c896a870700740168c35070511fe2c284b10d0236bc6a38a8d03ca167c2b9822b9a6a35da0bcc1811bba0334115401d805a0074701847f09ce2604016801d0a9a30e41bd83b50dca270c4cb88810a5614fc4ef89b50b1205e449983a3073223540da891503f632947118851109e0bfc17b87b1101a0d9c1b482c1030a07ba0bcc3b50dca05e42c4839b036a32944278773108a0c9c4f2454d88fe139c00e802d0a9a30e22c2cefd108115364c0894d12660ed4372852b13be15340bcc17911a9153637e8a450cb62592273c1f1003a00b4701847f005a00742738c39076a14ac6fd44e789ce00b400e8c390a5614fc33d854d07460e6446b8f4d109e1dcc4228a8a8a9b230c49a892d0736161442787731ea210ec5f744e7803a00b4701847f076a00740168b6115f22bf44e4841d0a9a1ffc69485830b12203c29586810796139c2728335008a38e22a6cd730cc22f6a060c5630b1d007600e806799f2279a00ec06708fe31d41da8565005a054c629837b07460e6433989d71356224c46f81b5123e07ec79d8ce70f721efc52587ab151215340268ded06ce0f040c382bd057e0b0409a87490e9a1db4388873d0112128400e82ff0181314e33988f49793163479e42038406100405f85b2929b2be457e883f1c1a253250acaf915fa272441249a19a220ce247acaf91e820cf419b831d1e55216e1d1810b0856258419e46c989261244364447f805a01844a1894f1792216c491847f0382250461c84f10a5634a42c4895090b7018433d894e89ef03fc25c813d02fa01d4445447f87320c6457c847f184603fc41441c1918a07041d1842b092b097412f8828859307ec102c38b07f9070646283a30856345a016c1c1005a0b2449b8113130a23ec0308953040a12547a2896d123213dc36f869d0d42198432f885a89ef0ed466f87b914962e544d04495805a3ce2164c061005a254c4c288fb076a08141648aa513ee2e543d2872712320bec1278b9113e90b2601684f6838300b462e4121909e02363b982c8805b00b40e0808d040a048424a892702261bf434e86a10cc2216e30b8787919a0ce224ac08d163d0b2627d832682430234090802c83831024046c0610f0e239c1da802d142a081442d88f9011a23947a281b51e7622fc421866d0591023647383b50dca023445f81798e661252046c8e706560ed4372810d1b6215fc74981b51572329442887c30f521ec45de8d3d06d207a4091818302f20704017808c90b70ed437284b10d022bdc6e788bf11ca125462987b88f0f324450a802d040a018447a885b036a25047578cf30dca1e1c62c8ca51e76214446087c319bd33ce0da86e5108619b4164858510a21f0c67947878dca09bc5ca86bd149616243dc87869d5f25444918f3b1d5e231242dc6e51e8a248c1da885b1e8a1a9c1cd8f029e8b044c6c548f599223d141da86e50cf223d433c83b51eb933961b98ce506ed3a4e1cd86fd1d253d160308a269923285401682051922373e34084b11d92044c34e8dcf099e1acc19e8a69066e00e4765c31b08353246016820515ee285437280611922248c1da885b9ebe1ee442d8f32992300b41028af7142a1a0425886e500c2289c1da86791d96314c3dc84951921314e1da8c529d970ed43728b95149623d63dc88f49503172c1924a278cf22552192c325150128565138383005a081450a8ecb12793cee3728f3a9d97044c6bace5d1e12133250acf45076a3b2c372867113da22342c484fd159a2144427884b0f861ea43b9883706862e5450a84d71e3e1a4c135815b0526)) (q (ReplayFast.packedGroup 6 0x3863408399036a0ebc1bd83fd0f7a1e143aa8bdb0d02333c1cc83a3117e038417d8d230d66017c3fa869c85332d84001804f10b504de70a8f2c80c70c5c19c825f04ba3cac3ee814709722f5407182ed1c95013e1d183991a362c5c509803b8ad603c4100850b0dca04da001cc5710b6080428586e516c2000c01d83a7076a0ebc0da8e0b03060a64078856b071618a40d882fb0ed21d9c3aa804f100e059403184c085331a9c18c8e0b06e602d405fccd701ba02fa01dc2010a161b9401d80f10ad604de16481038052055a01dc2010a161b9408181b506fe0ff43dc87bd0f821eac5448755101a0f045668cdd00760cfc66b80e502be35f41b4403b84021b94285837f07fa1f044068cdd0f7a1d5466d87b915121b1456683c10d921eac52580b5009a3a341b3836905be0b0401d8125031605943b087630e7a00a4048805b026e1f8201dc2010dca0dfc1fe87b90f5602d41b38a4b1d1a08cc54486c505be0da428587c1101a33743de875519b62b341e086c901ea03a40c584bf0ebe1d842d9803b0e2a1cf4251813791da266c6d7898e816b32ac05a41038a161b9435383191b16039414c8c8d020604dc04882c682072be419a803517b61a0446b8103101d0b1e10086a70dca0bec20080c102ad0a666c586a7016a1a0c5ed80e50d4e080428586e5026e0bec20087bd0eaa057c09183190d062f8c1ae8203806a08dc13041578f822034100850b0dca208c22740d58d9226ba01dc2010dca142c17d84010f8220343de87850eaa00ec34880d500b23a1c14c8e47024604b4132826f0c0e266c4c78b97134d04de45f86fd1d3103562858a8b040203d437282fb08021ee43de87c114962a243c2880d0d92055c66e89af08e211e433b8d00816b3954462400398ae2d8400183a7076a0ebc0da83190d4e0dcc70580b501ba241c05fc68317c6028c01a8239199902d666b890681230804226830100a71d5473140239196040c08a841480070074560885b16c2315c001856312ce163a001c2010a161b940018023005202d4174820280531ef43e08755101a1e4c0b240238dca142c10080910d22039466b80b911c6016418084010f7a1f043c2880d1c8e241c48686068007218401481b50dca080405f84010a1629542c4858d0922000c02988051022201c5258a890e5a28c4362816502be130416d8023082e1c943a580d5060621cc48340d582460cfc341831719ae2f8c09b835d006a035411b86770ff9014e01481b50dca080405f8cb10802142c52a858d0922014c14782f9058e070217cc0b915f22f8c01a8d1880a7142c10086e50b6600a400181b5017e100452a858d09220d2402988e7058f0c0c16d82d90d8a29cc74640538dca080405f850b14aa163424886e50402100417c873d0ec232c42c3850b120e2f0c092818b058e014c0b2875114961eac5448cc88693259c5f18cd7062e1a0c6548013046e08f4543835d0cde1bf426f869c800706d43728201017e32c42858a550b1a161c24880e501ea03a405c8349100a292c3d58a8900061b121a4c50b04021b942d980e519ae03a407a81b5017e2954163c8e3121a1b941008401120e32c42c6858709220be443d873d0ec2062c3e585890b1a124437283491b861e843d287a30eea1d144258801187a127c21e85dd0bee246a05fc50b14aa16342c384910f721ef43e08a4b0f562a243aa880d0d8a336c22780e501e203d4074800301732be419e833704be0c743eb400399ae241c74682df0692000c23c82c68053080428586e5017228444118861005202fc05b8c0e85d3349c0b240298172284418c86a706c62a8419b802915f20cd401a87d701ba0ba470540298402142c3728029100a20444038a4b15121cb45188165121a13040118a588053080428586e5199616cc2278a5b11c6142c17c871b0e7a1fa43d9838f123610c4252847119a2121424487eb0fe200a45258348954302e418c86a70d06335c5f180a3006a2a8457c8ccd01b603745f38d4306ed2a8666b8be3006a1b9457b880510222a243e186c914b61b1455082db06052bde66b8be3006a2844100850b0dca332c2278a5b11c62a86341836305f21cf43d9838f034a047c00980db108a3d4a227c50b0b6633743dc87bb0f7a2a245188755089d284618c8a10807700f401d803f1ce92a2e10088238dca163452a40b98632080428586e508021ee43dd87bd0f822a245188755101a2f242d98a8b017228440b2460785460a6413782671b6a208c33b86069517142c2d98cdd063228442274a598d920d22227c50b19b61b240b284c119a2105c2274a1181ca0cda1a4c907135e238a0abc26b0532055c1a449cb862e362c06e8f1a8c530e2c2018a590361113e227862892cf1a944ce41938632064c795833a86d7259c3c742dd937e26ac37286c70b0616244f88efb14221e3c48f89670ac206d40c1837f06d61b1416082dd139528462c489f113561b9433186c5187a188c5088a028c5312943f287e30eda18a43954a1585f6267a508c60d18fd2726339889292ef38bc49140638046018a4b3c5771b7925966788f02929b211445c487197aa047a42dc01d080d210e35381b487070e8c3e383828f7f097412f8830845b29ec116474d803a19cc45d473585f62272399c3a31a0e0e8c57c8cd48053014c01440638a1613042d981650172) (ReplayFast.packedGroup 6 0x1a9c1cc831906e6350c1ab4a119cee191a465c8cb1c1502fe35c83ef074e0ebc05f49cb874e0ed44a08e0b06321a9c1cc838f1b160dcc01a80dd16010b0e0068bec84eb148c4ea41f784ea3a32042c399063207dc04282c301ca0cec12489a885871a9c0d7818305860dda4e4c39b118126463728990921b1a8c48648ed8a3623b24d7c5011e1d21863468860934f1a245be48238d1a208a0f7cccb03dd264627f8db892f3078c7a149678d123b1a09bce35026d24ae3538c728bcb1a2c2f2490d8dda3ae2476c68b1b89232e1cc89ca89cf0e6c27346bd877e1af223fc51d08fd21ee1c38ac690e70e5c5ed486d800e3bfa2cdc6890b3521860038d9490b70e245ac48598d1e36321b1c70306c51536753854c90870ebc79d4109800e0422419c5f714d50d7e346835e90470c8476b48118cc23bb2403c3811d55200637d8e82828b0c8c0a2415b8082056a028c31f00a11ffe29a8b388feb01cc62347e18dce3c7a3b5c6a70ed51f763448ed08f671c2c58a4793843a2caa3b4c0451cad1056085841485d31a3c17447638af219223b0c6871e2d1d7e33e8d5c8e9b19f4436473d8d122bba38ec39f15f11c4e74d88328e1f0c5c5c946c9873224120cfc97f063e1a9c1cc8e0b19ae0dcc57e8ec3071e043c11c8481033e029450c46b3808a0524055464783e603c40af44078d1e2e82014c40700521ae425e86ff0cee191c4fe8e6f0c32367c45b8d2112aa39ec4f68447025a0c0c4dd8db70ff61ea41a2464780521bfc6b184068607186429c84a91c0a0c0a303c3a31d3d17fe2b880148b6718747154407880e32122c2c15300ed11ae34189d4880f00a42038539097a20cc23544078cf6101c0a980290dfe12f42c2892d0b1e06d41d785b306fe24422d9c4bd0dfe054c2c781b5137616cc2ff88cf1d3e1a9431445ff8dfe24440a9858f036a17fc30389488c5300540068ece8bff07cc17d8a511d5617fa303c6ff0d060c5c66b8be31806080e1018ca28b671bfc1d188cf122207cc07882fb04a60fe43dc87bd14961e142d989491d562e542ffc9b712f226f22d9c68318de0c5c2f8869d053613c46494585805212f45b081530dfe12f42c781b50b0a0dfc1bd8c8712ce3a7a2c2c4bd0dfe054c2c781b5075e19dc2d98cf50b0916ce1d188db123607cc5db82fb174d163e35383990632127c35b8571002a003400b8261023e0cea2c6c3a712821a9c70586b70aaa326a244c49f1ed1101e33d8407005214f4552848909eb19dc4fe4489805212241da84f5137615a6437891089eb00a433b85fd0a7a1bfc49c8bb31806196c4f684f5087616141cc81b50ad2246a2c2c6b70ae21e722b4c2fb04de29445ee81e91af23472244c6ff0912375a25fc37d10861bfc1bd83891d51127e2be85fe88d712a429c861708ca191c23544898d062eca03bc539106601da242cde7126911e66f3895488e31ef43aa8785192d09d61b38233846609d2158c05f0541063630d8b1d089e09f41584145828a0634071444f8c362c746fe80aa889b16443c744179aca364a20ac0fd1ead0d8e76a8a788607186c56c42f989ea0c9a16ec0ab05e21962102c7090c1631ba0abc4f50876136c6af85de822b3cac48040e1917e097c3ff40d58d1a2faa048c53d13a900ee471825d04be1f5a014c0031d75008e46c8c9d0409000e25e8b6106c6008c01480d50006092401d833c809f0494389403b804600a4339804f0076008c048890111be2be44c8403b8ce600a41b180230076247a048c02900460d8c04880d5874619cc48f803b1a3502460018363004600a4124833d01ca03842b4856b0ac61b9428580910402272406a87b90f7a1eac54487551bde19cc16e88de81ab1b9406a40e18dca142c048815701ab296c63582d1162d00a601186b907de1d32011c0030492008c0148335067a198418e831b01aa04545ed87d881ab0fbc35c801d06c60c0c0da802301aa0384001824900520cd43308bdb117d00a61b18303036a008c1f786b9003a035407084bd0051035644d873311323cec45980c18d022f6a011c303036a0fbc35c801d097a1054070802300530e8c114802880470c0c20a8417036a0384285820106c6000c12486e5066a0cf433086670cda0c7418d80e51a2e008c5e18c8d01aa048c17c8115083a203c2778583018216ba17cc2010dca142c06a8ccb01ca024400183ef0d72007425e8229023e24ac00d856310e60be466387a6882f142c1b1800304921b941f786b9003a12f45f18d1306f6039452d809102ae158c49581bd045110561f786b9003a105400143038606000a1b1c3630005105638e88b6871f0c647004363875e0d260da83038632092470042f98a161b94048829702ae31aa001c6b907de12f400140f5807a39f206ac2010a161b94402881114962a243e1872d18d603d4372830101a903d607a858485d312e40a384e885b7017c30282a2817f06d418b86a70732382c05f8372858f2be4713870e8007000c75d429989b632240b04103974a1002001cb6110b6007400183a3073208a414c81b5005203862b580f1075e080428586e502062f4a014c3a310b2232c4688ccf073206d41d7837b0402142c37283fd0f721f0452587ab151220341e08f4d0d8a337407088c5009a3a34092836706d20b7c11982c103161d7c3b087630e2a1cf43f080f50051))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19942bd40a382a60fd405185430241168e01489e082432a9401489df13c227942c4812119490fd601489b4814700a447b89e300be24541bf838903e6028c46a438985f6356c4cf40a38c0e1a9423e405387ea12f402980a30dfa15342d188f1125a26ec4dc88cf04aa1b941c445a387ea014c05186fd097a153464e87350b461b9447d893713ea2364779805f04aa1afe0778a608b470fd402980a30dfa12f42a68c9d0b462e6c37e84bd0a9a1a9c35f86b717520e2460446bf80be0dec1fe8ba90f7a22cc3c288db142a27222d1c6a70b461adc2b987da87130e2445945a386f61dac36440a382a61bfc2978579093e360425a84b3090637a40068017108d014e1fa84bd0d4e054c35c83ef07320c646ac87350146168c37e854d0d6e32742b98763002a003465c80171dce267437287d500be04b417d80528b472554473894912a6180c02f82010dca02d4483838b084d028e3418be319ae028c65182371e4d0fd61fa858d8052139e560893287eb054c1fa802911ee277c4a789b51bce279427385431549139e0a986ff0b1d0fd618c83990d062f8c101c20319ad02fe01683af017e06d21f9c0ef10f507f66cf894e817f0ed40fe80bf12ee1bf46cf8a2687e3360432f86190d3102fe05f89ca83fb07f41f88029091226d21f8c1fd114e0fd436f86e507e20fcc55780291266278c47b89e104aa180c02f849f054623543c180ef0f350fd60fe88a7076a0e9c1fa84898dfa2aba1fac36115820dec491831f0dfa25944c9848907950d8656088af120907f61da81530d720fbc1b0885b0dbe1b9401481fd136a25244dc8ea70d0614bc2bc86991a6e192c2598b570b7e026c2d141fd86c2216c36f858d07ea1b941da83a70d8207f447184e700be245c460850301de2ea453041fd86c2216c37286df0b1a1b041fa86bf076a09645b08ea7129a017c550850314c203bc462831f03f9253647d88d18a5e15e47508d3683fb1a0c02f8aa10a06253453080ef11b6234446c81fd0f0e2372550c67913d91b0601483b51246239449c892f10ca24d449989370d060c7c0fe8787127516361da80bf073216321b0c3b5074e0dec360815306c22a842738f609543054c4828361870e0e2c491836111851b061da80bf0d81216e453885b151b241453dc67912350d86341836090b7229c1da885b14e7255433c892290b7229c1d381530d0629cc478892d05f62ea41b0885b119d29ce34188a7074e054c1b08a73115f22bc100876a94e719e412c88fd11b60bec42d476b91ca24e4301805f084d0d8618f86a707361dac1b980df1a860d82457c8e5127224dc301805f0dfe109c24f81f31185229e1da80bf07321b0637e858c8d6713bc53d8560894f00b452d83fd13f207cc46f85190af5051e5348f1a81930a3c07982810c1e051c35981150191109e12988a683fb0edc1dc83a70876140c02f86030d821d443c087d308a6115421384a7060207f465644a78e561f8c25346c1874e10ec5c188151772176413286c1115e0d8239ac73513721cd427f89b693ab1a045464103825a07cc081494d99b632247b948b383e603bc57883fc8d2b144c02f87550ef237e434a845280a7014c0b148a785f62f82451ce9d1c39215646288cf11b2017c25f480b8b62202c22a482f926a248c49b87bf876a04b46b547878a5e2b6a0a5c51d0d02052a39ac5130a0627aa399c33d066a0c6c67144bf876a04b44c84065820230a2016c02d00ca2db2196c039083500160028c1e80cb1ccc1f786b900ca118400e87bf065a16cc47e432d8f7e019435c83ef08c20cb455289fc865b00b403287330e6a1efc35c83ef003a1bfc6d089551cf612fc2308b950f42287c5d4879d065a03940bc45b38af216cc3c389d48f7f00b403287330cf21cd61f786b908c224e400e86ff0af21cd42d98a2b0f0f197c69b47358d720fbc23087351e651dfe1bd89928e6b0fbc35c801d0dfe36844728923076a21bc48247338e6600a469d4733805a29cc49944618a7a0072032c277005b29cc35c83ef00ca00b44f381130e6900b603286b907de00b4230801c812339ac04844618a6e044c3168b530cc2197c3c3402d94e6019401686b907de00742308e6f11ed118635c83ef129e00741da80910cfe27944f1886f122901960168a73116222ec032889b1872019444d852f0a3a22d445987331132118442188a288c30e3c6c581070f7d0196032894c864b04642bf83a3099a19b419b406591420ed445b886f113900b653986b907de00b4192846113ce24046c1853100c9118619286b907de1dfc29b8d8308d611823bfc6830d72024462f4325805a22ec717889a805b29cc192802d13ce044c35c83ef0e6b00742988d74805b0c9414786b907de1a0c048802c864b29cc45888bb064a2532384c11b020e20c2192c46b116a1b9434188a710aa0c5c35c83ef1cf21bf45e5838311561a7455785f1113222dc27888b303f6162421d8a6712be3934312862b0fa6201402e81ef03960c9419b87351c450c9618b811b020e130c651883104820bb419283e888d714bc235462d8e12258a16fc5d90d76135a0fbca4b0f562a2474683670d8a0b7c30f81f70c5a1dfc4174a8b97e6337a539c029196503d61cc836281b3073c06c80f481e71a3407949b393661a3c19a833715f23b0c0a380351999296612285cc9433) (ReplayFast.packedGroup 6 0x26ac016837f094e1ee43de8a890ef21b1c2c380d6824b013c060806300aa000c011802d02a60fbc0a38125123d051e07a84bd11be313c08c822d0325049601180c100c6013c07a8959076a01544fc86e50592397418c86a700460304031804f01ea25641da828f005a26fc02a89f90a26080453c8d850f1e193c0cd8115067603942f040c18006008c4df802d1202017c02a89f90dca080435c89ff0c06247c21380c106fe0e2c1d381b511be382c0f0836a80c7008c1d188df123e0e640da897306f600b44df805513f2144c37282010006275c44989ab0d720fbc4ff804f0592014c3dc87bd0f8224043aa8779101a378c03180d712b1018e347806301ca046c083815f1056048c59a40d795121b9436286c71496144c0fb8e8d009a17d471685d70c4a09c409282c680ab000c6f8804e80a7017c3644003804627fc5ba8055004626fc01689f10a06014c4fc800313ce035c1cc83a3036a210c46f40d7805a03d44ac83b509ed01e655b8bfa80a7015401189bf005a27c428189d7112626ac0a98053036a0ebc027836306f60e8c48f88df03e601e44ac812d18162fec17b82ff0f461e9c3d7875906ce0da40b1815f057e061406b8d3e80f315e444a831700f238ec19c84d104be10d203cc31706c6046c0838333105629d413c865d048e01e432682cd1b960aba07ac317028d02fe33b89e680ab008c4ff89bf005a240402f860300aa27e410086e5017e24f448f8387084d02fe016802300aa27e410089bf1202017c4ff80bf036a0ebc364891e817f008c480805513f200b410089bf009e1b940a9854713fe180c02f80bf123e030617d825317ad02fe18c86a7004600b44f8889502a60e9c1da83b9076e382c4ac80df017e1a346c38f271ae902fe3538023120200b41008a7f0b121b9425e89bf00be140c44989ab140608fc21d8a670cbe1a5440586251012128c0f788df189e362202ac023137e00b448089ff00aa06d41d7836316ea0dec02f83a3123e237c0f9838880ab008c4ff8b7500a7008c07a404f996a008e35c80530182008c13a847e8047008c0608053051e02fc0168381081606d471784010e6a0fc4215837d05be06941fb820114b61ee43de8a4b0f562a247a7875510d20da45d783c10d8e01542a58a3d03ee0134138804e885724d449b8d0f1245102e39a84bd0dfa367c2a6840b05bf29cc05a812d09ee0b7c46c440b9186102c41743f192921cd44db84f713710e0606080530a5e1bfc1f841c18cfe184c34c40238182014c35c838108fe00b402980c107021cd405f8c390dfa367c5ed88450cb611c40da8023136e26e4372842a8047008c37289eb13ea254c4fb812d0bea10ec5fd87a50f4e1d143b985d90d761372011c023085a343c42181c0885b271c4cd888513da25444f789170bea0dfc52d87b90f7a292c3d58a890ef23a3402683671c5a1b1c3628271024a0b042c385d7058f21242168450804727ac4a9891912261ee401183a3058d11c61cc8d8b098e1ada215cd0f12910e0629785b2818303042c642df83e603bc55440c180a60b7c060838087eb0e8c713842b15f220fa1c0c053005a054c2a18c3885bf014c05f802d0dfe300c6b183f50052277c4f189e50a0617d421d82df036a07f40968bfb148a244c3d287a70cb61ee43a287730c0e176426c88d50d762f4a16fc6a707320e3c35b85ff1c19014e16f80530052122447b4361805223da16fc0530dfa2abc25f8381017e00b41fa8c5d04021b941b081b509ce19ec16f436187ea3174372847106f60d823b5c67713c111c635386fd08e112fe37e8053155e0e0405f802d07ea12fc0da83f500be00a44f189e104022454364c37f071112fe37e86a7073211c635b802900be278c4f0854d122a30b4100838b071111ae33b89328703014c13ac68104e9068e4f588d91232254c17d88068147093c5304053817e00b402981b5014628ec051802900a6068c47c88f71572234447d8dc71949068e05181a307021006372840087030e041008401926e0fde33c89f487030b7c5de87b9151219e44f68ca513e90b7e482837f0ed5068e02f86fd014600a4029838109ce14bc2bc8787016a140c16f81e907ee17242e1849d0b06068c33c89fd0bfa10ec5848454834724e479989050c0610ec0d1899e85bf00a42738787016a140c02f86fd080219e44fe85fd087611ac07281650ea22e0c40a82de88d714bc0bc879c880315e41f789390efe264c1c48f3107490e0602f86fd01462d842978579016a140c1c081e90b86160c36388510f86337c54643818af21bf43648bbd0efe0ff205ac9ed0cf224d2051c0a3016a23c44db838113721b9468788431292233c18b83a317e90e0654a846b0242252440388ce816b028c43d80b511f223ec10086e5194a32f442840b580be02d464e84010dca27d446c83810712246205ac6fd034a0e8c08c8a9b19ae1a9405a8ee5097e3b9a200c05f0e6a3274200847110aa0e044218d97025a254a238c8d70702216a200cc9d0dfa1a0c63785f108020bec48c88c11086245a200c471080121ee05185a508d604843c3894d00be1e6c0f9838110b621ec6f38f25181521ee4aa8389120d216e4f68389122d1e6e46b88c51bce2372364c52f0f7a1d540b280e5170e05e4360c00d086915ee47c88bf11ce32c409687b914960132090c52f0c0e)) (q (ReplayFast.packedGroup 6 0xd8625e8b608667160c37686d685bf1adc2a98214858732bc2bb82148577091416541db8ce6076a10ac4830575076e1d381db042a048c18b805118ee1a2455884f90dda0b1c16186d711be160c16f4215862e0852175c0130482080e33785570975076e1d384bd0406076c330867d12b20ea437681b5073224ac1b183cb1da5076e0ed82eb193a014455884f9074e1bb459486d70b06136439787fb01e21ea446288df11ba36ac45f830384de0d1a175c3a31da615dc33b879c83b70e9c0288ab109f21bbc36b82cd0b06076c16fc1f301e21cba0edc8c5075206d41cc81da859b0e8c6ed4203825a375a04fc09f07520e9c101895100a22ac4163867313e10b1e34486ed0daa18ec6374203813e080c1d3805115621a1c1634203874e0ea4339820285870e8c3768ed30aa60aee00a82c284eb2c3415d420380a22ac434382751dd21a1c375820284eb0144558868712b21bcc36b85971935027e1d3809f04e90b1e37686d70b2e1f6a13ac93512d60e6418c8ed318da3b9a04fc3a704ea1a8c343809f0dda0dbc36b409f96b60e9c18c8687097a1bb41cc86d71da6165c756809f0b010aee34386ed1e461b5a13ac6a30dde288c49a896b07323b4c2b88ee6848f182c624423f825a1cba054c523015108b637a8c0284072a0c36b84e3156907de2ad8ab283df0bac36a41e193e236ac47c41db8e061a9c35b849f11a5068e4ce837f1931064e3388002828f003c0038830810b000c67c80518ce6000a016c3170935000e01189ff0046064c72e802316ea064c0428023000600b40288959076a068c4fc86e501c227c428d8d2b0d6e193c6c2878f123e12f443a84cd01ca0804562810711be0e2c16487b91496051c501886f120204543dd87670f722a2436385e10b06169c41c81830361068e042802306c5051e4f88875146902160118b750046064c72e802300a225641cc81b506f60ed40168193097a2254001808513f21b943df8a5b13e221d43dc851b099a228c52587ab15120ccc198804d1d1a0d9c363812304ca0aec2c182470cba13a2042c02d00460e8c46f81f3073206d448f837b00a225640c988950006054c1f7852d010a1b7c6ba84a9159e041c08d85bf028e2d5c0ed80c7105627c47c48c0b05f62402042c003032614b4011805112b20e640da83a311be0dec1da802d097a225465887b914961eac544804d1d1a2fec1b386c7024609944f888750576160c54888a3171213a4199849880a3008c48f802313fe2dd401189ff010a237c0d181e113f2064c25e8c4f000600b435c8051036a0dfc54c89f10a362b12028c1190d4e01443c784b302f223bc28d85a083c3008c1d18b74837b060c2c188388347008c0c984bd010a313c46f83630006064c29680231aea1c0c0de8ace810b008c4ff81a316ea008c48f802313f21b9401681f3034a064c001838b010a078407a890105f6094c20187bb1026397407a890114f222543c7863d0966228c2658d090846280c2fb85ce83c3008c4fc86e5032612f4016897307320ff40da87b915322a244f888750d1e1b1c2c182e909d205240e8c19d10721e3a042c38b0dca00b40f981930046275c4d58003089213c428d89f10b12210c0da839901ea240417d825308061ee43dd87c115121d9c57f880d010a16c46f18487094a1f943b682d30c3e1b0a0d1c02d03e6069401189ff0326000c0a983ef0af214b46ba870309520d8c5678b570b7e051c3c781db013a12cc48f8b75005a054c650837b0326008c44a80030d720fbc19989730732228c0c683e9104624041ab8a0305f6094c13285f7191e0fe20c9c0231969051e35a8703089a16fa03cc38b123d013e4768a02807709e44154023804600ec3408d8f000500ee01d802d009e01e41da80b501c313fc27b40798076051c539404f809e01e4070865b0dfa04963b186b681c339e4001403b8006013c03c81250a66051c0168023051e2be453483251a92198419a8f3f092a00ec4b080e107161efa03cc147005200b40a9894f13be0ed409681930b46381c03c41938052000c011861d009e14e437f86990cb61adc2b8847c828f000c73280238006008c02ac5331331008e0018055005a0d84011804f0b46163437281470052277c4a783b51eee24c20a3c1530d062f8c18b8202824b14e42bc8d590cca1a9406bce9d1dc2132a060c6690b96228a031c683062e328c05282ed19422a0a027c003009e015629386810c2e1a7a027c04f06f600b40318055105e0fdc55087bf144d01560148003005a01541bd8399036a030454c8ae113bd030602780290006015457089e080ab013c1bd802d00c6015441780d7018223e43df88e6818300b41bd80c1036a2a6455040c18dca08041bd839b01821efc48383f31189035e02783f680ab000c02a804f06f600b41cc83a3036a250406b86e5153215ec48b8951151627bc64a86111b31035e0d188fa8183245c1f988d680c7000c02a85330d06309430b800280ab163402785a3005a0dec1cc81b5153200a44ef404f800614e437f81d1004618746908699088e197c0278579153a01540de8d1e80ab000c016815307de12a43fa8b56809f14e437f81d10c3a348422383028047000c2c2802c8007008c5b6802313fe008c48f8125036a008c0608063009e03d44ac83b5000612c4147805513f21b944df89d71126) (ReplayFast.packedGroup 6 0x39740cc407d8dda07cc03c89e712b226ac44986a30d720fbc4fc836300fa15e4205878f13e212cc2c98561030606bc0da839906e224f459486d901de280c31f87f30b7e14b44df41af83e60e2c40383a9068a1e8452587670eea1ee41b283fd057e0b3c37481af10a603b46d941a3855a2682062c079018a1a8c37581a31b5606465cd88e4818b0314480807913ce06445b641c18a8e34da0c8c3a301e9031603c86a303221bac0d18a8d00f21a8c0c886eb03461ae40e080c514e507061bd83871d7a24ca062c0790d46064437581a3038e3a9c0da81c117360ea410382010b4a1a8c375857f03b63a9c35c839707de18645ce87351bca12cc0628aa1025a2fec6058aab0f4e0bcc07287591696058c21a804b0409081e37586b9072e1a8c1f7838907ed070603c86a30dd6068c2bf8ea707521ae41cb83ef11ca070449b820103b624d409684ff17f6302c3d382f30eb2057c0b18619173a03940258de5169612cc21a80c5040b0024005803906520acc6b38d450b9a0f9c59441db8a3a12c41b78d3683831bac35c839702a614bc1f98b05038224b449a893b025a2fec281843b1855071e03c86a303221bac27381a3995e15fc1fa88f683232db403c81a5189e1a8c3768cae81bf1ae41cb86f512c503661d38e6d0daa160c3118e3e80fb279c091812d13e221d428c8b0680f3014403c807d186e01e403e8051186619cc0288079140e2ac437e80d8818b16640c840af863e0dd44d980df143101e6339807881530bdc05b409f85da0a3203fc1c7018a070a03cc07d013e01fc504807880ff027c643807c80f3027c03e8f69013e0144558807d06f601e437586b7072e12f418c81db07be01fc5a985810aa2155405783c280ff01f41bd8051156201e41cb831903b6027c37586b7097a054c054807f0b02150c2a78bd115d501fe0a984bd00fe01e4375858e81530f741ef83190dd61adc05485810aaa33fc057c2bb06ed02a637583e0813f01e40288ab100fa0dec37586b70aee027c03c8051156201f41bd86eb0d6e15dc0d1807900a22ac403e837b0dd61adc2bb83970fb60c6410a407980fa01e403e837b05bd027e1c3899c80ff0144439807d16d601f403f85e3036901fe49e807f07ba232a03fc07d00f210b449e407d80a23034054820502a612f47b6807d0de608b455a407d9eda109c102833f01523db416181f3013e1bcc6cf8d6d1c1e01f475d807f07f21ef433d8755125a2edc472407f8ad635b4078807f146219ec2608207125901fe6b6807f0cf624b203fc753102e15ac6b684d501e207cc5db88f311fe23f45e08eb5015d01f60548f6d0de635b470782051b3e0fbc16181a502a608a4028839701e207cc04f84bd156a31bc18b82471c6a048c27184df0c8e1d4c3aa87670f7a0fe417983610ad606cc03f8ab11ace166c36985cd0c86002c03e80d286c329c447d42059eda211410242c78dd6182c55386310ec217943358214845b0fc42a142058152081470482c3045a27bc2288956845b3db40548e090586375c348809f08a2078448b886f13d908161028f6d0de635b405482c3013e08b44de8949137615a4478422d845a23fc4fe843113ed08b60f9809f0cee255447e891b00be17f413782fb079502be6ec80af0fe108166d58f6c81533db40288397015213e42868e49045a26da054c36101523db41028f6d01521bd41168051072e0b0c0d284bd02a6367c1238ab1058e0f94650814d08cf29246894247862e2a0c1ae83e30516004c0058237023e344a054cf6d05860fbc12386f500a22ac420583971c9216940548dd708a3027c22840a982a602a404f895113de26dc5db8a9f1729113634486b70f1e12dc2cb85610dae0dc454280130646173467f41998d0e1adc3c78761096e165c31a85610dae0dc4542819907cd102e58685950d0e374c1788dd507c211341f3840b03c61114277866d096e08521f0c595161a13541f08deb0ae212dc2b083710d6d11460968a108713127c1c48de50416164c2288df687831a1c586859507820764228cdd305e20f9a1c4c57d093e37942c9838887831a1c2ca838994c6374a161c2c306c10b3625b85970d650b0e16682c3169a237c375809f193a2d3446f83c10d1236ac63788bf07e2236c467805f0712333c48643c18e92231464e80511562027c25e83971b5622fc2288399199e231c17d8a51181623741e088d688a336ac45f86b711b61604460854f10de1b4c31888dc858719cc21686ed062e1a240288ab1058510b60288ab1013e10b2226c1d907cd10b61d186ed05be39547698dab0aee32e4006879d002a005c4ce886f100610746df42cd80a21bbc1668b4480e701cc233442b8b321b5a213c60b1b59102e37c84a90b2a1482200c6f3154e182c31885e90bce138443142478dea1c4c73386190c62091c7348b2d1b222884331827f162637441f343f38dea13221f8c6171b590f2e52083f880c7018c14543c18de62a9c30586311c7a17b21dbc3dd06b102a634886f31b56078447d8713015105961db89fa81b33c04657409f813e014460640af81e21cb40b280f103e61cb43b78647036206cc05780d8876f15c4730409f8cf6027a05bc0b705f61cc21c0c6d7161a3c8a1b7c61d11110dae4b683a912a501e603c88de86c70d8c4fc42df8dda3bbc53c41db8dd60b7a04fc09f03b6))) (q (q (ReplayFast.packedGroup 6 0x3684515865f0d42185c017810102222a9c22684cb08a211c440144518e1628ac32f8537155e0e5c35086171b4200bc22684cb020204442288679103611c62b9801688a323f44dd89ed172a10b46c089f4889b044421a402f9c6e133c004802e885b1624046c08d0f4d07f638086571ac630d40fe89b513ca0cfc6d58bff18720c3c30c8e6f13d21a042788e1b13c2277c2c4843b085a0e54226862314de1b2a226ce430cb2104427684ae88633304365442d881a104c78c82f11c85102e351879087c3059c06d8d3886f319f45ce437588663b7a1b7c66901ad0b3e2418017001a005420d841f09950aee3388a0683e301e403e89e913e62abc503414d874215fc54d86650d4a1b042684091874233d454d40778cda312c1ae406d8dfa053430c806d0d022f2a036c14d00ee22946cf806c80ef053430c86a11b5a1182036c98312861f3c0968077124e01b44bd814d0c321a84278852f1b56358c4c2898d1312162421d84dd0ff61cb43d4804d12ba3a9c46480ef185d01de036897b029a186435084f100ee02445228c6f1ac622941cb898712862624096843b0cee2604297898508161fec3d4804d19d901b60a686190d4201dc5a98ae50a66261445289811582249c522806d18de19842c48943066e0aec622414d86f20b2c4c488eb12f605344c383e101222ad434e88a512861a041b7414d930e0dd44c3814d0a5e07c20a6c2cb12f60b3c34b8b2111d6262404888a51306379c4a180771a260fac18b8987130a0534114895f06b20a2c2c1858905de1b644c6414d8122078c524814c87d70c5c64143df8b16061426e8a6d0e7d0f2e2fe8bb918760a7a167c2cb13120b3c4754379859626244758617059d0dd655781f0859f2b7c37e8b1f124e31bc4a18091114a0dd44bd8de71306148c4c2837913020b3c2188986859f232466c8eb1059d0dd637e8b1f124e31bc4a1826f0122229456f85330a72149c4c08985130633dc1ba8ba311910dd60968c2707950ac62fe82b085771fec39683cb19b101de37e807712f6185c350898700ee25ec29981f080ef261c0f882bb0dfa01dc28e8ab480ef0f844c182bb0dfa367c4758da1114a1a0c03b898501ca31bc18b81190c16328c464898904ca1d6c2b28bb8857701dc4c280e50dfa250c33c89270122229428982bb130619dc096898102322324617875117060dd447586190d36358c1cb83eb13110dd604888a512861bf46f38989059719fc5e642bb8cf2249c04884490dfa06640f84077930e01dc04883e080ef1f3c297807683e319dc4c040779ce201da017c02f057502460f8898102260d94048801c81bb1aac18c8239199a03741ba83df0595109e18c833515fa35cc00183970d560ddc672855d1c9d105e34584b10cde0c6c451440b8b121372201cb5d00050ede34483b687eb07ec1c5840287e715cc78843e78d120d6460c8c5a87c319e44934063862e1a0c0318ca2879703c46174389800627a403c88bc86f314dc28e88a506df379c4c143658a6e1d321b1ccc51d790d863428eb685bf1a9c35b407791d622943c3862d0d061a0403b89891d2e250a167ccf70d6d098e00480130272098c07f817682b7136426b813102b50b0e017841685772a8c0be42b387522e52139c3171c6a3332138c317177d091636e86410dad08ee0eb814c845b1aa42b04229846e08ec1ac4207843e3c6400e4205887617e42ee41ef892620b431741c7802609140fb837883231a2435581ef110504a635c86f3035d03263fd84d6818b15d4739407d818a1bac06280c900fa04a40e381910d46217c0a98ab503b63ca40e941db862e1a240098a87046e090468984c31acd074e18b86891e4e344c13080091d8a2a1a0e3c0c51b3e01f2094c0c5155e032603c80c500fa23dc19f86eb03f9031603e80c512020324376807913ce0fbc09486a30d123b6451983a50dae2ca43c784b30ab61f7452c8882825301e44f38153062e1a8c344889514ea3c9c19c825f1c7619bc09481c70a8e397422c80d90b99071e35183170d12225453a8f271c763a02094c5791aea1344296843481b30a0477a40c98dda031403e890100f2279c3518ed9019228cc59480d881931a8c44a859b013a0c5c06480d99cba113203ec0c500fa240445f88e30716076c06c40ed8dd61a8c35c839707320c6435b85730429036647388f9025a240437586a303e61ae41cb807911ee39e447884430a06399c47f843b038e1d443dc880502be058c07280ed01ce016c102852f11f604a447e8eb51aa20364139827107f22174179858b1c7e137431187fb0cb2074c24e81a90b5904a603c88f7120214bc47d81f30d720e5c73c88f10a0604b4375843b038e1d440af80ef11ca058c02d80e701da1a8c2f88d5108e209cc13881b510ba036409481850b161cec3d342058d720e5c73c88f111f21bac3518aeb02f217c44a68d510b4a09cc138885d0396162c2ce8b7b1c7d076e37586b900f223dc0a981ae838f04b45c1891309ba160c73641af872e2e740ccc51d154e11140a5407d9b5601f205bc12d09e22aac0af8e6d0ea2160c6b4407d818a247c5b686a300f2279c3768ed911be01f42d2895913ae0fbc0a98399033206d44f881af089213fc09681f3100e0ea417b83450f4e1d64617816301da02dc0e0c58b030a1cea0d7ce5d1e1207020ccc6ed0d46) (ReplayFast.packedGroup 6 0x1a8c1cb8079107e054c20e83c304e636ec387801900223024407880705f61f5a008c51d00210b3e1cc82de828f16942988763059d006600386a3083e108424080190782209403c883f108e051c194cd2f0f1d051e6b3833108150066003841f0842120440d8e911056359c205832906f603bc412807900fa20fc02282cf0a6613c429787d50032017c10080a381461f5a077c6eb0d4601ce7608c6e808b001c07280ef1812211a021c61b095601ca008cdc109d5003e31a83d50db1001e02185ad000e00440078427072601143ea8533193d012633c87fc808b00440078007084e1f641d6833f072601242d680450ff20e5c2838a2b028d0116008800f000e16b42138393071e000c4128045106228ac3308bf90b661ff2022c011001e001c2d68427008a203c1c987d9075a379c06e45b38cf2206a022c3930092011428e89d48b5b0044003800f0726387c1c9838f0022001c00780030de61fe2228c5d108a1027e2e8809e815f1744057423d8ba208f2165c5d114b1037616580dc882f105c06e40638ba2018a0fec1fd01b90a2614480dc86c30d8406e42c38ba20b0a0e9c5d103a5091e2e882468803100406e40d981b20372163c2c701b9169e2e8879a8183030406e424d8ba20932079c0f301b9035606a80dc8b472a0406e459b908a03722cccdf501b90d7e1af80dc8b1f208c06e458d98d203722c5cf0b01b9161e78e80dc8b0b17444b345819e5203722bdcedb01b915e643080dc8ad318dc06e4565964e03722aacaf501b9154e2f680dc8aa32fc406e454b96520372290cd6301b914366e880dc8a0f399c06e4503967e037227bcd1501b913d668480dc89c32a9406e422f845e037226fcb4301b909fe13f80dc84f709ec06e4285850a0372220c44101b9137631980dc8997172c06e428185020372264c68501b9130e34580dc897f19fc06e44bb8c1e0372253c61501b9128e34680dc893f184406e449b8c1a0372145c5d105150a362e8828c893317bc06e44958bd20372244c5eb01b9120e31880dc88ff174452344718ba21732223c5d1088d11162e884448297286c06e40478c160372021c38f0022001c0078043008e20940018896828f11241c78895075a0cfc0248011028e052c6f38886808f0e3c6d5889480870e3c44a8619008e010c561446380be209a166c68705990f063788b46875b21ac1e083ac884f0044007800708c620fa1d6c4270759118e33b888e884f21ac003870f1c690f063418392875b219c33c888e872722541c7c671111d0b9e028883e82db3c640b68b1a84330e4c16e821904122ba417342dd881e104c1898ae8813f186c187840d08260b745bf809f056d0b760ec80c708c60b72154c2c105a508ce258851f0999048629b86a081db144c02f86be81bb037449d867913f9037606e8cfa818b03140ca80331d1d037609082a913122244348847f0006281407689e500f222e434883991b160e3c213810f01b903b615489890d22000c50280ed0243122415489891b36000c5028a0308fe25c411989570dd61a8c48e8a2b117211c417d83ad13ee15e409083c111ba201c4f743ad923a0aa44c48d9b00062814501847f09121bac515847105f622e44b8837f0466255c1008c0b025227ba0ddc119029906b618c8d8b071e0f340dd81ac855327f4154867713c90c2e34386d485cf0c2c20642a9875a1c141548b46815f0c5c0cf86a71c160dcc05782e713890fae209840f07a22bca1d6c6a51db908ce1198cfa855315cc76e423d862e004c09d8a4306b508ce3488483047a27941548989000601e450288b904661d32154c701047a0c5c2418335066e00d4341869b0d3a08cc1d681a5023e036c1ae82a907d50eb62418683062e0cdc19a889111ba0eb41148c61043232da11ec31709060cd419b80350d061a445348113100608a411b823d150e12c4557866f0d9a28140018e208907120c244c4f513c9120e3488891073e26240018a050d461bac1b2874d155e11c40ed828f03a50b66524806084671a0c18b8335066e2bf401a816910062be41f541cd82760c8c77589a681770ea43e187a90f6227441fe834306ce073416c80bb05261df4119447f9406000c1cb44718d2201f445c445185e218e21e2c4d909ae049c1e2443183ea1afa216c31b04ba1d021a5c06d13150a7603a851f0d1e050c6ef8b3515da05f20fec60f1022035209ec4b9027a13aa0e5ce5d14f105ce209840d043a2ba2050c36906ce06140c38ca680af07f422689e30e1623dc33c89330596279402b80a10d3a2ecc3858b6f136a0b2c4f2852b13be10ec22889e913c21624278839f082605cc66b894f142e31ea050c70b0596279422889e916de26d4340868313be253c21d8c7b103a1dcc238822113c2141c7a840578cf224cc1cf831306162b4410681cb0142245417988f70cf224cc22889e90e162dbc4da8cb7081e253c57481e312d2015c11ac02b1be5015e13782530c0622044cb89c309e214f429589e113be10b42c4843b18f60d2c2188235103e2074097862b0f161dc414e805d00ad1146385867d1b4636a46d6852b08a211c4189830b0c8a2b441eb875e88a3083410e8ad107aa1142238c70b073e104a228ce170c6a3672144c70b0c1618c4144444d8e1614dc5578a2b1b421a8432f8617005e044c2268e891a6d113629b870b155e)) (q (ReplayFast.packedGroup 6 0xf61df826f1295001601e81cf0009127e0e48491802a005c0068018891f17e421344778aae156223ac55d0abe19ba237c89d00f2242a232c211015500be0898537005e23346894429895214b42c8844106ea1192115c4b104550f7e25682e6812f110400e40958d02148c34e40938c86275c04986fd155e14e2049c09313ae0f7c4e380970c2e26c427d8094812f024c4eb86fd012a13c43504095938e127c04a863d103a1dcc248848f09ad025629c809313ae127c4e785f50bee26c457088f28127123c248849f138e0f7c27e84d70fee1d1431e849f08ee11d42378097012a024c32443df8aa625f41ef89d708521ad2324c5f31a0110a633f8649125e1d8c3598b4687bf154c24f847708ea11bc04b809501260f7c27884930a5e26c44e184291a010f7e324892f12fa19fc34e865b07be2d1a2a9c64313ae000c1cb868b0d3a14f4297864e8a431d8c2df84a90c7e34dc32f86d2893f127c35d89db058e190c4eb42c78dd6148426486a3058e011c2c084430aa51aee35d867113ae000c4be86c18e02037235dc47708ea11bc04b80950126340232ec179099a167c3b1464786ea134a24fc6430cba25f44eb8003097e127c4ed8bc515d622b429986468cbb19744eb84bf093e2f9232ec649125e0e7c38286b30d6e19742b986b58ce6270a359c6a50cb91ac62ca86d28d3f18dc0924657815609cc26e86588aeb14ec11085c887bf15c432e40a1870a02820f5c1eb07bd076e29b81da88c717f423140c58aea0312303c52d0c0d016e289805a83230f740c8462b8a5218aa31bc52d0cad003e37d800e8b8f1c2c5b74207813a081a2d2c7050c6d15062d28540844f169411345478b4a151a2a1c5a50a8512be2d284ae8b3f16942cf459d8b4a16722d0c5a50b41074e2e381d28b8317040e945c58b8a074a2e1c5c303a516fe2df81d28b9317240e9421f843e074a111c22303a5082e10581d2841f083c0e942118422074a2c8c59103a515c62b881d28b7716ec0e942218442074a2dbc5b703a5146628c81d28a4b14940e9453b8a76074a2dcc5b903a516f62de81d2895b12b40e944a98952074a2c9c59303a516562ca81d2842f085c0e9421b8436074a2bec57d03a516d62da81d28a6314c40e9453d8a7a074a34bc70303a51a5637781d28d1b1c340e945238a46074a297c52f03a51a2e37f81d28d0b1bd40e9467f8e0e074a296c52d03a518de37686368cbb005c00a800d0f6d195e33286a50c0d122626184410911193e32388ac8a73193c4e144938a72074a246c6f301b910a6249848f091a17d42148d7a8c9f19dc4e746498cf2273a323c0791385190e33889ce8c83247c48a891106f31bcc1bc463d891e124c2ec46399cf2270231bc675163e000c621421d8df60872215c6f707a610420fec5cf04fa2ec458d414b83fa052a0e1c6a90855047626184411afd01fe03f811d038518ce09d873c8c1b044c19c45eb86461ac22aac28b06b108762d9840d043a0b9a2a8c39102e50fde70b850d06d709cc2aa4365862e2c6c3c985cf071e304c0bb40d981b2162c03a844283a73cbc4fc85eb130a000c4fd89f503a622d41b2876a83a73cbc4fc85eb130a000c5ec8ab107ee24dc48c839717b627d44fd815300f22784306839906d62ad42c08aaf03b6074a1b5cf2f13f206d42f5898500062f641fb8937072e28ac45a8631193a27ec31788fb12a60dac52880530aa118c61d18ebc8c5f0a3c03e45eb98ba1d8c2f54243873e0cd44a380350e0229241308243046e2abc54345f98bf218b610682728bd71c141fb8937073e17aa315c441027918963028b9e8c2b147c77b461389061b4a308c4bb0929183e28d84de8c1b27ec3248ed28c1711fc337442b85ce10ac05546078ec6035a050cc8b014117fe26584a3064219ba14ec29d088a377a2fcc427081a0f3c2e741fd83fa01bc1c745ef871e10422f6c13f06ad17ae35b86a51dc915462a889b88467044c119405b80b6305a2f4ca83024630fa168c29f05a20a821f5c4b1098619ba003c00707d505b6003816c8433001c10c42dd800e0b7204fc007013d081e0038206882f001c20b4375800e0dd22f3c0071c210f9e00383e6865b001c1964173800e05ca0e9c00703a5030600380c08bcb001c7c4444f800e113a2f1c00711450636003818c8bc3001c71d45d7800e3e1a2e8c007108d0d7e003835e8b9f001c78c458b800e162a2e6c0071e4d172e0038af28b67001c40045ad800e38e22aac0070aa9140e00389a48413001c10444eb800e140a255c007163912060038ccc884f001c65b441b800e106a210c0070841107e00384808787001c59743ad800e107a1c9c00711150e3e0038c6085c7001c1714331800e316a194c00716250b9e0038b8085cb001c1724273800e2c620a3c00715b90476003872281bf001c57440ab800e02aa050c385014102de29588590d39028e36f86e31d79011629b817a803b146c2724019800e004441883ef09021ae400e814705cd004600384810652001c03c883f02a6107c210841b0d22000c3fc807d04e6206c022801110521f7477880190ec615fc100811d099e13c429987d500be028a008c00700f220fc139881b008a1a4400187f90dd61a8c1cb8153083e120420e833f1bca004475380df0e9a203c64e80b684e7001c34880030ff201f4210841f1ace) (ReplayFast.packedGroup 6 0x1f9c25240b18dc213f40408835159a21443d483430d261624427877309ae175401f8671100a02c42d5844b010502c637080e1010220d433984fd0ce219d456688510f520d0c349803f0b12213c3b984d70baa0d14098812309aa3a946038563016202ec49c88fd116e278c0898a69067a2be4097c25f0ba102ee3d48c070cea19c4370893906f61ec41cf8399036a02ec1b3890b01f70b0415e85f8816313f434984d70baa10e413285f10ce615b45a680b101670dec33a83a107360e8c0da80bb124d02c624a84dd0ce223f45c588b713c61e7457c8a6902262d2c084841a810710fc3d688210c1102063708d60807f099c135826f04ca00fc37080e10b1213f426a85f10c0a0a4c1488601052a2b34428884f109a2a243d887970ee6203475284d90ce604bc33a815b09ae10e421f84950f9a188c3e287470e22020c21780bd0102159c07d871f016202cc2d840818f921e34040855e817b295405e85aa810315bc0408717035606a41b482d7058a1882041c4a1090e020c2d581f9091603ec38b42d185420b44182468b8cfe088420844e5861e139433f840c89cb19fc27244c58a5e112434584c50c963502262c52f0ec634dc2e485bf096612c426243cd8b9e06021bbc37306ee0f345bc46b5872e1ace30b8be484af095c4d642bb94021acc37e82ba8d673c045588caf15ad1ab60048013020e178c268852d08691a66238866e819f19fc067464f875230c22dbc207015515a613f8b6689cf0c5c1408e150b150d9607f813b06c903f609d80fd1dd60514055448f8ec608aa215c06709cd0f3e0338b848437086c055436b8aee32ba177c3a90566293442b42e187a60b84177842b0b6e1b621acc56906d50bae31f86d885530c5c59b4169858207ba03bc39f091d019e03389e3122a1a4404f8981000627a46d588f704a60bec1e78bbb1b5a03741f889df0be226d403b894f04de154203bc3170d22027c4c0800313d20f3c1f889b501ba2eec4ef8dad072e1a7448a8dab11ee0bec4f18881156211b44bf896911aa321c03b8d4505160bac5e84077862e037421d8dad0be20e5c34e853d09e2094c1ae8359024605a41d3833103d6344c05680770ff61fdc3cb87451772176413682a903dd01de03b847f1acd154614d8c3b17710f3e48a809f13021a4400189e91b5623dc17d89e304a622c406e8551136a017c50a87890eb22ac4327894f079e13c455a43cf91ee22c43488003072e27a434c83cf0746235412381f30246355a34cc69100060e5c1008def1aae039409182470746335a327c691013e2604001891513d236ac47b88b101ba278c2a889b500be28545588781102a292c2fb839719dd1546348809f1302000c4f48dab11ee278c45880dd122a0bec1298d6d0c2e277c637894f172204b43cf87808a73187424986a089cb0e3c11180068313061c0c4864288c718d405544278b2a13921f6c4c30882318a108c211044602aa1e7ca0b0c0e1ada179c6ed0a990b7604f8066843309bc02f84630562092c12882f505fa14e2104c5230d31047e1ab83210515033e25685bd0bdd027e560802392660e7c04f80230c2e26d430c88f70d5a24cc38580dd019e103420983a703b2015c458811f129e13b46f380df13be092404a8733044d047e1e7838f17c6335c55a8209044600d40e788710a85037e1378463146e0d0a067c09f12d2008c4f1861911ee17c4499870b01ba1ab44f482f304e6245412980df084e033a06fc2f305c6075c54180cf807a253a04fc0230c2e26d430c88f712661c2c06e83910f6a0c6410c82dd066e092401a80e5013e09cc524820d023d027e0f48391081a154470c80df1162253c1118def179e118a011c9330e161acc1f6802312d20e4406f82dd0626033c32c402392661c2c34d868118de0fb41d380570d661a8406e802311ee0c3c32c839f0f66027c2a185bc87db24cc385869b0c9e25a401186bb11ed008e385869b0d02277c637894f0d5a27a41df8057116204b435084f101ba008c55b83ec8d6724cc385869b0d02277c637894f0d42037435689e90d6a1b0c47b864f12d20efc02b86b31161193e32d866107220b74206879504e5008e01184930c9e22c2361c70b0d770c3c52946b58e161ab422880dc8d6704b42788de707da26d43d384930ee623a2356c70b0cfa1a6c38586b30d5a173c02b83a7082219143af46ad8c2e19f435688b10d6a150c3a646b58cfa011c30c88f70c2e26d44f189150d46017c12985f10e161ad44a78b8d0f02292c40a8cee8d6b1c2c02386190d4616146d146b38c6a0f543af46ad97ca1bec351863b0da6164c23e43818d0e0e02011c6910a7a1a843468abb0046260232bc4930a46110a03fc6ad032a01fa309c571093d181e2b8847c8853044c0bd43638ab6167a062c67f0446084432b401d8962130c220801d093610a2051c675127e19cc4f483a3023218c41b18697067a080405189211402398417d8601018a2d041bf89748b23164430344178992184a04bc4c30962025a1e0c6a30781030606084168c9f379c4da46498a7a1a72050c7150aa5024e04980a08177024c05d40a9812602a2321c0930fbd18f60498d2c8bf3024c549455f81261db22aec0930e35156604987388133024c04c455781261caa2a9c0930e4914e60498c04878f024c1e344fb812628fa0e7c2370515)))) (q (q (q (ReplayFast.packedGroup 6 0x16240798d4d032e07544928081194a26bc49640f380de081c0bb40b580d204440be85370e3100b6016827d04f202d40798b4f118606fc0848e5b0156206c25a814481e702d4016827904fa00ac26a8007169e230c0df85e7082a0cc40bd817708c201d42a040b5805a02d41aa8b8517b624f205ac02d04f202d419881bf03f601bc39e8925050209941d388650056054c19f80f3103604440be85350a6e24b449e86e7058a03f43de83ff01fe06140c381330e96094448240ff81fa1ebc1b440f3805a09e405a8331037e0694037873d07ca0d340808acb01e6068207ec819040903ce08081e1169502d6016834d04fa001c08780fd127e000c016828104f209f440d80b500d204441ed85b702ed00b6015802d01e602941ec83e3124a043c49f8ca50b12000c07f881b0b3226bc51280750bc903fe01585eb094626bc51280751bc103ce016800701e6206c19185eb0d12043c07ec1011596077c05583e9040e21f2079c3a700562cd42cc86830d1224f4087893f0dce162405a83db015601bc103817f0a6a24b44d78acc816b00ac49f8589000e24941f48ca503b226bc5128075160500b6034802d07ca2e2c2eb893c805b21b400384610e3100ae05a81430d1e2cd40158529005a11141408bd5039a1072016c0b5005614ac28f80f3005a0c8c5ea827d01fa03fc59e410f9266014449f40f3816a050c347802b0a3e14ac59a80f3107e19cc41540f3816a00ac28f852b021e2cf205bc31701e500ae05a868f02862cd405b802b178e04f41d6402b816a1a3c05b8143166a107401582911dee05c468584070502111414e8b3d0c3a210205bc0b50522101c140802b1dee00b40ec8035016e0a9c3bb40b7805a00ac05a8291080e0a0414e868f03b207f415c8bc7096e167c36780b7054a1e3a15cc02d005602d41488ef7006a101c14081d9054f063422242a58ce60f3a148c02d016a050c1a6886d18c900ae01680b5028605fc015807500de3194203827d05020a4405541fd805a02d434781430a4a07f4632840704fa0a041338b2301560b7c148c1e7088a1dda133c06f043e05fa0fec0b50a4a00b43478143005621b410f834d164500b605a81430b0e0a740168b60839b12ec2bc40fd9dee14940a184b901fa038c67e81df0ab60d8c39e81a0837f230c20a8eea816b07f434489ed016a004c1908279037e38542eb8cea81b30ad41578689062204dc32286530662199c36a40b581b20c5c05a40d9839a099c20d80370522036430c89f10cea09c449a429183fa269c04d81cd04ce0cb40c64267839a07f419189a700de078600484351bc210da0e6cdc9039a18644f841cd8522099c06cc0d903fa269c14782a7054a07340f042a580120a920e6c1fd134e026c255869100de1a244078b11027618cc68580ff039a05dc10f8541159611c423a81a0854f07f44d3806f06222dfa152c06f013607f425582b912c224d433a8dad13e103660fe89a701360362133c317126a07f46d58266852307f414889a707ce010c2238280852307f418b83f116c5099e33a89f083fb001c4c189f31b92000a0dfc06900de06fc4074197864626540cb80ab01c60f6c32f835a83a31b445144197832e265405541bf8642269a0b7cddd04ce0602018c5c90afa00c20b6c60d0109043e0878270829709e412e82b480670c4410f84ad0065001e05d8673000d00ce019887e800f001c05d814b02da38345c2416d81760d945c2414b817619c433a8939062e2fe205dc0bb0c322772067c7010d3902ee1478007037e02ec4df807506ca378459e40bb8296033c14e81430d1e2c6c05d8b350b9e05fc0bb852b13ce3d0463a40cf800e0a3c067813b037e033c0e8816f02da04fc2e5870b0bae0d4c20841d195aa001c067813b051e06fe08a8b6c819f2c6c2e780bb02fe001c0e880cf06ae0a9434540cf83a20e3c18680071636173c05d8177006a139406786db037e023a0e8ce2f000e2c6c2e780bb02ee00d472f8d0308921504032810d02022c941e883c90b42074205dc007054e01bc1c78356800f02ec003827905220bdc0bb830f0572186417f81fd16a90bfe7a08b6c85ef001c05d870500de0aac2f742df80ea14ec0bf4291800e09f438282de800f1c1405d80070522172c20285ec85bf04fc1a98b73015507f60328113171502ee05d81fc858b140421d8e3304090af62a7859c852f01944f3414b86be052a148c2af03fa01bc2f7427b8a3212c4343842684d7087c10780aa84cf087c055425185fe0bdc2a941f9899609ec24441ab8b8a170c2548544835314b425485c882b719fc207412f8a6205e2070c113010902f63b1867f121e1ada05dc3070b9d00fe01f83bf076a0e9c3388675016706d44c3893906321c141ca82df18da1e72058c297060a094412587108107261c04186711716278c18c8bf881070e54458870507e60b7a040c0750a6a060201fc58909fa1b840708081100a20d433986930ce219d45668851109e1ea43b98c070686135c01f85d5016202f42b180b31c8a020a058c6e101c2020441a867309fa19c433a8acd10a21ea41a18693007e1624427877309ae175460380b10176158c2b380b3969a02cc49c88fd116e278c0858a69085a04bc19e40bb816211cc3708081106a13f456688510f520d0c3498589109e1dcc26b85d5100a16ac225843f0f96) (ReplayFast.packedGroup 6 0xc49f86f31d6506fe0ad892c83771fec3d48302832f04b4181415b8e16327a0a6c39f0442056a08bc51914c902be1cc80ae81af082c10d40c389960a1425184f50185012601d804907420e8c7aa40498076045c02480d712f61c140a6811914ad035e01d81170afe035c54d8197023219d44c941978cca1a941ba84d081af1c147a4803b822e065c06b898b074200ea06bc197022e01242bf806d0e022e3c33286a5147214cc06b4197822e01240cb81170afe262c49e8d2b0e0a32ba0cbc1bb064a065c4938abd0cb62e3a0ddc53312f60e840824197864a033c49340498092045e16e8980809301241d083a3164101262248197009204162bf87050376264a024c19708920124382814c8093065c0df8701171e1a9400b8105022e01220e2c6a712dd06fe33a803a8343001c4ac4197832e249c67b85a51535065e08c8197169607220cbc449139a1cca0c8c6d30daa0f5c2ce4185877e0da416a8aac82f712c42bd817a82fb12c40bdc11d028b05e40a241718cfe1a7a038c11300e20f320b6c4330236133a0b3c0a507aa0c2c15e86d8828b130c088414389621464266413f87660d1209dc6e7092d04de28c822a826704b41a341158bf629aa088c4b10a360202087c6fb001e08442e240ff8a3235da070c4b1096a197c18b85ad0672044c5fe85cc81a70c5c344866f08e20c5c05dc01304822a1a05cc2850996126c24440b58b0616243b1852d0d2e12a42df408b894e07e202ac0e100a9020622084df14ca07942cf4055951a01544858003123e248404082c701a603fc04089110a26015448580bb11c6017c05a800302a611bc48a8ab1123e0e5c490820101162ad418b8aaf122e076c21d85cd0bd20ce41f181cf14922a1a045c0d300aa242c05d88e3010224440a9846f122a000c05a891f120e379c0d789168103034c02a890b000624840a9846f0892190202ac91b14f624141cf805511c61c7405c808114d2046c3eb4055923e043c02a808a821f244453d8905073e247c48d80b50d82043c35b899d0ae60202087c28f021e29ec482839f123e034c0a986670cb61a9c5588335021a24241248907077e037a087ca7b120a246c08781190101043e53d8905073e02d419b866706d62672086c317048503fe48f80ff0a5e022a07fc10d0cb6246c040891f01fe1a343b18b471519043607f891f0d1a1a72084c68d020332042818a9681ff247c4858003072e034c0a9846f122a248434280fd8a5e1a72069c08b113a02d448f80d30c2e14dc4ce80f58ae612cc69b40d98ae62cea069c121123d02d605a891e817f1d8c69b40bb800618bc49040b58de61c2c49080031215022e48d80818cee2452032c3d316661b64021c6a90b3900ee2d281ca806719fc01984650821001e0038b6c8067088c33f84108053114432c40079202001c65989e7073e03d2003c007117600a44c5402b80723902014c00300fa281a003c901000e0a0425d808a800f240405d898b13fe001c4808029137e186c045827904fa00ac26a84470176262c0018a070552063401980ab04be10dc0214029920227fc01482790cf224f405f8033862e02ec4c58003140e1a2403285e11a261a8c305402988922404014803b005613544ff80bb1316000c50386890bd6022c04083170642397c03480d9065a00d405a83571e0e05dc198854104260e9401940b58cce1354344813f069e19dc4f38877057a0912040c9010176262c0018a070d1217ac4ff89a700de04dc08a80078cf2001a019c6ed039500a64ff80bb1316000c50381c5010200a405d898b0006281c34486671cbe01a406c803306620d5c36a813f08c5022e05d898b0006281c52e89a70662397c1ab8e31027e12aa040c9ff0176262c0018a07010200a64d38311095a00a429880be8103397c1a88069016a02fa01dc0bb1316000c50386890056135418f873d1cb21aac31983b707ba00ec4d38123027e099413c828100d20c442238081137e022c07e89fe8117281c1ee86ab0d120714256821f0dae0644069808b03ed03f60018a070d120ccc50e403b9cbe02ec4c58003140e18cc01d83b681e7164c2b885c481c319c448d40c388861262022c5f10bf60d82018ca0101863afa016c317013604fc154802d0006281c3418b23006227a4089804480630aa40168003181900b609f80a5062e00c401680f302d900b601880e103b200c409f831712f200b40bd4031855204fc05283170ce627a4089833901e607644bc803102f503ce1ab835b039e128a018c535184100b629a8084800f001c5af4029843e00c2003c0290a6200b4003816701e612b43b186970b9103ce49c802d0222040440d8321134e064c49f400781e600b4088810110360c8408680290a62001c133817f1646083c32d80ab132a0e9434b812481e700b4088810110360c8403789a7127e2e2c001402d805a00a403480750a621d8c21a84d2805b00a429880071bba060410b821f015600b43b1890f099a197c72c83a51b0902d6298811102f900b613e84ab056d00a638c8a8f005201a459e802d027e048c2b28939005624cc27980b5125a10ec26d87f70e8a37342eb40b58a7e18745b84029805a04ec40d8279027e2cf44998029127e0c844d3806f0bad02060218039089d00b65af802b005a161c59280b510360c8c0808acb06b61a0c344893d127e)) (q (ReplayFast.packedGroup 6 0x402083b10aba17ec137830100420a6c3e6877b0dce142408a881f0f8619c433a825b07ea278c4f68f1311b5076e0fb81da801f173c106800f057a3b4a0b3c6a30de20e7c1e0840f081a173c10682e502cd076e2fd8204826f173c208410983b620d45ae82090ce604dc27885170a0a19c44f189bb13da1a5c08441db902a045209bc26f0bf619cc34986df0ce22e2c53589e3103e076c3b187a913da0b3c5ca8519036a0efc09b8057140108262fd851503ee081633986710d262e2c4f186e70dc2261c5008f05078107de13785fb106a20542ed41db903e1ea409941a98aba1fa20b5cb5d117606a40b5858083531bac38088bd080622920b5c7c716ba22ec0b58aaf0e5105ae5ae88bb02d6229407b81a9019e31bc45b86170a862e3c0868679113d05ae0d48b5d117603dc20188bd15622ddc44f8c6f156a05ac30b81e107c6018c557824709c62f42031c3170a86076c145806308ce2a1a0f0c1f718dd06a65ae8bdb117504f61f9813c830b0274052822682d70e8c062414188fe11da07bc697020622f420188a501ee09dc09ec7c7168d040e07b8697116e3c442c981030b7e2d7445d852f0cee22c2081cf110b261a8c35c86970c7e1b4c1cb87ec81ef15c478840c582d63b4a053c589047d01ae29687631ca10136137828f0be20a54102860100d63b8c0538a01007e12a40818987018a01342b8879c809b00fc33f84a90d22082c0d485c5116e3a542c1812d188a1fec39687a90412013407b896f059e24e2081c20500d618040538a01007e3b8c348828f028204f431b8102827b00fc3b14103840a01ac30080a7140200fc771828f0d220504296833f1cf60a4c09e8b8b0206191a09ec03f09661a5c09e410381ca1b8c0898119116e2d3428281028283014474a413d8dc60fbc30986b706f61e741fd87b90f562a240c2896f07322e2a053c2051dc601ac30082930be209bc13283610906198c24a8439027a261c376854b082e0e9c3ce85830a9e164c35b84fd0dce0dec05383fa827b132437d83f680d70814137826503c218042f88ee3116e27b410d85290986122424a813d045e132c26e87fd028201ac35780aa83c309941378205067e08540a9860103c21a441478ee3130e27b403c8e95003a146c0be4215840a08543008ae684371804771844113d90856132826f040a18042f88ee313da130c24486630cd61c145a38215042f15cc3398066841304b427c8160840b085c10d815304de082425f820500da000c1c482230c0618e2111ca010006261a10dc26f0412081410b806d000622f423084e0842f09bc2f882090e16083a109c67b013d083e25f869a841712a42ba420996a224f41028a070006262c103c39f0e0a072c65a404f899619a428d860f009e1da2102c26f09920a542f88265040e180c10289bf06c2120c3318495088227c410788bb0dda1b54369850d074e082c104812d09fe0804620420f840a09bc1038603137e09942f88483092a0d842658669041e279c14b8e5d08b1083e33b820684170d644c542098b261e3a102c28f067e099413783f10992081428342078be236b44ff42058802110a0fec079116d078630285f1137627b42208483092906fe265842081a31964065c4af01a20274065819996fe0a320aec07d1135048674288e6823f006c49e85150d2e13c400d893d0a2a141449a850f1266145c49681098ec612c425485910b7d015e3b18d770d0e165434a8a6508ae16fa00dc69100b624fc00189270d8207840848449023e18644728057113e006c5ad89330a5e2ad449181990909006e00d893503c22abc5af401b80ae227c084851300b624fc2c48327023e193402d893f0d22000c493810900ae227c08f861911ca379c49189390fee1d145dc843b0bea1a0c00d805f0a261d0c22a8453084629b442587fb0e5a112426a81e1156a150c090815d01ca2d2c3ed412183d216a47868410823f24e40f0811f113e0484235411f83c231bc49181091272047c0b489351bce23945b4852f08d505a63408208823f054c0f08c6f12720424224811f126a0664235411f83c21a4402d893f0006249c6378923127204242fa84490b12379c0968e3f11ca2874311830f04ca196406884ae8037048c494826504d209b41ae835706460c841c7881b015a006c31e4109927206fc496853308d501ce08f8d0280871b6402186d480b71d3433e893902d2249c0fe892d00ae1a8c5ed889f1c2e239402d821100e6042449141fd8cfa05a4359892682d31bcc0b481fd125905a62998b6f02d107f649c8057113e01e4499805b0a5d05a64998079113d04ae19886d680e70a3c24985230cae24b449a8de70511015e7ac805680b701cc472805b08d501ce33e869117fe18bc493405b8dfa016c49387db01ba1a8c22480f50a3a24d46f380731245016e37e80dd0892017c30185130d72219410087db01ea15cc28e8993126a0dec02a8de708760bec50a82530f021e0c3c487851aaa0f2c40a8aff0ee21ef4095826d0bb20b4c02d83f902d20f1a02bc0570d0629f202bc6fd00ad07e604d820d03ca08d20f0c6910e161bcc4938003127d015e0f0892300ae24fc6a081f78c761d7a02bc6910006249c3508057077e06d41ca864d02e507861d380570e9a24fa0e6c2fb00a9015e49c86910006249c33b8056837f1a4449681bf124e) (ReplayFast.packedGroup 6 0x9c51c8513001e01b402a82fb0de619f406e83f1147217f4127805f05461e2c33c89ed08761a8c06483a700ca1b5a064c055147219e42fe805f13da10ec06440ef87e2003c03686f30d721a4407781af01fa016c06e811f00fa2dda08fc679020304a44dd40fd8d721bcc07781af07e2009c007806d0d2236ac02a82c70c62057417d815903f629444a488a112aa25144a885fd0a26017c1298a151aae014c2a88789075609a43ac87371a6618f2077c027001e01b4379869102e20ea408080fd1b560154033837f00f205741c180ee82031a8c1f88027001e01b437984e1082e150c2cb801481fb016c007802881df38a452740df8cee019a064c37d049e0bec15187810f061e145c18a1f0f7a0a0c1fc815509b502960e3847080e70e1c02a40438c3223f2013c74d004e19f437980fd00b6003c29e80298cf2059a013c6f30cfa1924007806d01ee01e407e8066801f1a8c1f880270de60c4c33e8e170386003c31440278cfa003c01383f117fe23c2013c3f1051e03242418623001e02940138073136e00a44a4826f1066207c02187a901bd010e064800f0de6074402140298cfa1bcc1e98043005101ce33e80c90906003c379807301de2522052c67d1c2e029206fc1331155032633e8e170de61b541eb827301be029610880c9014a16ca06fc67d0de61b541eb827301be19f437986d507ae09cc3698b33001e0fc44a48073057a2d1a007c67d0de6040402d811f0d52058436987610b26003c09b41618c7636b209bc10100b6047c6d184490a8615cc1e0411f8d46047a094c9ed08f222da08fc6f30202016c33e8dad1b4618ec369811f032216d45a3411f8de636b4326863b166601cc64d41018cf219f4379802706260b9c35186d50c8a3432077c585019d03a60cc82b680e71bcc5dd807281bf016c064c679004d01ce0398026815b149c0ad40958cf2016a039c33f025200ce33b809e804f1bcc4d18101116e009c6d588fd012a016c02a8da3081a1b046d683f109e20e742f889bb11b6017c019895504de35444f6812905ba148c078811f17bd00ce379840d073a368c33e8a8319c201cc01482e1006501ce67083170d8219f43798aaf00e618d414581cf18a902566d588fd004e04042a580ef012a26ec1bc8212812b255445b8de713da04a456040278cfa1bcc0138a4511f9009e17381010de60a3c013848301921d843ce402787a625541d388b7172a1e9c3ac87a50e4e09bc17380ad111a268c37980551b460fc46d684f1137617c46f3805f01be0ac410c89ed02c2092c0b1802705ea025409482dd01d21c540f685528203369c10e8ac1014b0e7c02d40438cfa1bcc09b868b014a18d45dd804281930a242c6844280e70c54271869c80530fc41e9844300520a2431a80c900e608ec080407387a601ca064c01306461552032c583019100a61e9806516661b6433381e51a05005e0148410802b005c00a41719286253c03c88a080631a44001803112b5059e09a89e282cb15cc0064015802a00340a64159919e169c44c414d802220c209ac1fd130d04be249815a808f22f44ad8047035e379c4f9411f8eae2834393821880ff15dc03f41158d0e1ac205ec6a51cfd028e28f84b11aee297c74e841a8117130c315844100ea129c04584690785020e0418671130e0bbc02a40838bf6020c33886730cea1a4c05180bd116e278c28a8625073e05c44dd40bd823e227a051c4f1014602c433886731716278c08980bc814713c428884fd014602c61cf8b8a814719cc3388b8b13c627b44dd8afd17ee12c418d809982da1ff2041c835025e020c1378a4b172a0e9c74682b30229020e097826f106a292c7468099117a145404180a311c102665ae80830bf609bc41a8815029a04bc5258b95077a0e9c19f8869068e3a341dd82b31076203441e878b0f5600043118ea30a2a059436c8583026a07fc0ac80990ab20a8414f8799016104d613783bd0f1616c424381350132155c2ac81ef0f321f8c3ae847b0c3e12940c5805f05a20db20b2c26f106a292c74682b31989053620c85dc826b01646388340810720d45258b95074e09bc1a38e8d056600043118135114a020c09686a3130633141854135826a04bc41a8a4b172a0e9c13783471076203400086230d461bc418586d9141e160c5ae812d0cea07d449a85af0ac60f0209ac835149609bc74682b30cea24fc662839f15621adc10b8e60825f20d45258b95074e09bc1a38e8d05660004311812f026a053433a867f156224fc0b28b46829b3a3456486d90b2616541a380f7025a3b9a09ac3a7114a020c0968ac90d460e044c1412f8cea20d45258b95074e09bc746812f0106053449f412f84de20d4525834702462e541d38e8d056600043118ac90db2164c3398ac9004214c40e4822108521f6a06dc37f00a9020e1d48720808305fc06d81808003000434b81090cea19cc3388b8b00421e74089812e801f0e7c00785b28043019c499400180820e9c010800103b614240848083036a384c08ac671171628040b38986810719c40a98082808300845ca400180422e540ed850904de17ec1da83a90002177c40f87c30ce206d40e680410dda2802020c6e70a9a01541fa8b4c8003008413785fb14d60d1c40f878b000100862fd87a50e8a29aa000c1db0a2213f421e87d10e9e0ecc0848153026a))) (q (q (ReplayFast.packedGroup 6 0x262a021c11900450106571803a80670c5c01984ea807b0e8c011403b800a240201ac38b00a900ce04e8070806314d46c1402f84f6146402b84448023044c083811b00221c22012c4b10c1d008e0028748802f002c161400f824e039c0af4009982a0016007806d002e00240028023019e197c05f8032802f0014007806d0a5e027c33b8009801e01b4360800500461c2c00480311376236c00b80250d3a2ad43408128804b001401189bb001e01b4360870b0062236c00b8009051e14bc291812900ba2d82011c00f025e01b200bc00f00da1b0400488b70e1623f40218b69061e367c29c816909e214bc4aa89bb13da027c0968db7087603c43fd82990e5a012c0af82b701d207a41768410800b003c036870b001200bc00b8005013e22dc285803111b607d4078802311fa2f6c6cf868112aa029c4f64023802e0014007806d0e1600c446d8009116e027c360802f051e00944dd80550046006c020805d12aa384c54f8bde80630e8405e879c804b002445b800f00da1b0430b80ad13ba27b44aa8589025a06ec6224005801e01b43858aaf002e1b04004800511fa00944cc8ab50201009600b800511fa003c036870b01220024299803100aa1e7446d88b713761a945a380248063005c78240258036008e1278030802f008c33b800f00da027c0028f3519860092002c00f00da1b043858009000a18645b4830f1802367c2998b8f0196005c0c2824c8047003c036870b0012008c33b88b1027a0092011c00f00da1c2c0118aaf001e00cc0364023804a011c147802f001e01b4385800900aa1b0401d81a50046017c30b8879131e26dc01a81b5007a016c4a4403d8bee094c1378197077e00f43d087a505fa1dd439382570125017e34d86a10cc2196c4a384c7168d008e007806d0656008a02ec1a50012016a01dc00f00da0cac0238023001e01b434884bd0076233c299815a808f0a3c007806d0012112433c801b0d82011c02e839f00be041402d815880bf003c011806c80bb003c036870b00b9011e007806d0cf21c2c023805d955e008e33b8022808f0694007806d0cf2006c1478009008e016e341810c808f003c03686790d82006c147870b073e19dc04f80470cce1a944a3833502363d2a023c6b70ae63a246f38ee6806b0a3c1c8831916ca3a2c5248035059e1a9c130823906ed00c60fa838d01d900be007806d001200141cb88bd17b62f2c06782bb14021ad448184f100aa23844e0805f04a600bc00d838d086100be00289c105761c2c4818a0100120e5c0868677008e0b72007c0050d22000c1cb800f17b6240a007c00f000a1a44001839700120e2473c89c107de088c45e805f0dfa13142cd8bcb05762abc1008513008e23844f9843b005e006c02a85e905f60e2c6b7402f800a1a4400182bb11c2002445e825500e610c2007c0050d220fbc1118003072e00241c48e79138222f43de8785001e240c02f8a1500a9003e348800310e500260048619001e0cfc0028691005e000c036870b0b8e2da429e80310b36173c18780e9002e01bc257403180121c2c5b4853d061e171c30c800f067e00c420881750ad21fbc068403180121c2c5b4853d061e171c30c800f067e0bc4068820e805f21cc004c6910012171c30b806d00060e5c5e24027826204fa004c6fd005e003c0048a2b089a0e5c1d383bf004e06d2004c00f005e166c5dd8009000a027c0188a01137623f44f685fd04de162421d82f90fee1d142ee404180360e7c1f781b5038a02cc0d682ce806300cc017c0050d2201b411180031d7e1a440018029872e28aa004c691001201b400183970c91002629e800f067e001411086a100521a2c2098009072a13b2004c53d0d4200a43458221005e003c19f82350012054434080ce8013002403d8040805f026c0f1823480530884139865503f2074a013c395081e18b40b9400f8dfa2dbc007865f0d061a044aa8677129e00bc012c6790035003e007801b0cf60014348802500da000c4ad8da113d10096515809e801f28ac0338005006201b433b807712a90016379867d001e01b401383f10052018c03e805b1b56015434e84f10a5612346d685f1011a26ec44689a311fa27b421d86a3014a1d943c087d30fd60174032895512fe11b40f088db036a0e9c1f181fb190e15ac21d800504ca09a41368d3109f6048c07c80eb03d60282002c23d062e12f40028095039e1b4c69886230246055a002c31702a6344c69280e5090213040d881b3046200942128187000a062427d862702ad0196351805505f619f4137806505360acc1a440a59706205426b84db0b06048c36986230bbe09941378d3112a90256524847f0405023633b806280fb19ec03140658f4a1d1421d808d1aa6177a031c0630cfa00a43798a2a80c71bcc2154029805206d404a839900b62ddc007806d005206d403280630de60fc406280f50a3a12cc04a839900b60dec02a86a3004e19f434882010c5e037412c807d01920f7418f87dd014a1b5a064c15901da28e2062c00f002a01b204ac00f00da018c2058573002901961cd82f300f20312031c00f02ce1bcc06f80948053003c036867d0de603bc0b5806300f20086014802080c71bcc0778d9f07e2009c33e80dd0192019455a81e107c6018a064c6f3155d019637980ef1b3e003c03686910cfa05ac0ae805b07e2) (ReplayFast.packedGroup 6 0x2b3434989ed00b6025a06fc0850a6a044c0bc84908067080428a8b4106f600ca04ac0e5008607cc04a404992aa01244c340dd80c6028408b40db862e314206ccf150189035e002807300f2262a051c0a30f3903460028b3081631c1406880b118fa034403f89d901ad02c6068807f0162035e382801b073e024a069c0051ae903460028afa819f036c52d40cd815a1842063c4b10a320284031809d072500962588025012e04740f28179018d032e0d2819c8047042c01140c9832a008a063c6b90b3d00263698008818b1b5c00440bf8daa002205ec3e3001102e61f280088167165c00440ad89060022053c6ed00110296264800881471aa400440a18d0e002204fc6890011027628d8a7680cf0e14033409b9ee60f1204cc08b1c59025628b8bb4808b000c0f8401d808a0072049c0050395024608d8270811f1994070408d800a1e3a028cee300a1022e371800280b301644c04083894e3132040c00513fd01fe33a800516a101f600289be80f70014449407793da25544b784b10d1e3b32039c005117501c600289aa80df0ea41a1405980b2021400486ed079d01b6373800080b300144f340338a2a0164124833b01ca37e4674803280b30b6c1518059006501ae28d84b10936025c22084df0b06048c2d88163093a319a031c5950011013629a808a80930124026800080930fbc1bd838b06fe0e1c011896f1272012418c81350216018a026c2fb009a25bc0e2806b003a17ec2648b8b09061bb436982cf0a9e1e72035c2fb009a25bc373833f0cea24e4036883d0f860fec1fa8e7b00d6008a036c96f06320e640e286e7051e1f8433986931376278c27884fd0a2a27b445b84b1158a08cc08987ff0ae60cec1308a4904723392026c6e7010627441d487b90f7a292c41b834506861f843398123009a26ec4f1869309fa00944f6406b8d720e6c34886ed1d7a2bea024c9e302320dec024837f12de0c64031c07f0f3900ce0d484a4803b00cc00e80051969013e02783ea803b00740198005131627fc38281cb073e018a033c2d705a6022407d4051800a26fc30189fe8067000400e8601130e18144dd85fb051e2e2c33989e3073e0144019806519ae2f8c2c7806680a300244aa8051007e14d4089814513d9019e08d826080cb02e4258851b09ee0262028c955007e27b428d817a806714d401940378aee008a00ec009000618142fd8601003a00dc4dd8b8b0012011e18b83ef00a2000c1478001016a124425986a50ae617fc2f180110a6a2d2c5ae84330402246c130833b06f60e640354037803a0024001860112aa00fc000401d8012000c30085fb0c0a1b8c1f78037008e013403284c300a226ec258851b012e0074040858307da1af44b7817d0b46028a032c287000500de00480030c0227b400480030bf6180430283ef0946002402889bb0962000428d860f012e02e408884f70292197406c8037083d011e0048e25000500860a988a91a0a1454278848e8003000401086a50d2e15c45a38005008e2db2031c6790035011e34b80210ae21a940008b471715000600280010012011c5c58001000a0024023806300ca1a5c01085710d4a1adc1b58023059e0004033406b8dc63d9c3dc8a89197606d2033c37b001200140238067130e25bc37183af19621ee43d58a8906d206f465d4065804215c4000806501ed019e00480050ce2011a032c009000a011c032806702262c3a033c063008d019629880638ce2014202fc1d707c2050c0a74051930e01444f1405b8be617ec47e4021800a0082000c697000a1a8c000805b168e017c2c98b8b0f1d017e02d80010d2e043c1ef82ea80b700143b1857100be181a000c05b00021a8c34b80050f1e164c2908cb480b719c400086a30d2e1e742c9852100ba278a000c0050002164c010c9d90f1d00063518697000a00042568063004214c402e805a80c71a24095402182061a5c35180010b7212a425685bd082e00140108623022a1b4c36c81ab0cbe0ca402a86510c96018c2b08015802a0722031c125097a0e9c0ef80ab001a0bb41d281b9009201ac7188b63031e306c6f3886f1375008600284090d461a5c20b8001095211142dc8015059a040c00080150d2e1a8c2dc84a9095a16f420b80050356049441c84b30c7e194432586d90652077c05582ed001a0e940dc806b1c622d8c0c78065183500360928caf00c50006351869700421b5c36c865f0c6a00bc00080ab001a16ec13581d50ac20052006c697000a171407987630f1e19cc23e40018d46008434b86d70db200bc3118689082e001403385c501e615f43c7800d193600540008cb90622023c36d4067813613c4351802104ea1a5c36b86d9005e18d431186890cbe105c00281e90b76035c13580cd018e3b4c0118103002a015431d837b00f208b402d852d00c603a40c7806700ca2d8a033c923049e048435f40658212379c4df406387321ab40ce4021804200be00284088043018c34b8005004201e407b821f01e6017a010c0630d2e0084298821f0c0e1712010c063013a1a8c34b8417000a005407980d7005e00840928371107100be3518a2d00b6049401784b301a60e92031c6a30d2e001402e805b024a1d8c29885c503b208940db80491072005202fc6730f1d01760028f6c80b70f3c4f3401b803624f202bc18102ee138c6d240478006)) (q (ReplayFast.packedGroup 6 0x97c61180170056198431d828d05da02fa004c0a5015a008c0048a2d03ce12ac055801904fe020c2574013814e001455883390cc2344403482b502ee0abc1718645017d0046338800c801f0034338803b001a19c400e815315620004006834b00fe01e400a820100360164053801100aa00140498399036a00944ac809f001e009c25880db1cba023423880b3002603142b080b90195009e04f8ab1011a12cc33780bb08e1003e558834b040201fc03c805900360044053805501260e640da838b04a60bec03d8071002a008c1d3805307f201f43dd87bd009e2bfc3aa808d13e20b5c169854909fe021c04482c1057e003a012c2fb002a201c1d48a5113e2014c027807c803b003433880a700e601ec038802f000200840fd80d1001a015412980250226024c1cc8027013e0c5c01686151a260b6400e80cb011a050441c402781260e640da802907160bec4ac8b490f721eec5258aff1cba08cc04689f1135215240138066804b003433b80588043003433880d100232ac405380210021008e0528032804300dc046401d813e2ac405680bf0012030c05c832d1696167200cc0ad09761962008c03d0d6d00360068b8b0101003600680b1130d00360408b55003227b4011801d116e07cc0188f0500da01541c5800d12aa193c4b780a7059d003600c800d003a22dc00a80311e0a1a44047809f14ea00442f184d10002151c22f8ab10d32139a00cc031003202cc3ce4019806202840108023003a22dc0f98f0500da01541c58025183a2ac400c8693107a1f0c05380d880332ac45178018804b00c405084b10042008c00e88b703e60054036805501ca0044012851b156219bc2658445145e2eb42774025814212c40f9806d071613a4091815f0eaa1ef41fe83a71562029c0624021801a007445b80311e0a13c401085050a2a27b40a180c701ba018c07f801108b6117422b814b00be1702006c023003a22dc0f980311e0a01b402a838b07de23f417d80491ece027c3de88370c4a26ec01289ed0962146c05180c101b6016c1b78b41016620e428a809d03ba334c0064025803a22dc47e806d004607cc02a838b1ece1ef441b86250eaa1ee45c187ab00620fbc024809f1e0a268c28286931a66016c55880ad014e02fc1678009074e25bc2c18367057e026a00ec0311e0a01b402a802307160fbc089823313da009447e82fb0092027c68982d9049200e42698b99065a08dc114801d074e02f41fd87bd0f0a20dc1518693009613f40b7403989e214d4298805117d100967828233022600c403680230bc2134426684f10a6a14c4221802512aa362c4b7813b0f721ef4525883700de1a4c1328a2f019900660538018804700e41f78023007a0cda01cc05507de0c5c01c88fd0092020201cc31b063a1ff41f7802304be00f419e40238046010c0b3400f801e190a00cc0ad00110056068801502a60c6c18e814d07de01e40b28058802b00540688019014d00d60028547000100560a980d106360c740a683ef00f201640088877086619b474e83190cce1adc00c803d006a19b433380050002151c00a80b313a6032c41c40358cce19840628015000a00040598546806702b405f4031800600645c54025812210d200cc025003200f40428c0907de00c4259849e8063010c268843500720cf200cc0310032022c02a80350f722a243d5808b071602141f781b50d8e0da42c181831072127a00cc025006200cc02a83190d4e0214001808b006a1ee43de8a89106e006408d8113020e100c0108693145e19c40df8001159a0fac4f640358592000200cc00307320c6419d83ef0ce223f4020825f0032066c24f403380620094042800301163b8c02a8c790f7a1d5441b86710d2626ec2888501006a1d8c0a189ec8063009400183b500622eac01983a70116000c509819f080600840f9805507162b8c7718c10806b000c0898095080500ce0428033007a010c66b4033874e0fbc4a08e0b0192127a018c3b500062eac1d783a700060c5c06a80af1a9d0096042803300020094032837b0732284c00180850062100c048808b14b61ee43388a89159a1b1c4f685830a361a3c174809d1a5e052412e818c804b00cc0018671004a00040018085011625541da803f13da013401a81fb00ea019455f837b034d00d64aa83b50006100c28a8047006a296a026cc0900863072023c3b50006022c3dc87bd14962a2441b85d30d25009600080850006011c0c98955007e27b428d804d0049010618d804080cb2be453480111bfe0062023c0030ce20c5c06a83a7016e048c042803108060a042518e150002162c032804b132227b2020c25d067500ce00186710082037c201808511fa025c41e883b0f861cb44068001008e00cc4f6851b096205b403b81c500d501de1d780ce80d723f4201808b1b7601ac0e68c6a80d725bc04283a7076a0dcc1658076806723f404b88351512000c06f8403107a1cb441d880d0002011c02d80990a2a08043c587c3111a021404580b5007e16c42438955062e015417d8c6b077200ca023c0030a2a0804042808b00d6011c4f64097800223f406f84030006021404585150d26016c02389ed0a3601940124047800600fc02389548083037c201800301160e6402a803d008207cc79087b90f7a2a2441b867112de00040458cbb0b060ebc04280030a2a) (ReplayFast.packedGroup 3 0x110002000c058834a80030034338800101a200141034001805e0044068802100aa00040078007071607ec1478005014e01cc06b81a100b2024c022839909aa13fc09681b518160ea45fd87a70eb2058c617801f01ca07040548449006a034a003c0d1001e0014053800b00ba016408985e100120c242558013000e01a40d14007801e23d414780071562005403083390cc203140a38056802b3cac19782630272075407140138956078c00a82ab055a004a00ac1e303b205da005c0d100ba0164569811301a500260898001001e2ac4053828f000a001c47a8399001202345a584350016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2197784 : (runProg 6 (evenMask 217) (s2197784,get4 s2197784 0) p2197784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h92 h118 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2197784 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,(R Z4157 u114 114),Z777,Z777⟩,(R Z1631 u28 28),Z2662⟩,⟨⟨Z258,Z3921,Z258,Z258⟩,Z952,(R u101 Z1898 101),(R u121 Z3028 121)⟩,⟨⟨Z470,Z3996,Z470,Z470⟩,Z1199,Z2231,(R u126 Z3303 126)⟩,⟨⟨(R Z598 u92 92),Z4070,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1503,(R Z2377 u102 102),Z3508⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,Z803,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2722 u49 49) u54 54) u61 61)⟩,⟨⟨(R u71 Z327 71),Z3943,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z995 u28 28),Z2026,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z491,(R Z4016 u86 86),Z491,Z491⟩,(R u121 Z1276 121),Z2254,Z3331⟩,⟨⟨(R Z649 u69 69),Z4090,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u126 Z1542 126),Z2433,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z853 65),Z1799,(R u120 Z2890 120)⟩,⟨⟨Z360,(R Z3961 u86 86),Z360,Z360⟩,Z1032,(R Z2139 u41 41),Z3231⟩,⟨⟨Z526,Z4034,Z526,Z526⟩,Z1358,Z2270,Z3390⟩,⟨⟨Z700,Z4113,Z700,Z700⟩,Z1569,Z2483,Z3618⟩⟩,⟨⟨⟨Z163,(R Z3901 u86 86),Z163,Z163⟩,(R (R Z913 u86 86) u114 114),Z1860,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z430 65),Z3979,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1161 71),Z2201,Z3270⟩,⟨⟨(R Z570 u28 28),Z4052,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1393,Z2325,Z3446⟩,⟨⟨(R u71 Z746 71),Z4133,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1595,Z2630,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,Z787,Z1648,(R Z2670 u56 56)⟩,⟨⟨Z267,Z3925,Z267,Z267⟩,Z964,(R u37 Z1909 37),(R u121 Z3038 121)⟩,⟨⟨Z477,(R Z4001 u86 86),Z477,Z477⟩,(R u120 Z1215 120),Z2235,(R u120 Z3307 120)⟩,⟨⟨Z609,Z4074,Z609,Z609⟩,Z1512,Z2388,Z3514⟩⟩,⟨⟨⟨Z61,Z3822,Z61,Z61⟩,Z807,Z1726,Z2821⟩,⟨⟨(R u71 Z332 71),Z3947,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1000,(R u120 Z2054 120),(R u121 Z3143 121)⟩,⟨⟨Z499,Z4020,Z499,Z499⟩,Z1282,Z2258,Z3337⟩,⟨⟨Z659,Z4094,Z659,Z659⟩,Z1554,Z2455,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z864,Z1818,(R u120 (R u118 Z2896 118) 120)⟩,⟨⟨(R u71 Z366 71),Z3965,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1060,Z2161,(R Z3236 u59 59)⟩,⟨⟨Z538,Z4038,Z538,Z538⟩,(R (R Z1366 u28 28) u59 59),Z2276,Z3424⟩,⟨⟨Z704,Z4117,Z704,Z704⟩,Z1580,Z2487,Z3633⟩⟩,⟨⟨⟨Z181,Z3905,Z181,Z181⟩,Z921,Z1868,(R u121 Z2942 121)⟩,⟨⟨Z444,Z3983,Z444,Z444⟩,(R u71 Z1169 71),Z2219,(R (R Z3285 u56 56) u62 62)⟩,⟨⟨Z576,Z4056,Z576,Z576⟩,(R (R Z1470 u25 25) u61 61),Z2340,Z3454⟩,⟨⟨Z758,Z4139,Z758,Z758⟩,Z1603,Z2643,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,Z794,(R Z1657 u92 92),Z2681⟩,⟨⟨(R u7 Z303 7),Z3930,(R u7 Z303 7),(R u7 Z303 7)⟩,Z974,(R u37 (R u7 Z1973 7) 37),Z3052⟩,⟨⟨Z481,(R Z4005 u86 86),Z481,Z481⟩,(R u120 Z1227 120),Z2240,Z3319⟩,⟨⟨Z629,Z4080,Z629,Z629⟩,Z1527,Z2409,Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,Z811,Z1735,(R u120 Z2837 120)⟩,⟨⟨(R u7 Z336 7),Z3951,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1018 u92 92),(R u121 Z2093 121),(R u126 (R u118 Z3199 118) 126)⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,Z1320,Z2262,Z3351⟩,⟨⟨Z675,Z4103,Z675,Z675⟩,Z1558,Z2460,Z3596⟩⟩,⟨⟨⟨Z154,Z3886,Z154,Z154⟩,Z876,Z1839,(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1087,(R Z2168 u122 122),Z3257⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,Z1381,(R u101 Z2307 101),Z3432⟩,⟨⟨(R u7 Z723 7),(R Z4121 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,Z2594,Z3651⟩⟩,⟨⟨⟨Z185,Z3909,Z185,Z185⟩,Z932,(R u37 Z1874 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z453,Z3987,Z453,Z453⟩,(R u71 Z1175 71),Z2223,(R u126 Z3294 126)⟩,⟨⟨Z583,Z4060,Z583,Z583⟩,Z1476,(R u126 Z2358 126),Z3463⟩,⟨⟨Z769,Z4144,Z769,Z769⟩,Z1610,Z2647,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z798,(R u37 (R u1 Z1672 1) 37),(R u120 Z2691 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3939,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z991 u28 28),(R u101 (R u71 Z1999 71) 101),(R Z3099 u122 122)⟩,⟨⟨Z485,(R Z4010 u86 86),Z485,Z485⟩,(R u121 Z1268 121),Z2250,Z3327⟩,⟨⟨Z638,Z4086,Z638,Z638⟩,(R u126 Z1533 126),Z2424,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z843 65),Z1765,(R Z2858 u117 117)⟩,⟨⟨(R u7 Z341 7),Z3955,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1022 u92 92),(R u121 Z2106 121),Z3211⟩,⟨⟨Z520,(R Z4028 u114 114),Z520,Z520⟩,(R (R Z1338 u92 92) u122 122),Z2266,Z3384⟩,⟨⟨Z684,Z4107,Z684,Z684⟩,Z1563,Z2472,Z3614⟩⟩,⟨⟨⟨Z158,Z3897,Z158,Z158⟩,Z882,Z1846,(R u120 Z2910 120)⟩,⟨⟨(R u1 Z398 1),Z3973,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),(R (R Z2193 u41 41) u59 59),Z3261⟩,⟨⟨Z551,Z4047,Z551,Z551⟩,(R Z1389 u92 92),(R u101 Z2316 101),Z3437⟩,⟨⟨(R u71 Z739 71),Z4127,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1590,(R (R Z2615 u49 49) u59 59),Z3658⟩⟩,⟨⟨⟨Z189,Z3915,Z189,Z189⟩,Z945,(R u37 Z1883 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z458,Z3991,Z458,Z458⟩,Z1187,Z2227,(R u120 Z3298 120)⟩,⟨⟨Z594,Z4066,Z594,Z594⟩,Z1499,(R u126 Z2367 126),Z3479⟩,⟨⟨Z773,Z4150,Z773,Z773⟩,(R Z1627 u28 28),Z2655,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z778,Z4159,Z778,Z778⟩,(R Z1632 u28 28),Z2663⟩,⟨⟨Z260,Z3922,Z260,Z260⟩,Z954,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u121 Z3029 121)⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,(R Z1205 u56 56),Z2232,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,Z1506,Z2382,Z3509⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,Z804,Z1712,Z2806⟩,⟨⟨(R u71 Z328 71),Z3944,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z996 u28 28),Z2029,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z493,Z4017,Z493,Z493⟩,(R u121 Z1277 121),Z2255,Z3333⟩,⟨⟨(R Z651 u69 69),(R Z4091 u114 114),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u126 Z1545 126),Z2434,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z854 65),Z1813,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z361 71),Z3962,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1034,Z2147,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z529,Z4035,Z529,Z529⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2271,Z3395⟩,⟨⟨Z701,Z4114,Z701,Z701⟩,Z1571,Z2484,Z3619⟩⟩,⟨⟨⟨Z164,(R Z3902 u86 86),Z164,Z164⟩,(R (R Z915 u86 86) u114 114),Z1862,(R u121 Z2939 121)⟩,⟨⟨Z436,(R Z3980 u86 86),Z436,Z436⟩,(R u71 Z1163 71),Z2203,Z3271⟩,⟨⟨(R Z571 u28 28),Z4053,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1447,Z2329,Z3449⟩,⟨⟨(R u71 Z748 71),(R Z4134 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1597,Z2632,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,Z788,Z1652,(R u120 Z2678 120)⟩,⟨⟨Z284,Z3926,Z284,Z284⟩,Z966,(R u37 Z1910 37),(R u121 Z3039 121)⟩,⟨⟨Z478,(R Z4002 u86 86),Z478,Z478⟩,(R u120 Z1217 120),Z2236,(R u120 Z3308 120)⟩,⟨⟨(R Z621 u5 5),Z4076,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1514,Z2389,Z3515⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z808,Z1727,Z2824⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3948,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1002,(R u120 Z2056 120),(R u121 Z3144 121)⟩,⟨⟨Z500,Z4021,Z500,Z500⟩,Z1288,Z2259,Z3338⟩,⟨⟨Z664,Z4097,Z664,Z664⟩,Z1555,Z2456,Z3589⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,Z865,Z1824,(R u120 (R u118 Z2897 118) 120)⟩,⟨⟨(R u71 Z367 71),Z3966,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R Z2164 u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z540,Z4039,Z540,Z540⟩,(R (R Z1367 u25 25) u59 59),(R u37 Z2291 37),Z3425⟩,⟨⟨Z705,Z4118,Z705,Z705⟩,Z1581,(R u121 Z2529 121),Z3642⟩⟩,⟨⟨⟨Z182,Z3906,Z182,Z182⟩,Z922,Z1869,(R u121 Z2943 121)⟩,⟨⟨Z447,Z3984,Z447,Z447⟩,(R u71 Z1171 71),Z2220,(R u126 Z3291 126)⟩,⟨⟨Z577,Z4057,Z577,Z577⟩,(R Z1471 u61 61),Z2342,Z3455⟩,⟨⟨Z762,Z4140,Z762,Z762⟩,Z1604,Z2644,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,(R Z1658 u92 92),Z2682⟩,⟨⟨(R u7 Z306 7),Z3933,(R u7 Z306 7),(R u7 Z306 7)⟩,Z977,(R u37 (R u7 Z1974 7) 37),(R (R Z3077 u28 28) u59 59)⟩,⟨⟨Z482,(R Z4007 u86 86),Z482,Z482⟩,(R u120 Z1228 120),Z2241,Z3321⟩,⟨⟨Z631,Z4083,Z631,Z631⟩,Z1529,Z2411,Z3530⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z823 1),Z1753,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z338 7),Z3952,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1019,(R u121 Z2096 121),(R u126 Z3200 126)⟩,⟨⟨Z514,Z4025,Z514,Z514⟩,Z1331,Z2263,Z3353⟩,⟨⟨Z678,Z4104,Z678,Z678⟩,Z1559,Z2461,Z3602⟩⟩,⟨⟨⟨Z155,Z3889,Z155,Z155⟩,Z877,Z1842,(R u120 Z2903 120)⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,(R Z1098 u54 54),(R Z2169 u122 122),Z3258⟩,⟨⟨Z546,Z4043,Z546,Z546⟩,Z1384,(R u101 Z2310 101),Z3433⟩,⟨⟨Z728,Z4122,Z728,Z728⟩,Z1586,Z2601,Z3652⟩⟩,⟨⟨⟨Z186,Z3910,Z186,Z186⟩,Z935,(R u37 Z1875 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z454,Z3988,Z454,Z454⟩,Z1182,Z2224,(R u120 Z3295 120)⟩,⟨⟨Z585,Z4062,Z585,Z585⟩,Z1495,(R u126 Z2361 126),Z3465⟩,⟨⟨Z770,Z4146,Z770,Z770⟩,Z1615,Z2649,Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,Z799,(R u101 (R u65 Z1692 65) 101),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z320 71),Z3940,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z992 u28 28),(R u101 (R u71 Z2000 71) 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z486,(R (R Z4011 u86 86) u114 114),Z486,Z486⟩,(R u121 Z1270 121),Z2251,Z3328⟩,⟨⟨Z644,Z4087,Z644,Z644⟩,(R u126 Z1536 126),Z2427,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z845 65),Z1773,(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨(R u7 Z342 7),Z3957,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1023,Z2112,Z3219⟩,⟨⟨Z522,Z4029,Z522,Z522⟩,(R Z1339 u122 122),Z2267,Z3385⟩,⟨⟨Z685,(R Z4108 u114 114),Z685,Z685⟩,Z1564,Z2474,Z3615⟩⟩,⟨⟨⟨Z159,Z3898,Z159,Z159⟩,Z889,Z1847,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z415 65),(R Z3974 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),(R (R Z2194 u41 41) u59 59),Z3262⟩,⟨⟨Z555,Z4049,Z555,Z555⟩,(R Z1390 u92 92),(R u101 Z2317 101),Z3439⟩,⟨⟨(R u71 Z740 71),Z4130,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1591,(R (R Z2616 u49 49) u59 59),Z3660⟩⟩,⟨⟨⟨Z190,Z3916,Z190,Z190⟩,Z947,(R u37 Z1885 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,Z1193,Z2228,(R u120 Z3299 120)⟩,⟨⟨(R Z595 u92 92),Z4067,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1500,Z2368,Z3489⟩,⟨⟨Z774,Z4152,Z774,Z774⟩,(R Z1628 u28 28),Z2656,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z779,Z4161,Z779,Z779⟩,Z1634,Z2667⟩,⟨⟨Z261,Z3923,Z261,Z261⟩,Z958,(R u37 Z1906 37),(R u121 Z3036 121)⟩,⟨⟨Z473,(R Z3999 u86 86),Z473,Z473⟩,(R Z1206 u56 56),Z2233,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z602,Z4072,Z602,Z602⟩,Z1508,Z2383,Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,Z805,Z1723,Z2817⟩,⟨⟨(R u71 Z330 71),Z3945,(R u71 Z330 71),(R u71 Z330 71)⟩,Z997,(R Z2034 u56 56),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z496,Z4018,Z496,Z496⟩,(R u121 Z1279 121),Z2256,Z3334⟩,⟨⟨Z652,(R Z4092 u114 114),Z652,Z652⟩,(R Z1547 u86 86),Z2435,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z856 65),Z1814,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z362 71),Z3963,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1044 u5 5),Z2154,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z531,Z4036,Z531,Z531⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2273,Z3397⟩,⟨⟨Z702,Z4115,Z702,Z702⟩,Z1572,Z2485,Z3620⟩⟩,⟨⟨⟨Z178,Z3903,Z178,Z178⟩,Z917,Z1865,(R u121 Z2940 121)⟩,⟨⟨Z440,Z3981,Z440,Z440⟩,(R u71 Z1165 71),Z2217,Z3274⟩,⟨⟨(R Z572 u28 28),Z4054,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1468 u25 25),Z2330,Z3451⟩,⟨⟨(R u71 Z749 71),Z4135,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1598,Z2641,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,Z790,(R Z1654 u92 92),(R u120 Z2679 120)⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R Z3927 u114 114),(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u121 Z3040 121)⟩,⟨⟨Z479,(R Z4003 u86 86),Z479,Z479⟩,Z1225,Z2238,Z3309⟩,⟨⟨Z626,Z4078,Z626,Z626⟩,Z1517,Z2392,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,Z809,Z1728,(R Z2829 u56 56)⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,Z1008,(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨⟨Z503,Z4022,Z503,Z503⟩,(R (R Z1309 u25 25) u28 28),Z2260,Z3339⟩,⟨⟨Z671,Z4098,Z671,Z671⟩,Z1556,Z2457,Z3591⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,Z871,Z1830,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R Z2166 u122 122),Z3241⟩,⟨⟨Z541,Z4040,Z541,Z541⟩,Z1378,(R (R Z2299 u41 41) u61 61),Z3427⟩,⟨⟨(R u7 Z707 7),Z4119,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1582,(R (R Z2537 u114 114) u117 117),Z3644⟩⟩,⟨⟨⟨Z183,Z3907,Z183,Z183⟩,Z924,Z1870,(R u121 Z2944 121)⟩,⟨⟨Z451,Z3985,Z451,Z451⟩,(R u71 Z1172 71),Z2221,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z579,Z4058,Z579,Z579⟩,(R (R Z1472 u25 25) u61 61),Z2344,Z3456⟩,⟨⟨Z765,(R Z4141 u114 114),Z765,Z765⟩,Z1605,Z2645,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,Z1659,Z2683⟩,⟨⟨(R u7 Z315 7),Z3934,(R u7 Z315 7),(R u7 Z315 7)⟩,Z980,(R u101 (R u71 Z1988 71) 101),Z3084⟩,⟨⟨Z483,(R Z4008 u86 86),Z483,Z483⟩,(R Z1229 u86 86),Z2242,Z3322⟩,⟨⟨Z635,Z4084,Z635,Z635⟩,(R u126 Z1530 126),Z2414,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z833 u25 25) u49 49),(R (R Z1761 u102 102) u114 114),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z339 7),Z3953,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1020 u92 92),(R u121 Z2100 121),(R u126 (R u118 Z3204 118) 126)⟩,⟨⟨Z515,Z4026,Z515,Z515⟩,(R (R Z1336 u92 92) u122 122),Z2264,Z3359⟩,⟨⟨Z679,Z4105,Z679,Z679⟩,Z1560,Z2462,Z3610⟩⟩,⟨⟨⟨Z156,Z3895,Z156,Z156⟩,Z879,Z1843,(R u120 Z2904 120)⟩,⟨⟨Z387,Z3971,Z387,Z387⟩,(R Z1100 u54 54),Z2170,Z3259⟩,⟨⟨Z547,(R Z4044 u114 114),Z547,Z547⟩,Z1385,(R u101 Z2311 101),Z3434⟩,⟨⟨(R u71 Z733 71),Z4123,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1588,Z2604,Z3654⟩⟩,⟨⟨⟨Z187,Z3913,Z187,Z187⟩,Z940,(R u37 Z1879 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z455,Z3989,Z455,Z455⟩,Z1183,Z2225,Z3296⟩,⟨⟨Z590,Z4064,Z590,Z590⟩,Z1496,Z2362,Z3467⟩,⟨⟨Z771,(R Z4147 u114 114),Z771,Z771⟩,Z1616,Z2650,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3791,(R u1 Z36 1),(R u1 Z36 1)⟩,Z801,(R u101 (R u65 Z1698 65) 101),Z2693⟩,⟨⟨(R u71 Z321 71),(R Z3941 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,Z993,Z2011,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z487,(R Z4012 u86 86),Z487,Z487⟩,(R u121 Z1271 121),Z2252,Z3329⟩,⟨⟨(R Z646 u69 69),Z4088,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1538,Z2430,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z847 65),Z1787,(R u120 (R u118 Z2887 118) 120)⟩,⟨⟨(R u7 Z343 7),Z3959,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1025,Z2117,Z3220⟩,⟨⟨Z523,Z4031,Z523,Z523⟩,(R (R Z1340 u92 92) u122 122),Z2268,Z3386⟩,⟨⟨Z690,Z4109,Z690,Z690⟩,Z1565,Z2479,Z3616⟩⟩,⟨⟨⟨Z160,Z3899,Z160,Z160⟩,Z892,Z1848,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z418 65),Z3975,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1145 7),(R Z2195 u59 59),Z3263⟩,⟨⟨Z568,Z4050,Z568,Z568⟩,(R Z1391 u92 92),(R u101 Z2320 101),Z3443⟩,⟨⟨(R u71 Z742 71),Z4131,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1592,(R (R Z2618 u49 49) u59 59),Z3663⟩⟩,⟨⟨⟨Z191,Z3919,Z191,Z191⟩,Z948,(R u37 (R Z1888 u5 5) 37),(R u121 Z3026 121)⟩,⟨⟨Z467,(R Z3993 u114 114),Z467,Z467⟩,Z1194,Z2229,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z596 u92 92),Z4068,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1501,(R u126 Z2371 126),Z3501⟩,⟨⟨Z775,(R Z4153 u114 114),Z775,Z775⟩,(R Z1629 u28 28),Z2657,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z785,Z4166,Z785,Z785⟩,Z1647,(R Z2668 u56 56)⟩,⟨⟨Z264,Z3924,Z264,Z264⟩,Z961,(R u37 Z1907 37),(R u121 Z3037 121)⟩,⟨⟨Z476,(R Z4000 u86 86),Z476,Z476⟩,Z1213,Z2234,(R u126 Z3306 126)⟩,⟨⟨Z605,(R Z4073 u114 114),Z605,Z605⟩,Z1511,Z2385,Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,Z806,Z1724,Z2819⟩,⟨⟨(R u71 Z331 71),Z3946,(R u71 Z331 71),(R u71 Z331 71)⟩,Z999,(R Z2035 u56 56),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z497,Z4019,Z497,Z497⟩,(R u121 Z1280 121),Z2257,Z3335⟩,⟨⟨Z656,Z4093,Z656,Z656⟩,Z1553,Z2436,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z859,Z1817,(R u120 Z2894 120)⟩,⟨⟨(R u71 Z365 71),Z3964,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1046 u5 5),Z2156,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z535,Z4037,Z535,Z535⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2274,Z3413⟩,⟨⟨Z703,Z4116,Z703,Z703⟩,Z1579,Z2486,Z3632⟩⟩,⟨⟨⟨Z179,Z3904,Z179,Z179⟩,Z919,Z1867,(R u121 Z2941 121)⟩,⟨⟨Z441,Z3982,Z441,Z441⟩,(R u71 Z1167 71),Z2218,Z3283⟩,⟨⟨Z573,Z4055,Z573,Z573⟩,(R (R Z1469 u25 25) u61 61),Z2333,Z3452⟩,⟨⟨(R u71 Z751 71),Z4137,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1600,Z2642,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z791,(R Z1655 u92 92),(R u120 Z2680 120)⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z3928 u114 114),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u121 Z3041 121)⟩,⟨⟨Z480,(R Z4004 u86 86),Z480,Z480⟩,(R u120 Z1226 120),Z2239,Z3317⟩,⟨⟨Z628,Z4079,Z628,Z628⟩,(R Z1525 u62 62),Z2408,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z810,Z1733,(R Z2830 u56 56)⟩,⟨⟨(R u7 Z335 7),Z3950,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1017 u92 92),(R Z2059 u102 102),(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨Z509,Z4023,Z509,Z509⟩,Z1319,Z2261,Z3341⟩,⟨⟨Z673,Z4102,Z673,Z673⟩,Z1557,Z2458,Z3593⟩⟩,⟨⟨⟨Z153,Z3885,Z153,Z153⟩,Z875,Z1831,(R u120 (R u118 Z2900 118) 120)⟩,⟨⟨(R u71 Z369 71),Z3968,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1079,(R Z2167 u122 122),Z3247⟩,⟨⟨Z544,Z4041,Z544,Z544⟩,Z1379,(R u101 Z2304 101),Z3430⟩,⟨⟨(R u7 Z716 7),(R Z4120 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1584,(R (R Z2564 u49 49) u54 54),Z3645⟩⟩,⟨⟨⟨Z184,Z3908,Z184,Z184⟩,Z926,(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z452,Z3986,Z452,Z452⟩,(R u71 Z1174 71),Z2222,(R u126 Z3293 126)⟩,⟨⟨Z581,(R Z4059 u114 114),Z581,Z581⟩,(R (R Z1473 u25 25) u61 61),(R Z2354 u62 62),Z3458⟩,⟨⟨Z768,Z4142,Z768,Z768⟩,Z1606,Z2646,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,Z797,(R u37 (R u1 Z1666 1) 37),(R u120 Z2690 120)⟩,⟨⟨(R u7 Z316 7),Z3938,(R u7 Z316 7),(R u7 Z316 7)⟩,Z982,(R u101 (R u71 Z1997 71) 101),Z3086⟩,⟨⟨Z484,(R Z4009 u86 86),Z484,Z484⟩,(R u121 Z1265 121),Z2243,Z3323⟩,⟨⟨Z637,Z4085,Z637,Z637⟩,Z1532,Z2420,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z840 65),(R (R Z1763 u102 102) u114 114),Z2850⟩,⟨⟨(R u7 Z340 7),(R Z3954 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1021 u92 92),(R u121 Z2102 121),(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨Z519,Z4027,Z519,Z519⟩,(R (R Z1337 u92 92) u122 122),Z2265,Z3382⟩,⟨⟨Z681,Z4106,Z681,Z681⟩,Z1562,Z2468,Z3613⟩⟩,⟨⟨⟨Z157,Z3896,Z157,Z157⟩,Z880,Z1845,(R u120 Z2905 120)⟩,⟨⟨(R u1 Z392 1),Z3972,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1102 u54 54),(R (R Z2191 u41 41) u59 59),Z3260⟩,⟨⟨Z548,Z4045,Z548,Z548⟩,(R Z1388 u92 92),(R u101 Z2313 101),Z3436⟩,⟨⟨(R u71 Z736 71),Z4126,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1589,Z2613,Z3656⟩⟩,⟨⟨⟨Z188,Z3914,Z188,Z188⟩,Z944,(R u37 Z1880 37),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z456,Z3990,Z456,Z456⟩,Z1184,Z2226,Z3297⟩,⟨⟨(R Z593 u92 92),Z4065,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1498,(R u126 Z2365 126),Z3469⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1626,Z2651,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3792,(R u1 Z37 1),(R u1 Z37 1)⟩,Z802,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z322 71),Z3942,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z994 u28 28),Z2022,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z488,(R Z4014 u86 86),Z488,Z488⟩,(R u121 Z1274 121),Z2253,Z3330⟩,⟨⟨(R Z647 u69 69),Z4089,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u126 Z1539 126),Z2432,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z849 65),Z1788,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨(R u7 Z344 7),Z3960,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1028,(R u58 Z2136 58),Z3221⟩,⟨⟨Z525,Z4033,Z525,Z525⟩,Z1341,Z2269,Z3388⟩,⟨⟨Z695,Z4111,Z695,Z695⟩,Z1566,Z2482,Z3617⟩⟩,⟨⟨⟨Z161,Z3900,Z161,Z161⟩,Z904,Z1859,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z424 65),Z3977,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1148 7),Z2200,Z3264⟩,⟨⟨(R Z569 u28 28),Z4051,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1392 u92 92),(R u101 Z2322 101),Z3445⟩,⟨⟨(R u71 Z745 71),Z4132,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1594,(R Z2619 u59 59),Z3665⟩⟩,⟨⟨⟨Z247,Z3920,Z247,Z247⟩,Z950,(R u101 Z1895 101),(R u121 Z3027 121)⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,Z1196,Z2230,(R u126 Z3302 126)⟩,⟨⟨(R Z597 u92 92),Z4069,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1502,(R u126 Z2374 126),Z3506⟩,⟨⟨Z776,(R Z4155 u114 114),Z776,Z776⟩,Z1630,Z2661,Z3743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2197784 ok2197784)
