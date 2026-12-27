import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2472778 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 102265856147496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 1695949) (lf 136904768684216)) (node (node (lf 9961593105864873607174) (lf 131953878499386) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 15101272217) (lf 3178773)) (node (node (lf 101715094462613) (lf 139653278580836) (lf 101715094462613) (lf 101715094462613)) (lf 1414164371881812010) (lf 130857454854342) (lf 3260747)) (node (lf 106113677910173) (lf 105015911309487) (lf 68726792429613) (lf 10470088732))) (node (node (node (lf 11074117765) (lf 109962706092076) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 909391) (lf 17114833145)) (node (node (lf 82209907429036952849055752) (lf 15033172035) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695639569) (lf 12839492372788972978204) (lf 3227943)) (node (lf 10404368998033204142098) (lf 33539064504349) (lf 62129454227529) (lf 3318163)) (node (lf 2886000675) (lf 1441187618913386528) (lf 130307497500845) (lf 15033491552))) (node (node (node (lf 22541666164741) (lf 1695796) (lf 22541666164741) (lf 22541666164741)) (lf 102816082649251) (lf 132506252353681) (lf 16711950529)) (node (node (lf 29139004465171) (lf 139651399532616) (lf 29139004465171) (lf 29139004465171)) (lf 33538661720085) (lf 69825364418591) (lf 3473717)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 136904835915945) (lf 3309933)) (node (lf 55528894341157) (lf 125907571875973) (lf 140203907735783) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 6936768500368374268044) (lf 1540279456911376406) (lf 3482023)) (node (node (lf 47832447049751) (lf 15301640278) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552431766) (lf 130307766132933) (lf 3473729)) (node (lf 12819095703) (lf 35738356211743) (lf 7315742763) (lf 3506553)) (node (lf 30239724216359) (lf 57729796874249) (lf 16175177961) (lf 100066027552796)))) (node (node (node (node (lf 10872733828) (lf 11274993704) (lf 10872733828) (lf 10872733828)) (lf 26940786663461) (lf 6241787981) (lf 16980484317)) (node (node (lf 1695889) (lf 109964048269376) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 136904298930377) (lf 3375385)) (node (node (lf 119307280507017) (lf 139653412798566) (lf 119307280507017) (lf 119307280507017)) (lf 105015911211163) (lf 1071984270166769830) (lf 3244369)) (node (lf 88521223381137) (lf 140200551866527) (lf 132507057873069) (lf 425991))) (node (node (node (lf 13221798021) (lf 125355869110316) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 1958095) (lf 17114800369)) (node (node (lf 10805715081) (lf 16643981379) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 16980353229) (lf 3424553)) (node (lf 1286173) (lf 35738221977629) (lf 57731139051561) (lf 3473761)) (node (lf 93469629776035) (lf 12953559225) (lf 9298240007368015970476) (lf 16107044871))) (node (node (node (lf 40133852274697) (lf 15435874356) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 8855446076609906966672) (lf 1144050660901912768)) (node (node (lf 29139004465157) (lf 15301640271) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 1843297) (lf 3424567)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 132506789388457) (lf 3375473)) (node (lf 125905692565667) (lf 1026932878649892996) (lf 8855513644349823500462) (lf 13892780056))) (node (node (node (lf 7379454313395251101828) (lf 136351656640566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488437388) (lf 53332287348809) (lf 3211529)) (node (node (lf 86871620378758) (lf 16912449622) (lf 86871620378758) (lf 86871620378758)) (lf 136902151184567) (lf 1062977070777794724) (lf 3178821)) (node (lf 53328528793625) (lf 69823216705591) (lf 15906726059) (lf 3391869)) (node (lf 56628540203047) (lf 99135754527527676485861384) (lf 1024121) (lf 13892812828)))) (node (node (node (node (lf 4630585349) (lf 131952670539816) (lf 4630585349) (lf 4630585349)) (lf 10920688686960707141640) (lf 15906513101) (lf 2089087)) (node (node (lf 1695903) (lf 125357211287616) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 6376104027) (lf 3490073)) (node (node (lf 7969822190145161576596) (lf 138555109113976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366643761306) (lf 57731273498697) (lf 3473751)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 139104396091621) (lf 12482723847))) (node (node (node (lf 188423) (lf 138550008840236) (lf 188423) (lf 188423)) (lf 32438747504683) (lf 62128917192777) (lf 16980582641)) (node (node (lf 14027071633) (lf 13893173320) (lf 14027071633) (lf 14027071633)) (lf 132503030833321) (lf 1135030266232406172) (lf 3195179)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 66527500509225) (lf 3391845)) (node (lf 55528088969251) (lf 581699) (lf 69826572574823) (lf 16912449543))) (node (node (node (lf 79791760533807327459983364) (lf 17046683700) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 90671650296583557193433100) (lf 1810629) (lf 3227907)) (node (node (lf 10268876933) (lf 16107823216) (lf 10268876933) (lf 10268876933)) (lf 170427993604118) (lf 12986944728738600517712) (lf 3359035)) (node (lf 6375596055) (lf 1135012671898730652) (lf 136905372803273) (lf 3482023)) (node (lf 125905692565637) (lf 98531217785703672605851654) (lf 62129856716849) (lf 126454038577176))) (node (node (node (lf 86321394720901) (lf 12482797626) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 48934106505241) (lf 3162383)) (node (node (lf 18143619768329) (lf 131956428636256) (lf 18143619768329) (lf 18143619768329)) (lf 106115288604825) (lf 1892455) (lf 3375433)) (node (lf 35736342732817) (lf 69823216672799) (lf 62129722712165) (lf 3359103)) (node (lf 96218610196643) (lf 8560262142083443769540) (lf 1024053) (lf 126454307012636)))) (node (node (node (node (lf 10000343173) (lf 11543150636) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331913224) (lf 8707854109071898083468) (lf 210015244501054)) (node (node (lf 3288473613) (lf 138551351017536) (lf 3288473613) (lf 3288473613)) (lf 35737416605713) (lf 53332555816989) (lf 3391773)) (node (lf 1269787) (lf 35738222026797) (lf 62129454243881) (lf 3490139)) (node (lf 8265006124671624741008) (lf 1441187619047702576) (lf 139104396091565) (lf 13422362631))) (node (node (node (lf 1237127) (lf 12885426228) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 101553310987325458780586000) (lf 16980517057)) (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 69825498701911) (lf 3522861)) (node (lf 121506840682651) (lf 68723570745373) (lf 128108608659625) (lf 3506535)) (node (lf 29139809902597) (lf 13758963909) (lf 69826438324271) (lf 85772107743256))) (node (node (node (lf 92919001325701) (lf 109963377180726) (lf 92919001325701) (lf 92919001325701)) (lf 103915460059301) (lf 120960776175764) (lf 3318163)) (node (node (lf 47830433718291) (lf 16913129596) (lf 47830433718291) (lf 47830433718291)) (lf 855785096552431766) (lf 15101305041) (lf 3350935)) (node (lf 12819112095) (lf 35738356244527) (lf 8855486620552901755048) (lf 3375481)) (node (lf 1026915284316102788) (lf 126457663250566) (lf 13577312605488242360368) (lf 139648178307096))) (node (node (node (lf 112711552966797) (lf 12482953274) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 66526963769369) (lf 3293455)) (node (node (lf 10330573015638421454856) (lf 126459138850916) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 864792845495894168) (lf 1612349146718330950) (lf 3539273)) (node (lf 53328528744465) (lf 140200686117051) (lf 62129722662957) (lf 3473791)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 16712016089) (lf 139648446742556))))) (node (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 1925325) (lf 2072701)) (node (node (lf 1187975) (lf 136351925076026) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 16711885001) (lf 3227927)) (node (node (lf 119307280507029) (lf 131956831289446) (lf 119307280507029) (lf 119307280507029)) (lf 1414164371881811994) (lf 130857454854310) (lf 3293515)) (node (lf 123705863954589) (lf 105015911309471) (lf 110016824868412175078228012) (lf 11274616839))) (node (node (node (lf 13221601413) (lf 13892943916) (lf 13221601413) (lf 13221601413)) (lf 128104447385737) (lf 1712335) (lf 17114833137)) (node (node (lf 9731940489) (lf 15301640259) (lf 9731940489) (lf 9731940489)) (lf 62126769446929) (lf 15101305037) (lf 3309863)) (node (lf 102815008792731) (lf 68723570860085) (lf 62129454227497) (lf 3375457)) (node (lf 11208532131) (lf 12953575613) (lf 139104127393965) (lf 15301640199))) (node (node (node (lf 40133852209157) (lf 704564) (lf 40133852209157) (lf 40133852209157)) (lf 129204361715875) (lf 8855446076609906966728) (lf 16175079617)) (node (node (lf 15944596496389) (lf 1695830) (lf 15944596496389) (lf 15944596496389)) (lf 4094074917) (lf 105785658223678075989245982) (lf 3506485)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 128108608430249) (lf 3285391)) (node (lf 88255274378863047984037892) (lf 15369609413) (lf 140203773485287) (lf 102264782405656))) (node (node (node (lf 110512261177481) (lf 125356540198966) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488486564) (lf 12617996333166656798742) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 15435874390) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465886920854) (lf 128108474179749) (lf 3506497)) (node (lf 1318945) (lf 69823350956087) (lf 7449960491) (lf 3539321)) (node (lf 56628003282983) (lf 99135754527527676485877828) (lf 16175177937) (lf 102265050841116)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 57727112241189) (lf 7315529805) (lf 16980484285)) (node (node (lf 1302663) (lf 13893107776) (lf 1302663) (lf 1302663)) (lf 35737416622125) (lf 136904298930329) (lf 3408153)) (node (node (lf 119309428007063) (lf 136355548954736) (lf 119309428007063) (lf 119309428007063)) (lf 104466222637226) (lf 130857387475110) (lf 3342673)) (node (lf 123705863938201) (lf 140200551833775) (lf 139104127639781) (lf 1105972))) (node (node (node (lf 7231862348606289805445) (lf 126455380754476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123400) (lf 1712209) (lf 17114800353)) (node (node (lf 11879456905) (lf 16912449603) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 14832738461) (lf 3457321)) (node (lf 18143888236565) (lf 68723839311925) (lf 66528037642313) (lf 3490145)) (node (lf 1351717) (lf 12953559217) (lf 1957999) (lf 16107233392))) (node (node (node (lf 40134926016521) (lf 16107044916) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064430763) (lf 8855446076609906933904) (lf 3162371)) (node (node (lf 10182728842672787832836) (lf 15302516836) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1499191) (lf 53332690051153) (lf 3473719)) (node (lf 2214846491) (lf 139100905906333) (lf 136904835899593) (lf 3408241)) (node (lf 95119098552453) (lf 1630279) (lf 9372026984762365821102) (lf 10201251864))) (node (node (node (lf 24740957921293) (lf 138550679928886) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 66526963769431) (lf 3260681)) (node (node (lf 100066162565254) (lf 17046683734) (lf 100066162565254) (lf 100066162565254)) (lf 101717107875993) (lf 127558718357668) (lf 3227973)) (node (lf 53330676293663) (lf 69823216705583) (lf 16040943787) (lf 3416479)) (node (lf 88858040197222780681601030) (lf 119310502125705) (lf 991333) (lf 10469687324)))) (node (node (node (node (lf 1409392645) (lf 136350717116456) (lf 1409392645) (lf 1409392645)) (lf 10920940892388331929636) (lf 15906480325) (lf 69826438225983)) (node (node (lf 1695919) (lf 126456722931776) (lf 1695919) (lf 1695919)) (lf 62126769446959) (lf 1558297154291458074) (lf 3522841)) (node (node (lf 7969822186296669536392) (lf 139654620758136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466155389082) (lf 57731273498665) (lf 3490135)) (node (lf 123705863905425) (lf 1581121) (lf 132507057823949) (lf 12483354682))) (node (node (node (lf 319495) (lf 139649520484396) (lf 319495) (lf 319495)) (lf 32438613270563) (lf 53331750363153) (lf 16980582625)) (node (node (lf 14027202705) (lf 13422477384) (lf 14027202705) (lf 14027202705)) (lf 106114751766673) (lf 1826911) (lf 3244331)) (node (lf 85837127663781805736230924) (lf 33538661785629) (lf 132506789404901) (lf 3359079)) (node (lf 29140078338083) (lf 1613893) (lf 62129856897071) (lf 16912539772))) (node (node (node (lf 79791760605864921497911300) (lf 102266795671606) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307651620) (lf 1810581) (lf 3252619)) (node (node (lf 10537312389) (lf 16643981391) (lf 10537312389) (lf 10537312389)) (lf 105015777091751) (lf 12986944728738600517664) (lf 3391803)) (node (lf 6375858207) (lf 1135012671898615964) (lf 136905372803241) (lf 3506545)) (node (lf 774711505958748292) (lf 98531217821735768159698950) (lf 13577312605488510992464) (lf 131951596797976))) (node (node (node (lf 95117487743109) (lf 109963645616186) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 66526426882073) (lf 3211535)) (node (node (lf 10330320810210796666888) (lf 136354475212896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136902151184553) (lf 61029942616103) (lf 3424585)) (node (lf 53328528777233) (lf 106115691405495) (lf 68727060930667) (lf 3383707)) (node (lf 100616656707747) (lf 7969930299079227113608) (lf 827445) (lf 131951865233436)))) (node (node (node (node (lf 11074084997) (lf 100067101294636) (lf 11074084997) (lf 11074084997)) (lf 101716168335525) (lf 663631) (lf 1720444884026638398)) (node (node (lf 2214731785) (lf 139650862661696) (lf 2214731785) (lf 2214731785)) (lf 62126769446957) (lf 68725987057741) (lf 3522845)) (node (lf 32437673631771) (lf 35738222026781) (lf 66527500755017) (lf 3178845)) (node (lf 1335331) (lf 1441187619047702560) (lf 132507057627309) (lf 13422878792))) (node (node (node (lf 1368199) (lf 548916) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 101553901283135817486237712) (lf 16980385985)) (node (node (lf 1220629) (lf 131954818023496) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 53332690001951) (lf 3178801)) (node (lf 86322065875085) (lf 106115557187757) (lf 132506789404873) (lf 3539303)) (node (lf 55528894308389) (lf 125907840344261) (lf 69826438291503) (lf 92369177608216))) (node (node (node (lf 110511187370117) (lf 12214460470) (lf 110511187370117) (lf 110511187370117)) (lf 130303739125925) (lf 52232641372183) (lf 3326211)) (node (node (lf 47830836387863) (lf 17046683727) (lf 47830836387863) (lf 47830836387863)) (lf 104465954168998) (lf 8302034753247350751392) (lf 3375425)) (node (lf 10671579287) (lf 35738356244511) (lf 9150666052579047833768) (lf 3424633)) (node (lf 1368103) (lf 1646665) (lf 13577312604388730732592) (lf 92369446043676))) (node (node (node (lf 918820095555379332) (lf 123157785346106) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 66526426767385) (lf 3326223)) (node (node (lf 10330573015638421438472) (lf 131956697071716) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1116998273120780456) (lf 1612349146718330918) (lf 3162443)) (node (lf 53330676293657) (lf 106115691372719) (lf 68727060930637) (lf 3506559)) (node (lf 100617059360931) (lf 8560262142083443753096) (lf 16712016057) (lf 94569274638376))))) (node (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 1925327) (lf 68726792364093)) (node (node (lf 1302673) (lf 138550948364346) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 14564270233) (lf 3277079)) (node (node (lf 101715631349911) (lf 136354877866086) (lf 101715631349911) (lf 101715631349911)) (lf 1414164371814563866) (lf 1071984270166769830) (lf 3342667)) (node (lf 106113677910169) (lf 140200551866551) (lf 132507057873125) (lf 11275395112))) (node (node (node (lf 11074183301) (lf 11543429164) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 1695943) (lf 17114833121)) (node (node (lf 10805715085) (lf 15435874371) (lf 10805715085) (lf 10805715085)) (lf 91882494582086001678942224) (lf 16980386013) (lf 3375401)) (node (lf 10604478619) (lf 33539064438813) (lf 66527500738633) (lf 3408225)) (node (lf 11476967587) (lf 12953575609) (lf 9298240007368016167116) (lf 15301927012))) (node (node (node (lf 40134925950981) (lf 15033172020) (lf 40134925950981) (lf 40134925950981)) (lf 129205167022243) (lf 8265082710607389065360) (lf 1144052860462170336)) (node (node (lf 29139004497941) (lf 15033172047) (lf 29139004497941) (lf 29139004497941)) (lf 4094074901) (lf 123160269275294) (lf 3522869)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 136905372803301) (lf 3309935)) (node (lf 95119098552483) (lf 13758931077) (lf 131407411994799) (lf 105563317338136))) (node (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486540) (lf 1540282755446259734) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 16107044950) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719529) (lf 129757943210180) (lf 3522881)) (node (lf 35736342749213) (lf 69823350956079) (lf 1630363545496281130) (lf 3187075)) (node (lf 56628540153895) (lf 99135754527523827993837576) (lf 16175177905) (lf 105563585773596)))) (node (node (node (node (lf 1409359877) (lf 125355600674856) (lf 1409359877) (lf 1409359877)) (lf 57727649128487) (lf 7315497029) (lf 16980353213)) (node (node (lf 1433735) (lf 12885606464) (lf 1433735) (lf 1433735)) (lf 62125695688749) (lf 136903761928345) (lf 3424537)) (node (node (lf 6789122479188201341064) (lf 138554572243056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222637210) (lf 1908841) (lf 3359063)) (node (lf 106113677893777) (lf 140200551833759) (lf 130307900350637) (lf 12214255623))) (node (node (node (lf 1105927) (lf 131952938975276) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 53331750395977) (lf 17114800321)) (node (node (lf 14026940553) (lf 17046683715) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 16980353181) (lf 3506473)) (node (lf 15944730714125) (lf 35738221912093) (lf 66528037642281) (lf 3514795)) (node (lf 24741763391523) (lf 7121298999747529801888) (lf 62129856929895) (lf 16643981319))) (node (node (node (lf 40134926082057) (lf 16643981364) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 1810649) (lf 3187075)) (node (node (lf 86321931657349) (lf 15436734566) (lf 86321931657349) (lf 86321931657349)) (lf 170428463505446) (lf 53332689952801) (lf 3506487)) (node (lf 4228128799) (lf 864795044787617948) (lf 136904835899561) (lf 3441009)) (node (lf 125905692598437) (lf 56630687899719) (lf 9372026984762097385646) (lf 123155503644696))) (node (node (node (lf 42334217805837) (lf 139650191573046) (lf 42334217805837) (lf 42334217805837)) (lf 7449485359) (lf 53332287348761) (lf 3326217)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 129757741613220) (lf 3227975)) (node (lf 35736342732825) (lf 69823216705567) (lf 130857723322538) (lf 3473789)) (node (lf 88859811084653856798556166) (lf 128106595131529) (lf 991285) (lf 123155772080156)))) (node (node (node (node (lf 4630683653) (lf 138549740404776) (lf 4630683653) (lf 4630683653)) (lf 10920940888539839889416) (lf 13758931085) (lf 210015244632158)) (node (node (lf 927837191354318982) (lf 131954281152576) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605737) (lf 1810525) (lf 3195163)) (node (node (lf 7969822190145161576584) (lf 139654889193596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 66528037642343) (lf 3539287)) (node (lf 123708011454617) (lf 35738356260913) (lf 132507057823917) (lf 12886007872))) (node (node (node (lf 581639) (lf 12214255668) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 62127843385361) (lf 16980582593)) (node (node (lf 7674638256168252833928) (lf 123158724870216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 53332690034775) (lf 3309867)) (node (lf 88521223397525) (lf 68723570810925) (lf 136904835916005) (lf 3424615)) (node (lf 29140078370853) (lf 11953832472922519257092) (lf 69826572574767) (lf 17046683655))) (node (node (node (lf 84122371432581) (lf 105565330604086) (lf 84122371432581) (lf 84122371432581)) (lf 90673421238059478307602444) (lf 1613973) (lf 3285391)) (node (node (lf 85772108734596) (lf 16644694136) (lf 85772108734596) (lf 85772108734596)) (lf 105015777091735) (lf 12986944728738332016672) (lf 3440955)) (node (lf 10805829787) (lf 1564735) (lf 136904835670185) (lf 3539313)) (node (lf 1026915284316102818) (lf 113263121064070) (lf 13577312605488510992432) (lf 136349643374616))) (node (node (node (lf 95118293082253) (lf 12482895930) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 66526963769417) (lf 3244303)) (node (node (lf 10330573015638421454868) (lf 138553498501216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 136902151184537) (lf 57731273252903) (lf 3457353)) (node (lf 53330676293661) (lf 106115691405487) (lf 62129722712109) (lf 3408255)) (node (lf 127004935774371) (lf 8560226109437932765320) (lf 2039929) (lf 136349911810076)))) (node (node (node (node (lf 13221568645) (lf 102266124582956) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 647239) (lf 17114718399)) (node (node (lf 5435957257) (lf 13422362691) (lf 5435957257) (lf 5435957257)) (lf 35737416572945) (lf 53332555702301) (lf 3178789)) (node (lf 32437539397651) (lf 68723839311931) (lf 66527500754985) (lf 3277149)) (node (lf 2617548835) (lf 11806208975238779502624) (lf 139104127590605) (lf 704519))) (node (node (node (lf 1630343) (lf 13422362676) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 132505178579089) (lf 16712081633)) (node (node (lf 15944596496403) (lf 136352864600136) (lf 15944596496403) (lf 15944596496403)) (lf 8855301943827497320592) (lf 69825498701855) (lf 3375413)) (node (lf 103914386186389) (lf 106115557187741) (lf 132506789404841) (lf 3441003)) (node (lf 55528088969221) (lf 15369576645) (lf 110621361574202983892762670) (lf 94568200896536))) (node (node (node (lf 110512261111941) (lf 13893025846) (lf 110512261111941) (lf 110512261111941)) (lf 130304812884133) (lf 1540282755513507910) (lf 3350935)) (node (node (lf 47832447000599) (lf 17047347326) (lf 47832447000599) (lf 47832447000599)) (lf 104465954168982) (lf 1876069) (lf 3408193)) (node (lf 12819095707) (lf 69823350956091) (lf 1925227) (lf 3449251)) (node (lf 30239321546787) (lf 44535120453641) (lf 16175194349) (lf 94568469331996))) (node (node (node (lf 918828891648401540) (lf 125356808634426) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 15101272265) (lf 3457297)) (node (node (lf 88520954929301) (lf 136354743648356) (lf 88520954929301) (lf 88520954929301)) (lf 1116998273120665752) (lf 1612345848116068390) (lf 3195211)) (node (lf 53330676293649) (lf 106115691372703) (lf 68727060930605) (lf 3539327)) (node (lf 127005875298467) (lf 876635) (lf 16711884985) (lf 11274715176))))) (node (node (node (node (node (lf 1335431) (lf 13892911144) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 15705161932) (lf 1711436585126035516)) (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 16711884953) (lf 3293463)) (node (node (lf 119307817394327) (lf 138553901154406) (lf 119307817394327) (lf 119307817394327)) (lf 105016045559979) (lf 127558852591782) (lf 3178833)) (node (lf 123705863954585) (lf 140200551866543) (lf 139104396091627) (lf 11543830572))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123428) (lf 1827023) (lf 17114833089)) (node (node (lf 11879456909) (lf 16107044931) (lf 11879456909) (lf 11879456909)) (lf 97318524526761) (lf 15101304989) (lf 3408169)) (node (lf 12483543195) (lf 35738221977645) (lf 66527500738601) (lf 3440993)) (node (lf 11476983971) (lf 12953575601) (lf 8855504637150434525356) (lf 15436144742))) (node (node (node (lf 22541666230281) (lf 15301640244) (lf 22541666230281) (lf 22541666230281)) (lf 837765199746654370) (lf 8855378520966094717072) (lf 1144052859925168320)) (node (node (lf 29138736029701) (lf 15034081376) (lf 29138736029701) (lf 29138736029701)) (lf 3557072917) (lf 139652943691934) (lf 3359031)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 132506789388489) (lf 3342703)) (node (lf 125905424130211) (lf 15369543813) (lf 9372026984762366017742) (lf 109961363914776))) (node (node (node (lf 6198790635083801870468) (lf 131953610063926) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709974640019669132) (lf 1777753) (lf 3178761)) (node (node (lf 100615985504407) (lf 16643981398) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 129757943210148) (lf 3547567)) (node (lf 53328528793629) (lf 69823350956063) (lf 16040960235) (lf 3219847)) (node (lf 56628540137507) (lf 99135754527527676485877768) (lf 8892402629997261095088) (lf 109961632350236)))) (node (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (lf 57727112241161) (lf 7315628109) (lf 139104060407996)) (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 1117015867454455960) (lf 3473689)) (node (node (lf 7969714099905612644488) (lf 139654083887216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 62129454243941) (lf 3424599)) (node (lf 123705863938193) (lf 9371810785588751483038) (lf 139104127639725) (lf 12214919222))) (node (node (node (lf 73735) (lf 136350985551916) (lf 73735) (lf 73735)) (lf 1400875) (lf 62128917192781) (lf 17114734785)) (node (node (lf 11879587985) (lf 13422420040) (lf 11879587985) (lf 11879587985)) (lf 97318390276241) (lf 139103053652125) (lf 3522857)) (node (lf 51131384569877) (lf 68723839311917) (lf 62129453998121) (lf 3539297)) (node (lf 29139809902627) (lf 565315) (lf 69826572574827) (lf 16644104312))) (node (node (node (lf 79790579942186610048679940) (lf 16912449588) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 1777861) (lf 3195139)) (node (node (lf 10537345173) (lf 16107044943) (lf 10537345173) (lf 10537345173)) (lf 170428463505430) (lf 53332287299617) (lf 3522871)) (node (lf 6375612447) (lf 1135012671898730668) (lf 128108474212521) (lf 3457393)) (node (lf 125905424130181) (lf 98530627489893313900199942) (lf 1974385) (lf 125354526933016))) (node (node (node (lf 9887797112474236461060) (lf 105565599039546) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468971) (lf 66526426882121) (lf 3178765)) (node (node (lf 13745439023113) (lf 126458870415456) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297241) (lf 1062977070777794724) (lf 3342663)) (node (lf 53328528777241) (lf 69823216672815) (lf 1941613) (lf 3539325)) (node (lf 88859811120685952352403462) (lf 128107668971721) (lf 1024101) (lf 125354795368476)))) (node (node (node (node (lf 4630814725) (lf 139649252048936) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929608) (lf 15906611405) (lf 210015244632126)) (node (node (lf 1187857) (lf 136352327729216) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 68725987057755) (lf 3277083)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 62129454243913) (lf 3391835)) (node (lf 8265006124671624773776) (lf 35738356260897) (lf 139104396091597) (lf 1105987))) (node (node (node (lf 1122439) (lf 12482723892) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 62128917192721) (lf 16980517089)) (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 69825498701915) (lf 3391789)) (node (lf 88521223397517) (lf 68723570810909) (lf 128108608659657) (lf 3457383)) (node (lf 55528357437477) (lf 11953940561512599404548) (lf 69826438324327) (lf 17046757502))) (node (node (node (lf 92918464454789) (lf 12214362166) (lf 92918464454789) (lf 92918464454789)) (lf 97318390292645) (lf 14832836805) (lf 3293443)) (node (node (lf 1237015) (lf 16912449615) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 12986944727638820388896) (lf 3522875)) (node (lf 10805829783) (lf 35738356244535) (lf 9150666052579048063176) (lf 3252619)) (node (lf 1026913085091496068) (lf 1035941177416278150) (lf 13577312605488510795824) (lf 138548666662936))) (node (node (node (lf 95118293049477) (lf 13893058618) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 53332287234073) (lf 3260687)) (node (node (lf 10330573011789929414664) (lf 139653010145376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136901614182553) (lf 61029808136231) (lf 3490121)) (node (lf 35736342700049) (lf 106115691405471) (lf 68727060930661) (lf 3441023)) (node (lf 100617059377319) (lf 8560262138234951729288) (lf 206716307046488) (lf 138548935098396)))) (node (node (node (node (lf 10000375941) (lf 105564659515436) (lf 10000375941) (lf 10000375941)) (lf 128105521160359) (lf 778319) (lf 140203706269886)) (node (node (lf 5436088337) (lf 704579) (lf 5436088337) (lf 5436088337)) (lf 62126769446953) (lf 68725987057693) (lf 3211559)) (node (lf 50031738724379) (lf 33539064504365) (lf 57731273269289) (lf 3277151)) (node (lf 2885984291) (lf 1441187619047604256) (lf 139104127590573) (lf 1106006))) (node (node (node (lf 1122313) (lf 647220) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 123709085524113) (lf 16712081601)) (node (node (lf 29138736029715) (lf 138551887888456) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497287824) (lf 69825364451415) (lf 3391797)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 136904835915977) (lf 3178861)) (node (lf 29140078338053) (lf 13490495621) (lf 132507192090855) (lf 10200973336))) (node (node (node (lf 92919001391241) (lf 12214517814) (lf 92919001391241) (lf 92919001391241)) (lf 130303739076749) (lf 1540282755513507862) (lf 3449251)) (node (node (lf 47832446984211) (lf 15033172054) (lf 47832446984211) (lf 47832446984211)) (lf 101167352037526) (lf 13134568226422339960868) (lf 3440961)) (node (lf 14966579355) (lf 35738356211759) (lf 7449976939) (lf 3473785)) (node (lf 56627600613411) (lf 48933703852041) (lf 16175194345) (lf 10469408796))) (node (node (node (lf 918828892453732493) (lf 126456320278586) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226795) (lf 16711950553) (lf 3490065)) (node (node (lf 84122774184073) (lf 138553766936676) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 13208364209916567142438) (lf 3244363)) (node (lf 88521357631641) (lf 140200686117047) (lf 62129722466349) (lf 10201653272)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 136904835801273) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd5c48bc29b0731 0x20bc48589198632 0x11e43e5491b9106 0x12d4269491d88d6) (w 0x127426b491f8932 0x12ec22f4921885e 0x16cc27d492381c2 0x11b423041e983d2)) (q (w 0x79427d492581ba 0x14f40fc822a924f 0x63c0c180948a7b 0xd0418482648307) (w 0x19c43b286ba9253 0x1afa152c081054a 0x1b1c16746bb8ed6 0x432e865a9257))) (q (q (w 0x19443ab86fe8cb7 0x1b92496c00107fe 0x165c203492f8cc6 0x432986509263) (w 0x193c3b386728ca3 0x1b7a329c0010102 0x24d63ad89338eba 0x1b6c49bc7730d8d)) (q (w 0x1cca49dc2cd1273 0x17bc45b493d8ee6 0x25062f8883c927f 0x1b744a1c76b0ed1) (w 0x251e0bd839a928b 0x139a4a0c941117d 0x37445949498b2a 0x252e33286c7059e)))) (q (q (q (w 0x1976040865d0cf5 0x1d4134467b8dde 0x253e11d8008929b 0x14c33887650ccd) (w 0x64c04a40538102 0x25460e380088ccf 0x1afe35f876b0d15 0x1b124a9c4731165)) (q (w 0x1dcc36d46c58cc6 0x255e0bd839e92ab 0x1c3a4acc59d080d 0x25763bb895b8eba) (w 0x1d74364495f88be 0x183a4b0c7770d93 0x1f9c2cf8963895a 0xc5419489659042))) (q (q (w 0x259e1cf839b0536 0x5ec4b3894b0db5 0x140c45c494b86c6 0x185c0ed81e50b56) (w 0x25a63638771059a 0x5d418a832712c9 0x199436d839f0732 0xbdc402829f12d2)) (q (w 0x17b445e894b0f8e 0x252e1b185f3116e 0x18544b2c6630ef9 0x15b41d085ab0dca) (w 0x183c25c81a5062a 0x11444598009080e 0x139c27280290786 0x25624b4c79b1162))))) (q (q (q (q (w 0xa7c4b489598b16 0xbb43e3880502f6 0x22244a5885905de 0x17ec45d88c1116a) (w 0x18c431086330c6a 0x17b42f988bd116e 0x5b41d0494b9162 0x25ae25c84d292d3)) (q (w 0x25b6332870d08bd 0x13b24b7c5390a05 0x1d743ad497188a2 0x252e4a5883c92e7) (w 0x25d639a875d0eed 0x20f24bbc7730ee1 0xe7a4bcc8b70be6 0xb7c06b845f099e))) (q (q (w 0x13ec2ec885903b6 0x20142d8829f124e 0x180429a854d1172 0x19943a486db090e) (w 0x197c39a870f0ee2 0x25ee25c86190eee 0x18024bec1750739 0x22ec243897b0a1a)) (q (w 0x25ee4bc894b0c62 0x22f44bfc5ed1079 0x13b24bdc97b1303 0x15342734983878e) (w 0x25ee4bd88b2930b 0x2602367c6630d9d 0x18d44c049878c66 0x230431089809313)))) (q (q (q (w 0x22244c388b512f6 0x1d7439a497b9312 0x18544ba84fa8e6b 0x22e445985b10972) (w 0xb6c286853503b6 0x23041b188590c02 0x18c431084871176 0xd5441e85ed117a)) (q (w 0x22d44c4888912f6 0x25ee4bc894b130e 0x1b6c10982c30741 0x13ec39986650d4a) (w 0x22e440285b1053e 0x22f428685350a9a 0x17441d042c38bda 0x3d426a8615058a))) (q (q (w 0x1a2436d87230eee 0x1c3438786650cbe 0x119c45984b908be 0x35c0ed82c30c02) (w 0xd8c42c82dd05b6 0x5ec2f688bd06aa 0x1b944b286188587 0x22cc4b382c58972)) (q (w 0x230431888bb12f2 0x18cc45a817b0c42 0x17b445e86351112 0x1dc22e8c97b0f8e) (w 0xb0c2e846e592aa 0x22ec46088b51112 0x18c431086330c6a 0x25e44a585ed117a)))))) (q (q (q (q (q (w 0x185a161c97b0f8e 0xb0c41e45d18dca 0x1dc64bb87488587 0x12e44a5c5d50c2a) (w 0x115427649558b62 0x1da43b5872492cb 0x259e24386008ed3 0x1b8c395c72d0e55)) (q (w 0x24ee49d839892f7 0xb0c4a0498186c6 0x25064a283a08587 0xb3a49fc93f117d) (w 0x3741cd89879272 0x262e22784ea9313 0xb6c16f816101d1 0x19cc3b386fc931b))) (q (q (w 0x16b44c7c08107fe 0x1dcc34449918b66 0x1d22363c0f50d8e 0x57c09249938ee6) (w 0x265e49b86a4932b 0x18544ccc9770e45 0x17462e883989337 0x20e442786351099)) (q (w 0x267e15c822a933b 0xef44d0c54f09c9 0x26963c980089347 0x13924d3c7950011) (w 0xbc444b49a9877a 0xbdc42649ab85ee 0x26be1de84ea935b 0x73427549b18a9e)))) (q (q (q (w 0x1ac63b386b09367 0x1b723c3c7870011 0x18024dac2c90d76 0x1e2c00449b78a96) (w 0x26ee24281149373 0x1ada4dec7af0011 0x26fe36e86b78ed6 0xe7a34ac7670d29)) (q (w 0x12344db49c1926a 0x197e32f87269387 0x123430049c589ae 0x196632c8686938f) (w 0x1cc2343c589080d 0xaac04a47318ed6 0x1a6e331869a9393 0x272e211842507f1))) (q (q (w 0x8aa4e6c6610d81 0xb624e7c2ab03ee 0x7cc16f49d186f6 0x9e40ac809493a7) (w 0x275e0f982d893ab 0x2524e8c1f713a1 0x7cc112437786ee 0xfdc1dc844893b3)) (q (w 0x120c30049db87f2 0x277e1bf82dc93bb 0x1d7a4f0c9350741 0xbdc4b349e38cc2) (w 0x279e0fc822893cb 0x1a624f4c59109cd 0x167c27346998ed6 0x27b62c3840693d7))))) (q (q (q (q (w 0x2524f7c1c70451 0xcac41849f184fe 0xd1418649f3864e 0x27de067811293eb) (w 0x27da4fcc32b0fad 0x7dc04a49f7890e 0x155417989dc93f7 0x1cce4c9873293fb)) (q (w 0x264e11581a30459 0x20724ffc55513b9 0x27b2500c327062e 0x11ac42149ed8b2e) (w 0x28161de84589407 0xb62503c0cf021d 0xc2a504c1f70702 0xe1416e4a0b870e))) (q (q (w 0xc440ac89f0941b 0x253c18849f1861a 0x283e25c8618929f 0xc2a1bac37506ed) (w 0xe0c16e43778482 0x284e0e282249423 0x285644885911129 0xe261c383890129)) (q (w 0x101a50bc9b50741 0x183c50cc58f0b46 0xe041854a1b895a 0x287e1ab8302943b) (w 0x27aa37ec6fd07fd 0x15bc3074a21839a 0x28962d885d29447 0xc3250ec2391439)))) (q (q (q (w 0x254513c1230706 0xda41674a29943a 0x28b61948a169457 0x28be142827b0455) (w 0x28c642681bb11f9 0x28ce1f2809d07c5 0x28d62d88519124d 0x172c14382810615)) (q (w 0x150c1ea4a378ace 0x10dc2ed4a3987b2 0x12e430d4a3b8546 0x1bec1ff4a3d8b62) (w 0xefc1fb464d8c9a 0x16142724a3f80b6 0xab615680949483 0x140a521c1c709cd))) (q (q (w 0xd8c1cc4a458b7e 0x29260738094948f 0x13aa525c5bf0a01 0x26ba526c1cf078e) (w 0x17b43ef4a4f8a6e 0x192c3b2868094a3 0x8a2065c0010196 0x294e2a68681839e)) (q (w 0x7560ea800503b1 0x1d240ecc7730e19 0x16c425c85d908ba 0x129423f84588e1b) (w 0x1bec3b2866e94ab 0x10bc21b83ff00de 0xc4c0ad812480df 0x1bee19389808cdf))))))) (q (q (q (q (q (q (w 0x260628981e50425 0x295e018803305a1 0xb3252cc539044d 0x11ec2fb4a5b83ca) (w 0x14bc21883e694bb 0x298623a85f694bf 0x290a333c1870ccd 0x8fc1334a438a72)) (q (w 0x24cc3464a638686 0x299e1e084ea94cb 0x9a2348c72d0d21 0x19543804a6980f2) (w 0xc641cc465587fe 0x1c061e184ec8633 0x139a535c1f305b5 0x13407d4a6d8a72))) (q (q (w 0xd5416d4a6f82de 0x1aac3a8868e94e3 0x13410c80fb14e7 0x29de0bd8a75853e) (w 0xffa53cc16d0735 0xc6c53c46ff8dfe 0x29ee21884d694f3 0xe7c53ec9330de5)) (q (w 0x29fe218817b07d2 0xe7c499c9330d51 0x18cc47b4a818432 0x2a1629984e69507) (w 0x862354c75d0d51 0x27842fb4a879266 0xb6a544c17513c3 0x9d41254a8b83f2)))) (q (q (q (w 0x1c1c3b2867084eb 0x19843554a8d8102 0x278e4f186aa8cc3 0x296a547c07904cd) (w 0x24aa548c6df0d92 0x13e2332c66501ba 0x1afc07d492b879a 0x19cc04046bf8592)) (q (w 0x2a4e14d89e08ce7 0x1a32331c6630d25 0x11dc53746938eba 0x2a5623b8a7a94df) (w 0x1a36346875d0e4e 0xb3a54bc3cd09f9 0x7cc4c64a9981ba 0x1aae4e686aa9537))) (q (q (w 0xfda4e6c9391531 0x2a76246855500ca 0x10c42fb89c50eb5 0x2a7e2f68850938b) (w 0x1162550c43307cd 0x2402551c4a708fa 0x148c10c4aa58bde 0x17c448a4aa78376)) (q (w 0x18042a886469553 0x2aae2f888508aa3 0xffa49cc9390735 0xcac44d47058e0a) (w 0x2abe49e86a4955b 0x1c3a4e8c2e513a1 0x1c3e269865f8cbe 0x1174558c1d90de1))))) (q (q (q (q (w 0x145c1e68ab387c6 0x2ade2e08500956b 0x1d3255cc0d708c1 0x1baa3adc75b0eba) (w 0x6240a446eb8eae 0x12d422e4abb80ea 0x2afe11d81a8957b 0x922560c1cf09cd)) (q (w 0x1e4c04a4ac38ad6 0x2b1e2a384e4958b 0x23ea564c4310bb5 0x2d22c0c5810afa) (w 0x7643ac4acb80be 0xe2c1c68094959b 0x272615b89c8959f 0x2b46402851d1171))) (q (q (w 0x2b44298851b101d 0x7040da880c95a3 0xdf41bd809495a7 0x2b5606b82e086fb) (w 0xb7416d80e713f5 0x10a4212850893f7 0x13a60e684e88a13 0x21ec44384b910f1)) (q (w 0x2b660dd882895af 0x1ba233bc7430ced 0x76c16646e98c9a 0x130425f898e95b7) (w 0x130611f830a897f 0x21dc5624add8682 0xe401d82d8958b 0x2b86184826095bf)))) (q (q (q (w 0x6a2571c9770eb1 0x8ec1854ae5847a 0xad4154809495cf 0x192c3b2869c8553) (w 0x27520e1c0010386 0x1dcc368464b815e 0x1b4637386d68d3b 0x1dd236bc4b30c3d)) (q (w 0x892369c6d30ed6 0x193c000477380ae 0x1dd606e82d08c9f 0x2024eac5ab0c3d) (w 0x37422f46778cee 0x2bae2d884fa95d3 0x1312561c2811585 0x109c26344c5884e))) (q (q (w 0x131e21485cc884f 0x171a2e5c4290b95 0xec10245c78852 0x80601d8200840b) (w 0x80a2e4c4290b91 0xe407542038076 0x3a601c80e881d7 0x1122221c4230885)) (q (w 0x108c22244498846 0x112e211844a888b 0x19a223c423088d 0xdc0344067806e) (w 0x17361c2861e80d3 0x10e2072c03101c9 0xd41e744398836 0xf4601a83d0879f)))))) (q (q (q (q (q (w 0x13a1e9c03507a5 0xbc028404f805e 0xed61d783b480a3 0x130a1dbc3af076d) (w 0x10842de44c3883e 0x10ee20d843a8b7b 0x38a0f6c03303d9 0xcc0f540e38062)) (q (w 0x7be01981ee83d7 0x298a4e7c2e5139d 0x121451f4a638b1e 0x14e0178052947f) (w 0x271251bc429146d 0x106c03749c58a56 0x29d62978a7480df 0x27ea53bc52f14ed))) (q (q (w 0x17742e549fb85d6 0x2576c61d0ace 0x19d404040018cae 0x19c633880808caf) (w 0x282040c6790101 0x19f405046758cfe 0xffe38183fe8143 0x124a33cc7170925)) (q (w 0x1cf42b244938e32 0x19f63a886f48acb 0x1d3a33fc7510e6d 0x1d4405046f58ea2) (w 0x1bde39686f68143 0x19d2381c72d0e25 0x1cb424946758e5a 0x19e63b586788927)))) (q (q (q (w 0x1ae2379c75d0de5 0x1b9c35746b98dce 0x19c63b286708d5f 0x1bf2327c7670c9d) (w 0x1d5c37646e78ece 0x1a0e3ab86828ddb 0x19aa350c7570d41 0x1c84000466b8e86)) (q (w 0x20639080808003 0x19b21ffc72107fd 0xec41e7466d8db2 0xf461d883d0879f) (w 0xf3a1e9c3b107a5 0x10741e843cf883a 0xf4e20e83d287a3 0xf521ebc42507ad))) (q (q (w 0x10941ec43d5884a 0x1b661438aec87b3 0x28e237ec03d0011 0x1e6c0044713884a) (w 0x1c663c280088e2f 0x22390c7b70011 0x1e04004472d8f4a 0x1cf63cf80088e6f)) (q (w 0x223a1c78f0011 0x1ecc004474f8efe 0x1d5e3d080088ea3 0x27123aec7ab0011) (w 0xd04514476588ea 0x1dae23b8a768ecf 0x1fba343c68704c9 0x4323bfc7db0376))))) (q (q (q (q (w 0x48c187478181d6 0x2d23c2c375012a 0xe14189479b80ae 0x11bc23d87ca8f3f) (w 0x11ec4a987c688f7 0xa42d2826888f7 0x7cc0d445a5878e 0x15b23d0c23b038a)) (q (w 0xd044a649538b86 0xa4c2b9898e929b 0x28a60ad80ea938b 0xb3251cc5c30a01) (w 0x299407d4a7783c2 0x2bb6354874c94cb 0xa5c2ed4aef8bb6 0x2bce381846095e3))) (q (q (w 0x8c43294af58d9a 0x18d4319888e95ef 0x13423b8a5e95f3 0xc6614a831895f7) (w 0x176a57ec93714b5 0x2a644214aff8ade 0x435a82369603 0x2c16217898e9607)) (q (w 0x29fa583ca7d07d1 0x29fe026829f0a5e 0x2c2616689610c2d 0x226a585c6af0df1) (w 0x2c3e31a8b0d8c42 0x2c4641189311059 0x2c4e026852f0431 0x2c5625b84bd131d)))) (q (q (q (w 0x85258bc53f0a05 0x1bcc3a64b1983b6 0x195c37683d09637 0x2c7e2d88616963b) (w 0xf8a590c53f0c01 0x14041d98b238796 0x17642b785ab09ca 0x2c9633e86f50bb6)) (q (w 0x2c56219842d1629 0x2c7a4f5c53513d5 0x2ca61cc8b278dca 0x16ac2ea4b2b86ba) (w 0x257422e4b2d8ade 0x141c14285ca965f 0x283c42f4b318a02 0x2cd618a860e9667))) (q (q (w 0x1d4a59bc53509cd 0x7643444b398e56 0x2cf642e84069677 0x2cfe0bd816d0fd9) (w 0xb6c16f816101d1 0x2d0e2b385c89683 0x283a5a2c841080d 0x162c5a24b4786ba)) (q (w 0xd9c32b4b498b3a 0x6d450b4b4b86ca 0x2806500881d169b 0x2d3e36d89770c35) (w 0x2d461e585ab0a01 0x2b6256ac1db15a9 0x222c2034ad9836a 0x76c06b82e296a7)))))))) (q (q (q (q (q (q (q (w 0xed637483b496ab 0x183a374c35d14f1 0x1dc42ea4b578b16 0x14642d8894a96b3) (w 0x2d6e1dd8ac69297 0x17525aec36d0c31 0x186a2b8c5af0ae2 0x1852266c5d9099a)) (q (w 0x12245904b5f8b62 0x2d8e1ae8b1e96c3 0x183a5b2c35d0c31 0x16ac2814b678b3e) (w 0x2dae403840696d3 0x2db61b585b50c2d 0x2dbe210841f0c29 0x53e0a6814f0c31))) (q (q (w 0x20e25aec15116b9 0xe625b8c8510c4e 0x2c7a5b9c28f06b2 0x193c34f4b7586aa) (w 0x106c20f84d48d3f 0xa7c4e085f696ef 0x167c47d49c18a5a 0x1d163a285bc96f3)) (q (w 0x2dee20d84210bb1 0x3e22dec7470b79 0xc623a3c031005e 0x3c10b431986ba) (w 0x5d41cd4b7d8426 0x84a5c0c31b16ff 0x3ea5c1c1db0356 0x207a5c2c04702ee)))) (q (q (q (w 0x2d125c3c297053e 0x20a25c4c5a30b1e 0x2de25c5c82d0b22 0x16444234b798b32) (w 0x232c4984b8d9096 0x2344203493191f6 0x2e462c8859d171f 0x2e3e2cc85a3171d)) (q (w 0xe62498cb911261 0x2e4e1ae829f062e 0x10e25cac8d9080d 0x2d5410b4a8d951a) (w 0x2e0e5c1850296ab 0x67610c819d042d 0x8625cbc0770055 0x3e20dec041037a))) (q (q (w 0x7741094b9996aa 0x7642304b9b835a 0xa740bb83a0973b 0xc741918838973f) (w 0x16ac0fe850a8647 0x2e8e25984da9743 0x14ec5d2c1fd0a05 0x52e0a583028a77)) (q (w 0x9c6138826d0425 0x52e1ad814b0735 0x2c7a5d3c5ab0c29 0x21225d4ca5b12c2) (w 0x2a625d5c83d0a7e 0xda45d6ca0f12c2 0x10dc2178990975f 0x25a24c8c5db0baa))))) (q (q (q (q (w 0x2c6c1f34bb1853e 0x2ece20d841d16f6 0xb424cdc99b09a1 0xa141004bb595ea) (w 0x2ee62838501176f 0x25dc22e8b510c29 0x12e430a4b5183b2 0x2ef619588369777)) (q (w 0x174a5dfc6930e4d 0x11725e0c6150ee2 0x117a5e1c7390e06 0x2f1e3668bc58e06) (w 0x26064c08afd0d49 0x36e06d80d90ca5 0x292257ec2450351 0xdf416d82dd03fe))) (q (q (w 0x30c07d4a4985ce 0x19ec1e74bc98082 0xf3e27d84f903c6 0x1b8233dc1db14e1) (w 0xd8c1cf84fb0cfe 0xd8c1674a7183ca 0xab615d82ac9797 0x2f3613e81a70491)) (q (w 0x285c1d0800f14c9 0xc8c4374a65818e 0x2f4618b884e979f 0x176c5e9c6f50dc1) (w 0x2ef25ebc39d17ab 0x5ac1cd4bbd863a 0x27a25edc36117b3 0x2b5c57449e98a92)))) (q (q (q (w 0x11d45444ae990f2 0x2f7e2f6883697bb 0x85a543ca870741 0xf345da49339266) (w 0x21de43b8958976b 0x2f860e481d10011 0xa5c3868621110d 0x11a41e68be1103a)) (q (w 0x2214218879310f2 0x200443988370be2 0x15342a5887f1102 0x139428685350a8a) (w 0x295443d887709da 0x17c44428bdf1106 0x68c283470d906e 0x2ad443f8535166e))) (q (q (w 0x21ec44084690862 0x1884319863115ae 0x21dc43c83d50012 0x22145ef88830f26) (w 0xf1c1d988370be2 0x1c3638683bd10e6 0x1ca23c9c29f1625 0x11dc53f4a558cfa)) (q (w 0x2ce659c85da94ff 0x13410c8a7301f1 0x17cc41b4a738a52 0x1c363868be390fa) (w 0x29c25f2c7030e71 0x29c628c829f0b62 0x26925f3c977141d 0x139a5f4c025038e)))))) (q (q (q (q (q (w 0x17c44428be910ee 0x3d25f4c70d106e 0x2cec2304beb82de 0x2fa65f48be297db) (w 0x2fa65f4854d17c5 0x2fa45f7cbdf1105 0x2fc6238887897d3 0x21f41de887709c9)) (q (w 0x20dc2f885f3110a 0x22125f8cbf110e6 0x2fce41b86310be2 0x2ba25fac5f1106d) (w 0x21ba574c7030c66 0x1b3416783630c6a 0x3745f8888715d2 0x3d2574c62110f2))) (q (q (w 0x21fa5fbc45f1676 0x2fe62d585b1174a 0x2e141b2804101b5 0x24bc331839f01f6) (w 0x2fdc5fc86150efa 0x2b5c437817b053e 0x221c319863510f6 0x21d457488530c42)) (q (w 0x1c3405d879110e2 0x2fc40cd8be91002 0x10643c8bf31102 0x17641cf861309a9) (w 0x1a4c37a86df0e4e 0x10c429780fb0d1e 0x184e0bd829f009a 0x1043c8cbf51109)))) (q (q (q (w 0x18d43c8404197de 0x27aa438cbdf1106 0x29c4500887f0392 0x188443d888702ea) (w 0x17cc43e80bb0c66 0x18041778853053e 0x200441b85f1110a 0x1c3406787e317d2)) (q (w 0x220c438886f090e 0x10602087c317be 0x221402086311101 0x2f7c44188370be2) (w 0x185c33d88528083 0x24f44bb8a3509f6 0x14342d885d90e92 0x2fa4400829f0082))) (q (q (w 0x184e23b861290e3 0x21c443f853517c5 0x220402085fb0862 0x21bc319887b0c62) (w 0x21c631088870c6a 0x21c4439854b17c5 0x1065f787910082 0x26941e3802509dd)) (q (w 0x2f7c5f988828f23 0x1c3406889a490e3 0x1e4443e48758082 0x10638680410be6) (w 0x20da3b5c76b10dd 0x17c444288770082 0x10641b85f310fa 0x18cc31a876b10f5))))) (q (q (q (q (w 0x2fa4400870d0176 0x21c444088750f86 0x152c43985f1110a 0x20dc2f9887d0082) (w 0x2592020cbdf1106 0x6ac0da881d0b3e 0x2fa4400870d0082 0x17cc43e85f1110a)) (q (w 0x2a445234041906e 0x2e72386c29f06c6 0x1aac589476b879a 0x1e465e184f88d57) (w 0x1762399c73309f1 0xe7a438c4310a5e 0x1ccc2ec487392f6 0x21d60ec845c8e67))) (q (q (w 0x25b436d48798e46 0x29ba43ec46d128e 0x113c272487f818a 0x220e21b8b049103) (w 0x2cba4b6c1751459 0x5f41cf49a5879a 0x28061a5860e93d7 0xb32537c1cd166d)) (q (w 0x167c5374a7186c6 0x35c4af861a94df 0x257e16d82df06aa 0xe8456bc97b09a9) (w 0x2c160da821895d3 0x1a4c07d82c10431 0x1ddc5074bc38d52 0x76c14d86fa97bf)))) (q (q (q (w 0x186c3b8887097c7 0x24bc5e183a08ee3 0xb3a5f4c72f0e4e 0x10c426a46c78d8e) (w 0x2f965f2846297df 0xe625f8c1fd05c5 0x2e743784bf3865e 0x2bae2878aea97eb)) (q (w 0x2fe628b83cd07cd 0x145c1e685b30e65 0x2c7c4ba84fe97f7 0x25d62d8836503c6) (w 0x10d45fc8b1b0bb1 0xa1c1c74b1b8096 0x25dc30c4bfd8c3a 0x16d42d7898e97ff))) (q (q (w 0x14642d985d88b6b 0x300e1b3898e9803 0x6ec1094c0586ca 0x5641c74c078a46) (w 0x10ac1f84c098506 0x303605883f29817 0x303e25d84b5131d 0x180243cc87909a1)) (q (w 0x15343004c118a6a 0x305617b84871827 0x116260bc977163d 0x16ac5844c19819e) (w 0x2c26283850103b6 0x2d6658f85b116b1 0x306e30c899909a5 0x1c5260ec6630ef9))))))) (q (q (q (q (q (q (w 0x11c45da4c1f925e 0x7743294bb581ba 0x15ec4e2465383c2 0x1b944a349c58546) (w 0x308e33180f89843 0xe82612c5b7131d 0xf3422e4c2782f6 0x27404d84d49853)) (q (w 0x2ade2998ab68137 0x139a008c011076d 0x16544d44c2b839a 0x6340c08094985b) (w 0x9842c4824c8303 0x165c307424d84d2 0x14cc2724c2f895e 0x9b413584fa9863))) (q (q (w 0x45c0ab811284db 0x30ce2e0850282af 0x30d617580e70229 0x13424f3c2eb13cd) (w 0xb8261bc499096e 0xdf404a82e181ce 0x30e617882b70556 0xb7a61dc43109a1)) (q (w 0x12dc2694c3d83f2 0x7945da4c3f8932 0x31061928302976b 0x310e13f82830351) (w 0x3116026847701f5 0x25624f6c8d513d9 0x12e43c84c4791aa 0xe623c8c3cd08d2)))) (q (q (q (w 0x15043004c49853e 0x313601480089897 0x7f42b38b3709ca 0x14d42838b310a02) (w 0x1fa63f48406989f 0x141a1f5c3eb07a9 0x314e0fc8c518a82 0x73c0e386fd0a0d)) (q (w 0xcdc194889898ab 0xf54246898c866f 0x18040fc8507007a 0x2ac114498d8a82) (w 0x10c07d4c57844e 0x121422c4043818e 0x56c0744c59819e 0x56e0bd8c4481d3))) (q (q (w 0x13ea62dc0630459 0x2f1439c4c5d8a1e 0x2f1625c85b118ba 0x317e447863f11e1) (w 0x8aa630c9930409 0x23d2631c0370076 0x18fc3ae4af995f2 0x125460d4c65934e)) (q (w 0x31a62f7884698cf 0x18fc4724c6b8be2 0x190444a4c6d911a 0x18c444c4c6f8c7a) (w 0x2432639c89518e3 0x31ce639863f0c6a 0x60619e81810759 0x31d641886211065))))) (q (q (q (q (w 0x31de446829b1049 0x31e64868621121d 0x31ee47a863111e1 0x112263ec369141d) (w 0x73c1164c7f8822 0xd942dd86169903 0x255628789549907 0xfd6215803f07e9)) (q (w 0x211a642c0750289 0x72c1164c2b9856 0x32261578057190f 0xb6a579caf30e71) (w 0xaf21c5c1f70716 0x181a15ec22718ae 0x5bc24f84d70ed2 0x322e21884770ed3))) (q (q (w 0x323601c803b05bd 0x2f5a647c3c50055 0x15925ebc17b0862 0xb6a11ac5ad046a) (w 0x11720b0c2df02c2 0x144454b45658972 0x197e32f84628a23 0x135a54bc43309a9)) (q (w 0x140a648c43302fa 0x16c43c84c9383ea 0x19ec51e4c958a2e 0x19ee49e897718ba) (w 0x2fba62ecc951085 0x34c4dc4c978972 0x326e1a2860e9933 0x32760fb838105b5)))) (q (q (q (w 0x141a1eac03d07a9 0x73c4dc4c9f8a72 0x328e25c845e9943 0x1dca652c1c71371) (w 0x34c4de47738396 0x32a664a88e6994f 0x327a62dc2b718b5 0x73c4de4cab83f2)) (q (w 0x11a44734cad838e 0x106409c8124995f 0x95c12d830d016a 0x1cc014801b04b2) (w 0x95e36f839e8273 0x96645b8c9511c1 0x101a62ecc5d1079 0x2fb407a4cb191ba))) (q (q (w 0xb325f6c3cd08e2 0x145c1f149399272 0x11b45f54cb38862 0x2c41fc4beb81ba) (w 0x1554032811713b6 0x340654cb585ee 0x32de2f98850801b 0x1a265cc23f0621)) (q (w 0x55c0754cbb8152 0x8b413b8204997b 0x84a102c05914a6 0x44a529c73b0d5e) (w 0x32fe06b803f0176 0x330628c829f0425 0x195a661c1a70405 0xe641d0835902fa)))))) (q (q (q (q (q (w 0xf5e01e83d6998b 0x1c4a1ecc03d07b1 0xf41f54713807a 0x331e46a840687d7) (w 0x2e2a664c823080d 0x162c5c84b7996f2 0x2e3e2c78b8e9717 0x317a5c8c5911861)) (q (w 0x2e3c5884c3198de 0x2f4618e8bd09623 0x2f3a5adc59316b5 0xbb44c64bcf977a) (w 0x317e1768c4a931b 0x30023b9c2af0ee5 0x1c54d42918522 0x300629c8c549537))) (q (q (w 0x276a3c2c33d0f09 0x107c25f49db9396 0x36e01880da897f 0x303a329c0330ca5) (w 0x106c4414c0f883e 0x108621085b49107 0x169220fc41f1629 0x12e443e40238046)) (q (w 0x16d62978b1a8b4b 0x8a43ecb7b1321 0xa842da4023878a 0xbc402f810c8b6b) (w 0x2c562b483129323 0x8fc2c485bf0ad9 0x166c2c48b949637 0x2da60ed8b6896f7)))) (q (q (q (w 0xb7262ac1c5157d 0x16145ca4c6f85ce 0x6bc3284ccb8b26 0x2f445954ccd8372) (w 0x6a413f838e999f 0x306a668c16105b6 0x127c0ba84b908d2 0x24041b1886299a7)) (q (w 0x335e2b4830a99ab 0x20d266cc23904c1 0x17c44354cdb8be2 0x337e2f4886899bb) (w 0x33860bc804701f1 0x20d2134c07704d1 0x337c4354ce38bda 0x336e66d886a99bf))) (q (q (w 0x17bc4354ce58c72 0x17b44344ce790c6 0x33ae5718a0e99d3 0x140c155856b0b95) (w 0x7d42a181a9044e 0x29744f18b128557 0x167459e49e38a5a 0xb32676cb570c1e)) (q (w 0x325440b4cef86d2 0x12c5504cf19022 0x33ce31588449543 0x36c07a4cf590a2) (w 0x33e624683d499ef 0x285a67dc3630ba1 0xfea67ec0c502da 0x211267fc1d30036))))) (q (q (q (q (w 0x340e47a8d018be2 0x22ea682c5f10f7d 0x22da683c8fb0a52 0x341e68385230a5e) (w 0x213c684c5f311fd 0x2052686cc6b1a17 0x34463fe8d0f8be2 0x2034408850f101d)) (q (w 0x144c29189029a27 0x23e428c88fa9a2b 0x211a689cd131a2a 0x2ccc4304d158be2) (w 0x212c58f88489667 0x2024678880e9a2f 0x101a678c80b100a 0x166c3434d198b42))) (q (q (w 0xd0450d468784ca 0x226c64a88929437 0x346e44788951112 0x15b268ec5f11091) (w 0xe44621828704be 0xe24188815d0ece 0x1e403a840706ea 0x1e611d80070682)) (q (w 0x97e51b83d50a15 0x211268fc5f3116d 0x348e4768d218be6 0x212c692c5f311f5) (w 0x34662c68d189a4f 0x173c68385211019 0x11b40bd86c69a53 0x17bc4764d2b81ba)))) (q (q (q (w 0x17cc4704d2d91ea 0x1ff2698c8431a5f 0x1efc425883d1626 0x2c4c2188aee9a67) (w 0x202c14f88f095df 0x7242d087009a6b 0x45c16a8a288e03 0x9e404a80ab021e)) (q (w 0x1ff2055c15d0c96 0x226216ac84b053e 0x34e641c8d378be2 0x212a69dc5f11a11) (w 0x34fe4868d3d8be2 0x1ff46a0c5f31019 0x72468c82669a87 0x115422881489a8b))) (q (q (w 0xfcc29f83d89a8f 0x17c44864d4987f6 0x35362f988489a97 0x34326a7c5f11071) (w 0xc2c03c8d451436 0x136a03cc3410476 0x1b642814a1b894e 0x2a9448a46d98a7e)) (q (w 0x212c2f6890a954b 0x354e2f687fc9aa3 0x17a440a4d559026 0x17cc4264d579026) (w 0x10626adc8fd1ab3 0x17b44234d5d8956 0x3586635890c9abf 0x17b46b1c5eb108d))))))))) (q (q (q (q (q (q (q (q (w 0x359e2f688129acb 0xb3262ac1f518a9 0x160a4cbcc07132e 0xe7a3a0c3ff0e82) (w 0x133636f874d099a 0x7f45f8810105b5 0x1ff4293884c9ad3 0x48c1c84d6b908e)) (q (w 0xc442b685c50616 0x183c2578407048a 0x69415b87848b8b 0xfac1558993145e) (w 0x140c284800707aa 0x18b430081f50a0e 0xf52155c2f30a82 0x28dc2e243eb93ba))) (q (q (w 0x15041f585068b8b 0xd142e2478583ea 0x249447445c58c42 0x5ec1d086db03b2) (w 0x18ac67d8914924b 0xf2c2d5892511ea 0x21ac3eb829b064e 0x17144188899109e)) (q (w 0xaac3c282ed05ee 0x150428485030a0e 0xaae2e78c5503ea 0xd541bc8b1f1229) (w 0x6061bb818086f3 0x2364003828906f2 0x28f44744377867a 0x16c42ea874912ee)))) (q (q (q (w 0x14260e3898486f3 0x17162b7857911fe 0x23d466b835506f1 0x139c32084130b52) (w 0x23fc0e3854d09d6 0x20c42e285cf0be6 0x335c2d44379909e 0x316c1dd84e706ea)) (q (w 0x23fc45f81c709d6 0x1c286850f0a2e 0x6021ddc8d90b9e 0x22fa0c0c33d000e) (w 0x10c40e3854d18b6 0x1bd42f98a2511fe 0xdd41bb82f30ef2 0xeec1bc82890302))) (q (q (w 0x190431688f5122a 0x1c19e82f3109e 0x20c42e282ab120e 0xaf20c0c8d900f2) (w 0x213a1bbc1c70a9a 0xc9c49d43798be6 0x21ac0c088990536 0x2bf41aa81db03e6)) (q (w 0x13ac20985a919ae 0x23fc0e3854d09ce 0x1e441885cf06f2 0x21aa0c0c84f11b2) (w 0x2bf40ed81f30df6 0x139c27584130b52 0x17cc47f81c70a9a 0xde6418829b0b9e))))) (q (q (q (q (w 0x48c1ddc62b0989 0x139c2b38b150c3e 0x24ea287c1c70a9a 0x76c18a850f06aa) (w 0x71c57e81f310d6 0x104c2d4833d1132 0x71c2a684e709d6 0x2454418829b0b9e)) (q (w 0x60419e889906f2 0x342c46c8079109e 0x6043108cb68303 0xde631088dc867b) (w 0x71c2a6895909cd 0xde419e86211202 0x964476433d8302 0x3174422425991f2))) (q (q (w 0x9646a6850f8be6 0x17f41ec83f10b8b 0x27fc2e247858bf6 0x104c20885c58f0a) (w 0x12bc319860f0b3a 0x18c0cc4785868a 0x113c2aa83f9196a 0x17141e484551a8e)) (q (w 0xf641c985cf000a 0x120c6a383f68793 0x110c03180b10aaa 0xf642e783c918fe) (w 0x2d0424381168793 0x21c1c882ed03e6 0x1f405181370276 0x1e430880050792)))) (q (q (q (w 0xd1418881230616 0x1e14203858b048a 0xa1c26341378726 0x71c0e285a68277) (w 0xbb41bb85a68793 0x24c0f98abf03e6 0x173c20084050792 0x171619385d08793)) (q (w 0xd8c57388230536 0xe4c1e48b3d0722 0x24420284010c22 0x16c41a288410126) (w 0x258c3198137119a 0x604155833d068a 0x104424183f08123 0x1554257860f0826))) (q (q (w 0x310c11089da8127 0xe444ff8483010e 0x914188830b0246 0x346c2aa8093080e) (w 0x18cc2e783d9111a 0x24e31a8611068a 0xddc09bc5f31121 0x24c17681f3193a)) (q (w 0x18d441c80790b9e 0x222a049c635161a 0x60404880930c6a 0x17b442040918556) (w 0x1094280409391aa 0x2e1467b41818852 0xcf62f988408557 0x181a1bbc5f11081)))))) (q (q (q (q (q (w 0xddc46c43c99282 0x10162f888d88803 0x272a3c2c355141d 0x11fc463482380ca) (w 0xa541938398924b 0x250660f845c9277 0x9a24acc1db0a15 0x5f432e42698396)) (q (w 0x28961948b7e930b 0x29aa517c3571701 0x6d41644abf85d6 0x24c318840095cf) (w 0x76c499440191a2 0x24ce2f988ca91a3 0x18cc3bb84cd118d 0x17c452d88d90d92))) (q (q (w 0x100414f85190b62 0x14d449944cd86c6 0x133626688cd0302 0x17620c0c5350301) (w 0x69c1004b0d97a6 0x272c1e08066967b 0x120c45849cb87e2 0x2e160d18b4096ff)) (q (w 0x152c4668c951161 0x24cc60fc4010302 0x23643198601118e 0x24ce177884106ee) (w 0x2374621c6210809 0x24ce24388411266 0x2dfa621cc431081 0x100462188dd192a)))) (q (q (q (w 0x272c4584925924a 0x307c4668925192a 0x237419e88cb0302 0x109404484231886) (w 0x22649982070802 0x22446386330809 0x2fa45f740899082 0x5ec14f852f009a)) (q (w 0x22604488c28303 0x188444584cd11b9 0x21741bb88d90c6a 0x2352044c8410112) (w 0x22642080890bda 0x2baa19ec1290249 0x2564603440583ca 0x21061988bb0899b))) (q (q (w 0x1402044c089100d 0x208a403c8cd0a82 0x1352411c4870aaa 0xb9416d48cb9106) (w 0x196e32d86ee919b 0x1bbe0be82a30741 0x245a04ec09d0bb1 0xf3465948d5864e)) (q (w 0x245e0ba876491bb 0xde61bb837911b1 0x2eea492c3430c1d 0x18d446c493392ee) (w 0x2c341cf495986ee 0x208e41180889397 0x28f2586c2ed0c01 0x3741b180f9183a))))) (q (q (q (q (w 0xfe4586803f10ba 0x1f240bd846d0906 0x325445885551046 0x22420084250846) (w 0x230c4ac888b06f2 0x100625c8bc686f3 0x201a211c54113c9 0x224212842906f2)) (q (w 0x22431988c68113 0x226049837711b2 0x24e1ae83170735 0x20bc48585990c1d) (w 0x1fa21bcc91106ef 0x2e52212c4ad0952 0x1352214c7f70956 0x1d42204c4d30812))) (q (q (w 0x12b43f947c981a6 0x12b448848078c62 0x120c50248238fea 0x20c42ca890c90bb) (w 0x2d9c417488b96f2 0x22458c315064e 0xec28348c38782 0x236617689fe918f)) (q (w 0x25662a085351019 0x2de605680b30455 0x20ba5bfc4a9198d 0x6422c4bc78686) (w 0x29666008a588033 0x12b4212823f0fb9 0x101e044840697d3 0x1f92556caad1229)))) (q (q (q (w 0xcde19b87f70656 0x34c60ec3c508b1 0x226419a881e983f 0x163c658433593e6) (w 0xf4e32d83d29887 0x196e21f84271435 0x2520c1c0890305 0x2241ba40958112)) (q (w 0x1d9e044876686eb 0x199a4f8c08913e1 0x22415446678112 0x27ee04489fa8553) (w 0x2b3a1c4c0890711 0x2243254a1b8112 0xdf6044837c8c97 0x2922156c0890559))) (q (q (w 0x22461c4a498112 0x1e60448078959f 0x2aa61cc0891a89 0x22434340ab8112) (w 0x31560448d188d0f 0x272250cc0891431 0xf0c20340898112 0x135c24884c29393)) (q (w 0x316e62a84e68987 0x1fea658c55d1105 0x101a65acad315b2 0x2b5c1cd4cf78952) (w 0x2bb410b4ad782f6 0x34662548b5295db 0x309a6a2c59d16a5 0x68c1004d478536))))))) (q (q (q (q (q (q (w 0x188431588f49a9b 0x35b454189149adb 0x240431588ec9507 0x14dc62389a89adb) (w 0x168c2c78cc69adf 0x35ce29689e09ae3 0x180c19488231161 0x14c429688ba9aeb)) (q (w 0x200618b88009aef 0x11626bcc1ab09d9 0xa7c6b94d7b877e 0x7be35181ee9ae7) (w 0x101a60fc4ab183d 0x35c43074d7d8b46 0x3143fa88230696 0x36064e484ea9aff))) (q (q (w 0x162c6c1c59d080d 0x183a6c3c9a91b0b 0xe141714d899432 0xc1411782609b17) (w 0x36362c584ec860b 0x1f926c7c4af198d 0x22126c8c86f0642 0xc5c3f14d93862e)) (q (w 0x22623f1cd910652 0xcac4374d919b26 0x142a191cd910646 0x1c4c2814d918b86) (w 0x12bc3074d938a16 0x13042038d958b46 0x2aec64687669b2f 0x209402080cf095a)))) (q (q (q (w 0xca419383170fd6 0x1f126ccc315111a 0x3340eb49f993f2 0x8fc6c788b11576) (w 0xad403a894d04ca 0x10403c85990ece 0xc9c18b87f5105e 0x75e3d783150652)) (q (w 0xd2c0208319105d 0x33e42834265868a 0x15541eb42b598be 0xbac61e43d78a82) (w 0x22c614f88708ecf 0x2524a6c189022d 0x1844a64c3d80c2 0x7fc073809480c3))) (q (q (w 0x323450d82db05ba 0x363e02a8116929b 0x2fbc4bdc97b0741 0x7e42a082b49b37) (w 0x27be0f989ee856b 0x36766468a1b13f5 0x175a6cfc1fd0a0d 0x167c27649d593aa)) (q (w 0x30662568c189b43 0x1dcc1578a131379 0x36761758d9c9427 0x45a6d1c2eb05bd) (w 0x14d42834da588aa 0x84c5b488b09b4f 0xa7c29786610dea 0x36ae11f89529b53))))) (q (q (q (q (w 0xe626d6c1890129 0x2e5a6d7c35f0526 0x16146634b97819a 0x61404a4db18b26) (w 0x74427641858322 0xb6a6dac3c71b67 0x8aa6dbc9bd03fa 0x9526dcc1f9159e)) (q (w 0x2b3a036c57f00da 0x14c45304acf83f2 0x36ee21583e294c3 0x15bc2cf8b870bb5) (w 0x28062568a009b7b 0xb8a255c4ab1689 0x2d326dfc1ff0702 0x27b43074b4d852a))) (q (q (w 0x370625689ed8c92 0x370e42685f11222 0xa7c2608b7f06f1 0x24441cd83a106aa) (w 0x12541bc4dc5905e 0x1b8c39584d317de 0x14cc48543799b8a 0x23f43958bef16a2)) (q (w 0xe842f986db0dc6 0x5d419484b9052a 0x371e3728b4696a3 0x372e1ae8dc99702) (w 0x2d441bc8dcd8082 0x5d424288bd0be2 0x119c6e187f50652 0x12e442688971026)))) (q (q (q (w 0x370e479891311ce 0xd146e7c5f11221 0x24bc1328dce9ba3 0x37440208b470efa) (w 0x37326e8c8e7109a 0x22f45a8882f0686 0x1fd42f884851222 0x204c4738dc31ba2)) (q (w 0x213447988971226 0x3343a84dc388ce 0x5d414f8d9a9b9b 0x370e2438dc29b37) (w 0x31460fc8cf918a1 0x327c67cc5f311f9 0x3144426848507aa 0x22628cdc303f2))) (q (q (w 0x370e1c1809500aa 0x2e2c5a48b9310ed 0x200640087fc90ef 0x37465de8323109d) (w 0x374e3fe832b1029 0x27cc427832f1031 0x161c2e78b1093e7 0x37562cc86489623)) (q (w 0x17b46284dd78c1e 0x161c2cb8b449bb3 0x376e256860f0c92 0x377662885f51bb2) (w 0x20764128b471039 0xc6449ac9350bed 0x20f441b88190a62 0xd142f688510ffa)))))) (q (q (q (q (q (w 0x31442338ddd0696 0x377e2f4884e9bbb 0x37766ee8c511bb2 0x22164748b471109) (w 0x14026efc5ed1bbd 0x183c32485e10bba 0x37862fa83d5089a 0x3142147c28f073d)) (q (w 0xd7441b4de19bc2 0x24bc40c839b0686 0x17dc5ee8763052a 0x20f43ef853102ea) (w 0xc546ec88510ffa 0x377462884671bc2 0x227a6eecc511bbe 0x2c726f0c3b10aca))) (q (q (w 0xd9c5ec441d883a 0x37762428ddc963b 0x195a6f1c34316cd 0x21120b2c16502e2) (w 0x31446ee8de58bda 0x5ce0b98a969bbb 0x377454bc5ed1071 0x327c6b14ddd98a2)) (q (w 0x26e26f3c48507aa 0x37646f34de9819a 0x31466288ddd03f2 0x2262095c12b0605) (w 0x5d43ee4dd98bd2 0x37761cc839b052a 0x22fa6f3c2950741 0x17dc2f48531090a)))) (q (q (q (w 0x1e1416e4deb88ce 0xc2c13e82028f0b 0xca43ee4ded85c6 0x1f7a6f8c93b1bdf) (w 0x37746f88819065a 0x1f8e3f188369bbb 0x37c60ba8b810736 0x37ce17181a70615)) (q (w 0xc2a61ec0371879 0x37d61c082d904fa 0x101a566cacd08bd 0x19246178df78b0e) (w 0x37e625683450c1e 0x20742f68319106d 0x12b41a58dd6903b 0x17d46fc881c9bf7))) (q (q (w 0x1d8c497875912ee 0x2b442fb8dfb1aa6 0x17d46288467090a 0xc401a8462903b) (w 0xcb414a8a889bfb 0x38062f688429bff 0x2af432e84090e09 0xf340b981750b6e)) (q (w 0x212441e87df0f22 0xd942f6883b107e 0x12e46fe8ceb06ce 0x1d840ec872b1c02) (w 0x121456885f70eb2 0x197640e8c5108ce 0x2a7a382cdf31bd9 0x192232ecde50cba))))) (q (q (q (q (w 0x2a5a40ec60f0b22 0x15b232ecddf0cba 0x75c3244ded847e 0x330a6f9c48703af) (w 0xc2c16d8cc384fa 0x381624388e69c07 0x121c6e0c3451b81 0x99406781429c0f)) (q (w 0x121c09486031046 0x24c18181630232 0x2d1c3be892f0da2 0x3814703804106ba) (w 0x1fd26f9c65d1be6 0xd0c1bc4e07890e 0xe821bcc603105e 0xca40ba82951282))) (q (q (w 0x1b9404949418972 0x25041bc8041168e 0x22f447384b9079a 0x5d42428467120a) (w 0x37cc70384870652 0x204a4a0c65d18a2 0x250632e8941090e 0x19744a084871225)) (q (w 0x25042438dce9283 0x121c42649418cba 0x23ca4a0c65d1282 0x250632e8941090e) (w 0x19744a08487112d 0x25062f488e88cbb 0x36b26f9cb2f168d 0x6240864dad82fe)))) (q (q (q (w 0x17846314e0980be 0x183c32480950bca 0x12b450483451422 0x210c1e68df28bc3) (w 0x15922f2c83d106e 0x38242f0456583b2 0x263a2f0c2eb019e 0x1c8c2048c3f02e6)) (q (w 0x18640ec817506ce 0x11742db85bb0fbe 0xf343c885e1165e 0x20f428d88430bca) (w 0x1e2441d883f1092 0x197462884670bda 0x178425c8e008bc3 0x165c6fb45e1890a))) (q (q (w 0x8b44f78ca08b2f 0x211c4258549055a 0x17b42f5884918ba 0xe40738109090a) (w 0x19741758c510bc2 0x282617582dc8bc3 0x2eea2f0c5e11bbd 0x10241b2898f0b6e)) (q (w 0xe6c58e8c3f02e6 0x1c540ec892f0e46 0xf3422e81750972 0x12e41e68b2f0972) (w 0x2cbc17587849423 0x197423384b9079a 0x31444828485117a 0x16dc601465d9c0a)))))))) (q (q (q (q (q (q (q (w 0x10245dd86191906 0x1c8c0ba8c3f02e6 0x118c4ad877703b2 0x373a3c2c3cd0972) (w 0x1e143fa8b2f9b82 0x256c3bb8b470082 0x12e432e80d708c6 0x121445e8e05079a)) (q (w 0x234c45487ad120a 0x314423385e1109a 0x19760bf80948bc3 0x1640668e09021a) (w 0x300e54b88968f0b 0x17ac47f45e18bc2 0x23ca631c5e918a3 0x382432e4c838bda))) (q (q (w 0x33606687568cbb 0x1784650cde511e5 0x37960fb82248bc3 0x143e470850f11c9) (w 0x1faa12cc25911f5 0x1f7a6f9c8430652 0x212a6fbc31b062e 0x121c2f04e0b98ba)) (q (w 0xa9c15780948bc3 0x244a706c1c5044a 0x21442f08e0f8bda 0x379a2f0c4870bc2) (w 0xd0c3824e11864e 0x384c1aa8cea9c27 0x117a709c4f11c02 0x379a70ac4b908d6)))) (q (q (q (w 0x1f7c40c8175065a 0x1d8c6fc8e13125e 0x1474421846b0bee 0x384e6ef85ed0ffa) (w 0x12e42358acd0bed 0x147470980d71086 0x2062566c5ed0ffa 0xc54196860f1baa)) (q (w 0x2b8e57185f69bab 0x210c709c46b168e 0x17b43fe88370a3a 0x2f1c6e24acd959a) (w 0x26a25e3c6031c22 0x11a45084dc58a8e 0x16446e288bd1423 0x17cc5af88fd1216))) (q (q (w 0x5d45e386db12ee 0x234c0eb8dc10fea 0x213440987ad1152 0x373c56688e70972) (w 0x21320ebcacd109a 0x2e3c3074dc18be2 0x2e4c13283769c2f 0x2d1c3be892f0632)) (q (w 0x180c3fa882311ce 0x25dc5a388e686ef 0x4a46f88e198db6 0x1041ae884d06ee) (w 0x204c0eb884d1b9e 0x371432441d7959a 0x37c62f68896959b 0x2520ebc1d71805))))) (q (q (q (q (w 0x44c0888df50152 0x386e2358e009beb 0x2b1e1de8591158d 0x1f8a6e0cdc11221) (w 0x28546e2431b8636 0x32823f1c8951122 0x37e46ef41d783ae 0x16142034a1594a2)) (q (w 0x37e66e28a5196b6 0x14b45c689a91079 0x377c28685311ad6 0x11ac2fb85eb0bda) (w 0xd0c70b4d6b9c02 0x37546f38d731032 0x11ac26984950bda 0x1cac6ef8e010972))) (q (q (w 0x5d43b18761125e 0x14b45c689a89c2f 0x285470b8d6a971b 0x20dc5a38842942b) (w 0x25dc50a85ed1ad7 0x21dc2724e178eb2 0x1df41de8537125e 0x21246b5883d108e)) (q (w 0x377c53085ed0bd6 0x21de70b8a1503ae 0x354a50ac5371b0d 0x16ac30d487790ee) (w 0x385e1aa850b1b0f 0x24ea70ec5ed1091 0x387e19381b5136a 0x2cbc02083771b9d)))) (q (q (q (w 0xde21bbc84d0252 0x35bc45e846916a2 0x5d425c85f311fa 0xde6473884d0652) (w 0xde40208e190125 0x1fd40ba85f11222 0x2414409884d06ee 0x75e60181d710ee)) (q (w 0x26a21bbc0bb0591 0x75c650437994a2 0x208464a882c83af 0x370c08b4821904a) (w 0x323470180950312 0xd2c03c8a27143a 0x294614f8b2a90ef 0x5d470183450fd5))) (q (q (w 0x24bc62483a106aa 0x16c402088b10eaa 0x3664459829f14a2 0x18c417788e311ca) (w 0x3064270860e965f 0x32543f34b51895a 0x2d446ccc7f10fe6 0x2d426e1c3150652)) (q (w 0x28443f94b51868a 0x32543d488a7119e 0x10c40ba8ae89c33 0x240c6cd87f095d3) (w 0x2d4416184691c32 0x1fca161c4b91b86 0x2e04416888b1402 0x1df449783191726)))))) (q (q (q (q (q (w 0xb0c020835d141e 0x259c2ac84dd165e 0xb0e318860305de 0x18470183810129) (w 0x32340678345144e 0x76c267895e80c3 0x1bd41cf8c070bb2 0x1df43bc892f0d5e)) (q (w 0xd5414f85b1147a 0x380c3f787f10fe6 0x133e25c83150652 0x2d7c0ba86e50741) (w 0x23e447d87ef053e 0x12e403084cf0be6 0x152c318850d1a5e 0x133e17789670586))) (q (q (w 0x1fc64718a5111c9 0x1df44978b931a49 0xc5c3f8888b941e 0x152c267804106ba) (w 0x18c417789670586 0x4941df894e8587 0x1bd42ec842b1a92 0xe0c51e8c3d0ef2)) (q (w 0x380c40c83550702 0x1e2c2868315065a 0x212c2d882d51086 0x382c03087df12ce) (w 0x133e17786311092 0x206233dc5b10cf5 0x15e470187f18686 0x1d241ce85d506aa)))) (q (q (q (w 0x5d4267867b0db6 0x210c28680610fbe 0x211c42585b105aa 0x18c44248e0b0a96) (w 0x25f2030c2ef12ce 0x206450087df1bee 0x252c497856f0af2 0x1046b5835d0efa)) (q (w 0x12e42a5884700c2 0x210c16a884b1c16 0xbbc4b382c31092 0x335c20340618c62) (w 0x37d4209825f05ae 0x12b460c8a270c1e 0x259c29f8631019e 0x1332161c2ef191a))) (q (q (w 0x1dc45ef85ab0d52 0x492266c29f0972 0xd5416e830d01ce 0xb0c3f787e7099a) (w 0x34bc1ea83150652 0xbbc60889670a7e 0xb0e1a282c2899b 0x22dc3f7846915d1)) (q (w 0x12e414f84cd0be6 0x30444b3853f1a5e 0x17840eb82c305de 0x18460886311a4a) (w 0x13360eb82ef0bc2 0x34ba267cb8f1401 0x1334020835d1116 0xbbc0308c110c62))))) (q (q (q (q (w 0x2d12266c5e103ae 0xd0c30784a91bda 0x16ac2b785791032 0x1ca437a88b10bb6) (w 0xb0c3ef817517de 0x11a460888470a1a 0x259c5d584311086 0x18c442584f105de)) (q (w 0x1f7c50088188587 0x176c0ba856f0af2 0x1de439586f517de 0x10c41618d6b0ef6) (w 0x212c42384b908d2 0x13344218bab05aa 0x143403084f11822 0x75c31882ef12ce))) (q (q (w 0x152c6a040618bc2 0x1ff4177896719e2 0xb0e0eb863100c2 0xbbc4b385f312b1) (w 0x1843fe82c303ae 0x11a41e68be480c3 0x31ac42742c38a22 0x191c2a28d0c899b)) (q (w 0x75c177896700c2 0x144668d888c80c3 0x20e4288854b026d 0x75c17786010c62) (w 0x4da288c0610bc2 0xbbc2f085111822 0x34dc030883903ae 0x1172030c0611072)))) (q (q (q (w 0x332288c3cd08d2 0x21ec413887700f2 0xca43f68317064e 0x131c6f68406819b) (w 0x167c5b38a1d0952 0x2abc27f467b8686 0xd5416d81db1982 0x19ec41381b50b8a)) (q (w 0xf340668a5110f6 0x18c447785590b62 0x31ec14f86010a1a 0x22d4405860305de) (w 0x19ee2f988ec819b 0xbbc46f80cd1822 0x223c42281d70bc2 0x152c33d40cd80c2))) (q (q (w 0x17843008845019a 0x340c03081d705de 0x2084415406180c2 0x75e7058848819b) (w 0x208603085490c91 0x29344f48c8d12a1 0x184410864905d6 0x20ae6af88fc9043)) (q (w 0x380447348219042 0x27bc46183f690ef 0x17ac426487b8a9e 0x208641085f31117) (w 0x23f2461c0d11379 0xfda43dc7af10f6 0x19447cc3bd0a9e 0x14e460089e69297))))))) (q (q (q (q (q (q (w 0x20846ef494f83f2 0x962410c8211b82 0x259c4ff85530be6 0x18417588211826) (w 0x154c0eb49598bc2 0x2564175896713fe 0x19ea4acc82100c2 0x2114175895f9826)) (q (w 0x1844108c5f12b2 0x65c08a40618bc2 0x208649e84fa832f 0x2e5a4acc67d0ebd) (w 0x17624bec3c103a2 0x18470744f789ee 0x11845588cb293cf 0x306431883b3121e))) (q (q (w 0x2aa4557c3cd08d2 0x35c030885111ee 0xbbc06785e10226 0x2ba62f989009563) (w 0x2ac44608b2f8a96 0x184177896710a2 0x2d4460481109563 0x156406b82dd05be)) (q (w 0xbbc4b38631155e 0x2aa446080cf1212 0x279c2f088eb11ee 0x30622acc06110a2) (w 0x2ac42ac855107da 0xbbc4b385e111d6 0x184484885113ce 0x24842af8c0e87db)))) (q (q (q (w 0x21c42ed829117de 0x1bcc37a872b1542 0xe8436f86e10dc6 0x11a40ba829f0862) (w 0x9c46074551879a 0x15662f7891484e3 0x243c2a286311549 0x1ed446088eb0aa2)) (q (w 0xbbc4b3850d115a 0x1fe419488f71212 0xfb459780611136 0x279c1778967102e) (w 0x2ba21f6c06110a2 0x279c17783ed1822 0xfb603085e110a2 0x279e0308e0f10a1))) (q (q (w 0x2144552cc1315d1 0x17841f689e705d6 0xd74429406180c2 0x76c28243ed86c6) (w 0x14040d18bb68bc3 0xa545f948538a0e 0x241428f88bc93cf 0x5641c84aaf95a2)) (q (w 0xc42008a569563 0x295e2f68cf88063 0x295c445c88b108d 0x121c43b4ad1903a) (w 0x1046e38264965f 0x14c47094265868a 0x9942f6883d106e 0x12b45688345165e))))) (q (q (q (q (w 0x121c6aa8487090a 0x2b466ef8dce84cb 0x377c4264b2f890e 0x2cbe2438b2f16a3) (w 0x37aa4a0c94111cd 0x2cba5c0c36319d6 0x9962438c0304ca 0x99613284871941)) (q (w 0x261256dcadb0a05 0x18c416a498582d6 0xa541968398965f 0xd8c6758a60971f) (w 0x381c3ed87eb0fce 0x338c4344b978fc2 0xe6c1948dd4976f 0x306c3be8495125e))) (q (q (w 0x5d443b84b9141e 0x33ac2fb487786c6 0xa7c4398bee97bf 0x21de233887690e7) (w 0x24bc40e83150735 0x2eda5f2c77d092a 0x12141328b9710ee 0x244243bc061090e)) (q (w 0x25045c088bd19a6 0x2e5c5db836310ee 0x1841328485090e 0x306c5f2880c90ef) (w 0xd8c25c85eb141e 0x1ffc40988091aae 0x1845cb817510ee 0x121c242826508ce)))) (q (q (q (w 0x121c65084871806 0x16e02d897c84cb 0xe7a43bcb7d00a1 0x186a4a0c17d0532) (w 0x25f62d886c90eee 0x1dc0e88a63080d 0x298e1a28b67095e 0x1e724bec97d14b5)) (q (w 0x257430d40318062 0x25761b1897c8c37 0x23ea4bec5871689 0x258430c4b7d8c62) (w 0x2d3c1cf496199de 0x4925a7c29f0b62 0x14d4281412582ba 0xb3a5cbc5ab1703))) (q (q (w 0x16c441044018802 0x2cc42c58b36976f 0x2fce29a885317cb 0x20bc0ba8dfb0fe9) (w 0x1df4497893b0736 0x17b46ba88e7141e 0x295c0308ce906c6 0x20d2604cad11ace)) (q (w 0x2e3260dcc0900c2 0x29842fb883d0a1a 0x11ac507877712e6 0x2e362f583631086) (w 0x78420e820d13d5 0x248c22e8a610bee 0x1c0c4b982cd14b6 0x1dec3bb892f0d9e)))))) (q (q (q (q (q (w 0x12e42358a0f0efa 0x2e3447087a313d7 0x306c1b18c090bd6 0x30243fe8c09109a) (w 0x1ec44f588e88f47 0x27ae66f83630bd2 0x2e360ba83310735 0x1e8c6ab89eb1099)) (q (w 0x26a23d1c0611812 0x2cbc1cf49eb8a96 0x2cca597c7df02ea 0x24ec604c6db12ee) (w 0x286650c8a009837 0x1f82604cc091449 0x306c40d8c091432 0x335c20985a69037))) (q (q (w 0xd14307863119da 0x302660c84ad1432 0xa7c60dc63110cd 0x2b1c4334c3d8742) (w 0x21642f98b5f10c6 0x216c42b878d1422 0x1b6c4bb885f0972 0x1e360ba8329187a)) (q (w 0x215e22c80bb142d 0x26a41de81ab0c12 0x2fcc29a83d5135e 0x219c14f85f310c6) (w 0xca43c688650c62 0xfb460487e102ea 0x994030881b06aa 0x2d5c414478d8f46)))) (q (q (q (w 0x4c065481b9992 0x283c12a80b7113e 0x24dc4bb86b71796 0x1b6c36e803303ba) (w 0x24ec1938e1f0df6 0x17cc40d8295036a 0x183c2b784131432 0x4a460c84ad068a)) (q (w 0xc42009c36301da 0x1fa2065c30b024a 0x2fa411f860f0b46 0x183a092c3430196) (w 0x23823f4ccf71afa 0x185c0ed88e3172e 0x25dc5388a5b141e 0x216e2f98363126e))) (q (q (w 0x24ec6ee8a250249 0xd8c009885b0db6 0x2846318882c8027 0x1b6c49d8b93099e) (w 0x133e020836310b6 0x28945c986310fe5 0x104267885b0db6 0x9943c683630026)) (q (w 0x2c5c12f40138f46 0xc440ae83910506 0x169c4248cd70ad2 0x2d2451b841312ba) (w 0x2864318860f1096 0x20d460c84ad068a 0x5741628b2e82bb 0x210c41a84b906c6))))) (q (q (q (q (w 0x20645c48a0082bb 0x35ac3be892f0632 0x37243ef425f8082 0x1041f6825f1086) (w 0x994030801302ba 0x2d5c6a040138f46 0xd14307841316d6 0x1f20aec4ad1832)) (q (w 0x97e1a5807d882a 0x50c0a0801d0146 0x58c06b8119021e 0x1b440498bcb0606) (w 0x2d1c3be892f0d9e 0x12b40ae80411002 0x1ffc1b180cf1832 0x5761628a24803b))) (q (q (w 0x1ffc1b1801d0fb6 0x4c13288090ffa 0x17c4418401380c2 0x342a20ac93b003b) (w 0xc4405589290b1a 0x1dc203823f0616 0xd040678009183e 0x2ae20a87b300f2)) (q (w 0x48609083fd046d 0xc0c05b86970d6a 0x19dc0408bcb0602 0x1b1436786d10592) (w 0x1df40ee820902fa 0x2dcc0498399163a 0x104191888512c2 0x235c47480ab0972)))) (q (q (q (w 0x4a449d85f10f62 0x82642d86da8157 0x9940308cdd0156 0x101a055c0130f46) (w 0x241858c1f047e 0x3372188c0790682 0x4c03080ab06c6 0xff62f887f68157)) (q (w 0x33743d18209144a 0xd8c03080130156 0x2ae009806119ba 0x2ee43238c2d07a9) (w 0x31ac52d88490a6a 0x283c03c877d0d9e 0x482104c8431032 0x28ac180830301be))) (q (q (w 0x1ac436786d103ba 0x19cc3be89610d2a 0x1e2441f8d6b0972 0x2c7414e83631086) (w 0x10418e8b730732 0x213c09489e70412 0x2ac030883506c6 0x210a090c7a30026)) (q (w 0x82636d8977141e 0x18441a83630242 0x2e343ef41218156 0xd8c1048363109e) (w 0x1840558121106a 0x17c43fe40ab8026 0x2ac0098d108243 0x2222055cc030027)))))))))) (q (q (q (q (q (w 0x182422c42098fc6 0x162c6a2429d9352 0xa7220ac53509ca 0x346a14ec3bd0a96) (w 0x173c14e83d517e6 0x133e446860318e6 0x169e25c84691875 0x36f2267c4cf026d)) (q (w 0x1d242a589a91816 0x173c28c8bb71a36 0x7942f9889118e6 0x2234301889307b2) (w 0x1a5420a81368d2b 0x215413284cf08aa 0x4c055880300c2 0x4c69b80131072))) (q (q (w 0x1dec38185108157 0x4c055883884cb 0x2ae1b18ba88027 0x31ea20ac0131905) (w 0x133e30183631752 0x76c2d58b8111d9 0xd8c37d85c50be6 0x2fcc4d483d48d2b)) (q (w 0x209c33d859f0a6a 0x223c3188d350d2a 0x218426788ef10c2 0x4c447880b00c2) (w 0x17c447a4415882a 0x4c4228013082a 0x10560e387428027 0x141a267c2a719b1)))) (q (q (q (w 0x73c20a41f583ea 0x7344f48648882b 0x1a5e2c584e68d2b 0x21c0598c6116f1) (w 0xf5c30046b18892 0x1e360308ce887af 0x17b44118dd7105d 0x180c18a8329064e)) (q (w 0x1f8e1b1815c8f47 0xc04351823303d9 0x1041358081079a 0xe644a08a7108ba) (w 0x1b44381882f068a 0x1a5440e892f0d9e 0x283c47e877d0ef6 0x1f8c70388230be6))) (q (q (w 0x22f425c840101c2 0x1e8c2f688d31c0a 0x81c23384850062 0x1e341b186030026) (w 0x16402f807c8063 0x58c08c810f0282 0x24bc368839b0606 0xd140208b470efa)) (q (w 0x33c60c8dfb13da 0x57430187f51046 0x17b4473840101ae 0xc43c683630026) (w 0xef467c407d8f46 0x22f40ae87f51832 0x1f42f688e708d2 0xc63c683630062))))) (q (q (w 0x2a741fc83b90d61 0xbdc24380650aaa 0x217c64a885880fb 0x37ca087c86510ce) (w 0xc9c0668a191b32 0x304c287415d8652 0xbdc318842311c6 0xc04020426b890e)) (q (w 0x1b6c11782410d3a 0xe6c0f882230352 0x58c32e89670012 0x27dc088803700b2) (w 0x88e17b8487019e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(6,163418362088262686699541307398),(8,1459221259950268425),(9,9371954901325375021183),(12,990910678431768709),(14,138550008258604),(17,623994323982972075288208711813),(24,42208120929886769252999013275179425845),(32,1523770),(33,84628054328772927114387461),(39,9740061028098951421956),(40,9740205143287027277828),(41,193140408490553001469529890820),(45,8449514104402369257605),(48,1144037463540818073),(51,756688309946753156),(52,900812294115631236),(54,742798178566701107933872422941),(55,2292174757820739162940198795452420),(60,102815948365981),(62,5050914272049622592613405542391961),(64,14942214005766452543494),(68,869292046204256390),(72,75262532114492191258148977),(73,11806488200064876847136),(74,95668115996806),(77,12986944728738331500553),(78,111225344864159679268397065),(80,128451320029296518781566984),(85,4685981958109330333737),(101,103366643761308),(102,72544035579966148873822252),(109,1764762774112797123438590556241924),(113,10256632915856673923090),(114,10256777031044749778962),(116,10403119255),(117,12215107735),(135,72544035579971646431961142),(144,11275313192),(146,9334894769545576546332),(149,94902964506261945648914453),(155,125357210992693),(156,34564086254850299881791036889486205061),(157,1144046262788341951),(165,11807330373195262287903),(167,210015244001311),(171,7969822189595405746312),(173,84628386370172851560062996),(174,5132043910463343497271750873817141),(176,101167352037535),(178,119686534126683053747314694),(185,106389051217824415410790417),(192,2292152473993263838378638795153433),(193,1013405584475791494),(194,869290396399902854),(203,37222765357876624705280241754222755976),(206,10920940892388331905032),(222,89464348029139843910148101),(225,2028404381750012634529708617285636),(234,125355869667493),(235,8855473093254566387764),(236,3383639),(244,13208377720715449131055),(245,10846928735012546469922),(246,10847144907794660253730),(247,14905428608409210773538),(250,1044962120431902883),(256,819750800968704162),(257,1035923583082487970),(258,338959789730653713165015299394841028534405),(260,9334917254004850884672),(273,616545222472964867337916760124),(282,126941380510144312243609645),(294,4888526236156368524870305942093964),(299,1891547581784653856),(300,72544035706095530641711204),(303,76471826959056987764138116),(306,14130669884555758592073),(308,71333560125763489614766213),(309,626472923775715587631436783702),(310,1612345848115896367),(312,27039018126277227942404603511050983243172121018374),(314,1053944579265757355),(327,11806208975237907030048),(328,13577312601638340780073),(334,9335174023512826912916),(338,2271823009066154195719340926566406),(340,1085464828586475654),(341,25577260004510761416228180309431184015494511493124),(342,1085464828318040198),(346,1121523313090568345),(350,4868352767089857845237123508388004),(353,255046177048825342514161827862),(354,1445725305884565566),(362,1080956273908154417),(368,7010591510957521100953),(386,6369142134200515191263295030386714),(392,7969849226587675009158),(396,11806488200064876781609),(397,7084387479601428275229),(401,1135012671696379957),(410,1135012670756855861),(411,1135012669683114037),(414,10604470301),(442,869299743993495686),(443,1387190602873348132),(444,132506722279625),(446,869299743725060230),(452,1148522920890466438),(453,1148519072331587753),(474,262470492037476336092465086468),(475,1459221259950268420),(477,140204444475550),(484,37782916774043986845630496),(487,487302628425351562695454515688255405555718),(488,179227241021511),(489,252565762539074205341745987588),(490,1638599),(491,1121515067827224745),(492,1884359),(501,136904768544952),(502,837769594772398143),(506,8560194582591138570249),(510,138548934516764),(511,14942340130748496445506),(512,38386973837479376075546646),(514,108203546837467422882455593),(515,1917132),(516,12986944728738331992096),(522,1031424381568720950),(526,30830265051100522454581254),(527,2576128492272047016320048250077190),(528,2576145827663652890332513010057222),(529,136904701190297),(530,139103926198300),(531,17047478430),(532,1135035763789889564),(540,12396644407632368042000),(541,12396716465226405969936),(545,1080987069898653896),(546,1008921229187940496),(547,1080978823225868432),(548,1080987069898653840),(549,1080987069898621072),(573,109961364316249),(585,1932095923363209242),(597,128657692794932),(607,2576128491667288936085706539925510),(608,1058450378654703789),(609,58493130969887786348735114278743572510),(610,15034212510),(611,1144046262788341934),(614,16913301556),(615,56826413392396192471875724),(628,8707908163811694452905),(635,911158024905830677678377009191),(644,1121526064956645539),(648,12618036870511575359561),(669,8892402627246401446051),(670,72846303856306410151551112),(680,1260133678297397372783547089036082333574471686),(684,139654889193573),(690,15237582615368985927750),(696,111225861386506195044180016),(704,1080989263283986477),(715,16980517101),(722,314466089639638481471992438806),(723,106390158108042179981795401),(730,279807698138960988214537822225),(734,15053110678730052517934),(738,38387453349228756594982957),(739,1144046262788374758),(740,1080995317913796782),(741,1144046262788374702),(742,1148548761762881719),(744,4685968426419526008880),(752,1071984270166769703),(754,4056942472812143485196220003524660),(777,314470925711887851907893633044),(781,1544804498559189054),(805,105015240040582),(806,14352044320389790793794),(807,14499438098204019703812),(808,14647012050793696116740),(809,1582191373794258791636246970105860),(810,14794766178158820032578),(811,14610172612439680614406),(812,3318039),(813,628941550004225253878994804881),(815,13023824702788266934294),(816,3481897),(817,3547417),(818,1860034479021023257),(819,1013405584475758726),(821,3285257),(822,3350793),(823,855786744947376279),(824,14351918195407746891782),(825,14462598659850004201478),(826,129660245848911147956273160),(827,14794640053176776130566),(828,1878052727834763290),(829,125359358738485),(830,3481929),(831,3481959),(832,70126146975189502417502341),(833,3252503),(835,8892177417026584002700),(838,84931208228988104170799129),(840,3514649),(841,3449113),(843,1139539913912131748),(844,3416349),(845,3547421),(846,3383611),(847,10883876259756947587076),(848,3252519),(852,3449129),(853,93393688858179925933588505),(855,3547433),(859,3416365),(860,3547437),(861,3416373),(863,217895582757038166813528195080),(866,3547445),(867,26598655675502555197259796),(868,3449143),(871,3547447),(872,3547451),(873,3137851),(875,140203706007647),(876,9187546028826126966950),(882,3137857),(883,14499618272979467206722),(884,11806488200064876650521),(885,3252549),(886,3252551),(887,11806425167262682415121),(889,3449161),(890,3481969),(891,3514697),(893,38385793097221178323738662),(894,13355991172),(895,14610298737421724516418),(896,125907840114851),(897,3514711),(898,69520245237368733740368022),(902,38387564200831634429632553),(903,12654903335411828588576),(905,15637995689),(907,109962035494984),(908,92369849450536),(912,139648849444990),(917,3514721),(918,125355198283876),(920,3416421),(921,34156213156240481751449648),(922,3449191),(923,89070911914012),(926,10872717398),(928,2515288693821595319438654726225964),(929,100066430844982),(930,14905536726140376105006),(931,1261056276323049479),(935,89070643478552),(936,138549337817212),(939,123156175028320),(941,3088753),(942,131952268050544),(946,4464621025928092917792),(947,1040432130579177622),(948,309517654397539374763851620377),(949,15237474524030059487254),(952,2576145827361679770914531381215273),(953,6789181034780523896965),(954,1396163716931960857),(959,8412471988114417819676),(960,55617303037778584380014728),(962,455614528965879823710009999493),(963,94568872706092),(968,38387453524891685003911241),(969,89464679944441726964629529),(973,62870636635070970534658181),(975,1148520721598988442),(976,842273747243442339),(996,1134996177076527228),(1009,38386973832963681350492189),(1012,139103925928109),(1016,1139514622123343916),(1024,837761894030221352),(1027,1139547609754370076),(1037,76472675576855417123012652),(1038,628950013665680312978728550588),(1040,1860047126223708198),(1041,1117014211945234460),(1045,16644866148),(1056,96718677764131256136867865),(1065,8560329690579020873893),(1067,4462664962140102285638681428787232),(1070,1121522216062230676),(1080,111225344864155832655675433),(1081,2292152473993263838378639399133216),(1082,1860038329056813126),(1083,49186790657690541945617043362045624329),(1084,29319919527920164951162950),(1085,41210449367518525230849456903348486244),(1086,500914421643819640010762882085025894088710),(1087,84628386370166254490329113),(1088,129757943210201),(1089,2292174757820739162940200003551238),(1093,16644866100),(1112,111225344864155832655814697),(1121,1116981778298609784),(1123,127558852591751),(1125,3925084980185476507737392852832277893042388998),(1126,869299193969451174),(1128,11843561853637129216008),(1130,11806425149670294986797),(1132,136902688039081),(1134,812122821726079750340384202820),(1148,8449581673792694198408),(1163,36574175444402937182822429),(1164,11806425149670093676589),(1165,792356587398734402421600559159),(1166,83571004678233),(1167,106389051204313617468227613),(1168,106389641527145573267013661),(1169,12618009843965538787359),(1170,1139540462862295213),(1171,13208364209916567019561),(1173,13208364209916567281737),(1174,2150158270771006118228631549427716),(1175,3547457),(1176,1139541013557018724),(1177,1860056472475148375),(1178,176479737282648),(1179,3383607),(1180,2398355985748178812960),(1181,11806208975238309716009),(1182,3383655),(1183,138553767559240),(1185,3416445),(1186,3121473),(1187,11806353092076257116185),(1188,1085495068914458788),(1189,8449581673792694198425),(1190,9408879910273145839760),(1191,8523427186985137283208),(1192,1031417234474451076),(1193,1148547663124029610),(1194,314470926117851349313292787760),(1195,11806353092076257017881),(1196,3088713),(1197,3449175),(1199,75263897385234373928550453),(1200,4685896367176019271718),(1201,139104060145821),(1202,129757741351061),(1203,136904768422041),(1204,11806208974138462412825),(1205,106390158035981836896362528),(1206,29318849441101510674194452),(1207,1071983720276500646),(1208,129757741818020),(1209,3449209),(1210,314470925970277379679038332969),(1211,3383679),(1212,15302459464),(1213,1589806406616612896),(1214,1139543212782354484),(1215,13422764104),(1216,31133566376633007266406436),(1217,129757741351045),(1218,123616244075262640916799494),(1219,176475777458198),(1220,26296534932603932728623129),(1221,127558718529700),(1222,136904701305001),(1223,2150158270771006118235229424582662),(1224,58336906516562834594365585),(1225,8560118009301034098824),(1226,14966554779),(1227,279804976543085203773632880678),(1228,3137889),(1229,38387453493361539474456656),(1230,68177774510132),(1231,72846340790327503503016072),(1232,1062975419631304873),(1233,129757741654185),(1234,14130669882906088497225),(1235,105563988983872),(1236,129757943210185),(1237,833258850064728128),(1238,833258850064728116),(1239,127558718398628),(1240,125907571646628),(1241,1044961020786090153),(1242,1445688469291827220),(1243,1121522215793795256),(1244,10872717364),(1245,7416419867933875028104),(1246,136350314561656),(1247,2629933),(1248,36574175403855696391118880),(1249,1121522214787023001),(1250,20771479616322655426023469252228661254),(1251,1121523864054464665),(1252,15705350341),(1253,279807698175818435469571915808),(1254,1445703313302937625),(1255,8560158545546373832840),(1256,869295345141883030),(1257,828762948092846230),(1258,911200946126250429721539641392),(1259,7010591510957722460310),(1260,55617340003330373889319048),(1261,594281344819634413499311063176),(1262,136904768561336),(1263,1148524020201087126),(1264,36573843362462369485029408),(1265,36574175336292354722398233),(1266,136904768299161),(1268,1139543212245196964),(1269,136905037226185),(1271,70126146975197199200444552),(1272,6936818033366131671174),(1273,138550008356925),(1274,1139515171880018074),(1275,9187307297360724541576),(1276,9298023787845046935576),(1277,7010586999660439797894),(1278,136902688121001),(1279,136902688047273),(1280,139104060022941),(1281,66526963769396),(1282,1031445275444060308),(1283,7969714102104837243016),(1284,855784545856987286),(1285,1148521271623278762),(1286,1148520721666203798),(1287,1720444883154165822),(1288,1139547606466035756),(1289,614073876456585538401729577080),(1290,139103724937417),(1291,19647258416743740181053460),(1292,16979959965),(1293,1148522920622030982),(1294,846779546565206189),(1295,11584848045254686203930),(1296,1139538264442904745),(1297,139102986403949),(1298,11806353092076257058845),(1299,846779546565075101),(1300,12215083159),(1301,1396185707433091094),(1302,19647000139802112772251668),(1303,11806353092076055748637),(1304,1117018059966849061),(1305,99135754527523827993837585),(1306,13208440776058034642985),(1308,1148547113166889158),(1309,111225344855152483302383633),(1310,115457101755155197662519358),(1311,1044945627757355141),(1312,1085496718383685828),(1313,1062976521021759651),(1314,1085496718383702182),(1315,11806488200064943972400),(1316,8523265057397478129798),(1317,1085496718383702214),(1318,127558718136453),(1319,127008962584740),(1320,38387564200831634429665321),(1321,13245230645675735433252),(1322,2892105),(1323,16644866101),(1324,8523427187535362990246),(1325,1396172513494884393),(1326,1693419987324706841),(1327,812122821504678280811744927752),(1328,1693419986854944809),(1329,9335083928427649278085),(1330,217897094172643672122158424069),(1331,1044961021121560709),(1332,71334187369106840803901597),(1333,855785096552456355),(1334,1062976521021759652),(1335,9335174024613210726569),(1337,2048741269480400219812491260272662),(1338,2292130184724847454198364400459796),(1339,1396149973036687401),(1340,11806208975238712238105),(1341,106389641527147773028802592),(1342,2695489),(1343,279803768023152512159233417241),(1344,257511175503540295367609548808),(1345,136897654390880),(1346,1085497268072390820),(1347,257511175429753319072771342344),(1348,299612925157436709689146867741),(1349,1040435979876753577),(1350,1947311891813782304172406491709446),(1351,71334187369105191335133341),(1352,1445712109395959849),(1353,299615645498785259636723654688),(1354,106389641527147772021833753),(1355,12885893184),(1356,1396163717401862169),(1357,828762948092846232),(1359,17046683769),(1360,812120101421584147896101838865),(1361,1013420430231576724),(1362,76775976996956345874759733),(1363,89464680070535919931039752),(1364,139654889193525),(1365,17046683773),(1366,9372081002112122069045),(1367,9150620998436670742569),(1368,9371810785588483047585),(1369,257519941175138855090450382916),(1370,279805582186735269287180181572),(1371,1148550411634647238),(1372,1540314091594899526),(1373,66497856833785376866992273),(1374,12618009845614873600070),(1375,855784545857069209),(1376,1062977070777573509),(1377,131403183644834),(1378,837765198806908986),(1379,139104396026057),(1380,111225344855152483302449200),(1381,62870636635070971071570060),(1382,76775940193564933706293440),(1383,69822587350213336656715910),(1384,16913465397),(1385,1026913077574344741),(1386,855785096551391255),(1387,240188780625111997797395562521),(1388,1026915276597567525),(1389,11438053309970087657527),(1390,1058450378587480221),(1391,104465954168967),(1392,472949921420412164803229081740),(1393,210564597743704),(1394,1058441031329284259),(1395,11363464594522804396052),(1396,139653278580789),(1397,13208440776058035019814),(1398,13614165527149926465544),(1399,2292179711696774707165239630397465),(1400,111225344855152482161369129),(1401,1616840650576674838),(1402,1400667868462891030),(1403,106179065807071620372715647736749119029252),(1404,1121519460839850048),(1405,99136086609449551411879961),(1406,1058448727910678691),(1407,13577871053491303743536),(1408,1396149973036728345),(1409,2150098839976533167854894152990724),(1410,89464347812967062064930824),(1411,97020134343202075430125576),(1412,8560329690575329017911),(1413,2695465),(1414,1121523865061089449),(1415,139104932053056),(1416,139104396091436),(1417,89464679944432381115793433),(1418,1067482317055287450),(1419,1121527164602753190),(1420,10921224649951181832200),(1421,1085496718316232877),(1423,1720444884228038718),(1424,1121523315305423032),(1425,99139259480963673854910532),(1426,70619943367099216258004313766825107504),(1427,1445725306958438462),(1428,38387564200831634563891248),(1429,38387564200831634429665328),(1430,13577880128860883583024),(1432,9372026982013452738758),(1433,14094321378694709887030),(1434,139104060407869),(1435,1121526065091354788),(1436,13023910282177444184112),(1437,2810137),(1438,819750801170038951),(1439,1008892082800304153),(1440,101167352037528),(1441,1080995318115123374),(1442,15705145396),(1443,14093884482798926438459),(1444,139104127590452),(1445,119688341966159519812812806),(1446,19647258416742091249156116),(1447,314470925933343356385992450080),(1448,16913465396),(1449,128656552230976),(1450,732917933985353549356053225480),(1451,1139539913710731452),(1452,38387564223371075928965168),(1453,132506520756425),(1454,1720444880603570199),(1455,1720444884228038750),(1456,1121523315909402808),(1457,14093884491596093202491),(1458,1720444882952659003),(1459,1139536614571606189),(1460,127558851878951),(1461,128656552034344),(1462,1720444884227678255),(1463,25636626511),(1464,139096677154868),(1466,1720480069539733607),(1467,1585320401054588960),(1469,1135039613154730108),(1470,1139547610224132196),(1471,1139547060871864440),(1473,732932442903541865608020099113),(1474,828762947824410776),(1475,864785694038827049),(1477,139104127590512),(1478,11806479210458210877469),(1479,11806208975237772812317),(1480,1139543212379906244),(1481,96718751551107552183230505),(1482,138554170245244),(1484,402940849268354554979701151309569871519752),(1485,89464347821974261319671843),(1486,1860035030454681622),(1487,11806208974137992618001),(1488,1040440377855991919),(1489,8302025743848535490655),(1490,1071984270166646947),(1491,210022760964190),(1493,1121524407165583412),(1494,4685909891718998056985),(1495,4685909891718796730393),(1496,96718234826097956214775833),(1497,34155991723240808589426696),(1498,3800421132487614603289),(1499,15237582624166152822822),(1500,8560329690579020873890),(1501,1720444884026662999),(1502,102262970523709),(1503,2892057),(1504,38387564232380474274332752),(1505,69952732866675862573834055676009324552),(1506,2576145825246207174060566898851862),(1507,53174251895101139983896485984649682976),(1508,84628054184646193965113349),(1509,1396185707835744278),(1510,128654404575399),(1511,105565599539261),(1512,138542827675707),(1513,3023169),(1514,11843318661460032880688),(1515,18777536198219978401174215792364224537),(1516,11806353092076257116191),(1517,11806353092076122857503),(1518,299612925157369155694736310301),(1519,38387859353258007475183678),(1520,125905692565638),(1521,50477338950847985982283821),(1522,5152358512251890443229870006255780),(1523,1860056471602651198),(1525,84628386433217747979804692),(1526,31133049917325893372657684),(1527,106389641527148872540430368),(1528,1040435979809480854),(1529,5152358512251890438725168786751656),(1530,1481732661755559958),(1531,28413003779731519931858964),(1532,812122821726039217393512292360),(1533,34155954825249611298766895),(1534,1076465876877131934),(1535,227057674731582),(1536,1040457419346722981),(1538,21103644591356310488466182758950109190),(1539,89464680070535919931039782),(1542,65289410742128095838478472),(1543,2150175607069896720337866078683142),(1544,1121523316177961144),(1545,1121522215793655977),(1546,136904566972569),(1547,1860056472676524094),(1548,1139529466135158937),(1549,1139547607137124406),(1550,990910679035838597),(1552,14130642845363660619801),(1553,15975276702193544249352),(1554,172881887523589297107181947861687311925254),(1555,11806353092076122800153),(1556,12618036868861905264713),(1557,8707908133023556337716),(1559,1139543210634739869),(1560,136896714637376),(1561,1148550411701772454),(1562,65288746528717261757423752),(1563,106390158035981287140491293),(1564,8449455557608085938316),(1565,106389641527148872808988745),(1567,106390158035981287140098077),(1568,11584834533905108541466),(1569,9372085530455996473470),(1570,84628386370159656816549908),(1571,1139547061073256568),(1572,11806425149670295044137),(1573,1121523315305283753),(1574,108312969625734),(1575,628948804444721803116758360198),(1576,138553766936697),(1577,1121523314097316009),(1578,15906676909),(1579,8560118005452542083217),(1580,990902432094724249),(1581,127558718169252),(1582,7379269648765816676404),(1583,1121523315305275561),(1585,16913301625),(1586,1121485376516390976),(1587,66797837443603830936158240),(1588,15301845044),(1589,1867901),(1590,136896714555456),(1591,869299193969320086),(1592,1121528811252318272),(1593,136897520074816),(1594,1121490873671974956),(1595,864785694039130161),(1596,1121528257067319408),(1597,1121519460839981152),(1598,14093884482798926389303),(1599,1080994217730908304),(1600,70126146975193350909526149),(1601,136354475016245),(1602,66497856833787026402918545),(1603,70124486732196270763475077),(1604,8560118007651766509701),(1605,309519165960682791220285775897),(1606,12349530247),(1607,7563903741933061734533),(1608,106389051208817216156344337),(1609,1071984270166532259),(1610,4685981958111478079561),(1611,871548175221081536211844669472),(1612,89070979162164),(1613,1139540462862295197),(1614,842274297670394025),(1615,1040457421292904614),(1617,12618144956902229598230),(1618,1031417234474434612),(1619,1116981778567045240),(1620,74958086829595815662329929),(1621,1040457421293019305),(1622,1117018613012013176),(1623,1116958684795838537),(1624,4766646060626792949985613248184326),(1625,812122821726079750339444654148),(1626,1026915284315185189),(1627,17046683749),(1628,1058449279075852442),(1629,900812295256481924),(1630,65288783480748355504734344),(1631,7969822186288145670153),(1632,89464680079549715785760804),(1633,126455314186407),(1634,65803276402610448316467349202323881990),(1635,136355146989688),(1637,1135039613155188860),(1638,119988322805682997972582406),(1639,76167012617679747336855600),(1640,628931575259332240216985731235),(1642,9371972910221762240575),(1643,1067482317055295675),(1645,16912924726),(1648,84628386437713650757320721),(1649,12214804534),(1650,132504104648758),(1651,138553767411766),(1655,1396185707433091110),(1656,76775645018635406199291944),(1657,140204443435060),(1658,136897654161460),(1660,136354743648309),(1661,4685968426419391750192),(1662,19647258416743740181028889),(1663,4706053881015717916512963284738210),(1664,15033409632),(1665,16913268832),(1666,10201571352),(1667,1080989268317118505),(1668,138553766936629),(1669,16913301628),(1670,2064612),(1671,138549739823144),(1672,16912810024),(1673,1080990369708310633),(1674,15301845092),(1675,14094393462677026881588),(1676,1139539363417817152),(1677,628946083992661247586210603072),(1678,15436062822),(1679,125357747929141),(1680,15033213024),(1681,15302656096),(1683,16107995248),(1684,8412616109903590531145),(1685,29319661151891647279341588),(1686,138553767755872),(1687,15301525557),(1688,1867862),(1689,732933046185576318278356566052),(1690,8855446054062535483441),(1691,138551350526005),(1692,16913006656),(1693,16913301557),(1694,16107151472),(1695,16913399920),(1696,125355600289832),(1697,15302197288),(1698,9335119983066949877824),(1699,96718234970215894344900633),(1701,138554572144693),(1702,819750800968704165),(1703,12885925952),(1704,16644964464),(1705,11275280424),(1708,16643981413),(1709,16644866168),(1710,8707800064226497896588),(1712,138554573095024),(1713,15301812276),(1714,1867897),(1716,8523251546599267180693),(1717,14094150211670286802996),(1718,1121521659997356128),(1719,9335169521013583585400),(1720,1139547061072797816),(1721,36574175403855696256901152),(1722,76473708707076144965853237),(1723,1080973869852729385),(1724,129757741613093),(1725,990910678767403141),(1727,626472619662350487939342082069),(1728,128658431582372),(1729,139104127631589),(1730,16980484325),(1731,1720506457818644542),(1732,139102986404013),(1733,1148520721598955670),(1734,1139539913710534820),(1735,65288783381669163501232261),(1736,1148547113099509926),(1737,130857387237542),(1738,1139523418284466333),(1739,9334908288592877297821),(1740,594280739471010633980314312732),(1742,1148518521636069520),(1743,1044962120432017571),(1744,1139536612960870564),(1745,824251651682672790),(1746,7969880750134926712968),(1747,1121523316177813670),(1748,8620598555549823830419928579907620),(1749,9408902456312050704557),(1750,783714856385847430),(1751,11806425149670160785455),(1752,1117025214645706872),(1753,1062975419295572101),(1754,129757741424773),(1755,74961924067654159196782712),(1756,4706091014682797406519399298433158),(1757,99139628415845147576156228),(1759,1040434330542137494),(1760,16913465464),(1762,132506990715081),(1763,11843381705806361141307),(1765,4685909891719199416349),(1766,9297888682611179692156),(1768,1135012671696412733),(1769,1134999469436674088),(1770,42208120929886770286192287701105279005),(1772,138551350992960),(1773,628950013665657777386257883188),(1775,2064505),(1776,1540300898059354179),(1777,1139536614571597997),(1778,55617340003333672759754888),(1779,11806208974138261184544),(1780,729669461565677620),(1782,1071986469458370733),(1783,6346382558636177530924),(1784,136352327270453),(1785,85767678861373),(1788,16175112393),(1789,76776124715046115403473053),(1790,1540282755513507847),(1791,299612925157436709688140177437),(1792,991318),(1793,69520245237368733807599784),(1796,55616823408919120069165201),(1797,8855337945131960246324),(1798,455614226734465457947457683590),(1799,139654620758069),(1800,11806208970289970487328),(1801,38387859353258007407894587),(1802,12618144970096973111318),(1803,115460939060776880718209118),(1805,8120967257),(1806,15436030054),(1807,2398355981899217051668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472778,get4 s2472778 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472778 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c0a0805904bd 0x3ac042817f02ae 0x306425682231452 0x5fe17b8487019e) (w 0x18c42118d9904d5 0x238c58f88e48447 0x289436d89770c62 0x1b6c4bb8a0f06c6)) (q (w 0x5740bf8223144a 0xf5c03e810f06c6 0x121c17b84230c62 0xc600980610062) (w 0x5763078c2f12f9 0x5fe1b182c50735 0x211a0aec4ad02b9 0x212429281db193e))) (q (q (w 0x20dc2f28e1312c2 0xd8c1ea815d068a 0x57641e884d0972 0x119c41a88430c92) (w 0x4c018848500c2 0x3752111c0310fbe 0x5d425c836318ce 0x18423388351086)) (q (w 0x5d40bf82230062 0x18441a88430446 0x72c00442238062 0x19241588263038a) (w 0x12a45a2858f047e 0xc6c19688191baa 0xc543c58ddb0fbe 0x212c1de815c84bf)))) (q (q (q (w 0x24bc2f58919108e 0x11ac41b8d6b0efa 0x376c4218819068a 0x4c1118c191bf6) (w 0xc40308835109a 0x5d40bf884282bb 0x97c41a815d0fbe 0x57603080130062)) (q (w 0x75a0bfcd990fd5 0x108c31883d700fa 0xc40ae848705ee 0x2d42018c01300c2) (w 0x88e018815d95a2 0x191c12fc55312cd 0x88c009803105ee 0x88e29c84ea8063))) (q (q (w 0x346a135c0311be1 0x108c31883d700fa 0x2234135848705ee 0x1f6018801300c2) (w 0x2234211825f1a35 0x4c6ec88971356 0x27fc018883900fa 0x1f46ec88971356)) (q (w 0xc600980311072 0x1f62a682f70409 0x320a102c4f107b1 0xbdc4af425f8062) (w 0xc4009825f090e 0x9ae369830084bf 0x211203ec00500f9 0x383c018c03104be))))) (q (q (q (q (w 0xac6025865284bf 0x7d2162c1e51981 0x13dc1f141f58a82 0x24dc37986f5059a) (w 0xe6436d86df0dc2 0xf5e50c88328773 0x226c19483270ff2 0x221c1ab83b887f3)) (q (w 0x11a45f983451212 0xf545ab84310a5e 0x21b41de89c91182 0x12b440b829f0b9e) (w 0x121c60c88eb0766 0x36a414e88c08773 0x1aa416289090a6a 0xe8405d86df0dc2))) (q (q (w 0xee43fc8175145a 0x21b40da85f31202 0xee640b829f090e 0xb1448485351b51) (w 0x24242a888ea89ef 0x14bc27b81ab166e 0x1aa437088ad0f6a 0xa7c0ba83a10dbe)) (q (w 0x13dc4f588c089ef 0x1fe42f989010b3e 0x226c1dc883307ae 0xee640b83f910da) (w 0xee61dc8631121d 0x121c1dc82f71549 0x18401888f704be 0x304a030c03110a2)))) (q (q (q (w 0x184554425f85ee 0xc442880618062 0xee625b86188063 0x185c25e85b90ced) (w 0x128438e86550c32 0x298c3a743b98772 0x168c30743d780f2 0x12de6cb8a1087f3)) (q (w 0x98a27bc5551619 0x134a287c58f047e 0x1b6c4bb84090772 0x10021dcc6e30e56) (w 0x26c07c440181ba 0x14962a686968137 0x183a2a8c66d0e15 0x154c4a445b98b3a))) (q (q (w 0x19762c8860e8bcb 0x13a62a6859f09d1 0x19b62c885490bcd 0x16e212bc69304ad) (w 0x1cac5bb44af895e 0x33bc5b486168b73 0x45a34ac93712ee 0x2b7c4fd805f0326)) (q (w 0x16c428b84f88d2f 0x204a369c3cd0d63 0x241a385c51b0a3e 0x1e3624586331822) (w 0x45a3d1c48b1821 0xa7c594483380be 0x219624489b690b7 0x2a32436c5ef11f5)))))) (q (q (q (q (q (w 0xafa442c047009a 0x78c44242bf8472 0x146414f8cc10432 0x1aa45aa80f2910b) (w 0x2e7c02386df0d26 0x2e0c59b40f382ee 0x1dc4dc41778a6a 0x7b2443c0790292)) (q (w 0x140a0d0c3010342 0x19420f6cb37165a 0x21407548f783ba 0x76c52984fe81d7) (w 0x212c38688489233 0x25062c58b6a9253 0x1efa4a4c48909ed 0x16345a2495d85ee))) (q (q (w 0x15bc2ea495f8b42 0xa8c0b883a092fb 0x1764205843882e3 0x16c436982a38baa) (w 0x85a4d5c6710e0e 0x1e0c14f89b78a5a 0x183a017c02f0066 0x17c11247839692)) (q (w 0x9f613e8b3c93cf 0x2dea4f6c5911995 0xf6c69445998b32 0x28a61c98dd09423) (w 0x264251bc207155d 0x11d465749918322 0x26ce29c89b294a7 0x107218dc1290635)))) (q (q (q (w 0xd0c287441d806a 0x298e1a58d948a1f 0x1e12538c0071c19 0x120c14e47858006) (w 0x2a361a28d96853b 0x33f24bac51912e9 0xa542e24a9d8652 0x2a961938b4c8b8b)) (q (w 0x12da4b0c36912c1 0xd0444344b7868a 0x2abe1728db8910f 0x179234bc2eb0d2d) (w 0x21409c45e5839a 0x2b7e0e48da08273 0x8d218dc3930635 0x11bc4d242358aea))) (q (q (w 0x1f60e7807c934b 0x22120c0c4770301 0x288c2ea441b8836 0x14e451048858b62) (w 0x6860d08cee963b 0x196418180b901c9 0x2db40d08b5d0d46 0x2a9441746599456)) (q (w 0x2112351c84d1026 0xcc27e4b298c66 0x12e41324033806a 0x27242724035941e) (w 0x1f1a596c5dd0b7e 0x2cbe24187cb192a 0x2b6a59ecc950f95 0x17cc3e74adb8b56))))) (q (q (q (q (w 0x330c3188c4e969b 0xb6c16e80e90626 0xd8c3e187c1191a 0x2d56308835506ba) (w 0x1f442d585350a01 0xf5414f8b2f0ee2 0x1f2c25c84830f8e 0x1f4a3b8c47f0f9a)) (q (w 0x2d543b88b5d8c62 0x1f5c103848307aa 0x1dc63df8b4d1a0a 0x1dc2463c8c7189d) (w 0x15bc4f547718bfa 0x2d5643885d50f8e 0x2da65ab84af080d 0x5d43dc8b6b868a))) (q (q (w 0x2d543aa892f0742 0x14642d88a510f86 0xf5c3dc4b73853e 0xc9c19487c30f7a) (w 0x36140bb43d7862e 0x1b7c3548b550b56 0x215a5aac6e10dea 0x1f1c52783bd0356)) (q (w 0xa7c1d08b550a5e 0x215e1eb86310fa6 0x1f0e5c98b6b0f85 0x293c14e81ab06ed) (w 0x2d5435d852f0f8e 0x5d43dc87c30dba 0x1f345b987d110ae 0x18c43e9829f0c66)))) (q (q (q (w 0x1f4214ecb4d07ae 0x14bc2d585b102ee 0x1bd44f587c71162 0xe8436f86e10d52) (w 0x101c3dc858b02ea 0xf5c14e84a9095a 0x2d3431887d3053e 0x34143eb86330f9a)) (q (w 0x1f420bbc7bf0ee2 0x18c43e98b2f18a6 0x120c1ea847f0f9a 0x327c5f187bc853b) (w 0xf5459787d1163a 0x1f0423f87cd0906 0x17cc3e78b5d053a 0x1eec3df8d050fae))) (q (q (w 0x2cf43e9429d82ee 0x1f1c2a987d10f9a 0x13dc5868c5f0c66 0x13de5a687be87af) (w 0x24bc27488d50f79 0x28f43e3877d077a 0x18cc3e68b5d192a 0x1f2c1eb87c106c6)) (q (w 0x25dc6c3896e8ee3 0x1bec36d84b903b6 0x18cc14d88d50f9a 0x18c458e87d30f7a) (w 0x13dc3e587710fa2 0x1f5c1eb87c106c6 0x5dc3dd829d1a0a 0x122c01841778f7e))))))) (q (q (q (q (q (q (w 0x33c2538886853b 0x2ef419887df0316 0xf5e319884e8317 0x184442380310bde) (w 0xc44337448b8726 0x1dc60688d8e89ef 0x1ee60bb85f10915 0x122a158c0450561)) (q (w 0x23fa3ddc1770be6 0xe4c03087b90c66 0x1eec0bb848b0c22 0x15ec21a84be8917) (w 0x17542ec8b5f0ae6 0x24f439a87490eee 0xf344ba84f90b62 0xbbc432883d1086))) (q (q (w 0xa7c0558519106a 0xc441d87890b62 0x212a25fc6110726 0x1ff425f85738c7a) (w 0xf5c30883930062 0xf5e30883930062 0x24dc4bb8adb0c2d 0xd8c29a8a470db6)) (q (w 0x12fc0c589f2897f 0x18cc16a8835109e 0x21243d1863d05de 0xe4c308803107ae) (w 0x2438084068317 0xf5e4e4845901a2 0xf5e1eb858d1bd9 0x4ec2b584f705b9)))) (q (q (q (w 0x25c209dc3d70b8e 0x62a1ebc58d17c2 0x12fe0bb848b0be2 0x17141aa891905b5) (w 0xf5c5ca44f7836a 0x13dc418813b0946 0x23a466783cd0082 0x243428685b1053e)) (q (w 0x219431e8967117e 0x18441c9806105de 0x243209dc7b309e2 0x21ac05583d78c7a) (w 0xa7425f88150276 0x62c308839300c2 0x18431981770916 0x122c0c586110726))) (q (q (w 0x17c43c6413b82ee 0x18441c9806105de 0x159c59b44bf8316 0x2cc4280885309ef) (w 0x241c29a83d50b8f 0x291a3c6c6110be2 0x116419b80bb136a 0x140a3d1c39318b2)) (q (w 0x159c00d81d30346 0x13645ca83fb0b1a 0x13940d587a30946 0x17c4483886b149e) (w 0xa7c3c6854b077a 0x62c3088061053a 0x18cc0c58d4b0726 0xe4c0c5861100c2))))) (q (q (q (q (w 0x62c30880610c7a 0x18cc68743fb8726 0x18409d84bf07f6 0xe4c30881770316) (w 0xa74245825f0916 0x4ee308839302ee 0x2a142728d9f1899 0x120434b41778a66)) (q (w 0xa7606884588317 0x68c0d2866f05c5 0x122e09d8dc087f7 0xa7225fc13b1ab5) (w 0x2bf44e4429d878e 0x7f46cf845909c6 0x58c5d144e39ad2 0x24bc3bb8bc716be))) (q (q (w 0x1ccc39d87350856 0x242c14f85b10d62 0x241451b83cd0c6e 0x10447383d509c6) (w 0x22f4409835506ba 0x12fc14e89bd1aea 0x18424584a50902 0x1f5442686110726)) (q (w 0x2e8448244e38276 0x242c14f885b0ba2 0x35d4409863707aa 0x1294240829d137a) (w 0x2134308839300c2 0x12fc271813b0faa 0x3446bd44e38916 0xd541fd834c8d2f)))) (q (q (q (w 0x311c70f860f09da 0x2b7c22c882f0176 0x26f425f83bd1832 0x120440984e30d2e) (w 0xe4c030848b094a 0x4ec3ea884d0c22 0x1cd43bb8614869b 0x12cc35081eb09fe)) (q (w 0x2cc04b84db1696 0x3f41208225012a 0x275c02080e701fe 0xd541ae83650316) (w 0x12043d788d30f5a 0x18441c98061094a 0xbac10382cb109a 0x7cc0cd813b0faa))) (q (q (w 0x186c23240b38b62 0x275c26d80d70966 0x22142ec83070856 0x20bc333829b01fb) (w 0xbac3d787a10482 0x2cc60b87490b62 0xf3428b81f30352 0x239c1ea8cab120a)) (q (w 0x71c4f4890b117a 0x1294240829d137a 0xe4c3ea8061097e 0xd34245884d0c22) (w 0x9ac5b140ff8276 0x145c05980ff0082 0x27a40d4890b045e 0x24140f981c7079a)))))) (q (q (q (q (q (w 0x35d414e8cab137a 0x22f447383d5097e 0x18424584a50902 0x1f5442686110726) (w 0x3562059c34d0276 0x153c4f740ff8276 0x1944de80ff11fa 0xd3417580b30d2e)) (q (w 0x18424584a50902 0x1f5442686110726 0x32fc10c40b38276 0x1aec3548bcb0592) (w 0x1b6c36e86df126e 0xd8c14f852f1892 0x7ae31b890a8317 0x22f425f8d750316))) (q (q (w 0x1f54030848b0902 0x204c434884d0c22 0x2cc1c9813b05f6 0x241438681ea8317) (w 0x3fc47e8d6f1aea 0x18424588130316 0x213430883930faa 0x3fe09d80b310d2)) (q (w 0x16c44828c471485 0x2cc434829b19f6 0x71c4f4890b1aea 0x1294240829d137a) (w 0x18441c987d500c2 0x4ec07f848b109a 0xe6c09582c88317 0x1df449786c50da2)))) (q (q (q (w 0x28040208b630fea 0x2c742cf8de3120a 0x27a4485818b105e 0x35d414e89bd038e) (w 0x18424584a50902 0xd8c3ea86110726 0x4ec42680b310d2 0x4ec4268cf901fe)) (q (w 0x68406f869e8167 0x4ae14e89bc81ff 0xe4c17581f319a1 0x2cc0d587d50c22) (w 0x3334359418b8276 0x185c2b18237023a 0x25dc180830316da 0xd745c986db0d3a))) (q (q (w 0x378c50080410fea 0x22a40da882f0b3e 0x66c6ba80b30f5a 0x12fc24584a50256) (w 0x18441c980610902 0x68609d87d5109a 0xd541b18abf10d1 0x120424584a50256)) (q (w 0x2134308839300c2 0x68440984bf0faa 0x1d2407e426b8276 0x16c428b83cd182e) (w 0x32ac12089050cce 0x7cc47383d50352 0x4ac45e87af05d6 0x291a07ec4a50902))))) (q (q (q (q (w 0x14e46494307964e 0x9042e58307120a 0x1bec0ed8afd0352 0xa6c13580fd10d2) (w 0x2cc0d58de3105e 0x12940958d750b9e 0xe4c03084810916 0x12fc3ea884d0c22)) (q (w 0x3f609d81a11026 0x19645158b6d01fd 0x2cac49b869d12ee 0x246c0df829b0db6) (w 0x2cc3d688a9105e 0x1041ae819b0b9e 0x4ac07e818b10d2 0xe4c0308481094a))) (q (q (w 0x68440987d50c22 0x213425f848b1aea 0x1b4c07240ff8276 0xc0c0b2811d0d06) (w 0x19fc1cd814b1456 0xa4c49786cf0da2 0x2cac3fa877d0ef2 0x167c4828a0116c6)) (q (w 0xd7443480ff163a 0x204c07e80410316 0x12946ba812b0342 0x1eb445e84bf0916) (w 0xe4c030848111a6 0x4ec3ea884d0c22 0xef456f882e81cb 0x3f64268a31036a)))) (q (q (q (w 0x3f440989b119f1 0x122c2528697137a 0xe4c030848101ca 0x4ec3ea884d0c22) (w 0x122a059c0b30356 0x184059890b0c6e 0xe4c09d884d0faa 0x77c06d40b38c22)) (q (w 0x11c446f40e5842a 0x3742d240fd88ee 0x20d442280ff86c6 0x60c443414b9086) (w 0x129c0048a1d01a6 0x1e2c4f987df00f2 0x135452a83e682cb 0x2af424b870e8317))) (q (q (w 0x2bec53e89568337 0x192c57041a1853e 0x72c03b8887028e 0x129c18889b901a6) (w 0x85603c878b08fe 0x3e2120c295150d 0x26d41cd425784ae 0x37f2135c16d018a)) (q (w 0x2fb2183c7471676 0x16e21a6c36501b6 0x2dbc462877b02f6 0x1196069814887f7) (w 0x60c04a80750ea2 0x1e41a083830702 0x122e25387b30622 0x210a25fc6110c8d)))))))) (q (q (q (q (q (q (q (w 0x17543a4893d1256 0x138e2d8852f0afa 0x1aa45cc84711085 0x5b45d886df0d26) (w 0x138c40c83110fbe 0x1343c5847f1092 0x216a271c83d0a5e 0x138e42484e306aa)) (q (w 0xb5427183d5189d 0x18443c587fd1096 0x592271c0b30c7a 0x343427183150662) (w 0x18f4608892882cb 0xe4c3fe883505f2 0x2122271c47f01da 0x18f4608884b0156))) (q (q (w 0x138c6e9883505f2 0x2cc076839302ca 0x7b20b2c47f1a1a 0x7b610b81ab03b6) (w 0x14d435486f51a66 0xe6442486df0dc2 0xb540268a510a5e 0x18f441e87fd1096)) (q (w 0xd7468680b301da 0x5960b28041063a 0x13429781ed0f25 0x8520f6c29f0a6a) (w 0x206410ac7df0682 0x291c1cd829b02da 0x2c7c3be892f09c7 0x2c3441a857306c6)))) (q (q (q (w 0x138a2b1c47f0a9a 0x324c4dc44e386c6 0x1b6c4bb86170b56 0x18f4526884b09c6) (w 0x20d41b185631092 0x138e23f854d161a 0x138c198821513e5 0x1ddc31e8d16842b)) (q (w 0x2722271cb010d92 0x7344d98b370b1a 0x1b6c523829b1032 0x138c31e884b0d2a) (w 0x1045de83ed106a 0x5942a68b0d042a 0x59623f8d0d0166 0x85628b85191009))) (q (q (w 0x854407852f1171 0x158e29a88c689c7 0x1d0a0b2c5f102c9 0x21d434445a583ea) (w 0x10b42198c248b73 0x147c0cd818b0f22 0x20620cdc4b9079a 0x1340cd461b8be2)) (q (w 0xc1c41d883d1092 0x5ec1fd88430972 0x66e1b28367108a 0xfee07e846d1165) (w 0x283c41e82651091 0xfec0cd88430972 0xfec45a419b908a 0x17c40cd40fd81fa))))) (q (q (q (q (w 0x140459686468337 0x66c09042658a6a 0x18441c983d504ca 0x4860b28d0d0166) (w 0x220cdc59309c9 0x3b454d8c8d149a 0x2eb21fdc54d05da 0x20d4421859386c6)) (q (w 0xfec680864b8be2 0x343405981650242 0x24f43a689aa8243 0x3da0b2c6a50d52) (w 0x36c05f876b0d12 0x1e4c0ce81b9199a 0x16c42da8b4b02ca 0xd9c1b28563120e))) (q (q (w 0x1ec445588d70c22 0x2434297829f009a 0x122c19b416588e2 0x1b6c4188399066f) (w 0xe4c2d88c170b8a 0x158c48343fb853e 0x1844427816507f6 0x11fc31e890d0992)) (q (w 0x1aa437a81ec82cb 0xe6448386df0dc2 0xa7c1ae8bd114a2 0xf540b288e887f7) (w 0x24341fd8041117e 0x22fc68680b30c7a 0x18f42e341658242 0x23a45da89070a6a)))) (q (q (q (w 0x21ac40a88bf07aa 0x2cc308881502ca 0xb3a0b2c1211a1a 0x21ac1b180dd15ea) (w 0xf3423f854d161a 0x13da1fdc8bf08e2 0x327c59885010436 0x153423f863d1896)) (q (w 0x122c1fd89068917 0x2cc30883d511d2 0x5960908d0d02ca 0x198c35782891731) (w 0x2af44f687150bce 0xfee0bd8355180a 0x10c4a382c101c9 0x1a9436d815b01f2))) (q (q (w 0x213c1fd8bff0d12 0x16ac2db85bb0a8a 0x21ac215842d0866 0x2ed40c58791121a) (w 0x235c1e6851f192a 0x11dc0bd87b11156 0x23a425c88bf009a 0xfee4f684e481cb)) (q (w 0x394483839304c9 0x343430888f507aa 0x2054059812102ca 0xf8427e40e58242) (w 0x19fc39180f909aa 0x1c5438881d90cc6 0xb740ed80d708c6 0x11dc0bd835505b6)))))) (q (q (q (q (q (w 0xcd2132c3cd0972 0x2ffc36d89470bca 0x12fc483884f04ca 0x22fc1c982ed1956) (w 0x23d447484b907aa 0x21ac1b1840087c3 0x23d423b88e907c2 0x4840b280e5117e)) (q (w 0x902072c0b31a1a 0x1ba43fa4121836e 0x14342f08a3682cb 0x6760d6819d0422) (w 0xb8a072c0e51b81 0xc2c0748cd7179a 0x12b41a289f50c1e 0x14a40268120835b))) (q (q (w 0x2a72090c7fd108e 0x2b4c40687ef052a 0x5ec09043e18be6 0x3b40d683e11652) (w 0x1f9a1f0c24f06aa 0xa5456c81ad153a 0x3b41f08805107a 0x20d21f0c24f06aa)) (q (w 0x13de43184bf8be6 0xb8a1f0c36307c2 0xb540748bb111a2 0x18c418687df1096) (w 0x1fc40268529151a 0x20d43fe88471032 0x4943ee454581da 0x6b654681ac824b)))) (q (q (q (w 0x16de2f9863311d9 0x238425c818116f9 0x16ee2db85f3101a 0x1ffc42f84b90301) (w 0x15122e3c1ad10c2 0xa7c54e45458b76 0x6b431887e71176 0x20f445b88590376)) (q (w 0x3b41f08545100a 0x1f7a1f0c36306aa 0xc9c1968835035a 0x4bc53d8b288a8b) (w 0x1ab4348872b01f6 0x3a417181db042e 0x18c418687df1096 0x6b4026852908e2))) (q (q (w 0x20d43fe88471086 0x492097c0ed062a 0x171c25b45bb8652 0x151409786330b76) (w 0x6b43f3412f81da 0x4bc41e88590652 0xd540768395072e 0x56a097c3e106c6)) (q (w 0x1dfc34988ed018a 0xe8454386df0376 0x284414f804d167e 0x2a2c0eb8b2882b7) (w 0xf8641a82ed0c62 0x228c46480db11c1 0x3d40e081b30092 0x16ee0628a9d01f6))))) (q (q (q (q (w 0x1f843f6898d1b31 0x1a4c2dd45c78fd6 0xa6c1d08a650dbe 0x33606688268b77) (w 0xb74074830d0686 0x18c431982ed131a 0x17962f988628bc3 0x3f407685bb0bc2)) (q (w 0x18cc31885c7167e 0x263413289028b77 0x239463d886705da 0x180c31986310b76) (w 0xd8c09783e106ca 0x6b42f2426586aa 0x4bc1f080ed04ca 0x171a132c35506c6))) (q (q (w 0x2ce426a45bb8c62 0x10c42b785210972 0x183c431885f10c2 0x16ec25681ad096e) (w 0x1514194863301fa 0x99418a8395072e 0xd8c1aa80ed07c2 0xd541f08d1f025e)) (q (w 0x2a72097c12f06c6 0x2a920e0c29b0382 0x158c0eb4265818a 0x211431883d50c22) (w 0xd321cac8350c66 0x16c42da8a65035e 0x23bc19480c5153a 0x2cfc46f88a10fda)))) (q (q (q (w 0x3143094397853e 0x1345d9839702fe 0x3d20bfc29f01fa 0x6bc36f80db0d26) (w 0x2a745d88a6501e6 0x22cc3f38329018a 0x138c0bf88af113a 0x3f41b28355053e)) (q (w 0x3ce3088cf1167e 0xf3406285b901f5 0x1fcc478804d0972 0x3cc45d88e51206) (w 0xf54308856319e2 0x18cc3188b3f01fa 0x4bc1ca80ed035a 0x392079c35506c6))) (q (q (w 0x60460d417f8c66 0x217c0bf88610972 0xe5407987ff10b2 0xd74020812f06c6) (w 0xb22079c0b301ca 0x92435d85250356 0x31407a83130d16 0x35c074824f064e)) (q (w 0x2cfc2f084670b8e 0x2c3431882dd0c66 0xbb40d68a6b193a 0xe561f0854d01da) (w 0x15340878a4d0b49 0x18cc430863107aa 0x10409780f3072a 0x2cc1aa835d06c6))))))) (q (q (q (q (q (q (w 0x4843f840f381ca 0x56c6a04121862a 0xc541a28b3f0242 0x210c64b88448243) (w 0x4bc160815a825f 0x1b8c349872b01f6 0x2cfc1cf8a810dbe 0x56e026829f1422)) (q (w 0x211425c817b10e5 0x2f5c47642c19086 0x2a0436f81bb1786 0xe56026829f073e) (w 0xb041ca817b0cf5 0x56c256860f0ade 0x17cc3fe415b9422 0x4840ad8d42872b))) (q (q (w 0x11c1dc41219a4e 0x5ec4ab8a9d1502 0x341c14f81bb0972 0x22dc45988bb116a) (w 0x20f4457889d0f32 0x3f43018121100a 0xca413541218c66 0x486318812082b7)) (q (w 0x1aa45a38aa711d9 0x2e4c36d86df12ee 0x34c402682c1053e 0x10c425c8ad6872f) (w 0x2024405880107c3 0x18cc07e8d27072e 0x17cc3f743978242 0xe5e3188396896f)))) (q (q (q (w 0x25e22b1cc21168d 0x2cc0908041072e 0xf4a090c0f301ca 0x5c05f81af0b62) (w 0x29fc3098a811396 0x237c0bd84310342 0x14bc026889f0f3a 0x43c43041a1853e)) (q (w 0x167c4b88de2821f 0x1aa437a81ed019a 0x6ac0da86df0dc2 0x14bc0268a81073e) (w 0x2d5c2034397853e 0x2cfc2568b6a873f 0x18cc07e82c1072e 0x9ac21983b8872f))) (q (q (w 0x5ec1938e1115ae 0x378c0ad88068773 0x229c30183b9105a 0x378a1dcc8cf0f52) (w 0xee40da882d18ce 0x2394478817b0972 0x18cc07e83971096 0x25dc6c343978c62)) (q (w 0x1b6c29a85010773 0xa7c5a789571172 0x18c445d43d382f6 0x22cc45a84b907a6) (w 0xe5e1ea8633072e 0x14d428083b90e45 0x18444088cf117de 0x202c25c880507aa))))) (q (q (q (q (w 0x5ec31883b99012 0x202423886331016 0x23ba1cbc397100a 0x1aa437a8a0f03da) (w 0x1b6c36f86e112ee 0xc5c5c981a114a2 0xc5c2b141a18582 0x7b642588e511e2)) (q (w 0x22cc45a8dc71725 0x3f40f681a1107a 0xee20d0c6330c62 0x2014238880b02f6) (w 0x18c40d086331012 0x2cc09083970082 0x1b1a090c0f301ca 0x75a0d0c16d018a))) (q (q (w 0x96612c8d210be6 0x3f445984011169 0x25dc3328b328583 0x5ec25c8bef0e46) (w 0xe5e4c68d311a46 0x219a160c2c110b1 0x23941dcc8f10802 0x9644c682c1072e)) (q (w 0x4ba12cc63101fa 0x21140bd8d6b1332 0x9621cbc0fd107a 0x3cc07280b302fe) (w 0x75c42242598242 0x13a422b8de283af 0x145c2d889ca87a7 0x238c63b817b0862)))) (q (q (q (w 0xe4c45988df11ca 0x16e660b88ee8b6b 0x12e451e8bef1171 0x25dc39585b902f6) (w 0x16ee46a86db0dc6 0xf342b2c5650db5 0x22ec4788903128e 0x33419385b50b76)) (q (w 0x2c3431881d707a6 0x3f42a683d51956 0x1994391812e83af 0x212c422883502f6) (w 0x4be16080fd1086 0x7341e18525080d 0x76c37d43d389d2 0x20942da8c77193e))) (q (q (w 0xe4c472885f07a6 0x149421245b587aa 0x209c0d081cd1bc6 0x43c2dd840101ba) (w 0x1692087c5b501fa 0xf540878a4d1612 0x4bc2da83b90a9a 0x43e31881d701fa)) (q (w 0x238c4a386e516c5 0x16e436d412f91be 0x2cfc2e380931b96 0x13a422b8b670696) (w 0x2c3409785bb019a 0x15341ea82cb1956 0x327a049c31701fa 0x4bc0bd893903b6)))))) (q (q (q (q (q (w 0x33618b88df10be 0x2d8c4138a6f11dd 0x1b2436d877711aa 0xf844308a99126e) (w 0xc5c04982c1019a 0x3f41ea81ed072e 0x43c0208631021e 0x394059825902fe)) (q (w 0x356c049c12101e6 0x3ce623860e819b 0x1ac33a410f894a 0x1b8c1a68049086a) (w 0x2a741d08a650366 0x3140b684710536 0x1a8c655890503d6 0x239c45e88d31152))) (q (q (w 0x20bc18a80cd07aa 0x1fd4062816d0686 0x213405980e5068a 0x486049836310d2) (w 0x242c6558b1f1209 0x25dc33289e910d2 0xe6c13586db0356 0xf5447380e50d46)) (q (w 0x2cc062816d019a 0x1fd40908093109a 0x39418a8343068a 0x394066810f0126) (w 0x21d435e410f8126 0x28439441218972 0xa64219806b02e6 0xd32035c17b0092)))) (q (q (q (w 0x48416481bf0366 0x1ac1e680c502f6 0x2892035c4710972 0x24141e6806b0aca) (w 0x31443486a31956 0x213441787f50fc6 0x39418a8343068a 0x11c41ea88d31152)) (q (w 0x5ec06688bd11ce 0x24c08788f30166 0x4c4062884c80d7 0xc344178119065a) (w 0x1cbc34d83550982 0x2cc0bd84b909a6 0x284512884c8143 0x208c269872f125e))) (q (q (w 0x1ac40e849516fe 0x43c479817b0972 0x184407286030726 0x22f405988e708e2) (w 0x7ba035c0cd0126 0x84400082310e16 0x67454c83010432 0x16ac49b869d0d52)) (q (w 0x1b6c36f80bf018e 0xa540da8e1f0b8a 0x2cc409804d0632 0x239c45e87ad1152) (w 0x213418b835d07aa 0x603580410126 0x24143328cab10d1 0x235414d8b2b0db6))))) (q (q (q (q (w 0x3341ea88e70166 0x24c426831706ba 0x6000806b0082 0x28604980e503d6) (w 0x9bc0cf804901b5 0x185c02180fb01ea 0x1a744bb86930602 0x9ac53c86db0dbe)) (q (w 0x5b418b835d08e2 0x20bc1a587f5018a 0x234c45480b30142 0x10407288e7117a) (w 0x286049884d00d6 0x2d9a087c35d0ac5 0x242c000882f094a 0x43c47980a10c6e))) (q (q (w 0x1ac020884d062e 0x39405988e7019a 0x17bc41440018126 0x24e2a589ae80d7) (w 0xd5436c885b1091 0x26bc0d281a30626 0x27ac069813d1372 0xef42a583151546)) (q (w 0x13bc0d5841a8143 0x17542ec856f0af6 0x1b7c35485b10a32 0x1392066c6e10dea) (w 0x3961de8a4f04ba 0x212468b83670199 0x2ec436d897701ca 0x2cc1c987df06a6)))) (q (q (q (w 0xef44278789062a 0x173c16a87fd0002 0xd3c12e89ae819b 0x1ff406680a113d6) (w 0x13342a584c90726 0x71c37e40a18002 0x293c24581cf019b 0x1df43678b008243)) (q (w 0x20d41b181211a2e 0x18442e780a11292 0x15cc26680010166 0x4be69d80a18c66) (w 0x282098c1ab135d 0x6944d7417f8be2 0x34c09e83130012 0x6761de854b1546))) (q (q (w 0x146437a897d09dd 0x241c37081ab0b62 0x1fdc0728bb1153a 0xc54059839306a6) (w 0x39614f8001077a 0x20c470f83550339 0x2a8c05d87b30682 0x9741a7419d877a)) (q (w 0x3944f589af033a 0x2841c9817f102a 0x352c000812f0a96 0x26ba050c0a10c7a) (w 0x24400440e5839a 0xe6a0cec555149a 0x6743fb816d164e 0x21ac1b183150166))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc09089071292 0x184400080a1025e 0x3941a7419d82fe 0x6741eb41a18aaa) (w 0x284097817f0342 0x12da050c0010726 0x282097c29f153a 0x2ac43540a18c66)) (q (w 0x191a0bfc815120e 0x184405083930b9e 0x2d6c2c28b44833b 0xef42a5884b09ca) (w 0x17c40008d0d033a 0xef42a583fa8343 0x34340d0890d0002 0xa6c408419d833a))) (q (q (w 0x75e0508d228343 0x15e42b883b509bd 0x1024318884b0a46 0x1bd43958bc9123e) (w 0x1b8437187310d26 0xa541d086dd0dbe 0xd143f887df036e 0x43c23684b90082)) (q (w 0x210c423883f1076 0x67418a83db0ffa 0x40eb80b302f6 0x20b413287f2836f) (w 0xd0c1a28cb5025e 0x1040878d30825f 0x2cc0bd8315025e 0x1fec0e087da825f)))) (q (q (q (w 0x43c0208343068a 0x4bc404880d1022 0x2cc0eb81b70c62 0x27aa097c19d062a) (w 0x409781b78c16 0x4be00088d9033a 0x19ec69780ff0bc9 0x2cc097814b036e)) (q (w 0x67405083150002 0x3fe0bf890c8143 0x2b403384d90031 0xef400cc3f707e2) (w 0xf64635812f8a96 0x424480b301da 0x96c6df82488297 0xc3418580e9034a))) (q (q (w 0xd74020817f99ae 0x293c05980ed06aa 0x9437e419d8002 0x12545d2850108b2) (w 0x250c30b86070b56 0x293c36d86dd12ee 0x14fc1de84e50ade 0xe642f882d483af)) (q (w 0xef4272819d03ae 0x2840a5853f18d6 0x52e000863d0912 0xe0404a81830cb5) (w 0x1e2c3ef83110706 0xcac5de833113e6 0x424486110296 0x2a8c35d83768297))))) (q (q (q (q (w 0x2a741cc87f70dba 0x293c27281ab033a 0x152c1de801907b2 0x122405085f311fe) (w 0x18f4486829f109e 0x205400080b301da 0xcdc19a40198296 0x52c42780190646)) (q (w 0x6600084890726 0x3fc6358489025d 0x6417c8b6107b2 0x407683930c7a) (w 0x6c4d740198166 0xfdc1f880ad00ce 0x14ec67f4067877a 0x191c2ee85950bc6))) (q (q (w 0xfac52784e505f2 0x152c1de806707b2 0x6463580ff8906 0x184405980ed0002) (w 0x6407f8d0b0726 0x2cc07686110726 0x3fe31980198002 0x19e241854b00cd)) (q (w 0x202c40485930ffd 0x15c448f88ca825f 0x1b8c37a872b0297 0x94a0c1c4b90dc2) (w 0x1c120cecc27137e 0xd74020830d01d2 0x75e05980ed06aa 0x25dc5078b1f11c5)))) (q (q (q (w 0x2cc14f89570db6 0x350c0f5cd231a4e 0x3b41ec806703ae 0x6431880b30142) (w 0x23b20ebc0ff0002 0x2a740d581bb149e 0x7b669a88450fda 0x1fac0dd80c5142d)) (q (w 0x7be42188e11be6 0x378460381830fbd 0x1b6c36f81d90d52 0x1d340a541838a46) (w 0x12e435686a90e56 0x194405e8bf68297 0x11c0d88b4b01b6 0x52c0de82170426))) (q (q (w 0xd9c194883f1076 0x12e4183829f06ca 0x1514092852308da 0xd540768183184e) (w 0xc1c14f836506ce 0xaaa05ec46d0972 0x29940d786df0d26 0xca40628a9d1762)) (q (w 0x228c46488470fde 0xa7c0f7846d017a 0x2cfc1658d2706ca 0xc3407482e303b6) (w 0x1040d681ed0142 0x75c076835506ba 0x407f80190c62 0x5fc27240bd8166)))))) (q (q (q (q (q (w 0x10405e83bd149e 0x2cc076835506ba 0x40eb853f0142 0x3a607f8d22817b) (w 0x1b6c4bb8a0f1a61 0x3a4059829f12ae 0x643188d27017a 0x1e0c70f881a81d3)) (q (w 0x16742cf84590176 0x13741de84e50c12 0x120c05080bd01d2 0x40eb853f0032) (w 0x250205ec3950143 0x20341de84e50b3a 0x75c29f80a1017a 0x3352050c0190002))) (q (q (w 0x7ac3088363097e 0x3fc09783d900ce 0x2cc07680a10c62 0xbe459080010032) (w 0x2cc07683930142 0x200cc0010906 0x23fa050c01911b2 0x88427540bd9a2a)) (q (w 0xef424185550c02 0xf6400c8d0d11f2 0x23a2074c0010906 0x3fe1b1864b175a) (w 0x3a431985b71089 0x4be05084f6824b 0x2cc0a5cbad1a61 0x4960978363024a)))) (q (q (q (w 0xfc40318c7f13d5 0x4941de863111f2 0xf6424180e90c66 0x18e00080190aaa) (w 0x2846738415149d 0x3a603180010032 0x3fc68181211a19 0x284059861101d2)) (q (w 0x28600c80630002 0x4bc1b1814b1a45 0x28605086330166 0x284527821b1801) (w 0x400c806313fe 0x18e0f989bc8033 0x153c52689511315 0x646e040a18f5e))) (q (q (w 0x3fe4d0881281d3 0x2492090c0dd11cd 0x646ad41259ae2 0x52e236896a825f) (w 0x13540bfc4090875 0x60e383846d0972 0x9417e8b851379 0x116462384ed1342)) (q (w 0x6b61de84a508fa 0x4bc0d686111039 0x2cc076800101d2 0xfd20d8c0190726) (w 0x293c07d84d507b2 0x1b8c0d586930e56 0xa6c6a38a9d0dbe 0x314193817b077a))))) (q (q (q (q (w 0x19c43958182837b 0xa6414586c306ce 0x6ac54e82c904d6 0x6f4485859109de) (w 0x1fd406286a30a9e 0x12e40878041068a 0x1eb41ed88e708da 0x23cc0bd83bd11a6)) (q (w 0x3a409781ad049e 0x2cc1c980ed0002 0x43e00c884d064e 0x311c06289a30d45) (w 0x213408781b11046 0x23cc0bd8603049e 0x4074812f035a 0x641c980b301da))) (q (q (w 0x20bc2cf8acc821f 0xe4c09781ad021e 0x405980ed0c22 0x3562087c0e90032) (w 0x2eb4059412f8032 0x64087886906c6 0x311c70f80fe8307 0x11f422c80bb109a)) (q (w 0x3a4473818311e6 0xef4087886906c6 0x400c812f11fa 0x241435482c481ff) (w 0x151c29b86df1216 0x26a40d588130736 0x36344d18b3f065a 0x12942568823188e)))) (q (q (q (w 0x3a430180ff16fe 0x43c43483630166 0x6409788fd077a 0xd2c0b240ff8002) (w 0x2a6449b80f30db6 0x2cc6f188e70082 0x23f407f882f06c6 0x43c43480e9025e)) (q (w 0x6ac13540ff8032 0x3fc5bf88231b1a 0x23f41de884d1aea 0x43c4348363025e) (w 0x400c80e90c06 0xca442740018166 0x2ce0df82c88033 0x27c200cc3310031))) (q (q (w 0x3a60a3814300ea 0x173207fc2330601 0xa042e4410f932a 0x16ac36b412f8ad6) (w 0x135a0b2c5d909aa 0x4e45344183886e 0x2542cc82a9087a 0xc34091830b0472)) (q (w 0xb8c10f82fc835b 0x24d41cc41b185ba 0xb6a0dec29f0a5a 0x161c47d41bf870a) (w 0x249a0ebcb8b1262 0x72c01541eb927a 0x1e6c09a805780ae 0xabc13484110826))))))) (q (q (q (q (q (q (w 0x2d140918077012a 0xc344dc8239047e 0x4d603c878b0616 0x50a0f6c0dd0d8d) (w 0x15a0f7c147014a 0x315427642118766 0xcb419387de843f 0x8846f788188443)) (q (w 0x4d609a87fc8443 0x2352119c62b1a05 0x18ac6804249930e 0x370412cc6111506) (w 0x9762f8884284b7 0x117c25984cb13a9 0x212a132c1d90dea 0x1dbc4978d470c52))) (q (q (w 0x1b84132860684d3 0x351c2be829b0db6 0x17c413486291096 0xd5412e80dd08da) (w 0x24dc2f88b0084bb 0x9740bd839b0db6 0x9964f6890c84bb 0x29343a880910a12)) (q (w 0xd5c0208d090a9a 0x5ec4c488e88123 0x2054427809113e6 0x96c6e089f304ba) (w 0x96e30d88308123 0x23f2048ccdb0122 0x97642685f3188e 0xd5c020834501e5)))) (q (q (q (w 0x242c090824881e7 0x180c41180f30c46 0x21342f988fd0252 0x3ce048882f10d2) (w 0x3ca090c17b1311 0x176a048c0910c42 0x123a079c4310a2e 0x16cc48240a18142)) (q (w 0x12465585d701b6 0x234c45e83d50862 0x1264d888e71152 0x6cc16380f501f6) (w 0x36e473846d0356 0x26f40f981c70351 0x8bc05d8459078e 0x299406d819d142e))) (q (q (w 0x3b4473846d0142 0x1a4c0bd829b095a 0x351c37086f50dbe 0x286479884d064e) (w 0x124432a871d0941 0x5ec23b8bef14f6 0x36c4d188bc81b7 0x2842b785750afe)) (q (w 0x23cc6a386e30e56 0x4a4311890b0c4a 0xc9c30188a911a6 0x37044268cf9109a) (w 0x2860488813105e 0xa6c6a3851717a9 0x20f442588490862 0x227465988a4833b))))) (q (q (q (q (w 0x241a124c3b1075e 0x17c4079c8bf01e6 0xa6c6a386e10dea 0x1d5c0cec19d1a96) (w 0xfac4f98cab1536 0x27fc076854d149a 0x9a617686290c56 0x284134862b1a59)) (q (w 0x314c0ce42698122 0x27fc13489f307aa 0x24405082ed0c52 0x1b8c39580da84d3) (w 0x15fc46b88ab117e 0x1d742be8d470aea 0x29344f981290eae 0x1424314862b13fe))) (q (q (w 0x36e2b782ed0a9a 0x1604486857911fd 0x24413480db0c52 0x1e1a06dcd110142) (w 0xbb42a68a4d1536 0x24405087fb00d6 0x188406d883101da 0x17c43ef406b8142)) (q (w 0x2862a6886c8123 0x36e6e086291a79 0x370406d86291219 0x24604887f681b7) (w 0x15f46a389450c0d 0xcc424f861b04d3 0x9be20b85a884d7 0x213c0628beb11d1)))) (q (q (q (w 0xcb46a386df0d26 0x244135883110d6 0x1ac6e080db0466 0x8ce311890a81b7) (w 0x14e445e8bed1209 0x71c113426b8a9e 0x3145f588e6844f 0x351c36f8693109a)) (q (w 0xcb4119862511e6 0x1ac41788690fea 0x36e06d862101b6 0x1220cdc9c90335) (w 0x6cc06c892d0aea 0x3d407d88fd0356 0x3140e08a65153a 0x1cac48f8921109a))) (q (q (w 0x1b8437186930dea 0x11b414d8d470dbe 0x189431188f31216 0xcb40b688e71b82) (w 0x22a4409882f0fea 0x36c03587ad11a6 0xcb424f82688093 0x23fc2bc80f28367)) (q (w 0x351c37086f50366 0x2112079c32d0536 0x15dc64541c18382 0x3cc0e08d6c8467) (w 0x18a43108d3e81e7 0xa066808a828383 0x1bfc65986eb076d 0x15d448f83cd0086)))))) (q (q (q (q (q (w 0x23a448388bf109e 0x6741248b771242 0x1bcc39582810366 0xe8436f86e30d26) (w 0x3cc26e80fd0536 0x8840e0809104b6 0x1844176898d13fe 0x2cfc314862101b6)) (q (w 0x10e03580490c56 0x205440581b31021 0x18a402187db0ff6 0x1ac02486210c56) (w 0x1264e484ec8087 0x2dfc26b891f1961 0x1c9c09284951046 0xd841ab86930082))) (q (q (w 0x3740f680f506be 0x5ec30188a90f5a 0x2dfc092406b88da 0x6c2048c3430982) (w 0x239c076826b01ae 0x204c1c98cf91442 0x239c035886902f6 0x242c1aa884d11e6)) (q (w 0x10c6e086250c46 0x2461c2809081b7 0x364180819f0385 0x3ec07a85f3001e) (w 0x1a7435d86930592 0x251c36d86dd0dbe 0x36c0488041062e 0x1eb4127806b10d2)))) (q (q (q (w 0x5ec311890b1152 0x10c473846d109a 0x35fc6e0862511e6 0x10c6e08603109a) (w 0x211c119883c801f 0x2461a0813480d7 0x2641af89c50549 0x181c5c683a1123e)) (q (w 0x1b7c39389230266 0x1a4c0ec86991286 0x2fac24f86890d16 0xcc4315884508da) (w 0x210c04887df02da 0x20d43c4883f1076 0x2660078043049e 0x211442183570241))) (q (q (w 0x2ef406cc62b106a 0x26600780990082 0x20d44218d2b19e5 0x213c04c8355001e) (w 0xc2425581ee8133 0x26e206dc341047e 0x1d406d82610396 0xd040488389055e)) (q (w 0x1aa048c78b00f2 0x30aa035c5550a9a 0x1ac645856f0aee 0x14c61140db8662) (w 0x1da430384370ede 0x3944234053893e 0x36c41e80530aee 0x10c314884b00d6))))) (q (q (q (q (w 0x5b406e883f001e 0xd841af846d0662 0x27345c640539086 0x3c315884500a6) (w 0x1f7c0618843106a 0x2ec021884f0122 0x28a406c40538132 0x14e00780530082)) (q (w 0x7342a6898b1825 0x14c4278c6b05da 0x316a029c00f0086 0x1ae69d81cd0a9a) (w 0xac011823f04c1 0x14a011c34100ee 0x10e021800f00d6 0x3442029cc5512c9))) (q (q (w 0x3e00786210086 0x10e1e6851b09f9 0xc2035c3bb0c3d 0xb3a048c193030a) (w 0x157c3a0409982a2 0x2262061c5d90bb6 0xe141b989150002 0x36e0d182da81b3)) (q (w 0x296a072c2950341 0x32f408940f386ae 0x20bc31a881e81eb 0x7cc53840fd8002) (w 0x12540a5888c8243 0xc43e2816f0e5e 0x2fc2092c88f0c22 0x37442a81fd1c2e)))) (q (q (q (w 0x34c22f89a701ae 0x4ce3be871508b2 0x140209ac77d0c31 0xd5416e85ff174e) (w 0x35c06e8855026a 0x11b43be871508be 0x4d664a88930972 0x14bc1f483b30265)) (q (w 0x215409a8c5f1006 0x1f9422f80dd01e2 0x2fbc24a889302de 0xf542d38431192a) (w 0x1cbc38a86f91112 0x34da078c46d0972 0x75441c84531b12 0x12b409287e48267))) (q (q (w 0x2d5c6a2860e824b 0xb243628125026b 0x2a5c44b86331072 0x225c58781ab0176) (w 0x49669c8133152e 0x1f941998be1103d 0x34e40928135095a 0x49641c87950266)) (q (w 0x944d381c7026d 0x49609281339072 0x20e209acc951119 0x18cc01841518be6) (w 0x7245c3419d8c42 0x33c3e289a71626 0x2d4a0cfc0250356 0x6865ad89a90b0a)))))))) (q (q (q (q (q (w 0x22220d8cd4f18e1 0x6c444a41a18342 0x4f609e879e8363 0x54444881b71a6d) (w 0x3520d9c1251072 0x19840d98889033e 0x2ec0d582c90d82 0x49418a8839004a)) (q (w 0x54444881331006 0x4c58740d58362 0x7241a986330c42 0x9406a80cf134e) (w 0x5444488133024a 0x1f92009c8391be2 0x1afa06ac0c5095a 0x3c3ea4125809a))) (q (q (w 0x101c2ce84ec8267 0xcb41d041519b1a 0x16b427c419f82ea 0x6de2568c9a8367) (w 0x118a0e0c5ed0f7d 0x29344a841c38972 0x92c0d441ed949e 0x8ce0e080008443)) (q (w 0x9262be83390c0d 0xfaa034c0eb00d1 0x6d409240eb85f2 0x96e0628bea824b) (w 0x224a109c1b50425 0x226c44481b1026a 0x1abc58c4135911e 0x22341ea80f10a0e)))) (q (q (q (w 0x6c4297889b026a 0xc43e2804d111e 0x86c29240f19112 0x173c1ea8c9f1662) (w 0x1e540f68c110362 0x346422c41ed8c42 0x26a44d7858b0026 0x18cc09a4013877a)) (q (w 0x7b6009862103da 0x3c41ea81ab17c9 0x7b44018633026a 0x6c42e786210026) (w 0x14d42a581348027 0x4e31986210026 0x3c602582a1042d 0x4d62d981e309fd))) (q (q (w 0x22020f1cab905bd 0x17cc4488b310b16 0xf542e785f90c8e 0x6c44468c951126) (w 0x132430884831112 0x86e2f6878a83db 0x176a135c5ed1095 0xa0614d85f70eb6)) (q (w 0x7560ea81a31b25 0xa9639685f31371 0x153c4a58a4d0199 0xcac3d940cd9362) (w 0x31b2155c7950f16 0x18b44878903006a 0xd61c98c311176 0xbd401a8c111ac1))))) (q (q (q (q (w 0x34ea01ac635090e 0xbd44ee86350a96 0xd631f884b006a 0xc0408d811d15ed) (w 0x127c12442c18606 0xb1e0d888968493 0xbb603285430451 0x672018c6210061)) (q (w 0x1dc232419d8c6a 0x7cc4f38d9c860f 0xca41d0431985d6 0x4449433582ea) (w 0x15f457843379212 0x89e0f982268673 0x309a1a5c0591901 0x18d4018434d853e))) (q (q (w 0xd3e14f83348063 0x252a1b2c34716cd 0x41c4e84367890a 0x71c4ec4107830a) (w 0x59c210861486ef 0x12e424e84d502e6 0x59e2188c370b4e 0x241a0b9c97b14f5)) (q (w 0x188419b43819a3a 0xe0470e89050c6a 0x2a545df887e866f 0x14344e384e28703) (w 0xe5e0688c1c872b 0x21d8c5f116a1 0xb8c1b989a70436 0x362c3db80070006)))) (q (q (w 0x20c56280390076 0xed63c7808d0116 0x1e2a1dcc38f05c5 0xb7a1ddc7b30be2) (w 0xf5e01d803905d2 0x1c841dd86210f5d 0xeee10d80070006 0xe41dd86110771)) (q (w 0x1e3c046808b0076 0x1e3a046c3b505fe 0x1eba046c08d07ae 0x2363c5808d0bda) (w 0x4dc1790135 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(6,163418362088262686699541307398),(7,1148483880039546905),(8,1459221259950268425),(9,9335174023512826839104),(12,138542827675677),(14,138550008258604),(17,41875550108572500209479062399088656517),(23,10921229162901490114567),(24,139104932855961),(25,196819561537543),(26,1121502420355907646),(32,1523770),(33,13208413748961638686758),(36,129758077427876),(39,9740061028098951421956),(40,9740205143287027277828),(41,125905692557461),(43,59243748495756043683463301),(45,8449514104402369257605),(48,1144037463540572213),(49,9150409312211687211128),(51,9187509983536232071320),(52,7379517376985113370756),(53,1148554810150600862),(54,742798178566701107933872422941),(55,2292174757820739162940198795452420),(60,102815948365981),(62,75264118804708954087825541),(64,14942214005766452543494),(68,869292046204256390),(70,1105974),(72,9371729704300569567366),(73,136904567234724),(74,95668115996806),(76,1396168115448373279),(77,871594416043372474616028250129),(78,111225344864159679268397065),(80,9187559540722372681840),(85,4685981958109330333737),(89,11363464594522804224005),(94,16913301604),(97,4103505915361082502196378114310708401317216300),(101,103366643761308),(102,1031443075413909657),(106,76472712416232191306178581),(108,9298019303495060914296),(109,855785096552423587),(113,10256632915856673923090),(114,1080956273908129837),(116,544750443698950701151732007046),(117,75264192456582758535594136),(120,89464680084057713459642385),(121,11437445232199628939305),(122,7969822202239789465736),(126,1139505272248533036),(127,11584834534455804010531),(131,65591346981557735961862278),(135,9408911437119804899483),(144,55617339989819574940057736),(146,1785032802502925514603269586100244),(149,74961850415803443956621432),(151,131957436235947),(152,127558718398501),(153,9408956453870396514344),(154,108203030288100960288235561),(155,125357210992693),(156,4219248810406530747288944932692101),(157,136897721016344),(158,77075994711966219140046997),(165,106390158035981836828803097),(167,210015244001311),(168,139103590449316),(171,7969822189595405746312),(173,2398355981898612973593),(174,2064632),(176,101167352037535),(178,500954135311920854818591356039379395412000),(179,520009945263154331902782951914856830443526),(184,11806425149670160572433),(185,2292152473388800928571324677619744),(187,72846488535441619977429126),(191,58492846981491014088465040423315046416),(192,279803768797938281252567457817),(193,106389641527147773028466705),(194,869290396399902854),(197,2109610787560398836092710112460808),(203,37222765357876624705280241754222755976),(205,1085496168627871949),(206,16980582553),(207,11806353092075317469213),(208,8892375604548520706112),(214,40047151737463380605491981533901267068),(216,136902083477568),(217,13208377722364784074822),(219,139104060137629),(222,36574175403855696391274537),(223,1148520721666203814),(224,10201538584),(225,103367843486943064869093398),(234,8781690635955538796707),(235,139104126632036),(236,3383639),(241,103369946803119916732571718),(244,13208377720715449131055),(245,15237506058024617697321),(246,75263639022699610024443957),(247,8117414155484147122321),(250,1121523314097201315),(256,819750800968704162),(257,1035923583082487970),(258,1630311),(260,9334917254004850884672),(264,52292277364442094474666053),(265,89464347812967062064930854),(266,900812292034994279),(269,1106041),(271,125907236135076),(272,70729023419972130977382563),(273,1040457421158686884),(275,70126146975197199670255779),(281,83571407069208),(282,15495773987504701005869),(288,257511175429739808273889230856),(292,14020088508101597437981),(294,4888526236156368524870305942093964),(299,217897094246408121622296969224),(300,17114800224),(301,84628386433217749590450201),(302,139104865853560),(303,1121522215793533081),(306,1135037413594202224),(308,309519165554831899202492407833),(309,16107118704),(310,1612345848115896367),(311,9298240007368016109740),(312,27039018126277227942404603511050983243172121018374),(314,1053944579265757355),(318,100067035119783),(320,299615645646431282466164056109),(327,11806208975237907030048),(328,13577312601638340780073),(334,1031445275443667077),(337,7464758664006427647793953608433680),(338,15302148228),(340,1085464828586475654),(341,138551351107645),(342,1085464828318040198),(344,1582208708279871308746537518120969),(346,1121523313090568345),(350,4868352767089857845237123508388004),(351,594269254196203549972615200912),(352,3501323175235175789213328727151058178417934340),(353,255046177048825342514161827862),(354,89464680079549716725309476),(355,105561170247744),(362,1080956273908154417),(368,7010591510957521100953),(374,69822882502617717389164697),(386,6369142134200515191263295030386714),(387,8117414164280642871429),(392,7969849226587675009158),(396,77075773301490041740353689),(397,102258943959069),(401,1135012671696379957),(410,11806353092075653038109),(411,1884262),(412,111225787599528249327460393),(414,10604470301),(421,70126146975193350909665413),(422,96718234970215894344867865),(423,96718234970215893875105821),(434,1139536614571647149),(435,1031434828875374745),(442,869299743993495686),(443,69217792399012145541701768),(444,132506722279625),(446,869299743725060230),(448,2292152473388247436163924824924185),(452,1148522920890466438),(453,1148519072331587753),(458,75264118602039273200689257),(459,990910679035879557),(463,1139536614571737276),(472,16913465469),(475,1459221259950268420),(484,37782916774043986845630496),(487,487302628425351562695454515688255405555718),(488,179227241021511),(489,1139547610291740841),(490,1638599),(501,136904768544952),(502,837769594772398143),(508,1139531665762648237),(510,138548934516764),(511,14942340130748496445506),(514,108203546837467422882455593),(515,1917132),(526,3763460089245669244944),(527,2576128492272047016320048250077190),(528,2576145827663652890332513010057222),(529,136904701190297),(531,17047478430),(532,1135035763789889564),(540,12396644407632368042000),(545,1080987069898653896),(546,1008921229187940496),(547,1080978823225868432),(548,1080987069898653840),(549,1080987069898621072),(573,109961364316249),(585,1932095923363209242),(597,128657692794932),(599,1139536613564973213),(608,1058450378654703789),(609,58493130969887786348735114278743572510),(610,15034212510),(611,1144046262788341934),(614,16913301556),(615,56826413392396192471875724),(647,9335110950025614958756),(648,12618036870511575359561),(670,72846303856306410151551112),(680,2760969),(684,139654889193573),(715,16980517101),(723,106390158108042179981795401),(734,15053110678730052517934),(740,1080995317913796782),(741,1144046262788374702),(742,1148548761762881719),(744,4685968426419526008880),(806,14352044320389790793794),(807,14499438098204019703812),(809,1582191373794258791636246970105860),(811,14610172612439680614406),(814,1139543212245614780),(815,13023824702788266934294),(816,3481897),(817,3547417),(818,1860034479021023257),(821,3285257),(822,76473450493251442659688617),(823,855786744947376279),(825,14462598659850004201478),(827,14794640053176776130566),(828,1878052727834763290),(830,3481929),(831,3481959),(832,70126146975189502417502341),(833,3252503),(835,8892177417026584002700),(838,84931208228988104170799129),(840,3514649),(841,3449113),(842,124830151204862000592543799),(843,990910678767444101),(846,3383611),(852,3449129),(853,93393688858179925933588505),(855,3547433),(856,13208440776058034790470),(859,3416365),(860,3547437),(861,3416373),(866,3547445),(871,3547447),(872,3547451),(876,9187546028826126966950),(883,14499618272979467206722),(884,11806488200064876650521),(885,3252549),(886,3252551),(887,11806425167262682415121),(889,3449161),(890,3481969),(891,3514697),(894,13355991172),(895,14610298737421724516418),(896,125907840114851),(897,3514711),(905,15637995689),(907,109962035494984),(908,92369849450536),(912,139648849444990),(917,3514721),(918,125355198283876),(921,34156213156240481751449648),(922,3449191),(923,89070911914012),(926,10872717398),(930,14905536726140376105006),(935,89070643478552),(936,138549337817212),(939,123156175028320),(941,3088753),(942,131952268050544),(946,4464621025928092917792),(947,1040432130579177622),(952,7969822190145161535621),(953,6789181034780523896965),(954,1396163716931960857),(960,55617303037778584380014728),(961,1139536614571606068),(962,55617007930405251917725829),(973,62870636635070970534658181),(996,1134996177076527228),(1012,139103925928109),(1016,1139514622123343916),(1040,1860047126223708198),(1041,1117014211945234460),(1045,16644866148),(1049,65288783422205408773832849),(1056,96718677764131256136867865),(1065,8560329690579020873893),(1069,38387564200831634563891241),(1070,1121522216062230676),(1080,111225344864155832655675433),(1083,49186790657690541945617043362045624329),(1084,29319919527920164951162950),(1085,41210449367518525230849456903348486244),(1086,500914421643819640010762882085025894088710),(1087,84628386370166254490329113),(1088,129757943210201),(1089,2292174757820739162940200003551238),(1093,16644866100),(1112,111225344864155832655814697),(1121,1116981778298609784),(1126,869299193969451174),(1130,11806425149670294986797),(1134,812122821726079750340384202820),(1147,982944340497942096785744904196),(1148,8449581673792694198408),(1163,36574175444402937182822429),(1166,83571004678233),(1167,106389051204313617468227613),(1168,106389641527145573267013661),(1170,1139540462862295213),(1171,13208364209916567019561),(1174,2150158270771006118228631549427716),(1175,3547457),(1177,1860056472475148375),(1179,3383607),(1180,2398355985748178812960),(1181,11806208975238309716009),(1182,3383655),(1183,138553767559240),(1185,3416445),(1190,9408879910273145839760),(1191,8523427186985137283208),(1193,1148547663124029610),(1194,314470926117851349313292787760),(1195,11806353092076257017881),(1196,3088713),(1197,3449175),(1198,1121498023382646808),(1199,130307497238580),(1200,572008833682432038),(1201,139104060145821),(1202,129757741351061),(1203,136904768422041),(1204,11806208974138462412825),(1206,29318849441101510674194452),(1207,1071983720276500646),(1208,129757741818020),(1209,3449209),(1211,3383679),(1215,13422764104),(1216,31133566376633007266406436),(1217,129757741351045),(1218,123616244075262640916799494),(1223,2150158270771006118235229424582662),(1224,7121204404911619604625),(1225,8560118009301034098824),(1227,279804976543085203773632880678),(1228,3137889),(1229,38387453493361539474456656),(1230,68177774510132),(1231,72846340790327503503016072),(1234,14130750952647586144329),(1235,105563988983872),(1236,129757943210185),(1238,833258850064728116),(1239,127558718398628),(1240,125907571646628),(1243,89464975272481545563455496),(1244,10872717364),(1245,7416419867933875028104),(1246,136350314561656),(1248,36574175403855696391118880),(1249,1121522214787023001),(1252,15705350341),(1253,279807698175818435469571915808),(1255,8560158545546373832840),(1256,869295345141883030),(1257,828762948092846230),(1259,7010591510957722460310),(1261,594281344819634413499311063176),(1262,136904768561336),(1263,1148524020201087126),(1264,36573843362462369485029408),(1265,36574175336292354722398233),(1266,136904768299161),(1269,136905037226185),(1273,138550008356925),(1275,9187307297360724541576),(1276,9298023787845046935576),(1277,7010586999660439797894),(1278,136902688121001),(1279,136902688047273),(1281,66526963769396),(1282,1031445275444060308),(1283,7969714102104837243016),(1284,855784545856987286),(1285,1148521271623278762),(1286,1148520721666203798),(1287,1720444883154165822),(1289,614073876456585538401729577080),(1290,139103724937417),(1291,19647258416743740181053460),(1292,16979959965),(1293,1148522920622030982),(1295,11584848045254686203930),(1297,139102986403949),(1298,11806353092076257058845),(1299,846779546565075101),(1300,138550947881021),(1301,1396185707433091094),(1302,19647000139802112772251668),(1303,11806353092076055748637),(1305,99135754527523827993837585),(1306,13208440776058034642985),(1307,1117019164847710249),(1308,1148547113166889158),(1309,111225344855152483302383633),(1311,1044945627757355141),(1312,1085496718383685828),(1313,1062976521021759651),(1314,1085496718383702182),(1315,11806488200064943972400),(1316,8523265057397478129798),(1317,1085496718383702214),(1318,127558718136453),(1319,127008962584740),(1320,38387564200831634429665321),(1321,136345952133193),(1322,2892105),(1323,16644866101),(1324,8523427187535362990246),(1325,1396172513494884393),(1326,1693419987324706841),(1327,812122821504678280811744927752),(1328,1693419986854944809),(1329,139101979648157),(1330,217897094172643672122158424069),(1331,1044961021121560709),(1332,71334187369106840803901597),(1333,855785096552456355),(1334,1062976521021759652),(1337,2048741269480400219812491260272662),(1338,2292130184724847454198364400459796),(1339,1396149973036687401),(1341,106389641527147773028802592),(1342,2695489),(1345,136897654390880),(1346,1085497268072390820),(1348,299612925157436709689146867741),(1349,1040435979876753577),(1351,71334187369105191335133341),(1352,1445712109395959849),(1353,299615645498785259636723654688),(1354,106389641527147772021833753),(1355,12885893184),(1358,2398315446753187569689),(1359,17046683769),(1360,812120101421584147896101838865),(1362,2398315445104255696916),(1364,139654889193525),(1365,17046683773),(1366,9372081002112122069045),(1367,574474000815766656490729963654),(1368,9371810785588483047585),(1369,257519941175138855090450382916),(1370,279805582186735269287180181572),(1371,1148550411634647238),(1372,1540314091594899526),(1373,66497856833785376866992273),(1374,12618009845614873600070),(1376,1062977070777573509),(1377,131403183644834),(1379,139104396026057),(1380,111225344855152483302449200),(1381,62870636635070971071570060),(1383,69822587350213336656715910),(1384,16913465397),(1386,855785096551391255),(1390,1058450378587480221),(1391,1139536612960870563),(1393,210564597743704),(1394,1058441031329284259),(1395,11363464594522804396052),(1396,139653278580789),(1397,13208440776058035019814),(1398,13614165527149926465544),(1399,2292179711696774707165239630397465),(1401,1616840650576674838),(1404,1121519460839850048),(1405,99136086609449551411879961),(1407,13577871053491303743536),(1409,2150098839976533167854894152990724),(1410,89464347812967062064930824),(1411,97020134343202075430125576),(1412,8560329690575329017911),(1413,2695465),(1416,139104396091436),(1417,89464679944432381115793433),(1418,1067482317055287450),(1419,1121527164602753190),(1421,1085496718316232877),(1422,1139537714687090857),(1423,1720444884228038718),(1425,99139259480963673854910532),(1426,70619943367099216258004313766825107504),(1432,9372026982013452738758),(1434,139104060407869),(1435,1121526065091354788),(1440,101167352037528),(1441,1080995318115123374),(1442,15705145396),(1443,14093884482798926438459),(1444,139104127590452),(1449,128656552230976),(1451,1139539913710731452),(1452,38387564223371075928965168),(1455,1720444884228038750),(1457,14093884491596093202491),(1458,1720444882952659003),(1460,1139536614571606173),(1464,139096677154868),(1466,1720480069539733607),(1471,1139547060871864440),(1477,139104127590512),(1479,11806208975237772812317),(1480,1139543212379906244),(1482,138554170245244),(1485,89464347821974261319671843),(1486,1860035030454681622),(1490,1071984270166646947),(1491,210022760964190),(1493,1121524407165583412),(1494,4685909891718998056985),(1495,4685909891718796730393),(1496,96718234826097956214775833),(1499,15237582624166152822822),(1500,8560329690579020873890),(1501,1720444884026662999),(1503,2892057),(1504,38387564232380474274332752),(1506,2576145825246207174060566898851862),(1511,105565599539261),(1513,3023169),(1516,11806353092076257116191),(1517,11806353092076122857503),(1518,299612925157369155694736310301),(1519,38387859353258007475183678),(1520,125905692565638),(1523,1860056471602651198),(1527,106389641527148872540430368),(1528,1040435979809480854),(1529,5152358512251890438725168786751656),(1530,1481732661755559958),(1532,812122821726039217393512292360),(1533,34155954825249611298766895),(1534,1076465876877131934),(1536,1040457419346722981),(1538,21103644591356310488466182758950109190),(1542,65289410742128095838478472),(1543,2150175607069896720337866078683142),(1544,1121523316177961144),(1545,1121522215793655977),(1546,136904566972569),(1555,11806353092076122800153),(1556,12618036868861905264713),(1560,136896714637376),(1561,1148550411701772454),(1562,65288746528717261757423752),(1564,8449455557608085938316),(1565,106389641527148872808988745),(1567,106390158035981287140098077),(1568,11584834533905108541466),(1569,9372085530455996473470),(1570,84628386370159656816549908),(1571,1139547061073256568),(1572,11806425149670295044137),(1573,1121523315305283753),(1574,108312969625734),(1576,138553766936697),(1578,15906676909),(1579,8560118005452542083217),(1580,990902432094724249),(1582,7379269648765816676404),(1585,16913301625),(1586,1121485376516390976),(1588,15301845044),(1589,1867901),(1591,869299193969320086),(1593,136897520074816),(1594,1121490873671974956),(1596,1121528257067319408),(1598,14093884482798926389303),(1601,136354475016245),(1602,66497856833787026402918545),(1603,70124486732196270763475077),(1604,8560118007651766509701),(1607,7563903741933061734533),(1608,106389051208817216156344337),(1610,4685981958111478079561),(1612,89070979162164),(1617,12618144956902229598230),(1618,1031417234474434612),(1619,1116981778567045240),(1620,74958086829595815662329929),(1621,1040457421293019305),(1622,1117018613012013176),(1625,812122821726079750339444654148),(1627,17046683749),(1628,1058449279075852442),(1629,900812295256481924),(1633,126455314186407),(1634,65803276402610448316467349202323881990),(1635,136355146989688),(1648,84628386437713650757320721),(1649,12214804534),(1650,132504104648758),(1658,136897654161460),(1660,136354743648309),(1667,1080989268317118505),(1668,138553766936629),(1671,138549739823144),(1673,1080990369708310633),(1688,1867862),(1691,138551350526005),(1692,16913006656),(1693,16913301557),(1694,16107151472),(1699,96718234970215894344900633),(1701,138554572144693),(1702,819750800968704165),(1704,16644964464),(1705,11275280424),(1709,16644866168),(1710,8707800064226497896588),(1713,15301812276),(1714,1867897),(1721,36574175403855696256901152),(1723,1080973869852729385),(1724,129757741613093),(1728,128658431582372),(1729,139104127631589),(1732,139102986404013),(1734,1139539913710534820),(1736,1148547113099509926),(1737,130857387237542),(1742,1148518521636069520),(1743,1044962120432017571),(1745,824251651682672790),(1746,7969880750134926712968),(1747,1121523316177813670),(1749,9408902456312050704557),(1750,783714856385847430),(1751,11806425149670160785455),(1752,1117025214645706872),(1753,1062975419295572101),(1754,129757741424773),(1755,74961924067654159196782712),(1757,99139628415845147576156228),(1760,16913465464),(1762,132506990715081),(1766,9297888682611179692156),(1769,1134999469436674088),(1775,2064505),(1777,1139536614571597997),(1778,55617340003333672759754888),(1779,11806208974138261184544),(1780,729669461565677620),(1784,136352327270453),(1788,16175112393),(1791,299612925157436709688140177437),(1792,991318),(1793,69520245237368733807599784),(1796,55616823408919120069165201),(1797,8855337945131960246324),(1800,11806208970289970487328),(1802,12618144970096973111318),(1805,8120967257),(1807,2398355981899217051668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472778 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec01b82f3133d 0xbfe10d87af0aa6 0xed610d86290f5d 0xec28f85070f4d) (w 0x1eda1dcc50d007a 0xbfc1da89a70002 0xbfe10d80070006 0xed610d862d0f5d)) (q (w 0xd5437a872702c9 0x3e412b868f0d26 0xc390843102f6 0x37410d8001000e) (w 0x1c8207cc471011a 0x5964d380010c56 0xf401b848313b5 0x95e10d87af0106))) (q (q (w 0x86c000800f0e41 0x1eba1ddc0070006 0x65a1ebc21b13ca 0xdc01c848713ee) (w 0x86c3d7808b0106 0xf401d8da68117 0x3e20cbc21b0f5e 0xeec14f804d0772)) (q (w 0x3e60038003134e 0xcda1ecc4f10ab5 0x14f419b43e18a66 0xfd6278855687e3) (w 0xcda1fbc4f1098d 0x140419b43fb8b82 0x102628383368803 0xcda209c503066d)))) (q (q (q (w 0x142c19b44158a0a 0x109627885c88837 0xcda101c4f10405 0x14fc19b44338a6e) (w 0x10ee2a18336886b 0xcda21ec541066d 0x14d419b44578a72 0x7e60fc833688cb)) (q (w 0xcda23ec5bf066d 0x7f419b44898b86 0x7fe0ff833683fb 0xcda245ca4f066d) (w 0x2c9419b448f9486 0x12fe51c8336896f 0xcda263c953066d 0x2cdc19b44cb974a))) (q (q (w 0x137e524833689b3 0xcda271cbb9066d 0x304419b44e9956e 0x13e65c8833689ef) (w 0xcda280ca85066d 0x2fc419b4503948a 0x141e59883368a0b 0xcda284cb09066d)) (q (w 0x1b6419b450b9802 0x14ce58d83368a4b 0xcda29ac4f11a25 0x296419b4537962e) (w 0x14ee2788cc28a73 0xcda211c423066d 0x364c19b453d942a 0x15063b383368a7f))))) (q (q (q (q (w 0xcda2a1caaf066d 0x364419b45459b3e 0x155e6db83368aa7 0xcda2adcdab066d) (w 0x25bc19b45639516 0x15ae4a683368acb 0xcda2b8cacf066d 0x253c19b457390a6)) (q (w 0x16162788e028b03 0x1f22c9c4f1146d 0x2fcc19b407d89e2 0x7d60fa83368b33) (w 0xcda111c223066d 0x32ac19b45a5963a 0x16d662583368b53 0xcda15ac2b5066d))) (q (q (w 0x292c19b417782ee 0x16e634a83368b6f 0xcda2ddc4f11685 0xbb419b45bf9866) (w 0x1706536833685db 0x4ba0eac1d5066d 0x13c41ca412f89e2 0x1e940cb8336872b)) (q (w 0xbfe17f87aa832f 0x59219bc21b0f5d 0xc00383370436 0xaaa0b2c3370c82) (w 0x281a155c3930c06 0x5ec39b874f090e 0xdc01c816302ea 0xc0b28757066e)))) (q (q (q (w 0x303c39e4039800e 0xb40b9849b17de 0xc0b287570f2e 0xe84371872b000e) (w 0x1cf2016c0390556 0xa44078802d08d2 0x157c2bb819703ca 0x1aa437a88b10bb6)) (q (w 0xe41d086df0dc2 0xee4046829f0556 0x5943ab84310e32 0x106a016c0070006) (w 0x15dc5e080398b56 0x1c8464a84b9032e 0x10c401689a70c5a 0x5943ab803d0076))) (q (q (w 0x1c641dc873d066e 0x1c82016c003000e 0x1d7463286290002 0xcdc10d80070006) (w 0xc407c874e81e3 0x3c401687510c6a 0x1cf40b28757066e 0x95a016c0070006)) (q (w 0x18b404586290bf6 0xb438b8165066e 0xc600380030e42 0xf401880670549) (w 0x1c001802d0e2e 0x19fc5754031866e 0x18542a587790e5a 0x3c431f85b113b6)))))) (q (q (q (q (q (w 0x20c01e803703ca 0x1c5c241808d0e32 0x1cf425c8337005a 0x44d381650eae) (w 0x1c001821b0062 0x10d431f89da811b 0xc400089a7011a 0xc01687170906)) (q (w 0x20c01e8037000e 0xb60b283370436 0x269c1eb83bb0e9d 0xec21e84088063) (w 0xde0168337007a 0x81c00380030061 0xcdc4fe8031805a 0x325439e403b805a))) (q (q (w 0xdc01d8717007b 0x1d5c17f83b50e42 0xc018802d02ca 0xf43ab4031800e) (w 0x1c5c01b82ff02ca 0xb419b80310aaa 0x22a018c0070006 0x5940188721076a)) (q (w 0xcdc17b80070006 0x18b43904037805a 0x1d3c1dd89a70062 0xcdc0168207006e) (w 0x24001c003000e 0x18fc2fc8506800f 0x215467288668013 0xc61e28d5c805b)))) (q (q (q (w 0x13aa01bc33315cd 0xc94160403b88ca 0x20e0018094807b 0xaa2045c00306e9) (w 0xc4fd408d8006 0x3c60018388812b 0xdf207cc0031435 0xc15641658006)) (q (w 0x86e00184de832f 0x22212bc00317c1 0xc2a140898006 0x6160018184854b) (w 0xc42154c0030ae1 0xc0bb42ab8006 0x3a600180e882ef 0x31320d6c0030359))) (q (q (w 0xc6d642ad8006 0x24600180908583 0xe5a001c003020d 0x1e40654107882e) (w 0x34f463940cb8476 0x3c48742ff8726 0xbdc44a87d30002 0xc4610385f505e6)) (q (w 0xcde54a8a5515f5 0x27aa0f5c1eb0d49 0x37451543758b16 0x2a0c0008af886fb) (w 0x39c04143898bea 0xbb21dac785072f 0x158a176c2eb03f2 0xb8404443b985d6))))) (q (q (q (q (w 0xeee17882e1874e 0x592109c2970425 0x320a1e2c56300be 0x121406643898712) (w 0x6441bd8094819b 0x59404a437b830a 0xdec08b83d780be 0x137e178844d08a6)) (q (w 0x14e201ec0ff0079 0xef427c40ff83f2 0x10ce21989a889e3 0x140229cc32d1525) (w 0x14c452e45438b22 0x158e103800e8abf 0x36021c4c3891089 0x12fe2328573097e))) (q (q (w 0x14642be829716b1 0x170e1f085be8ae3 0x10221c4c5f10711 0x8141b345c583b6) (w 0x10d621a86008b8f 0x10ee21d80650549 0x86a1c4c3891089 0x9dc6a645c98322)) (q (w 0x175e0c8883284ef 0x99a2eec54f14cd 0x3672133c23f0b1a 0x180c1d845e180be) (w 0xf161e283f08763 0x20a1f8c2af1b39 0x259a2f1c2af054e 0x4c09b45e585ea)))) (q (q (q (w 0x225c1c4889b03da 0xda42dc41ed8bda 0x7b60f68d368b73 0x2402120c1b50481) (w 0xa7c40b85f307a6 0x30a1e9c0011226 0x2fbc20784910be6 0x1b8c37a872b0bb6)) (q (w 0xf4c0b983a10dc2 0x5ec45688db18ea 0xe2421887d908ee 0x2454318890f0a2e) (w 0x303a061c0011226 0x23ac1db83cd1466 0x16cc24886ff0dd6 0x17645f7857f0aea))) (q (q (w 0x1bd439585f30bb6 0x1b7c37086e30de6 0xa6c6a3817314ca 0x243c21885170186) (w 0x11dc2f889150c62 0x244c45687b511b6 0x17b400087d902f6 0x1861c481ed00c2)) (q (w 0x30e1ba8d8313d5 0x23042e7864715d2 0x7b4000891300c2 0x18c455440618bda) (w 0x244c030890f07a7 0x1862f681ed0002 0x1fe40db8a631885 0xca45568c750082))))))) (q (q (q (q (q (q (w 0x1841958327062e 0x17b40f680011226 0x7d42a2859880c3 0x18c4061846507aa) (w 0x244c003891515d2 0x159c27241b78002 0xf540fac4010a0e 0x18c40618465078e)) (q (w 0x244c03081b715d2 0x17b40f68001122a 0x18d431080618be2 0x17b446984c90187) (w 0x18cc1c441b791ae 0x234c46b81b703db 0xe220dbc5f10bda 0x11944b343178c82))) (q (q (w 0x30e31980c28923 0x182274c3d509d1 0xe22030c6230c6e 0x11fc1c445458c76) (w 0x1666312838888ff 0xe222ffc6370711 0x12041c444a5894a 0x182632183888903)) (q (w 0xe220c7c18f0711 0x128c1c444a7894e 0x10fe21f83888947 0xe22220c4410711) (w 0x61c1c44195832a 0x64e0c98388830f 0x13121c4c4db0711 0x132422144c58992)))) (q (q (q (w 0x112626484488887 0x112a222c4c90889 0x1324324444b8992 0x12c626484b089b7) (w 0x19120ccc4c90331 0x132432346138992 0x18631c80608993 0x24230cc4850d2d)) (q (w 0xbc42eb4091810e 0x4d628c81348baf 0x9a21e2c2f10789 0x18b40044269865e) (w 0xf6192803c8013 0x278a0dbc1b7107d 0x814033432f853e 0x16cc14685d88c37))) (q (q (w 0x6d43558036851b 0x1aac1644625852e 0xa5c4f1462b852e 0x18ce29588048c63) (w 0x195a2b2c1f90ac9 0x6dc37f4637836e 0x2060db80808c77 0x19da31ec1b70ce5)) (q (w 0x6dc3734641836e 0x19160db864c8c87 0x263a1ffc1b707fd 0x6dc1e74647836e) (w 0x19260db8652879f 0x2612325c1b71989 0x6dc158464d836e 0x19460db8c048563))))) (q (q (q (q (w 0xf2329c1b71259 0x16ac200403d836e 0x1956375863a836f 0x195e5898b0b15f5) (w 0x1112312c0c50c49 0x191438d4445810e 0x2a4462444a18942 0xc7618e83570cb3)) (q (w 0x100232dc35b17b1 0x47c329466787aa 0x57c2624671823a 0x19d66078c288ce7) (w 0xb22045c08b0615 0x20a00ac017002a 0x142c24540178122 0x178c28582bc8123))) (q (q (w 0x3fc0b0827b032e 0x3fe0fc856508ae 0x2fea13dc4650825 0x27c26842bd8526) (w 0x13d42868408813f 0x1dec381845d0796 0xb340ed85f70972 0x11ac507877d0d9e)) (q (w 0x211a27acbe70eb2 0x1efc3fe883d06ce 0x18e464a884a8a17 0x17b410288390a16) (w 0x159627a83630bd6 0x17b433bc6391095 0x2edc28885eb0412 0x14742fb875903b2)))) (q (q (q (w 0x12e4235856503ca 0x2eea104c4f506c6 0x1ddc16885f709e6 0x7644ad86cf0eb2) (w 0x12e4235845f0e2a 0x134a104c20901ba 0x73c2ee409f813e 0x14345a489a889e7)) (q (w 0x19dc41c4511908e 0x177620b84068acb 0x117404f8c3b0839 0x1d643b081d90e56) (w 0x14ac41e409f8972 0xdc404f85f70a22 0x8242f5856506de 0x17b427a836308d6))) (q (q (w 0x27c24a8782813f 0x1041b18839067e 0x35942f684f506d2 0xae41d6409f9bbe) (w 0x37c22f420985e2 0x29a405682be85e3 0x101c2d08031151e 0xf1c03b802b04ce)) (q (w 0xa2c31b40318682 0x7e429f40ad8532 0xd9c10285808517 0xf340f1429980ca) (w 0x3fe17580ff03e6 0x78e0c981870105 0x26c215fc1cf1305 0x95c2764341838e)))))) (q (q (q (q (q (w 0x1176252860e86cf 0x172c20184430901 0x843cd81170516 0xf1421d8007004a) (w 0x86c0c880870552 0x64617583b906fe 0xee426f83a30c1d 0x16046b28dc08517)) (q (w 0x2442152c2a5087a 0xa2c152443b9aca 0x7140ea85cb0ace 0xf141dc837f0322) (w 0x86c04385810552 0x75602f821a8323 0x75411241918322 0xbac0fc82a90322))) (q (q (w 0x277c30984808323 0x131430f41d58bea 0x16ec24086130517 0x39c084822503ee) (w 0x6442fa860b03aa 0x152417583a30756 0xddc15f800683ab 0x75417583ab0212)) (q (w 0x75617583a305ba 0x754116805f0129 0x7561d183ab05d6 0x318a152c3a31411) (w 0x42411683f50c72 0x6442fa81d5054a 0x75624282eb0756 0x17c116854918c5)))) (q (q (q (w 0xae4104863902ca 0x8260ea800305d6 0x1e6c221841109d9 0x4340038027003e) (w 0x8b40f982d707ea 0xeb40b2805f044a 0x7542fa800305d6 0xe1048191090a)) (q (w 0xc15b83a70129 0x42411240038902 0x7e17583bb05b2 0x239c1e6850d09f9) (w 0x2bcc044822d0bf2 0x8b42fc88e7079a 0x17e445e84670112 0x39c0848089045a))) (q (q (w 0x7c0ed8a0901ae 0x7e001819105d6 0xb5c2fc88c31321 0x17c112822d03e6) (w 0xbac00f8165074e 0x382a001c4850006 0x377c31c85450bda 0xeec1eb8224803f)) (q (w 0xe5c088402785d6 0x2560c282eb0bae 0x2540f980d1000d 0xe01381f70006) (w 0x11bc1e68af30085 0x2562f689b8804f 0x211a032c0651375 0xb62084c84b0a92))))) (q (q (q (q (w 0xbac10e805f02ca 0x274c46141d58006 0x27440c281d5021a 0x75408a848705d6) (w 0x75617589d1030a 0x26f42f781c711f9 0x942a283171222 0x82600182eb022e)) (q (w 0x8764de81c707e9 0x26f442681c719f1 0x45c31f8003004a 0x17bc47442a585d6) (w 0xd5401a8559192a 0x18d40038a6b017a 0x304c00180250322 0xbac08b862d05d6))) (q (q (w 0x8744c940358412 0x6441528035137a 0x754073808907b6 0xc1758117004a) (w 0xd624383d706f6 0x2f64268cad19f1 0xd601a81d58006 0xbac4e881850219)) (q (w 0x87617589fe8413 0x87460a8635127d 0x17b401ac03503aa 0x120408b41d5907a) (w 0x73c6b24195832a 0x42210ec0350006 0x64464a85eb0bda 0x18241fa42a5806a)))) (q (q (q (w 0xd42fa8191038e 0xd415280950006 0x8740ea80351c02 0xfd43178a9e83ab) (w 0x6442fa8003038e 0x8740ea8095006a 0x109c1c44095806a 0x2542a78d6483ab)) (q (w 0x2244c94095806a 0x121451f8c35000e 0x8144e7818505d6 0xb844c9421d8322) (w 0xa9600182eb0346 0x34c4013801f1181 0x1314212861e803f 0x7c31784430806))) (q (q (w 0x8ac3cd81db05ae 0x35c07380890106 0x940108209032a 0xbac10e8007039e) (w 0x61401a80030322 0xe04a82a5139e 0xfca00fc44107e9 0xf5c00140958892)) (q (w 0x89c0b081968007 0x25fa0c2c2eb03e6 0x16464341918a36 0x8262408114832b) (w 0x45a10ec0a71b39 0x15a42768455089e 0x8ae1538de4844f 0x210c2f68c1511cd)))))))) (q (q (q (q (q (q (q (w 0xa9e17583b4854b 0x89e12580af044d 0x3822152c2a51a61 0x452154c7df1bd2) (w 0x25fa08ac05f0326 0x2d1c0ac89a500ca 0xc1758837071e 0x19615288510972)) (q (w 0x3441c180170219 0xbac4dc806500b2 0x368c0fc81f303ee 0x10a00bc8510002) (w 0x1b5418140658e6a 0x8441f2415980ca 0x1ce402788190dee 0x1a0c021866b015a))) (q (q (w 0x46c08e80e30d0a 0x19436f839d02b2 0x21341e68191004e 0x119c2428487107a) (w 0x3440868113014a 0xb2c10389b90016 0xd543c482a501da 0x283441b81f903b6)) (q (w 0xaa40ba805f012e 0x368c0f9801701f2 0x46c323400b85d6 0x1e144dc4043823e) (w 0x5a027c2eb0fbe 0x2c027831b141a 0xbac6d181f703e6 0xf1c0e7802a8017)))) (q (q (q (w 0x2e0058a08802f 0x442886210999 0x26e2027c5f5182a 0xbac02f87730242) (w 0x13c445406581ce 0x6141a589b8815b 0x3672071c2eb032e 0x46e17581c718ae)) (q (w 0x46c4dc80590d01 0xbac0718e0b10a2 0x89208dc3d50b52 0x3440e78017043a) (w 0x89a0acc2eb00b2 0xc640d4805f00ca 0x71c1c58d9d037e 0x382c42881591372))) (q (q (w 0x9c0ed811b0a92 0xa641ea883d0b52 0x39c027884d015a 0xa94175800b01ae) (w 0x12046d284ec8017 0x194125804f8ad2 0x6fc0d4805f0326 0x274c0e3838b1b3a)) (q (w 0x2c17588511372 0x1940f989b880cb 0x4240c289b880cb 0x275a056c4dd1096) (w 0x1cd44dc877716ea 0x2b428583cd0d62 0x3b41038541040a 0x19426e82a505d6))))) (q (q (q (q (w 0xf3457986b0815b 0xf5441e85a908de 0x19400082a50532 0x38a032c0ad01ae) (w 0x39c032884b0212 0x1fa032c4dd015a 0x129c0c984070b1a 0x45c00b89710946)) (q (w 0x73c24080d1053a 0x2c175806500b2 0x33d442640659ac6 0x10fc00f407f8002) (w 0x2c032807e803f 0x1cc00f80b48017 0x964390401f9912 0x21409080d100cb))) (q (q (w 0xbac08b85f50002 0x1c157801e80ff 0xbac042812100fe 0x7e43b98006803f) (w 0xbac0428121003e 0xa94013897e803f 0x76c2a7854d1186 0x7342c08225045a)) (q (w 0x45408b80d7003e 0xbac0428121055e 0x2d41d98dba803f 0x40c4de807300ae) (w 0xbac0428121055e 0x120400f402788ce 0x15e2f6800a803f 0x8ac0e580651379)))) (q (q (q (w 0xbac07380830242 0x7c02b80010412 0x72c003401f85d6 0x61c04181210456) (w 0x7e175801f0326 0x367202bc3d50835 0x1dc2032c1f31426 0x1cc6448acb07de)) (q (w 0x244c6ce82eb055e 0x1fe01a88970002 0x43406b8bf5004d 0x143402c87711186) (w 0xa941e682eb1912 0x367402c801f14a6 0xd444b80011226 0x367450981f9117a))) (q (q (w 0x225c000891305d6 0x1fc4de8059006a 0x17840324027937a 0x225c000891305d6) (w 0x9e0138065806a 0x1cc126862306a1 0x6540fc83f51b3a 0x72c11582c1044a)) (q (w 0x244c1f882eb00b2 0x19401a88970002 0x1732013c4dd004e 0xb0c1fa84b30bbe) (w 0x35c0ed81f91912 0x28340df801f1b3a 0xbac15284dd004e 0xd444b80011226)))))) (q (q (q (q (q (w 0x367200fc8bd00b2 0x244c461801700e6 0xd444b80650002 0x7e00f88fd00b2) (w 0x55c01580730105 0x7c24288c3077e 0x26f402c81cb0456 0x7e40982eb00ca)) (q (w 0x12141df8c0d0ee1 0xbb4102805905d6 0x225c00089131b3a 0x12043b84027806a) (w 0xae40982eb0326 0xa340a985750c8d 0x1354490891f1592 0x1b6c3918749073a))) (q (q (w 0x1fd406b8175173a 0x5c0528071021a 0x2c2f9832711fa 0xbac3d688a91186) (w 0x25c02c80050536 0x225c28b82a5079a 0xac5298431006a 0x7c01388bd105e)) (q (w 0x230c64740179026 0xf542a98005080e 0x225c0008913004e 0x7e411280a7006a) (w 0x204c02c82eb002e 0x225c00089131b3a 0x32ca00bc813006a 0x13b438883b30cfa)))) (q (q (q (w 0xf3413a856901fe 0x6fc11285810352 0x367402f82eb14a6 0x154c1104027854a) (w 0x9c02782748057 0x173c45e83f50352 0x1c4c0158225015e 0x6fc6ce805f0452)) (q (w 0x448982eb0716 0x2a013c035112e 0x9c242887b0be6 0x18c1148713137a) (w 0x244c6ce805f05d6 0x5c01a88970002 0x2a00bc01f1026 0x5c656801f99f2))) (q (q (w 0x5e4098035112e 0x17c15d8cad0459 0x448982eb1b3a 0x7c2a48035112e) (w 0xd444b80171216 0x3c48940179026 0x7e45a0401f8002 0x9e409801705ca)) (q (w 0x9c00fc01f112d 0x1f52013c0170faa 0x582015c017003e 0x32542a2403585ca) (w 0x239c56886271226 0xac42682b91216 0x222027c0271026 0x26f201ac813006a))))) (q (q (q (q (w 0x21342f988fd09e6 0x22f4409803503e6 0x5c3ea801f009e 0xdfc58f8912803f) (w 0x2cc01e403586aa 0x329a01ec31f018a 0x5140f780a306ee 0x1fd44118349031a)) (q (w 0xc0c47e8119007a 0x1eb4454831f0be6 0x25c1aa891105ca 0xf61b9804102ca) (w 0xd1c256818d1909 0x23f42cf8262809f 0x31416485f30356 0x8bc08c804f0fea))) (q (q (w 0x18e1a383010606 0x329c08c81c50609 0x63403a8149009e 0x18c19087f51046) (w 0x1b4401e882f068e 0x242c01a877d0d8a 0x1040b283551222 0x2134030884d06e6)) (q (w 0x1f541d888cd1222 0xac00f8027002e 0x311c4c140179026 0x17cc47e89bd195a) (w 0xec4488884d03e6 0x31d200bc813002e 0x180c417883101fa 0x9e23284e4803f)))) (q (q (q (w 0x7640c801f0039 0x2f0200fc4830869 0x159c26c402b836e 0xd620085070ae6) (w 0x1aa01ec0bf0c91 0xc2c09181a51586 0x17b400e404f861a 0x18e2868378803b)) (q (w 0x174a00ec01d1031 0x1962b784e1036e 0x1c630f815f0515 0x1fc2039c4890c3d) (w 0x26da03ac60f00c2 0x5f40c1407f90ee 0x28e1b082ce8113 0x2d4a052c93d03d1))) (q (q (w 0x12b409b84af16ae 0x5c43440ad9072 0x12b45b488fc8167 0x2b431a85f30bda) (w 0x38e256839e816b 0x18c207ec09f1085 0x12bc07140ff8356 0x2b431a80b51116)) (q (w 0x2d60618838815b 0x2b41a488391be2 0x38e07e8834815b 0x20d201cc3d50071) (w 0x3f64218b71013e 0x44a081c09f0f95 0x2af2084c1111976 0xd8431b410d879a))))))) (q (q (q (q (q (q (w 0xebc32a83b68227 0x4665dd8842822b 0x213a08dc2e90c01 0x211c31a81218bde) (w 0x46e41e811b0a96 0x152c3fe8405108d 0x1de433f86010aaa 0x20d441e88431776)) (q (w 0x21442d883170236 0x20f400f884b0c5a 0x4de2fa899c803f 0x16ac29b827d0615) (w 0x118c4ad87771776 0x12e423680dd0082 0xe941e58843175e 0x211c01a83170752))) (q (q (w 0x20d441e86110bde 0xbcc17a87bf0236 0xe4c5d58137003e 0x5163168850826f) (w 0x1ddc08c4137826e 0x212c2d88a350e6a 0x1ff408d8835062e 0x4dc0a2801f05e6)) (q (w 0x3e416d401f8c7e 0x158c4ae860081f3 0x26e208cc5f50aaa 0x1f7c02dc05b00f2) (w 0x46e301833113e6 0x1d34303849710f9 0xb1435386a91286 0x19641b089af0356)))) (q (q (q (w 0x4de28c883b0f12 0x2966d780a50db5 0xb1209bc11b026d 0xe8436f86a90262) (w 0x7402d87df02ea 0xbe408d81370afa 0x211c2a5860119ea 0x1ff418e80410bde)) (q (w 0x20f400088510232 0x17d400f8839106a 0x214408c85cf05aa 0x7c41c85f50002) (w 0x1884427405b907a 0x2144314884b00b6 0x7c41c85f50002 0x2144310812080b7))) (q (q (w 0x17d400f88390002 0x1804177861a8237 0x16c08d88470a96 0x17d400088510232) (w 0x16e41e801f1072 0xb4c2f7827b108d 0x20e400088510c3a 0xaac4f9411b8bea)) (q (w 0x213c420834d0fbe 0x217409e804e8243 0x94c24a87df045e 0x744f982690492) (w 0x1b7435b894312be 0x6ac219856f0242 0x213c08d84cd0916 0x212c16a862119ea))))) (q (q (q (q (w 0x214408c87fd0c52 0xbbc3df85f50002 0x20f400f8839086a 0x32643ef404f80b6) (w 0x125424f850510ba 0x250c230860701ae 0x309c36d86dd03b2 0x210c236804f179e)) (q (w 0x10cc033856f0796 0xbbc3df811b099a 0x33d408c862905aa 0x1884427883d086a) (w 0x20e4000885100b6 0x1f7a027c5f5003e 0x46e24a849f18b2 0x9ec145808f1a99))) (q (q (w 0x33d462c84ab0912 0x122c1de843505f2 0x20e400088510232 0x16c02785f5003e) (w 0x5d41e44131907a 0x46c09887df0032 0xb5421983bd0ade 0x18844278cf50c52)) (q (w 0x16c21a804f05f2 0x17d400088510232 0x31ac41e801f1072 0x44288621109e) (w 0x6600f88390bea 0x9ec1418d4d0915 0x13c00c861d18d6 0x46402d8621109e)))) (q (q (q (w 0x7c41c800110a2 0x1a1a00cc5f5107a 0x465b401f811a 0x213c2fa8621133a) (w 0x20e40008850809f 0x16e2fa863f0c52 0x13e4238c6b009d 0x62046c33b0039)) (q (w 0xaaa08cc83d0906 0x18141a6411b870a 0x12d4497874d10fa 0xcdc37c86f30976) (w 0x14bc1e68bf90316 0x5ec2188477009a 0x20ec3c488430263 0x1ff431482d51096))) (q (q (w 0x4de00c85f50ac6 0x255c51483550241 0x119425b86e1069a 0x213c23b8431026e) (w 0x14bc027862104b2 0xb543fe884b0032 0x18a441c85f50ac6 0x76c57688b08243)) (q (w 0x4de20084090b56 0x17e4310884f0262 0x210c16a883b0f12 0x212c297847f07aa) (w 0x120c41e804d0c52 0x20e42b187fd0242 0x119409b41218bea 0x9b433a41318a5e)))))) (q (q (q (q (q (w 0x2fba09bc3cd0366 0x18b4090413d8cbe 0x4d4550863c8243 0x123400c41358c86) (w 0x11a44214019907a 0x1bcc0d98134828b 0x145c3a4874d127a 0x324452a8aa0826b)) (q (w 0x22c414885ad181e 0xf3428b8431026a 0x12fa0a4c4b50976 0x108c27b82ef07aa) (w 0x121c027801907b6 0xd9a0acc1210f7e 0x1bcc1f1895f0766 0x2b24303874d13e6))) (q (q (w 0x213c31688390af6 0x6412c84310c42 0x1efc02786291096 0x26b4609415f8242) (w 0x57c0a441658bea 0x1ca42688843079a 0x20e441d87890eda 0x145c12c84310c5a)) (q (w 0x1ff400c86291096 0x1efc243804f02ca 0x524421415f8242 0x18a4425883b0f12) (w 0x6412c862d1072 0x121c02781650ffa 0x2ad20a4c1210f7e 0x1f7c06784590766)))) (q (q (q (w 0x5f62188495093e 0x2b242bd814910f1 0x1884427815f0dea 0x212c28b82590862) (w 0x1efc00c83cd0c52 0xce400e41498242 0x5f425d813500f2 0x145c218883b0f12)) (q (w 0x1f7c24b849b079a 0x125414e89b9093e 0x118406b8108826b 0x1bc441a81d905de) (w 0xecc41b83e3063a 0x1f7c0678459026a 0x20e424a849f053a 0x188442783db0c5a))) (q (q (w 0x212c28b82590862 0x13c0b287fd0c52 0x1efc00c83cd090e 0x4d60ac88430242) (w 0x210c09a82d50291 0x121c027815902ca 0x20e409087bf0c52 0x1efc00c81450c5a)) (q (w 0xd200cc2590242 0x3174634803588ca 0x173c16583db040e 0x48600c88510232) (w 0x46421885770055 0x1002015c01910a2 0x148401541358ace 0x46400c81f5108e))))) (q (q (q (q (w 0x12e4015c44f0b9e 0xf2c2da843d1086 0x2144000883905e6 0x1ff470585f50032) (w 0x6442883cb0242 0x4862e7811907b6 0x2eec24d84970841 0x5e439187770b4e)) (q (w 0xdc409e81d912b6 0x210c5d684b90386 0x11dc41d87890242 0x267400c88510232) (w 0x6442885f50002 0x13e27b804e8243 0xba402785f90055 0xf6c62e83d51072))) (q (q (w 0x267442184b90232 0x6442885f50002 0x210c06e81208057 0x48401588348243) (w 0xbd4243804e8057 0x441c802b0f7e 0x382c2fa801910a2 0x4641ed801910a2)) (q (w 0x36cc00e402b8b9e 0x20e40158316809f 0x17d400c88510002 0x6402d884a8033) (w 0x213423988428033 0x53426a402b8032 0xa7c0b9405b8976 0x4862f78c788233)))) (q (q (q (w 0x46623b817b0231 0x104a09ec1cd0039 0x1ddc16881db174e 0x118c38a895b0d9e) (w 0x12e403383cb040a 0x3b42fd80191a12 0xc5c23680dd117e 0x2f1447f414591d2)) (q (w 0x10d410281e500ce 0xc5c639846d028a 0x120c07688150726 0x51647480dd117e) (w 0xa5c47f857912a9 0x10d418b8c730a96 0x51443582e90c02 0x20541c988bf0906))) (q (q (w 0x188447f414591d2 0x4820a4c8fd18d6 0x52429185bf0c22 0x4860ed81e50a1a) (w 0x148c09085bf1215 0x79428681db0292 0x225c3138dc08243 0x18b431088988293)) (q (w 0x5662f88018829b 0x31c01e414d829a 0xf610780f719c2 0x281207bc14d0291) (w 0x25b43fb41498bba 0x10cc0a480bb019e 0x17c463c852f117e 0x82c1f585fd05f2))))))))) (q (q (q (q (q (q (q (q (w 0x12242e18611041a 0x3dc1c986210032 0x104c10382cb0812 0x14340f281db0242) (w 0x5360e4801c81ef 0x370207bc0f704b1 0x14bc45e8433188e 0x7942e1890b02bf)) (q (w 0x4860ed812101ee 0x27220b2cc4715a1 0x242c6d884e50a06 0x14340f281db02be) (w 0x5e6623843282bf 0x57e426815f19f1 0xf4c00c417d8c7e 0x5f40d881838002))) (q (q (w 0x5f60af81210b9e 0x18d40c2c1590fad 0x61e0af850d0bca 0x4c000819d0fb1) (w 0xd41f584c90bfa 0x48428682cb040e 0x61c0af817d03ca 0x240400088908317)) (q (w 0x64600081b0831b 0x634291819398f2 0x4840c584c90c06 0x5f60c3817d02be) (w 0x22620c5c191121d 0x6460f6800102b2 0x6440cac1591505 0x5f60af818702fa)))) (q (q (q (w 0xb2c10380eb0811 0x7940af850d03b6 0x1712075c17d01da 0xf20c3c1e50a1a) (w 0x70c1b887150cc6 0x23a406e846d175a 0x18d40be85f11156 0x640c383cb062e)) (q (w 0x2aa201ec15f01d6 0x18d400c803d0242 0x13e201ec0eb02be 0x2e2c4d440eb9392) (w 0x14b42868063121a 0x11f40754063807a 0x35dc45f83d5082a 0x14c428681db00c6))) (q (q (w 0xf42f481e5007a 0xf8a01ec03d1aca 0xf3a031c3e70022 0x10c421b84b9097a) (w 0x25dc30a85190b62 0x20d2075c5b1127a 0x17dc426400b8016 0x2d2421941218032)) (q (w 0x2b04652415f907a 0x146c29885430ffa 0x16442868ac7107a 0x5f600c884d1aca) (w 0x212c295851502bd 0x17a44278d6502fa 0x4860908019109a 0x57e47f854d1029))))) (q (q (q (q (w 0x720bec5f10fad 0x2441ea41878b2a 0x101a048c1f90b52 0x1d6c45841918336) (w 0x17b43ea419794c2 0x6de11987c4833b 0x16642a281c98fb2 0x7a650c801c839b)) (q (w 0x196c32582930c6d 0x13043f441ed8dde 0x7de1b2801c83df 0x7220f7c1ef0039) (w 0x1f540e4c6210c6a 0x4bc03841f98382 0x72038c30d0616 0x1b3c3ba412f852e))) (q (q (w 0x17fc47242098e76 0x14740f5420b91d2 0x2ac2a2888c841b 0x2ac2cc88ea8157) (w 0x2ae2f4820b11d2 0x79428e820909f5 0x82e41087588413 0x11e42fb81e50a3a)) (q (w 0x14740e082090156 0x82628e85f68157 0x15bc2cf812f0ba9 0x83e26184d4825f) (w 0x79428e820b0411 0x87c00e42099c36 0x84610485fe8417 0x9aa10ec5451071)))) (q (q (q (w 0x13b2108cddf0422 0x27210fc3bd12be 0x154403f409d8542 0x15146ef42218872) (w 0x89614f8a970412 0xf7c11042278422 0x2742ea85d90816 0x17dc493893d0e92)) (q (w 0x2ac07681e50a3a 0xa8a110c20d0412 0x17641ee807f0aa2 0x24f437a84ff013a) (w 0x89c11087590ebe 0x2ac07681e50a3a 0x1fe10682110412 0x83403f8225042d))) (q (q (w 0x1fe10881e50a3a 0x160a04ec02b0f7d 0x1fa055c6450e7e 0x98400e407f8b62) (w 0x2660a980988413 0x22ca0a9c2390039 0x90c0d4420d88d6 0x17d40c941a983e2)) (q (w 0x2844b3419385fe 0x62c2b187d30622 0x64c17f88950bea 0xdcc2c240a19aa2) (w 0x64e12783528317 0x720f8c2b30039 0x74400e4211855e 0x7160e2801c83a3)))))) (q (q (q (q (q (w 0x720e5c1cb0039 0x166c00e42178686 0x8962c4801c8443 0x72113c2630039) (w 0x168400e42298b46 0x8ce1278246845b 0x720e9c24f03a5 0x1dc00e42398476)) (q (w 0x8ee2c7801c80ef 0x7211ec23d0039 0x2aec00e423f847e 0x91e56e801c8487) (w 0x72125c4c10039 0x322400e424d84ae 0x95e61c801c84a7 0x7212cc7010039))) (q (q (w 0x315400e41398272 0x1e603c801c84c3 0x72131cadf0039 0x298c00e42698a1e) (w 0x9d62d2801c84db 0x72141c9250039 0x32e400e428d9bc6 0x3a6074801c8527)) (q (w 0x7214cc4cf0039 0x6b400e40238046 0xa86572801c835b 0x9ba151cd890039) (w 0xc1c00e424f849e 0xa96299801c84df 0x72154c55b0039 0x178c00e405380a6)))) (q (q (q (w 0x32e065801c8557 0x72133c2670039 0x36d400e40318062 0xace1fc801c855f) (w 0x72115c22b0039 0x7c00e42b792be 0x46e08d801c803f 0x82200ec21f0039)) (q (w 0x101a10fc27f04f2 0x1bc452f42798476 0x2efc622427f8796 0x8f42b642b9952a) (w 0xafe05088108577 0x60a051c0e10145 0x6c2070c6290bea 0x3862e780e10c7e))) (q (q (w 0x2a920c1c247080d 0x11f44e441b182f6 0x53410542c189ca 0xb0e22285e68417) (w 0x3ee23b868d01f5 0x13dc004813509b1 0x6431a83fc826b 0x17d43fc80010fca)) (q (w 0xd61ea80348593 0xb2400c862107f9 0xb4e1ea85728593 0x3841f5844f03e9) (w 0x1d120fac4f708ca 0x61c28040818102 0xb242f687f485b3 0xb8615780068593))))) (q (q (q (q (w 0xfa2164c2c90fbd 0xb82172c43108ea 0x8b6258820b045a 0x8e404581f1044d) (w 0x8f412b408b811a 0x1bdc591806483e3 0xecc3af86f50ec2 0xa5c0da806c80cb)) (q (w 0x8e60ba8aa480db 0x214211ec46911b9 0x2aac48a89130186 0x17c1cb40c3953e) (w 0x17e0f181170222 0xb2208bc4a70591 0xc9c19980ad815a 0xb2425682a283c7))) (q (q (w 0x7841af899684af 0x8a413c41e1853e 0x8e069802284f3 0x632069c0cf0591) (w 0x17d400088990026 0x7ac109418d8186 0x270c47f41eb83ca 0x63417a8635117e)) (q (w 0xb8624381590be6 0x13dc176cc9511d1 0x384061890d11fe 0x5640c6831705ea) (w 0x63431a82e1090e 0x6362f9848702b2 0x256c391877702cd 0xbb445f416783b2)))) (q (q (q (w 0x6360c6801885c3 0x26604c814f17dd 0x30c2fa80011a6d 0xbb61ff86b4829f) (w 0x3e604181fb01f1 0x116418582ad043d 0x444b42f582a6 0xa660e5829885f3)) (q (w 0x82217fc4310501 0x2052182c2ab0396 0x2132183c84f160a 0x8c4021430b8032) (w 0xbb2021c3011882 0xc041818237023e 0x13e1e0804e8463 0x64211bc0ed08f5))) (q (q (w 0x86a0c8c3d50b6e 0x86e2e482e70ee2 0xbb613585ff1bbd 0xc46000837904d5) (w 0x143418881911aed 0x30c000851d0a5a 0x64606180011aca 0x5a402d870902fd)) (q (w 0x26c1e8841d0dda 0x225202dc4b90386 0x75c132409b8342 0x18e445f41699352) (w 0x26c2f481691aee 0x14c4293852d1aca 0x22ea04dc1910a1a 0x5a6103851f042a))))))) (q (q (q (q (q (q (w 0x38445e852911f9 0x3846d8417f9a0e 0x15b20d0c09b02fe 0xb0c6a641c384fa) (w 0xb0433341d784ee 0x143407085930342 0x242a0d0c09b02fe 0xd210ac8bd0a5e)) (q (w 0x222401ac1f505d2 0x8540c882070a5e 0x26c0bf81a102d2 0x7d401a82c683eb) (w 0x8540bf8191040e 0xd60d081690136 0x2244009814f1071 0x93424540138906))) (q (q (w 0x17c40a287d6829f 0x18d41858d3b029e 0x81c28c85230026 0xf6c04d81910186) (w 0x16a009c035031a 0x1b3434887030e56 0x2eb406e836f05a2 0xf6c06188e508da)) (q (w 0x384433818d0fa6 0x16c30d853480b7 0x30c41748867007a 0x81c4ee8013058e) (w 0x38404d81910a1a 0x356c009c18d006a 0xf601a84f10136 0x242c291817911f9)))) (q (q (q (w 0x4c01a809b007a 0xf6009809b1b82 0x23f44858db11b89 0x4c01e85130a32) (w 0x752009c09b006a 0x31401b40358b32 0x16e06280ac807b 0x63204dc1e90591)) (q (w 0x8fc2b640ad8c5a 0xc640b082aa81bb 0x58617581c503e6 0x282a0b4c3850495) (w 0x8ac153417982a6 0x4f403e805904a6 0xb3202cc2f70a9a 0x100c0cd407d86ae))) (q (q (w 0x4c2c984e882ff 0x19cc58a40139bf2 0x594219407380e6 0x4c10a890b0a32) (w 0x30432940138616 0xd7c53b41658192 0x60e0d681828323 0x3bc0238113059d)) (q (w 0x23dc16840478322 0x2442023c0ef008e 0xe4c0cc8d6508fe 0x195c22d8a7281df) (w 0x10ea089c29f0302 0x63c08988bf0906 0x9bc0b188e913f2 0x374c0e888ff0356))))) (q (q (q (q (w 0x116423387510396 0x1e43e48315055a 0xb2419383930646 0xc2089c32b0652) (w 0x3bc17a403183a2 0x54c14c801f0062 0x9bc0aa83930106 0x1f243a88077028e)) (q (w 0x44c48640ef80f2 0x51c0aa8209003e 0x9bc07780af00ee 0xcac18a87c90ea2) (w 0xc9c1c9832300f2 0x8a089c3290592 0xc245ca81830272 0x44c03c8751047e))) (q (q (w 0x3bc05480b1015e 0x1d4403b826f028e 0x1e419583150f92 0xca416483930646) (w 0xd541254023864e 0x27e4397892f12ae 0x374c486829f094e 0x8fc03b8305003e)) (q (w 0xc543a880230852 0xca4164832300f2 0x2a61958393064e 0x5a444181e110d5) (w 0x134c06184b50976 0x23fc05484d70296 0x374c00f890d0062 0x1dc3d888ab060a)))) (q (q (q (w 0xc5403c87c90ea2 0x129c236817b092a 0x15744fc88e90592 0xca40118429047e) (w 0xc9c1c983230656 0x4fc0788ab08153 0x2140918a27061e 0x10a411f80a9011e)) (q (w 0x1f243a880770046 0xc8c03c832b062a 0xca416483270726 0x74462880008047) (w 0x20c078821f0186 0xa4c0918077048e 0x1e41958751062a 0xb2419383930646))) (q (q (w 0x14941ea40a98652 0x6ec4c085530552 0xc43c088ff05f6 0x1d4412383551b9a) (w 0xe44100886b00f2 0x243414f82470596 0x62402a8087003e 0x48c1828dd30152)) (q (w 0x8fc18a80230526 0x1e4195875100ee 0xc9c19482c90646 0x17b406c401f8726) (w 0xc9c123801f10d6 0xc8c19482c90656 0xcac19484290726 0x24440bc818c803f)))))) (q (q (q (q (q (w 0x3a409180830bda 0x373418a801f0486 0xb24011832700f2 0xcac1c983230652) (w 0xc9c1368406803f 0x8e19482c9003e 0xc54011823b12c5 0x7c19482c9064e)) (q (w 0x8e2cc80c2803f 0x363202ac4a90565 0x22f403bc1ab077a 0x46414f8a1711fa) (w 0x242c09980c50be6 0x406186210faa 0x117424a81750bda 0x154203823b0506))) (q (q (w 0xb2400f821700c2 0x1dc47e40a983d2 0xa7c2f988bd153a 0x1f54485800f0232) (w 0x7c00080c30c42 0xdd445d407780c2 0x228a057c90b11f6 0x366454889d06ea)) (q (w 0x2c0c338842f0521 0x131c28c803301b2 0x21fc117811d015e 0x1a4c37a83010606) (w 0x1b7c370869d127a 0x28940d781b90db6 0x8ec2ae801f02b6 0xce00080c3001e)))) (q (q (q (w 0xd340098bd31475 0x242c47e86470156 0x127431087ad1152 0x30c2cc86030932) (w 0xd641ad80770002 0x3c2ae801f0066 0x406185990be6 0xce00080c30c46)) (q (w 0x1f5203bc46914f5 0x406180330c42 0x7a42f680410592 0x6ac02440338152) (w 0xa7c2f98a9d11fa 0x30c310800f1216 0xb242f680610002 0x1240e4819c8093))) (q (q (w 0x7a401984070452 0x13b2024c0ed0067 0x53415640a9889e 0xd3453e8bf8815f) (w 0x11fc218804d0262 0x116445f83d508ce 0x384486829f10ba 0x9846bc40d991d2)) (q (w 0x3c00f812514ea 0x3a62f680010186 0x11c4074817b1505 0x2a0a074c5ed0002) (w 0x22fc4f582610362 0x23a4070890d01d2 0x3c48880d90176 0x7c2f680010186))))) (q (q (q (q (w 0x95403784d681b3 0x76435b872b157a 0x1b743718a650aba 0x53c2b7824f0db6) (w 0x5ec1a68a9d08da 0x6ac474820509ca 0x24c2a583cb1506 0x81c076801f00ce)) (q (w 0x384486829f1156 0x4061800f1222 0x1be06c84950bda 0xb2406280e911d1) (w 0x1bc45f8119094e 0x3c00f80d9092a 0x38448680010186 0x2c1a037c5ed1222))) (q (q (w 0x14bc1a684770862 0xef445f8a83009a 0x3c00f806f0766 0x38448680010186) (w 0x17c469d85ed1222 0x11c5a0886880df 0x4c109824103b6 0x22a43d682fd1216)) (q (w 0x3b41c986230c42 0x285c05f80c7040e 0x24dc14a81b5003e 0x384436f86a90db6) (w 0x30c0378049001e 0x295c0bd85ed0002 0x4061806f0c42 0x4011400f8bda)))) (q (q (q (w 0x3e037800f0bda 0x4ec023c6210185 0x3c0be8049801e 0x3c09d819480df) (w 0x2fe0708d4a8127 0x2bc01340c78092 0x16ac2ea856f09b2 0xb340ed80f704f6)) (q (w 0x1b8449b86f501e6 0x7c14f8c490db6 0x3c2fa813b0186 0x2792057c357018e) (w 0x137406cc81502be 0x2bc2f8804900de 0x1142068114815f 0x2fe446e81b31592))) (q (q (w 0x10c437c873b0eaa 0xf34297829f08d2 0x58c55c8110808b 0x2af4022892f0742) (w 0xf3414f8469003e 0x1bac206801081d3 0x7b45fc88dd1592 0x1c44497867d0dea)) (q (w 0x4623484310e2a 0x121c06784f701d2 0x137400f829f0a5e 0x3a604980c700de) (w 0xad40b080590ea1 0x164074881480b3 0xbbc4e188bf11d2 0x2bc2f887b110d6)))))))) (q (q (q (q (q (q (q (w 0x124007813b0186 0x23a202cc04100de 0xbbc4e188bf01d2 0x2be02487b100de) (w 0x77405b800d060d 0x1aa403e82cf01ee 0x387c36d86df126e 0x2bc43583571276)) (q (w 0x3c09d80c3040e 0xa6c2fa80410252 0x22ac3d880c700b2 0x1bc26e80d90092) (w 0x522006c5f10092 0x12fc1ea89eb00e6 0x21ac40a81b5058a 0x1b6c46a83550be2))) (q (q (w 0x24c36589370cc2 0x33c00680c30092 0x3c09d848704be 0x149202cc0c700de) (w 0x52403983871a9a 0x12fc1ea89af13d6 0x1ce243825f08ca 0x19cc4f58b150291)) (q (w 0x16ac1e6861f117e 0x24f449384fd11d2 0xb140f283550d4a 0x20540da851914b6) (w 0x97c063804910d6 0x340678073090e 0x4ec061806f0126 0x1662f88059001e)))) (q (q (q (w 0x16403c8031000d 0xe4c24380cf04be 0xc6006806f01c2 0x22fa02cc4870235) (w 0x17642ea84310afa 0x1cc410874880e7 0x13dc1ca806b0b56 0x6fc0ed89c3070a)) (q (w 0xa6c1778a0d01ce 0x24c006803100b2 0x4ec061804900de 0x1bc24380c7001e) (w 0x94a006c06f182a 0x29ac03880070326 0x3842a682b51b3a 0x1242018c2ef070a))) (q (q (w 0xbbc0df80870406 0x43c1894005800a 0x15ac041853b050a 0x283407381bf070a) (w 0x161778031000a 0x1400381a70cdd 0xbbc1c281bf141a 0xd3c1248814800b)) (q (w 0x1d543a5892f1286 0x89a018c29b00e6 0x109401881f1014e 0x3e414585ab0b76) (w 0xb2407082dd01ce 0x24c00283511386 0x1241c9800d0186 0x7f41ca81fb0346))))) (q (q (q (q (w 0x4ec03782ef03e6 0x343a02cc0c7001e 0x42405d8053154a 0x5d402c82d7090e) (w 0x3417789c30592 0x7cc024806f0126 0x1c27b853b0346 0x1bc1778487182a)) (q (w 0xa7c008846080a7 0x22fc4748815079a 0x23a4234801f0f62 0xb7c06b85f1117e) (w 0x13dc60a84dd00a6 0x1044b3850d090e 0x270c0618393000a 0x12404980c7001a))) (q (q (w 0x1bc007813b05de 0x22fc03b88e8800b 0x1b8c4a1872b0492 0x1ac1aa839d0dba) (w 0x25c42d5801b02ae 0x8b4083829b0062 0xf1c06884950962 0x259c2868005053a)) (q (w 0xbbc4e18487182a 0x3c09d80c3003e 0x5d4063804900de 0x16049800d0592) (w 0x24bc24c8045097d 0x11a414f834f02e6 0x7c45f88e9102a 0x3c09d80c309ba)))) (q (q (q (w 0xb240ba80c70092 0xf540028093001a 0x105c25840058be2 0x6ac51680bb08b2) (w 0xa7c1de89af09ca 0x5d40638049102a 0x152c049800d0592 0x17c40378005091a)) (q (w 0x352002c06f182a 0x7c624400d801e 0x6e00f89388023 0x4d2018cb1100e9) (w 0xccc036404588ca 0x14e175805e8093 0xb9202cc14d0115 0x5b429c405f8a56))) (q (q (w 0x1b607e830a80d7 0x30a021c3250085 0x189c061406f8c5a 0x1ce31180c280e3) (w 0x30a03ac3850185 0xe34061407987f6 0x22e24480c28107 0xfda049c61f0185)) (q (w 0x184426d40a78c22 0x2de1a482c8815f 0xb22061c3450591 0x50c16440c7895a) (w 0x3560a082c8819f 0x12c203dc12900f5 0x17cc18540d98252 0x340b782b881d3)))))) (q (q (q (q (q (w 0x24a006c495018e 0x19cc18640ef80ea 0x2d605a8d3881e3 0x3ce069811708b1) (w 0x129207bc0b51be1 0x17d41c9828d015e 0x30c51140f98002 0x1ac42785d5018e)) (q (w 0x3f601585e90536 0x8ca083cd650615 0x2c44057410f83fe 0x44e02a84068223) (w 0xa8a088c1110505 0x35940004115842e 0x10042b38008822f 0x22c0e1841a8233))) (q (q (w 0x17c4ac855e8237 0x3c421405f809a 0xcb44b4411d911a 0xac0908763125e) (w 0x15d4321402b801e 0x1ca091c63d0afe 0x100c06c8839022e 0x107c328828e824b)) (q (w 0x134c2168073187e 0x24bc3958c9109ae 0x11d453087630ec2 0x5d40928dc5107a) (w 0x15743c4883b1072 0x100c06c8587092a 0x36620180d90c72 0xc2c6b285c70ff9)))) (q (q (q (w 0xadc15789b8824b 0x213a00ec01d029a 0x742b881298a8a 0xc6a00ecdf91096) (w 0x2e3c42d884f01f2 0x24bc00e88390bd2 0x3cc2d886170efa 0x20f46fc83bd1096)) (q (w 0x119c04e846b08de 0x185a00ec1070616 0x17fc42585b115c6 0x14745ef830b0a3a) (w 0xc2c6ef801d0616 0x1ddc4b98120803b 0xc2c2358a0f01e7 0x16c40798616820f))) (q (q (w 0x1ff408385ff0142 0x49441e40f3803a 0x74185809d08de 0x740798dde803b) (w 0xac410c401d8616 0x41e31a882a81e7 0x224408b804711f9 0x303a083cd65020e)) (q (w 0x41c69d41178afe 0x8842034107908e 0x5bc1c04125844a 0x35609380d48263) (w 0x20e2093c0b5112d 0x79c329413381ee 0x189445e40df81be 0x4d6409890b0616))))) (q (q (q (q (w 0x41c074c5eb01d1 0x37604580dc820f 0x11e02380731215 0x2d1209cc0330f7d) (w 0x9aa06cc4a901b2 0x224607413b80e6 0x8ec06e408989a2 0x22f403b88e681bb)) (q (w 0x1f04007883480ef 0x8d439a81b2827f 0x2444070890c8283 0x1bc038891081c3) (w 0x1f5457788bc8287 0x54e31c890a828f 0x5562338ca311cd 0x169a081c1030f81))) (q (q (w 0x22320abca0f1332 0x210a0adc93706fa 0xd7441c415f88de 0x56c4374161906e) (w 0x1514488415b90aa 0x49e000812682d3 0x101a01cc1db0071 0x27c700416d854a)) (q (w 0x11dc026827e82f3 0xc2a0bec5090b72 0x41a0c0c84f0bd2 0x75c2094183849a) (w 0x61c03c82d902fe 0x49a0bfc10707c2 0x29040a441878bd2 0xf841de8433090a)))) (q (q (q (w 0x153c0834189820e 0x63e1de8106831b 0x41a0c8c4ef020d 0x139c083419389da) (w 0x6662728106832b 0x41a0cdc3c7020d 0x1674083419d8786 0x69e2a381068343)) (q (w 0x41a0d6c1cf020d 0x13ac08341af838e 0x6e62c581068363 0x41a0ddca4d020d) (w 0x2d5c08341bf9692 0x7164d481068387 0x41a0e3c4f9020d 0x96408341c99306))) (q (q (w 0x73e29e81068397 0x41a0eac9c9020d 0x98c08341d792e2 0x7866e2810683b7) (w 0x41a0f4c8f9020d 0xa7408341ed8cda 0x4ae095810683e3 0x41a033c067020d)) (q (w 0xec08341f39102 0x5460a881068077 0x41a0bbc177020d 0x119408341f58446) (w 0x806105810683f7 0x41a101c4d9020d 0x2814083420987c2 0x85624581068417))))))) (q (q (q (q (w 0x41a10fc48f020d 0x115c08342218b82 0x8962a181068447 0x41a113ca41020d) (w 0x99c08342298b8e 0x8b64d881068457 0x41a11ac65d020d 0xd04083423b8866)) (q (w 0x7de0fb8106847f 0x41a013c027020d 0x53408341498292 0x2ae07480aa829b) (w 0x41a121c261020d 0x3a40314247855e 0x3a613a810680c7 0x41a097c12f020d))) (q (q (w 0x744083413d827a 0x116022810683a3 0x41a066c0cd020d 0x19408340918122) (w 0x16602c810680cb 0x41a0a7c14f020d 0x4c0834005800a 0x9264b281068027)) (q (w 0x41a054c0a9020d 0x3e4083404f809e 0x41e150840681f3 0x18ca042c08501a9) (w 0x1644de40d59aee 0x1940d84059848e 0x6bc00340658442 0x35dc06a82be8363)))) (q (q (w 0x1f54007889681ab 0x6062f881808497 0x2d4002c0050031 0x6063018180816b) (w 0x212a0d6c1ad000d 0x1ff43df883d00be 0x93e0fb8a96849b 0x31c0b780c501f5)) (q (w 0x17b407140c5892a 0x4fc16a8a4681c7 0x1d8c0ad892f001e 0x35418a85f70eb2) (w 0x11742a28283046e 0x38c25281cd0bfe 0x3ee13c823b01d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,106115154387097),(2,2039873),(3,1327236),(4,9187532510330462150758),(5,761192454027657268),(6,5131996857253845497892318319288345),(7,4362510361),(8,11806425149670294986793),(9,136347495768105),(10,1387146622408237061),(11,136351723749416),(12,2039860),(13,2398355982999265525792),(14,572013783363862580),(15,4362575925),(17,16979574880),(19,136905036955750),(21,292760367078285337),(22,100063074844726),(23,10921229162901490114567),(24,1139543211641364524),(25,1139494272970956844),(26,76472675630909606962905184),(27,11363433064927097757716),(28,109958612697127),(29,136902352339046),(30,11363433064927097757721),(32,1523770),(33,52174348958162770623602810949646548998),(34,9187370367548797517926),(35,139096677613680),(36,90673605782064157847527453),(39,129755862048812),(40,9740205143287027277828),(41,65288746551240207293907040),(42,139101979770924),(43,130855306838118),(44,9150648016187419459628),(45,1139445893653798933),(47,36574175444392491486617625),(48,16980516917),(49,812186592599917373381338013766),(50,62644575238865511104625587290680983625),(51,1121506821422776472),(52,7379517376985113370756),(53,299615645498785259635716890649),(54,1139510767792947252),(55,16711688318),(56,16980123774),(57,16980516990),(58,105015911309438),(59,871584748436961944105837625376),(60,132507191197798),(61,918813498284212253),(62,1396151622572630054),(63,4686017992406457573417),(64,311994441502579271313374969862),(65,105015642677374),(66,66497782988257338533707804),(68,32154296157679423510814950981226727187898593296390),(69,131407411134566),(70,106115557187628),(72,12282306662),(73,130856783429758),(74,4868313156636005469310303903744097),(76,63477776974471430240255609680217694239),(77,16978903068),(78,10201276468),(79,572023679639806007),(80,16107511920),(81,1396163717603188767),(82,34155991790787105546231855),(83,1080995313886421095),(84,15839469732),(85,37480722275692616723480620),(86,16711688345),(87,1117024661869158497),(89,136347495350312),(90,2040000),(91,139101174472732),(94,136350784594040),(95,138555176124469),(97,139100906020892),(98,626464457199337177318804365320),(99,16980353052),(101,103366643703852),(102,13490266265),(103,8117414157133414563868),(105,10268876828),(106,1080973873006977129),(108,626470505813040069971070492701),(109,855785096552423587),(110,9335110950022258933804),(111,144296839210555928167846255005161400352772),(112,138546787582064),(113,100064081944673),(114,1080956273908129837),(116,139099563147308),(117,1022576860013924956294701457414),(119,1071978769655718014),(120,1004407183126257761),(121,402911603879115670423241987636688119382034),(122,7969822202239789465736),(123,12885426229),(124,9335133468020462592044),(125,76471273390085096046641196),(126,61148280916317658736162649023625666585),(127,49872654680116184255635481),(129,6715299459800746434584),(131,918825594455875628),(132,534850550051423518200377278596),(134,103366958043229176145305673),(135,56221802890618590693474349),(136,626472621396650712481307303980),(137,139103925927980),(138,139102986395692),(139,153825742729882362034110312221230172864518),(140,75264377072656028303630438),(141,71335294218790557849731174),(142,12885606425),(144,25233653812),(145,2292182183344469089543177380167686),(146,16175177772),(147,12885942392),(148,106111194366004),(149,9150575971236087799928),(151,111230510524462422582689833),(152,279803768724151298359854080025),(153,1572928),(154,614090802414179794295384678425),(155,267918644973836807642336594124521899866806612721270790),(156,1139494272970883096),(157,139096677621872),(158,11342749740),(159,100065759207478),(160,34156102475776038822961197),(161,106111328813176),(162,5111783772596654540651558406037529),(163,337593341768688978173111970715665290305572),(164,1067481769044418708),(165,106390158035981836828803097),(166,11074297900),(167,13489717292),(168,16980148388),(169,1139547058119573616),(170,103372308139462300556599318),(171,38387564173824881884471358),(172,2039933),(174,2064632),(175,66526426767412),(176,864793391559860276),(178,2150158270166174214993048353546246),(179,56993226465101700389534976172187951110),(180,1116998818782445664),(182,1085479672932515884),(184,11806425149670160572433),(185,2292152473388800928571324677619744),(187,1085497265857421414),(188,69827109330999),(190,315803140289228833933291588661016929837081),(191,596747551941905540803866665004),(192,125),(193,1351724),(194,138555176452120),(195,12885942397),(196,1085478021383749734),(197,58337607614451870141317223),(198,15638012073),(199,1646789),(200,129757942939812),(201,15839297700),(202,15839592612),(203,36574175502952481117708329),(204,15839592644),(205,1613957),(206,1679557),(207,11806353092075317469213),(208,16980484301),(211,16175145161),(212,1058442131042238627),(214,11342749858),(215,11342749859),(216,11342749828),(217,13208377722364784074822),(219,105563317854232),(220,16980484331),(221,15570641029),(222,36574175403855696391274537),(223,16980484148),(224,10201538584),(225,139103993299132),(226,15839592649),(227,139104395755622),(228,15839035525),(229,13758652460),(230,139098422247448),(231,16980189286),(232,11074052140),(233,756695457980252205),(234,1917125),(235,15839502500),(236,3383639),(237,139101375586348),(240,16175169737),(241,139092314988589),(244,972888033719558280),(245,279807698175922012762839293993),(246,9335137999663073198249),(247,1139515171947372588),(248,120960775823493),(249,15839592665),(250,107763482263654),(251,139102986444844),(252,16979787800),(253,16712015974),(254,100616522457190),(255,100617059360870),(256,13154672684),(257,136905036693606),(258,1630311),(260,16175145062),(261,120960776216724),(262,900786452437868616),(263,7140274776597630137997032073461790),(264,97318121644076),(265,89464680084046718611824678),(266,13490225254),(267,139100906020908),(269,7969862735186191491174),(270,139094663888948),(271,129753714810982),(272,129753714819174),(273,15637749862),(274,139104395493478),(275,132506923630788),(276,110512261242983),(277,8670816494188779110444),(278,13490266276),(280,427412266665269416948591183847394459795485),(281,837765199679471661),(282,139104395952316),(283,109959283679257),(284,29318849441099861742297108),(285,15839338598),(286,99136086636484344456749124),(287,13490266275),(288,257511175429775839270266994696),(289,1941548),(291,15838781484),(292,15839035541),(293,1116998270905679925),(294,594271671346753885847048192052),(295,1139531660124487724),(299,139100837740572),(301,84628386433217749590450201),(302,139104865853560),(308,9335110950025614884908),(309,16107118704),(312,27039018126277227942404603511050983243172121018374),(316,16980484140),(320,299615645646431282466164056109),(336,1058437182904361004),(337,139102986403884),(344,180759195041015678651917811721),(349,1071986469458173996),(350,34155954825249611298906159),(361,8560190070193539817574),(368,76169705905376451808256097),(374,8121090144),(376,12617996333166656675859),(380,136352327786616),(383,2454451369135565106499611177525293),(389,983092),(395,16711688288),(397,102258943959069),(407,36574175336301700571234329),(410,11806353092075653038109),(414,10604470301),(423,96718234970215893875105821),(472,2031741),(490,1638599),(492,9150666052577034305639),(501,136904768544952),(502,837769594772398143),(512,130857454583910),(515,1917132),(525,130855172620390),(547,1080978823225868432),(549,1080978822956974177),(558,139104060145760),(576,14563876960),(585,1932095923363209242),(592,37480611536681379310354460),(594,16980353120),(613,1071984266945257574),(625,8560181062994285052006),(642,855784545454309478),(674,16980123744),(683,74960411407617964070862950),(687,1693419985244069913),(715,16980517101),(723,106390158108042179981795401),(734,15053110678730052517934),(744,4685968426419526008880),(767,16980516960),(780,120959769190533),(789,2292093042594217275201951136686100),(792,36574175336290705454956569),(797,1783483732595408962),(800,1805968741356404742),(803,262470491963644309505084358662),(806,15089873537195483340806),(807,14499438098204019703812),(813,11806353092076122890271),(818,1860034479021023257),(825,14966546529),(827,139101173841972),(828,1878052727834763290),(831,3481959),(846,3383611),(852,3449129),(855,3547433),(860,3547437),(861,3416373),(866,3547445),(872,3547451),(884,11806488200064876650521),(885,3252549),(887,11806425167262682415121),(889,3449161),(890,3481969),(894,13355991172),(897,3514711),(917,3514721),(921,34156213156240481751449648),(941,3088753),(946,4464621025928092917792),(1041,1117014211945234460),(1080,111225344864155832655675433),(1086,500914421643819640010762882085025894088710),(1112,111225344864155832655814697),(1130,11806425149670294986797),(1163,36574175444402937182822429),(1166,83571004678233),(1168,106389641527145573267013661),(1175,3547457),(1177,1860056472475148375),(1179,3383607),(1181,11806208975238309716009),(1182,3383655),(1200,572008833682432038),(1211,3383679),(1215,13422764104),(1229,38387453493361539474456656),(1244,10872717364),(1246,136350314561656),(1248,36574175403855696391118880),(1253,279807698175818435469571915808),(1264,36573843362462369485029408),(1281,66526963769396),(1295,11584848045254686203930),(1297,139102986403949),(1303,11806353092076055748637),(1315,11806488200064943972400),(1320,38387564200831634429665321),(1328,1693419986854944809),(1348,299612925157436709689146867741),(1354,106389641527147772021833753),(1355,12885893184),(1360,812120101421584147896101838865),(1369,257519941175138855090450382916),(1374,12618009845614873600070),(1380,111225344855152483302449200),(1384,16913465397),(1386,855785096551391255),(1399,2292179711696774707165239630397465),(1407,13577871053491303743536),(1434,139104060407869),(1442,15705145396),(1455,1720444884228038750),(1457,14093884491596093202491),(1458,1720444882952659003),(1471,1139547060871864440),(1485,89464347821974261319671843),(1496,96718234826097956214775833),(1499,15237582624166152822822),(1501,1720444884026662999),(1517,11806353092076122857503),(1518,299612925157369155694736310301),(1534,1076465876877131934),(1556,12618036868861905264713),(1582,7379269648765816676404),(1591,869299193969320086),(1598,14093884482798926389303),(1620,74958086829595815662329929),(1635,136355146989688),(1649,12214804534),(1699,96718234970215894344900633),(1704,16644964464),(1705,11275280424),(1721,36574175403855696256901152),(1775,2064505),(1779,11806208974138261184544),(1791,299612925157436709688140177437),(1792,991318),(1800,11806208970289970487328),(1802,12618144970096973111318),(1805,8120967257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472778 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7dc02680c502a5 0x5a440988bd0616 0x8ec07d82f90faa 0x1360c0827901d2) (w 0x88c0ca81b903a9 0x26e2062c15d03ea 0x17b40d782230376 0x2bfc0c940c5818a)) (q (w 0xecc14b843101f7 0x93441e884b0ffa 0x894472415b81aa 0xa5c1d980fa83eb) (w 0x202402fc43100be 0x1d7c37a81f51166 0x89406a809f0bee 0x1d6c02f40fb842a))) (q (q (w 0x1ffc42c88670abe 0x35448e804d01f6 0x31410a815d044a 0x18c4016405f8206) (w 0x4fc3e087ff10b2 0x73c0d5804d02f2 0xb60ae80c500be 0x19941b185ed0439)) (q (w 0x14ac2fb87591c02 0x2cd202fc23712fe 0xa5c52380c5837e 0x17b425287fd043a) (w 0x9ac2fb8763125e 0x3ee2ff80d5046e 0x282081c1b9080d 0x73c2ff80fb00be)))) (q (q (q (w 0xb402681cd19c6 0x97411d402d82ba 0x28612e822080bf 0x208c05b8a23028d) (w 0x4d400981b5052e 0xc2c48587d51026 0x3ec05e80a081f7 0x18e4026818100be)) (q (w 0x1514016815d05f2 0xb60ae802d05f2 0x6ec0d8822300c9 0x76c003404d8446) (w 0x91c12683b300cb 0x9e411d80e902fe 0x200c006824e8143 0x28400780711112))) (q (q (w 0x3a411d817f04d6 0x6fc11d400d84f2 0x1ff407f815a8143 0x17dc3af86f5009a) (w 0x247441e84310a56 0x28409d85cf001a 0x362f687bf0bda 0x8a026c1a10205)) (q (w 0x360168ddf001a 0x50c12540a18616 0x604016800d0142 0x7f40a68106801b) (w 0x91c003402d8396 0xa845a240a184f2 0x2840e581fd029a 0x11440c181928143))))) (q (q (q (q (w 0x7dc05740bd84f2 0x2f605080bd00c2 0x3c05e854501ed 0x6ac0c940a18142) (w 0x212c1d98631017b 0x18e43fe883d049a 0x31c59a40fb83f2 0xa546ff89e101ff)) (q (w 0x20f441c853102f6 0x24411d80fb0ffa 0x340fc84790142 0x58207dc15d009a) (w 0xc5403581bd0186 0x15143fe88391096 0x35411b80a108ba 0x1342ff8091039e))) (q (q (w 0x340ae81f901f6 0x31c05b860e80d7 0x1ae2f6806a8143 0x5a405084950261) (w 0x2de301827903ee 0x16c0f181b50c55 0x22f4185890b016e 0x417c805f0c72)) (q (w 0x5740fc806b0166 0x1a000c00d0596 0xb61218247005a 0x212c1d980bd065d) (w 0x20f412687fd1072 0x1c4048823b00e6 0x34000815d03f2 0x8c185815d009a)))) (q (q (q (w 0x101a006c00102ba 0x1c407b405b8342 0x5740fc800d001e 0xfac02240018002) (w 0x360fd813d05e6 0xee0cd81d10075 0x23406586fd09c5 0xee01d800d03f6)) (q (w 0x22fc40a836902f9 0xc5c0ac886b01c2 0x10405a800d03f6 0x2d40a7803b0bea) (w 0x87c003400d8002 0x80c01380290077 0x7ec11d820305a6 0x46430040278002))) (q (q (w 0xa60fd82f307d6 0xa5c0a2852f15dd 0x17d40708815036a 0xa42b783170032) (w 0x3401385f1016a 0x2d403780010032 0x159c0f9400d8002 0xfac30084010012)) (q (w 0x612004c1fb05d2 0x405a8009001a 0x2431a80008013 0x74a000c001016a) (w 0xb9c2ab4009804a 0x8540048188801b 0x824265840107aa 0x26048800100f2)))))) (q (q (q (q (q (w 0x17b42a2839300d9 0x9413c8058804b 0x55c473402782ba 0x22f4013804106d2) (w 0x125401288691216 0x18e403881f70a8a 0x960ae82790476 0x15422e816d015d)) (q (w 0x9e0ae8279042e 0xa601280e305f1 0x1ff441e815f0379 0xc5454b85ed07da) (w 0xa42ff845d04d6 0x9e411d82f9004e 0x9e0ae80e9004a 0x9c10b80dd0225))) (q (q (w 0xc6c12b402982ba 0xd5c23a81bd062a 0x20d43fe883d106e 0x8ec13585ed1072) (w 0x272a022c0e904f2 0x5d4218801b0072 0x1041ab8013053e 0x204c44b830b117a)) (q (w 0x8c02288691216 0x9401380730052 0x26c13c823b01d2 0xea012c02d02ba) (w 0x9e02682230376 0x38c2a2402982ba 0x1c40ae402d82ba 0xee0e7815c8073)))) (q (q (q (w 0xb60ae802d00e1 0x1ff423783630379 0x1164218835107a 0x7c407a80690211) (w 0x2a5c2f6804480ab 0x9ac026845d062a 0x73c2ff802d004e 0x16a013c15d01c6)) (q (w 0x202022c60f0386 0x2b242ec857504e6 0xe640b5897f0862 0x1bd4377802f13c2) (w 0x1d8c3af892f0d5e 0x34c02a84670bee 0x35417d826b0002 0x11454b80e5062a))) (q (q (w 0x1cc0128029005a 0xbe013815d0076 0xbc5448bdd0419 0x11418a8a9701ca) (w 0xa406a802d004a 0xec013815d00e6 0xbe0dc811a805b 0xa401684a9080e)) (q (w 0x9c0ae803b07aa 0x9e0ae80270046 0xb60268177015d 0x1d640ec8e151c01) (w 0x1c10d84670bee 0xb6c63781fd01ae 0x385202cc00105ce 0x20ec3c4883d02ce))))) (q (q (q (q (w 0xe8c02c405b9086 0xb431c80d5008a 0x9c048803b07aa 0x280c02d402d82ba) (w 0x42406b826b0bda 0x31c226821b08a6 0x5740168451038e 0x401382e70122)) (q (w 0x65c3fe40598076 0x20f202dc839107a 0x9ac2f68839122e 0x31c22881c700b2) (w 0xec0ae802d092a 0x19342ba85bc805b 0x6f46b982730502 0x16c59a846b0862))) (q (q (w 0x1e2441e87fd037e 0x116202cc8391086 0xb6c045810b03aa 0x40fe850500ae) (w 0x5742f6805880d3 0x9ac01d809101aa 0x9401680090072 0x18340784009804e)) (q (w 0x7fc119807501de 0x22c2b6841b034a 0x94026840703ae 0x106a02cc15d0952) (w 0x22c035c56d021e 0x241ea805880db 0x26013803b005a 0x39c2ec842b0069)))) (q (q (q (w 0x58c3af82e30dea 0x6f46b9812106aa 0x210c41e87fd08de 0x16ac2f685ff01aa) (w 0x39400381fd00ae 0x13422e8315152e 0x17fc0f8854504d6 0xec00484a50902)) (q (w 0x57400080270122 0x3cc1094009804a 0x1abc39582f10132 0x1d4c49b81d912ee) (w 0x11a425c87490eaa 0xda013c297036a 0x77424c86c502ca 0x31f44b081570efa))) (q (q (w 0x592016c4b906d2 0xdc5cd812d0cf2 0x1b1435c86af04a2 0x15b43978725045e) (w 0x183c24a8b7f0b4e 0x15fc0168041067e 0x21c42ed85ab0b5e 0xa5c47384b9004e)) (q (w 0xa44098013036a 0x1eb417c825d0142 0x940f188691152 0xc2c030890b0862) (w 0x2401d88bd02ba 0x28c1588212804f 0x30412089370d52 0x8e40ba86db0dbe))))))) (q (q (q (q (q (q (w 0xac2016c297066a 0x28c16782190172 0x1a743548a1f00fa 0x24ec36d86df126e) (w 0xb4061804106ae 0x2dfc3078071112e 0xa5c47383d5005e 0xa44098013036a)) (q (w 0x184485802704ba 0xec18588bd03c6 0x21a4454802502ba 0x151417c40278012) (w 0x8c0ae80270012 0x86a013c15d004e 0xcfc006860f089a 0x9c12e800106e6))) (q (q (w 0x59a014c00902ba 0x35c0aa402d88d2 0xe8c006821b05ba 0xb400082e70c1e) (w 0x5dc48582f90142 0x17c45e83d504ba 0x22a40ae802711ce 0x1aa006c0090f5a)) (q (w 0x64c2d5835501b6 0x11445bf899b02ae 0xb9c014800d092a 0x11a400082f90972) (w 0x5dc485843111ce 0x22f401283d504ba 0x240ae802700be 0x13542ba8270801b)))) (q (q (q (w 0x12740258ac91162 0x90435486f50e56 0x1b7c37086e302e6 0xa5c0da834f02ea) (w 0x2ff2014c43108d2 0x7f4034841b0106 0xa4061800101a6 0x242c0068039112e)) (q (w 0x22f40f183d502ee 0x239c185801300be 0x943d688a9002e 0x574004825d0c1e) (w 0x2c4042402d804e 0x1b4663402f8896 0x2a4010802f0832 0xb44de812b0336))) (q (q (w 0xa4061800101a6 0x242c0068039112e 0x22f40f183d502ee 0x239c185801300be) (w 0x943d688a9002e 0x24013825d0c1e 0x225c014882302ba 0x1eb4301800d0072)) (q (w 0x5c00988e71152 0x242c18581e3117a 0x17c1ea825d02ee 0x24013802502ba) (w 0x151417c8022801b 0x260ae8009001a 0x400480ad0169 0x8fc0d6822c8003))))) (q (q (q (q (w 0x78411381488013 0x69c0c7848501a6 0x8fc02e8006801b 0x814241806703d2) (w 0x574056800102ba 0x69c09281c48043 0x2ec01b8200804b 0x63c30c820b000e)) (q (w 0x1fc41a4027890a 0x165c0cc402d8ffa 0xbe0c78021034e 0x242a016c02d0001) (w 0xde4728867013e 0x2edc04d868904b5 0x204c0f2851903d6 0x239c3ea830b10d2))) (q (q (w 0x8401b85b101c6 0xee000802f0012 0x4bc26a816f0141 0x210c3fe80eb0972) (w 0x42d887890f7e 0x15e24a82a28097 0x1cac37a85ed0095 0x17dc3ac87610ebe)) (q (w 0x46a88515123a 0x16612e80a08097 0x42d889330e45 0x7dc35e803c80bb) (w 0x52c26a849501d6 0x11b402c816f00ba 0x1f5418580170972 0x354402587ad11ce)))) (q (q (q (w 0x84004802f0076 0x2601080710002 0x2401dc5450041 0x34c06384588013) (w 0xdc2f6802c807b 0x4004802f0452 0x12e0388020806f 0xcfc0c54037806e)) (q (w 0x176017826a80b3 0x19fc70a8ad509f5 0x1dec3bc83550e06 0x210c25c8b5f003a) (w 0x42d8851505ce 0xb9c0018058803b 0x17b400e40038002 0x1c402e8009006e))) (q (q (w 0x7ac0c1401d8042 0x4c12e85b10326 0x8a401788131216 0x40048021031e) (w 0x12c00e830b10d2 0x9741238064806f 0x47c249404b831e 0xdb41b586470932)) (q (w 0x17642ba84370086 0x12c14b80490baa 0x1de436886b90dea 0x12e45dd877d0ef6) (w 0xf400188e70082 0x24010818f090a 0x146418588a90f5a 0x242c2d88037002e)))))) (q (q (q (q (q (w 0x1c4000801d005e 0x82001c03b0042 0x18a001c0030c6a 0x5340ca4009879a) (w 0x57462e8676802f 0x762f680010006 0x7445e8ca902a5 0xe4000815d0006)) (q (w 0x741d88128803b 0xec40b440218bda 0xb8200ec021003a 0x2fc00c40218be2) (w 0x6431a8021003a 0xe0008003003a 0x1bc00183170039 0x3c4444003803a))) (q (q (w 0x226200cc003107a 0x76001884f001e 0x61a010c003152d 0x2a5c093402f8006) (w 0x16ac0f640378006 0x2cd41d082890c2a 0x52c26a84950856 0x5ec2cb811d0972)) (q (w 0x1d8c497875912ee 0x3c09087610e56 0x742ff8479006e 0xc0db8127005e) (w 0x20dc06c81108073 0x24bc2fa809b0dd2 0x11e400781210ec6 0xee00181270bfe)))) (q (q (q (w 0xec6ff80ff1bcd 0x24bc01c87fd0a3a 0x3c0bd81210ec6 0x17fc2cb8479006e) (w 0x6dc093802f003a 0x37fa017c0030002 0x17a400e40398a3a 0xc04d8127036e)) (q (w 0x2d8c07e88368077 0x1d643af89770dea 0xdc007809d0bee 0x6dc13585b10a2a) (w 0x4093803b005e 0x3e46ef403b8006 0x1d644bb8b63106e 0x3c017809d0242))) (q (q (w 0x40db8037024e 0xbc093826b0006 0xa6c015403d8006 0xc093826b006e) (w 0xbc0db803b007a 0xc099402f8006 0xee0618044806f 0xdc002824b0615)) (q (w 0x743eb403d8006 0x10e04d8dde803b 0x6340c84045807a 0xf4017813a8093) (w 0x1260c7804880b3 0x190438f8137041d 0xe6c1d0865b06b2 0x45418d883702e2))))) (q (q (q (q (w 0xbc54a8431092a 0x24f40ec87891076 0x14543b1892f0eb2 0x4843b0872b1242) (w 0xdc01e809d02ea 0x4f4024405d8002 0xc6c1aa81ee8093 0x1ff45d889c1062a)) (q (w 0x16402e80190092 0x2740908763125e 0x7413c80330272 0xf401b81750302) (w 0x8c00e4019808a 0xbc00c81810067 0x24bc0628d468033 0x3c23c81210ec6))) (q (q (w 0x31c039826b0382 0xdc01e8019005e 0x4ea007c181003a 0xdc017802b0536) (w 0x7400781c1007a 0x3e00c803d0302 0xec4007802f0065 0x2002c037000a)) (q (w 0x48c43e400f8072 0xa6c28a8bdb0dde 0x13412440198002 0xae0768004803b) (w 0x2600084310011 0x2a017c0030169 0x1cc3fe8843013e 0x377c002802100c2)))) (q (q (q (w 0x11d4086403384d6 0x1e2441e88430032 0x76428a80a51076 0x1bd43b1892f0eb2) (w 0x82a00cc0010ebe 0x48201cc005090a 0x17b441e801908ea 0x1400587fc8033)) (q (w 0x6600c85ed0017 0x288c41e847505fd 0xe400c8315003e 0x14540218ddf018e) (w 0x1406980210066 0x28bc41b40198002 0x12543b18115125e 0x20f423a87650242))) (q (q (w 0xcc3fe800b0452 0x377c00c802102ea 0x2e2f680050002 0x17b441e80cd0ff9) (w 0x2c14d832d17ba 0x6401985150042 0x364005c001000a 0x6601783b1109e)) (q (w 0xc418d81610735 0x29843b1892f0032 0x2c427883d0276 0xbc1d8804302ea) (w 0xc010826b004a 0x2d9441b40198bda 0x1d6425c80c312ee 0x29844218073046a)))))))) (q (q (q (q (q (q (w 0xec4427883d018e 0x34010800b005e 0x362f6800504d6 0x34007ce1b001d) (w 0x3600580210032 0x15fc55e84a10111 0x1d8414081d90e56 0xf342d985ad0eb2)) (q (w 0x20f402d81210862 0x31c421803908d6 0x20ec3c4884f0136 0x1474103802f0762) (w 0xdc069800d0016 0x17b400280030002 0x13c0ed89b88033 0x15a012c279031e))) (q (q (w 0x5d45ee8765062a 0x17b4012883c8063 0xdc14f8ddf0062 0x64006800b0a3a) (w 0x3c01b400d8002 0x2e0058019001a 0x2c4888127008d 0x36001802f0762)) (q (w 0x8ac134821100f5 0x85c5bf84a90392 0x9e404d802f022a 0x15842e9400f827a) (w 0x1dc24e82310b5a 0x1a7437a872b0602 0x1b6c37086e303ce 0x1041ab8a2f0036)))) (q (q (q (w 0x204c05980a5001e 0x5d4185801f1152 0x10c428b88970136 0xec4488804b117a) (w 0x4006802f0016 0x1264055400f8006 0x2b2403b85ad081e 0x1b8c37a872b1162)) (q (w 0x3c1a7829f0dc2 0x12c0ba88bd0a2e 0x22a444b830b0136 0xbc1d8800b1222) (w 0x3e0018001001a 0x104061825d0c1d 0xbc44b88d506ae 0x15fc06f40198006))) (q (q (w 0x2b2427e8461002a 0x1bd455e81b3047a 0x76449e86bb0de6 0x1b6c36e86df0dc2) (w 0x7c45487ad0032 0x225c007829b0616 0x244447383cd08d2 0x34c01c88bd0a2e)) (q (w 0xbc00583b11046 0xc0028001001a 0xecc3058198802b 0x12cc3398ab3019e) (w 0x38441aa81630126 0x81c1ec84690022 0x49c39985ab0b9e 0x239c1e680150166))))) (q (q (q (q (w 0x22f428b84311222 0xec441180d30072 0x34007829b0616 0xc017800b112e) (w 0x2b22008c0050002 0x1bd46148aa1022e 0x1b7c37081d90de6 0x50415e80110db6)) (q (w 0x54059803b0082 0x11a41e685170862 0x34c01c88e7117a 0x244445487ad1046) (w 0x34007829b0762 0x4017800b112e 0x239a008c003000a 0x11a40044015805e))) (q (q (w 0x126431d86eb002a 0x2b2403b85ad0afe 0x1bcc37a872b0bb2 0x10c436f86e10dc6) (w 0x8a445e819f0a2e 0x3c14d88a91026 0x225c0088175001a 0x4001802f0016)) (q (w 0x12a404a4009800a 0x12140138097040a 0x244445e8051031e 0x90401f85cf0762) (w 0x1b7435d8175003e 0x84c0ef864f0cd2 0x4c1a786df0d52 0x8e406480c10f5a)))) (q (q (q (w 0x225c006800f0012 0x2c454830b0022 0xac0028001005e 0xa447340158006) (w 0x440048013002a 0x22a400f800d001e 0x2c18588970f5a 0x152004c003005e)) (q (w 0x2e00280090902 0x91414d83ed0ba1 0x14c053856d0576 0x1c01081af0352) (w 0x8c2d8804d03e2 0x70c18a85ff04d6 0x1294240845903aa 0x354c00080050012))) (q (q (w 0xbec005400d9bbe 0xd2005c003005e 0x36c1718447020a 0x29c1438087011e) (w 0x6540d281a30ada 0x1c0ce81d5009a 0x1164005802307b2 0x17fc252803903e2)) (q (w 0xbc00682071bbe 0x400280090902 0x26e40d7801c800f 0x377c00380d10ffa) (w 0xbb2005c5ed000a 0xf6400b400d8012 0x40178279004a 0x36c08082e2801f)))))) (q (q (w 0x4600281510346 0xc4c053808f0679 0x101c0df82450ada 0x20dc1aa8011033a) (w 0x16c40168a510ba2 0x377c007832d053e 0x342e780d11372 0x34c010800b040e)) (q (w 0x8c0028001000e 0x62f680091bbe 0x4185802f15a1 0x49c0048022800b) (w 0x280030002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h64 h73 h90 h105 h107 h109 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472778 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,(R u101 Z1889 101),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4061,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),(R u106 Z2262 106),Z3412⟩,⟨⟨Z575,Z4157,Z575,Z575⟩,(R (R Z1469 u25 25) u61 61),(R (R Z2641 u113 113) u123 123),Z3666⟩,⟨Z787,Z1590,Z2771,Z3898⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4005,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1010,(R u37 (R u7 Z1974 7) 37),(R u128 Z3291 128)⟩,⟨⟨Z360,Z4089,Z360,Z360⟩,Z1201,(R Z2354 u42 42),Z3501⟩,⟨(R Z621 u5 5),Z1506,Z2659,Z3756⟩,⟨(R u1 Z823 1),(R (R Z1632 u28 28) u64 64),Z2798,Z3926⟩⟩,⟨⟨⟨Z155,(R Z4024 u90 90),Z155,Z155⟩,Z1060,Z2057,(R u128 Z3309 128)⟩,⟨⟨Z446,Z4113,Z446,Z446⟩,Z1305,Z2401,Z3568⟩,⟨Z700,Z1534,Z2682,Z3816⟩,⟨Z882,Z1754,Z2837,Z3943⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,Z1123,(R (R Z2194 u41 41) u59 59),Z3335⟩,⟨⟨Z512,(R Z4141 u107 107),Z512,Z512⟩,(R Z1392 u123 123),Z2579,Z3617⟩,⟨(R u71 Z748 71),Z1559,(R u37 Z2710 37),Z3863⟩,⟨Z922,Z1837,(R u128 Z2896 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z3991 u107 107),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z971,(R u37 Z1907 37),(R u128 Z3198 128)⟩,⟨⟨(R u71 Z322 71),Z4067,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,Z2266,Z3432⟩,⟨⟨Z581,Z4161,Z581,Z581⟩,Z1487,(R Z2645 u123 123),Z3691⟩,⟨Z795,Z1595,Z2783,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,(R u101 (R u71 Z2000 71) 101),(R u128 Z3295 128)⟩,⟨⟨(R u71 Z365 71),Z4097,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,(R u106 Z2372 106),Z3510⟩,⟨Z652,Z1512,Z2663,Z3761⟩,⟨(R (R Z859 u89 89) u113 113),(R u128 Z1645 128),Z2803,Z3931⟩⟩,⟨⟨⟨Z159,(R Z4029 u90 90),Z159,Z159⟩,(R Z1072 u69 69),Z2061,(R u128 Z3315 128)⟩,⟨⟨Z457,Z4120,Z457,Z457⟩,(R (R Z1309 u25 25) u28 28),Z2435,Z3575⟩,⟨Z704,Z1542,Z2686,Z3826⟩,⟨Z897,(R Z1761 u97 97),Z2855,Z3950⟩⟩,⟨⟨⟨Z190,Z4047,Z190,Z190⟩,Z1128,Z2228,Z3352⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R Z4145 u107 107),(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1427,(R Z2590 u113 113),Z3632⟩,⟨Z765,Z1566,(R u101 Z2736 101),Z3874⟩,⟨Z935,Z1844,(R u58 (R u57 Z2947 57) 58),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z991 u28 28),(R u101 Z1934 101),Z3211⟩,⟨⟨(R u71 Z331 71),Z4073,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1189,(R u37 Z2278 37),Z3437⟩,⟨⟨Z595,Z4165,Z595,Z595⟩,(R (R Z1498 u89 89) u125 125),Z2650,Z3721⟩,⟨Z801,Z1604,Z2790,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4015,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1025,Z2028,(R u128 Z3301 128)⟩,⟨⟨(R u71 Z369 71),Z4104,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1221,(R Z2379 u109 109),Z3519⟩,⟨Z675,Z1516,Z2667,Z3776⟩,⟨Z868,(R u37 (R u1 Z1672 1) 37),Z2811,Z3935⟩⟩,⟨⟨⟨Z163,(R Z4033 u90 90),Z163,Z163⟩,Z1097,(R u106 (R u105 Z2148 105) 106),Z3321⟩,⟨⟨(R u106 Z481 106),Z4125,(R u106 Z481 106),(R u106 Z481 106)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2456 u64 64),Z3589⟩,⟨(R u7 Z723 7),(R Z1549 u90 90),Z2690,Z3830⟩,⟨Z909,Z1788,Z2869,Z3955⟩⟩,⟨⟨⟨Z284,Z4051,Z284,Z284⟩,(R u7 Z1148 7),Z2232,Z3382⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,Z1437,Z2594,Z3652⟩,⟨Z772,Z1572,Z2754,Z3880⟩,⟨Z944,Z1865,(R u58 (R u57 Z2953 57) 58),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3999 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z996 u28 28),Z1957,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4077,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1196,Z2333,Z3452⟩,⟨Z599,Z1502,Z2654,Z3739⟩,⟨Z809,(R (R Z1628 u28 28) u64 64),Z2794,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4019 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,Z2033,(R u128 Z3305 128)⟩,⟨⟨(R u1 Z398 1),Z4109,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1226,Z2388,Z3534⟩,⟨Z682,Z1520,Z2677,Z3791⟩,⟨Z878,(R u106 Z1749 106),Z2821,Z3939⟩⟩,⟨⟨⟨Z181,Z4038,Z181,Z181⟩,Z1107,(R (R u106 Z2169 106) u122 122),Z3326⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R Z1388 u89 89),(R u128 Z2475 128),Z3613⟩,⟨(R u71 Z739 71),Z1555,Z2696,Z3858⟩,⟨(R Z916 u90 90),(R (R Z1817 u97 97) u107 107),(R Z2884 u64 64),Z3959⟩⟩,⟨⟨⟨Z293,(R Z4057 u107 107),Z293,Z293⟩,(R u71 Z1163 71),Z2242,Z3388⟩,⟨⟨(R Z571 u28 28),Z4153,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1441 u90 90),(R (R Z2615 u49 49) u59 59),Z3660⟩,⟨Z776,Z1583,Z2766,Z3884⟩,⟨Z952,Z1869,(R u128 Z3095 128),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,(R u101 Z1892 101),Z3158⟩,⟨⟨(R u71 Z319 71),Z4062,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),(R u106 Z2263 106),Z3425⟩,⟨⟨Z576,Z4158,Z576,Z576⟩,(R (R Z1470 u25 25) u61 61),(R (R Z2642 u113 113) u123 123),Z3668⟩,⟨Z788,Z1591,Z2778,Z3899⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1012,(R u101 (R u71 Z1988 71) 101),(R u128 Z3292 128)⟩,⟨⟨(R u71 Z361 71),Z4091,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1202,(R u106 Z2366 106),Z3505⟩,⟨Z628,Z1507,Z2660,Z3758⟩,⟨(R u65 Z840 65),(R u128 Z1636 128),Z2799,Z3927⟩⟩,⟨⟨⟨Z156,(R (R Z4026 u90 90) u107 107),Z156,Z156⟩,Z1062,Z2058,(R u128 Z3310 128)⟩,⟨⟨Z451,(R Z4117 u107 107),Z451,Z451⟩,(R u58 Z1306 58),Z2408,Z3569⟩,⟨Z701,Z1535,Z2683,Z3823⟩,⟨Z887,(R u106 Z1755 106),Z2843,Z3944⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,Z1124,(R Z2195 u59 59),Z3339⟩,⟨⟨Z514,(R Z4142 u107 107),Z514,Z514⟩,(R (R Z1393 u89 89) u123 123),Z2583,Z3618⟩,⟨Z758,Z1560,(R u37 Z2716 37),Z3864⟩,⟨Z924,Z1839,(R u128 Z2899 128),Z3964⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z974,(R u37 Z1908 37),(R u128 Z3199 128)⟩,⟨⟨(R u71 Z327 71),Z4069,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1184,Z2268,Z3433⟩,⟨⟨Z582,Z4162,Z582,Z582⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3696⟩,⟨Z797,Z1597,Z2784,(R Z3904 u90 90)⟩⟩,⟨⟨⟨Z87,Z4012,Z87,Z87⟩,Z1021,Z2011,(R u128 Z3296 128)⟩,⟨⟨(R u71 Z366 71),Z4099,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,(R u106 Z2373 106),Z3512⟩,⟨Z653,Z1513,Z2664,Z3762⟩,⟨Z864,(R u128 Z1647 128),Z2806,Z3932⟩⟩,⟨⟨⟨Z160,(R Z4030 u90 90),Z160,Z160⟩,(R Z1073 u69 69),Z2062,Z3317⟩,⟨⟨(R Z462 u42 42),Z4121,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1341,Z2437,Z3577⟩,⟨(R u7 Z707 7),Z1546,Z2687,Z3827⟩,⟨Z902,Z1765,Z2856,(R Z3952 u107 107)⟩⟩,⟨⟨⟨Z261,Z4048,Z261,Z261⟩,(R u7 Z1135 7),Z2229,Z3355⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z4146 u107 107),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1428,(R (R Z2591 u113 113) u122 122),Z3635⟩,⟨Z768,Z1568,(R u101 Z2742 101),Z3875⟩,⟨Z938,Z1853,(R u58 (R u57 Z2948 57) 58),(R Z3972 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3996,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z992 u28 28),(R u101 Z1937 101),Z3231⟩,⟨⟨(R u71 Z332 71),Z4074,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1191,(R (R Z2299 u41 41) u61 61),Z3439⟩,⟨⟨Z596,Z4166,Z596,Z596⟩,(R (R Z1499 u89 89) u125 125),Z2651,Z3722⟩,⟨Z802,Z1606,Z2791,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4016,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1028,Z2029,(R u128 Z3302 128)⟩,⟨⟨(R u71 Z370 71),(R Z4106 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1222,Z2382,Z3521⟩,⟨Z678,Z1517,Z2674,Z3784⟩,⟨Z869,Z1712,Z2813,Z3936⟩⟩,⟨⟨⟨Z164,Z4034,Z164,Z164⟩,Z1098,(R u106 (R u105 Z2150 105) 106),Z3322⟩,⟨⟨(R u106 Z484 106),Z4126,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1372,(R Z2458 u64 64),Z3591⟩,⟨(R u7 Z725 7),(R Z1552 u90 90),Z2691,Z3831⟩,⟨(R Z911 u90 90),Z1791,(R Z2880 u64 64),Z3956⟩⟩,⟨⟨⟨Z285,Z4053,Z285,Z285⟩,(R u7 Z1149 7),Z2233,Z3384⟩,⟨⟨(R Z567 u28 28),Z4150,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1438,Z2601,Z3654⟩,⟨Z773,Z1580,Z2755,Z3881⟩,⟨Z945,Z1866,(R u58 (R u57 Z2955 57) 58),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,Z998,(R u37 (R u7 Z1962 7) 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4078,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1197,Z2343,Z3458⟩,⟨Z602,Z1503,Z2655,Z3742⟩,⟨Z811,(R (R Z1629 u28 28) u64 64),Z2795,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4020 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,Z2034,(R u128 Z3306 128)⟩,⟨⟨Z440,Z4110,Z440,Z440⟩,Z1227,Z2389,Z3545⟩,⟨Z683,Z1528,Z2679,Z3792⟩,⟨Z879,Z1750,Z2824,Z3940⟩⟩,⟨⟨⟨Z182,Z4039,Z182,Z182⟩,Z1109,Z2188,Z3327⟩,⟨⟨Z500,Z4130,Z500,Z500⟩,(R (R Z1389 u89 89) u123 123),Z2483,Z3614⟩,⟨(R u71 Z742 71),Z1556,Z2698,Z3860⟩,⟨Z917,Z1818,(R Z2885 u64 64),Z3960⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4058,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1165 71),Z2243,Z3390⟩,⟨⟨(R Z572 u28 28),Z4154,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1442 u90 90),(R (R Z2616 u49 49) u59 59),Z3661⟩,⟨Z777,Z1584,Z2767,Z3885⟩,⟨Z954,Z1870,(R u128 Z3096 128),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u101 Z1896 101),Z3178⟩,⟨⟨(R u71 Z320 71),Z4063,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),(R u106 Z2264 106),Z3427⟩,⟨⟨Z578,Z4159,Z578,Z578⟩,(R (R Z1473 u25 25) u61 61),(R Z2643 u113 113),Z3670⟩,⟨Z790,Z1592,Z2780,Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4009 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,(R u101 (R u71 Z1997 71) 101),(R u128 Z3293 128)⟩,⟨⟨(R u71 Z362 71),Z4093,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1205,(R u106 Z2367 106),Z3508⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1508,Z2661,Z3759⟩,⟨(R u65 Z843 65),(R u128 Z1639 128),Z2800,Z3928⟩⟩,⟨⟨⟨Z157,(R Z4027 u90 90),Z157,Z157⟩,Z1067,Z2059,(R u128 Z3311 128)⟩,⟨⟨Z452,Z4118,Z452,Z452⟩,(R u58 Z1307 58),(R (R Z2430 u107 107) u109 109),Z3570⟩,⟨Z702,Z1536,Z2684,Z3824⟩,⟨Z891,(R u106 Z1756 106),Z2845,Z3945⟩⟩,⟨⟨⟨Z187,Z4045,Z187,Z187⟩,Z1126,(R (R Z2196 u41 41) u59 59),Z3341⟩,⟨⟨Z515,(R Z4143 u107 107),Z515,Z515⟩,Z1425,(R (R Z2588 u113 113) u122 122),Z3619⟩,⟨Z761,Z1562,(R (R Z2722 u49 49) u61 61),Z3866⟩,⟨Z926,Z1842,(R u128 Z2900 128),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3993,(R u1 Z37 1),(R u1 Z37 1)⟩,Z977,(R u37 Z1911 37),(R u128 Z3200 128)⟩,⟨⟨(R u71 Z328 71),(R Z4071 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1186,Z2269,Z3434⟩,⟨⟨Z593,Z4163,Z593,Z593⟩,(R (R Z1496 u89 89) u125 125),Z2647,Z3716⟩,⟨Z798,Z1598,Z2786,Z3905⟩⟩,⟨⟨⟨Z88,Z4013,Z88,Z88⟩,Z1022,Z2022,(R u128 Z3297 128)⟩,⟨⟨(R u71 Z367 71),Z4101,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,(R u106 Z2374 106),Z3514⟩,⟨Z657,Z1514,Z2665,Z3763⟩,⟨Z865,Z1653,Z2807,Z3933⟩⟩,⟨⟨⟨Z161,(R Z4031 u90 90),Z161,Z161⟩,(R Z1075 u69 69),(R u106 (R u105 Z2144 105) 106),Z3318⟩,⟨⟨Z477,Z4123,Z477,Z477⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2444,Z3578⟩,⟨(R u7 Z713 7),(R Z1547 u90 90),Z2688,Z3828⟩,⟨Z903,Z1773,Z2857,Z3953⟩⟩,⟨⟨⟨Z267,Z4049,Z267,Z267⟩,(R u7 Z1139 7),Z2230,Z3359⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,Z1429,(R (R Z2592 u113 113) u122 122),Z3645⟩,⟨Z770,Z1569,(R (R Z2748 u113 113) u125 125),Z3877⟩,⟨Z940,Z1860,(R u58 (R u57 Z2950 57) 58),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z994 u28 28),(R u101 Z1938 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4075,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1193,Z2329,Z3443⟩,⟨⟨Z597,Z4167,Z597,Z597⟩,Z1500,Z2652,Z3724⟩,⟨Z803,Z1608,Z2792,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4017 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,Z2030,(R u128 Z3303 128)⟩,⟨⟨Z386,Z4107,Z386,Z386⟩,Z1224,Z2383,Z3524⟩,⟨Z679,Z1518,Z2675,Z3787⟩,⟨Z875,(R Z1734 u42 42),Z2815,Z3937⟩⟩,⟨⟨⟨Z178,Z4035,Z178,Z178⟩,Z1102,(R u106 (R u105 Z2152 105) 106),Z3324⟩,⟨⟨(R (R Z487 u73 73) u90 90),Z4127,(R (R Z487 u73 73) u90 90),(R (R Z487 u73 73) u90 90)⟩,Z1373,(R Z2460 u64 64),Z3593⟩,⟨(R u71 Z733 71),Z1553,Z2693,Z3832⟩,⟨(R Z912 u90 90),(R (R Z1813 u97 97) u107 107),(R Z2881 u64 64),Z3957⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,(R u71 Z1158 71),Z2240,Z3385⟩,⟨⟨(R Z569 u28 28),Z4151,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1439,Z2604,Z3656⟩,⟨Z774,Z1581,Z2757,Z3882⟩,⟨Z947,Z1867,Z3052,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,Z999,(R u37 (R u7 Z1971 7) 37),(R u128 Z3246 128)⟩,⟨⟨(R u7 Z341 7),Z4079,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1199,Z2344,Z3488⟩,⟨Z605,Z1504,Z2656,Z3746⟩,⟨(R u1 Z814 1),(R Z1630 u64 64),Z2796,(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1056,Z2053,(R u128 Z3307 128)⟩,⟨⟨Z441,Z4111,Z441,Z441⟩,Z1232,Z2392,Z3563⟩,⟨Z684,Z1529,Z2680,Z3805⟩,⟨Z880,(R u106 Z1752 106),Z2832,Z3941⟩⟩,⟨⟨⟨Z183,Z4040,Z183,Z183⟩,Z1120,(R (R Z2191 u41 41) u59 59),Z3328⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R (R Z1390 u89 89) u123 123),Z2541,Z3615⟩,⟨(R u71 Z745 71),Z1557,Z2700,Z3861⟩,⟨Z919,Z1825,(R u128 Z2887 128),Z3961⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4059,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),(R u106 Z2260 106),Z3395⟩,⟨⟨Z573,Z4155,Z573,Z573⟩,(R Z1446 u90 90),(R (R Z2618 u49 49) u59 59),Z3663⟩,⟨Z778,Z1585,Z2768,Z3886⟩,⟨Z958,(R u37 Z1885 37),(R u128 Z3097 128),(R Z3981 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4064,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),(R u106 Z2265 106),Z3428⟩,⟨⟨Z579,Z4160,Z579,Z579⟩,Z1475,(R (R Z2644 u113 113) u123 123),Z3689⟩,⟨Z791,Z1594,Z2781,Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1018,(R u101 (R u71 Z1999 71) 101),(R u128 Z3294 128)⟩,⟨⟨(R u71 Z363 71),Z4095,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1209,(R u106 Z2368 106),Z3509⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1511,Z2662,Z3760⟩,⟨(R u65 Z849 65),(R u128 Z1641 128),Z2802,Z3930⟩⟩,⟨⟨⟨Z158,(R Z4028 u90 90),Z158,Z158⟩,(R Z1070 u69 69),Z2060,(R u128 Z3314 128)⟩,⟨⟨Z454,Z4119,Z454,Z454⟩,(R u58 Z1308 58),(R (R Z2434 u107 107) u109 109),Z3572⟩,⟨Z703,Z1541,Z2685,Z3825⟩,⟨Z894,(R u106 Z1758 106),Z2853,Z3948⟩⟩,⟨⟨⟨Z188,Z4046,Z188,Z188⟩,Z1127,Z2223,Z3351⟩,⟨⟨Z525,(R Z4144 u107 107),Z525,Z525⟩,Z1426,(R (R Z2589 u113 113) u122 122),Z3620⟩,⟨Z762,Z1563,(R u101 Z2729 101),Z3868⟩,⟨Z932,Z1843,Z2908,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3994,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R u37 Z1913 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4072,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1187,(R Z2274 u107 107),Z3436⟩,⟨⟨Z594,Z4164,Z594,Z594⟩,(R Z1497 u125 125),Z2648,Z3719⟩,⟨Z799,Z1603,Z2788,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4014,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1023,Z2025,(R u128 Z3299 128)⟩,⟨⟨(R u71 Z368 71),Z4103,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1220,Z2375,Z3515⟩,⟨Z671,Z1515,Z2666,Z3764⟩,⟨Z866,(R u37 (R u1 Z1666 1) 37),Z2808,Z3934⟩⟩,⟨⟨⟨Z162,(R Z4032 u90 90),Z162,Z162⟩,Z1076,(R u106 (R u105 Z2145 105) 106),Z3319⟩,⟨⟨(R u106 Z479 106),Z4124,(R u106 Z479 106),(R u106 Z479 106)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2453,Z3579⟩,⟨(R u7 Z714 7),(R Z1548 u90 90),Z2689,Z3829⟩,⟨Z906,Z1787,Z2859,Z3954⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4050,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1145 7),Z2231,Z3372⟩,⟨⟨Z548,Z4148,Z548,Z548⟩,Z1430,(R Z2593 u122 122),Z3651⟩,⟨Z771,Z1571,Z2753,Z3879⟩,⟨Z943,Z1861,(R u58 (R u57 Z2951 57) 58),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z995 u28 28),(R u101 Z1939 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z334,Z4076,Z334,Z334⟩,Z1195,Z2332,Z3446⟩,⟨Z598,Z1501,Z2653,Z3735⟩,⟨Z808,Z1609,Z2793,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4018 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),Z2031,(R u128 Z3304 128)⟩,⟨⟨(R u1 Z389 1),Z4108,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1225,Z2385,Z3528⟩,⟨Z680,Z1519,Z2676,Z3789⟩,⟨Z877,(R Z1737 u42 42),Z2817,Z3938⟩⟩,⟨⟨⟨Z179,Z4036,Z179,Z179⟩,Z1103,(R u106 Z2154 106),Z3325⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,Z1384,(R Z2461 u64 64),Z3596⟩,⟨(R u71 Z736 71),Z1554,Z2694,Z3854⟩,⟨(R Z914 u90 90),(R Z1814 u97 97),(R Z2883 u64 64),Z3958⟩⟩,⟨⟨⟨Z290,Z4055,Z290,Z290⟩,(R u71 Z1161 71),Z2241,Z3386⟩,⟨⟨(R Z570 u28 28),Z4152,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1440,Z2613,Z3658⟩,⟨Z775,Z1582,Z2764,Z3883⟩,⟨Z948,Z1868,(R (R (R Z3077 u28 28) u59 59) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4002,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1005,(R u37 (R u7 Z1973 7) 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z343 7),(R Z4087 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1200,Z2345,Z3500⟩,⟨Z609,Z1505,Z2657,Z3754⟩,⟨(R u1 Z817 1),(R (R Z1631 u28 28) u64 64),Z2797,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4023 u90 90),Z141,Z141⟩,Z1058,Z2055,(R u128 Z3308 128)⟩,⟨⟨Z443,Z4112,Z443,Z443⟩,Z1233,Z2394,Z3564⟩,⟨Z699,Z1530,Z2681,Z3810⟩,⟨Z881,(R u106 Z1753 106),Z2833,(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z184,(R Z4042 u107 107),Z184,Z184⟩,Z1121,(R (R Z2193 u41 41) u59 59),Z3333⟩,⟨⟨Z509,(R Z4140 u107 107),Z509,Z509⟩,(R (R Z1391 u89 89) u123 123),(R Z2564 u49 49),Z3616⟩,⟨(R u71 Z746 71),Z1558,(R u37 Z2703 37),Z3862⟩,⟨Z921,Z1836,(R u128 Z2890 128),(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4060,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u71 Z1169 71),(R u106 Z2261 106),Z3397⟩,⟨⟨Z574,Z4156,Z574,Z574⟩,Z1447,(R Z2619 u59 59),Z3665⟩,⟨Z785,Z1586,Z2769,Z3896⟩,⟨Z961,(R u37 (R Z1888 u5 5) 37),Z3098,Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
