import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1453688 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 32438747504683) (lf 123709085524113) (lf 141303419314353)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 123709622493337) (lf 70926889525313)) (node (lf 1269787) (lf 139100906021037) (lf 106390194929471084095537184) (lf 3473729)) (node (lf 123708011454617) (lf 125908377247941) (lf 15906726059) (lf 94568469331996))) (node (node (lf 11074183301) (lf 26941055131661) (lf 12544200349672429617172) (lf 1024053)) (node (lf 86321931657363) (lf 12819259543) (lf 14967070875) (lf 3162371)) (node (lf 1286173) (lf 35738356244527) (lf 1053968771944571042) (lf 3391829)) (node (lf 15235113123) (lf 44535120453641) (lf 139104396091627) (lf 117661166649416))) (node (node (lf 13490135177) (lf 91277957943850287122169894) (lf 1540282755513507910) (lf 139105067049149)) (node (lf 6641530511650192507012) (lf 105016045559963) (lf 123709890928845) (lf 3326223)) (node (lf 6375858207) (lf 17114325167) (lf 1612349146718330950) (lf 3490145)) (node (lf 15369347237) (lf 8560262142083443753096) (lf 9298240007367613317292) (lf 2064508))) (node (node (lf 1302673) (lf 11879702701) (lf 48934106603593) (lf 141304358985919)) (node (lf 84628054144109948558278664) (lf 35738221977645) (lf 12913288357382577635358) (lf 3227943)) (node (lf 53328528777233) (lf 141300197744817) (lf 132506789404901) (lf 3506545)) (node (lf 15503515811) (lf 14832738445) (lf 1080995317913796782) (lf 15503515811)))) (node (node (node (lf 10872832132) (lf 10994736874783114616866) (lf 1008921229187940496) (lf 9445818464107209818288)) (node (lf 10403094675) (lf 12550824099) (lf 1008925627905638552) (lf 141304359002337)) (node (lf 10404368998033204142098) (lf 139101174472885) (lf 9445746397716005191888) (lf 3195205)) (node (lf 8265006124671624773784) (lf 954875284611965060) (lf 15772442795) (lf 1277980))) (node (node (lf 1122313) (lf 90673421238059478307602444) (lf 121510330785941) (lf 17114833147)) (node (lf 117108525670547) (lf 12752142502) (lf 1810525) (lf 3285391)) (node (lf 103914386186381) (lf 69823350956063) (lf 130307497681061) (lf 3359063)) (node (lf 55528357404707) (lf 128106595147973) (lf 139104396091621) (lf 117661971955796))) (node (node (lf 24740957888517) (lf 11745452199) (lf 1540282755446259734) (lf 139104127525053)) (node (lf 47830433718291) (lf 9224227824150619963546) (lf 139103322218653) (lf 3277079)) (node (lf 14966595743) (lf 35738356260921) (lf 1612349146650951718) (lf 3359079)) (node (lf 99517413499013) (lf 1925339) (lf 69826572574823) (lf 99517413499013))) (node (node (lf 1187857) (lf 12953460909) (lf 48934106505241) (lf 140203773386943)) (node (lf 84122774184073) (lf 68723839311917) (lf 140202833862871) (lf 3178801)) (node (lf 88521357631641) (lf 1153027620231151792) (lf 16175145191) (lf 3219847)) (node (lf 15637733541) (lf 62127843418185) (lf 1974385) (lf 15637733541)))) (node (node (node (lf 4630585349) (lf 129205167038635) (lf 14430150867) (lf 2056403)) (node (lf 14161240211) (lf 11363464596172608667668) (lf 1794139) (lf 141304358772929)) (node (lf 102814874558611) (lf 139100905971885) (lf 9445746397715736690848) (lf 3457353)) (node (lf 1335331) (lf 56630687899719) (lf 62129722712109) (lf 102266661453876))) (node (node (lf 84122371432581) (lf 103915460010125) (lf 121510330671253) (lf 17114816747)) (node (lf 117108525703317) (lf 104465551376534) (lf 53332555702301) (lf 3178761)) (node (lf 121508719730829) (lf 106115691405487) (lf 128108474179749) (lf 3277149)) (node (lf 11611185315) (lf 128107132035269) (lf 139104396091565) (lf 1753174))) (node (node (lf 95117487743109) (lf 16040583343) (lf 122609976533143) (lf 1139548160517701820)) (node (lf 10671562903) (lf 35738222026805) (lf 139103053652125) (lf 3490073)) (node (lf 12819095703) (lf 96716463925156082222497824) (lf 1044962122311188646) (lf 3539303)) (node (lf 8412526040113556504708) (lf 5167947789) (lf 69826438291503) (lf 8412526040113556504708))) (node (node (lf 10805715085) (lf 132503030833297) (lf 53332287234073) (lf 1153061708313116862)) (node (lf 119307280507017) (lf 68723570810909) (lf 140202699612319) (lf 3522869)) (node (lf 123705863954585) (lf 1613893) (lf 15638241481) (lf 3383707)) (node (lf 15637717129) (lf 62127843385361) (lf 111225898279995991730552880) (lf 15637717129)))) (node (node (node (lf 13221568645) (lf 1053944579064430763) (lf 14430134419) (lf 1728691)) (node (lf 29139004497941) (lf 99517749035156) (lf 14832853203) (lf 141303419248833)) (node (lf 837756402579759250) (lf 9298023808194401697948) (lf 15369789603) (lf 3293515)) (node (lf 12013838499) (lf 15436677319) (lf 68727060930605) (lf 105565599039546))) (node (node (lf 13490004101) (lf 8707655931444491223180) (lf 990909030104334484) (lf 16846119099)) (node (lf 99516339626117) (lf 1414164371881812010) (lf 139103322218715) (lf 3162383)) (node (lf 8117414155484147122316) (lf 17114341567) (lf 1044961022799544484) (lf 3375457)) (node (lf 125905692565667) (lf 7969930299079227113608) (lf 130307497500845) (lf 131956697071716))) (node (node (lf 112711552966797) (lf 62125695688749) (lf 999917878962077846) (lf 1720445434923434046)) (node (lf 14429708439) (lf 33539064504365) (lf 69825498701915) (lf 3522845)) (node (lf 18144022470681) (lf 96718788228421268019740704) (lf 62129454243941) (lf 3375473)) (node (lf 1368227) (lf 14832738501) (lf 140203773485287) (lf 1368227))) (node (node (lf 14026940553) (lf 8855301943827497320592) (lf 123709622509769) (lf 70927023743073)) (node (lf 972865490711134356) (lf 103916399665325) (lf 1144037465621446814) (lf 3522875)) (node (lf 106113677893777) (lf 112713432342661) (lf 7449960491) (lf 3506559)) (node (lf 127554490237064) (lf 132506252353741) (lf 141303419363561) (lf 127554490237064))))) (node (node (node (node (lf 1204357) (lf 32438613270563) (lf 132505178546321) (lf 9445818464107210014928)) (node (lf 1204243) (lf 1532083) (lf 119311307448473) (lf 70926889394241)) (node (lf 32437673631771) (lf 139100906021021) (lf 106390194929471083827036192) (lf 3506497)) (node (lf 123708011454609) (lf 117111747289221) (lf 16040943843) (lf 98966515908636))) (node (node (lf 13221666949) (lf 59926672416781) (lf 121510599237843) (lf 827477)) (node (lf 99516071190675) (lf 12013854871) (lf 14698569883) (lf 3195139)) (node (lf 85837127663781805736280084) (lf 35738356244511) (lf 1876069) (lf 3424597)) (node (lf 8338730055520019054755) (lf 57729259970569) (lf 132507057873069) (lf 125357748158536))) (node (node (lf 900803498022609028) (lf 11879702699) (lf 1540282755513507862) (lf 141304224653533)) (node (lf 7822122132367603810436) (lf 7010609527555859234970) (lf 139103322218709) (lf 3457297)) (node (lf 10805829787) (lf 17114325151) (lf 1612349146718330918) (lf 3514795)) (node (lf 12148056197) (lf 181426532859980) (lf 1957999) (lf 2080894))) (node (node (lf 1433745) (lf 132503030849709) (lf 48934106603545) (lf 141304358887615)) (node (lf 84628054252200188107210772) (lf 35738221977629) (lf 123710025195735) (lf 3309867)) (node (lf 53330676293661) (lf 141300197744801) (lf 128108608659657) (lf 3252619)) (node (lf 15503581351) (lf 8707854109071898083468) (lf 1144046262788374702) (lf 15503581351)))) (node (node (node (lf 1089541) (lf 102816082665643) (lf 1080978823225868432) (lf 9445818464106941382832)) (node (lf 14161191059) (lf 12550824083) (lf 977398781112287384) (lf 141304359002305)) (node (lf 87421711769747) (lf 139101174472877) (lf 8302034753247350751392) (lf 3227975)) (node (lf 8265006124671624773776) (lf 1026932878649892996) (lf 16846250155) (lf 98967589650476))) (node (node (lf 40133852209157) (lf 130304007577771) (lf 117112149942421) (lf 16980599019)) (node (lf 117110136283283) (lf 12752142486) (lf 53332555816989) (lf 3293443)) (node (lf 121508719730843) (lf 69823216705583) (lf 125909316706469) (lf 3424599)) (node (lf 29140078338053) (lf 119311039013063) (lf 132507057823949) (lf 125358553464916))) (node (node (lf 42334217805837) (lf 12819226795) (lf 119311441748119) (lf 1153060609606910172)) (node (lf 47830836387863) (lf 9224218816401005428890) (lf 139103053717709) (lf 3375385)) (node (lf 10671579287) (lf 35738356228145) (lf 131407277777123) (lf 3424615)) (node (lf 125906229502117) (lf 15705260236) (lf 62129856897071) (lf 125906229502117))) (node (node (lf 5435957257) (lf 11879686289) (lf 53332287332425) (lf 1153061709118554334)) (node (lf 119307280507029) (lf 68723839311901) (lf 123710025162911) (lf 3375413)) (node (lf 106113677910173) (lf 1153027620231151776) (lf 15638257865) (lf 3391869)) (node (lf 11879637129) (lf 62128917192781) (lf 111225898279995991999184976) (lf 11879637129)))) (node (node (node (lf 4630618117) (lf 102816082649251) (lf 14698586323) (lf 2056371)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 6376104027) (lf 141304224686305)) (node (lf 120407060603027) (lf 139100905971869) (lf 9445746396616225063072) (lf 3195211)) (node (lf 2885984291) (lf 179227241021511) (lf 59930565189677) (lf 116560312827956))) (node (node (lf 9731907717) (lf 130304812884133) (lf 990910679573217476) (lf 17114816731)) (node (lf 99516071190661) (lf 35737953542169) (lf 68725987057693) (lf 3211529)) (node (lf 8117288054694580748428) (lf 106115691405471) (lf 130307497435301) (lf 3244383)) (node (lf 12148056227) (lf 128107668906181) (lf 132507057627309) (lf 125359358771296))) (node (node (lf 112709673787525) (lf 8781505959783715651750) (lf 999917878962176198) (lf 1153060608667254972)) (node (lf 14429659287) (lf 35738222026797) (lf 8265136760400524181660) (lf 3522841)) (node (lf 14966579351) (lf 96718788228421268288241712) (lf 1071984270166769830) (lf 3457387)) (node (lf 1368103) (lf 14027432133) (lf 140203907735787) (lf 1368103))) (node (node (lf 11879456909) (lf 12953460881) (lf 123709622509781) (lf 1148555359906676926)) (node (lf 88520954912905) (lf 68723570745373) (lf 140202699579551) (lf 3309881)) (node (lf 123708011454623) (lf 55531042054213) (lf 16175145161) (lf 3408255)) (node (lf 96768164659336) (lf 62128917192721) (lf 111225898279994892218925104) (lf 96768164659336)))) (node (node (node (lf 10000375941) (lf 1053944578930204834) (lf 14698569875) (lf 137454121795762)) (node (lf 46731190542357) (lf 846776247694688404) (lf 16846135515) (lf 1157564759124345056)) (node (lf 981871590655615122) (lf 9298023808194401632412) (lf 15772475619) (lf 3178833)) (node (lf 15235063971) (lf 15436792007) (lf 62129722466349) (lf 1523770))) (node (node (lf 10268844169) (lf 8707709974640019669132) (lf 990910679573102740) (lf 2072701)) (node (lf 117108525670533) (lf 1414164371881811994) (lf 139103053766869) (lf 3211535)) (node (lf 8117414157133615890572) (lf 12819325103) (lf 1062975421309026468) (lf 3408225)) (node (lf 125906229436579) (lf 8560226109437932765320) (lf 139104127393965) (lf 1867876))) (node (node (lf 918828892453707908) (lf 35737416605713) (lf 999917328870719638) (lf 1720445434923302974)) (node (lf 963857191877664914) (lf 33539064504349) (lf 69825498701911) (lf 3359011)) (node (lf 35736342732825) (lf 96718788228420168508112928) (lf 57731273498697) (lf 3408241)) (node (lf 1433767) (lf 15906480325) (lf 140203773485231) (lf 1433767))) (node (node (lf 11879587985) (lf 1482931) (lf 123709622509721) (lf 70927023743041)) (node (lf 972861642219094152) (lf 103916399665309) (lf 1843297) (lf 3375425)) (node (lf 123705863938193) (lf 125908377215173) (lf 1630363545496281130) (lf 3539327)) (node (lf 127555161342088) (lf 123709085556881) (lf 132507192074449) (lf 127555161342088))))) (node (node (node (node (lf 1335429) (lf 58827831877675) (lf 132506252353681) (lf 9445818464107210014896)) (node (lf 1812127763) (lf 1466531) (lf 123709622395033) (lf 70926084087873)) (node (lf 32437539397651) (lf 106115557138605) (lf 106390194929469984315408416) (lf 3522881)) (node (lf 7084274890716363292816) (lf 125907840311429) (lf 16846282987) (lf 102265050841116))) (node (node (lf 13221798021) (lf 59926403915789) (lf 119311307530437) (lf 827445)) (node (lf 117108257235091) (lf 12819161239) (lf 16846119067) (lf 3227907)) (node (lf 85837127663781805736230924) (lf 69823350956091) (lf 13134568226422339960868) (lf 3473749)) (node (lf 1351717) (lf 99135754527527676485877828) (lf 139104127639781) (lf 131954818023496))) (node (node (lf 1155085) (lf 12819243183) (lf 1540279456911376406) (lf 141304224653501)) (node (lf 7822230220957683957892) (lf 9224227824150620029098) (lf 123709890928797) (lf 3490065)) (node (lf 10805829783) (lf 9371810785588751483038) (lf 1612345848116068390) (lf 3539297)) (node (lf 15369412773) (lf 1794253) (lf 62129856929895) (lf 15369412773))) (node (node (lf 1433759) (lf 12953460911) (lf 53332287348809) (lf 141304358756543)) (node (lf 84628054252200188107194376) (lf 68723839311925) (lf 140202833862875) (lf 3391789)) (node (lf 53328528744465) (lf 141300197728417) (lf 15638257893) (lf 3449251)) (node (lf 11879637157) (lf 1712209) (lf 1144046262788341934) (lf 11879637157)))) (node (node (node (lf 872488965) (lf 102815948431523) (lf 1080987069898653840) (lf 9445818463007429755056)) (node (lf 10403111059) (lf 1482805) (lf 1008925627905540248) (lf 141304358904033)) (node (lf 102815008792731) (lf 139101174472861) (lf 9445746397716005191840) (lf 3375433)) (node (lf 8265006124671624741008) (lf 1026937276964839556) (lf 9224444023324234498218) (lf 102266124582956))) (node (node (lf 40133852274697) (lf 130303739125925) (lf 121510599237829) (lf 16980599003)) (node (lf 86321931657349) (lf 11946737814) (lf 53332555767885) (lf 3350935)) (node (lf 103914654638229) (lf 69823216705567) (lf 130307766132933) (lf 3473751)) (node (lf 55528894341157) (lf 128107668906183) (lf 132507057823917) (lf 1736788))) (node (node (lf 9887797121270329483268) (lf 16040452267) (lf 122610110881943) (lf 1153060609606910140)) (node (lf 1252047977422446610) (lf 9224227823600260169882) (lf 121510330736797) (lf 3408153)) (node (lf 12819095707) (lf 35738356228129) (lf 131407143526599) (lf 3457383)) (node (lf 125905692565637) (lf 1679437) (lf 69826572574767) (lf 125905692565637))) (node (node (lf 82209907429036952849055752) (lf 16174686381) (lf 53332287332377) (lf 1153061709118554302)) (node (lf 88520954929289) (lf 33538661785629) (lf 140202833862815) (lf 3391797)) (node (lf 123705863954589) (lf 1153027620231053472) (lf 132506789388489) (lf 3416479)) (node (lf 15637815463) (lf 62128917192777) (lf 111225898279995991999184944) (lf 15637815463)))) (node (node (node (lf 10000343173) (lf 837765199746654370) (lf 14295916691) (lf 1859795)) (node (lf 1220629) (lf 103366241173668) (lf 6376087579) (lf 141304224686273)) (node (lf 120409073885339) (lf 139100905906333) (lf 15504023779) (lf 3244363)) (node (lf 1306066984232058915) (lf 127008023060679) (lf 68727060930661) (lf 125356405981236))) (node (node (lf 10268778629) (lf 6936768500368374268044) (lf 990910679573217428) (lf 17114816699)) (node (lf 117108257235077) (lf 171527639564312) (lf 105181121517887267174711324) (lf 3227913)) (node (lf 8117414157133615939732) (lf 12953575599) (lf 1062977070778040516) (lf 3318163)) (node (lf 15369281699) (lf 119310502109321) (lf 139104127590605) (lf 1835104))) (node (node (lf 95118293082253) (lf 1450033) (lf 999917878962176150) (lf 2089087)) (node (lf 10671546515) (lf 35738222026781) (lf 1826911) (lf 3244315)) (node (lf 14966841503) (lf 96718788228421268288241696) (lf 1071983720075411622) (lf 3506539)) (node (lf 56628003266595) (lf 14832771277) (lf 140203907735783) (lf 56628003266595))) (node (node (lf 10805715081) (lf 16174817457) (lf 119311441764553) (lf 2105473)) (node (lf 119307817394325) (lf 106115557187741) (lf 1008928926708973726) (lf 3359035)) (node (lf 88521223381137) (lf 11953940561512800755716) (lf 1080992019110461640) (lf 3441023)) (node (lf 127555161342116) (lf 12396716465226405969936) (lf 132507192107241) (lf 127555161342116)))) (node (node (node (lf 11074117765) (lf 1053944579064422562) (lf 981902380739747986) (lf 1024101)) (node (lf 29138736029701) (lf 103366241058964) (lf 14832853147) (lf 1157564758318907584)) (node (lf 981886983952629915) (lf 9298010295745849426076) (lf 15504007331) (lf 3211601)) (node (lf 11476983971) (lf 1646665) (lf 59930162339885) (lf 1572928))) (node (node (lf 110511187435657) (lf 8707709976289488437388) (lf 1761367) (lf 14020102025498287898684)) (node (lf 117110136348821) (lf 1414164371814563866) (lf 121510733455517) (lf 3244303)) (node (lf 2080595991) (lf 12819325087) (lf 1062977070777794724) (lf 3440993)) (node (lf 12148121765) (lf 8560262138234951729288) (lf 9298240007368016167084) (lf 1884262))) (node (node (lf 385041) (lf 62126769446957) (lf 1777753) (lf 14093889002892771967038)) (node (lf 1253401) (lf 68723570860085) (lf 69825498701855) (lf 3178789)) (node (lf 53328528777241) (lf 106115691421873) (lf 62129454243913) (lf 3457393)) (node (lf 15503581351) (lf 13758931085) (lf 140203773452463) (lf 15503581351))) (node (node (lf 14027071633) (lf 12550840499) (lf 119311441666201) (lf 70927023611969)) (node (lf 972865490711134344) (lf 139100906021045) (lf 106390194929471084095537232) (lf 3408193)) (node (lf 106113677861009) (lf 117111478853765) (lf 16040960235) (lf 109961363914776)) (node (lf 127555161325704) (lf 132505178579089) (lf 132507192074417) (lf 127555161325704))))) (node (node (node (node (lf 1335443) (lf 32438747488291) (lf 1080987069898653896) (lf 8892402629997261095088)) (node (lf 10134659219) (lf 1466515) (lf 1008925627905638600) (lf 141304359002353)) (node (lf 50031738724379) (lf 106115557138589) (lf 141302345441489) (lf 3547567)) (node (lf 8264866511433774596240) (lf 125908377182341) (lf 16040943787) (lf 105563585773596))) (node (node (lf 7231862348606289805445) (lf 90673421238059478307651620) (lf 121510330785989) (lf 696373)) (node (lf 99516339626131) (lf 104465551376534) (lf 9224371956933029675162) (lf 3252619)) (node (lf 103914654638235) (lf 69823350956079) (lf 130307766132963) (lf 3539285)) (node (lf 29140078338083) (lf 119310502125765) (lf 139104127639725) (lf 1638472))) (node (node (lf 24740957921293) (lf 16040468655) (lf 12617996333166656798742) (lf 141304224522429)) (node (lf 1237015) (lf 9224227824150620029082) (lf 139103322218701) (lf 3211543)) (node (lf 12819112095) (lf 1581121) (lf 13208364209916567142438) (lf 3391845)) (node (lf 15369281669) (lf 1925325) (lf 69826572574827) (lf 15369281669))) (node (node (lf 11678236816) (lf 16174686383) (lf 53332287348761) (lf 140204578824383)) (node (lf 88520954929301) (lf 35738221912093) (lf 123710025195679) (lf 3457327)) (node (lf 53330676293657) (lf 869299194305052832) (lf 132506789404873) (lf 3187075)) (node (lf 11208532105) (lf 53331750395977) (lf 1144045712696983726) (lf 11208532105)))) (node (node (node (lf 2483101701) (lf 129204227498147) (lf 1080987069898621072) (lf 2056419)) (node (lf 14161207443) (lf 3557072917) (lf 1008925627771322520) (lf 141304358904001)) (node (lf 120407194837147) (lf 103915996946589) (lf 9445746397716005126304) (lf 3424585)) (node (lf 8265006124671490523280) (lf 1630279) (lf 1941613) (lf 1409068))) (node (node (lf 1188989885118226436) (lf 130304812884139) (lf 119311307415701) (lf 16980598971)) (node (lf 99516339658901) (lf 12752044182) (lf 53332555767837) (lf 3547567)) (node (lf 121508719763613) (lf 12953575611) (lf 130307766132901) (lf 3490135)) (node (lf 10773348923200854310916) (lf 119311039013061) (lf 139104396091597) (lf 125358687682646))) (node (node (lf 86321394720901) (lf 12819226791) (lf 122609976631495) (lf 1153060609606779068)) (node (lf 10268893331) (lf 1548349) (lf 139103053717661) (lf 3424537)) (node (lf 14966579355) (lf 70922862583865) (lf 1071984270166999206) (lf 3506535)) (node (lf 125906229436549) (lf 6241787981) (lf 69826438324327) (lf 125906229436549))) (node (node (lf 9731940489) (lf 106114751766673) (lf 48933972287513) (lf 1153061709118423230)) (node (lf 119307817394327) (lf 68723570810925) (lf 140202699612375) (lf 3506485)) (node (lf 106113677910169) (lf 1153027620096835744) (lf 16175145189) (lf 3359103)) (node (lf 15637815461) (lf 53331750363153) (lf 111225898279995991998988336) (lf 15637815461)))) (node (node (node (lf 11074084997) (lf 1053937981860438178) (lf 14698602707) (lf 1859763)) (node (lf 29138736029715) (lf 103366241173652) (lf 14967087323) (lf 141304224555201)) (node (lf 120409073868947) (lf 7084401006900703232156) (lf 15772459235) (lf 3260747)) (node (lf 11208532131) (lf 14362935495) (lf 62129722662957) (lf 1474612))) (node (node (lf 110511187370117) (lf 8707709976289488486564) (lf 972894631594852500) (lf 16846250171)) (node (lf 117110136316053) (lf 1531963) (lf 123709890978005) (lf 3195149)) (node (lf 8117414157133615939724) (lf 12953575583) (lf 1062977070778040484) (lf 3342687)) (node (lf 99517413499043) (lf 8560262142083443769540) (lf 139104127590573) (lf 126459138850916))) (node (node (lf 95118293049477) (lf 35737416622125) (lf 972895731106496662) (lf 1720445434923434078)) (node (lf 14429642899) (lf 68723839311931) (lf 53332690034775) (lf 3391773)) (node (lf 1318945) (lf 96718788228421268288176160) (lf 1908841) (lf 3285391)) (node (lf 161631296610338) (lf 15906513101) (lf 140203907735727) (lf 161631296610338))) (node (node (lf 11879456905) (lf 16174686353) (lf 119311441764505) (lf 70927023841393)) (node (lf 720660063086346376) (lf 139101174472891) (lf 1144037465621479582) (lf 3391803)) (node (lf 106113677893785) (lf 117111747322053) (lf 1925227) (lf 3473791)) (node (lf 1044931881714614408) (lf 123709085556937) (lf 132507192107217) (lf 1044931881714614408)))) (node (node (node (lf 13221601413) (lf 1417261) (lf 1744981) (lf 1024085)) (node (lf 46732801187861) (lf 12819259559) (lf 16846151899) (lf 1157563658807279808)) (node (lf 981886983952621714) (lf 1564735) (lf 15772442787) (lf 3375445)) (node (lf 15235080355) (lf 40136939708425) (lf 132507057873125) (lf 116561655005256))) (node (node (lf 13490069641) (lf 7449468971) (lf 52232641372183) (lf 141304224768237)) (node (lf 117110136283269) (lf 105016045559979) (lf 139103053766813) (lf 3260687)) (node (lf 6375596059) (lf 17114325179) (lf 1892455) (lf 3473761)) (node (lf 11611185285) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 1966192))) (node (node (lf 148437157003280) (lf 11215908654132681342992) (lf 53332287348821) (lf 1720444884026638398)) (node (lf 84626873552489231146975240) (lf 33539064438813) (lf 69825364451415) (lf 3211559)) (node (lf 35736342732817) (lf 141300197744829) (lf 62129454227529) (lf 3482023)) (node (lf 1892519) (lf 15906611405) (lf 1144046262788374758) (lf 1892519))) (node (node (lf 14027202705) (lf 12148170915) (lf 123709622493385) (lf 70926889525345)) (node (lf 972865490711117960) (lf 103916399599773) (lf 106389051217826615441096736) (lf 3440961)) (node (lf 123705863905425) (lf 125907571875973) (lf 15906726115) (lf 1245208)) (node (lf 1400875) (lf 132506252353737) (lf 141303419347177) (lf 1400875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca3e2c25d06a5 0x135c28047c786f6 0x12c428244d78956 0x13441e547c987d6) (w 0x28c00447cb897e 0x1f3614a82970386 0x1f3e2b481df03f5 0x1f460d981c30011)) (q (w 0x5b60bd816d00cd 0x182a0bdc76d0dd9 0x192a376c40504ee 0x1d8c38a47d38986) (w 0x1f5600083c30d4a 0x1f5e25c84c70795 0xc5a390c76d0e41 0xf2a3ecc339067e))) (q (q (w 0x1c123edc4bb0996 0x1a9c35247058d5e 0x1aea353c0010d4b 0x402f86a30ed2) (w 0x12408281030fbb 0x1bfa3efc1250246 0x66c29047e18eca 0x7f403c860c8fc7)) (q (w 0x1d223f2c56f04ee 0x7143f247e78ee2 0x1fae3b6876a8fd3 0x7ea3f6c76d0df9) (w 0x1df23f7c2770076 0x12cc280477d8076 0x17c35686c08fe3 0x1b0605e829a8d5b)))) (q (q (q (w 0xbc35c87670d61 0x5fc03346b180be 0x29420a84348fe7 0x1fde20884528feb) (w 0x1bea378c6af0de1 0x1d9439547f98ee2 0x110c3fdc7750e57 0x6ec0e780088ffb)) (q (w 0x1ffe26d8500839f 0x200628a85650a9d 0x186a401c7490a85 0x1d943ba48058c5e) (w 0x1dc43b748078e96 0x202e1c3853a9013 0x203625781630a01 0x1dba3a5c7650e95))) (q (q (w 0x2ac14b476f8ff2 0x20243ac47f98502 0x20462088456901f 0x1dae3b5876d0e75) (w 0x1c0c3a0c7430e81 0x205626184349027 0x14e240bc4cf0c9d 0x36a40cc615084a)) (q (w 0x206e15482ad02a2 0xf0c35d87690e25 0x172c2e286bb80be 0x207e3b88758903b) (w 0x186a410c14f0235 0x149c30d48238a3e 0x209e4048738904b 0x1dbc1ab48298cae))))) (q (q (q (q (w 0x20b623e87b09057 0x144a417c4150125 0x1854219483187fe 0x1eb2419c37b0a6a) (w 0x12143da48358906 0x20e63f686d6906f 0x20ee24180a501f5 0x20f6148817b0df9)) (q (w 0x1d1a41fc5b70c99 0x28c14b47ed8fda 0x2ac41748418502 0x1b963b686e49087) (w 0xe542a848458dfa 0xef41e9838c908f 0x104c21a4849877e 0x21360d982949097))) (q (q (w 0x1db43a3484f8f9a 0x19a3adc75b0e8f 0x1abc36c485184ca 0x9940ed81fa8db3) (w 0x21560a3806690a7 0xa141534857848a 0xcd415742a783b2 0xccc033485983b6)) (q (w 0x216e19c866c8667 0xab242ec1d903e5 0x14e242fc1d9050a 0xe5422b486186f6) (w 0x219631a82cc90c7 0x1eae31286270f55 0x192a433c5d50cd9 0xc4414a48698c52)))) (q (q (q (w 0x21b60ef81f890d7 0x21be1ed83d90c95 0x612438c3430555 0x21ce28485130292) (w 0x1b5a43ac5a90a6d 0x6dc43546d78eda 0x21e62db853690ef 0x1e5243dc1b503f1)) (q (w 0x1e4e3d587930c46 0x1e5c3cac6270f59 0x9b40e081fc8f57 0x21fe0ed806690fb) (w 0x7f23a4c81f0e91 0xf2a40fc1fb032e 0x220e31588818c5a 0x187c42783130f81))) (q (q (w 0x221630a8434909f 0x19a443c33f0555 0x136c32d488984c2 0xcc619883329117) (w 0xcce26784110869 0x7ca446c20d0595 0x13a4337488f8362 0x71414c48918d12)) (q (w 0x225641e835a9127 0xf0a44bc33b0589 0x183c32847138e26 0x226e2e485ea9133) (w 0x225a44ec37b0a69 0xcf4163420b8416 0x82c0338897821a 0x1c8e3b28722913f)))))) (q (q (q (q (q (w 0x53e0a784a109ed 0x6260c48061031d 0x193c2d085af1101 0x53408c418f8ca6) (w 0xb1c25086729103 0xe6c2b583969143 0x22963b486a29147 0x229e2e484db0cb9)) (q (w 0x22a603d824700cd 0x219a455c40300cd 0x2d421b48678c52 0x22be28b8534915b) (w 0x19a133c26700cd 0x105c22948b181a2 0xe1c29c48b389c6 0xe041e548b5838e))) (q (q (w 0x22e6315862d116f 0x158c29c48bb8866 0x10e245ec51506f6 0x184445d48bf8826) (w 0x52403d80669177 0x230e0e381f89183 0x23160be827306d9 0xb1a463c49d0235)) (q (w 0x1ca2464c283065e 0x12ec45f47298ee2 0x10ae2158388917f 0xab2465c56503e9) (w 0x5c43f948cd81a6 0xf6c00c83888fe7 0x71c0fc85370a72 0x84411d48cf916a)))) (q (q (q (w 0x1f84367423b8602 0xc7c07183510fc3 0x234615682a9018e 0x192a469c37f0a71) (w 0x235630785170fae 0x47a368c7430da1 0x67410e411f8296 0x1aa438b48d78492)) (q (w 0xe0429d46a98786 0x23660ec82a88e2f 0x7ca46dc5730c19 0x34c15540ed81da) (w 0x237e1b8842091bb 0x12bc23583730841 0x47e046811e86e7 0x1f0a470c0d308ad))) (q (q (w 0x56c1aa48e38c52 0x1c5638a83c291cb 0xab2472c2d511c9 0xfb428248e781ae) (w 0x23ae2b0853691d3 0x1f52476c1c50529 0x77c15448ef8406 0x23460ef88d091e3)) (q (w 0x1b4a121c2430431 0x1d9436746af8d5e 0x1b4e1c885448d9f 0x116a479c1d91035) (w 0x232247ac0c709aa 0x93c42a48c98c6e 0x129a42ac2ad0556 0x133c21a48f78976))))) (q (q (q (q (w 0x10ec208848c91f3 0x3cc02148fb8872 0xda247ec075002a 0x105c27b48ff84d2) (w 0x1ad2480c45708b2 0x31c22246b58ec6 0x241601f81fa9207 0x8340d1490784ee)) (q (w 0x6c410682349213 0x24362c382169217 0x243e06384d508a9 0x230a488c5d50cd5) (w 0xfb42f948c38072 0x245601d80809227 0x245e1a0834300cd 0x161415481df0bc1))) (q (q (w 0x2466338866f0c26 0x19a428c27310a1 0xaa248dc337066a 0x34443f491d83b6) (w 0x182248fc2ab0552 0x200a490c5d30b46 0x175430548038ee2 0x16cc30445678ace)) (q (w 0xb2430982c29247 0xb263ab86be8587 0x19b235fc5c30be1 0x46c16347578bb2) (w 0xf541ef8608924b 0x24a62e9866c924f 0xa0c31b82110589 0x24b606984589257)))) (q (q (q (w 0x19bc0ed86130551 0x125c337492f9232 0x184c337449b8936 0x24ce06c82aa9263) (w 0x42400086a50da9 0x83e10781a28213 0xb12352c6370589 0x98c03346d5841a)) (q (w 0x11e4284426384e2 0x1b7249ac4e907fe 0x40d786a10ece 0x1a8606b82aa835f) (w 0x215a36ec5190345 0x1dc437a485780f6 0x1be638386f88deb 0x1bde37b876d0ee5))) (q (q (w 0x2383c03303e5 0x18d433946a38d46 0x445286c68edb 0xb26164805e8ee7) (w 0xdb2452c5c90a85 0x243249bc3390d1e 0x9fc43b490d849a 0x1db619f876c90ef)) (q (w 0x82a43ec56f10f9 0x169c11d420b8506 0x23de20988f68477 0x229a483c573120d) (w 0x18e445048a78cf2 0x227e141889e9143 0x1f7a49cc5150c35 0x1aac00047df85be))))))) (q (q (q (q (q (q (w 0x1aae35e805e8003 0x1b202fc6b900bd 0x1b0c03646b98d8a 0x65636d819480db) (w 0xf0a120c6e70481 0x1d4c2bd43c38e32 0x15ee3aa857a8d7b 0x1c420cac7710329)) (q (w 0x1d7c3a646c38ebe 0x1b6e3af875c8d8b 0x902036c75f00d9 0x1d7c35e42418ebe) (w 0x1b9e3a1872e8d7b 0x1c3a35cc7430d71 0x1d9c02f470f8eca 0x1ade3b486b680bf))) (q (q (w 0x1a8a384c7690e11 0x1da438946a38ed2 0x1c2e3b1870a8e23 0x2370c7630dc1) (w 0x1cd41e140018e6a 0x10ae011842a8787 0x227a389c62d11ed 0xa24004471985fe)) (q (w 0x1cd608b80088e5f 0xb0a3a1c6190871 0xcc61988067021a 0xb123a6c0330101) (w 0x1d4e141833f0c6a 0xb0e086833d0585 0xcf631c8735058d 0x1d561ef83db0871)))) (q (q (q (w 0x2192397c28b0e5d 0x186a3aec283067e 0x138c253475f8a2e 0x129a3b1c639022e) (w 0x9ac0f947658c72 0x34419d80670076 0x6c40ec82ad0552 0x9ac44447678506)) (q (w 0x1dc630884348ed3 0x1e32432c7e101c9 0xe223c6c2d505ce 0x222629c853707b6) (w 0x1e343c082d30f09 0x227e12e85f28f1b 0x19ba47bc2010fb9 0x16ec1e5493b89aa))) (q (q (w 0x194c315862d127b 0x1b8c10446538c9e 0xfac35d40018002 0xa0405382968413) (w 0x2e405380088dc7 0x6561018194814f 0x24fe26c84dd0d75 0x66c30d49418b36)) (q (w 0x1aac38583928337 0x1c2e2e486588727 0xf9e1f783e7127d 0xc941a9876f0e15) (w 0x250e3fd8440927f 0x1d043b049458cae 0x36427b84528ec3 0x252639486ca928f))))) (q (q (q (q (w 0x5444a5c08701b5 0x17824a6c2a9055a 0xc94445494f8afa 0x16d42d283ca92a3) (w 0xc9c19486aa92a7 0x25062c889408d57 0x193a4a3c94708ad 0xc9447249558626)) (q (w 0x256634487b492af 0x256e31585a50ca1 0x1c2c4aec80f0bd9 0xcb432d495f8b92) (w 0x25862e48656865b 0x14ea4b1c3250e15 0x173432c48999132 0x1374196432b8656))) (q (q (w 0x1dce3b980cc865b 0xa5a4b2c5b70ca1 0x58c1aa496784f6 0xa524b5c2d512d3) (w 0xffc287496d84f6 0x25c62da83ca92df 0xd524b9c5a90c95 0x135432d497582ce)) (q (w 0x25e628c853a92ef 0x186a4bdc1a10469 0x237c29d497d882e 0x25fe19c82aa91bf) (w 0x26062e986310cd5 0x20724c1c0210011 0x17cc2f683f307d6 0x40c0ac8122903b)))) (q (q (q (w 0x35c20c886282b3 0x13f641484fc930b 0x17aa414c4db0cad 0x10da2f5c657101e) (w 0xcfc494480f8c2a 0x14e2494c6370d1a 0x248a407c37b101e 0x1f72138c27107fa)) (q (w 0x223eec0cb0192 0x261e1428923850e 0xab24c4c0d31021 0x78c458498b84f6) (w 0x78e48d82a90556 0x263626083f90a25 0x10d44c7c0230715 0xffc1e049918866))) (q (q (w 0x3941d085f09327 0x1f9c36786db0a82 0xe8637d86ff0e02 0x99a4bac67d12e9) (w 0x67410b426784ee 0xa2c08882c6833b 0x1b5614486d4932b 0x21920cec2490339)) (q (w 0x27444a835b001e 0x17cc36d87008493 0xbd408d486586ae 0x21d24cbc2cd058a) (w 0x14cc32848758ade 0x238c4b949998872 0x267628a85509337 0x1d8628287610be5)))))) (q (q (q (q (q (w 0x1d3a4cfc1b30011 0x57407149a18dce 0x269613f88f29347 0x38a476c30911d9) (w 0x1d824a4c4431292 0xfb4235868502c6 0x2fc0044761895e 0x18ac32649a78156)) (q (w 0x226e33c889a9353 0x15043a786e70881 0x1d263a485409357 0xd624d6c3410bc1) (w 0x135418f85031026 0x17c24d7c66b0cda 0x1f9c2a047498e92 0x8261f982088a83))) (q (q (w 0x10d21f9c37d1159 0x146c30d49b18976 0x26d620884329367 0xc7c06387fd0cb9) (w 0x21aa3fec2a9055a 0x554499486b837a 0x116422b89010c32 0x26de40985029203)) (q (w 0x111a4dcc3ed0a05 0x24c415549bb9342 0x20a43fd84469263 0x22962ac88a4937b) (w 0x201e38588070a8d 0x198c4dfc2510689 0x1fb63f683569383 0x8f411a85810439)))) (q (q (q (w 0x7e24e1c1bf00ae 0x7e24e2c019004a 0x1aea4e3c0150042 0x1aea2e3c5cd0b8e) (w 0xe444a245cd8652 0xee226fc4df0b92 0x524498494580fa 0x17244034931828a)) (q (w 0x25764ae8658900f 0x209e32d88270a01 0x257a4e4c76f12e9 0xf9430549cb8ab2) (w 0x43e08784a6939b 0x175433581550cd9 0x13a4346866a939f 0xda449888a893a3))) (q (q (w 0x22aa454c33906d6 0x19a2b3c567139e 0x8720b5c17902d6 0x168e11e82350b46) (w 0x22ae26885af0ca1 0x15862b085150a69 0x3ea433c68710cd 0x3f24e9c0ff028a)) (q (w 0x11dc40849d581a2 0x33c41d49d781a6 0x276e06882ae93b3 0x9cc132891b00ce) (w 0x277e0e981f293bb 0x278625584d90a01 0x20c2360c30f0d81 0x224253483188fe))))) (q (q (q (q (w 0xb7c15d441b8836 0x25f6319897c93c7 0xf2a4f2c6390795 0x24fa4f3c5af0b42) (w 0x130c4c8493f8cf6 0x26aa4c8c41108e6 0x26ae1c8846509b6 0x71c4f4c1b50011)) (q (w 0x239e14388e693d7 0x7e24f6c2b306a9 0x3f24f7c1f500ee 0xab24f8c0f9002a) (w 0x19ba4f9c28503c2 0x20524fac4e50c66 0xac072481588e6 0x52c06d409d813a))) (q (q (w 0x1e6c192879c93ef 0x222a4fcc2fd0612 0xfc0fe49fb8cfa 0x27fe06a82aa93fb) (w 0x110a500c5590a85 0x1724500874f0dce 0x15f42f34a0389b6 0x246c4ff8066940b)) (q (w 0x76c0b549ff850e 0x28263948442940f 0x22505c24b042d 0x229a506c4350156) (w 0x31c3ba82ab063e 0x17245008a030e96 0x283e0b58366914f 0xc1c4b34a1185ea)))) (q (q (q (w 0x17240e987fc9427 0xb1a453c4db114e 0x2856317827d05fa 0x213250bc90d0ce5) (w 0x16544e5484d84fe 0x28661eb840c9397 0xe450dc1c703f9 0x287e06a8870943b)) (q (w 0x174619385d10cb1 0xaa43f381d31401 0x272c2f6831f0eb2 0x272e2e485950ab2) (w 0xcc40a588c9042d 0x2844134827300ce 0xaac15481db03b2 0xbd6141832f05ea))) (q (q (w 0xaa40fd803f1235 0x232604689f68663 0x27de1f280290775 0xab2508c055026d) (w 0xdfc1dd4a2183be 0x21c21c4a238072 0x185421c4a25882a 0x2362513c8b50176)) (q (w 0x6fc0fe48d9850a 0x28ae13580331453 0x26e2479c28511e5 0x160c30d4a2d8e7a) (w 0x7d400b81fa945f 0x76c1a082a89463 0x7d44f782789467 0x14143b5863c946b)))))))) (q (q (q (q (q (q (q (w 0xe2a3b5c15d0966 0x28de21b843507b2 0x145c26684bd0795 0x289e45a8387144e) (w 0x10543e886190531 0xfb433f876a9473 0xfb4432476b88e2 0x7ca432c68502ce)) (q (w 0xc4c2694a3b8032 0xf242be864b0c9a 0x19ac12885e1078e 0xaa251ec6290cde) (w 0x1b4a0a8c2ad02a2 0xfbc28146d38ab6 0x106406b845a947f 0x290e0a683449483))) (q (q (w 0x23ca522c4150871 0x156c2a248f3800e 0xdce04d8372948f 0x29262ae85c91355) (w 0x9cc525c03303f9 0x23fe18588fe949b 0x10d401180870011 0x14740044a4f8866)) (q (w 0x76c19d82a894a3 0x10c0fc433b8506 0x24cc0334a5393de 0x10c4294a559236) (w 0xe1c29e4a5780c6 0x5c0fa4a59838e 0x214c0ed826514ae 0x295e30b8a5490a7)))) (q (q (q (w 0x116a52dc4d50bd5 0x267252ec6190546 0x145c3ed499d8aca 0xe1c52fc53b1132) (w 0x2ec054800894c3 0xdec2b888ae8177 0x298e2b88534915f 0xcc2532c35f0c95)) (q (w 0xcc630b81df0ad6 0x246a461c5711185 0x299e46c81b513de 0x77c2b58331108d) (w 0x211e0d880088663 0x1152534ca3103ea 0x295a535c45b075a 0xcc42a8827304ca))) (q (q (w 0xcc62b581df072a 0x153c1c785c31379 0xaa406386170aa2 0x9cc0fd49bd855e) (w 0x26f452bc91b007e 0x15ac19887b108ce 0xa0c15449bd83be 0x1d2c3ba865694db)) (q (w 0x29be0df87068caf 0x1e6c536c32f14d9 0x27142be853c94e3 0x153c00489eb0bc6) (w 0x159453388e710a6 0xcc60ef85150662 0x15f40f980190a75 0x71c2f285df04ca))))) (q (q (q (q (w 0x8bc34d83688bbf 0x14ec2c0821b0b6e 0xcd412981f30032 0x1c1a00cc1c704ca) (w 0x177c00c421b84e6 0x36415480670c2e 0x71c10d891b055e 0x8f200cc8e70012)) (q (w 0x1f043c7822f8b6e 0xae416782dd05b2 0x1dec0f986f900de 0x68c385827303fe) (w 0x6d428c831f1236 0x195400c828511b2 0x663de82b70bd2 0xcc1cc8a410011))) (q (q (w 0x200c3ac4253807e 0x97a15bc58f1136 0xcac02f86e91282 0x1d643ba889b0be2) (w 0xfb42a187e70e96 0x7f42ab85710f4e 0x1354034827304a6 0x74c3de85c909ba)) (q (w 0x17a4198801903b2 0x136c3d880dd0caa 0xacc3ce86250f76 0x97e27d86790f2e) (w 0xe641d383ad0a71 0x186452e82a308aa 0x135412f8a550c2e 0x17a4198801903b6)))) (q (q (q (w 0x136c3d880dd0caa 0xacc3ce86250f76 0x97e27d86790f2e 0x11541cc84750f55) (w 0x2406b84191482 0x640ec825f038e 0x135426d87b10662 0x13ec2f4865501ba)) (q (w 0x1eec159879d0cf2 0x240212fc7970c4a 0x15741c787a708ea 0x35c3d585430a92) (w 0x27f2195c1c70012 0x185c469438f84e6 0xe3c4ff8a550012 0x15742a143ad8ae2))) (q (q (w 0x1b1419583ad0f4e 0x74c0ed81d90eee 0x1ef400c85c912c2 0x17a432a80dd0662) (w 0xacc3ce867909f6 0x97c3cb86250f76 0xcae0ef899c8033 0xe5c52485df8f7a)) (q (w 0xaa2374c7b10f4e 0x14f2383c8c31246 0x15c41bf8a231432 0x1c1c0ed89fe9007) (w 0x23cc00488539236 0x15c406e838f1006 0x248e1bd87aa9137 0x2415988530f39)))))) (q (q (q (q (q (w 0x1e224a0c1c7036a 0x12a40ae84390152 0xf9420a84fd0a06 0xfc1de83bb0912) (w 0x71c00489231282 0x1de43a0889b036a 0x1ef41cd85c912c2 0x119c3748571137a)) (q (w 0x37412f80190f62 0x1e7433c84fb0bd2 0x1e5c31287bb0566 0xdb417b869a8033) (w 0xfc1dd807d06ce 0x71c004885304e6 0xcbc44d8923036a 0x136c4de839b0ae2))) (q (q (w 0x17a432a87b10dd2 0x18943dd867909f6 0x643cd82b30f3a 0x172415b40a98f2e) (w 0x231c328425f87da 0xade17b862f058e 0xadc374c6210f81 0xeb42ab87a704be)) (q (w 0x35c00481c7149a 0xcec3de806703a6 0x236415482ab05ea 0xa0c05483311266) (w 0x1eec00c879b065e 0x1e5c159879d0c4a 0x662f4865501ba 0xbbc1b382690f1d)))) (q (q (q (w 0x1ca422240a9859e 0x2a4197879a84bf 0x282c16540a985ba 0x1c00183c9067a) (w 0x1eb208bc1170516 0x11ac3bf87b11312 0xade22e847108ca 0xbbe3d684110f61)) (q (w 0x1eba17ac3d30815 0x1b2a198c7a31492 0xe4423480e304be 0x12dc26083ca867b) (w 0xfb42ae83a4896f 0x1b2e2d3864c8983 0xa62165c2110595 0x1ebe05987a38386))) (q (q (w 0x24f2429c63713c9 0x16a42b0489b8b4e 0x1d8e20c87628ac3 0x2542463c67b12c5) (w 0x145447549238cfa 0x24f62b88a1c91d7 0x29ba4a0c5711445 0x18e408b495184d6)) (q (w 0x24c61a18930822f 0x2692461c8c3119d 0x144e148cf800e 0x262630a8a4e92c7) (w 0x922401c1c71005 0x19e445342498566 0xe862ae83a0914f 0x16f62de83c70b81))))) (q (q (q (q (w 0x229a2e0c4111029 0xec07b481588be 0x238c25d864a914f 0x26f630a8534934b) (w 0x24223b2c1150ec9 0xa26144851d0362 0xaa40d1824b0689 0x1b24066424b82a2)) (q (w 0x168432642c98592 0x1a962c086a48d93 0x242631c8115058d 0x18224e1c0570479) (w 0x174c30449c584a2 0x23ec2b689bc93cb 0xf5c30248fb8872 0x238c32749bd8c16))) (q (q (w 0x1cbc4464a0b8992 0x45617f81150c72 0xc542db862d0ca1 0x1ed434687be8e5f) (w 0xf7c327488d8f86 0x56c44a4a198c9a 0x18dc38c4a1d8132 0x45402c80550796)) (q (w 0x16e438b4115800a 0x18bc40b47178372 0x242e3b4890a9447 0x37a0f0c1e10551) (w 0xb0c48547e18fc2 0x45617f820d022a 0x8360a8833b00cd 0xb0e3db83310f65)))) (q (q (q (w 0xa72198c0bd1425 0x6fc4e1429d837a 0x941d9838a8f67 0x14c621c84350a62) (w 0x25a23dbc2fd052d 0x33c156490b85c6 0x270e20a800892d3 0x259a415c82b0e15)) (q (w 0xb843e240af815e 0x284e14188dc8f8b 0x1942057c313015d 0x9ec4764a4f8602) (w 0x1e24511879a94cf 0xb9417182d10f82 0x125c4c44a6f859e 0x11d443187f7128e))) (q (q (w 0x218e28e8615072a 0x140a539c2830559 0x1f021e7c501079e 0x29d63d68789099e) (w 0x10d453bc023130d 0x186c53dc43314f3 0x1fdc4a3849f092e 0x1eb43d3839510c6)) (q (w 0x218e3de87b105de 0x1e6c3c7862f12c9 0x251e16782d105c2 0xee253ec37f0011) (w 0xfdc1db4a7f8046 0x18ac365437986f2 0x194c26384b90796 0xfde20b8764876f))))))) (q (q (q (q (q (q (w 0xaaa540c4750f8d 0x1fc0fd436386c6 0x230c5294a8380f2 0x263a542c51513d6) (w 0x263e219843510de 0x2a1e21980230869 0x243e071890f1371 0x14741e583790011)) (q (w 0xe5445985510a36 0x77c2b58479130a 0x26162b28a8486f3 0x14541c088530c35) (w 0xb74538879c90a7 0x27ac46542dd85ca 0x2a164a8800894e3 0x16e40e683850a79))) (q (q (w 0x2a260a78454870b 0x1314540c4111501 0x162e2c581a29517 0x109e30a84270a75) (w 0x26de0b389b706a9 0x2a360b3868506b5 0x1a144744a8f84ba 0x205e471881691d3)) (q (w 0x19a454c8a910b5 0x19b427985d78bae 0x1f1a548c9170cde 0x22744a984130976) (w 0x251a2b1c5630a2a 0x251e31d82e314ea 0x186a549c68712e5 0x10ea54ac6350506)))) (q (q (q (w 0x11cc2294a9786fa 0x2a663d882ef09d2 0x30254dc0870181 0x193c2868087025a) (w 0x130c2e08455150e 0x18a4274841108e6 0xa0c443412d8d12 0x27462ea89d0910f)) (q (w 0x193c50c84bb0795 0x2a762e983ca9433 0x14f254fc4cb0976 0x186a1c0c3810b72) (w 0x16d443445b98a32 0x186c53c89b49543 0x29e6261841108e6 0x26d2550c4c71541))) (q (q (w 0x186a551c473116e 0x159428a88b5130e 0x23d647a89b8954b 0x2a9e31886330795) (w 0x2aa631885d30ce5 0x2aae19f82830561 0x8d2556c6870c9d 0x10e211ac2bd03fe)) (q (w 0x1d7a15ec435074e 0x28c44c34aaf8c62 0x281c3c44ab183be 0x2a617880a905ba) (w 0x14ea16ec5ab0795 0xb6c3c342f18b4a 0x18a445447878f32 0xb443c247998d16))))) (q (q (q (q (w 0x15523c2c78705c6 0xf2a3c3c5d90a36 0x1a043df48a98bb2 0x15a42ea8552940f) (w 0x1554451854e9567 0x18a4344866a8a9f 0x1bb637689168aab 0x261255ac9f50795)) (q (w 0xaa414388d90e0e 0x1a84004470783be 0x1e643e04ab7930e 0x7ca054c2cf0152) (w 0x27c407d88570042 0x15944614ab9806a 0x271c42b80f69187 0x77c15782ad1562))) (q (q (w 0x11ec3da4abb806a 0xf40ba80fe957b 0xc601880fe807b 0x1ea63d484650f3d) (w 0x1ea422f846b0f41 0x1ea63af88b68f43 0x9a0c5c0630315 0x21ea55fc1c7009e)) (q (w 0x245c48f487b83b2 0x19c48b89329583 0x158e24185629587 0x14ea562c633116d) (w 0x208c1e54ac78b6e 0x2b260df80089047 0x2544135888f0011 0x17762ee854e911f)))) (q (q (q (w 0xabc565cab9130d 0x99c3e74acd855a 0x2b460bf87b4959f 0x2b4e05680a10011) (w 0x193256ac17501ee 0x5d40334ad78602 0x21e60e0887895b3 0x2b6e31984ef0cd5)) (q (w 0x23ba56ec0730265 0x5bc03348ef840a 0x77c1574adf82fa 0x2b8e01d891a95c3) (w 0x7361c381cd0a75 0x22572c6351329 0x19ca0f0c98703c2 0x261a573c63309de))) (q (q (w 0x27740fd4037806e 0x18c43ab4ae983be 0x2bae0ef89dc8eaf 0x19a576c0d110e1) (w 0xe1c4564aef918a 0x2aec4c382ac915b 0xf941d24abb83be 0x2bc60118538874b)) (q (w 0x185c0ef88c3130d 0x5c01283ba9187 0x2bce31589b2802f 0x213414b89830529) (w 0x14740d9824a95eb 0x24a57bc1df04f6 0xa1c20c80d71512 0x24c0a78a409513)))))) (q (q (q (q (q (w 0x2bee20c80d715f3 0x13e44f384130ec9 0x18bc34e88970ca2 0x13e626782831446) (w 0x25ac3b7c76f1245 0x288e31187ba92d7 0x2bf6391873d11d1 0x267457fc6250f75)) (q (w 0x1eac23b8483072e 0x224cec1df0f2e 0x2c0e0518b018166 0x3ac582c7d10531) (w 0x77c4c58b07819e 0x23aa4cec99d04f6 0x15842d48389004a 0xc044b243d987b2))) (q (q (w 0x5860b08a3e9613 0x2a1240bc315102d 0x29cc144820d019e 0xb843c287810506) (w 0x153a144c1df05c6 0x9ec5824a3f84a2 0x2a160ef898b019e 0x1e423c0c2e30f01)) (q (w 0x16dc4bc47858f0a 0x193c2d4869c8f23 0x13e42434b0b8ca2 0x18bc56b4b0d8606) (w 0x2c3e01a800895af 0xab4588c1d90011 0x107c3d54b13930e 0x21fe43f82ae962b)))) (q (q (q (w 0x2b6257dc28715f5 0x5d407b4ad982d2 0x1b643a24b178076 0x27ec18f82aa9633) (w 0x136c1c889430506 0xe444a189229637 0x2c6c3cd4b1d89b6 0x20d43d3845d163a)) (q (w 0x11dc3d8899d0f7a 0x173c2e64b1f8f5a 0xf3c414865b0ba2 0x19f40b189e102c2) (w 0x1cac3ba87290e72 0x17361c884db088e 0x17343c48b0d0dd1 0x1cac3ba89230f36))) (q (q (w 0x136c58f80c7088e 0x11dc3d387b10722 0x1e5c3de87ad106a 0x17464ce845d162a) (w 0x2c5c07b816900cd 0x1e720b4c035015a 0x213458145d18ba2 0x18743e04b0d92ce)) (q (w 0x7143dd80af163f 0x2c8605b827b0532 0x2bc591c61f0f81 0x213c59087ac964b) (w 0x2bec582484f84f6 0x2bee13d885f1606 0x27ec582c9f90f81 0x1cac39c87750fe2))))) (q (q (q (q (w 0x2dc22082970e52 0x1ec424384db0722 0x213c3c4816315f6 0x9ec22e83990f4e) (w 0xa623f8c7bd0cfa 0x15c40e2887b1606 0x20d402086230f76 0x174413d899d0fe2)) (q (w 0x1e742e8827b160e 0x200c133893c8ba3 0x1ed23f8c37f157e 0x76c0f945d18ba2) (w 0xb0e16187b89007 0x51e0a3818b0689 0x62e0d8876903e5 0x13e22e8c5d10f85))) (q (q (w 0x1d442a44f98606 0x1ee606980fb01f2 0x2012427c2fd0529 0x10445398009033e) (w 0x1e120cfc28301a6 0xdc1cc478585aa 0x34c48087b901f6 0xf3c26b86ba806f)) (q (w 0x29ce2e1865c933b 0x2c0a55fc4a30839 0x9ec06987b913e6 0xaac18f888a93e7) (w 0x1ca44048443018e 0x12bc22f85010e72 0x1eb4592878902c6 0x1ec426d827b0cfa)))) (q (q (q (w 0x34c480488b93e6 0x27ce20183be9203 0x1b4c23283911375 0x163257dc1d31377) (w 0x33c0044b078a2e 0x7f407e81c71643 0x99c01d8175103e 0xcec317889700ce)) (q (w 0x1e9a40fc56f0506 0x1ec43de87bf1492 0xe64480856f164b 0xc0c40f4b278ba2) (w 0x1e9c58e879a903f 0x1ef43d887a11653 0x10544f488749657 0x133c5138435110a))) (q (q (w 0x240440f8b2b0162 0x24045938b250732 0x207e3dd85d10732 0x3ea4f4cad3006d) (w 0x1fc2569c0cf0142 0x27a4056839b13a6 0x2b4c2b8887b0012 0x174440f87bb0082)) (q (w 0x17340638b1a8fe3 0x1ef43d38789056e 0xadc58e45cd8732 0x17343de87a70f36) (w 0xe6448087b10732 0x22c30d45cd8ba2 0x7f41e080c50a56 0x215442b807d127a))))))))) (q (q (q (q (q (q (q (q (w 0x3f4141862f1426 0x3162b8804101a6 0x76c22a88c11279 0xaac1578619130e) (w 0x207e02080d301fa 0x31449e883b033d 0x3f440f814710ae 0xdc3dd804101a6)) (q (w 0x1f442a40c58ba2 0x244c380cf01fa 0x21ec1df83bd06fe 0x1eec0a3c0410ae2) (w 0x1fc42e680c50736 0x188c3d640c58ba2 0x17363128796833f 0x148c3c940c5818a))) (q (q (w 0x207e05a80088fe3 0x27a642f80fb1076 0x23e24f9c57313e5 0x21ec53e48f98162) (w 0x1eec2b883bd14fb 0x217c55c800895a7 0x77c06988e715c2 0x153c0568a509573)) (q (w 0xec0ba85c301fe 0x1e6c141820d0ffa 0x110c39587751246 0x136c0ef867d08be) (w 0x153c4df82a8815b 0x23e427c88850c32 0x2b43d68a750162 0x1ec406380cf01a2)))) (q (q (q (w 0x77c31d8121159a 0x2b62e880c51572 0x2c62b289eb10d9 0x1e9a0bac4db1411) (w 0x7ec3df856b1372 0x28fa221c1df159e 0xec0748067110a 0xc7c1ab82550886)) (q (w 0x12a40ef8acd01a2 0x186454344438a02 0x12a422182a903c2 0x5d437d87390a02) (w 0x2b3406780c70cfa 0x5d63d884db03be 0x11943d3856315fd 0xa240b187ab02ea))) (q (q (w 0x2ae43cb87b10f12 0x1e7405685d1018a 0x3163748796815b 0x7ca056c7b5015a) (w 0x3ec13380c715f6 0x5d605981c313a6 0xa260e987d103e5 0x99c06380cf1376)) (q (w 0xa22221c9d301f6 0x31c06889bb04ce 0x5d422180a31626 0x1eec3d884db0f4e) (w 0x27520bac7bd0ade 0x99c13b80d110aa 0x28c06780fa8513 0xa243e881fc8887))))) (q (q (q (q (w 0x110c13d817508bf 0x92c15f81a282eb 0x11960ec88d90a32 0xa6414a80b30012) (w 0x1efa27cc27b038a 0x20543d245639492 0x1ec43de85630f3e 0x9ec0ba84f90586)) (q (w 0xe6448080ad0886 0x22220bac7b50ba2 0x7142b782990166 0xdc42f8b008587) (w 0x70c0fe403781a6 0x9ec2b982891092 0x20543df4289828e 0x1ef43dd87ad04f6))) (q (q (w 0x51c14487b50f62 0x2b422180370736 0x212201bc1750ba2 0x51e22183bd14fa) (w 0x2dc14c87af133d 0x9ec221888b02eb 0x110c0ba80370f6a 0xde056827b0ba2)) (q (w 0x2ca400481d90419 0x9ec3d087b10f7a 0x1ed4020803b006a 0x1041cc8901015a) (w 0x3e2144c5d1006e 0xa2405180cf10aa 0xec056827b0ba2 0x270c51b4289806e)))) (q (q (q (w 0x2dc14c81b3038a 0x2205bc041006a 0x262c10680cf15ee 0xec05b828903be) (w 0x9ec2e88037006a 0x5d201bc79d015a 0x2b613d80b70886 0x10da05bc0370f85)) (q (w 0x2be20baca37004a 0x288c3d6420d8832 0xef613e88048513 0xe2a27cc27d0f6d) (w 0x22dc21c401f803e 0x2c2c4ad86110c5a 0x2cc43b80088ac7 0x1ae03585048ba3))) (q (q (w 0xf2a02bc0570475 0x44614581110596 0x23a211dc7fb0cb9 0x171c32c42cb88d6) (w 0x19761bf853c88d7 0xd52395c67d12d5 0xd523cfc16305d6 0xd5a3d2c16305ce)) (q (w 0x97447487b79026 0x165c1f6889e8ff7 0x53c16647fd8abe 0xb3620989b0829f) (w 0xa62178c51705e1 0x1c2a424c2810146 0x1bdc15c48899012 0x13442dd86508def)))))) (q (q (q (q (q (w 0x227e26e85c69117 0x1412235c67d08d5 0x8da1f5c4ad07d6 0x1582108c5a70422) (w 0x10821ecc97307b2 0x227c32d44ad95fa 0x16d432845618cb2 0x23e605b877e913f)) (q (w 0x290422a83a70731 0x185401180c3010e 0x23ac2b788750a7a 0x12fc1fb43a78b52) (w 0x1b8c13d8af487ef 0x25ae0e282889203 0x267e3d5827b052a 0x1e3c4d8c27b10d5))) (q (q (w 0xd6c41c8122937f 0x22457a483985ce 0x3924e1c27b09f2 0x1c0c367874100d6) (w 0x11c2b0406b8dfe 0x1b5c3a0812507d6 0x1bec37e87031012 0x12bc33e825d06ae)) (q (w 0xfae16a846d02ce 0x239c049824f1485 0x1f4455b80d70832 0x9ec14c81c30366) (w 0x54413381f2849f 0xa4c1d382888ac3 0xfac3d887bf049e 0x209c26a84d909b6)))) (q (q (q (w 0x12bc4fc879b0f1e 0x19f405b87890136 0xc4c47c816708da 0x1eac4cf82fd0622) (w 0x134444f43a78f6a 0x13462b485e687d7 0x1b3244fc115014d 0xe9c59148f98dae)) (q (w 0x106406b8454874f 0x16b62d6860c933f 0x19541a3841f074d 0x28fe2b487bc874f) (w 0x227e3c7889f0f11 0x1e6c427c27d109d 0x33c1554a438f82 0x54011899294a3))) (q (q (w 0xec0bf80fe9327 0x26842a3417f923e 0x26862308391088a 0x24961e486371249) (w 0x22528c28314a1 0x19c043840114fe 0x1044ea80ff01fa 0xaaa53ec7f3090a)) (q (w 0x268253fc28301d6 0x1f9255cc5c90aba 0x2ae43df86930b52 0x291c3dd81c70fcb) (w 0x111448f872d0d8a 0x2401a80f7018e 0x7640e9828314a2 0xe4423081db0fe6))))) (q (q (q (q (w 0x1f92362c1df0f7a 0x1eec155891f018e 0x2c8407e47e58c46 0x29fc3f281e70042) (w 0x1f043de87a70d8a 0x76c1cd87f314fa 0xe9c0e981d903be 0x1e6c1418a130f62)) (q (w 0x1dfc154831f064a 0xc943cd831f0506 0x94430546c58c3e 0xaa40a8826700ce) (w 0x16a446a887484a3 0x284e30e87ba8fcb 0x1efc58185190585 0x117a161c1c50532))) (q (q (w 0x121402085730886 0x117e13d87a70f7e 0x1f3618888770f99 0x34c3dc885f1605) (w 0xf0a23dc27b08f6 0x137c4af85910b36 0x288c161855d04ba 0x1e3c23d87b108c2)) (q (w 0x1f0415a886b0de6 0x1dfc36283a7083e 0xe7430f827b051a 0xf0e12d8356856b) (w 0x2b4c2ab859712bd 0x9741cd8443028e 0x117c23d80410f5e 0x1e9c3e684850f1e)))) (q (q (q (w 0x51e29f827b0f82 0x57e173815f0785 0x107c30f82b5028d 0x51e3bf86c5074e) (w 0x2c0a125c84f0495 0x1f04542884f15ee 0xab406787d10c3e 0x195413d87bd03be)) (q (w 0x6dc00442b5868e 0x9ec12541b78392 0x1dfc0a382b48393 0x16a446a8534828f) (w 0x2c52125c6930ade 0xec07f4147828e 0x118634987e48787 0x4fc1f883e90b8d))) (q (q (w 0x278c32d85f3020e 0x1c0437a88090db6 0x26a21f4c95d0df6 0x131c25c83cb13ce) (w 0x127408e418f831e 0xe74161828888f7 0x1dfc13d841f08be 0x51c1d3867b162a)) (q (w 0xb0e263864a828f 0x118222fc9e70796 0x271c5294485838a 0x171e46c8ab689bf) (w 0x15cc13389fd00cd 0x35408580928de7 0x1bcc0ed81f48217 0x7ca3d7c57304ce))))))) (q (q (q (q (q (q (w 0x30c12287cd802a 0x2bd44278313068a 0xab40a880870fa2 0x20aa122c27b0552) (w 0x1f9633d832505aa 0x56c3f2896b1485 0x77c05387bd0f12 0x1e3c12e863b03b2)) (q (w 0x91415987971362 0x37432a841f068e 0x288a415c2b30f2e 0x20ac14c886b838a) (w 0x20ae159879704f6 0x20ac3df84850511 0x1e5c59183a7083e 0xa620a3c1470566))) (q (q (w 0x11e41cd482b92d6 0x15cc01c89930776 0x160c301447987fe 0x190432483cb0c36) (w 0x5544b784c70972 0x21c04582ab10aa 0x22e03083ff0d26 0x179a23cc02308f1)) (q (w 0x179e305860d0b42 0x30a1c6c86f0719 0xa4c3d784790116 0x107c2b9827b01ba) (w 0x22e349818f0626 0x11e60ed81e50bcd 0x11e4128c90704a1 0x9ec32a808b0532)))) (q (q (q (w 0x22e34983ff0ae6 0x22e04581df04a1 0x44608886370795 0x1482128c5c90741) (w 0x19ec3e243a18afe 0x1e3c44f829c8c83 0x38a14ec78905f6 0x19a3e2c15b0136)) (q (w 0xbf43d5485581b2 0x2c343d54877883e 0x7ca43bc41f10ee 0x21dc3bf489f8076) (w 0x145443c48779646 0x259c42085d08a2b 0x7e1ee801e8ba3 0x1c5a1eec6891541))) (q (q (w 0x5f445347178a32 0x12fe25f872e9083 0x442397c6291559 0x4843c2411185fe) (w 0x1e1601f89f285ff 0x225a1f9c48307e5 0xc0410848978506 0x222e18a888a8423)) (q (w 0x1caa085c2870215 0x1a0c3cf472b864a 0x63e349818e8d07 0x2aea3cfc2e31439) (w 0xbf44e148a78aca 0x1ae0b2806a92bb 0x11920b2c6771395 0x1a143fd4465850a))))) (q (q (q (q (w 0x11e60ef84788ff7 0xbfa0dcc1b90f21 0xacc3cf42ff868e 0x11960da84648f23) (w 0xbfa23cc1e908f1 0x484167878d0ba2 0x1e3c4d88b1485ff 0x1b141a985d184ba)) (q (w 0x1dfc43b82ff028e 0x2c5217fc67b1646 0x20243cd88c7056a 0x1dfc43b82ff0df6) (w 0x17b42c78650856b 0x159428a42ff8b92 0x1e24057879686a7 0x1dfc15a86271646))) (q (q (w 0xd5c40982ca815f 0xad616a84af02c6 0xf2a28ac1df1315 0x132448483eb12b6) (w 0x24455f43eb8c5e 0x17b64ae8a148123 0xc7c19286c58f36 0x1c2c46887bc8f1b)) (q (w 0xb9c1ac86fb1012 0x9ec33d815b0136 0x1e344d8878f04ba 0x1e7e05784631646) (w 0x1b8e18986e315e9 0x93a409c70b0f79 0x204c0ef824509f2 0xd643d886fb1012)))) (q (q (q (w 0x107c1a381470f3e 0x97406e867b0caa 0x56c3c689b10f1e 0x2c8c13d86e30f12) (w 0x1ad401740af815e 0x68429042458e66 0x260a399c5890d6b 0xa5414b884d01ae)) (q (w 0xacc3cb479f8556 0x21de0578b14909b 0x288a468c1df0561 0x21dc3df83a7090a) (w 0xda4aec7971646 0x1dfc3d680ad0902 0xa344ae8655068e 0xc440db829a806f))) (q (q (w 0x279c3b887d2836f 0xa3616684c30d26 0x10ca018c0b50061 0x184431b8639116e) (w 0x18e601b87aa8537 0x223b8c61f0f59 0x214c1cc495d804a 0x5fe240817e90a7)) (q (w 0x3124afc0b50875 0x77c566496b806e 0x262e4eb80d30732 0x263c3e9841313cd) (w 0x257a4c7c4c30d26 0x1a4c4b9495f870e 0x26a605a8a969327 0x1eec4e1c0370b99)))))) (q (q (q (q (q (w 0x75c32b8546938f 0x142c35584d50dc2 0x7cc033807f00d2 0x34407480e70426) (w 0xc9c0bf82a70f36 0x130c240831f064a 0x18e432a8347016e 0x19ec0ec81910efe)) (q (w 0x8ec22440e98b92 0xa9c28580c709aa 0xbfc2f882bf07ca 0x84c3c787f304ba) (w 0x1d642e4862f0ece 0x14640d180e91112 0xe442ae898703b2 0x1ec41cb832b0f7a))) (q (q (w 0x1efc33d87a71316 0x257c00481b508c2 0x18e426184810fea 0xd1c3bf80b7138e) (w 0x231a0bfc96b0caa 0x3a40bf879b0dee 0x68c3df81ff0aba 0x6d428c839108c2)) (q (w 0x261c00487bd03b2 0x271c4a3895f0656 0x1e9c4c587b1072e 0x130c24087f5083e) (w 0x19541a380b712d6 0x1dfc31c80370f2e 0x1eec2b8887a806f 0x26a402080091386)))) (q (q (q (w 0x130c24087f5006e 0x19541a380b712d6 0x2c2201bc77f0c72 0x18bc52740b78c5e) (w 0x5fe052881e81d3 0x28320c8c6210f2d 0x20f41aa4213950e 0x8ee159815b0132)) (q (w 0xc9c15987dd0679 0x22cc3af8aa2857f 0x27ba14dc29b0822 0x15a406b88550fa2) (w 0x1eea17fca2103be 0x23cc0044327963e 0x2bd2224c0bf0156 0x2fc14c450b8ff2))) (q (q (w 0x1e5c3d681c30a8f 0xdc15981470b8e 0x26d4429829a8c43 0x1d7a14dc4730822) (w 0x104414d84b70c6e 0x18de06382aa8537 0x151e0e285470b8d 0x119430f89a70f59)) (q (w 0xa6432a8347052a 0x1f04193827b038a 0x1e4231cc7c10322 0x248a32bc25d035a) (w 0x25dc22a46ab9392 0x20244fd46e19012 0x142c3d646f78df6 0xbf40c787bf015e))))) (q (q (q (q (w 0xd5a3b3c63904fa 0x9742cb815b07d2 0xc44189878f0f12 0x19ec31c8037059e) (w 0xc943d387bb0abe 0x142e13d850a87d3 0x1d9c3cd87bf07d2 0x27141a247f38512)) (q (w 0x11e4154815104ce 0x70c1c585af07f2 0x112451c82990872 0x1fcc34984c304f6) (w 0x19541a387670512 0x112631c803701ba 0x111c2e780cb1339 0x11a42ad83911356))) (q (q (w 0x26242a840cb89b6 0x15a451081df15ee 0x9ec12b80cb0f7a 0x1b9c3a0815f06ae) (w 0x1de43df84a90e0a 0x248c1f488270ef6 0xc4c3cd878f0f12 0xb3c58282fd0622)) (q (w 0x19f426d87ad0a16 0x1ed424683a702ce 0x18ec06e83470892 0x11a41cb86550c72) (w 0x1eec3d380370f62 0x26da065c7bb0b9a 0x17a41f6869d14de 0x57e3da82b3068e)))) (q (q (q (w 0x142a1f4caff0f2d 0x51c3cb87ad05fa 0x111e31c80370566 0x254c08b81cf109d) (w 0x1eb426180b70ca2 0xbf40c787bf015e 0x45e31c862f0196 0xb41f880470d71)) (q (w 0x9240d38703057e 0x11a412e879106b6 0xe221f8c09902b6 0x1a4c43781c70fa6) (w 0x1efc12585a908c2 0x1e9c19587bd07e2 0x18bc06583970f62 0xc043c782cf088e))) (q (q (w 0xdc31c83030f12 0x1eaa224c1170f2e 0x19ec3df85a90fa6 0x18bc06584490cea) (w 0x204a224c1170c72 0x118423cc7bf0656 0x8ec37d81a51012 0x32c1cb863913da)) (q (w 0x11863cb803702b6 0x1efc2d487d30f29 0x112423086750cf6 0x32c16783030f12) (w 0x45c3cb86390c5e 0x24e41f887bc8893 0xc7c14183eb0f12 0x111c3d887a7006e)))))))) (q (q (q (q (q (q (q (w 0x45c3cb89470cf6 0x254c20980b70f1e 0x1eb431784c30ca2 0x11240c787bf10ee) (w 0x25da1f5c6390196 0x1e2437d87651012 0x104c1f584610c82 0x2dc328878f12a6)) (q (w 0x19ec3d689470986 0x11240c787bf10ee 0x18bc06581170f2e 0x110208bc4470c72) (w 0xfae26d86eb0e52 0x11c0b0806d0e7d 0x59c016825b07de 0x6ac0d382be80db))) (q (q (w 0x2640b383eb0522 0x19f426d806d0722 0x1bdc485406d88d2 0x1e2419587bd00da) (w 0xc0418187970f1e 0xe5c31c82cf05fa 0x111c06587a70f62 0x45c3da867d006e)) (q (w 0x264285879680db 0x1e3c08082e70246 0xc7c141892b058e 0x19f428087450db2) (w 0x58601b816709b6 0x9543c781cb0421 0x242c1ac87a50f2e 0x14043a2870502c2)))) (q (q (q (w 0x2c2c25487db14ea 0x19f426d87ad00da 0x45c3da83a702ce 0x18ec1a3862f088e) (w 0x1ec423486550c72 0x1b606587a7006e 0x21d43df825d0fc9 0x2ac0ad80090a32)) (q (w 0x1ef43c78789017e 0x9ec4d886e30532 0x1e5c3d681c50656 0xe5c01b82b3028e) (w 0x1b43cd86390196 0x20242428478822f 0x32c1cb83550df6 0x45c036879b064a))) (q (q (w 0xc4c3c4815b059e 0x1efa0b0c0370c72 0x58433d8211890a 0x1eb20b0c6390196) (w 0x63c3df80af0a16 0x58631c8161015f 0x29d418980bd0ac5 0xe9c39587ad0f12)) (q (w 0x18ec1a381610f6a 0x32c32a87b10c72 0x58608b806d0f36 0x24fc2ef42bf8f56) (w 0x45c065839704ba 0x1e6c0b0879705a2 0x22e4125435980da 0xafc1ac87bf1326))))) (q (q (q (q (w 0xc5c26480cb0c72 0x1b431c8347043e 0xb43ee424b82c2 0x394071823f0326) (w 0x1b3c15c8659013a 0x1bec37f86f51012 0xc94234823b11ca 0xfae04c815b05a2)) (q (w 0xfe429d823107c5 0x18ac31683cb116e 0x1efc15f84c30fa6 0xfac33a867b11aa) (w 0x1e3c2db83150f12 0x1ec43d380370496 0x1b43cd86390196 0x92e0b08797022e))) (q (q (w 0xf8a15fc3250d55 0x22dc45d80590a0e 0x12fc4ad89650796 0x130c3c485b7076e) (w 0xd643d683eb0f1e 0x63c3df88770cf6 0xb4415f87b50496 0x1e6c08b81610f2e)) (q (w 0xdc3d880cb00da 0x15d202cc7a70c72 0x72426f860f131e 0xa4c10981d915ee) (w 0xbbc12784c308e6 0x19541a381470f5a 0x16421e803701ba 0x1ef2036c63905fa)))) (q (q (q (w 0x19541a3870b15ee 0xdc47286fb1012 0x1e2417e879b13f2 0x1822065c6390626) (w 0x142403d84d514e6 0x1efc349898d10e6 0x10cc1e983db0196 0x104423989910426)) (q (w 0x1bec40482890986 0x3741a3806d11ca 0x1e6c4fc8059006e 0x18e4189878905fa) (w 0x18e443b821080db 0x146453c40cb80da 0x130c23982131176 0x1b406587ad05de))) (q (q (w 0x1b631c8059087a 0x9dc0fe84d10c11 0xf6c47e887300c6 0x263414983c707f2) (w 0x11cc2e089910866 0xd1c14484c30822 0xc4c02c80dd0caa 0x1efc33a80370c72)) (q (w 0x1efc242806d0cf6 0x2bc31c806d0cf6 0x10c2b0406d8c72 0x137c1a2857500c6) (w 0x217c0ec8af701b2 0x2fc05582930012 0xd1c13d8621049e 0x16401b80dd0caa)))))) (q (q (q (q (q (w 0x2be144863905fa 0x38c00480c710bd 0x93c04a80bf0156 0x2bc3d286ff0d9e) (w 0x16432a83470512 0x1ed4238867d02ce 0x27e401b87a700da 0x1e24188878f05fa)) (q (w 0x1eb2057c6390626 0x269a036c06d074e 0x32e1a3824f08ca 0x45e16482010571) (w 0xbf405780cb00d9 0x2be31c80590caa 0x32e28581470f59 0x1b6057850b00d9))) (q (q (w 0x1b41f440af8f56 0x304145829a828f 0x130c23985c1150e 0x2bc208806d01ba) (w 0xdc31c830300b2 0x9741284161828e 0x726238867d151e 0xac422d819d029d)) (q (w 0x2964004414f8506 0x15bc2d4814f01ae 0xe6428c81c90f7e 0x2a94402875f0f7a) (w 0x1e9c32a831f0506 0x2bc20882cf0566 0xc043c7862f00b2 0xc0c3c4809902b6)))) (q (q (q (w 0x1b43cb80370c72 0x53e0b087b5028e 0x57c3e484dd08d5 0x1bec40480af0caa) (w 0x19f4381874113c2 0x1bfc36780e5005a 0x11c4167814f12ea 0x26415981610f6a)) (q (w 0x1e240ad806d0f2e 0x1e9c01b86390606 0x2044217820c82bf 0x14641c383990012) (w 0x21d429e88eb0c2e 0x57c3df856f0b52 0x69436780e3018e 0x53c4ba823b0dfe))) (q (q (w 0x5843da867d08e2 0x1e240ad8099028e 0x1643d386550606 0xdc03687970566) (w 0x53e31c80af059e 0x24fc0afcaa50f79 0x1b43cb82b304ba 0x1e6c20882cf006e)) (q (w 0x22ec4c987bf029e 0x2bc261805908e6 0x1bea0b0c639028e 0x3044ab80870dc2) (w 0x5843c783150f12 0x22ec4c987bf0cf6 0x11cc2e08a87028e 0x1e5c15980dd0986))))) (q (q (q (q (w 0x104431c803700da 0x1e6c1928059015e 0x2140714161829e 0x4840844097812e) (w 0x72610f8203062e 0xc540c9823b0f11 0x25c0e4878f0002 0x2742bc823f09b2)) (q (w 0xae419686590cb6 0x1bd440486cf0576 0x11c44ba86fb0dfe 0x5843da81670cfa) (w 0xb3c0a7879b064a 0xacc3d38639068e 0x601b806d0f2e 0x3020a7c18f0f7d))) (q (q (w 0x254c271876307ee 0x10cc54383db1322 0x130c23985c10ca2 0x2a22060c62f0822) (w 0x14d4004842d0862 0x21d42b781c7036a 0x254c28b864d0d3a 0x51c58584bb0fb6)) (q (w 0x3043178655068e 0x1640368001015e 0x30601b80dd0c72 0x1eec49f88bb02bd) (w 0xdc159862504ba 0x3043cd82d10822 0x11cc261806d0f2e 0x40c787bf00b2)))) (q (q (q (w 0x25920b0c639015e 0x5843c781471176 0x402c84c308e6 0x1c5202cc639015e) (w 0x42608486a70962 0x189404a85630f75 0x12a408481930522 0x8fc26c83e70a0a)) (q (w 0x196c04e80970af2 0xaec15c832d0cb2 0x20240bd86cf0e82 0x1bf437f87030dea) (w 0x19f423889750df6 0xb4402c87b502ce 0x2bc060879b064a 0x1b43cb82b30002))) (q (q (w 0x19541a386390f4e 0xafc3cd4001806e 0x185428e821280b3 0x27644b80da80db) (w 0x10cc057c3770795 0x2a3442282268183 0x51e59187ac8213 0x7d405f80ab1621)) (q (w 0x269a0b0c27b0532 0x71429c880f0a32 0x1f1a0e4c37b0ae2 0x11fc30a8517096e) (w 0x10e428c80ba841b 0x8461bd881910c2 0x6d405d8a450011 0xdec2b88a270422))))))) (q (q (q (q (q (q (w 0x89e51087bc8423 0x22a11fc78d0c71 0x18e401b827b0ae6 0x21dc3df800107fe) (w 0x1eb443b87bf0d26 0xe9c3d68b150c72 0x9744df408b8f5a 0x77c1bc854e8497)) (q (w 0x19643de85c300da 0x1e6c37d87e51012 0x142c16782fd06ae 0xdc0ad823f0496) (w 0x22c23f86390986 0x20211fc67b0002 0x8fc2e64251807e 0xa4c3d7423f8f76))) (q (q (w 0x14240a485cd0002 0x1a4c1ff818f1062 0x11fc11f87bf051a 0x18e404580010986) (w 0x1dbc3cd418f8f76 0x18e44fc82fd06ae 0xb9c285823f8cfa 0x18e4125803702b6)) (q (w 0x22c00084750f62 0x1e6c2d38ad68517 0x32c329872b0fb6 0x1ec4145878f0622) (w 0x18e4045800108ea 0x1e6c3f288628197 0x41ce82fd047e 0xdc0ad808b083e)))) (q (q (q (w 0x1a7406586390496 0x1ed43df8655068e 0x22c173850b0197 0x1f6c44186ca8517) (w 0x1e3c18886530996 0x19541a3869d0516 0x1af2145c6390116 0x1ef42c982050b9e)) (q (w 0xed438e87cf0e22 0x1054281843907ea 0x12a425884ab0e82 0x1de43bb87d10526) (w 0x96c4918161104e 0x8fc2b9879b04aa 0xe7428589f905fa 0x19f401b815b0c72))) (q (q (w 0x136c22e82e70bd2 0x22c00084750f62 0x1ebc0ec81508537 0x2fc05582930012) (w 0x84a127c27b049e 0x5840d987d1082a 0x8fc41382550952 0x93c3d8846709b6)) (q (w 0x142c4fc82fd0ae6 0x401b8655068e 0x58633e86390116 0x84c1bb88831045) (w 0x119c3ff423f936a 0xb9c14d8160849f 0xa2c3da803702b6 0xfd20b0c639137e))))) (q (q (q (q (w 0x119c26d8503079e 0x5842e6428b8e36 0x142a0b0c7bb031e 0x5843c4818f8626) (w 0x1eec2e686390116 0x104c4a98a6282c3 0x130c23f820d0f8e 0x1f6c47d420d86f6)) (q (w 0x14f444e82930a2e 0x1e2406585a90ada 0x8341bd82cf0626 0x431c808b02c2) (w 0x162065c03701ba 0x2a0458587b10c5e 0x58410687b50caa 0xdc00086390116))) (q (q (w 0x32c2854059868e 0xe6c4fb40cb8116 0x1d0445e80e50a06 0x1bfc38181a50d9e) (w 0xdec12e8a8f0f22 0xa6e04c82e102ce 0xca402f87410515 0x8ec12d82570dde)) (q (w 0x14f40d287910522 0x15c414d87bf0b52 0x1e6c18187890132 0x1ec423384db057e) (w 0x19f40b3837b073a 0x584106884d0f6a 0xdc00086390116 0x17e065879705c2)))) (q (q (q (w 0x2a043ed8649115d 0x18e4045816100be 0x254c457405f8002 0x17c02c84bb0fb6) (w 0x32c3cb884d05c2 0x431c808b02c2 0x72c52f405f806e 0x1f6a065c5b70622)) (q (w 0x69454081cb85e2 0xc9415f823b0f62 0xc5418087890f36 0x83442687b50cfa) (w 0x32c3cb8947006e 0x41bd805f0f1e 0x584045841f0c72 0x22742b6869c84b7))) (q (q (w 0x1f6c4418517107e 0x251c12d80590996 0x16dc0658797109a 0xdec106805f0f1e) (w 0xdc32a834702c2 0x22c20f86390002 0xde13d88dc8003 0x264a02cc1ab0521)) (q (w 0xae202fc62d0972 0x2434336408b8406 0x58625088208197 0x292a0d5c26704a1) (w 0x9ec2e38ac30386 0x96e2c1852084a3 0x19bc33684ed0bad 0x714509428b8d1a)))))) (q (q (q (q (w 0x20405c8188857f 0xff402980330532 0x1efc2e387d104ce 0x2342029c9330796) (w 0x77c3de40b98506 0xe7c03483928593 0x1354276844100ce 0xc0e257812285df)) (q (w 0x1ed2192c4ef07ed 0x14411c43299122 0x1a1c2fd866c865b 0xaac06b8052868b) (w 0x13bc2e9805384f6 0x1a1c548866f0cda 0x22441a380dd0f7e 0x1e221acc00111c6))) (q (q (w 0xaac06386e30f8a 0x25543c4439384f6 0x1354280880d0952 0x1b3c1c9439f8cde) (w 0x92c3da8a8d0dfe 0x4471889106b2 0x19b424d8a9c86b3 0xe4e34388ab0e5e)) (q (w 0x2c8c3cb831f06b1 0xe4e189839286b3 0x1ec21d3c6891415 0xca43d8435986b2) (w 0x11b43e088e3076f 0x187c18f800106b2 0x56c04d894886b3 0xf9e13d82aa879f)))) (q (q (w 0x19bc3c484d5079d 0x238c23186870726 0xf9c06387bf0002 0x6dc50b4393863e) (w 0x242408680a709ea 0x9f41628a1515ca 0x23e4181410d85fa 0x59c04d87c5036f)) (q (w 0xef40d0810c879f 0x43617e827d058a 0x2554326857d0f95 0x31c4a441a18626) (w 0x1e240ad809b07ce 0x19bc33684d50342 0xc7c00088e308c6 0x343))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1040449),(11,8560226109437932511365),(12,6641399885817031630873),(15,125357748953229),(24,7969952794534355280005),(27,118210252152985),(30,7969898749689559416977),(41,38884462676266851232246914621319028848),(43,76473228902608187870650501),(44,93089501971846010809516037),(47,1139543212245655771),(53,6510970424742088986349317094801425),(54,8523418200130002264245),(69,11584834534455804010531),(72,117661972979867),(75,693273020434118520415071707155),(78,619034704110857551277383147666),(83,99516675235989),(84,140200685051957),(86,118761551470745),(87,1053962173867958469),(88,127008962134152),(91,1139536614571597997),(92,127006345224342),(93,117108861280405),(96,70730277996751719241498825),(98,2064564),(101,77380661420818231043907746),(116,1139540462862295213),(118,6494001601654664929431),(132,153825576393761963745002200266310311772185),(133,945843343459516563),(134,42374274434311644706166989319948378269),(135,75566055071195379098968221),(136,8043699253277296402579),(138,102815948365981),(139,52173943275306562990730739279902949392),(143,119859250946199),(150,77078356066362034874646680),(163,2064596),(167,139103321948272),(168,11946737823),(172,703177749821822150881258446868),(175,1126025815219912806),(176,122606016749714),(178,53801885008857803241857072),(180,783712657094131845),(181,106114550341789),(182,123706736386205),(186,68916741670855888258506900),(189,3416373),(191,117108861247637),(196,1008911880453062808),(197,779214005940240520),(199,139102516584605),(200,1474685),(202,15237276342003666550819),(205,1126015367510270115),(206,128654404575399),(207,1736805),(208,42540468506018606090736224079305965593),(213,72845455382627567585599628),(215,3689546993468761587716),(219,695751621665726095353192857620),(220,1139536612960870563),(228,1031443076219478197),(229,9335083947122031624356),(230,8707894651364685750405),(231,125906229436562),(240,127006344888452),(241,1040437628741296272),(260,34156065550755547924774942),(261,1126003273486426285),(262,1139536614907355337),(263,71032730632416633300484259),(264,8449599696988303597725),(265,8117540287063797440674),(269,869285998554652805),(275,11946606694),(279,76473007546184552854880396),(282,6369142134200515191263295030386714),(285,316932297389292598355365699609),(287,42041298036617914903820490386049507506),(288,128452426897000134244384806),(289,1053944579265757355),(290,1580803052699459588),(292,2596366326361586457937370323034117),(293,1139510219110883377),(295,871548477969045276132028710937),(296,77077581258061196756910254),(297,8486502191232042803337),(301,1076486770081423522),(303,1860035030454681622),(305,132503030833310),(307,16174686366),(312,9445818464105129156753),(324,1867988),(325,9408965510004966146192),(326,9335137992516784791700),(333,11651704746946382532891955803694438027341402894858385547829273),(334,102816484261916),(339,12752019606),(346,21269940085029926593766806030467334173),(347,108858161438793),(350,8117526774615044055188),(351,12148056189),(353,9445872513899808170189),(356,1368166),(357,871543943390394555002683662368),(358,1139531116745236628),(366,1085497818029531354),(375,3813774554352056704061678241377880814070775817),(376,1139539913710534820),(378,1080978822957408400),(383,8892371093251574612142),(385,703179261901438377002587602964),(402,9408979008708549238941),(403,2064612),(404,9408979025750979493984),(405,15504023750),(406,71333117390393272100331653),(408,117110941851805),(409,9335025397028340605076),(413,1532079),(414,255041944922841808748360679444),(418,77078356178966320552485054),(425,139103724937389),(428,5172227400310005070814049563213849),(433,1157531219052994710),(441,102762421346442267177754649),(444,127008694264009),(448,8560320691627646886052),(450,1044961021390069893),(454,77380587633862829611196548),(455,1044945627421900945),(457,42374274263442064675799288363530780697),(463,32155890863795332286039986425281999335050583744544),(464,1067479570826682530),(466,99139628415845147576156228),(467,9408979012005271937150),(470,69218936178218855010959522),(475,9408979025749301002326),(481,972865490711117969),(487,16118674511406680242900858789895020566),(492,633901773896662857417586540744),(494,1148557008570163405),(499,12752167062),(500,1867956),(505,959382182840967301),(525,9224371956933029175443),(531,8707894648615906992292),(533,950371684984594581),(545,972877035583201416),(559,77380587633869977913401562),(573,995397782834741403),(589,1153061707172241598),(598,18777313062001057649614182724296507412),(603,128657961754837),(608,812122821726079750339444654148),(619,871548476862213607912668135453),(636,139100771754132),(638,316951037510550711913650258000),(645,14295728309),(650,15503630486),(664,70428046519326764671738004),(672,1860047126223708230),(675,8449577176789599822002),(679,1071983720075542694),(682,1148557009174143198),(688,1085465377872576648),(691,633902378359572664730294550702),(701,1927601120902733866),(709,75868766168444007664091299),(721,4888526236156368524870305942093964),(726,77380144830940816776495277),(732,1126025815018324131),(734,1135039063399366828),(739,14429962372),(742,1474661),(744,1139472833836490801),(750,9408879933364970578086),(751,15369551974),(755,5192925808548235067940539735605422),(757,316951037621289730848450134096),(758,139100973129909),(795,12752142359),(811,316946805937996529653548032025),(814,8707908163812029923461),(833,96718677692073663508447261),(848,118210252128403),(849,216056316706820),(850,8744815141316982169778),(852,220459195646028),(854,224853215133712),(855,3547417),(856,2656538328690782707716),(858,1053968771944571051),(859,3219725),(861,3911115109377417396240),(863,111229993524735998929010736),(864,7859128224800969097373),(865,3481929),(866,139100973080634),(868,9445872513900143796412),(869,9445872513899740758189),(871,3449113),(872,3514649),(873,13208332683068834390054),(874,9224227824150619988131),(875,3416349),(876,3547421),(877,3481969),(878,8449410519962276364451),(882,3416365),(883,3514711),(884,2064437),(886,77380661380312226703614143),(888,3547445),(889,1085478022793167006),(890,3383611),(892,3547451),(898,3547457),(899,127008962494616),(900,3219781),(901,14093889002892973367358),(903,3449161),(905,1139532766214004890),(907,1031441426414936227),(908,1126002722790940816),(912,3416405),(913,3449173),(916,3383639),(921,126459139874987),(922,986391133604241540),(928,3514721),(929,990909029164671124),(931,3416421),(932,316946806270213590855927250992),(933,3449191),(934,7674638256168252833925),(937,140200350539946),(938,1067470223769706644),(939,1153061708111863998),(941,3023205),(942,140200283291802),(943,1126029114828538034),(944,2292179711696774761222180664901661),(948,11879686302),(949,309519165960682791220285775897),(950,140203706269883),(952,1736829),(953,3172993119559591542788),(958,900799649261617176),(960,6346382558636177530924),(962,1085486270942593169),(963,1148547113099509926),(968,38688024543114886778167321),(969,15302557876),(970,1736757),(972,140204712665276),(975,968378386107244722),(976,963886881912397913),(977,99517748904069),(980,75566313316601913243377842),(981,1736884),(983,132504641372318),(985,8707709976289488380037),(987,106692426240241958979502112),(988,972895728958644372),(994,693273021504083733080027897878),(995,8449599696438547857609),(996,871548477452536439868466921501),(998,792724804889387141),(999,132506654736520),(1000,12148056210),(1001,9445872513899808170197),(1002,3911115109376611991556),(1003,139103926231261),(1004,9408699769036628918428),(1005,139103926198485),(1006,26295833830209098598187012),(1007,47189459978138878384724701075998933008),(1008,97018363203539180187713544),(1009,1053968771944571045),(1011,3383655),(1012,9445818463007228207249),(1013,3416445),(1014,107901352059856588154208288),(1015,1085495064686436497),(1016,14228553829),(1019,999917878962200774),(1021,18777313062001057206856292859377983520),(1022,911162558709686628011282538541),(1024,130857387729062),(1025,96768768639112),(1027,316951037621262706499624878118),(1028,3383679),(1029,8707894651364685676677),(1030,871548476862227118711416299549),(1034,440745041549796229292210446421),(1035,9445872493554614640766),(1037,963868187933474962),(1038,61147084234342491280401618561539637278),(1042,9224439518074936901810),(1044,14093889002892771991639),(1045,116560380706964),(1046,119310501748822),(1047,7859114700806403817619),(1049,71335183677958597983772873),(1050,119310501748820),(1051,119310501748832),(1052,21269514075191321759804067310416904212),(1053,7859218283048077516936),(1056,869278850789572753),(1057,7859128224799693914259),(1059,95118829961348),(1060,99516809420947),(1061,990912329042010260),(1064,12953460894),(1066,118209178165392),(1067,12819243169),(1068,12953444502),(1069,1153061709118554305),(1070,96768030433416),(1071,1335446),(1072,8560320698775009566884),(1074,18777536198219978401174215792364224537),(1075,1148557009375518910),(1076,1153061709319864540),(1077,12148056149),(1078,127558852313224),(1080,140199679221910),(1084,1139538264443338925),(1086,132506520494216),(1087,104464209068176),(1088,860289793879400594),(1090,1022438076189417620),(1091,17114292374),(1093,1139548158436941981),(1094,141295700803680),(1095,779214004799283336),(1096,9408979025751650787518),(1097,125906229543060),(1098,2596309379608474481973849087016980),(1100,76473265985273360310304932),(1101,139104127500461),(1103,792724804889419921),(1104,77077802637004480250863794),(1105,15638118599),(1106,13208440776058035019814),(1107,127008962191510),(1108,1148549312122929356),(1110,8449581680390569140357),(1111,1062978720045375689),(1112,95667780509840),(1113,1013430327178879174),(1114,1044961022799683717),(1115,1053968221517553861),(1118,1040457422299799716),(1119,1139531116543770772),(1120,122607426191521),(1121,15504023731),(1122,1153027620230865041),(1124,117658147291287),(1125,1040457419816485028),(1126,118209446723737),(1127,117659892211864),(1128,127006345150614),(1129,8560320698774203957381),(1130,9445872506202757030113),(1131,128655344099495),(1132,1556643),(1133,9445818463005819084976),(1134,118210252128409),(1135,6896603642159452483531577123053588),(1136,972895731106496665),(1137,16980598910),(1138,792320313167227029267520135193),(1139,14429765779),(1140,871543943390394556651951104032),(1142,1139536612759609522),(1143,27203635112165480195047428),(1144,15503704242),(1145,14362632344),(1146,479153299886864355882719165422796714278935),(1147,146090526637718666236546646020),(1151,1153060605781328045),(1152,12617949341),(1153,1540314091594899526),(1154,1044945626281066641),(1155,132504641388689),(1159,263423249773751097503100083727545655612277128117297172),(1160,9445881521099398504670),(1161,911162558709718157058575507504),(1162,7674638256168789745804),(1163,17114325136),(1164,9445881515600564961454),(1165,12953575568),(1166,12752142511),(1167,104465551270032),(1168,77380661380310575825158317),(1170,581889249377378466800635969682),(1171,9445818464106203160752),(1172,1148550411903049915),(1173,1058450378654703789),(1174,999917878962077849),(1175,1153061708447334590),(1176,140754602434719),(1177,118210252128415),(1178,77380661380305079072645321),(1179,1148550409084076192),(1181,1153061709118160991),(1182,125907571703941),(1184,1031438677367636101),(1185,1724930340235698246),(1186,65289410742128095838478472),(1188,232759326963668701521337565204),(1189,963857191877664917),(1190,963868187933474965),(1191,1080995318115123374),(1192,95118897062021),(1193,139104127590618),(1196,141304359002208),(1198,108312969625746),(1200,14093889002892973367390),(1201,56826376503412194704334981),(1202,9335178527112722612397),(1203,12617949332),(1204,97867676197011),(1206,12617949348),(1207,77380144799411771899715744),(1208,1139541013557977306),(1209,9445872513900143747292),(1212,1062975419295498403),(1213,68613477031630573636182156),(1214,1148542164492017842),(1215,140200686010518),(1216,1153061708514549982),(1217,90720582148242),(1218,8523427196330784784530),(1219,1466500),(1226,9224227824150619857043),(1227,5071142201107727433211534411808914),(1228,5132068668962636007108238560764052),(1229,9445872508951536042110),(1231,122060287959187),(1232,272378244514514779922241994774),(1233,693275741697817783197606526996),(1234,9445872506202085826686),(1235,117110136389781),(1238,9408920472909785120959),(1239,2854842514969381518055564461973726568527560736),(1240,16980025517),(1241,1126029114962755762),(1242,990910679707459780),(1244,871548477452536443167740338208),(1245,255046177048825342514161827862),(1246,9445818464106941358256),(1247,16980025388),(1248,9482702919763586662558),(1254,9445818464106941120593),(1255,9445881521099398504607),(1256,9408965510005369086167),(1257,972864940955304072),(1258,972865491113812104),(1259,118211795796121),(1260,959377231817367688),(1261,104464746012825),(1262,106114751709337),(1263,96768030212135),(1266,77380661380311127393173680),(1267,139104396091610),(1268,7969952817074343690376),(1269,15369281682),(1270,792320313167227029817074647065),(1271,127554490237073),(1272,972865490711134341),(1274,1153061707440677054),(1279,106114550227088),(1280,13208377724013984391206),(1281,2576145825246207174060566898851862),(1282,1144045712898310318),(1283,131950053400641),(1284,1860038329056813078),(1287,7121298999746992914589),(1288,66497856833787026402918545),(1289,1867901),(1290,1139515171880214682),(1292,9445872513899673854140),(1293,1044961019443609733),(1295,140199679221907),(1296,15503605910),(1297,1867861),(1298,990909029164441747),(1300,1044931882184147077),(1301,127554959843461),(1302,1039908322795348160554021232672),(1303,1126031314254446770),(1304,127555161342085),(1305,17114218671),(1306,72544109330914749225156772),(1307,68916741670855888258367620),(1308,117112149811348),(1309,887305894756647045),(1310,5192928284428276736202445264945333),(1311,16175145062),(1312,122060220711059),(1316,4685981958111478079561),(1318,1044941227429077125),(1322,968380034703540368),(1323,1044945627422122150),(1325,552159947833489232699107115088),(1326,999917328065257639),(1328,76473265985269511482540165),(1330,76473782525632621368041661),(1331,139103590424757),(1332,1044931882184392850),(1333,8597182655677521797270),(1334,12953542822),(1336,1040457419816485010),(1338,121504357056540),(1339,13221912725),(1341,990910679573217459),(1344,1031445275377049801),(1345,127557375934609),(1347,990910679573217413),(1349,8449622213886928822429),(1350,792315780876008606474164371481),(1351,792315780876008606474164346905),(1352,9445881521099398373520),(1353,9408979025752724644060),(1354,140202900865211),(1356,9408852904619306303572),(1357,6641530511650326749316),(1359,9408979020804788035797),(1362,1126026915805307090),(1363,17114816716),(1364,1148550411903025342),(1365,140200283259030),(1367,1148547112965390514),(1368,127558852436144),(1369,1148550411634393254),(1370,9445881512302231519422),(1371,118210251997316),(1374,119311441272928),(1376,140199679172752),(1377,1148536114426265744),(1378,9408970009756571443397),(1379,9335083949869669654692),(1380,95118830092434),(1381,7969853725788786073750),(1384,88520954880096),(1385,7969898772229077925988),(1386,5977452229146098933896),(1388,95668317429913),(1389,1153061708313092311),(1390,66497450946868960168149137),(1391,106114550341785),(1392,15503704214),(1393,106115691126921),(1395,1148548761561784510),(1396,1044962120096227464),(1397,127006546469017),(1398,140199679221913),(1399,9445602264932655808665),(1400,8560320698771720806533),(1401,1139539913844867250),(1407,1867829),(1409,99516675203221),(1411,9224444023324234522794),(1415,89070710702217),(1416,11208376452),(1418,1474645),(1419,707149264204234897),(1420,2892061),(1423,2064485),(1425,2064469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1453688,get4 s1453688 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1453688 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f618f827b0c6d 0x1e2404a831312cd 0x1b3c13e87c501c6 0x1ed40b38a8d0dfe) (w 0xe4c12581a10d12 0x9342f041a188c6 0x6843cb424d8b0e 0x186a0d0c3591646)) (q (w 0x1e7c3d8427d8a42 0x9ec0d0831f059e 0x156440e43598f2e 0x2854048810c8727) (w 0xe9c1ac843d083e 0x6841678b2311c6 0x26fa048c001063e 0x244086c79b05a6))) (q (q (w 0x1ed2048cb230342 0xb54362414f829e 0x68418f80910f12 0x2402048c7971646) (w 0x21c3e841a18626 0x96a16ac297052a 0x23c14c861b038a 0x19b427680db1296)) (q (w 0xca43da86890cde 0x9441a2874c8653 0x6dc070434584ce 0xb2c27086b1092a) (w 0x11b404d8001101a 0x8943b041b7895e 0x108435883a3032a 0x1c8407081250fbe)))) (q (q (q (w 0x1d1439d86af0db2 0xd143df81b70e72 0xa64356801b0e6e 0x2b0c00581c300d2) (w 0x238c3d88ab71266 0x74c15580c70002 0xaa40ec8a330136 0x2e257846d04f6)) (q (w 0x19bc39c84d51411 0x15dc2f041b7873e 0x141426a82090ce6 0x826257880d09ae) (w 0xe4400880470d61 0x111407081250842 0x1ca435786d90e42 0x82439c87450e76))) (q (q (w 0x2c0db86870f7e 0x13ec23684af0312 0x28cc0ec87bd0652 0x3743c4809b11e2) (w 0xaa400088e3068e 0x2e13d82ab018e 0x1e6c3c783210646 0x68416a82fd0622)) (q (w 0xd3418f827b0556 0x1f041a7834b0692 0x189c3cb861f0122 0x24623683b68023) (w 0x221a0dbc68909e9 0x21a204ec995013a 0x89626382098b76 0x44165c0010f85))))) (q (q (q (q (w 0x56c04d81228023 0xc8623687b485ab 0x1432191c3df0a1d 0x8521a2c96f0916) (w 0x186c2c6841d000e 0xaa21a4c59f0a2e 0x18c4145434b867e 0x24d21a6c3cb122e)) (q (w 0xfc1dd434f8d1a 0x1e240d08b2286b3 0x1a144f641a18f2e 0xd0c27a439f82ce) (w 0x68631381a08747 0x19c430188570645 0xfe42ea8569137a 0xb0e2d782c28647))) (q (q (w 0xe9e22d8a6b0731 0x129c1cc8a410231 0x105c4e884e9069e 0x24a419f8ab4876f) (w 0x117c25c83b6877b 0x13a444889810686 0x1eba1dbc2c3077a 0x122c1dd838d002e)) (q (w 0x17d42fb80750a12 0xd143358343122e 0x17c27289f510d2 0xe6c20f80dd0972) (w 0xd241444017876e 0x182413187d904f6 0x18c03084050cda 0x279c22f834d0ba6)))) (q (q (q (w 0xedc16183bd083e 0x684090800111c6 0x1394488801680bf 0x2c8c471814f00be) (w 0x68409080010f7e 0x245c145405f89f6 0x29042a6897c829f 0x105c2538119050e)) (q (w 0x2aac13d831684c7 0x1f62145c1df11a2 0x237a145c28b0a2a 0x1bf414481cf0e42) (w 0x92c30d83510832 0x12a4313879704f6 0x17842be85830c96 0x13a4448866b0682))) (q (q (w 0x26c0ad8011083e 0x17c59188e30bd2 0x2c520e7c0010342 0x2524063834587ce) (w 0x26c0ad866f09aa 0x40d08b2311c6 0xa220e7c1cf0f62 0xa221a4c41f07ba)) (q (w 0xd3620f84e512a6 0xd361a6894f0cd5 0x2c8c47185e910d2 0x73c1a0800100be) (w 0xae410386ba871b 0x41c00983d10faa 0xb540928421020a 0x1bd436b872102b2)))))) (q (q (q (q (q (w 0x92c1a886fb0dfa 0xf2c2bb86270f2e 0xe3425484c70972 0xcfc48b879b00d2) (w 0x26c0ad8011039e 0x73e0d0805f1646 0xc5c11c81bf108d 0x9021c6c3470496)) (q (w 0x1f540eac20103aa 0x1e3c02580490d76 0x41408387970622 0x56416a81250c4e) (w 0xd4437e87010dae 0x12a42bb864d071a 0x15f42c3885700e2 0x144428485c30bc2))) (q (q (w 0x267c3cd80690cd6 0xcfc48b840109d2 0x2443d387b10682 0x73c22e846f08c6) (w 0x56c09080110f7a 0x2c8c47185e90136 0x73e00081a100be 0xd0c1a482630795)) (q (w 0x19ac2ec8891067e 0x19ac2ec87d709d2 0xc44145426389d2 0x189c3e28797018e) (w 0x17441a886ff0d9e 0x238c0e783470c9e 0x56c02f8b230002 0xa2e00881a10242)))) (q (q (q (w 0xf443ea820705dd 0x394083800d0572 0xb5409281590842 0x1ca436b87210d9e) (w 0x1bf437f80830dea 0x2bcc1a8841d0df6 0x189c3cb827b0496 0x19ac1a0833f0f36)) (q (w 0xf2c2bb85d90eae 0xa2c25484c70972 0x4420f82630f62 0x238c04d815b0242) (w 0x40d0805f1646 0x22a202fc1cf0a7e 0x22cc284866b098e 0x245c1ca840109d2))) (q (q (w 0x118c04887a70f62 0x73c02f845d08de 0x17e0008b2311c6 0x1c143852112f9) (w 0x129c33782c11102 0x16844f3841709de 0x24632788691336 0x19a431380530f2d)) (q (w 0x13bc26983c7124e 0xd1c09080dd083e 0x2c8c47187bf1522 0x95400081a100be) (w 0x8842bd86ba839f 0xc443c782570446 0x5643cb8107040f 0x1b5c3138303024a))))) (q (q (q (q (w 0xa407286cd0da2 0xf341ea83e10102 0x1a4257809b02b6 0xeac306422184aa) (w 0x115422d83a7091e 0x1e5c1e882068447 0x1c8431381250842 0x1b3436881030dae)) (q (w 0x88c06387c5079e 0x8841e58491082e 0x26c0ad841f0c9a 0xd1c06e81890642) (w 0x2a4403487b5095e 0x260412a81210122 0xcfc3cd866b0b86 0x17c59188e30cde))) (q (q (w 0xa22103c0010342 0x73c10382238b52 0x238c3df8091083e 0x40d081211646) (w 0x1e6c19f8a14839f 0x1b1c35b804d022e 0x2141e88013019a 0x1e5c3e28101027a)) (q (w 0x1b3c18181250842 0x1bd436b87210c4e 0xd4437d86fd0dfe 0x10f45488069039e) (w 0xc8404d815b0022 0x2c8c47187b5095e 0x1efc00081a100be 0x107c4cd8288809b)))) (q (q (q (w 0xd12066cb230002 0x125c27a834302a6 0x233c3f48520839f 0xf2c13d84990c36) (w 0x1e6c31382210f2e 0x19ac19f89170b86 0x19340e789810cde 0x48406e81890642)) (q (w 0x2c8c47187b5068e 0x33400081a100be 0x2c8c11187bf009a 0xae2026c41f0f7e) (w 0x1e6c3c7810711de 0xf9c326833f0622 0x4c14480c70b52 0x1e5c3e2808507a2))) (q (q (w 0x1b3c18181250842 0x1bd436b87210c4e 0xd4437d86fd0dfe 0x56c008841f009a) (w 0x1ed425783210136 0x68402f8b2311c6 0x13fa026c7bf0002 0x1c8c39e8569139a)) (q (w 0x1e9c1ec87bb06e6 0x1754257841f0ace 0xd0433584d504ce 0x13443385d5139e) (w 0x1ed4190815b0f7e 0x68402f8b2311c6 0x288451e404d8002 0x203413d80c709aa))))))) (q (q (q (q (q (q (w 0x1b3c3a087970f8a 0xd5437f87030c4e 0x2c8c02685e90d0a 0x56c008841f0f6a) (w 0x1360d0805f0642 0x19a424b892709a5 0x279c4f2845e80bf 0x53c00b840504ee)) (q (w 0x4840008b2311c6 0x15a437640178342 0x9ec00b85d511e2 0x5e02682b30f2e) (w 0x9ec46c83290555 0x172c0ea40cd8f2e 0x12402586bb0faa 0x4940ac8105020e))) (q (q (w 0x1c9c39286d905aa 0x12e04d815b0022 0xa2446a81c50a75 0x15dc025842106e2) (w 0x12a426384b90796 0x1ef404d841f0c96 0x26c43c787bf0496 0x245c034833f0f36)) (q (w 0x1f0400088e3019a 0x6843cb80170c3e 0x13406e82b309f6 0x187c3e088e3069a) (w 0x1e5c13d8a330002 0x12e02680170566 0x1e1c335844f0a9d 0x3362ec851b15e6)))) (q (q (q (w 0xfec30d844b0a11 0x261451a85bf0a96 0xde447385550fa2 0x245c5108a3309d2) (w 0x1f5c43489b111e2 0x33613d81df019a 0x238c066894d1055 0x12c0ef861f0f82)) (q (w 0x107c1a380dd002e 0xacc3cb827b0002 0x14c27a4017809a 0x19b40a985d300ce) (w 0x28cc24d82ab0cde 0x94a025c5e904f6 0xa9430a85610346 0x267c22c84530fa2))) (q (q (w 0x14e13d848f0732 0x15020a7c40311b5 0xdcc3d8871f0722 0x53c3d380530ab6) (w 0x170c10c87e90f76 0x99c02f866b1302 0xbf40258343122e 0x107c06e864d0c96)) (q (w 0x1ed413d8a330242 0x288a029c9b10f7a 0x1402029c0530b52 0x1a1412e84d50f6e) (w 0x1e3c02987bf147a 0xd1c59188e31362 0x56c0088001083e 0x1ed425782b30f2e))))) (q (q (q (q (w 0x14e0d0804d002e 0x15a41338a830c15 0x35c244405f8baa 0x2a0c1b887d10782) (w 0xfc2b58421146a 0xad437e87a70e42 0x1f044d8824b06ae 0x17c3df861f0d0a)) (q (w 0x54419f89170f36 0x14c0ef88f11442 0x37400b87b5095e 0x56c008841f068e) (w 0x9ec51981a10136 0x5e02682b30f2e 0x30c029c93d0511 0x1f44288829900f6))) (q (q (w 0x13a4561899f0802 0x118c19087a70f62 0x28cc00b845d08de 0x134159879704f6) (w 0x684090841f01ba 0x1363438b22802f 0x65202fc6891645 0x1e6c0e983750352)) (q (w 0xab43c787090d46 0xbc4d886b3110e 0x49400686fb04f6 0x1e5c1aa86fd0dae) (w 0x21431388e90842 0x12bc0358303018e 0x2c8c3e280e50f92 0x1efc02f83210f6a)))) (q (q (q (w 0x1c8402686cf0e82 0x1bf437f87030dae 0x26c0ad801106aa 0x17c00b400d8cea) (w 0x2c1008240809b 0x19cc3cd81d30b86 0x9ec0908a150552 0x1c0400088e30f2e)) (q (w 0x2e0ad801106ae 0x45c270824501c1 0xf0445183b880bf 0x41402f843d0912) (w 0xcfc48b879b007e 0xdc426a83e50016 0x4fc24a80470026 0x108440685050202))) (q (q (w 0x1b3c3a082d5024a 0x1c0c37a86d70e42 0x1e9c37d86fd0dfe 0x1e3c12587fb06ae) (w 0x2c8c34389b10f7e 0x13419087b5095e 0x37400682b30f2e 0x56c0088001083e)) (q (w 0x5c33a81a10136 0x1e6a005c0010f86 0xbac17482d7053a 0x4600587c1001b) (w 0x4e01981bf004d 0x2c00882e50f2d 0xcfc2f640118f82 0x1e5c08687970022)))))) (q (q (q (q (q (w 0x15a00bc0110016 0xf2c0888009037e 0x1ecc0044047822a 0xcfc38c899504d6) (w 0xb3c19280470b76 0x1e3c08a800111c6 0x1e24168879b05c2 0x44005801705c6)) (q (w 0x11c19f809c808f 0xb8c16887890f36 0x2c16780dd002e 0x2e000801111c6) (w 0x4609c80710269 0x5e17382e10f05 0x5e00b87810f15 0x11e0ed83410561))) (q (q (w 0x1f0a026c4f1021d 0x2a4a005c0010016 0xafc14c40578c52 0x2c3d6827b017a) (w 0x2a941cc87f680bf 0x104423984e91516 0x1f0402f80c480d7 0xcac4d6855480bf)) (q (w 0x16941cb84e513ea 0x1f4c035820d12a6 0x133c02b86290d12 0xfb42ae85f280d7) (w 0x2a0455287a70f7a 0x84424640858822 0x1f742e587bc8137 0xfb4016832b0bde)))) (q (q (q (w 0xb63d887a7072e 0x15c43e3861510c1 0xa3c07180e5005a 0x1ec423381a5034e) (w 0x7640da81a2813b 0x186420a83870012 0x25421a843b110a 0x274084889503fe)) (q (w 0x1ec4233809b0492 0x97426780dd010a 0x1bfc367868502ce 0xb8454787010db6) (w 0x2c3d6818f0f2e 0x1cc425a40858f6a 0x26e447484930d52 0x1a140b3800b08e2))) (q (q (w 0x8442b888328137 0x16442cd809b0f4e 0x1c0c3a080850b1e 0x1efc03587b5151e) (w 0x18a431d812100ae 0x63c3cb82e1099e 0x1e5c57f800b0f5a 0x17c00587ad031e)) (q (w 0x2a643d640578f1e 0xd3c4c084b680bf 0xc8c1e5406b89d2 0x17542748adb1302) (w 0x26e238890e810b 0x1ef204ec6c91431 0x15c42b287a7067a 0x4360da81f481c3))))) (q (q (q (q (w 0x26ba087c37b0395 0x1a141f684710d7e 0x1ac04283988223 0x17e21e87ad00be) (w 0x19b42a388d904b5 0x18d419f8a9505fe 0x142c13d831b1466 0xd1c3df80c50822)) (q (w 0x612035c00b0f5a 0x115428680d900fa 0x1ed423984e90a12 0x1fac31e84a90966) (w 0x1a042cc835b0dfa 0xd1c06e806b04ba 0x1e240ad878f05ce 0x1f0400587ad0822))) (q (q (w 0x2164d3829880d7 0xaa446c825103d2 0x28cc561833f04ee 0x314285827b0636) (w 0x2c3d683470f7e 0xc6c19f88d8822b 0x12a4062850b0426 0x11cc37e87eb0c7a)) (q (w 0x9742cc869f06b6 0x1ac33a81150bd2 0x1e3c17383470f82 0x1eb4208878902b6) (w 0x7a4473406b8016 0x18144d382990fa2 0x1f6c32485d30a3e 0x9ec30d82ff0122)))) (q (q (q (w 0x18c04e84110caa 0x4563148a9104ee 0x219c3368a9f0121 0x195404e81150fb2) (w 0x253c2aa40918c52 0x18a427487d3019a 0x2b6a066c27b1466 0x21a4036823f129e)) (q (w 0x45620886290c36 0x2bcc08383930f79 0x12a43ed883902b2 0x7243dd8597022a) (w 0x10440ad809b0f4e 0x1a1412e800b0f5a 0x1bfc36786fd0dae 0x1c0c3a087010db6))) (q (q (w 0x41e17387bf151e 0x4743e880d7105d 0x41c04a82cd0532 0x142c17e879b0f12) (w 0x2b0c030800b0f5a 0x57a083c27b1466 0x1ff408887bb0aba 0x1b6c08384750f4e)) (q (w 0x1ed43428a8f0e02 0xb9c1a380dd019a 0x18a4208878902b6 0x1ac04887bf04ba) (w 0x1e3c02b800b0f5a 0x1e9c08787c6819b 0x442083c4110136 0x41c23a87a70aba)))))))) (q (q (q (q (q (q (q (w 0x1b6c3a08aa50f7a 0x1c0c3dd81a50d9e 0x195c3c886ff0e02 0x2643da8685151e) (w 0x9740668797025a 0xb9c06e80910f7e 0x10443c4815b0f1e 0x1ac314800b0f5a)) (q (w 0xea43fb409180ae 0x26c3328a350f4e 0x25414985c703b2 0x26d421a8a870426) (w 0x142c3df86750822 0x21204dc27b1466 0x1ff43dd81c50a32 0x186c04d84750f4e))) (q (q (w 0xd1c285827b0c8e 0x1eb431484110f1e 0x1a243da86750016 0x23d2042c6870f7e) (w 0x11d407187a70732 0x694552810708ba 0x26432b87910f76 0x1b6c3a080850f2e)) (q (w 0x1bfc38087030d9e 0x1ed43df8a8f04ba 0x24433a86890d0e 0x1eb4208806b0c52) (w 0x56c3c782e70016 0x2aca035c0570f12 0x162454a408583be 0x269c3ae8a39042e)))) (q (q (q (w 0xc6c19d88871192 0x374062850b119e 0x15c00587ad068e 0x11fc1c5409180d6) (w 0xb0c14684390137 0xe8c4c040cd8986 0xb34025c7db0096 0x7140e180cd086a)) (q (w 0x233c4d38a390532 0xe82087c62904f6 0x44643482bd010a 0x123408884bb0095) (w 0x28e430d80cd021e 0x269c14c81c3038a 0x12e13d8629119e 0x84c21c87550135))) (q (q (w 0x1f52066c4c30fa6 0x135c3e480498092 0x81437287410452 0x42437e87030406) (w 0x1ed43428a8f08ce 0x1efc12e8597019a 0x70c04187bb0096 0xa640d287d1038a)) (q (w 0x233c3cd89a71472 0x374285827b05fa 0x1ec40ad82e7068e 0x12e00587ad0c52) (w 0x1f644fa895315fd 0x18a426187d30c9e 0x1ad43ae40cd8f2e 0x279c20984a1152a))))) (q (q (q (q (w 0x174c3ed88691336 0xc5c337866d10ce 0x18a432a809d0fb2 0x15c449d829a813b) (w 0x164450c802d0fb2 0x1f2406487d50aee 0x1d0407180e509ae 0x69c3dd86cf0db6)) (q (w 0x92437f87010e06 0x1a1454787910cae 0x119c04e87bf04ba 0x1e5c04c80cd0f6a) (w 0x2c3d683470096 0x1e240ad878f05ce 0x122025c6290f62 0x4241148203040a))) (q (q (w 0x71404187bb0b2e 0x269c14c81a50fa2 0x9ec17e88cf0f36 0x2c3d680dd0a16) (w 0x2a3c37e86e504ba 0x75c2a4409d85ce 0x1ef421f805d0b8a 0x15c445e829b005e)) (q (w 0x1acc36f802d073a 0x3243ea86a30b22 0x3943dd81a5034e 0x195c124879101c6) (w 0x1f2404e87970132 0x1b3c36d874109ae 0x1bfc38087030fce 0x119c12e8a8f0df6)))) (q (q (q (w 0x1a2434387b50f7e 0x1ec4048804b0cea 0x1e24173815b00d6 0x15c00587ad0f1e) (w 0xbe2ca876a805b 0x1ed2025c6cb1431 0xd543418a0700be 0xa406f86cf0dfe)) (q (w 0x544063831f0316 0x764467885f11b2 0x2fc055815b0012 0xc3c14c8789012a) (w 0x142c13d81bd001a 0x64400587ad01ba 0x2bfa006c7c1005a 0x1f6c2e986050ade))) (q (q (w 0x1eb42d8826d10d2 0x26c45f40578016 0x22040018089086a 0x104c27289f50e26) (w 0x1f4c2db85a70796 0x195440b84c3044a 0x176314804b0602 0x17e3ed82090795)) (q (w 0x9ac4c381bf0659 0x176c2c180670c36 0x13cc02f85a70b0e 0x19bc336841109de) (w 0x16dc57f405f8c52 0x26c43cb87db10d2 0xb400587ad001a 0x694022823880d7)))))) (q (q (q (q (q (w 0xd6c148812504aa 0x1d1438286f10db2 0x161c43484a90a02 0x1ec4233806b0b4e) (w 0x19b433784d500be 0x18a402582cf063e 0x205c3c4809902b6 0x1743da86850caa)) (q (w 0x15c3df800b0f5a 0xb400689b10f2e 0x17e1c38986808b 0x1f6c21382f10ebe) (w 0x18943dd85b710d2 0x1a14022823b034a 0x15c3df805d0f6a 0x12c3cb8789059e))) (q (q (w 0x3431489b1102e 0x2c3d6802d0caa 0x239401487e0801b 0x544063831f0316) (w 0x240ec885f11b2 0x25405f80ab02b6 0xbe414c87890f36 0x142c13d81bd0d82)) (q (w 0x19d40c8800b0f5a 0xa63e0802d001a 0x258a022c4ef0e25 0x12e0c6806304d6) (w 0x15e01489b10059 0x21542a5803303ed 0x77c05c8ae70e6a 0x148444d822d0456)))) (q (q (q (w 0x1b543ed80b701d2 0x1d4c54a82c71256 0xc04141833f0416 0x2bfa02ec4110c52) (w 0x29d418a806b92ca 0x226314863b0f12 0x1ea2048c62900d5 0x10444da8a87130e)) (q (w 0xf8c031840e8137 0x24339801b0bc2 0x185c15580d7089a 0x6e4178853b0796) (w 0xd4c540809b085e 0x17343dd81c10c52 0x26e00587ad063e 0x18943dd805f0f51))) (q (q (w 0x1044314809b0872 0x17e00587970f5a 0x1eec03283530bc1 0x48420d85cd0232) (w 0x19408c409b8792 0xd4c1cc85e11482 0x10d423a86250f76 0x13bc0228ae70136)) (q (w 0x244322805f0792 0x48418f84110c52 0x1e5c3d6805d0112 0x17e00586870d12) (w 0x70453089870ebd 0x191c3218aff00cb 0x1044314805f0fb6 0x17e3cb800b0f5a))))) (q (q (q (q (w 0x1e9c015813d0ee5 0x11d407280e3012e 0x1eec0c9810708ba 0x18940d282bb0572) (w 0x5ec36787410522 0x1bf437f87030dea 0x19d402f839f0df6 0x1ed40b386870f7e)) (q (w 0x1e6c168843d0d12 0x1e5c00587ad00ba 0x4ec026804a8057 0x11d400f889b0716) (w 0xccc21c89650ca2 0x1e2453a83151116 0x17401580950132 0x18ec1a380dd0822))) (q (q (w 0x1a2400587ad0c52 0x1784450402b8f2e 0x232407480b91136 0x82c49582c70fb6) (w 0x12e31483010506 0xf2a02ec63701c1 0x70443c83810a2e 0x123430c8a7a80bf)) (q (w 0x1ec406e857100ba 0x1c3c26a8a2c80bb 0xe4416684c10836 0xe1c3d3848d0012) (w 0x17c28c837106f6 0x1ef402e88790a7a 0x119c06e83530382 0x191457f87b50f62)))) (q (q (q (w 0x59c00587ad00d6 0x1763cb86750f6a 0x1f6c0e0842700c9 0x174323864315fe) (w 0xac00587ad063e 0x1a1c3df80570f2e 0x3401486290d12 0xcfc025405d805a)) (q (w 0xae40c981ae8097 0x38c312800f0192 0x5ec367829101ca 0x1bec37e86ff0dea) (w 0x12c3cd82d1073e 0x1eb410f80dd00ba 0x59c34387bf0016 0xac3d884670f2e))) (q (q (w 0x1a243da802d00ae 0x11a007c00d0052 0x63403381351192 0x240d8897a8097) (w 0x15413580110226 0xdf44c3861b0096 0x13416688bf091a 0xc54328889b0826)) (q (w 0x25404c878914ea 0x15c3cb802b001e 0xa431d86290d12 0xd1c06e87ad001a) (w 0x1a82006c02d0016 0x184c339400f850e 0xa1c45a80088053 0x32c3ae402b8c2e))))))) (q (q (q (q (q (q (w 0x9ec154402d8c6a 0x65c0cc82a88097 0x7142b781fc809b 0x7940f3808080af) (w 0x47c15582ad122e 0x9f202ec27b0266 0x17e27a849f0792 0x129a032c69f1231)) (q (w 0x2aa41e5406b8c66 0x77c02f806500d6 0xecc1bb81fb054a 0x634246807b00ea) (w 0x24417810b01ae 0x70c0d984350872 0x4bc56c816d1472 0x28cc14c8313024e))) (q (q (w 0x2f4198827b12ce 0x24631889b28113 0x36a04ac10b0011 0x2f44b34097828a) (w 0x26c09881aa8137 0x13d4335869f0806 0x10dc198808908ea 0x186c2c184c5099e)) (q (w 0x12f41e5827b0c62 0x2f420a8439099a 0x20bc067848c813b 0x9ec26280bd0256) (w 0x259a05bc0bd12ce 0x2dc06b882f0256 0x245c21c8437013a 0xd0c13d80bd082a)))) (q (q (q (w 0x2de553819a813b 0x1e1434f85830cd5 0x19c30d839b00be 0x20bc519863101ae) (w 0x9404a80090796 0xcc413d80b702ea 0x133425e84c5099e 0x2f421b809b0256)) (q (w 0x2e613d87a2812b 0x12f413d8aaf0795 0x2e400440bf899a 0xf2c318861b0a3e) (w 0x10b404a40c984f6 0x17c2c18673013a 0x24406b82990c36 0x42c1e5882f0c62))) (q (q (w 0x2f405f80c9000e 0x133425e84c504f6 0x2f451c809b0256 0x2abc562861a8123) (w 0x22402e40958872 0x7c1c583c507a6 0x9414b82fb0122 0x7e05e827b0532)) (q (w 0x1044212803d01b5 0x2dc1a18917055a 0xa64003804d032e 0xf61bb827b017a) (w 0xab40fd88c915b9 0xf2c5548064809b 0x4a4417806b054a 0x77c0f2805f0102))))) (q (q (q (q (w 0xed423f83af009a 0x14c403384750906 0x22451c810b086a 0xddc01e895d1466) (w 0xc4c0488331003e 0x2f413d8299052e 0x257420a8094803f 0x24400f81bb0a56)) (q (w 0x7e13d80bd0532 0x24400f8a390871 0x7742ee401f817a 0x1362b785ac807b) (w 0x245a02ec1d90315 0x149202fc2a9120e 0x9ec44940658eb6 0x186c13f821280d7))) (q (q (w 0x8640d140898822 0x1664179863c8123 0x186448182ac8137 0x8a41e88524813b) (w 0x147c06040b78b3a 0x65c2a740bd8c2a 0x18c4517866c817f 0x40c08288f68183)) (q (w 0x26a064c2bb0572 0x23c204dc4b30cfe 0x2932065c5691562 0x15c432e40cd838e) (w 0x11dc06989e881bf 0x15ac0fc40e18082 0x167c16e40e38082 0xa1c58b8ac081cb)))) (q (q (q (w 0x227c56040e9819e 0x2142081c28503b2 0x4161b7836b066e 0x21a2083c2811085) (w 0x76408641098d0e 0x43e01a8a1a821b 0x446118801d03a1 0x15cc3058a05029d)) (q (w 0x2162089c40300c6 0x2172077cadf01de 0x7045634115836a 0xcbc14182c4822f) (w 0xce4345866e823f 0x1f3c3de41218c52 0x49e29f8398824b 0xe6a094c53f0ae9))) (q (q (w 0x146c3de412b8a7e 0x4be29f8520825b 0x1792098c53f0fc5 0x154c3de41338a7e) (w 0x4e629f85e0826b 0x1ef209ec56b0f79 0x14743de413f8aca 0x56646587bc829f)) (q (w 0x1ef20b3c1e30f79 0x29c43de416d90da 0x6162a787bc82f7 0x1ef20c4c8a70f79) (w 0x1e1c3de418b95d2 0x63e0f087bc831b 0x1ef20c9cae10f79 0x1c1c3de41979562)))))) (q (q (q (q (q (w 0x66e46187bc8333 0x1ef20d0c8010f79 0x2bcc3de41a395d6 0x2c605887bc834f) (w 0xe820d4c8f10f79 0x14fc2f341ab8a7e 0x1b603687bc835f 0x253a042c0850f79)) (q (w 0x32c3de41b98a7e 0x38e07187bc8197 0x1ef205fc0bf0f79 0x14fc126403d807a) (w 0x72629f87328377 0xd62089c53f0225 0x268a0e5c5730806 0xb7c06441cf8132))) (q (q (w 0x756208861a8193 0x38a0ebc8b102d1 0x276c42840e38592 0x246c1b641dd86c2) (w 0x78657180ca83bf 0x386070812713ad 0x78e0a782850c35 0x2b7c0be8335123d)) (q (w 0x246c48f41f78c32 0x10a40fb80ff0076 0xdb20fbc6190846 0x322100c3670c8e) (w 0x10540bd408b8116 0x28ea064c2c902be 0x5dc1b6417b92ba 0x241c48d80ca8407)))) (q (q (q (w 0xd2a065c2c904ea 0x1040c542058506 0x246c155418b827a 0xf0a103c27b1082) (w 0x15c4469420982fa 0x83613f82948417 0x25a2108c27b0531 0xec5604217850e)) (q (w 0x8860678886843f 0x2162092c1e10249 0x3b656f81db01da 0x78634382cb0f39) (w 0x1ed2111c47f0f69 0x1a443da42258d2e 0x8b626187b48457 0x1ed2118c4810f69))) (q (q (w 0x1a343da423b8d32 0x90627487b4847f 0x1ed2122c4e70f69 0x13ac3da424989da) (w 0x94628387b4849b 0x1ed2129c4050f69 0x11cc3da425787f6 0x6060c087b484b7)) (q (w 0x1ed2131c4b90f69 0x5c43da417382e6 0x60e0c187b482e3 0x1ed213ec5130f69) (w 0x14443da427f8a1e 0xa2e27d84f48503 0x101a146c4fb09ed 0x13ec206428f89f6))))) (q (q (q (q (w 0xa5e27d8408852b 0x123214dc4fb0d3d 0x13ec0c3429d89f6 0xac627d848e830f) (w 0x1a6a15ac4fb090d 0x1a540f042c189f6 0xb0e34287fc83c3 0x22a016c33f0059)) (q (w 0x5cc033408b85be 0x172c12c85f0858b 0x1a3c13a836884b3 0xe3c3be81fc8597) (w 0x129430d42cd84e6 0x254c29a42d18946 0x2404382ac85ab 0x22dc30884390c26))) (q (q (w 0x18ac3ed862b0c5a 0xb5e0e381b503d2 0x183c16b89710a75 0xb54315862d116e) (w 0x18ac31688b70c1e 0xb5e184896c85ab 0x184c3cb88ed0f39 0x1e5216ec8e30002)) (q (w 0x68216ac2dd05aa 0x239c1cb41a18592 0x244a16ec5df0592 0x1b404442df8d0a) (w 0x226250828c80db 0x181a146c07500cd 0x25ca171c60d0cc6 0x60c03342e585aa)))) (q (q (q (w 0x9b40fa42e782e6 0xba60de82c9147e 0xbae48d81830209 0xaba177c27b15d9) (w 0x2c2179c33701aa 0x192a058c189019e 0x42c03342f9845a 0x28606780a1162e)) (q (w 0x42e05180cf040d 0x81e48d891d14a9 0x84c21c82230715 0x84e00180070156) (w 0x99c3b489eb1469 0x66c0a88415048e 0x57c0d0813f0192 0x14411e40c98592))) (q (q (w 0x6f4106415f84de 0x8ec175419b860a 0x68411d83688343 0x21441b441a184ea) (w 0x89408282eb02e6 0x82e0e3820a847b 0x272137c26515bd 0x27606481d90722)) (q (w 0xbae568817100cd 0x4b42be81d50309 0x3b401d81de825b 0x19e43e141d583e6) (w 0xfb427e42fb8f7e 0x1eb43d884db095e 0x1e843e187890f4e 0x10dc17d82fd8f7e))))))))) (q (q (q (q (q (q (q (q (w 0x80c0c080e701de 0x68c092818b06da 0xbf2101c19301a6 0x5dc07380ef086e) (w 0x68c092818b0302 0x1d0c15a40e781a6 0x1eb20bbc2250402 0x1f04160861f0462)) (q (w 0x63c01080ff02ee 0x170c101867501ce 0x34c0338185007a 0xa140c9895d01a2) (w 0x246c30b8619050e 0x494164818b02ce 0xf543a140e78346 0x3ac12882b5051e))) (q (q (w 0x5dc4c180fe82ef 0x23141b38111122a 0x68c092818b0326 0x2574073817d0162) (w 0x3da088c287050a 0x44415081779306 0xa1414380e702fa 0x44406981768223)) (q (w 0x39c0be8287050a 0x95c21c82b48223 0x1eaa0bbc61507aa 0x5dc14781818462) (w 0x494164818b030a 0x5de0be80ff0346 0xf1c14782310511 0x1d3407f81770bc6)))) (q (q (q (w 0x25740048021003a 0x2c40d181250316 0x33c073817d00c6 0x23340d48339055a) (w 0x78a00ec2c90222 0x29943284177883a 0x62e0d481a703ee 0x5dc0c580b1064d)) (q (w 0x178c1e4857d0b0a 0x33c00e814f017e 0x6a446682ad0672 0x68c09282c90222) (w 0x1f4200ec0e700c6 0x59a00ec01d0216 0x7401d81f1032e 0x261c0b3401d8346))) (q (q (w 0x740f980350076 0x2c3a00ec2c90346 0x1e4a031c287050a 0x3dc53b853902fe) (w 0x27740b780d103da 0xa1413d861710a2 0x9ec1f440bf80c6 0x4463228b2281cf)) (q (w 0x444092c17f0f59 0x3dc53b80e70a76 0xa8c14f836d06ce 0x18c05f81f301da) (w 0xa2a031c617050a 0x2fe30d86730826 0x2262073c4970515 0x1d3414783d707aa))))) (q (q (q (q (w 0x277a00dc0230036 0x246c1b088070076 0x44633a801d063e 0x77415780f103e5) (w 0x74c31b89a082cf 0x15742e4811102ce 0x1f0c3df87ad0722 0x8ec11887a70f62)) (q (w 0x18c00e8abd0456 0x5be03182aa8223 0x1ec41c885570a89 0x11120bbc85103fa) (w 0xe440bb874f0dce 0x3c43d3845d0f62 0x74c0b780c701a2 0x18c00e88dd02ce))) (q (q (w 0x2426a8a4081e3 0xfb42e4801b09fa 0x19d434a87bf0252 0xad459187a7024e) (w 0x1e240bf8125095e 0xa9456a88410f86 0xec0f981fd03b2 0x246c19c836106be)) (q (w 0x117400e811101e2 0x2c0c3d5401b81de 0x764088c0f701e3 0x24428805282cf) (w 0x7640b380cf01a2 0x6c241804101de 0x14c0ee81f280a7 0x247a00dc01b0082)))) (q (q (q (w 0x14e01d891b00c6 0x3e20b3c1dd03e6 0x3e656f82091162 0x76c07c861f0249) (w 0x1f0400d816703b2 0x1e5c313812482df 0x3e40b782d702ef 0x6c0b381d903b6)) (q (w 0x2b0419c88c48037 0x20d207cc01b00c6 0x15c407e87bb102a 0x231416681f3054a) (w 0x18c06e817d04e6 0x29243d380410036 0x18e00e80f90f86 0xa9c07b8b031629))) (q (q (w 0x20d41b6885101a2 0x3b206ec04101de 0x37415a40ed84de 0x2754153843d02fe) (w 0xd7415781eb01ee 0x2144068801b020a 0x18c48d40dd81da 0x3b400d80dd06da)) (q (w 0x9d442081de80c7 0x6c3df8009019e 0x2bba06ec06301da 0x3dc077c0d1054a) (w 0x7640bf80dd006a 0x37600d80ed03b6 0x754428835d13b5 0x59e00d80ed020a)))))) (q (q (q (q (q (w 0x59c0ed801b01dd 0x37606e816681df 0x21fc0f582b513a9 0x3b400d88c506da) (w 0x3f20b7c0ef02ce 0x5bc48d803b056a 0x10f407780ed01ba 0xd7408987be81bb)) (q (w 0x9d43df41139236 0x18c06e811306da 0x6c076810501f2 0x764078401b803a) (w 0x3dc07e801b0462 0x14c076816701de 0x18e41687a68037 0x76400e80e101e1))) (q (q (w 0x3b402980f702ce 0x6e00d87b101de 0x79c01d891b055d 0x217c0bf40538036) (w 0x14c07b839d056a 0x1eaa06ec85915be 0x6c31187bb038a 0x3f406e82310f5a)) (q (w 0x37642c8adf00a6 0x1e5c076c9eb15fd 0x33c078c7d101df 0x44206ec01b01ba) (w 0x2164029885f15be 0x7406e80e101a6 0x42c4ec87aa803b 0x3c400e87a70082)))) (q (q (q (w 0x544133401b8036 0x7614281d9021a 0x235a029c0351451 0x376339876d0c62) (w 0x37207cc5b70399 0x98440140dd8376 0x42e05980b8820b 0x2502086c56f021d)) (q (w 0xb8a088c93d00fe 0x14400941138a66 0x184c33641678166 0x15842fe8601122e) (w 0x5be0fc81f304ee 0x4720bec01b0f39 0x5342508089110e 0x106405080931482))) (q (q (w 0x2263dc8abd01a6 0x64c30c812711c1 0x1eea049c0d311ba 0x185c4c380930416) (w 0x12b43df409391ba 0x7f4013856f06e2 0x117407a88c100e2 0x19b2050c1c7006a)) (q (w 0x254c07281b90536 0x28407b8a770a76 0x27c0b184af10fe 0x29743c484f309de) (w 0x49c01a8169038e 0x243dd87ad0f86 0x24c23e80630f2e 0x5f442f801b0002))))) (q (q (q (q (w 0x184c30b800f006e 0x38415781db11ba 0x1fc43d880d30326 0xdc069819301c2) (w 0x2b4443f40378f62 0x261c22a89f1049a 0x237430c8037157a 0x3f201bc7b101a6)) (q (w 0x24b2031c03b15a2 0xb240338155024e 0xec4c388cd03b6 0x34c07e89f10082) (w 0x2b2a020c0370f62 0xdc3d880d3053e 0xb2407087aa8127 0x1ee4059809f919a))) (q (q (w 0x27a050c7b10126 0x24c3dc80f30886 0x34c42f80090082 0x1eaa020c7b10142) (w 0x10423b80938216 0x34c42f80090f62 0x28c3d5409f8f62 0xa1c47381db0112)) (q (w 0x10423b8037013e 0x62414440378f62 0x11f423b8037024e 0xde3d880d30082) (w 0x1bcc20182670225 0x71c01340418396 0x943794089870e 0xa456040258396)))) (q (q (q (w 0x27e0738029922e 0xa140da89ef1581 0x91c04f87428143 0x7cc03980671582) (w 0x2d41c381c70112 0x27e01b843d006a 0x34e11880b501f5 0x18402e817701fd)) (q (w 0x2041b883a481c3 0x3ac00480510026 0x18402e826b019e 0x60407040e588ba) (w 0xabc01e88b081c3 0x10f456089170c2e 0x41201ec2c9006e 0x344033805d1592))) (q (q (w 0x6e429d405d819e 0xa433787bb047e 0x840ed82490c46 0x261c53b82af10fe) (w 0x245c01e86170c26 0x8c43d687c31582 0x402e80fd01ee 0x245c3e140e181c2)) (q (w 0x5c4000805d10fe 0x2b0202ec0e115a2 0x1c14281d9111e 0x59c0bb801281c3) (w 0x14451589150762 0xfcc3c9401384d6 0x185c30c827b0416 0x1f0c00980eb9582))))))) (q (q (q (q (q (q (w 0x4e00d879d0002 0x17407b80b50569 0x19c13d80d113aa 0x41401b843d1582) (w 0x1c32079c035037e 0x3dc06380e504be 0x155c01a803102fe 0x1e5401b83911456)) (q (w 0xd43cb805d056e 0x43e180f3072e 0xdc21e801b0f3a 0x2c0c05c40e58f4e) (w 0x3cc44782c901ca 0x6c3ce80010f86 0x240098009006a 0xa1410f80e08027))) (q (q (w 0x6c3ce80010f86 0x28c05287aa81c3 0x33c560803b01ee 0x43e18013050e) (w 0x4e070801b0f3a 0x9ac0fe85710511 0x2b04067803b1076 0x1e7400087c3050e)) (q (w 0x6f43d540a38036 0x2b0401d883b0146 0x1e7400087c3050e 0x1eaa051c0cf0036) (w 0x2b4401d82b50886 0x1f0c00982871582 0x10f400d879d0002 0x209411c40a5806e)))) (q (q (q (w 0x10e2072c1c103fa 0x127410e80e50716 0x4741e283c90c66 0x2940bf8415105e) (w 0xec13580710146 0x11c560887115b2 0xc14380cf0442 0x6c3ce80010f86)) (q (w 0xf2a023c01301c2 0x1a1c2d88921134a 0x9c2d183830632 0x19ca051c07d00a2) (w 0x184c0a489310bf2 0x28c560891700ce 0x7cc02982c90252 0xd40df810515b2))) (q (q (w 0xe443a440538172 0x1a142ac83ed0b86 0x9ac3df8029007a 0x14c12a826d1182) (w 0xdc0bf80b900ba 0x6c3ce80010f86 0x6fc082801301c2 0xa629187a7006a)) (q (w 0x135433785f90ed9 0xb2451589bb0252 0x17456080c703a6 0x221c31a834b067e) (w 0x5fc01480b90506 0x1f0c01b8523033e 0x38400d879d0002 0xa6a014c7a7006a))))) (q (q (q (q (w 0x19c30b8931022e 0xe1c04480511582 0x38400087c302fe 0x21f40df81050026) (w 0x6c3ce810b00ba 0x42c3cb8795006a 0xa52009c0290f76 0x250443e8837070a)) (q (w 0x1eec56985710222 0x4c071812b006a 0x10f40708009037e 0x9ec58a4029806e) (w 0x188c01440539582 0x14403340298f5a 0x5fc1be89d3004e 0x41400980290906))) (q (q (w 0x11c0048035037e 0x2514018401381c2 0x444144848306fa 0x10f4071812b006a) (w 0x43e180eb006e 0x1eaa014c01b0f3a 0x24a023c0b3016a 0xd402380ff0462)) (q (w 0x164435d404795a2 0x135c16f82590282 0x1d641ab85030f92 0x58c12f86fb0e72) (w 0x13c07b8789018e 0xb843dd808900e2 0x49405c87970c4a 0xd4002825d0f5a)))) (q (q (q (w 0x157401b839100d2 0xfb400d879d0d0a 0x1440858b1480a3 0x1e9c3c78047056e) (w 0x10f40098029072e 0x1941614047806e 0x1e5c1188371035a 0x49405c8031004e)) (q (w 0x1400d879d0f5a 0x1cc3118597006a 0x7cc3dd855700f6 0x11c16485df02da) (w 0xe5c3d380350f1e 0xdc21e80130052 0x402987c2804f 0x8c2018c01b0f3a))) (q (q (w 0x4a406888ad013e 0x11e01a81f9055e 0x4a4389895314c1 0x24c418b829b0292) (w 0x34c07b81fd0286 0xa8c13c806703ae 0x1eb4092804703b6 0x186413d82830062)) (q (w 0x9c5608917007a 0x1f0c00280350052 0x4c00d879d0002 0x149c32840278bd2) (w 0x12cc3dd87c1012a 0x1fec319862503fa 0x1174118815700f6 0x1e5c18f811d093a)))))) (q (q (q (q (q (w 0x1e9c3c48317002e 0xaac41780fb01ee 0x276420a80e90422 0x2409280cf0442) (w 0xec030878f03b2 0x43e189871582 0x5e3d6801b0f3a 0x1cb41b886c30981)) (q (w 0x2abc2c0809d0a76 0x1b741c882430c62 0x8140f980b10a32 0xec0fc88a3056e) (w 0xa601b843d1582 0xc60a7818d0121 0x160407f842b0a75 0x90c11883c7155e))) (q (q (w 0x4a428c86dd0052 0x7cc03d85e90f4e 0xec0fc88a30062 0x81401b843d1582) (w 0x1e7400087c31466 0x2b42e640298036 0x24014883515a6 0x5c0fc82171146)) (q (w 0xec01b843d0f5a 0x43e189871582 0xd2a00bc01b0f3a 0x43e182211622) (w 0xa64c3801b0f3a 0x5a018c8490011 0xe244bc403d8c46 0x15c412183c70b02)))) (q (q (q (w 0x76408180a10dba 0x6c3ce80010f86 0xa400b841f130e 0x254a01ec03d0f76) (w 0x2564327864d04c6 0xc458a40478c52 0x4c0138017007a 0x122013c0f1002f)) (q (w 0x8a405b84d70b8a 0x1b943a387411402 0x1bf438187e7032a 0x2b4434283570df6) (w 0x110c07b845d02ae 0x165c2ac81d11606 0xb4c0d2825d0a46 0x74c04180030f1e))) (q (q (w 0x33c56a8789042e 0x11ec4cc4031800e 0x1f0420a882f0c52 0x189c04d87ad024a) (w 0x58c1ab86fd0fd6 0x97400087c30d0a 0x1e24003879b05a6 0x187c02387c0807b)) (q (w 0xf403182310f5a 0x1eec0e28797062e 0x2b54164831f0062 0x1c06782170556) (w 0x2b04030803b004e 0x5c00087c3006e 0x1e3c00d879d0f36 0xa1c07740278026))))) (q (q (q (q (w 0x9e00b802704f6 0x5c013822101e1 0x6c3ce80010f86 0x4ac15b8444802f) (w 0x1d3c3738391087a 0x13c0b040278da6 0x2b44337802d0102 0x18d43df888d04a6)) (q (w 0x1eea018c7c3067e 0x1e9c0188027021a 0xd413b812b004a 0x3440e981d90592) (w 0xd2c0148ac1018e 0xa0c443833b0442 0x43e18037087a 0x963df801b0f3a))) (q (q (w 0x9dc06789eb03f9 0x1f0c56082ab0076 0x15bc00d879d0002 0x14e401180fa804f) (w 0x22d44f58035056a 0x185c14389870546 0x1ba2011c037087a 0x3f403e82e30b52)) (q (w 0xb4429482e28053 0x20bc07b811d00fa 0x27ac01482b502fe 0x15c0fe8ad50f2e) (w 0x18401d8277054a 0x10f40118ac1004e 0x1e7400087c3006e 0x8e2b7801d0036)))) (q (q (q (w 0x27ac004803502dd 0x1e7400087c3042e 0xa62b7801d0036 0xc630b820b130d) (w 0x2b0401380610081 0x1e7400087c30062 0xa40ed856f0036 0x2b542d5805a807b)) (q (w 0xa9408782e30102 0x9c01d827704a6 0x1e7400087c31582 0xbac2b7801d0036) (w 0x3da00ec02903b6 0xa8c4f5803515e2 0x7430b8287130e 0x76c01e802305d6))) (q (q (w 0x99a00ec56f0052 0x261c1578a3101a2 0x1f0c3f78ac1122e 0x8e00d879d0002) (w 0xec2b087d10b99 0x9400e87bb1582 0x4ac00980170f7e 0x1f0c10b8037087a)) (q (w 0x9e00d879d0002 0x1eec013827b0b99 0xdc21e812b003a 0x4c00b87bf004a) (w 0x186c1e48130804f 0x33c4178629023a 0x28e410880090636 0x5fc00f80b90a16)))))))) (q (q (q (q (w 0x1e7400087c305de 0x1e5c0cf827b0036 0x1eec01381d90c4a 0xdc21e812b003a) (w 0x4c00b87bf004a 0xb2451f80228027 0x4e00b87bf0026 0x4159800d0f85)) (q (w 0xe5c2ef81d0801b 0x239c076401791e6 0x9d40fa8a31002e 0x1e5c006879d0196) (w 0x28fc16480130efe 0xc2458f40178f7e 0x7143dd89670037 0x9ec0a8826703ea))) (q (q (w 0xe5a00ec2c9147e 0x43e1808500be 0x21c473801d0f3a 0x54413381f50fa2) (w 0xb2400b827b044e 0x183200bc7bf147e 0x9b411d81a10466 0xa740ba819e803b)) (q (w 0x25343dd808f003a 0x239c16e82ad1506 0x7ec0fa8a310086 0x1e740658a69032e) (w 0xba41368797001a 0x1dfc3df8a3f002e 0x27ba00bc2c90026 0x4fc16e891b13d6)))) (q (q (q (w 0x142a00ec2c90332 0x67c1f4801b8036 0x4c1ce801d0f76 0x18940cc87ba803b) (w 0x4f452b804b0f2e 0x843e640238592 0x206a010c9870e86 0x841568025944a)) (q (w 0x16f43ed85bf07b6 0x15f42bf8184804f 0x1e9a013c2c9004e 0x760098023003a) (w 0xbe4013825b00d9 0x157c4328959045a 0x1e3c06487bb0b2e 0x17a44d8824b0c52))) (q (q (w 0x6a418f80010f86 0x1eb428582cf04f6 0x8e3bf879d0016 0x96c0f186610501) (w 0xbc00484110482 0x1d403c80ab129a 0x5640f982110f76 0x1f0418d81bd12a2)) (q (w 0xd2c00f87890046 0x9ec0d489170592 0x142c16780010f86 0x1dfc3ce800b0f5a) (w 0x47 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(5,5704785945),(6,4362510361),(7,14429962387),(8,8117414155484147122321),(9,153),(11,917606),(12,6641399885817031630873),(13,117110941851749),(14,1581158),(15,140202028212381),(16,8117526766916986077350),(17,58035117855573988128637001),(18,544758302676112482411371233431),(21,1044961021926989986),(22,9445881486460151152794),(24,15369576627),(34,9408979008708549451930),(37,12752167078),(38,9445818459157528182957),(44,93089501971846010809516037),(47,1148550409620963494),(53,15369412756),(68,8449568133852861366405),(69,94902964501750649171607556),(75,963858841145106578),(83,99516675235989),(84,140200685051957),(87,1053962173867958469),(92,12147916933),(93,117108861280405),(94,68614657812426118185689251),(95,42374213557372877271229908993480835169),(96,9445881512850980585650),(98,2064564),(100,1126025815219765350),(102,1044961020584534149),(110,77077876437491572830167143),(111,1062975419631042693),(115,1004424227301081185),(124,9335083949870810505349),(131,959366236768223379),(132,1148557009375559900),(138,125905893875848),(143,1126006022332702890),(144,140204712902849),(147,13423403111),(148,1080992018976014439),(149,14362927207),(150,75566608541068284113764454),(151,1053967672365301863),(152,1053967672365326439),(153,1144046262787883111),(154,1071984267951915110),(156,1080995317913337959),(158,15638012006),(163,2064596),(168,11946737823),(175,71333744647247421903085701),(178,53801885008857803241857072),(181,106114550341789),(185,106113677910112),(189,7268809889846318481541),(193,106113677795424),(195,5940563246247708852321),(200,1474685),(205,106115020202147),(206,128654404575399),(207,1736805),(211,1139539912435318886),(212,12752142438),(213,1067478471247413351),(215,5192925808548235067928442960199783),(219,77682892889250832248914078),(220,1080995318114664551),(228,125359560679527),(229,1085478024404041873),(231,693275741697817796392014520342),(240,17249050865),(256,9335047902930306203808),(258,17114292390),(259,118210453454992),(261,125909249630341),(262,103366241058979),(263,71032730632416633300484259),(264,12148048020),(265,564567156693471053442960220256),(269,869285998554652805),(273,119311307448416),(274,141304224292960),(275,11946606694),(277,141304358510688),(278,139103053717600),(279,76473007546184552854880396),(282,6369142134200515191263295030386714),(285,141303418986592),(286,139101174464608),(288,140202699579488),(290,122610244640864),(294,122609976205408),(295,871548477969045276132028710937),(301,119311441764448),(305,139103053766752),(307,16174686366),(312,9445818464105129156753),(318,9445723876418527690848),(319,9445732885816805687392),(320,9445732883617782431840),(325,1004422578033639521),(326,95668317438089),(330,1080978823225409633),(331,941364485729419361),(334,977398780306587745),(344,977397680794959969),(350,8117526774615044055188),(351,12148056189),(354,869290396399829088),(356,1368166),(357,1148550409084190908),(362,16980599013),(363,139101174407332),(370,1153060609002873052),(371,106114550341728),(376,1139539913710534820),(377,106114013454483),(378,1080978822957408400),(380,9445872513899808071776),(381,139654083911777),(403,2064612),(421,140200283357350),(433,1157531219052994710),(470,69218936178218855010959522),(500,1867956),(636,139100771754132),(645,14295728309),(664,70428046519326764671738004),(709,75868766168444007664091299),(732,1126025815018324131),(739,14429962372),(757,316951037621289730848450134096),(850,8744815141316982169778),(855,3547417),(878,8449410519962276364451),(884,2064437),(888,3547445),(892,3547451),(901,14093889002892973367358),(907,1031441426414936227),(933,3449191),(938,1067470223769706644),(942,140200283291802),(943,1126029114828538034),(948,11879686302),(949,309519165960682791220285775897),(950,140203706269883),(952,1736829),(972,140204712665276),(981,1736884),(1000,12148056210),(1005,139103926198485),(1014,107901352059856588154208288),(1028,3383679),(1029,8707894651364685676677),(1044,14093889002892771991639),(1061,990912329042010260),(1064,12953460894),(1066,118209178165392),(1067,12819243169),(1069,1153061709118554305),(1074,18777536198219978401174215792364224537),(1077,12148056149),(1091,17114292374),(1106,13208440776058035019814),(1111,1062978720045375689),(1114,1044961022799683717),(1127,117659892211864),(1132,1556643),(1139,14429765779),(1151,1153060605781328045),(1154,1044945626281066641),(1163,17114325136),(1164,9445881515600564961454),(1165,12953575568),(1170,581889249377378466800635969682),(1175,1153061708447334590),(1176,140754602434719),(1177,118210252128415),(1179,1148550409084076192),(1182,125907571703941),(1184,1031438677367636101),(1185,1724930340235698246),(1189,963857191877664917),(1190,963868187933474965),(1193,139104127590618),(1196,141304359002208),(1200,14093889002892973367390),(1202,9335178527112722612397),(1214,1148542164492017842),(1215,140200686010518),(1219,1466500),(1227,5071142201107727433211534411808914),(1232,272378244514514779922241994774),(1234,9445872506202085826686),(1235,117110136389781),(1248,9482702919763586662558),(1267,139104396091610),(1269,15369281682),(1279,106114550227088),(1281,2576145825246207174060566898851862),(1287,7121298999746992914589),(1288,66497856833787026402918545),(1289,1867901),(1295,140199679221907),(1298,990909029164441747),(1305,17114218671),(1306,72544109330914749225156772),(1307,68916741670855888258367620),(1316,4685981958111478079561),(1325,552159947833489232699107115088),(1326,999917328065257639),(1331,139103590424757),(1334,12953542822),(1338,121504357056540),(1345,127557375934609),(1347,990910679573217413),(1354,140202900865211),(1357,6641530511650326749316),(1367,1148547112965390514),(1385,7969898772229077925988),(1389,1153061708313092311),(1407,1867829),(1411,9224444023324234522794),(1418,1474645),(1420,2892061),(1423,2064485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1453688 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8c3d3813d1209 0x9ec0d489170592 0x8e3ce80010f86 0x2bc4e085bf1349) (w 0xaf4512813506ee 0xa4c04781a70fb6 0x409e8a350fa2 0xf6c01240278f3a)) (q (w 0x9fc09685bf0482 0x21944ac822d05f2 0x165c01387a70abe 0xc6c31480c90f76) (w 0x1da442b807f0f1e 0x245c167802304aa 0x544519834b063e 0x9ec11381a90a16))) (q (q (w 0x1f0c3d68797003e 0x1e74000800b001a 0xb2400b85e9003a 0x84a00bc0130efe) (w 0x8b404782f90eaa 0x21943e8829312b2 0x1eec0948597146a 0x17a41678a33073a)) (q (w 0xc7c15680170aba 0xc6c314878f0552 0x2c3d6801f0a16 0x343cb827b0696) (w 0x43e180130efe 0x10442dc401d8f3a 0x74035894d134e 0xd2c3b4831b0c52)))) (q (q (q (w 0x1f0c00f825502a2 0x1e5c285827b0002 0x1e7400587ad001a 0x84200ec0130efe) (w 0x7640f28023934e 0x7413387be804b 0x1e5c13d802502a2 0x1e74005800d0f5a)) (q (w 0x54200ec0130efe 0xb5c0a3402784f6 0x214401381e5004a 0x54c0904027803a) (w 0x8b43d6402992fe 0x31c0a989a104fe 0xbe49987b10556 0xbd420585b50a79))) (q (q (w 0x5cc31287bb005e 0x1f0c52485c9044a 0x24cc3d886e90052 0x1efc2ae8337073a) (w 0xbd4245827c8053 0x14dc29c88b50c92 0x8940b986250f76 0x1efc1ce8a49047a)) (q (w 0x14dc57f402f887a 0xd6345885b0372 0xac431288b50f75 0x1ec422b845b049a) (w 0x49c01a87c3005e 0x261c15186e9073a 0xa430b86130c32 0x21440e981e503da))))) (q (q (q (q (w 0xa613a827304ca 0x9fc140822d0915 0x102c2da853a805f 0x1eec4f5802f05ea) (w 0x1f0c52482250c4a 0xe7430b86e90242 0x5140a887b10f7e 0xbcc15780d902a6)) (q (w 0xcdc01387970052 0x7413a885104e6 0x54200ec0170026 0x1874013c7bb0062) (w 0x88c3b840298f82 0x17bc3ac88091052 0x1eec569894107ca 0x7ac151800902ca))) (q (q (w 0x1ec4095802903b2 0x214412a80d501b2 0x1724134878f0b32 0x1f0413a87bf0cee) (w 0xcdc01882aa8053 0x21440148b1f0f76 0x246414a822a8053 0xaac1dd815307ae)) (q (w 0xc41bf80df0256 0x27fc0048039075a 0x7b4509833711b2 0x9943e0827503ca) (w 0x312017c85104e6 0xa43e1802f0096 0xb5a014c851066e 0x1894013402f8fa2)))) (q (q (q (w 0x2144179802f0f2e 0x5c00e87a70052 0x98c0a584a6804f 0x185414a82450556) (w 0x4ac1dd85b512a6 0xb541bf80df0416 0xbe19b83ad0062 0x1eec01789ff0011)) (q (w 0x7b416b87970c4a 0x9c0ec81eb03ca 0x214413282730052 0x743d3801704ea) (w 0x15c40e28a34804f 0x147c3ed80bc8053 0x11d420880450c36 0x2ac4a689a70232))) (q (q (w 0x9ec1a58151003e 0x1a143f6402f8c52 0xefc1b882230a4a 0x1f44473812b0776) (w 0xbc14c81a503de 0xa43dd85970ab2 0x56c3c7807700fe 0x1da4033831f0636)) (q (w 0xd2c3c482cf0f7e 0x17c51981510552 0x9ec012801f0a16 0x343e187ad0f2e) (w 0x9c3ce80010016 0x1dfc12a801d0f4e 0x19aa00ec0170026 0x14c411686470516)))))) (q (q (q (q (q (w 0x4c41e383c90b06 0x239c20a86290c36 0x7143e882930636 0xfc0f981fb037a) (w 0x5c102815100ce 0x1eb4285801f003a 0x1f0c13d8a330016 0x1e7400687970002)) (q (w 0x19ca012c0130efe 0xa9406b80c1036e 0xf242c1811d020e 0x18a427c861b0262) (w 0x9e20a801f04f6 0x2a5404681c90eb9 0x1054013831b110e 0x5c0e287d10526))) (q (q (w 0x142c00087c3003e 0x2c3d6800d0f2e 0x6f4009877f0f3a 0x2e414c8009143e) (w 0x43e181d9134e 0x1e5c13d800b0f5a 0x4c3bf879d001a 0x25640d582f8804f)) (q (w 0x28dc314829d0c36 0x6cc18d88e7082a 0x7143e882930386 0x7c13d8017037a) (w 0x81400587ad0a16 0x4c3bf800d0f2e 0x943ce80010f86 0x279c0844029804e)))) (q (q (q (w 0x146428f81290fb6 0x104431480450c36 0x17d456d83ca805f 0x147c11c85b30bfe) (w 0x198413840318392 0x25f410783cb0cce 0x7d409480310c36 0xf2a018c1f300de)) (q (w 0x2abc28c871712fa 0x1044017831b0062 0x2ac4a689a70232 0x19c01481f50422) (w 0x8140a882a9004a 0x7c2858a33004e 0x1f0c3d6879704f6 0x1e74000800b001a))) (q (q (w 0x7400b80130efe 0x147c2c5861a8003 0x2c20880c28017 0xc9c36e82190532) (w 0xcd40cd820d060e 0x9ec536804b119e 0x4c002800705ae 0x239c4a640058002)) (q (w 0x9ec05380150186 0x7cc00282990046 0x1613d801d0026 0x6c3d6400790d6) (w 0x140e287bb000e 0x1c2c3e140058002 0x10d2003c31f0672 0x642005ca871536))))) (q (q (q (q (w 0x250c32f400d800a 0x2bfa00ac3910b92 0x1ec400a87bf05ca 0x1e9c22e825b09aa) (w 0x1e401f827d04fe 0xbe200ac22d0f86 0x18943dd82d50a5e 0x89400a81f303f6)) (q (w 0xce448d831f0306 0x26402c808a8037 0x45405d401f85b2 0x5e409b801100de) (w 0x7c3c48a75061a 0x189415d87bb0202 0xc7c3e0841f05b2 0xcbc3cd891b00d2))) (q (q (w 0x133c0bc8a108023 0x16dc11b401f8616 0xa4431281a50f76 0x40400f87890132) (w 0xc2c15c82bb03fe 0x4040d88234804b 0x15409d801f0176 0xb6c3c48a7502f2)) (q (w 0x443c7830b004a 0x1c3bd86f10df2 0x107c3df82fb0032 0x1f0c48d831f0f82) (w 0x1e5c197879b0672 0x16a4541860c800f 0x78431287bb0ade 0x1e5c48d801b000e)))) (q (q (q (w 0x8941b640118f82 0x27ac10d401b8306 0x2bfc1548287130e 0x7e3bf80110f2e) (w 0x84005837d0539 0xd9c1008225061a 0x1864157809706da 0x8b2012c987050e)) (q (w 0x8410084cf030e 0x261c01280d902f6 0x7c1548287050a 0x343e08011055e) (w 0x7400b80130efe 0x8ba006c0050002 0x343d540118616 0xb141b64005800a))) (q (q (w 0x7f2006c2250036 0x104c30d85270a52 0x1eec16a864b12a6 0xa7c48d8625002a) (w 0x8b400682e7063e 0x2a006c1db044a 0xdec15585c7053a 0x14dc29e8617070e)) (q (w 0xaac2958a248017 0x2c4f582870c36 0x31c35781ce8017 0x185c2a182ab0ea2) (w 0x1ec42e383870a76 0x15c43d384711492 0x1914005855703d2 0x1e5c0e9820106da))))))) (q (q (q (q (q (q (w 0x6458a87ad0b92 0x2e16a87890efe 0x17ac30d84d514b9 0x1f6c325858f0a4e) (w 0x1ec42e3838705e2 0x1e9c0938a4907da 0x17242ab81e90ae2 0xa340fe401585aa)) (q (w 0x186c1558529028a 0x1f6a00cc2d50056 0x64325801b960e 0x76c0058365002a) (w 0xb5458a87ad03b2 0xb5400d86508017 0xa7452d8a5c802b 0x49c219861b07da))) (q (q (w 0x15c429685270f4e 0x163c32180190aae 0x2c1b38369002a 0x85431287bb05aa) (w 0x1eb42e481d903b6 0x93a005c797162a 0x12a43d881231632 0x1a9400186510b8e)) (q (w 0x4040a1819d124a 0xbdc1638367023e 0x1e240ae82830c5e 0x27ac4a9880a8007) (w 0x105420987bb0012 0xc00586250c2a 0x1dfc3c4809905da 0x2c543d6879703b2)))) (q (q (q (w 0xc3450740038f1e 0x3400382fb0006 0x1f0c3d687970efe 0x6443e081330f7e) (w 0xaaa001c1db162a 0x186420a8411012e 0x1d2c3ba89608017 0x1e9c49e87bb114a)) (q (w 0x7400b8a4909b6 0x186a006c00503a6 0x57c008863f0356 0x6fc185820700e2) (w 0x189407c87ba8023 0x343d880110c2e 0x7458a87ad03b2 0x4185823d002e))) (q (q (w 0x1f6a006c797000a 0xb542db8965115e 0x280c06383628023 0x119c3d380110f76) (w 0x261c2e387b11492 0x23fc1b3800b001a 0xc2c11e800705f6 0x1efc0c887c10006)) (q (w 0x2c543d681d30efe 0x5c00e8001000a 0xdb2001c7c30026 0x3611d800785ce) (w 0x171c09581cb13fd 0x2c543d6837b03b6 0x460ec893d0012 0x72c1e084750255))))) (q (q (q (q (w 0x4448d803f0806 0x15bc58a87ad06f6 0xb943af87da8023 0x105437481e105aa) (w 0xa7c48d80cd0012 0x15bc3d6879703b2 0x6ba004cb1507d2 0x1ba40f0836d00fa)) (q (w 0x132c14b40158ade 0x1ba40f082e5035e 0x44004800d002a 0x76c00183e90ade) (w 0x1458a87ad0f2e 0xe00b801d0002 0x16a42948a950639 0x15bc026860d03fa))) (q (q (w 0x19c03e807515fe 0x24dc0b5800b1262 0x1a3c19c82cb03b6 0x263cb8b150f5a) (w 0x254c09c85830a75 0x1eec42d81c7070e 0xb418e86250c52 0xdb4277816b0236)) (q (w 0x3c2e38797125e 0x1894569400b8672 0x221c3d38451089a 0x1e5c3c4831d0ed6) (w 0x363c787c10b32 0x2ec02780891425 0xf244cb40118066 0x18d43b680dd0272)))) (q (q (q (w 0x4418e800d0506 0x2c345822b0f82 0x1e5c05481d903b6 0xcc030800f0f7e) (w 0x1ba2005c3390b8e 0x2e3cb800b0616 0x1e5c00587990dd1 0x115423a81268017)) (q (w 0x19c42a84f308b6 0x2e0ed84110016 0x363cb81210dd1 0x1ba2007c0010006) (w 0x3c0a4836d0d16 0xce43cb81db00ce 0x7400080050006 0xa7449e8a12801f))) (q (q (w 0x104c4bf8987150e 0x4e442d868b0f82 0x4631981db0792 0x2894097837b0539) (w 0x18cc1e480bf1096 0x4415180db1296 0x39c14583c90272 0x18419c81d903b6)) (q (w 0x1e11580068023 0x3c00380110019 0xc19c80090016 0x4c3bf8b150f5a) (w 0x76c000801d002e 0x8c3b84003800a 0x1eec285819e800f 0x1f02004ca670612)))))) (q (w 0x1f040038009057e 0x140ec80010012 0x6 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h58 h60 h91 h92 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s1453688 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1025,Z2055,Z2903⟩,⟨Z386,(R u121 Z1271 121),Z2262,Z3279⟩,⟨Z599,Z1535,Z2458,Z3617⟩,⟨Z803,Z1755,(R u101 Z2736 101),Z3961⟩⟩,⟨⟨(R u65 Z69 65),Z1079,(R Z2139 u41 41),(R u58 (R u57 Z2953 57) 58)⟩,⟨Z467,(R u91 Z1379 91),(R u101 Z2317 101),Z3317⟩,⟨Z652,Z1555,(R Z2537 u97 97),Z3708⟩,⟨(R u65 Z856 65),Z1825,Z2781,Z4106⟩⟩,⟨⟨(R u84 Z187 84),Z1151,(R (R Z2191 u41 41) u59 59),Z3194⟩,⟨Z487,Z1476,Z2366,Z3390⟩,⟨(R u7 Z725 7),(R u91 Z1597 91),(R (R Z2615 u49 49) u59 59),Z3762⟩,⟨(R u84 Z903 84),Z1870,Z2805,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z1209 84),Z2225,Z3241⟩,⟨Z568,Z1511,(R Z2408 u39 39),Z3501⟩,⟨Z773,Z1641,Z2674,Z3831⟩,⟨(R u91 Z958 91),(R u101 Z1940 101),(R Z2855 u103 103),(R u91 Z958 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1046 u5 5),(R Z2059 u103 103),Z2909⟩,⟨(R u65 Z418 65),(R u121 Z1279 121),(R Z2272 u124 124),Z3293⟩,⟨(R Z621 u5 5),Z1539,Z2482,Z3633⟩,⟨Z807,(R Z1760 u97 97),(R u101 Z2745 101),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨Z141,Z1102,Z2150,(R u121 Z3132 121)⟩,⟨Z473,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2329,Z3324⟩,⟨Z686,Z1563,Z2574,Z3716⟩,⟨Z871,Z1847,Z2790,Z4132⟩⟩,⟨⟨Z264,(R u71 Z1167 71),(R (R Z2196 u41 41) u59 59),Z3204⟩,⟨Z497,Z1497,Z2371,Z3427⟩,⟨(R u71 Z740 71),Z1607,(R (R Z2620 u49 49) u59 59),Z3784⟩,⟨Z907,(R u101 Z1901 101),Z2811,Z907⟩⟩,⟨⟨Z334,(R u84 Z1219 84),Z2232,Z3257⟩,⟨Z574,Z1515,Z2414,Z3545⟩,⟨Z785,(R Z1654 u92 92),(R u84 Z2680 84),Z3868⟩,⟨(R u84 Z1000 84),Z2023,Z2859,(R u84 Z1000 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1058,(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨(R u65 Z431 65),(R Z1309 u25 25),Z2276,Z3300⟩,⟨Z631,Z1544,Z2486,Z3656⟩,⟨Z811,Z1773,Z2757,Z4018⟩⟩,⟨⟨Z178,Z1119,Z2161,(R u121 Z3142 121)⟩,⟨Z479,(R (R u91 Z1393 91) u123 123),Z2344,Z3351⟩,⟨Z698,Z1581,Z2583,Z3746⟩,⟨(R u84 Z891 84),Z1856,Z2794,(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨Z285,(R u71 Z1175 71),Z2214,(R Z3209 u122 122)⟩,⟨(R u91 Z525 91),Z1501,Z2375,Z3437⟩,⟨(R u71 Z748 71),Z1627,(R Z2644 u123 123),Z3792⟩,⟨Z915,(R u37 Z1912 37),Z2824,Z915⟩⟩,⟨⟨(R u71 Z362 71),Z1224,Z2241,(R Z3262 u123 123)⟩,⟨Z581,Z1519,Z2424,Z3570⟩,⟨Z791,Z1712,(R u84 Z2689 84),Z3881⟩,⟨(R u84 Z1012 84),Z2030,Z2884,(R u84 Z1012 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1073 u69 69),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨Z452,(R (R Z1338 u92 92) u122 122),(R u101 Z2307 101),Z3310⟩,⟨(R Z646 u69 69),Z1549,(R u121 Z2523 121),Z3668⟩,⟨(R u65 Z845 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2768,Z4050⟩⟩,⟨⟨(R u84 Z183 84),Z1125,(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨Z483,(R (R Z1469 u25 25) u61 61),Z2358,Z3382⟩,⟨Z703,(R u91 Z1586 91),(R Z2591 u122 122),Z3758⟩,⟨Z897,Z1866,Z2798,Z4154⟩⟩,⟨⟨Z293,Z1186,(R Z2221 u123 123),(R (R Z3233 u59 59) u61 61)⟩,⟨(R u91 Z538 91),Z1505,Z2385,Z3458⟩,⟨Z759,Z1631,Z2648,Z3826⟩,⟨(R u91 (R u84 Z945 84) 91),(R u101 Z1936 101),Z2843,(R u91 (R u84 Z945 84) 91)⟩⟩,⟨⟨(R u71 Z367 71),Z1232,Z2254,Z3272⟩,⟨(R Z595 u92 92),Z1531,(R Z2433 u103 103),Z3596⟩,⟨Z798,Z1751,(R u37 Z2716 37),Z3885⟩,⟨(R (R u84 Z1020 84) u92 92),Z2051,Z2890,(R (R u84 Z1020 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1028,Z2056,Z2906⟩,⟨Z387,(R u121 (R u91 Z1274 91) 121),Z2264,Z3280⟩,⟨Z602,Z1536,Z2460,Z3618⟩,⟨Z804,Z1756,(R u101 Z2738 101),Z3962⟩⟩,⟨⟨(R u65 Z70 65),Z1092,Z2144,(R u58 (R u57 Z2954 57) 58)⟩,⟨Z469,(R u91 Z1381 91),(R u101 Z2320 101),Z3319⟩,⟨Z675,Z1556,Z2541,Z3710⟩,⟨Z859,Z1834,Z2783,Z4108⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1158 71),(R (R Z2193 u41 41) u59 59),Z3198⟩,⟨Z488,Z1494,Z2367,Z3395⟩,⟨(R u71 Z733 71),(R u91 Z1598 91),(R (R Z2616 u49 49) u59 59),Z3763⟩,⟨(R u84 Z904 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2806,(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z321 71),Z1212,Z2227,Z3246⟩,⟨Z569,Z1512,Z2409,Z3524⟩,⟨Z774,Z1642,Z2676,Z3854⟩,⟨(R u91 Z961 91),Z1957,(R Z2856 u103 103),(R u91 Z961 91)⟩⟩⟩,⟨⟨⟨Z35,Z1051,(R Z2060 u103 103),Z2910⟩,⟨(R u65 Z422 65),(R u121 Z1280 121),(R Z2273 u124 124),Z3294⟩,⟨Z626,Z1541,Z2483,Z3645⟩,⟨Z808,(R Z1761 u97 97),(R u101 Z2746 101),Z3999⟩⟩,⟨⟨Z156,Z1106,Z2152,(R u121 Z3136 121)⟩,⟨Z476,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2333,Z3325⟩,⟨Z688,Z1568,Z2577,Z3719⟩,⟨Z881,Z1849,Z2791,Z4134⟩⟩,⟨⟨Z267,(R u71 Z1169 71),Z2200,(R Z3205 u122 122)⟩,⟨Z500,Z1498,Z2372,Z3432⟩,⟨(R u71 Z742 71),Z1611,Z2621,Z3787⟩,⟨Z908,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2813,Z908⟩⟩,⟨⟨(R u7 Z341 7),(R u84 Z1220 84),Z2234,(R Z3258 u123 123)⟩,⟨Z576,Z1516,Z2415,Z3563⟩,⟨Z787,(R Z1655 u92 92),(R u84 Z2683 84),Z3874⟩,⟨(R u84 Z1002 84),Z2025,Z2880,(R u84 Z1002 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1060,(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨Z436,Z1331,(R u37 Z2278 37),Z3304⟩,⟨Z632,Z1545,Z2487,Z3663⟩,⟨(R u1 Z817 1),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2760,Z4025⟩⟩,⟨⟨(R u84 Z179 84),Z1120,(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨Z480,Z1406,Z2345,Z3352⟩,⟨Z700,Z1582,Z2586,Z3753⟩,⟨(R u84 Z892 84),Z1858,Z2795,Z4147⟩⟩,⟨⟨Z286,Z1177,(R Z2217 u123 123),(R Z3210 u122 122)⟩,⟨(R u91 Z529 91),Z1502,Z2377,Z3439⟩,⟨(R u71 Z749 71),Z1628,(R Z2645 u123 123),Z3806⟩,⟨Z917,(R u101 Z1932 101),Z2834,Z917⟩⟩,⟨⟨(R u71 Z363 71),(R u84 Z1225 84),Z2250,(R Z3263 u123 123)⟩,⟨Z583,Z1520,Z2427,Z3586⟩,⟨Z794,Z1726,(R u84 Z2692 84),Z3882⟩,⟨(R (R u84 Z1017 84) u92 92),Z2031,Z2885,(R (R u84 Z1017 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1074 u69 69),(R u121 Z2109 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z453,(R Z1339 u122 122),(R u101 Z2310 101),(R Z3311 u124 124)⟩,⟨(R Z647 u69 69),Z1550,(R u121 Z2525 121),Z3689⟩,⟨(R u65 Z847 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2769,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u84 Z184 84),Z1127,(R Z2169 u122 122),Z3158⟩,⟨Z484,(R (R Z1470 u25 25) u61 61),Z2361,Z3384⟩,⟨Z704,(R u91 Z1590 91),(R Z2592 u122 122),Z3759⟩,⟨Z899,Z1867,Z2799,(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R Z298 u69 69),Z1196,(R Z2222 u123 123),(R (R Z3234 u59 59) u61 61)⟩,⟨(R Z541 u67 67),Z1506,Z2388,Z3477⟩,⟨Z770,Z1632,Z2650,Z3827⟩,⟨(R u91 (R u84 Z948 84) 91),(R u101 Z1937 101),Z2847,(R u91 (R u84 Z948 84) 91)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 (R u91 Z1265 91) 121),Z2256,Z3273⟩,⟨(R Z596 u92 92),Z1532,Z2435,Z3614⟩,⟨Z799,Z1752,(R (R Z2722 u49 49) u61 61),Z3886⟩,⟨(R (R u84 Z1021 84) u92 92),Z2052,Z2891,(R (R u84 Z1021 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1032,Z2057,Z2907⟩,⟨(R u1 Z398 1),(R u121 (R u91 Z1276 91) 121),Z2267,Z3284⟩,⟨Z605,Z1537,Z2461,Z3619⟩,⟨Z805,Z1757,(R u101 Z2740 101),Z3964⟩⟩,⟨⟨(R u65 Z71 65),Z1095,Z2145,(R u58 (R u57 Z2955 57) 58)⟩,⟨Z470,(R u91 Z1384 91),(R u101 Z2322 101),Z3321⟩,⟨Z678,Z1557,(R Z2564 u49 49),Z3712⟩,⟨Z864,Z1839,Z2784,Z4110⟩⟩,⟨⟨Z247,(R u71 Z1163 71),(R (R Z2194 u41 41) u59 59),Z3199⟩,⟨Z491,Z1495,Z2368,Z3397⟩,⟨(R u71 Z736 71),Z1603,(R (R Z2618 u49 49) u59 59),Z3764⟩,⟨(R u84 Z905 84),(R u101 Z1891 101),Z2807,(R u84 Z905 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z1213 84),Z2228,Z3247⟩,⟨Z572,Z1513,Z2411,Z3528⟩,⟨Z776,Z1648,(R u84 Z2677 84),Z3861⟩,⟨(R u84 Z997 84),Z2011,(R Z2857 u103 103),(R u84 Z997 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1054,(R Z2061 u103 103),Z2911⟩,⟨(R u65 Z424 65),Z1288,(R Z2274 u124 124),Z3298⟩,⟨Z628,Z1542,Z2484,Z3652⟩,⟨Z809,(R Z1763 u97 97),Z2748,Z4001⟩⟩,⟨⟨Z159,Z1109,Z2154,(R u121 Z3137 121)⟩,⟨Z477,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2340,Z3328⟩,⟨Z690,Z1569,Z2579,Z3721⟩,⟨Z882,Z1852,Z2792,(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1171 71),Z2203,(R Z3206 u122 122)⟩,⟨(R (R Z519 u3 3) u27 27),Z1499,Z2373,Z3433⟩,⟨(R u71 Z745 71),Z1612,Z2632,Z3789⟩,⟨Z909,Z1905,Z2815,Z909⟩⟩,⟨⟨Z360,(R u84 Z1221 84),Z2236,(R Z3259 u123 123)⟩,⟨Z577,Z1517,Z2418,Z3564⟩,⟨Z788,(R Z1657 u92 92),Z2685,Z3875⟩,⟨(R u84 Z1003 84),Z2028,Z2881,(R u84 Z1003 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1070 u69 69),(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨Z440,(R (R Z1336 u92 92) u122 122),(R u37 Z2291 37),Z3305⟩,⟨Z635,Z1546,(R u121 Z2516 121),Z3665⟩,⟨(R (R Z833 u25 25) u49 49),Z1799,Z2764,Z4028⟩⟩,⟨⟨(R u84 Z181 84),Z1123,(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨Z481,(R (R (R Z1418 u20 20) u27 27) u60 60),Z2354,Z3353⟩,⟨Z701,(R u91 Z1584 91),(R Z2588 u122 122),Z3756⟩,⟨(R u84 Z894 84),Z1859,Z2796,(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨Z287,Z1182,(R Z2219 u123 123),Z3211⟩,⟨(R u91 Z531 91),Z1503,Z2382,Z3445⟩,⟨(R u71 Z751 71),Z1629,(R Z2646 u123 123),Z3808⟩,⟨Z930,(R u101 Z1933 101),Z2837,Z930⟩⟩,⟨⟨(R u71 Z365 71),(R u84 Z1226 84),Z2251,Z3264⟩,⟨Z585,Z1529,(R Z2430 u103 103),Z3589⟩,⟨Z795,(R Z1735 u33 33),(R Z2694 u124 124),Z3883⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2034 u39 39),Z2886,(R (R u84 Z1018 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1075 u69 69),(R Z2112 u97 97),(R u58 (R u57 Z2951 57) 58)⟩,⟨Z454,(R (R Z1340 u92 92) u122 122),(R u101 Z2311 101),(R Z3315 u124 124)⟩,⟨(R Z649 u69 69),Z1551,(R u121 Z2529 121),Z3690⟩,⟨(R u65 Z849 65),Z1818,Z2772,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z185,Z1128,Z2170,(R Z3182 u61 61)⟩,⟨Z485,(R (R Z1473 u25 25) u61 61),Z2362,Z3385⟩,⟨(R u7 Z716 7),(R u91 Z1591 91),(R Z2593 u122 122),Z3760⟩,⟨(R u84 Z901 84),Z1868,Z2801,(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),Z1197,Z2223,(R Z3236 u59 59)⟩,⟨Z546,Z1507,Z2392,Z3488⟩,⟨Z771,Z1634,Z2653,Z3829⟩,⟨(R u84 Z950 84),(R u101 Z1938 101),Z2850,(R u84 Z950 84)⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z1268 121),Z2258,Z3274⟩,⟨(R Z597 u92 92),Z1533,Z2456,Z3615⟩,⟨Z801,Z1753,(R u101 Z2729 101),Z3948⟩,⟨(R (R u84 Z1022 84) u92 92),Z2053,Z2892,(R (R u84 Z1022 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1034,(R Z2058 u103 103),Z2908⟩,⟨(R u65 Z415 65),(R u121 (R u91 Z1277 91) 121),(R Z2270 u124 124),Z3292⟩,⟨Z609,Z1538,Z2478,Z3620⟩,⟨Z806,Z1758,(R u101 Z2742 101),Z3965⟩⟩,⟨⟨Z87,Z1098,Z2148,(R u58 (R u57 Z2956 57) 58)⟩,⟨Z472,(R (R u91 Z1388 91) u92 92),Z2325,Z3322⟩,⟨Z681,Z1562,Z2568,Z3715⟩,⟨Z869,Z1846,Z2788,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z261,(R u71 Z1165 71),(R Z2195 u59 59),Z3200⟩,⟨Z493,Z1496,Z2369,Z3424⟩,⟨(R u71 Z739 71),Z1606,(R Z2619 u59 59),Z3776⟩,⟨(R u84 Z906 84),(R u101 Z1892 101),Z2808,(R u84 Z906 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u84 Z1215 84),Z2230,Z3252⟩,⟨Z573,Z1514,Z2412,Z3540⟩,⟨Z777,(R Z1653 u92 92),Z2679,Z3866⟩,⟨(R u84 Z999 84),Z2022,(R Z2858 u103 103),(R u84 Z999 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1056,(R Z2062 u103 103),(R u121 Z2939 121)⟩,⟨(R u65 Z428 65),(R u58 Z1308 58),(R Z2275 u124 124),Z3299⟩,⟨Z629,Z1543,Z2485,Z3654⟩,⟨Z810,Z1765,Z2753,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1111,Z2158,(R u121 Z3138 121)⟩,⟨Z478,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2342,Z3339⟩,⟨Z694,(R u91 Z1580 91),Z2580,Z3722⟩,⟨(R Z887 u20 20),Z1855,Z2793,Z4141⟩⟩,⟨⟨Z284,(R u71 Z1172 71),Z2207,(R Z3207 u122 122)⟩,⟨(R u91 Z522 91),Z1500,Z2374,Z3434⟩,⟨(R u71 Z746 71),Z1613,(R Z2642 u123 123),Z3791⟩,⟨Z910,(R u37 Z1907 37),Z2817,Z910⟩⟩,⟨⟨(R u71 Z361 71),Z1222,Z2238,(R Z3260 u123 123)⟩,⟨Z579,Z1518,Z2420,Z3569⟩,⟨Z790,(R Z1658 u92 92),(R u84 Z2686 84),Z3880⟩,⟨(R u84 Z1009 84),Z2029,Z2883,(R u84 Z1009 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1072 u69 69),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨Z443,(R (R Z1337 u92 92) u122 122),(R u101 Z2304 101),Z3306⟩,⟨Z644,Z1547,(R u121 Z2519 121),Z3666⟩,⟨(R u65 Z840 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2766,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z182,Z1124,(R Z2167 u122 122),(R u121 Z3149 121)⟩,⟨Z482,Z1447,Z2356,Z3373⟩,⟨Z702,(R u91 Z1585 91),(R Z2589 u122 122),Z3757⟩,⟨Z895,Z1865,Z2797,Z4153⟩⟩,⟨⟨Z290,Z1184,(R Z2220 u123 123),(R (R Z3232 u59 59) u61 61)⟩,⟨(R u91 Z535 91),Z1504,Z2383,Z3452⟩,⟨Z758,Z1630,Z2647,Z3823⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u101 Z1934 101),Z2841,(R (R (R Z938 u3 3) u20 20) u27 27)⟩⟩,⟨⟨(R u71 Z366 71),(R u84 Z1227 84),Z2253,Z3266⟩,⟨(R Z593 u92 92),Z1530,(R Z2432 u103 103),Z3591⟩,⟨Z796,Z1749,Z2700,Z3884⟩,⟨(R u84 Z1019 84),Z2048,Z2888,(R u84 Z1019 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1076,Z2117,(R u58 (R u57 Z2952 57) 58)⟩,⟨Z459,(R u91 Z1378 91),(R u101 Z2316 101),(R Z3316 u124 124)⟩,⟨(R Z651 u69 69),Z1553,(R u121 Z2532 121),Z3707⟩,⟨(R u65 Z853 65),Z1822,Z2780,Z4105⟩⟩,⟨⟨(R u84 Z186 84),(R u7 Z1145 7),Z2188,Z3186⟩,⟨Z486,Z1475,Z2365,Z3386⟩,⟨(R u7 Z720 7),(R u91 Z1592 91),Z2594,Z3761⟩,⟨(R u84 Z902 84),Z1869,Z2802,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1203 u20 20),Z2224,(R (R Z3237 u59 59) u61 61)⟩,⟨Z567,Z1508,Z2394,Z3500⟩,⟨Z772,Z1636,Z2659,Z3830⟩,⟨(R u91 (R u84 Z952 84) 91),(R u101 Z1939 101),(R Z2853 u103 103),(R u91 (R u84 Z952 84) 91)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1270 121),Z2260,Z3278⟩,⟨(R Z598 u92 92),Z1534,Z2457,Z3616⟩,⟨Z802,Z1754,(R u101 Z2732 101),(R (R Z3957 u60 60) u124 124)⟩,⟨Z1023,Z2054,Z2896,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
