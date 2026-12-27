import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2478369 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 96716463925156082222497824) (lf 69826438291503) (lf 136352864600136)) (node (lf 6789122479188201341064) (lf 14027432137) (lf 141304224768237) (lf 6789122479188201341064)) (node (lf 127555698294920) (lf 136903762026649) (lf 3375413) (lf 127555698294920)) (node (lf 136902151184565) (lf 15772475619) (lf 98966515908636) (lf 136902151184565))) (node (node (lf 1302673) (lf 125908377247941) (lf 1071986469257216176) (lf 126458065109076)) (node (lf 2080595991) (lf 119311307415701) (lf 141304358756543) (lf 2080595991)) (node (lf 6936768500368374268044) (lf 53332555816989) (lf 3424597) (lf 6936768500368374268044)) (node (lf 1548349) (lf 1908841) (lf 109962706092076) (lf 1548349))) (node (node (lf 1812127763) (lf 8560262138234951729288) (lf 1024085) (lf 136354743648356)) (node (lf 123705863954589) (lf 9076770979996205891734) (lf 17249067261) (lf 123705863954589)) (node (lf 1450159) (lf 8265136760400524181660) (lf 3482023) (lf 1450159)) (node (lf 103916399599773) (lf 16712016073) (lf 125356405981236) (lf 103916399599773))) (node (node (lf 10671562903) (lf 14832738501) (lf 13872528070709319761976) (lf 10671562903)) (node (lf 15167996068) (lf 66526963769417) (lf 3285391) (lf 15167996068)) (node (lf 135252682408086) (lf 1843297) (lf 16912449543) (lf 135252682408086)) (node (lf 69823350956063) (lf 130307900350637) (lf 117660629778496) (lf 69823350956063)))) (node (node (node (lf 1122313) (lf 96718788228420168508112928) (lf 17114718439) (lf 14362992726)) (node (lf 7969822190145161560200) (lf 14027399313) (lf 139104127525053) (lf 7969822190145161560200)) (node (lf 102816082665643) (lf 136903761928345) (lf 3375425) (lf 102816082665643)) (node (lf 12953526425) (lf 128108474179749) (lf 13892812828) (lf 12953526425))) (node (node (lf 1187857) (lf 56630687899719) (lf 2056439) (lf 123159664394326)) (node (lf 10671579287) (lf 972894631594852500) (lf 9445881521099734106302) (lf 10671579287)) (node (lf 8707709976289488437388) (lf 123709890978005) (lf 3490135) (lf 8707709976289488437388)) (node (lf 68723839311931) (lf 15638257893) (lf 136350985551916) (lf 68723839311931))) (node (node (lf 29139004497941) (lf 1794253) (lf 696373) (lf 138553901154406)) (node (lf 88521223381137) (lf 53332287348821) (lf 17249067201) (lf 88521223381137)) (node (lf 1450129) (lf 69825498701911) (lf 3506553) (lf 1450129)) (node (lf 106115557138589) (lf 7449960491) (lf 139650057355316) (lf 106115557138589))) (node (node (lf 1253401) (lf 8707854109071898083468) (lf 1121531562716496056) (lf 1253401)) (node (lf 1482917) (lf 123709622509781) (lf 3260687) (lf 1482917)) (node (lf 35737953542169) (lf 106390194929469984315408416) (lf 105563317338136) (lf 35737953542169)) (node (lf 12953575599) (lf 15906676909) (lf 136352327729216) (lf 12953575599)))) (node (node (node (lf 13490069641) (lf 141300197728433) (lf 9372022478413690945710) (lf 16643981391)) (node (lf 10404368998033204142098) (lf 14698586323) (lf 1139548160517701820) (lf 10404368998033204142098)) (node (lf 12550791339) (lf 9150593986187708924056) (lf 3522881) (lf 12550791339)) (node (lf 1414164371881811994) (lf 1062975421309026468) (lf 125354795368476) (lf 1414164371881811994))) (node (node (lf 9731940489) (lf 1646665) (lf 2056403) (lf 138552827412566)) (node (lf 14966841503) (lf 1540282755513507910) (lf 2105473) (lf 14966841503)) (node (lf 16040468655) (lf 139103053766813) (lf 3490145) (lf 16040468655)) (node (lf 68723839311925) (lf 1908967) (lf 105565196386356) (lf 68723839311925))) (node (node (lf 117108525703317) (lf 128657491869900) (lf 2040055) (lf 139654889193596)) (node (lf 123708011454609) (lf 53332287348761) (lf 17249050817) (lf 123708011454609)) (node (lf 103916265447573) (lf 140202833862871) (lf 3416479) (lf 103916265447573)) (node (lf 139100905971869) (lf 16040943843) (lf 123157785346106) (lf 139100905971869))) (node (node (lf 84628054252200188107194376) (lf 1712335) (lf 16980599003) (lf 84628054252200188107194376)) (node (lf 12148121765) (lf 123709622509769) (lf 3375385) (lf 12148121765)) (node (lf 12416622745) (lf 9445746397716005191888) (lf 117657945423896) (lf 12416622745)) (node (lf 140200686117023) (lf 139104127590605) (lf 16643981379) (lf 140200686117023)))) (node (node (node (lf 95118293082253) (lf 565315) (lf 15906709681) (lf 17047347326)) (node (lf 119857371906203) (lf 12544200349672429617172) (lf 1720445434923434046) (lf 119857371906203)) (node (lf 26941055131661) (lf 14967070875) (lf 3178833) (lf 26941055131661)) (node (lf 1126004373065261226) (lf 1108016365787996386) (lf 139648446742556) (lf 1126004373065261226))) (node (node (lf 11879587985) (lf 110514274869385) (lf 991333) (lf 136354475212896)) (node (lf 53328528777233) (lf 119311441649815) (lf 70926889590849) (lf 53328528777233)) (node (lf 35737416622125) (lf 139103322218653) (lf 3506535) (lf 35737416622125)) (node (lf 106115557187765) (lf 15638241481) (lf 13893009460) (lf 106115557187765))) (node (node (lf 1237015) (lf 5167947789) (lf 16577781975) (lf 1237015)) (node (lf 8265006124671490523280) (lf 53332287332425) (lf 9482770506747171569856) (lf 8265006124671490523280)) (node (lf 101167217803412) (lf 8265145767599913156766) (lf 3506559) (lf 101167217803412)) (node (lf 9298010295745849426076) (lf 15906726117) (lf 138550948364346) (lf 9298010295745849426076))) (node (node (lf 88520954929289) (lf 1712209) (lf 17114816699) (lf 88520954929289)) (node (lf 15637815461) (lf 136904298930389) (lf 3522841) (lf 15637815461)) (node (lf 1515673) (lf 9445746396616225063072) (lf 136349643374616) (lf 1515673)) (node (lf 17114325167) (lf 9298226494919463764140) (lf 117661166649416) (lf 17114325167))))) (node (node (node (node (lf 4630618117) (lf 96718788228421268288241696) (lf 13503516619794991923246) (lf 138551887888456)) (node (lf 7969822190145161576596) (lf 15101206733) (lf 141304224768189) (lf 7969822190145161576596)) (node (lf 1044936280432214152) (lf 136904298930377) (lf 3391797) (lf 1044936280432214152)) (node (lf 12416622745) (lf 1892579) (lf 102265050841116) (lf 12416622745))) (node (node (lf 1433745) (lf 116561924391109) (lf 1153052362329948336) (lf 136353669906516)) (node (lf 10805829783) (lf 121510330671253) (lf 140204578824383) (lf 10805829783)) (node (lf 8707709976289488486564) (lf 53332555767885) (lf 3539285) (lf 8707709976289488486564)) (node (lf 35738222026805) (lf 66527500755045) (lf 116559775957036) (lf 35738222026805))) (node (node (lf 1220629) (lf 8560262142083443769480) (lf 1024053) (lf 138553766936676)) (node (lf 106113677910169) (lf 9076798002144061472918) (lf 141304359002337) (lf 106113677910169)) (node (lf 1450157) (lf 1826911) (lf 3375481) (lf 1450157)) (node (lf 139100906021037) (lf 2040041) (lf 126455917625396) (lf 139100906021037))) (node (node (lf 14429659287) (lf 15906480325) (lf 1153058410315186392) (lf 14429659287)) (node (lf 1351717) (lf 53332287234073) (lf 3547567) (lf 1351717)) (node (lf 16510288022) (lf 106389051217826615441096736) (lf 85772107743256) (lf 16510288022)) (node (lf 69823216705583) (lf 139104127639725) (lf 123158187999296) (lf 69823216705583)))) (node (node (node (lf 40133852209157) (lf 106115691421873) (lf 16040911023) (lf 15034081376)) (node (lf 1269787) (lf 15101206673) (lf 1153060609606910172) (lf 1269787)) (node (lf 12550774955) (lf 9150593986187843240136) (lf 3408193) (lf 12550774955)) (node (lf 16711688377) (lf 1062977070778040516) (lf 116558702215196) (lf 16711688377))) (node (node (lf 1140957193) (lf 117661570236615) (lf 2023651) (lf 125358687682646)) (node (lf 12819095707) (lf 990909030104334484) (lf 9445881521099733975230) (lf 12819095707)) (node (lf 7449468971) (lf 139103322218715) (lf 3375457) (lf 7449468971)) (node (lf 68723570860085) (lf 15638257893) (lf 138550008840236) (lf 68723570860085))) (node (node (lf 46731190542357) (lf 1925325) (lf 17114800375) (lf 139653412798566)) (node (lf 123705863938193) (lf 48934106603545) (lf 17249050873) (lf 123705863938193)) (node (lf 12953460881) (lf 69825498701855) (lf 3539321) (lf 12953460881)) (node (lf 139101174472885) (lf 1630363545496281130) (lf 105565599039546) (lf 139101174472885))) (node (node (lf 84626873552489231146975240) (lf 663631) (lf 1153058409375531192) (lf 84626873552489231146975240)) (node (lf 1876133) (lf 119311441764553) (lf 3457297) (lf 1876133)) (node (lf 66524816023577) (lf 123710025212121) (lf 109961363914776) (lf 66524816023577)) (node (lf 12953575583) (lf 16980484301) (lf 138551351017536) (lf 12953575583)))) (node (node (node (lf 13490135177) (lf 7121298999747529801888) (lf 16040960233) (lf 16644694136)) (node (lf 102815008792731) (lf 14698602707) (lf 1153060608667254972) (lf 102815008792731)) (node (lf 15772016811) (lf 1794139) (lf 3195211) (lf 15772016811)) (node (lf 105016045559979) (lf 1062977070777794724) (lf 126454307012636) (lf 105016045559979))) (node (node (lf 10805715081) (lf 44535120437257) (lf 1859795) (lf 139652339056726)) (node (lf 18144022470681) (lf 1540279456911376406) (lf 70927023808609) (lf 18144022470681)) (node (lf 12819226795) (lf 123709890928845) (lf 3514795) (lf 12819226795)) (node (lf 35738221912093) (lf 16712016103) (lf 12080144436) (lf 35738221912093))) (node (node (lf 117110136316053) (lf 1679437) (lf 17114783975) (lf 117110136316053)) (node (lf 7084274890716363292816) (lf 66526426882121) (lf 141304224555201) (lf 7084274890716363292816)) (node (lf 103915996881045) (lf 140202833862815) (lf 3359103) (lf 103915996881045)) (node (lf 139100905906333) (lf 16040943787) (lf 125356808634426) (lf 139100905906333))) (node (node (lf 88520954929301) (lf 1695943) (lf 16980598971) (lf 88520954929301)) (node (lf 15369347237) (lf 136903762043081) (lf 3408153) (lf 15369347237)) (node (lf 16711622837) (lf 8302034753247350751392) (lf 123155503644696) (lf 16711622837)) (node (lf 12819325103) (lf 139104127590573) (lf 16912449603) (lf 12819325103)))) (node (node (node (lf 112711552966797) (lf 55531042054213) (lf 17248919729) (lf 117661971955796)) (node (lf 1286173) (lf 121510330785989) (lf 1720445434923302974) (lf 1286173)) (node (lf 59926672416781) (lf 9224371956933029675162) (lf 3211601) (lf 59926672416781)) (node (lf 1126004373065261210) (lf 1108013067185963206) (lf 98967589650476) (lf 1126004373065261210))) (node (node (lf 14027071633) (lf 119311039013063) (lf 991317) (lf 138553498501216)) (node (lf 53330676293661) (lf 9076798002144061571270) (lf 70926889394241) (lf 53330676293661)) (node (lf 35737416605713) (lf 139103053717709) (lf 3506539) (lf 35737416605713)) (node (lf 103916399665325) (lf 1908965) (lf 116560312827956) (lf 103916399665325))) (node (node (lf 47830433718291) (lf 14027432133) (lf 2023655) (lf 47830433718291)) (node (lf 1400997) (lf 66526963769429) (lf 3195139) (lf 1400997)) (node (lf 103366241058964) (lf 9371954918371161129118) (lf 3539327) (lf 103366241058964)) (node (lf 1564735) (lf 16980484331) (lf 139650460008506) (lf 1564735))) (node (node (lf 119307817394327) (lf 53331750395977) (lf 16846250171) (lf 119307817394327)) (node (lf 101166882259080) (lf 123709622493337) (lf 3244315) (lf 101166882259080)) (node (lf 2039993) (lf 15504023779) (lf 138548666662936) (lf 2039993)) (node (lf 17114325151) (lf 1957999) (lf 123158724870216) (lf 17114325151))))) (node (node (node (node (lf 73735) (lf 96718788228421268288176160) (lf 16040943847) (lf 139651399532616)) (node (lf 7969822186296669536392) (lf 14027432081) (lf 139105067049149) (lf 7969822186296669536392)) (node (lf 1400875) (lf 123709622395033) (lf 3506485) (lf 1400875)) (node (lf 16711622837) (lf 1925347) (lf 105563585773596) (lf 16711622837))) (node (node (lf 1433759) (lf 125358017413317) (lf 1153052362061512880) (lf 138552693194836)) (node (lf 12819112095) (lf 990910679573217476) (lf 140203773386943) (lf 12819112095)) (node (lf 8707655931444491223180) (lf 53332555767837) (lf 3359063) (lf 8707655931444491223180)) (node (lf 35738222026797) (lf 57731273498697) (lf 117659287601196) (lf 35738222026797))) (node (node (lf 29138736029715) (lf 12175328519692063703106) (lf 827477) (lf 139653278580836)) (node (lf 123705863954585) (lf 9076798001593970114710) (lf 17249067257) (lf 123705863954585)) (node (lf 11879686289) (lf 53332690034775) (lf 3424633) (lf 11879686289)) (node (lf 139100906021021) (lf 1908937) (lf 136351522422836) (lf 139100906021021))) (node (node (lf 14429708439) (lf 15906611405) (lf 1153058410315186360) (lf 14429708439)) (node (lf 29140078338053) (lf 66526963769369) (lf 3162383) (lf 29140078338053)) (node (lf 16510337174) (lf 106390194929471084095537184) (lf 94568200896536) (lf 16510337174)) (node (lf 69823216705567) (lf 16980484325) (lf 125357211287616) (lf 69823216705567)))) (node (node (node (lf 40133852274697) (lf 141300197744829) (lf 17114718383) (lf 15302516836)) (node (lf 32437673631771) (lf 8265082710607389065360) (lf 1153060609606910140) (lf 32437673631771)) (node (lf 15772000427) (lf 9150562459341049888920) (lf 3440961) (lf 15772000427)) (node (lf 16711622809) (lf 1062977070778040484) (lf 117658213859356) (lf 16711622809))) (node (node (lf 5435957257) (lf 126457663258823) (lf 2023635) (lf 126458199326806)) (node (lf 12819095703) (lf 990910679573102740) (lf 9445881521099197104318) (lf 12819095703)) (node (lf 11879702699) (lf 139103053766869) (lf 3440993) (lf 11879702699)) (node (lf 35738221977645) (lf 16712016103) (lf 139649520484396) (lf 35738221977645))) (node (node (lf 29138736029701) (lf 1794255) (lf 16712130791) (lf 138555109113976)) (node (lf 106113677861009) (lf 53332287348809) (lf 141304224751809) (lf 106113677861009)) (node (lf 1482805) (lf 123710025195735) (lf 3187075) (lf 1482805)) (node (lf 103915996946589) (lf 16040960235) (lf 13893058618) (lf 103915996946589))) (node (node (lf 84628054252200188107210772) (lf 778319) (lf 17114833147) (lf 84628054252200188107210772)) (node (lf 12148121765) (lf 136903762043093) (lf 3211543) (lf 12148121765)) (node (lf 12953526453) (lf 123710025212113) (lf 13892780056) (lf 12953526453)) (node (lf 17114341567) (lf 16980484269) (lf 139650862661696) (lf 17114341567)))) (node (node (node (lf 109961364504713) (lf 9445602264933327044768) (lf 16040960209) (lf 16912449615)) (node (lf 120409073885339) (lf 119861130461395) (lf 2089087) (lf 120409073885339)) (node (lf 1053944579064430763) (lf 14967087323) (lf 3244363) (lf 1053944579064430763)) (node (lf 105016045559963) (lf 1892455) (lf 136349911810076) (lf 105016045559963))) (node (node (lf 11879456905) (lf 114912455614661) (lf 137455464104146) (lf 125359358771296)) (node (lf 35736342732825) (lf 12617996333166656798742) (lf 70927023808577) (lf 35736342732825)) (node (lf 16040583343) (lf 139103322218709) (lf 3539297) (lf 16040583343)) (node (lf 68723839311917) (lf 15638257865) (lf 109963242962996) (lf 68723839311917))) (node (node (lf 117110136348821) (lf 5436448837) (lf 17114783959) (lf 117110136348821)) (node (lf 8265006124671624773784) (lf 48934106505241) (lf 17249018081) (lf 8265006124671624773784)) (node (lf 103366442524836) (lf 140202699612375) (lf 3383707) (lf 103366442524836)) (node (lf 7084401006900703232156) (lf 16846250155) (lf 126456320278586) (lf 7084401006900703232156))) (node (node (lf 84122774184073) (lf 1827023) (lf 17114816747) (lf 84122774184073)) (node (lf 15369412773) (lf 119311441666201) (lf 3424537) (lf 15369412773)) (node (lf 1581241) (lf 9445746397716005191840) (lf 125354526933016) (lf 1581241)) (node (lf 12819325087) (lf 130307497500845) (lf 13893173320) (lf 12819325087)))) (node (node (node (lf 112161730035853) (lf 117111747322053) (lf 1153052362330144976) (lf 123159530176596)) (node (lf 85837127663781805736280084) (lf 121510330785941) (lf 14093889002892771967038) (lf 85837127663781805736280084)) (node (lf 103915728511147) (lf 1810525) (lf 3375445) (lf 103915728511147)) (node (lf 1126003273486385306) (lf 1108016365787996358) (lf 102266124582956) (lf 1126003273486385306))) (node (node (lf 14027202705) (lf 128107668906183) (lf 991285) (lf 139653010145376)) (node (lf 53330676293657) (lf 8191327264458147414166) (lf 70926620958785) (lf 53330676293657)) (node (lf 11879702701) (lf 139103053717661) (lf 3211631) (lf 11879702701)) (node (lf 103916399665309) (lf 16712016101) (lf 117659824472116) (lf 103916399665309))) (node (node (lf 47830836387863) (lf 14832771277) (lf 2023639) (lf 47830836387863)) (node (lf 1859749) (lf 53332287332377) (lf 3227907) (lf 1859749)) (node (lf 12752191638) (lf 9371954918370892693662) (lf 12080021511) (lf 12752191638)) (node (lf 69823350956091) (lf 15906726061) (lf 13893107776) (lf 69823350956091))) (node (node (lf 119307280507017) (lf 53331750363153) (lf 16846119099) (lf 119307280507017)) (node (lf 127555698294948) (lf 136903762026697) (lf 3391773) (lf 127555698294948)) (node (lf 16711622809) (lf 15772459235) (lf 139648178307096) (lf 16711622809)) (node (lf 9371810785588751483038) (lf 69826438324327) (lf 125357748158536) (lf 9371810785588751483038))))) (node (node (node (node (lf 188423) (lf 96718788228421268019740704) (lf 17114718443) (lf 14228774996)) (node (lf 7969822190145161576584) (lf 15101206729) (lf 141304224653533) (lf 7969822190145161576584)) (node (lf 11745468587) (lf 136904298930329) (lf 3359035) (lf 11745468587)) (node (lf 136901614280857) (lf 1876069) (lf 109961632350236) (lf 136901614280857))) (node (node (lf 113261375897744) (lf 125358554316997) (lf 1153051262549885104) (lf 139652204838996)) (node (lf 14966595743) (lf 990910679573217428) (lf 9445881521099734106334) (lf 14966595743)) (node (lf 8707709976289488486540) (lf 53332555702301) (lf 3424599) (lf 8707709976289488486540)) (node (lf 35738222026781) (lf 66527500755017) (lf 125355869110316) (lf 35738222026781))) (node (node (lf 46730922074131) (lf 1695949) (lf 827445) (lf 136354877866086)) (node (lf 123708011454623) (lf 1777753) (lf 17249067233) (lf 123708011454623)) (node (lf 1581233) (lf 69825498701915) (lf 3449251) (lf 1581233)) (node (lf 106115557138605) (lf 16712016073) (lf 138550545711156) (lf 106115557138605))) (node (node (lf 117658348617879) (lf 14832738445) (lf 1153058410315055288) (lf 117658348617879)) (node (lf 1417381) (lf 66526426767385) (lf 3211535) (lf 1417381)) (node (lf 1515577) (lf 106390194929471083827036192) (lf 98966247473176) (lf 1515577)) (node (lf 12953575611) (lf 15906676941) (lf 126456722931776) (lf 12953575611)))) (node (node (node (lf 10268844169) (lf 141300197744817) (lf 140203773485231) (lf 15436734566)) (node (lf 50031738724379) (lf 14430150867) (lf 1153060609606779068) (lf 50031738724379)) (node (lf 129205167038635) (lf 9150593986187843141784) (lf 3506497) (lf 129205167038635)) (node (lf 1414164371881812010) (lf 1044961022799544484) (lf 123155772080156) (lf 1414164371881812010))) (node (node (lf 82209907429036952849055752) (lf 126458200178887) (lf 2056419) (lf 136353804124246)) (node (lf 14966579351) (lf 1761367) (lf 9445881518900173848766) (lf 14966579351)) (node (lf 12819243183) (lf 121510733455517) (lf 3473761) (lf 12819243183)) (node (lf 35738221977629) (lf 15638257865) (lf 102266661453876) (lf 35738221977629))) (node (node (lf 99516339658901) (lf 1925327) (lf 16712130775) (lf 139654620758136)) (node (lf 123705863905425) (lf 66526963769431) (lf 17249050849) (lf 123705863905425)) (node (lf 11363464596172608667668) (lf 140202833862875) (lf 3219847) (lf 11363464596172608667668)) (node (lf 139100905971885) (lf 15906726059) (lf 116560715481146) (lf 139100905971885))) (node (node (lf 84628054252200188107210760) (lf 909391) (lf 16980599019) (lf 84628054252200188107210760)) (node (lf 15369412773) (lf 119311441764505) (lf 3277079) (lf 15369412773)) (node (lf 1515701) (lf 123709890961617) (lf 116558433779736) (lf 1515701)) (node (lf 140200686117039) (lf 15906480301) (lf 15301640259) (lf 140200686117039)))) (node (node (node (lf 24740957921293) (lf 9445602263833815416992) (lf 17248919785) (lf 16913129596)) (node (lf 102265185861787) (lf 1744981) (lf 1720445434923434078) (lf 102265185861787)) (node (lf 1417261) (lf 16846135515) (lf 3260747) (lf 1417261)) (node (lf 855787295844155546) (lf 1612349146718330950) (lf 138548935098396) (lf 855787295844155546))) (node (node (lf 14026940553) (lf 128106595147973) (lf 1024121) (lf 126458870415456)) (node (lf 35736342732817) (lf 122610110881991) (lf 70927023611969) (lf 35736342732817)) (node (lf 1450033) (lf 139103322218701) (lf 3359079) (lf 1450033)) (node (lf 68723839311901) (lf 16712016101) (lf 12080242740) (lf 68723839311901))) (node (node (lf 116558702772373) (lf 6241787981) (lf 2089207) (lf 116558702772373)) (node (lf 8265006124671624773776) (lf 66526426882073) (lf 17249018049) (lf 8265006124671624773776)) (node (lf 103366442524820) (lf 140202699579551) (lf 3441023) (lf 103366442524820)) (node (lf 9298023808194401632412) (lf 9224444023324234498218) (lf 136351925076026) (lf 9298023808194401632412))) (node (node (lf 119307280507029) (lf 1958095) (lf 17114816731) (lf 119307280507029)) (node (lf 125906229502117) (lf 123709622493385) (lf 3490073) (lf 125906229502117)) (node (lf 16711688377) (lf 9445746397716005126304) (lf 126454038577176) (lf 16711688377)) (node (lf 17114325179) (lf 139104127393965) (lf 116561655005256) (lf 17114325179)))) (node (node (node (lf 9961593105864873607174) (lf 125908377215173) (lf 1153052362330144944) (lf 125358553464916)) (node (lf 85837127663781805736230924) (lf 121510599237829) (lf 141304358985919) (lf 85837127663781805736230924)) (node (lf 103915460010125) (lf 53332555817045) (lf 3391829) (lf 103915460010125)) (node (lf 1126004372998013082) (lf 1108016365720846534) (lf 105564659515436) (lf 1126004372998013082))) (node (node (lf 7674638256168252833928) (lf 8560226109437932765320) (lf 1024101) (lf 126459138850916)) (node (lf 53330676293649) (lf 9076798002144061571222) (lf 141304359002361) (lf 53330676293649)) (node (lf 12953460911) (lf 139103053652125) (lf 3285391) (lf 12953460911)) (node (lf 139100906021045) (lf 15638241481) (lf 123157382692916) (lf 139100906021045))) (node (node (lf 10256777031044682629126) (lf 15906513101) (lf 2039929) (lf 10256777031044682629126)) (node (lf 1859755) (lf 66526426865689) (lf 3252619) (lf 1859755)) (node (lf 16510337208) (lf 9371950412022486253726) (lf 16643981319) (lf 16510337208)) (node (lf 69823350956079) (lf 139104127639781) (lf 116561118134336) (lf 69823350956079))) (node (node (lf 88520954912905) (lf 12396576851988690042896) (lf 2072701) (lf 88520954912905)) (node (lf 127555698196616) (lf 119311307448473) (lf 3522845) (lf 127555698196616)) (node (lf 12953526453) (lf 1876195) (lf 94568469331996) (lf 12953526453)) (node (lf 1581121) (lf 69826438324271) (lf 126457259802696) (lf 1581121))))))
set_option maxRecDepth 524288 in
private def p2478369 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xaf615e842d058513a629f84e88f5f0fbc21147ad875e1024212476188b21d820f5c1eb03d2009a3d5c17502bd1ea60fc81fb004d12be007803e895b12bc21484ac8f4f09dc13884248f4b0ee41c547a388ae057a3d0c409094d0486073810b02411e7e0a4801102011e760fd84a88f3710a41f5848a8dc705d437146ad85820b0c149835a80ff00cc03f8014861f0f0c35642ad85560ab4147830e8f3310dc3274797830a11a23cac3c108d11e4e19e82a68f230a3c17582a68f1f0cb418d478781ea1e1a181c3c1060611aa2a3c1cd02a9145e26b867489eb151c27a44838a2e05bc28b86690906194a3c2c1670ca5145e23685170f1e191228bc669090211b430c86a30c4e1c4421782210a2d1b4e3c2864e8cd710e432744f980da01640b144e389c613e2334c46d0cd2193c1e1846d0cd219ac327466988da1e1c236861908de1a8c31386690e2210c421783f104421b4c155839102a61e123c7c4470b911e360bc815e8f1701dc0b1415783a201540ab4789887a193a3c3c4390c891e1621e85c88f0704b408a478182de057a338c4bd017619c4230417f82fe194a3bac17f02a91a8e23686190e22111432283f10eea10bc351477f89961a223bec1a70ef11dee0b781588a2b14541224779816a080a3bbc16f02a91dd623684490b911dce1e3846484370c9410d466b885219aa10dc2d904351dc60c584668edf0a0c1bc421b84360a623b6c4cb08c91dae0ed815e8ed30c1c233476787560e3203cc07901f5145e075839089c3091427085168ecb1184036854909ef14cc27b4663885e0df4331848a8cdf19bc27a476381d603f23b0c06302c51d7e17384608ebb0edc26b84648eb70cb43ae45258aaa14920dcc1b902a9163611082a48b0f10f421c85810b2203d421c8591086e165c3af858707ca16322c3c75b0b2610e42c8843b0b161d7c10f8587074e10f42c084370b2e0cd4151858f02b60b840e58461097a16122c6c589086e165c21d858b0872164411087110eb6164c10f8587074e122c258846105a61d84147858c8ec310ec2c5843d0b020b1c17382a700a6158a3afc4390b221d7c1bf83908ebf10e42c8843707ca165a3aec29105551d6e21c8591087a160407784390b220dec21b85970e0210e41d485908eb3072c247475788ae12aa3aac3e509151d4e203875187b610723a7c3d90e9b0df41c546f588da1bd20a5c3c5084d04fe0a5813e8e970f6c3a347498512009a3a3c3eb04a1136e2a784da876b08bc1da822a8e1f02ac04b40d98926123c1ed83eb0e1d035606a802101b114862a38520821304240138745812607d40cd4743843e0e2a363c17f0d8d1d0608581988e7f10bc248473d81d2056a39dc1a10e7305bc329473786fe0e3239ac51304891cce0b7872e8e6310e42ba472f83a2194a084c10903e60662396c50304111cae0fa80268db3074436c46e781d21b9a10bc147042d1ca60a382128e4f130c1a8845509551c96085819c8e470cf414782a68dd7024c0fa86ea8e430d2424d471f827a009a38ec1f302b91c2e0c6870a8e37076c0ae471988660a9a38bc1850ca51c5602a86768e271bf4113471188de1c3e23882508db70efc36d470d835a068c2ce41f183de07c4013470b88a2058a384c44908861892383c1ad036216aa382c5c50892188a379c6f30e0716ec22285c08aa30dec1c544fd8aa213f2380c3e507191bfe1b88379014e034a37ec26304c2122a37dc1cf02a91be6228817b08d11bde236848a8deb102425446f3888e112430f46f183061bbe0298676833f11e40cf46718ce20822376c0e90b891bae0b0842903351ba610f838e8dcf0f1407f46e5825e029401341418282009a371c1e902b913fe27184fe8dc3087c35f413f827e009a36fc3bf0dbb03ac07f46db843e0dfc075838e8db3060c32946d787da123236ac2430482096c11346d3891a124c23786688da3115415f46cf85fe021a366c0e901fd140e0a785030a151b2e143824286130c2417f86228d930a1c1bc46c78396194a362c3bb0bf90bd618482f50c5d1a661ef86988d870ef423246c18d4a14aa35fc37f071d1af61c284348d77113c17684668d73114435b44e7803e0914273854f0a251ade0af8163015a019a35ac335054d1ace1b2850f0a6314cc29846b1860211a2357c28f05811ab622884688d2b03bc0aa45538d2a154a355c3bd07191aa619280bb06c91a9e02986808d4b15542a946a381ea0eec1c645458a8e1512350c34906c91a7e05a82088d3b0a3c15f469b8aae149e2a385268d330fc41284697852210d234ac5550a111a4e16b85f88d230a3c15d468f871e0e3413182228d1b01540ad468b801e0402344c3c30cf504a61e18426824f04a406d81268d0f05ec33a468582fa1a0e18084668d0303d40ac467f81d203ea33ec097063519ee0c284648a6f155429b467981ea0eec0a48103006e109a33bc0e902b119d61e184648ce7080c338c5450cdf151c286466d8002007c26d854f09cd137e00084dd89be1372335c17b08c9144627185108cd30cb4333c33b04a107b60f681f703a9147e2a8851e8ccb088c1c5466386560cdc1284661866a122a32fc1cb0919197622b84a68a071544281465b876204021a2c321068a0d9232cc659059e0b842fc46598c520b4c2fd4657859e0b942b84655843e0a92329c0e902a9) (q (ReplayFast.packedGroup 6 0x402231c463055118a631485c6902f07e40af43d187a210d23b9c827105a205c0b384510ee5206e40d85ba9063111c2ba482f83be100424c482d88a2059c413856705fa11242b7482b82ce1192414c4cb0c75209e0b3879500dd089e1318226904b135c26585ea9047135c26285ec902f208c0b3845105fa05a422488169047059c22882fd0b76132c410c4410b8d207e221843f0b8120760fb815e903705a42ef41e783ce057a40cc4d70bc5205e26b85de8c5305a42f542cb902e0b2c30e82d10c350b2e16e82cb0c51205e2b78573059215c22ebc4b70e4101360df81cb0bae07742f4400b809a002c03846b585d21ad21cec34f08ee12aa088c11101c100d607e803501fd0ae615c839c8b131624128444d889a0ecc234453984520b341a485388edf0a3c17483350edd1a6630986988e97184c3a547db88ee11543ed46c985ee1b2240ac1cd0d190c86190834706c9204e22d8162810b05e40808089010a028c0a0481185de0a12407c35108aa0aea37ac4c108a61bd22a8c3a90aa1203619f83eb09211eb607887768e931eb43ce874890170f6c246479d8812114c3ce480984f21092403c011047d201617684689007008c00a446587861192400c5530fad1b0624d86c106c91e56227879488cb112c26284648fff112c26286888ffb0ef423447fb89aa0edc23547f983c2139a17ec3c705fa11a23fbc4510feb05ec35b439d87660e72037c4510b9d011e038806f008e017a3f9c17b061d1e5617987948fe3014c0ac46ad838e1dd20b2c45b02c90af6265853681630af435680b10f751fbe14782a48ee3002409b80fa8d0f0cb4153460988a21a2229bc4510d0d0e5e29b83968263109c20e813108210f061e08608899b13343b84539872e14e427282b08fd711bc2464609889e18223b4c3eb09251d6e053835e88cf0be4233429f853e175c21b8439087a17642e985af0d7303d41bf87008ccf0a3c21a45cf82de1ada14fc3c30cce174c22385af0f2e199c2e984450b9e111c2d78185053e014c17686b88ccf05ec333845108c9199e3ad85af0886199a150c38d072610ac15084688eb70a7c07a84cb0bb211042e7837f071e0a843cb429f853e173c21d8449088a175c2d787ef0ba51aae0c38768853f1fac2eb829f0ba6111c2d78173053e174c22386770b5d199e26585d888c70a9c130822487131bf4112429f8fd6175c3f885af0886176414f832d08e2132c3aa429f8b9a199c110825106fa1fc42d784430bb21fcc3f585d70d561fac2eb87f10cce0e242e6822104a216bc22185d908de1fcc231829f0996122a231c4430bb2132c22884628ccf1fc42d784430bb21fac2eb875b0fe6199c1db838a8ccf1d6c2e6843306fa199c15547f38b9a1a623f8c7eb0bae1fbe07a87e28fdb0dec1cd47eb887a16bc21c85d30ce303d43bd42e185c219c2380c3bb0e011fa60d881a90b5d1f9e22782ed0d211ebe0c287ae85030a041344141829205023ebc4b70fad1dc622887708f5f03c40dd81548edf089415246af86661dba336c17102c50a1622e80630d5d016e02e805b0cd905160a282850f5d1ed623d84c703ee115c3da440f881e12a23f2c349092d19ee228867a8f2f11443cb47e382e60562059c08d016602723f0c40708ea129a3efc45b07060e620d5c1a9035616c21ffc3ff09311f7617385f68fb70a4c21a47d98c2e09423ebc0bd04051f5630382508e8f0f943a347d387d6195a3a3c60d0e8d1f461f285c08f9f0a1c1bb47cd88de11c43c747118ada1c420d3c1a70f9702ec101431f863e0d92002c007000a01ba12ac25704aa0a623e4c1cf03a215fa135c26b04da0d9a3e3c4d1098217b23e2c3f309210006000805e83cb0d2c0f2473f8e7e0e423e1c1dd093507960f2849a81b3184c06c47c188de0f7c24847bf83ba1df21adc1d1091d0ae615c816282ef11440bb846485830d6c160479f83ba1c823c7c5b904a11d4e05e80b50b1d0d6e032835b05751a6e34d82b08e6b09f413d86e48e3f0fb424943f78c260fda372c3470696139a349c5b901b1195e2ee82508c130bcc23143f7891e124c237847107ee09422c1c6090afe06942c14609834e06cc2ce460588620a9a167c2cf0c1517ee32b862905ae15ca2a7c47d06350b3e16786088a9b15f417386048a831504349856a8a830b4c17385708a7714ec2b982e70bf514ee17282e10ad514ce15e82bf08b208b2294c37d0869067e0fb819e832f099413182aa8127024c0fa81968213070408444ed88e213b21dac273076908be139822e845709cc115422d84e608b2275c54f0e69007e2a6801e89cb14cc294402f8a8200ba1e5c53b079500be275802e803f139400f424584de09122aac3c50f3d13b6148878e89d313043a9427f84d609fa02fc00700bd0c0e26a8302851b09c4146435b84ea0d6a1afc27506bd0d6613a835886bb09d41ae441184ee104226dc4e9003d000600084db09d9141e2aa85068a7b00e4372451386fe038227dc00f01f513760f9815e85e30d4414382f106e1100e0a2871e821b043407040918122000426e84fa848b091420185130a9e14f2257c4af04ce00723dec06102b91eee22e806502c10c5e18b831509551ee622e815e8f6f11ec08781988f6b101c25447b384ba099421147b188b6057a395c15f03e61caa29fc3e907250b0e1f480f30725) (ReplayFast.packedGroup 6 0x1e7c14f83210b2a1f6442b432184520d2415a85270aae149429584b701760c8405c824d0fca126c41783fd0ff1215e221864c8e37188c17788390e92191c1848601058e1a6a375c3490dd51a6e1a482290d3605e438d85d68103020442ac437087a171a38ec2290d3502060bc808100fa10f421c85c107761b72040c84d01020bfc158c43d0b75020604083490e82032621e85bc8103213425b8749058e10f42ae85b30b6e170c2da85bb074e0bbc2de871d045214e4040869b05620ff420085810936149405d81e10a56093419080b909cd02060bc80510102032238ec5b50b5e16f4375c2290d361e7a064c71d038a1bac0134081801e0324040485380c2214600983c5109f0504080484d852e10ec382481b80c6206a372c4b7093220bc1fe86e49097018c3a0c45d0e8121262228640908f1c94422c3db06620942421c6d70afd1f660e287d9061520e631783010c351fa61f28490873304d41cc47dd886e10e40ac80ef0c851d8605681408c6305e43b040b9817220e2130c2610fb91766318879f0bb11c1e38385c7036a166a386c70d0b5e06942cd41ab8fd206ac2e347dd8446154223dc47b0c491d260bc845b02c602b43a441a7834e154e2a9879e8fb30cf4239874509220d743a582910a9d1f4e0b7838301d204ca391c0550e451f2e0bc815c819b033406180268f7711dc1aa84a68f53076c101432f865e18323a4c07d0cb7050432d474182f2058a395c6bd107d1bee20e803d807a107a344c333107d17e601383ab0f7517de1d5878c859b14a430642c9859a0b2416c85f8859b186c16685f68cdf0eac0af45cb88de11c430643b5873a20fa1cfc2df0fb90e661cf83b5073106ae0a6866f035606c42e5466f8bd6068c2ec466386620cfc41f461987be0e4230bc33b04a10e3e306838e8c270dec21a460f81d61c02306c22104a1182e1bf843487eb08841fa83928c0f123c392832d107d17d623c84348bbb0f6c3e945cd89821d5212bc47f035e093c12b4357875612ac2548357081a009a2dcc61d0672162a232c17b08c916260fb87408adb132c328453d8676195a1eac3d501c109d614782748127024c395401981260062278c0930e9102c604980b0810b024c042414181260502128c09304a107ae04981ea8807024c29e43ab81261ea20f8c09303e10e260498402827f024c09f42db8126198a013c093004d0a861d582a0859f0cb419d883e85470e2415242a181d603fa13bc037007a040213ac2eb0ca909ce2378471107d09c623784f084af06840d181ad053e16a423987c4849f188c2ca833d0c9909361b2825706cd091e1f6849083830f0c323409588e61242049c247078607043068247012609c413b841d099602520e0c24704ee09c404983b7083a132c30b824d0b72061407a815905420702126c24704ee09c404983b7083a132c42242478c2610ec21c843d0c0e18342dc82750bba091c0b3816b0d4e15b2123c61308721834049827104ee091c1dd841c848f024c30984390c1a0a8c16787670c1e091c126824f087a16e421b861703a216240df85cd04ea177421d86070962130426786190c1607740d3850d0a8a0eec1c9883b043e09cc2fa83a708c10b3e309843d0b7210e407a860c8547184c21e85b90872183421b86170876181c04982cf09220eec07a815b05460e4a167c613087a16e421c860d086e185c21780f50e0109d630984390c1a10dc30b84d10cdd09ce305827304ea0b1c16782db0d22181a20dc42b01c10fe60d787ca81db03b40b786fa87bb06fc39c41c18882181a049c1c1049a0fb404983dc8383093c12387d907f203ac30b824f048e0fe442183bb108a16e40e08689030a106c07e48458886185a421c43708a2184a3ecc24d049e1d1c21c82bd0c251e9e0df87768cdf0eec0a387a6838310dc30941818302055204ac43f0c2d024e1f4843f0c1900660e0810b0032024c04a447b887e187a090c66f00d5042602c8764812b100c0904019812a006c00c825108f60422396c049016a1cb2392c48d04ca123a04ac1c1012a11f439244db86721a8c247425f884a097c20f42ad85560ab41dc884287b30f641c6405f89b613bc02f46ab88a213543554133815a057c070813303f90f761f783dd0fb111ae183818d08d5153e04a854e908710cc1c548418cd20ece196848a85730ecc15c46b5851e1ad2042c3b101091cd6136873480b7001c02d46e584da1b923a0c1c10e810b0622e82c0857305ec15c444d82f6113240bc457102d1d9e1bd87668f3f12dc3cf481989aa20622a8c3e50aa120fe30982508daf132c36b44f187c61232235c3c309aa11aa159c22905aa01b42788525056520f6311828f0c5d0a1616382e3059a0b642bc862f050a188a41dc42b07191fb622d87ec903711740b1423d858a08f415f474d843e0efc3a647ed87561fb210dc04b043520160df86528ee7113c402446982ce114423486b68c531494158446988a211a441683c30ee6059c40286291076206a314c4690a6e132c41683c30ee6059c2208629107703a407fc03501fd20d607480fc88d314dc265857b106a110c2b342b988a20ae423440bf84fa02fc1b4483984fa0d9a41bc14301f920d62288537099615ec1e18797088215bc419c2ed0b9d1dae228876a81ff005407f40ad82c602b40af482d89ae14da413c427006e))) (q (q (ReplayFast.packedGroup 6 0x19241fe86e509c200342778046817f077425b87d70a121a9424c83fb017a0b742878531093617cc2b08369017e09ec37282b90c9100b624a81ff052e02ac220806309f20f8c41084690af61ebc2d581bd0b2e151c01641bd837a194a2a3c49503fe0a5c3b584f880bf03c42a34007800e017a2a8c3e9084d146e0b587f889f302ac1fb44eb82de1ee2227c4fd09e50fde22083f6884316a414f80190b290ffe1d8841087ef10ec32643218b8e10dc2e240ab86420954055412784ce049a055c0ab069710ec31c40ab864209540554005864a012c0ee80bd05ba12dc002877c84ab11443bf40ab86420ffc0e880ab00c609540b380570ced0bd605682f484ab07440df8233039e0954016826d83ba0a7a016c325009602f416e84b70059095621d85a8846710ec2ca402d8332001601680048433010c27c40058a1e14c405e82dd096e0864002402d8a1a143c27a8531005a01c210cc4b706961b02002c2dd06d20c2c284850b0a1a1a9428f84f505ba001413680710532095410c8232867f03b42d4423384660cfa138c3f704e2198a1ffc73906410f061f283bb08410cfe13f851b0a3213ac1ff801e86430af430c4077899601dc19042d98cee194c165c1d100ad02ae03183e30ace15cc353855109960cfc2b182cb0efe02ac22783490ae10b2e2b982cb05b20f042b5433f83a2132c3438711067e1da2353c0630d3710ec2bc455183b611440b9815e87c718d438442618eaa09842a84123905214da087c3e3021e048a1e3c3c70df118d615e86348d2705ec1c44687899620342478845091919b61be838c8cb30f6c1284635829a1862318c0710ee2081a30cc2b10e09185e1a3849a8c1f0df430c45b785221a1a24ec3c30ee509be11287ee84db09bc136849c833b03cc41d4199817606cc1014099833202640ce4487817606dc10141a7896e069a200c14d0886215432640ab864a02ec25b86c0813302ac04c407780ee1a4a190c4cb101a123c246833107b61e3a016c02d06d10b26196861682fb1fa43e0843108e218341554077867e1f32031c07702f2018c228832080c7018c03b86f10da5035e073813280ef018c313807701ae05f422887fd0fb1035e03180c98876193a031c0770192018c049c3c30f2d018e03185e902f21a9c0644063819205e406b800f0dde018c22d80930fa5018e06b80c900c6157421580130a55018e03b817901ae004c11680630192121c1648639087218d2164c013001e05e416485b7080210e432380930dd516de30d84450c55121e0bc80f50326055206bc0c902f21bbc06b84868b6710e430f44dd9092188a243c48700ee212c11786df09b9121e0648487085614ac2aec401088a10e4311452b81ea0eec3474487890e03220c9c15f06fe04cc0c980e08a4f05e40a0806102c5121e0bc866d00c2050433f44018c8210ec30f4399888a1792187c45102f20c82064c077019205e4187432187861ac2120c7410e1503263a480c904820a1642b85c484832154064c527019218c422d8179015a057c120800f004e0e0c1cc424182f2035e22d80ad0cb503260bc80770192117411783210482191c3178595050a1804429801302f2021c0ae80a50a56035a142c55f0be2184414242418872032421582410c1e1902120c321019211741178077056210040098719043e0efc120440188ba10f420085bc8643032421680770aba0c840648179090e004c3548077085a1574158448780ee0324216855d08ba10a421582b10592191c320862f0dd6071441c87e9090e0eec40686648abb01443c9452b878a1f9226ec3c50da90326064844708721712190c3870de5032626e884d02f201dc116806301920c84200c349096e17142ae85b30b6e170c2da85810cb20e9c114871d017614e431483fd080214ac24d80b903c20d12190c22d087a18442f8855f0c8e18042ca8285850a0c8402c869a8193032431744dd89ba213642686df82f2004c36f44dd89ba21363208719887a170226ec07702f208b403184dd109a014419e87190c1d2136058884d05920ac4375c6010dd60a7a426c2b10c5d13760e284dc907311cc0e2868b87ca123226ec3bb02f213742398745004e0504345482f86fa0f5a402c1c30b351f9614482428163170c224862080c7018c058453d865a14f23c5c3fb09390ac621d82b0868b09341a284e68f0f06fc0aa431f88e610d2185c347063d01de0bc8077061611443c587870b920c0431387e301ea1f6622286448f0f0c04224862687130f0c3b6430b80ee212c0bc864f071217243f2864f0616014c3c38158871301dc3c4408181ce0e2407d4077810201dc03e874180c205e4373c3c3109d0206385807782f2020403b808102f21d0400986e6810302043a4c639087a16fa36cc6dd0c690bd60a080fa810305e404082f50bd21a9e21d84390bbe1a9c2f242f5810205e417a807780ee19da17ac0810e920bd2354c6df0c810c26026864c85eb12dc163874106120bd41a486d90b2a1aa429586a50f3e0a7c3ec87f88db31b643fcc4410c991d263a487e585fe004c0bc843b08721b7c30f47d982f220123a4c0810e831d040bc86ef06151c6e21c863e8aaf10dc21c864281030204293c5e90a4b10f42d840818e920b1c42680810b8a18442f8855f0c8e188c18482ef0c0220e411483490e36016415a85270aae) (ReplayFast.packedGroup 6 0x21403481ff001a1df428486a50a060cd414782e90ede0a9412d8263099e1abc37f837100720d0c3c58422801b061400281b5092a07fc0b3805f08ba188c33b82e902a604cc21782a2800b06d40c280850c5e005c14f802f000a17140d1805b0c72003406c405b83ba0e2a006c1b5000a17140178017053e061402e862f0c0218442f8808501ca16a41f981d30b2a003425882db01720cd4330846f08e220fc30682830722047c134400d809202d40d181dd05aa1df4284850d0a0e1a9427a818f0932002c038806d0256003402d40e5800a005c0c281ff022e075419c805d030a02e419185cb04f502e60da8619000b00bc00b829f00ba06d4317818508fe02e431c8005034e188c2ca824f03a201540be40b9830a090c02e402f830a01740da808502d21ae42e2401780ba06d430080850c5e0b540c2847f08e60c241118639000a02f425b83490c46005c3f4831d059e093c1b285350a2200bc1fc82070332171409b85a901ee043a017c085017a0d2425b83650a6a13fc0ed87b7033616a404581b3013a012439c85c4802f06d41118639096e0214184805d0c0218bc11586110be206140d081bf038607142e285a90b2a1fb4323801709aa0fe200bc2d5096e0d2400b8229009202f41fe814f01ca077a00bc0bd001a04ec13e8017017200bc29743fd869218a42804223830a11cc02e827b07ca133c37e866104450c260da8185010a05a41ee85c4856b1714135c4470c8101760da864100ba02de22385c480bb06d43208601010a18bc24a855f0be2061423f81ff083218e405e84b70e72068418481bf039e074414f85a90b2a1e7c2ad85590a22139429880b7040a04e402e865b0c8d01761a482d5074a08a429c82b507fa01741354419830a06d4042806909c2140c0b7867702de0cd426782bd01b2054c2e7842b0852038407f8661079e106408a880301f5140e0da84dc89c306140da86a689ab142435285d6815701a40b480aa893b0a3c35a876f066a0a940a8826309251086218846f08e213521c5c8010f3d0af60e7871e836b0af40c241a9835206d20c2c1850c9a0c2c1c5808500d203d40b783bb01fd06d60da842088d705bc38a444d82ce1ee21f3c2c10c810e2e0c2838b0c810f8e00c85a887170614160c43f0c99061604282c103090bb61f3838a856711f434b418587c60acc04280690ad606142dd42c180d211440bd849d0d6d0ace235846705da125415982c1089a08b2233c08508a201a43fa42b388a2119c23541df83be05a402d82b288cf05ec233447b82d202d4024850304050b06176828f0fce0b04124831504dd11ae2b5847a87b30df41ec430b8886171206bc3290d11024e1df86e0810b11ac2bc8605092a07fc03182fb02f2024c0098084812711ac2bc849503fe018c360830b0d8218142358579012612540ff817900c60bec23180d905460144217842908e6035c0ea4323899e1d52151c335099e0a8c33082910e950216270881b045e0c8c04246c188d6024c14246ab80261b72302c46b0126186226ac60d054911ae23587f30ad615bc17687f688c716dc19a84cf0e961814330430787d61c42181c01308c505361838467060610b42314093829a1aac04984d50de2188a26ac09308d712540ff846b00c5024e0a686ab0ade15e404984511065119e26a84668d630e9c1d185fc8d5715ac2e286a9037a090c2b588488d5315ac3fc46a7837e0362003c0a10082001a34dc16f0f611a1e0b788128cc705bc0ae45f787ba0a7a0c9c0eb03250b4e169871c897705a425d434588ae17da135c26b06890c8e0bc83228cb7116c3e9461388b6184a1abc45706ad12ee0d7872c81b3133c06c427183a609c2243c4bb090d069e0ee81a68c2b1f7442a410f8386043a2fac4570be906ae0ff81aa8be711543dd45d9837e20122b8c065004d0ef605a804b00d904f609e8026830b0ef40c280f501fd06360c681850acd15ae0de84d50a6d146e1f58250860f0c1c0c387fa88d319dc26780d903a20a5c03480568383109421383db0821017e0e0816b08d205a42e2851b02ce19dc034816700bd146e0e084690a351586056852b878a14aa2a3c137106914ae0a080fc884306dc2104469838201a4234424381ea090a277c74b107e0d2e19b848a8647116c0b180ad00ea196a185c0eb0485036606c8337065620fc3a587ea8487133c19141c183820a5c121861884f7133c1dd83e505b60e2a121c30b08d606f20e0c30b0486059c21d81bd03fe12540e0864708b603a4220864d0f0e1f4a0e0c3070df211340e041338f0e04ca121c30b04f60d2c0de843b048502de0d980b709dd090e1ca8167048513e621583d6869710ec1a544ef827608121a5c23104f60a5c1a5884889c30f1436542438c020c1400983c5050e090c074822f02061174293434b86fe14aa13dc27b06150c8e1f282db0e010c2e234869a857311443c6427b8d5606f6002829707c616fc220863b04aa0d2a05fc0ef0e6d02ae2b3846902d6171202fc72f052e015a023c57b02d61932016c0190b01001624a81ff052e0f8c05584f91042061424a81ff052e02ac2208063096e13e41f1882108d215ec16e80bd005a0a7c00281dd0b2e017c2d581a50fae1424286850f0d4a13d429885d90f3e079418587950c0602fc19184b709320fec24d82dd017a18542f985610572)) (q (ReplayFast.packedGroup 6 0xf9420a85a90c8204e400385230436180400e80aa8053115c00d80e300661fe435184ab03ee0a7c25383fb0fc204dc04d808506ae00a431c83250be218442af81ff00d20354064804b016a0a5c246808f107e0c4c14980b300b20ef409484f309ee023427e851f0892027c14c85c504b20462059c6d1058a05f4188823b084d023e09b8029064a17c4308855f009602d4129825d04ce00fc004807109e613dc27e8449021e027c05985c5011e04660e785a90272046c08c83cb09cd027609b80e30066026c14b835506821ecc252844909d61712042c457091e1bdc3a5829306aa0c6c25581950e1d00ce21d845701c6026c00d87f90d4602141a787a100650216071809b00361a8c0998457052e13bc04e84dc806704cc1178457052e01a41958085069e0e7437b814f094e0eac209841500660dc41868713047d04ce09981c508ae0d4439387e103f613bc19581b4838b115c3da81f7076906d614983510cf905f6162823d045904ce1f5834a81ef0a0c20483b104be12b420e840301ed038e071816b02d2059c0348441008e20ac2e2872f0b29047e22b81c503ee04ca071c17d0982038c14b85370c31038e08f81b50056163c3a980e30b0e12f433941c387b61d1a0dac17d0982074400d86a306b6211c246411f803605f4261811f0876038a0cdc4390b2105f60be84410b8e10f4232864c830b131c178417d8ffe0fda04ec37d0139053e3e7830d06e903de132837681930b7c16e8638805703dc00d802b0882194426585370055027614a8434805703dc00d80c8800f012c2718071009602d427184ff077a027404f802b000d011e4158046827710e42e041338952123c18b8725091a0f341284129817a012c1de844f021d047e0e884da821f0c9404e40f788ca0a5c07b86188207050409440f783b6115c3c040ab826e02aa072c4570b9d038e3ff8594816f076c33140ab802200fa00ac3c500290246074816f0a5501160db8044810b11c4195832280ff10f4002405b81d60f62024c46f04a101160d785c680730c1c249402f8036187c00fc4390009006e21d8004802f155c002400b892a07fc03181bd0add001601c8297005e005c00280850036087c00f85a907e601242e280ab04ae0114005874d059d01361dc8742808b005c00d8039052e00bc002821f003e16a402485c504ae021402280ab0c7212dc0e981c30b2a0a7c0ee805b08f618bc07182750c1e0b3a024c3f3039e03dc30782cf0e7d007e00b8085000a00bc01c801b00fe171405581ad003e002c19682cf0d321d3200fc017000a00bc01c801b003e09d416784890e99007e00b807f0b8a06b40428005005e00e400d8045015618e425b80bd043e18442af82310c5e016c14f81c50b2a01241df83e50726038c25d814f08f604ec09c850503c2007c298804c80ff01fc39c400b802e0214002802f0072006c022863904ea1fa43178473001501fe0428069000a005c01780390036011410f83e507720e4c3a1815306fa0b3c1564045843e0cd417b807f0caa0a4434c87a4803700bc01c829708fe005c00280450b2a093c04885a903a609c4123848104e6087400d82808123005c32080b7002e190402285950122039431c802f08fe00e414b824f000a021424a878502060a7c0d2805b0c5e0bac391410380aa11cc3a2805f0e960a442db854f05d60d72072c017005e074405b40b981160d0c2764045802e19040488045016d013628c82d106920d9c126827e808b005c017833f002e18e404280b5013606cc02280b9009a1ce206cc2d10d41013600b8639096e00bc01c8297000a021402681bf04060a7c284805b0d4a18bc41e845d09360d0c15f8065012e13b406c82cf090a1af206cc7ef043a09cc39540b9802e00140b38785078a036431785470171036622e867702a61582022c02f0072005c00282eb0c5e01140d385f6808b005c01c800505d618bc0d98085016a059c3c28045017312dc0178017009a06fc1028553053d024600b8641005e00e4002833505ee118c267828701b21b241b880a7016e00140a881530a55017e23981bf092100e600b80390b8a18d40174039802e188c0de80170c46005c017808502de11a2017c01700be171401c800500ba00ba03fc2f708660df406b865480bf005c200405d843e0efc07a86be8073005c01c8640808b04dc1e288348073005c160402f802e1aa43114017800a119c17983c6801b0a9410e82508017016c14f4005810a06d42f8855f0c22180400685c502d200e414f81dd0346001431c80bd096e0b8c3eb85090a1a143c28386a509ea14c40c8818f03ca126424d800b002e0f2409583470e6a0da404884df064e145200bc045008201b2002c005002e061419a82e9005e10841914039805e06140028017051e11741bf831e805f06d400682b4802f06d430c800d8e7206d40c281d10b2a073c2d4804d010a1804006863905c612dc05e8005002e066428684f502de117410c8676802f06140df8005010a01a424a81ff02ce1174226867702a6058c03281fd0046005417a400d830a06d406c8185048600342588085030a07440028069092a07fc00b8335051e0ba435a876f054a1abc24e815304960a0c131807f0dfe008c0a4810307fe108a00bc085030a01a40b782d8801b00341218184801b06d40c281d10b2a06fc14f804d000a) (ReplayFast.packedGroup 6 0xebc00141c58736000a0dec409000506ee1c08002836b0dec00141b1872a08ba0d5c395082106a61ca822c834f0ea400141a5875a000a0c5c18b0a2d061e221832082fb04fc10587bc82e70f6c2454135826a10420abc1eb02bd01ee066807b0dc5018e22b8179001e19ba001c0030b86111c03140b1851e0bbc15340638c7e018c2f380b1031611443ae40b18006170c21e864680c7000c05880630c8e06a4002864b098a1a140d24063800610f42e14049830e1a0a008c4710091000e008817f000501761c283d5086900460b986470006072c0d8400382e6191c001843b0c41000e02e84570bce05cc323846b0b26000c32484b902de205c074815502b2010c02985770b9e02d42fc80a1015a055c008808103ad000e02e846b000618dc19a84c308da123c24581bf07d60f6c12884c308ae0d3c0be839c80bb192c2f3805d0036188202ec1730c8e179c32584b500c6010c0d580530b2615dc05a816f01d2055c02e871a830b14ac22e80ac82af15dc0b585ff01fe0b9c1d087650ebe01642a5815d0a22138c0ed863080c705cc32384390ce218fa014c1bf0e79000e0b986470362179c0b98647000612541b080630aee05ac0de862102de055c2c980e90ca61e1c2ea81a70c5a10e422e81930c7d000e2f3864b036a06ec0d7864b0aee0f74000862108d603b42c1816f017a05cc32382e502d6115c25e800307d60f6c12887a3005205f60fd809709d9000e334864b0916210418e833b030a09443f0817d0686076c00141bb82e606c432341b582e6191c26081b1886e19220d7c345001e05c40a4867e82e705cc228851708be179c00287ff0c9506b60bc84fb068906ae02a804f0c4200042bb41a988a2191a0d2c45f0aee068e415802c833f01bc2f4419783d608520c2c29d0ced05f623a83d1095105b623a840e82c310f409d414f8556065c112406f80de14da0a6c2b7045501be03785b108862092037c825029a177c037843f0bc90536220882480df05cc1db81210ee601ba090c1870242177c0298301029a04842ef818700c6125422588230d0504861cc8441024217aa0a5c13702de20d209ec4590ccd04e621e8566826710dc2bd412b886e0012094c01b0add04860b9845108fe2094361411f800a189c000857c8237078c0c7812b09310466239848e821f0eec2a840f78146019a035c5fb0c5e01ac2bc40e382de19da06bc4770635035606780cd00c503260b6815e816700b400080ab886e1892050c4571039027e154832f054d02761f0866c805b1194016404581e21f8a016c045098200b2047c35509d900b6326802d008a12c422b830b0002188c39c816f01e220540dd81590b2a0a7c02180b502c6057c056805903b602043be800902410116016804501da1714000862307da050c37b82cf080e107c1dd826a808b0114326406b85a218e2022c02d0616115c00080690e7205bc07881cd02b2165402180b50b9e058c0af80ad00b2076c040800900d613d42868487008a18e2046c3c501e6087c29f4077806a04f407e402d805a131429b802d805a01dc04684c10002188c0ff800708da115c04781ed03aa12ac2548407059e1bdc3a58291063217d406f819e800f115c003408d80ee01a40728284810b18341764077805a01dc260802d00ee0004311846d051e115c21a8085070a0b3a03bc1ff013a0a12022c2af0c46011403b808d0459027622b873902de20740eb408f9016181a046c40908a60d442f987e101ee20fa03bc45506a206143f080d6808b188c317883d05d2203a016c465005a0112025c4c10ded00b639985c504d60004311833d00590116142800108d6188a016c46d0b99000600d802d000201142e481af035a068c2cc85ad0032176a016c43b0059011639d800080670504211402d803600b43518001034200cc02281af035a068c14f884300361a8c25f811e808b00b4019804500361a8c00081a10e2e16040d986d70b3501160168001034200cc38b80768067000401981af0b2a068c14f81ad07c500ce01680010b8a00cc14f81a5067d00ce2e283dd005b000401981ab0e0e011423c802d0b12165a016c001006606ac0228707036200b2019c0330001011e1db867a80671ffc0d4864c800310ec00d80010c9e11440bd838908821942015c3eb0cb1001e03485ce8003119400040038d66080a000c43b000213043fc4001800205ac0b381690b8a115c001869b015a0eac20483b1028209dc212400381c600040b5803302d217140b3801b000e1a8c00183e5109100a622b83550d6d000e07686470c72205c22b809b052e01a4246848b037e00a40fd83ab0282000c25387e107f6045433c86410082180401583a5043618bc28e8229072d0106144814a80570c4411682bb01d210cc070402988ae0c5c0b084ab015e13ac1ac4007800201a42208046800310ec0004003894a0c543d983408003115c00d80e300661fe43518639019202d400086f508121e740fc84a7068605042048325052e13c430082610c82086c290852d076220241b140018002115c03484490b9e1712000c0e3006618e419285f10abe032402580b500560abc00382010a16143427e851f09ea043c04f8299077a028402080030001001e00d80e3013600cc3fc86a3010a0d5c15784570c720c9430881ff00d2035406480b5013a129c01483ed07d6)))) (q (q (ReplayFast.packedGroup 6 0x21a005c263047e052401f84af00fa0074005824909420d7a044c0790111027e009823f00f217040bc8101013d029603c800f01130d142e481610009020e009823f02f2022400780a5004e01840628082814b02942e4800500f204ea052c179102d0226009823f00f217040bc8089019e027e1a28087803e172203cc38700f2027a009c01300eb0eec04f4013802605842e24013861e004c0bc806100ea16ec2b585c9068a003c37340758b7610ec2e2401382f2057403f8179002600940f981f90b5e17243cf8349000a086c16988510185004e0ed807f02f2058c10d845108ae171408385c9097a0d2400981f5004e003c06a808705fe16d41698720802701fc2e4834900ea05e42d781fd0f3e029416980c300261b3a083c5bb00361722080c00f019e021a03fc84b00fe041c21c862a80ff01fc1e1862e80ff01fc1a2800f02f20402083c07f00c7115c0bc80eb00c60bd203fc0750bc218cc03f85bd020e1bc4017410780ea17843388053020d01fe03a85e100fe18ca083c01b0c35030e06184390d8904060a481008187027c058c4390bf9027e0bc80eb0a261d8c0968141028601840ae81f507b2045203ac07b00ea03ac074816080fb12bc13b407b80f601f400781eb057101f6120807b80ea03a42e280eb04d501e61dd85c080eb01d403c821702f205f40cb4079818601e203ac179016203ec00781eb02ba01d403d84d10c2901ee0bc80b101f6003c0f5815d00c2009c03a878d02b21144216842b00f2084c03d811101c2041c089807d09a2193203ec47f03b21104311809f060501ee03e807b02f2051c0c284fb03d501f60bc8211045201f407d4229841a1f2a0cbc17901f601e40078196844709a41478455036d075608b81d483c70eac255419386be09fa0c4c1ed04c209da0c2c1890e51060e06885c881ff0eec33240d181a2194407f86b90c8903fe068865104aa19aa068c0e902de078c32981ff01a219140c984510f3103460f181830afa0004313816f01a2193c22882fd078603fa068c1e3030615f400086270ef601542cc804302de03442a682d7030a18ca068c4b902d602d40b782290a1a03440ed822302ba0e8c084422989ea1514036846100b20e8c11441e385a2078c32842d18d8e17b20f1c1e30bd9055e22e815683c720b43cc418383c6060c07a82d10fe2189a168c18307760a5c07a837f0d561a3a158c23d0915032e02382b0817f032c01340ab86620d6a023c2d10156011c31140ab85a202ac16882d9017d0b6e0b78678816705ac05942d987760b42055c3e5015505b6139824d0fa904be097812d09f205b2168c2d10b66188a16ac0f102de078441b42d188be20b42ef80050ffe189a0dbc259057503460db8778818f031c068802685870a743aa42c183960a7434542b787b20e3a156c29104e219520f1c645088a1bc4313406b83c601aa155c25b04a10aa601181ab08450a8e12b8276853b03ac14e42a183961dd214ec42f0e010a662b280010b3d0a5612b824f04f507c613181f0807709f401d827a82e700340bf8172851b0934145c27304a10a2611e848e810b09240424079831201e2006c1ed0019085e0ba821682ff07b40bf413d899204f206ac02301a90a1e1dd82c2850b08f42dc40cd89a203320c3c47f030d0a0e1b084d885030d84146400b86e6002a13fc377001509f61ba800a84f70dc4005427786f2002a067c0cf00150346068800a8183030400540c5818a002a063c0c7001509d61a6800a84e70cac00542718652002a134c2e90015099e182800a84cb0dbc00542638516002a130c2870015097e1b6800a84bb0d4c005425b869e002a12cc3510015095e141800a849f0ccc005424d866e002a123c4c70015032e065800a84870dac005423f85f6002a11ec335001508ee267800a8463130c005422f85f2002a103c4d3001507b617b800a835b07b43a840cd898203320bfc43108de11c400640cd82fe033421e80050c9e110c2b6417f887a033400285370c9d033621e819e80f3033403c86e2827f071c0bf410b82de03fa005c10b0c7210dc005404d843e0f1402680dd0725048e0ba855503d6088a02dc3bb00b5042e29b845f10321314002863c8017002c09186388187030c09f40e587ca081a035c1bd094d002e08585bf01d2042c2df806b00d2060c11885e302b2014c005863d08ae149c0d6406b821616fc0b782310bc615cc0b5863b021616fc32980e9037e07440ac85d10b1e1d4c02180e50c7a12d43df850d09ea1514035845d015a058c29580590a7601b2035c4b50ae605ac22f806b08c201c421c83a100121b62072c63b021616fc32981d1037e08c42f1857300021874072863b08da13041478455086a0e14164848b07d619640478355045d08c631d810b0d8e16fa117c70f09550036164800c837711bc0dd81ed07ad08b61ef874c841f07940ef84348217048c21e86388163062410787bd027d026602980b08033042c00c8098823306fc08c41ef878a0a2440341c583c2077c0e2413d881a07bc2564135872a04d2001c13d000507061ca81c082cb059400142298d0e000a111c7b1000508763f680028437204c00142198c26000a105c2a1000504c61ca8130840f1d9c00142058fbe000a100c40b000507b6202800283cb0e0c00141e388a6000a0f0c3b10005077e22d8002839b) (q (ReplayFast.packedGroup 6 0x1db4328810d088601ea086c45f000a0342049c4951082024c12841078af6000431240c988da039415840418082089c0f7408f87760f6203ec3f1049a1bda024c2730cad01163048049008a023a024c45f00d20354024807d000a1314068408f88be023c262811e811f135c03740898112187a022c0d5008a01bc024c0c90301011622f800501a2131422880490e2e01140a886bb08a2054435b408981121792003c08f000d040e093800682030b5400340198032001a07fc10f000d0116022800681fb1eb4003407780ee001a04ec09d000d03ee1438006811b023400340ed81da001a07bc1170e1903ce1fa800681e3045c3c140eb823a001a074c1d3000d039e08b811481cb0fb400340df81ce001a06ec143000d035607880068193071c00340c58bd611b42ee82b08063014c01840c184c2099c11d823d00a6062413d85b7018a0d7a052c0a10ad100e60e78006804f009c3498578804f029401385690e620a7426883bb058600e4164829b0a5100e626882c30e9e0b22013c139014215f40b7815f0982035200fc23b004e15f400f8569018200e42b382c3106100e63ac81cb0071030606480c10af10326064828d07b6009c2be801f0ad208ec06e81030786051c01281c081bb06940d640c9804e15f400f856904ca032426685788193098414683db047a093421c80c906fa15d2064c43901fe15d2013c23b08da0374064828d07b6101c274841f0df6097c097802703f612b2064c23b08da1d542ba80df07d60f6c128825b01ca09ec0748579045e0322074c23b08da1d5439840e587d60f6c128825b08da08ec20a865c81bf08ec37b40dd847611b406e87550aea037c21c857881bf0374236823b08a2012c1f583db0826094412d84a681bb03741e1857881bb0a34203846d0476115c25480d5875610e42ba84370af60f9416d8138819311142b740c1847a029621d856e814304ac2bd8495014a02842ba401f8182007c002829d0e61007e094823d003e15d4063c23b0ea9030e15e8006818304cc00240bf8f8a001a054c28f0db608aa052c01f0af9028600286b90271027e1f48006809b01ec026809f0c31013603d85c5086e171c03d85c502c2186402685b5074e03ac072404d87ca013204fc00b00f6171423084b1097212f42e3823d05860582005c07b0b8a05ac00540938676012a047c3bb033902260008574810f03cc003407d824215a2006c07b0b8a0b9403e823b058e01ec2e282e505ae16f416f85bb05ce16d403e808708ba0032043c23d0b7a1fbc147823504f609d40b9400d82fe0a3c15d82750d7a0032041c23d0fde115412c82310d2208d413d407d864201ee1e1807b08be01f42e4800502ee16c203ec4c500fa112c33a407d80fa0632040c0010acd01f6225845f0316068c2d8407b88be135c26285b1000a1722008c011056101e613486908017002c2b34067904a0014262856c80c3030405f403d807a0a02018c28f04d20a9a00dc1ed0559005606682c2800f005400380310b361ce40e5801a80bb132409e80c704fd014613487ee806f11743054031887a0052003c015087a0054003801b886e16aa003c015000e0a7421c85a6800f166c00d85a3000e004e147842d02de03a40ac80530d6d001e2cf859b0036168c00985a1002a001c2d684b5006e077c22e83a70b4a1bc42b2816b0ebe150c2a586a50a2200c42ce85d90e7100de2cd801b0b4610d401b856502e2014c06e8158806f166c00d85a3086a167c00a8013000e16b425a85a102d60b9c10783a708c2152c2888037002a05ac25a80550afe03743df87a70b3900de00a859f02d6004c2d082e7096a0e9c230854b0a22166c00d85a301ba00dc0ad87bf037e1672003c0070de21592003c051000d015e22b8435047a08c414482b106fe1adc0a8814e80a3115c2d0820f035220442b2805104d206da028c46b0afe02d400a82e702d60e9c22b84bd01c6010c3b2805902de058a009c59b0036004c2d140378afe1f243464031802a12d40b587bf0f3e15fc142823b06b5004e07180150e72054c04980128037166c14c859f003606bc2d64015802a14dc2d440158b52131426b85ad000a167a007c0150062018400780370c9a014402b817502ba055c07b85c5019a085202bc05102ea00840ae815f08ba019a028c64d0b8a05d40f580cd088e19041dd83e5104d00de0c3801581d200c40ba800f00a210ac22e80e10d5a06e40aa8015022a009403386e2802b0184018817501f60f3c1e9801502ba07ac10680370845005622e8061006205d407d80fd001e019c010801480a305d415081e70192173c0f4813f0eea07241f38513022a056402e828f00ad00c6030800f0af217a4002800100a2193c31185c508ae05bc2358739102e0284056815f004e01e435b8097051e01ec0eb80fb006203f403e84350fb6043412884a3093e051203ec0df070a04941f78417082617cc41f407b851e11b40478435070a0b3c3a5804a80f317a4007857900a21bb2039c0a9063501860a3800f0af217a400280510c9e171422b816f0ec101460028169005a193a007c17900f617a4002864f08ae01d43208345001e0bd40748447001500fe0b88680803b096c139827e802710e42ab81cf0b4d002e03c870300f21704009807f055e05e40418051014a027c030807301020224005815f08ae) (ReplayFast.packedGroup 6 0xe603f8038805f0a6c166402980d21e02006c085014d002e016800d009a152c288800b03661a7a00cc5e1005a16f2001c0050006058200bc1a1012a03da001c003000a00bc0ff816b0051000e00b8003005e0154059873c8007018c01f80170006004402580ed00ca14342a285090d4a141c017800503fe006401580298de2029200cc0050096185c0d9802f08c210e414f86b10932126c0c885ef031e046c1a1808b020a0f2412284ed00ae094c1284003802e11cc0df802f007e018c00180e500be0cb400c400388e600bc002804b00ca142428686a50a8a00a402980a100561184358843903ca004439080030c5501960cc801080c7005c0ee800507ba10e42e9403f802e00440b78653034206fc1368005005e1bc4050804b0fae142421c86a50e42126c315834308ba018c03280908003000401f40c5807a01ac0534079807a01ac03c40c38f52028a057c4370bd502762ba816b0bc9021e21d804880e702bc0394007810e03cc04e878f052211f4003860a81830a3c134806b007a018c299409b8136034a004c0e9001102e619e800881670744004404f809e0022058c495050502ae24a81aa814f129c08640a38956043204cc1f90219025e1aa810c8127101c0864085837a043203fc4c1021901f623b810c80e311d4086406b88aa0432034c4570219018e175869c80830104105406180961efa02ec16f0d99016e06e80fe808f11bc0234007813e001a02bc3db037500ae173802a809712d40024049807e177a023c3df105d010603f821d055e08aa016c169087a00b200ec1ff097212f400e8642805b0014016810c807f019c311803f0ade010421e80470b7605bc33882cb0d2900fe01f810d00c60102023c0670c4600fc059810c808316cc0338622807f001421b800508be032c31280cd0b761ae40174025848e043200dc01b03da087c1dc874f04a202142198024807b09640864037807a1072019c37f01de1ba2018c0f5011d00ae01584370c0500ae01580690a820e7c14782e5058e08f4137829d006d00ae17280690a820b1c1cf828f01620096127858c8043041c2f54011803a0044238823b04e61d6403382c3056a08ec0088273058611c400e875902c1007611d8067002209cc161801d021a030c0b0801d002208ec13982c3021a008401f8445008d0086010823b002209cc238848f0156002408c801d058606840868067018601242f285d3096a05ac0ee87bf0a12141c352819101721f0a010c23b002209cc161801d003e0174148823f0062030406840118066004401284030282028c0b24011805608ec01082b1085e08f400882570096009413b827f029a0712019c23b005600840088257004a0784213402180420104012823b05860f940da81a7049a08f414680330cc9009611d80250586016c1464041803a0434020803e804b007408680670042030c11d80570049017600e810d00ce030c11d843b019500960128261003a08ec12883eb078a04c2025c17f0561009600e810d00ce008406181610042007402e825107d608ec033804b01960ac42398431085e095c098828d092600e40e8806b084606ac011802500e20264134806080e3008400e823b01a208fc069819280d703e407880e08097008400e810d052e012c01f406184ae0fac00e828d04760a8c13d80a702820aa4069405d803a043403380c30476015e12583db002210e401f404b803a0126086804180ce10e4061403f805e1792010c23b00ce00841ed846f00e2197c30c4033847609840e681ac8043146c00e823b04a2093412b879b028e109c21181e1026a1eaa00ec03300420fac1558041003a08ec02e81f1007d010601083eb00660a2a010c033051a012a00ec021003a0934025402187d6007600e803308da08ec128825b04e600ec010401d8066007412d851b003a090c025401d88da08ec00e8263004100fe25684150ded008622b81e2803b11b411d875708da08ec035803308fe019c1d58023003a01f413f80cf0806018401085df0192031402b803e804307dc14b846d047601ac024803300fa008437b85dd00820a4c04b80d68083019c0d88041061900761d5823b00660074000801f019e0a3413f401d875600cc11d801d047e033c0b6827e803b00cc11d8067003a024c065401d8756008c236823b00d600cc03383eb01ca094400e806103ee00fa02bc289032a13b201fc46d01960a2401f81ed0522015c0ea407d84e6093432b4049806611b411d80c700fa0122019c46d0476101c019865c8197032c311403387b6101c11d825d00660f6c12f804a80f701ec2e240c3800a17a202ac055001102fe14e80be8153087405482188107019c007400980ce16540cd81130b2e019c2ca800909a20b040814071840e0ac201fc22304d2020c0d4400980ce16540cd80670b2a16140878581007e161c2a584e30222030c2c581150086014c2b180bd05ca01c4004816f07761b3208ac10f0ce2160201fc0c30b16019c2ca816b0ac6014c01f41118222165c089c067086e1652088c0c3053a0a14063410f80ce10f42ca4103887a1602061c067046500e60728039091a11bc23880c304a20374081410d83061e24033c17b00cd034615282250492095c14a875b04ed019e033882d00dd019e232845f021a0014228867501a2207c033410d88ca117c0028451076e))) (q (q (ReplayFast.packedGroup 5 0x1c052805b0022014400b807d008200bc002816b017a0b9425980e3008601540198603074e11843b2854b00b2144405b8198802f0104002845f01da02c401140118082016c003807d0bd5001e020800700130124020843b0009001e02080a5000a016c02f801105ca015c016804d0a9214c42a585110a861a940b580bd0966013c0288007001200641a480d906ce0c7413c8017041204dc24b83fb00e10026044845d051e022a003c041000a05ac0168009000e01842d7405780821494002405380a2014c02b405b808210dc0024023805e0144029805b00ee037c06e807300c6023c20f8281004602aa02fc0410b8e00b42f5405d80d6017202bc05701be017a020c17500a2051c03c402f80ce003c020802e810302042d8402f805e021a004c0b900120232017c067005e022404a402f801e10f401740458af200b42f4402f80ce0c8408081e103be0794025820501c2011404282010566039a001c02f0005001e00380028037006c0014047808e000a019c0330005023e0478002812b02a40014091845a000a046c0bf0005005600a80028117182c001407580ea000a044c29d0005021615b8002806300c400140838db6000a03ec6b9000501e63b1800280b7016c001407781f6000a039c08d000501c61e0800280db183c001406b8c1a000a032c2c3000500e601c87d080c70884001405f871a000a02ec3930005015e1bf800280a7027c00140518776000a027c3e50005012e07a80028083000c09181750081011600181a707b100fe00885c6800b00140cf403d883e0034049878e80770f14022402780d2009a001c003007310e4041402b80d2012a00fc03d01820a3c1348295003e094403e827100e609f401d809a803f01c404980c4803b007c2bd4003809e000c38c400d88e20eca001c00d0c86000c36385e4801b019c21b86408007013c22f855d001a1bc4001801380d2173a006c0030026003404b84370c86120c0e1807f09150036001806b005600fc3788575016a014c009801d007206cc0288791086e190c241800d08c2152c288807f0185003624186b100190146001806b051e00ac01f86f10aea02d4029801d0072010c02882eb086e190c241843503ca06a4358810905890146035828f016a00740d982bf00b201b427a850d0406076c21b8643090601fc051402b8de215d4001801300560b5c172862b00f2014411b823900b9014e0ff86f10139004e21b864300060cb419d82510906004c03486bc801b01fc006403f83fe00fc071404f80ce1902025c09902bd011606a816f01fa20d403b80eb083602b201cc0450c8210dc3218003007100fe02780550111) (ReplayFast.packedGroup 3 0xc25e800901da002c21b800d0c060e9c3af854b0a2202ec002820303b600a2006c03b0011002e004805501c60026020800900921124040400980ce061c0048003003a00b401f400980a6002400184bd0022003400b800b0ace0014028807f009e005419d82c90126024401b400b80060014016800b026e00e4028807f00260cec01e40178022003400280b9002701fc032401180ce061a006c05f0af500260208067008a01ea001c04100de17a4043804100de17a40028003015d001e00280128007010404487c7009e0194006853d00d2000c049806d01b6011a002c0410012001400d80070096014408540058082)) (q (ReplayFast.packedGroup 2 0x12c03481630b9e15c402880348003010400380030002001421b80270041001e020800d00160014012801f000e0022006c005001a10dc013857a801b0024002804b00a200c4006807f009e210402e400d805e000c005800d001210dc02880830366180c1d3814b05c1003600480d5001a06843bb400d805e) (ReplayFast.packedGroup 0 0x1d4033800f0002059c00280090056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478369 : (runProg 6 (evenMask 217) (s2478369,get4 s2478369 0) p2478369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h81 h84 h91 h120
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have good : Claims4 f s2478369 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1627,Z2824,Z4111⟩,⟨Z593,(R u120 Z2049 120),Z3186,Z593⟩,⟨(R u84 (R Z1021 u83 83) 84),Z2265,Z3563,(R u84 (R Z1021 u83 83) 84)⟩,⟨Z1433,(R u121 Z2525 121),Z3962,Z1433⟩⟩,⟨⟨(R u71 Z320 71),Z1755,(R u120 Z2908 120),Z4135⟩,⟨(R u7 Z716 7),Z2158,Z3247,(R u7 Z716 7)⟩,⟨Z1123,Z2333,Z3710,Z1123⟩,⟨Z1500,Z2647,Z4005,Z1500⟩⟩,⟨⟨(R u1 Z398 1),Z1868,(R u58 (R u57 Z2952 57) 58),Z4155⟩,⟨Z788,Z2220,(R u120 Z3292 120),Z788⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2377,Z3830,(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1534,(R u120 Z2690 120),Z4028,Z1534⟩⟩,⟨⟨(R u91 Z525 91),(R u101 Z1936 101),(R Z3077 u59 59),(R u91 Z525 91)⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),Z2240,Z3324,(R (R (R u81 Z859 81) u83 83) u89 89)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z2435,Z3935,(R u91 (R Z1390 u89 89) 91)⟩,⟨Z1563,Z2786,Z4071,Z1563⟩⟩⟩,⟨⟨⟨Z141,Z1632,(R u120 Z2837 120),Z4117⟩,⟨Z598,(R u120 Z2056 120),Z3204,Z598⟩,⟨Z1051,Z2269,Z3614,Z1051⟩,⟨(R u84 Z1437 84),Z2583,Z3970,(R u84 Z1437 84)⟩⟩,⟨⟨Z334,Z1773,(R u121 Z2935 121),Z4140⟩,⟨(R u71 Z742 71),(R Z2167 u122 122),Z3259,(R u71 Z742 71)⟩,⟨Z1128,Z2356,Z3722,Z1128⟩,⟨Z1504,(R u120 Z2674 120),Z4014,Z1504⟩⟩,⟨⟨Z452,(R u101 Z1891 101),(R u58 (R u57 Z2956 57) 58),Z4160⟩,⟨Z795,Z2224,(R u120 Z3299 120),Z795⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2388,Z3863,(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1538,(R u37 Z2716 37),Z4033,Z1538⟩⟩,⟨⟨Z546,Z1957,(R Z3102 u122 122),Z546⟩,⟨(R u84 (R u81 Z892 81) 84),Z2250,Z3386,(R u84 (R u81 Z892 81) 84)⟩,⟨Z1406,Z2461,Z3945,Z1406⟩,⟨(R u91 Z1584 91),(R u120 Z2792 120),Z4076,(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1647,Z2858,Z4126⟩,⟨(R Z621 u5 5),(R u121 Z2096 121),(R Z3209 u122 122),(R Z621 u5 5)⟩,⟨(R u81 Z1060 81),Z2275,Z3619,(R u81 Z1060 81)⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z2592 u122 122),Z3974,(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z1818,(R u121 Z2940 121),Z4145⟩,⟨(R u71 Z751 71),(R (R Z2191 u41 41) u59 59),Z3264,(R u71 Z751 71)⟩,⟨(R u71 Z1165 71),Z2365,Z3762,(R u71 Z1165 71)⟩,⟨Z1513,(R u120 (R u84 Z2680 84) 120),Z4019,Z1513⟩⟩,⟨⟨Z479,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 (R u91 Z3029 91) 121),Z4167⟩,⟨Z804,Z2230,(R u120 Z3305 120),Z804⟩,⟨Z1326,Z2414,Z3875,Z1326⟩,⟨Z1545,(R u101 Z2738 101),Z4058,Z1545⟩⟩,⟨⟨Z572,(R u101 (R u71 Z1988 71) 101),(R u121 Z3137 121),Z572⟩,⟨(R u84 Z901 84),Z2254,Z3432,(R u84 Z901 84)⟩,⟨(R u91 Z1423 91),Z2482,Z3952,(R u91 Z1423 91)⟩,⟨Z1589,Z2796,Z4097,Z1589⟩⟩⟩,⟨⟨⟨Z287,(R u37 (R u1 Z1666 1) 37),(R u120 Z2898 120),Z4131⟩,⟨(R (R Z647 u69 69) u73 73),(R Z2139 u41 41),(R (R Z3233 u59 59) u61 61),(R (R Z647 u69 69) u73 73)⟩,⟨Z1079,(R u101 Z2317 101),Z3689,Z1079⟩,⟨(R Z1495 u89 89),(R Z2642 u83 83),Z3979,(R Z1495 u89 89)⟩⟩,⟨⟨(R u71 Z368 71),Z1848,(R u58 (R u57 Z2948 57) 58),Z4150⟩,⟨Z773,Z2205,Z3277,Z773⟩,⟨Z1184,Z2371,Z3791,Z1184⟩,⟨Z1527,(R u120 Z2685 120),Z4024,Z1527⟩⟩,⟨⟨Z493,(R u37 Z1912 37),(R u121 Z3039 121),Z493⟩,⟨Z810,Z2234,Z3313,Z810⟩,⟨(R (R Z1338 u89 89) u122 122),Z2430,Z3885,(R (R Z1338 u89 89) u122 122)⟩,⟨Z1551,(R u120 Z2780 120),Z4063,Z1551⟩⟩,⟨⟨Z577,Z2011,(R u121 Z3144 121),Z577⟩,⟨(R u84 Z1009 84),Z2261,Z3439,(R u84 Z1009 84)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z2487,Z3957,(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u91 Z1597 91),Z2804,Z4106,(R u91 Z1597 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z1629,(R Z2829 u56 56),Z4112⟩,⟨Z595,(R u120 Z2051 120),Z3188,Z595⟩,⟨(R u84 Z1022 84),Z2266,Z3564,(R u84 Z1022 84)⟩,⟨(R u84 Z1434 84),(R u121 (R u81 Z2529 81) 121),Z3964,(R u84 Z1434 84)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1760 u66 66) u97 97),(R u120 Z2909 120),Z4137⟩,⟨(R u71 Z736 71),Z2161,Z3252,(R u71 Z736 71)⟩,⟨Z1124,Z2340,Z3715,Z1124⟩,⟨Z1501,Z2649,Z4008,Z1501⟩⟩,⟨⟨Z440,Z1869,(R u58 (R u57 Z2953 57) 58),Z4156⟩,⟨Z790,Z2221,Z3293,Z790⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2382,Z3858,(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1535,(R u120 (R u84 Z2691 84) 120),Z4029,Z1535⟩⟩,⟨⟨(R u91 Z529 91),(R u101 Z1937 101),(R Z3099 u122 122),(R u91 Z529 91)⟩,⟨Z864,Z2241,Z3339,Z864⟩,⟨(R u91 (R (R Z1391 u83 83) u89 89) 91),Z2457,Z3939,(R u91 (R (R Z1391 u83 83) u89 89) 91)⟩,⟨Z1568,Z2788,Z4072,Z1568⟩⟩⟩,⟨⟨⟨Z156,Z1634,(R u120 Z2839 120),Z4119⟩,⟨Z599,(R u120 Z2057 120),(R Z3205 u122 122),Z599⟩,⟨(R u81 Z1054 81),Z2270,Z3615,(R u81 Z1054 81)⟩,⟨(R u84 Z1438 84),(R Z2588 u122 122),Z3971,(R u84 Z1438 84)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1813 u67 67) u97 97),(R u121 Z2936 121),Z4141⟩,⟨(R u71 Z745 71),(R Z2168 u122 122),Z3260,(R u71 Z745 71)⟩,⟨(R u7 Z1145 7),Z2358,Z3758,(R u7 Z1145 7)⟩,⟨Z1507,(R u84 Z2677 84),Z4015,Z1507⟩⟩,⟨⟨Z453,(R u101 Z1892 101),(R u121 Z3026 121),Z4161⟩,⟨Z799,Z2227,(R u120 Z3301 120),Z799⟩,⟨(R u120 Z1228 120),Z2392,Z3864,(R u120 Z1228 120)⟩,⟨Z1539,(R (R Z2722 u49 49) u61 61),Z4050,Z1539⟩⟩,⟨⟨Z567,(R u37 (R u7 Z1962 7) 37),(R Z3104 u122 122),Z567⟩,⟨(R u84 (R u81 Z894 81) 84),Z2251,Z3395,(R u84 (R u81 Z894 81) 84)⟩,⟨Z1413,Z2462,Z3948,Z1413⟩,⟨(R u91 Z1585 91),(R u120 Z2793 120),Z4077,(R u91 Z1585 91)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1653,(R u120 Z2886 120),Z4127⟩,⟨Z628,(R u121 Z2102 121),(R Z3210 u122 122),Z628⟩,⟨(R u81 Z1062 81),Z2276,Z3663,(R u81 Z1062 81)⟩,⟨Z1475,(R Z2593 u122 122),Z3975,Z1475⟩⟩,⟨⟨(R u71 Z365 71),Z1831,(R u121 Z2942 121),Z4146⟩,⟨Z759,(R (R Z2194 u41 41) u59 59),Z3270,Z759⟩,⟨(R u71 Z1169 71),Z2366,Z3763,(R u71 Z1169 71)⟩,⟨Z1514,(R u84 Z2682 84),Z4020,Z1514⟩⟩,⟨⟨Z482,Z1905,(R u121 Z3036 121),Z482⟩,⟨Z805,Z2231,Z3306,Z805⟩,⟨Z1331,Z2418,Z3880,Z1331⟩,⟨Z1546,(R u101 Z2742 101),Z4059,Z1546⟩⟩,⟨⟨Z573,(R u101 (R u71 Z1997 71) 101),(R u121 Z3138 121),Z573⟩,⟨(R u84 Z903 84),Z2257,Z3433,(R u84 Z903 84)⟩,⟨(R u91 Z1424 91),Z2483,Z3953,(R u91 Z1424 91)⟩,⟨(R u91 Z1590 91),Z2797,Z4099,(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨Z293,Z1726,(R u120 Z2900 120),Z4132⟩,⟨Z652,Z2148,(R (R Z3234 u59 59) u61 61),Z652⟩,⟨Z1092,Z2325,Z3690,Z1092⟩,⟨(R Z1496 u89 89),(R Z2644 u83 83),Z3999,(R Z1496 u89 89)⟩⟩,⟨⟨(R u71 Z369 71),Z1849,(R u58 (R u57 Z2949 57) 58),Z4151⟩,⟨Z774,Z2217,Z3280,Z774⟩,⟨Z1196,Z2372,Z3808,Z1196⟩,⟨Z1531,(R u120 (R u84 Z2686 84) 120),Z4025,Z1531⟩⟩,⟨⟨Z497,(R u101 Z1932 101),(R u121 (R u91 Z3040 91) 121),Z497⟩,⟨(R u81 (R u65 Z843 65) 81),Z2235,Z3319,(R u81 (R u65 Z843 65) 81)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2432,Z3886,(R (R Z1339 u89 89) u122 122)⟩,⟨Z1553,(R u120 Z2781 120),Z4064,Z1553⟩⟩,⟨⟨Z579,Z2022,(R u121 Z3149 121),Z579⟩,⟨(R u84 (R Z1017 u83 83) 84),Z2262,Z3445,(R u84 (R Z1017 u83 83) 84)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R u121 Z2516 121),Z3958,(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u91 Z1598 91),Z2806,Z4107,(R u91 Z1598 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1630,(R u120 Z2833 120),Z4113⟩,⟨Z596,(R u120 Z2053 120),Z3194,Z596⟩,⟨Z1023,Z2267,Z3569,Z1023⟩,⟨(R u84 Z1435 84),(R u121 (R u81 Z2532 81) 121),Z3965,(R u84 Z1435 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1761 u66 66) u97 97),(R u120 Z2910 120),Z4138⟩,⟨(R u71 Z739 71),(R Z2164 u122 122),Z3257,(R u71 Z739 71)⟩,⟨Z1125,Z2342,Z3716,Z1125⟩,⟨Z1502,Z2650,Z4009,Z1502⟩⟩,⟨⟨Z443,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2954 57) 58),Z4157⟩,⟨Z791,Z2222,(R u120 Z3295 120),Z791⟩,⟨(R u120 Z1224 120),Z2383,Z3860,(R u120 Z1224 120)⟩,⟨Z1536,(R u120 (R u84 Z2692 84) 120),Z4031,Z1536⟩⟩,⟨⟨(R u91 Z538 91),(R u101 Z1939 101),(R Z3100 u122 122),(R u91 Z538 91)⟩,⟨Z881,Z2242,Z3382,Z881⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2458,Z3941,(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩,⟨Z1569,(R u120 Z2790 120),Z4073,Z1569⟩⟩⟩,⟨⟨⟨Z159,Z1636,(R u120 Z2841 120),Z4121⟩,⟨Z602,Z2059,(R Z3206 u122 122),Z602⟩,⟨(R u81 Z1056 81),Z2273,Z3616,(R u81 Z1056 81)⟩,⟨(R u84 Z1440 84),(R Z2589 u122 122),Z3972,(R u84 Z1440 84)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1814 u67 67) u97 97),(R u121 Z2937 121),Z4142⟩,⟨(R u71 Z748 71),(R Z2169 u122 122),Z3261,(R u71 Z748 71)⟩,⟨(R u71 Z1158 71),Z2361,Z3760,(R u71 Z1158 71)⟩,⟨Z1511,(R u120 Z2678 120),Z4016,Z1511⟩⟩,⟨⟨Z454,(R u101 Z1895 101),(R u121 Z3027 121),Z4165⟩,⟨Z801,Z2228,Z3303,Z801⟩,⟨Z1288,Z2409,Z3866,Z1288⟩,⟨Z1543,(R u101 Z2729 101),Z4055,Z1543⟩⟩,⟨⟨Z569,(R u37 (R u7 Z1973 7) 37),(R u121 Z3132 121),Z569⟩,⟨(R u81 Z895 81),Z2252,Z3424,(R u81 Z895 81)⟩,⟨(R u91 Z1421 91),Z2463,Z3950,(R u91 Z1421 91)⟩,⟨(R u91 Z1586 91),(R u120 Z2794 120),Z4078,(R u91 Z1586 91)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1657,(R u120 Z2888 120),Z4128⟩,⟨Z635,(R (R Z2112 u73 73) u97 97),Z3211,Z635⟩,⟨(R Z1073 u69 69),(R u101 Z2304 101),Z3665,(R Z1073 u69 69)⟩,⟨Z1476,Z2594,Z3977,Z1476⟩⟩,⟨⟨(R u71 Z366 71),Z1845,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4147⟩,⟨Z770,(R Z2195 u59 59),Z3271,Z770⟩,⟨(R u71 Z1175 71),Z2367,Z3764,(R u71 Z1175 71)⟩,⟨Z1515,(R u84 Z2683 84),Z4022,Z1515⟩⟩,⟨⟨Z485,(R u37 Z1906 37),(R u121 Z3037 121),Z485⟩,⟨Z807,Z2232,(R u120 Z3307 120),Z807⟩,⟨(R (R Z1336 u89 89) u122 122),Z2420,Z3881,(R (R Z1336 u89 89) u122 122)⟩,⟨Z1547,(R u101 Z2746 101),Z4060,Z1547⟩⟩,⟨⟨Z574,(R u101 (R u71 Z1999 71) 101),(R u121 Z3142 121),Z574⟩,⟨(R u84 Z905 84),Z2258,Z3434,(R u84 Z905 84)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z2484,Z3954,(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u91 Z1591 91),Z2798,Z4104,(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z1749,(R u120 Z2906 120),Z4133⟩,⟨Z675,Z2150,(R Z3236 u59 59),Z675⟩,⟨Z1104,Z2329,Z3707,Z1104⟩,⟨(R Z1498 u89 89),(R Z2645 u83 83),Z4001,(R Z1498 u89 89)⟩⟩,⟨⟨(R u71 Z370 71),Z1852,(R u58 (R u57 Z2950 57) 58),Z4152⟩,⟨Z777,Z2218,Z3283,Z777⟩,⟨(R u84 Z1209 84),Z2374,Z3820,(R u84 Z1209 84)⟩,⟨Z1532,(R u84 Z2688 84),Z4026,Z1532⟩⟩,⟨⟨Z500,(R u101 Z1933 101),(R u121 (R u91 Z3041 91) 121),Z500⟩,⟨(R u81 (R u65 Z847 65) 81),Z2236,Z3321,(R u81 (R u65 Z847 65) 81)⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2433,Z3903,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩,⟨Z1557,(R u120 Z2783 120),Z4069,Z1557⟩⟩,⟨⟨Z581,Z2029,(R u121 Z3150 121),Z581⟩,⟨(R u84 (R Z1018 u83 83) 84),Z2263,Z3452,(R u84 (R Z1018 u83 83) 84)⟩,⟨(R u91 Z1430 91),(R u121 Z2519 121),Z3959,(R u91 Z1430 91)⟩,⟨Z1603,Z2817,Z4108,Z1603⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1631,(R u120 Z2834 120),Z4115⟩,⟨Z597,(R u120 Z2054 120),Z3198,Z597⟩,⟨(R u81 Z1050 81),Z2268,Z3589,(R u81 Z1050 81)⟩,⟨Z1436,Z2541,Z3968,Z1436⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1763 u66 66) u97 97),(R u120 Z2911 120),Z4139⟩,⟨(R u71 Z740 71),(R Z2166 u122 122),Z3258,(R u71 Z740 71)⟩,⟨Z1126,Z2344,Z3719,Z1126⟩,⟨Z1503,Z2655,Z4011,Z1503⟩⟩,⟨⟨Z444,(R u101 Z1889 101),(R u58 (R u57 Z2955 57) 58),Z4159⟩,⟨Z794,Z2223,(R u120 Z3298 120),Z794⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2385,Z3861,(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1537,(R u84 Z2693 84),Z4032,Z1537⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R u101 Z1940 101),(R Z3101 u122 122),(R (R Z541 u67 67) u73 73)⟩,⟨(R u84 (R u81 Z891 81) 84),Z2243,Z3384,(R u84 (R u81 Z891 81) 84)⟩,⟨Z1394,Z2460,Z3942,Z1394⟩,⟨(R u91 Z1580 91),(R u120 Z2791 120),Z4074,(R u91 Z1580 91)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1641,Z2847,Z4123⟩,⟨Z609,(R u121 Z2093 121),(R Z3207 u122 122),Z609⟩,⟨Z1058,Z2274,Z3618,Z1058⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z2591 u122 122),Z3973,(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨Z360,(R (R Z1817 u67 67) u97 97),(R u121 Z2939 121),Z4144⟩,⟨(R u71 Z749 71),Z2170,Z3262,(R u71 Z749 71)⟩,⟨(R u71 Z1163 71),Z2362,Z3761,(R u71 Z1163 71)⟩,⟨Z1512,(R u120 Z2679 120),Z4018,Z1512⟩⟩,⟨⟨Z478,(R u101 Z1896 101),(R u121 Z3028 121),Z4166⟩,⟨Z802,Z2229,(R u120 Z3304 120),Z802⟩,⟨(R Z1309 u25 25),Z2411,Z3868,(R Z1309 u25 25)⟩,⟨Z1544,(R u101 Z2736 101),Z4056,Z1544⟩⟩,⟨⟨Z571,(R u37 (R u7 Z1974 7) 37),(R u121 Z3136 121),Z571⟩,⟨(R u81 Z899 81),Z2253,Z3427,(R u81 Z899 81)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z2472,Z3951,(R u91 (R u84 Z1422 84) 91)⟩,⟨Z1588,(R u120 Z2795 120),Z4091,Z1588⟩⟩⟩,⟨⟨⟨Z261,Z1658,(R u120 Z2896 120),Z4129⟩,⟨(R (R Z646 u69 69) u73 73),Z2117,(R (R Z3232 u59 59) u61 61),(R (R Z646 u69 69) u73 73)⟩,⟨Z1076,(R u101 Z2310 101),Z3666,Z1076⟩,⟨(R Z1494 u89 89),(R (R Z2615 u49 49) u59 59),Z3978,(R Z1494 u89 89)⟩⟩,⟨⟨(R u71 Z367 71),Z1847,(R u58 (R u57 Z2947 57) 58),Z4148⟩,⟨Z772,Z2201,Z3274,Z772⟩,⟨Z1182,Z2369,Z3784,Z1182⟩,⟨Z1516,(R u120 Z2684 120),Z4023,Z1516⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u37 Z1907 37),(R u121 (R u91 Z3038 91) 121),(R (R Z488 u66 66) u73 73)⟩,⟨Z808,Z2233,(R u120 Z3308 120),Z808⟩,⟨(R (R Z1337 u89 89) u122 122),Z2427,Z3883,(R (R Z1337 u89 89) u122 122)⟩,⟨Z1550,Z2748,Z4062,Z1550⟩⟩,⟨⟨Z576,(R u101 (R u71 Z2000 71) 101),(R u121 Z3143 121),Z576⟩,⟨Z908,Z2260,Z3437,Z908⟩,⟨(R u91 Z1427 91),Z2485,Z3955,(R u91 Z1427 91)⟩,⟨(R u91 Z1592 91),Z2799,Z4105,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z1752,(R u120 Z2907 120),Z4134⟩,⟨Z678,Z2154,Z3241,Z678⟩,⟨Z1119,Z2330,Z3708,Z1119⟩,⟨(R Z1499 u89 89),(R Z2646 u83 83),Z4002,(R Z1499 u89 89)⟩⟩,⟨⟨Z386,Z1867,(R u58 (R u57 Z2951 57) 58),Z4153⟩,⟨Z778,Z2219,Z3291,Z778⟩,⟨(R u84 Z1213 84),Z2375,Z3823,(R u84 Z1213 84)⟩,⟨Z1533,(R u84 Z2689 84),Z4027,Z1533⟩⟩,⟨⟨(R Z519 u27 27),(R u101 Z1934 101),Z3052,(R Z519 u27 27)⟩,⟨(R u81 (R u65 Z856 65) 81),Z2239,Z3322,(R u81 (R u65 Z856 65) 81)⟩,⟨(R u91 (R (R Z1389 u83 83) u89 89) 91),Z2434,Z3933,(R u91 (R (R Z1389 u83 83) u89 89) 91)⟩,⟨Z1562,Z2784,Z4070,Z1562⟩⟩,⟨⟨Z583,(R Z2034 u56 56),Z3158,Z583⟩,⟨(R u84 (R Z1020 u83 83) 84),Z2264,Z3458,(R u84 (R Z1020 u83 83) 84)⟩,⟨(R u84 Z1431 84),(R u121 (R u81 Z2523 81) 121),Z3961,(R u84 Z1431 84)⟩,⟨Z1606,Z2821,Z4109,Z1606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478369 ok2478369)
