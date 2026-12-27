import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s16746 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11007123492) (lf 90117) (lf 90117)) (node (lf 855780147877691534) (lf 129753378816036) (lf 855780147877691534) (lf 855780147877691534)) (lf 123709622493385) (lf 3539327)) (node (node (lf 13624254603) (lf 129752774836272) (lf 13624254603) (lf 13624254603)) (node (lf 9076626847213796245654) (lf 9002758795676143108132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638257863) (lf 6420241635954756255760)) (node (node (lf 1237015) (lf 90169080578056) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 882806687403638840) (lf 12819292319) (lf 12819292319)) (lf 1103514964915290292) (lf 123159530815534)) (node (node (lf 819750800901554310) (lf 8707908112678497615880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 9076897090125446414440) (lf 57729259970569) (lf 57729259970569)) (lf 3490079) (lf 1130504670667014152))) (node (node (node (lf 1409359877) (lf 15838961772) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 15838576688) (lf 1466419) (lf 1466419)) (lf 15101321375) (lf 864785697394393132)) (node (node (lf 918828891447050372) (lf 1130533261190987832) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105565532897460) (lf 9076626836764408348708) (lf 105565532897460) (lf 105565532897460)) (lf 15906726091) (lf 123158993698832)) (node (node (lf 14563860617) (lf 6789140484234552836104) (lf 14563860617) (lf 14563860617)) (node (lf 140750441906360) (lf 9076897063737167347768) (lf 140750441906360) (lf 140750441906360)) (lf 7986815065) (lf 109963377180726)) (node (node (lf 3288637449) (lf 747674507178983436) (lf 3288637449) (lf 3288637449)) (lf 1044945627757707400) (lf 3522875) (lf 140747891343368))) (node (node (node (lf 1105927) (lf 1062939682415673380) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 13288210502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1892515) (lf 138550546030644)) (node (node (lf 783705509597364358) (lf 138001997496390) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466523) (lf 7969822193439333613606) (lf 1466523) (lf 1466523)) (lf 7449927727) (lf 963886879093735454)) (node (node (lf 1302559) (lf 1044909887320358920) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 9003056050843736145988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9445872513900345131196) (lf 963886881375436864)) (node (node (lf 11745452171) (lf 6125057700878335901710) (lf 11745452171) (lf 11745452171)) (lf 14430150867) (lf 3293511) (lf 1130485979371716622))) (node (node (node (lf 13355835527) (lf 1062940781927301158) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 135254426697816) (lf 1499191) (lf 1499191)) (lf 15906676933) (lf 14228750531)) (node (node (lf 79724123619464) (lf 1130531064315183192) (lf 79724123619464) (lf 79724123619464)) (node (lf 16980091061) (lf 107757508788272) (lf 16980091061) (lf 16980091061)) (lf 16443662547) (lf 963882481986748460)) (node (node (lf 1400995) (lf 7969885227341442498568) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1153055658313941062) (lf 1646665) (lf 1646665)) (lf 3178761) (lf 15034138710)) (node (node (lf 1062952877763674276) (lf 6789140491931134230550) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1540295949653041222) (lf 3162479) (lf 1071941932995690510)))) (node (node (node (node (lf 1138821) (lf 2056240) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 11140464678) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1008925627905638600) (lf 112163273441296)) (node (node (lf 3020038157) (lf 138005084799024) (lf 3020038157) (lf 3020038157)) (node (lf 3825655861) (lf 882795691481890852) (lf 3825655861) (lf 3825655861)) (lf 16040911015) (lf 954857688666570768)) (node (node (lf 10671546515) (lf 107761266884616) (lf 10671546515) (lf 10671546515)) (node (lf 11806208975238779568176) (lf 8560181064089500958776) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 974903) (lf 105565196386356)) (node (node (lf 8486322024707295297670) (lf 78074720927756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57730333745161) (lf 3457321) (lf 1130512367248523272))) (node (node (node (lf 4630683653) (lf 16846340214) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 107764488110136) (lf 12282405043) (lf 12282405043)) (lf 140752589668568) (lf 138550009159724)) (node (node (lf 25840603766799) (lf 1130538758749208632) (lf 25840603766799) (lf 25840603766799)) (node (lf 417835) (lf 8560262117887677497380) (lf 417835) (lf 417835)) (lf 1639370194860933164) (lf 6420241643651337650206)) (node (node (lf 14564139157) (lf 747672308155727880) (lf 14564139157) (lf 14564139157)) (node (lf 1630403) (lf 9076689904751377694788) (lf 1630403) (lf 1630403)) (lf 7852597305) (lf 123158994010166)) (node (node (lf 7046733833) (lf 972854491231944716) (lf 7046733833) (lf 7046733833)) (lf 13758980235) (lf 3440961) (lf 747682759690207244))) (node (node (node (lf 4764803079) (lf 137999849750566) (lf 4764803079) (lf 4764803079)) (node (lf 134702859493557) (lf 130855172161606) (lf 134702859493557) (lf 134702859493557)) (lf 8929278100447367282850) (lf 112163072270400)) (node (node (lf 1187857) (lf 1130531063107223622) (lf 1187857) (lf 1187857)) (node (lf 2056347) (lf 882796791798988838) (lf 2056347) (lf 2056347)) (lf 131407344877742) (lf 7084333445201925619756)) (node (node (lf 855771350710796430) (lf 828737103596027912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 1044943972181082182) (lf 1630279) (lf 1630279)) (lf 210014640652350) (lf 13691846728)) (node (node (lf 59926672416805) (lf 108861583835156) (lf 59926672416805) (lf 59926672416805)) (lf 134704738771141) (lf 3244369) (lf 747682759824424974))) (node (node (node (lf 1122313) (lf 1130538757541249062) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 135255768875116) (lf 65424633159703) (lf 65424633159703)) (lf 15369543845) (lf 14362894422)) (node (node (lf 1543675923) (lf 1130533264412213352) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 108857020432432) (lf 4362592303) (lf 4362592303)) (lf 2007157) (lf 963886880033259564)) (node (node (lf 88255274414894044026257412) (lf 1153030365385375752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 1062977062656868432) (lf 40136939708425) (lf 40136939708425)) (lf 3195149) (lf 138553499238486)) (node (node (lf 1433647) (lf 8560117995003019984918) (lf 1433647) (lf 1433647)) (lf 8191327264458147414166) (lf 3482023) (lf 1044920335634071572)))) (node (node (node (node (lf 1335431) (lf 16845930564) (lf 1335431) (lf 1335431)) (node (lf 26941189365777) (lf 130853024677926) (lf 26941189365777) (lf 26941189365777)) (lf 1826971) (lf 864780749256523806)) (node (node (lf 112709673787531) (lf 1130511270958104632) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362543157) (lf 1062939679261065252) (lf 4362543157) (lf 4362543157)) (lf 9076870068535266164902) (lf 1008901983706660880)) (node (node (lf 14429708439) (lf 127552476479496) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047669808) (lf 1098979471933440056) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 135805928259798) (lf 13691682868)) (node (node (lf 7046750245) (lf 101164465455116) (lf 7046750245) (lf 7046750245)) (lf 119310502125705) (lf 3359023) (lf 1044920334828765192))) (node (node (node (lf 11074084997) (lf 90170355744804) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 127555697705016) (lf 16308953267) (lf 16308953267)) (lf 106994141370981130044981282) (lf 900815593925050414)) (node (node (lf 87420906365067) (lf 107762542051396) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548459) (lf 1153049058962374692) (lf 1548459) (lf 1548459)) (lf 15906676909) (lf 954868684722536478)) (node (node (lf 118759605059732) (lf 7969741112153366380552) (lf 118759605059732) (lf 118759605059732)) (node (lf 1459221259681833026) (lf 1062957271447371844) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1693418338862825528) (lf 123159530881078)) (node (node (lf 7046897673) (lf 8707836057283482812428) (lf 7046897673) (lf 7046897673)) (lf 129756131049668) (lf 3178821) (lf 828747552983023628))) (node (node (node (lf 4764917767) (lf 1130511269750145062) (lf 4764917767) (lf 4764917767)) (node (lf 134702859460773) (lf 14496235600) (lf 134702859460773) (lf 134702859460773)) (lf 7315693605) (lf 138551350550592)) (node (node (lf 26939175854089) (lf 127553751547984) (lf 26939175854089) (lf 26939175854089)) (node (lf 532541) (lf 9003056034351061729318) (lf 532541) (lf 532541)) (lf 17248919785) (lf 954862088592195628)) (node (node (lf 8191210140077751713934) (lf 882780299124572168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504384708614) (lf 140750776565830) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17249050817) (lf 138552693817416)) (node (node (lf 90673421184014633310388236) (lf 1098959680724140052) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 972894631594852500) (lf 3514795) (lf 882790748645785614))) (node (node (node (lf 13490004103) (lf 107762541953072) (lf 13490004103) (lf 13490004103)) (node (lf 101717107957927) (lf 17181884534) (lf 101717107957927) (lf 101717107957927)) (lf 7986864231) (lf 2064547)) (node (node (lf 1220629) (lf 1130538761970434152) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 140750776483888) (lf 516151) (lf 516151)) (lf 139104664576181) (lf 7896026214343152943150)) (node (node (lf 1026919682631049378) (lf 1071931485487497224) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745223) (lf 140753058463824) (lf 57730333745223) (lf 57730333745223)) (lf 3277077) (lf 1130485978969063432)) (node (node (lf 61026049810471) (lf 91270471270436) (lf 61026049810471) (lf 61026049810471)) (lf 9076798001593970114710) (lf 3539321) (lf 85222217875478)))) (node (node (node (node (lf 1335443) (lf 2056272) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 13288128560) (lf 4362477613) (lf 4362477613)) (lf 2056395) (lf 138549068849182)) (node (node (lf 112711552835717) (lf 138001057972280) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115288719541) (lf 7305739405685070168100) (lf 106115288719541) (lf 106115288719541)) (lf 15638257865) (lf 954868683783012368)) (node (node (lf 118209782210711) (lf 135249057988616) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115624304824) (lf 9076770962947600744504) (lf 106115624304824) (lf 106115624304824)) (lf 135805122822326) (lf 1135024765921837108)) (node (node (lf 3825524745) (lf 17181016076) (lf 3825524745) (lf 3825524745)) (lf 128106595131529) (lf 3408183) (lf 1130534357481406472))) (node (node (node (lf 13221601413) (lf 891802896575283236) (lf 13221601413) (lf 13221601413)) (node (lf 31339638464533) (lf 118760409858116) (lf 31339638464533) (lf 31339638464533)) (lf 1876163) (lf 138550143377454)) (node (node (lf 96217938927759) (lf 1130531062973005892) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564843) (lf 1044926379994775590) (lf 1564843) (lf 1564843)) (lf 139104127393965) (lf 123158993813534)) (node (node (lf 1302683) (lf 882780298319101960) (lf 1302683) (lf 1302683)) (node (lf 1459221259480481796) (lf 140750642348100) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2056427) (lf 123158994092096)) (node (node (lf 3154485291) (lf 101164599672846) (lf 3154485291) (lf 3154485291)) (lf 129756131000460) (lf 3293509) (lf 1044920335097200652))) (node (node (node (lf 11208302727) (lf 137999850012710) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 16509747280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16443580645) (lf 13423370312)) (node (node (lf 44531361882121) (lf 135250333057104) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953559221) (lf 1044936275599491120) (lf 12953559221) (lf 12953559221)) (lf 17181802728) (lf 1008911881190506540)) (node (node (lf 352291) (lf 9002893888271801679880) (lf 352291) (lf 352291)) (node (lf 963880284776317062) (lf 8781695123058330501190) (lf 963880284776317062) (lf 963880284776317062)) (lf 3260675) (lf 15034122444)) (node (node (lf 103915460010125) (lf 118757322850326) (lf 103915460010125) (lf 103915460010125)) (lf 65426915254343) (lf 3195245) (lf 137998239399950))) (node (node (node (lf 13490069641) (lf 16844980272) (lf 13490069641) (lf 13490069641)) (node (lf 135801968320663) (lf 7305658340891777351716) (lf 135801968320663) (lf 135801968320663)) (lf 7986798631) (lf 15034122403)) (node (node (lf 117110136283283) (lf 78074452492296) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575607) (lf 1062968266563715120) (lf 12953575607) (lf 12953575607)) (lf 134705544077493) (lf 116561924177966)) (node (node (lf 1368103) (lf 8560262102494514708488) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 8781695132953935151192) (lf 57729796874309) (lf 57729796874309)) (lf 3375389) (lf 1130494775062216712)) (node (node (lf 131403384971431) (lf 108862657576996) (lf 131403384971431) (lf 131403384971431)) (lf 119311441764553) (lf 3359103) (lf 972862741730230294))))) (node (node (node (node (node (lf 90119) (lf 11141341222) (lf 90119) (lf 90119)) (node (lf 1071961176664260774) (lf 134151425392676) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15101272277) (lf 105564055560256)) (node (node (lf 11476787339) (lf 138004547862576) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 9076545771971115532324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638257831) (lf 7084324422609508073488)) (node (node (lf 47832447049751) (lf 91268592222216) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 8560172056890246201400) (lf 12819226783) (lf 12819226783)) (lf 1135041811574325428) (lf 138553498910766)) (node (node (lf 1035927981531652258) (lf 9003056017858387312648) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 57730333810761) (lf 3326245) (lf 882790748243132424))) (node (node (node (lf 2483101701) (lf 15973179502) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 15972810800) (lf 3691421747) (lf 3691421747)) (lf 14967038111) (lf 112161730093100)) (node (node (lf 918828891648401540) (lf 1071957876786708536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 516157) (lf 8560172045895129923620) (lf 516157) (lf 516157)) (lf 9224444023324234301610) (lf 14228258832)) (node (node (lf 14564139159) (lf 8560027915313891016712) (lf 14564139159) (lf 14564139159)) (node (lf 565315) (lf 891820483728162884) (lf 565315) (lf 565315)) (lf 7986815033) (lf 7896107283534492270646)) (node (node (lf 7046832165) (lf 828739301008605196) (lf 7046832165) (lf 7046832165)) (lf 1044953874296258696) (lf 3350935) (lf 698139315498287116))) (node (node (node (lf 1006706695) (lf 1071946881670430756) (lf 1006706695) (lf 1006706695)) (node (lf 101716973740197) (lf 118760544075846) (lf 101716973740197) (lf 101716973740197)) (lf 1990891) (lf 864791194952532022)) (node (node (lf 783713206245908618) (lf 972886381565771846) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2056371) (lf 8560118003799113007142) (lf 2056371) (lf 2056371)) (lf 1648378493627318318) (lf 1008923974879068190)) (node (node (lf 157234323775510) (lf 140746615554056) (lf 157234323775510) (lf 157234323775510)) (node (lf 8412634141899923931268) (lf 9076843027138708570180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1153060609606975676) (lf 138552693751872)) (node (node (lf 15772016811) (lf 828740400520232974) (lf 15772016811) (lf 15772016811)) (lf 14295916691) (lf 3342663) (lf 10403037198))) (node (node (node (lf 11208417415) (lf 1130533259983028262) (lf 11208417415) (lf 11208417415)) (node (lf 31339772698647) (lf 17181638744) (lf 31339772698647) (lf 31339772698647)) (lf 15906676901) (lf 15034056771)) (node (node (lf 9731948684) (lf 1130533263338471512) (lf 9731948684) (lf 9731948684)) (node (lf 16980091053) (lf 972885277557686320) (lf 16980091053) (lf 16980091053)) (lf 16577880275) (lf 123158993928236)) (node (node (lf 1466531) (lf 8560181037701221892104) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 1044953867785797712) (lf 44535120453701) (lf 44535120453701)) (lf 3211529) (lf 16913186902)) (node (node (lf 1062944631225090188) (lf 6789149499130388987926) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 135804250415303) (lf 3211631) (lf 1130534357884059662)))) (node (node (node (node (lf 1335429) (lf 12349300792) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 101166210285606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827027) (lf 10939924496)) (node (node (lf 3020005381) (lf 135250333057072) (lf 3020005381) (lf 3020005381)) (node (lf 3825655861) (lf 891802890870849572) (lf 3825655861) (lf 3825655861)) (lf 16577781959) (lf 1008900884195016720)) (node (node (lf 12282159251) (lf 108860778528776) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568176) (lf 9076689898154307928120) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986667575) (lf 954868686198931508)) (node (node (lf 3288653861) (lf 90169349013516) (lf 3288653861) (lf 3288653861)) (lf 128106595147973) (lf 3375405) (lf 85221278613512))) (node (node (node (lf 4630814725) (lf 2097307) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 108863999754296) (lf 12148170899) (lf 12148170899)) (lf 17181712606) (lf 810743601377476654)) (node (node (lf 25840603750411) (lf 140749837656120) (lf 25840603750411) (lf 25840603750411)) (node (lf 1414164371881738282) (lf 8707836070477622345764) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 16980484331) (lf 7084324430306089467934)) (node (node (lf 14564139145) (lf 6789149491433807593480) (lf 14564139145) (lf 14564139145)) (node (lf 1663171) (lf 1153030369411907652) (lf 1663171) (lf 1663171)) (lf 7852466233) (lf 117659958689846)) (node (node (lf 3825606665) (lf 9076626823570268815372) (lf 3825606665) (lf 3825606665)) (lf 1053954476615417994) (lf 3473729) (lf 1130494775330652172))) (node (node (node (lf 1543626759) (lf 828753601303609382) (lf 1543626759) (lf 1543626759)) (node (lf 101716973625493) (lf 134153707094086) (lf 101716973625493) (lf 101716973625493)) (lf 7047258181) (lf 116561118781504)) (node (node (lf 9346855575561) (lf 1071965573368102982) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150015983770) (lf 891803991053746214) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040960233) (lf 95669054717996)) (node (node (lf 999886538786652302) (lf 8560117987306438590472) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027664485213765386246) (lf 1071965570347958342) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 25636552766) (lf 123158994157640)) (node (node (lf 59926672416781) (lf 135249863294996) (lf 59926672416781) (lf 59926672416781)) (lf 119311307415701) (lf 3424599) (lf 1130494775464869902))) (node (node (node (lf 4899086345) (lf 140748629696550) (lf 4899086345) (lf 4899086345)) (node (lf 93696104730989123407855654) (lf 17181802604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1892455) (lf 1835171)) (node (node (lf 3422740499) (lf 1071984265065775208) (lf 3422740499) (lf 3422740499)) (node (lf 4362592287) (lf 972886377069330480) (lf 4362592287) (lf 4362592287)) (lf 7852679221) (lf 123159530799148)) (node (node (lf 99517413499013) (lf 972852292208951304) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 1071984262045827152) (lf 48933703852103) (lf 48933703852103)) (lf 3244301) (lf 698134917183275016)) (node (node (lf 26941189316623) (lf 7305793441184017317910) (lf 26941189316623) (lf 26941189316623)) (lf 9076798002144061571222) (lf 3252619) (lf 16845553686)))) (node (node (node (node (lf 1597575) (lf 13288824902) (lf 1597575) (lf 1597575)) (node (lf 4362477615) (lf 135251071254566) (lf 4362477615) (lf 4362477615)) (lf 1728715) (lf 864777994370547742)) (node (node (lf 95117487743109) (lf 891813891691561016) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362543157) (lf 1071946878650023972) (lf 4362543157) (lf 4362543157)) (lf 1908841) (lf 100065222246416)) (node (node (lf 12282159239) (lf 129751499767816) (lf 12282159239) (lf 12282159239)) (node (lf 1441187618913452080) (lf 140749837041720) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 135805928259766) (lf 123158993993780)) (node (node (lf 3825606695) (lf 9395896332) (lf 3825606695) (lf 3825606695)) (lf 128106595147913) (lf 3506479) (lf 1130531058946473992))) (node (node (node (lf 13221568645) (lf 137999715532836) (lf 13221568645) (lf 13221568645)) (node (lf 16308920467) (lf 135252279214136) (lf 16308920467) (lf 16308920467)) (lf 1892581) (lf 112161864310830)) (node (node (lf 96216999387275) (lf 138001863278660) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548443) (lf 828753594659766310) (lf 1548443) (lf 1548443)) (lf 16980484301) (lf 1008911880250982430)) (node (node (lf 972878684649324680) (lf 8560036922513145774088) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1459205866317692932) (lf 1071964470836330564) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1693417238545760312) (lf 1008923976489680950)) (node (node (lf 10920940896786848202788) (lf 90169483231246) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 112713499443340) (lf 3195205) (lf 882790748511567884))) (node (node (node (lf 4765048839) (lf 891803996086911014) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 15570108496) (lf 134702322458773) (lf 134702322458773)) (lf 7852564549) (lf 112163608395843)) (node (node (lf 44531361898505) (lf 138004279394384) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094074925) (lf 1153049059096592422) (lf 4094074925) (lf 4094074925)) (lf 15973843176) (lf 1008905284120641580)) (node (node (lf 1335331) (lf 7969876220142187741192) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 8560262136579375169606) (lf 127008023060679) (lf 127008023060679)) (lf 141304224555201) (lf 138553499123784)) (node (node (lf 90673421238059478307602444) (lf 90170020102166) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1098997070630109332) (lf 3195235) (lf 891797947900542990))) (node (node (node (lf 9731907717) (lf 108862053597232) (lf 9731907717) (lf 9731907717)) (node (lf 105015777091751) (lf 747687701318516772) (lf 105015777091751) (lf 105015777091751)) (lf 7449927751) (lf 2064451)) (node (node (lf 1243022085866012676) (lf 1130537662727225452) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4228243487) (lf 118753162035248) (lf 4228243487) (lf 4228243487)) (lf 139104664461525) (lf 105564793733166)) (node (node (lf 1026915284114751620) (lf 1098953083654373384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 140753863868496) (lf 48933166964745) (lf 48933166964745)) (lf 3162391) (lf 10402988040)) (node (node (lf 61026049777679) (lf 11006246948) (lf 61026049777679) (lf 61026049777679)) (lf 1777753) (lf 3187075) (lf 137998776008726)))) (node (node (node (node (lf 7158066364012550996100) (lf 14496784472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288702993) (lf 655408) (lf 3288702993) (lf 3288702993)) (lf 1663131) (lf 783720904101576748)) (node (node (lf 774698310208405636) (lf 1130522266074546232) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416639157) (lf 7969822192339821985828) (lf 12416639157) (lf 12416639157)) (lf 128108541542600) (lf 1008911879311458320)) (node (node (lf 7896026205551422750854) (lf 17180983304) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231151800) (lf 9003056044246666379320) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986913385) (lf 138553498959924)) (node (node (lf 7046897703) (lf 738667307924226060) (lf 7046897703) (lf 7046897703)) (lf 128107668906121) (lf 3424567) (lf 1130537656016338952))) (node (node (node (lf 11074183301) (lf 1130512369127571492) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864357) (lf 127556503011396) (lf 64325255864357) (lf 64325255864357)) (lf 1876131) (lf 819754099167117364)) (node (node (lf 96217938911371) (lf 1130537660042870852) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564827) (lf 140748628820006) (lf 1564827) (lf 1564827)) (lf 9298226494919463764140) (lf 138552156602398)) (node (node (lf 1269907) (lf 891787497708060680) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 8560262135479863541828) (lf 117111747322053) (lf 117111747322053)) (lf 141304224719085) (lf 117660629778496)) (node (node (lf 11745468587) (lf 9530114062) (lf 11745468587) (lf 11745468587)) (lf 184723389874192) (lf 3162439) (lf 1062934733606715404))) (node (node (node (lf 13355786375) (lf 1130522264866586662) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 2097232) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15638241477) (lf 138551887462467)) (node (node (lf 44533509398541) (lf 138005219033168) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953559213) (lf 1107986671322202160) (lf 12953559213) (lf 12953559213)) (lf 1990771) (lf 918844286689673260)) (node (node (lf 417827) (lf 9076680864566774104072) (lf 417827) (lf 417827)) (node (lf 1035937878814244998) (lf 9003056051943247773766) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3350935) (lf 123159665279062)) (node (node (lf 130304812884133) (lf 127553416003606) (lf 130304812884133) (lf 130304812884133)) (lf 48934106488855) (lf 3244397) (lf 972862741193359374))) (node (node (node (lf 900799099506311300) (lf 138003205521456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7010591510958326464662) (lf 7969741127546529169444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6912794663) (lf 16913170595)) (node (node (lf 12147925125) (lf 7231799291609604079624) (lf 12147925125) (lf 12147925125)) (node (lf 12953575599) (lf 140751984590896) (lf 12953575599) (lf 12953575599)) (lf 1135041812513980628) (lf 123158993944622)) (node (node (lf 3691372583) (lf 8707836055084459556872) (lf 3691372583) (lf 3691372583)) (node (lf 44535120437257) (lf 9003056061838852423768) (lf 44535120437257) (lf 44535120437257)) (lf 3391773) (lf 85221278351368)) (node (node (lf 105015105872015) (lf 11006509092) (lf 105015105872015) (lf 105015105872015)) (lf 14564384981) (lf 3383707) (lf 1044920335768289302))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16845684774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071952929991475342) (lf 135250937036836) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14564368585) (lf 774708755769425936)) (node (node (lf 13624270987) (lf 130852286480432) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 1153012775078117412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577847527) (lf 918828891647606800)) (node (node (lf 10256777031044682629126) (lf 9127198728) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144030826654) (lf 1153029269094957112) (lf 864796144030826654) (lf 864796144030826654)) (lf 2023543) (lf 100067638165556)) (node (node (lf 1035923583015338118) (lf 9076842994153359736840) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 48933703852041) (lf 3309863) (lf 1130511267736879112))) (node (node (node (lf 4630585349) (lf 16846274670) (lf 4630585349) (lf 4630585349)) (node (lf 3557187603) (lf 16509747248) (lf 3557187603) (lf 3557187603)) (lf 141302345490649) (lf 112163273670700)) (node (node (lf 1171471) (lf 1130534360702631992) (lf 1171471) (lf 1171471)) (node (lf 499755) (lf 8560181053094384680996) (lf 499755) (lf 499755)) (lf 1941613) (lf 117657408552976)) (node (node (lf 12416360585) (lf 8707601867903835865096) (lf 12416360585) (lf 12416360585)) (node (lf 581699) (lf 7969885260326791331908) (lf 581699) (lf 581699)) (lf 7986683961) (lf 116561924243510)) (node (node (lf 3825508361) (lf 891789696731316236) (lf 3825508361) (lf 3825508361)) (lf 1044953874296242312) (lf 3375425) (lf 10403020812))) (node (node (node (lf 1543577607) (lf 140748495478820) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025331) (lf 127556637229126) (lf 134702591025331) (lf 134702591025331)) (lf 1925283) (lf 138550680248374)) (node (node (lf 783713206245908614) (lf 1130522267014070342) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1400987) (lf 9002839861568947552294) (lf 1400987) (lf 1400987)) (lf 16040943791) (lf 1135024764445442078)) (node (node (lf 157234323775502) (lf 7231952413996934955016) (lf 157234323775502) (lf 157234323775502)) (node (lf 8412670170696942895236) (lf 1153055658179723332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1153060609606910140) (lf 1008923977160769600)) (node (node (lf 1417261) (lf 90169885884436) (lf 1417261) (lf 1417261)) (lf 16309182611) (lf 3178833) (lf 16845488142))) (node (node (node (lf 13355901063) (lf 1071947981182058534) (lf 13355901063) (lf 13355901063)) (node (lf 65424767508503) (lf 135255500439656) (lf 65424767508503) (lf 65424767508503)) (lf 16443547845) (lf 14362632278)) (node (node (lf 9731948680) (lf 1130538760896692312) (lf 9731948680) (lf 9731948680)) (node (lf 1564735) (lf 1044942872669356080) (lf 1564735) (lf 1564735)) (lf 16577880243) (lf 117659287601196)) (node (node (lf 1351717) (lf 9002902895471056437256) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1071975465952673872) (lf 48933166964805) (lf 48933166964805)) (lf 3227913) (lf 2064608)) (node (node (lf 1062952877763674252) (lf 140747555078166) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 135804116066455) (lf 3285391) (lf 1107970730014720014)))) (node (node (node (node (lf 1597573) (lf 16845832248) (lf 1597573) (lf 1597573)) (node (lf 3288719405) (lf 127554489745446) (lf 3288719405) (lf 3288719405)) (lf 1827019) (lf 774708756708950046)) (node (node (lf 9887652990688889487364) (lf 138005219033136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362543159) (lf 972867685371478052) (lf 4362543159) (lf 4362543159)) (lf 16577781927) (lf 7084333429808762830864)) (node (node (lf 10671546503) (lf 9127460872) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702584) (lf 1153030368606601272) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 135805995245751) (lf 1008911881727377460)) (node (node (lf 3825524773) (lf 91268860657676) (lf 3825524773) (lf 3825524773)) (lf 110514274869385) (lf 3391789) (lf 137997836746760))) (node (node (node (lf 9463472261) (lf 2097403) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 12348686392) (lf 16308936883) (lf 16308936883)) (lf 17181712600) (lf 819750800632234030)) (node (node (lf 25840603750407) (lf 891820488761327684) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564861) (lf 8707908128071660404772) (lf 1564861) (lf 1564861)) (lf 15906726061) (lf 7084333437505344225310)) (node (node (lf 101165137297544) (lf 7231871349203642138632) (lf 101165137297544) (lf 101165137297544)) (node (lf 1728707) (lf 972885277557784644) (lf 1728707) (lf 1728707)) (lf 7047159865) (lf 15033876534)) (node (node (lf 7046897713) (lf 8707754992490189996044) (lf 7046897713) (lf 7046897713)) (lf 130305886871693) (lf 3522881) (lf 85221546786828))) (node (node (node (lf 4764852231) (lf 1130504672680280102) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025317) (lf 135253218738246) (lf 134702591025317) (lf 134702591025317)) (lf 7852630117) (lf 963875884313002048)) (node (node (lf 26939175854093) (lf 1107994370387132486) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362575925) (lf 9076689888258703278118) (lf 4362575925) (lf 4362575925)) (lf 17248936173) (lf 1008901985585709100)) (node (node (lf 999903581552459926) (lf 9076626821371245559816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736542807803314182) (lf 1098987168514834502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 25636487230) (lf 117661166649416)) (node (node (lf 59926403915789) (lf 738671705970737172) (lf 59926403915789) (lf 59926403915789)) (lf 134704470204565) (lf 3490135) (lf 85221681004558))) (node (node (node (lf 9740205138888510980100) (lf 101165472088112) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104703966975552176150) (lf 135255903092846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7047274567) (lf 1835075)) (node (node (lf 10134659219) (lf 1099005862830047336) (lf 10134659219) (lf 10134659219)) (node (lf 532543) (lf 1044943972181000240) (lf 532543) (lf 532543)) (lf 7852564533) (lf 138553498894380)) (node (node (lf 125906229502117) (lf 1044909887320621064) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 1099005860212703312) (lf 57729796874311) (lf 57729796874311)) (lf 3211535) (lf 1130481580922486792)) (node (node (lf 61026184060967) (lf 882787995705966614) (lf 61026184060967) (lf 61026184060967)) (lf 9076770979996205891734) (lf 3424633) (lf 747682760361295894)))) (node (node (node (node (lf 1204363) (lf 16845946950) (lf 1204363) (lf 1204363)) (node (lf 3288719377) (lf 12348489776) (lf 3288719377) (lf 3288719377)) (lf 2056403) (lf 112160789782558)) (node (node (lf 112709673787525) (lf 1130512370469748792) (lf 112709673787525) (lf 112709673787525)) (node (lf 466997) (lf 1098968476816900132) (lf 466997) (lf 466997)) (lf 860261) (lf 918839886764048400)) (node (node (lf 14429905047) (lf 130851011411976) (lf 14429905047) (lf 14429905047)) (node (lf 141300197744825) (lf 8560262128882793775160) (lf 141300197744825) (lf 141300197744825)) (lf 135805928128694) (lf 15033860148)) (node (node (lf 3288653833) (lf 129751768203276) (lf 3288653833) (lf 3288653833)) (lf 128107668906181) (lf 3375413) (lf 1130533257969762312))) (node (node (node (lf 10000375941) (lf 828752501791981604) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 108864805060676) (lf 1482805) (lf 1482805)) (lf 1925349) (lf 11678277678)) (node (node (lf 87420906365063) (lf 1130522266879852612) (lf 87420906365063) (lf 87420906365063)) (node (lf 2056381) (lf 882796790993518630) (lf 2056381) (lf 2056381)) (lf 16980484269) (lf 109961766567966)) (node (node (lf 118759605059720) (lf 8707610875103090622472) (lf 118759605059720) (lf 118759605059720)) (node (lf 11953940559313576148996) (lf 1098986069003206724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2072827) (lf 138553498976310)) (node (node (lf 10920940896786848186376) (lf 91268994875406) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 129756131049612) (lf 3227973) (lf 891797947766325260))) (node (node (node (lf 9597689991) (lf 1130512369261789222) (lf 9597689991) (lf 9597689991)) (node (lf 6936804533563976614036) (lf 15838576720) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6778560549) (lf 112163609403464)) (node (node (lf 44533509398543) (lf 130852286480464) (lf 44533509398543) (lf 44533509398543)) (node (lf 499765) (lf 882806686598234160) (lf 499765) (lf 499765)) (lf 17181819116) (lf 1008906383632285740)) (node (node (lf 303139) (lf 8560172030501967134728) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 8781623065464292442182) (lf 118210990497927) (lf 118210990497927)) (lf 17248821441) (lf 1835212)) (node (node (lf 95119232770189) (lf 10066722838) (lf 95119232770189) (lf 95119232770189)) (lf 1098995421161226388) (lf 3228003) (lf 1130512367651176462))) (node (node (node (lf 110510650499205) (lf 138001997414448) (lf 110510650499205) (lf 110510650499205)) (node (lf 101717107859607) (lf 6789149506826970382372) (lf 101717107859607) (lf 101717107859607)) (lf 7449927719) (lf 2064579)) (node (node (lf 12147925139) (lf 76974940848136) (lf 12147925139) (lf 12147925139)) (node (lf 516143) (lf 129749620490288) (lf 516143) (lf 516143)) (lf 139104664461493) (lf 1008911881324724270)) (node (node (lf 1026919682161262724) (lf 1107960283043332104) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259986953) (lf 140753998102608) (lf 57729259986953) (lf 57729259986953)) (lf 3211543) (lf 738675560167014408)) (node (node (lf 91276186993368266130636814) (lf 101166076067876) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 5973401673) (lf 3219847) (lf 891797948437413910)))) (node (node (node (node (lf 1089541) (lf 15570526312) (lf 1089541) (lf 1089541)) (node (lf 35737416605713) (lf 14496235568) (lf 35737416605713) (lf 35737416605713)) (lf 1126021966727823514) (lf 810742501865848876)) (node (node (lf 918813498284261508) (lf 1044936279022436408) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953526455) (lf 8560118002699601379364) (lf 12953526455) (lf 12953526455)) (lf 7449976939) (lf 13691387920)) (node (node (lf 14563860629) (lf 6125057697579801018376) (lf 14563860629) (lf 14563860629)) (node (lf 140750441922748) (lf 9076843020541638803512) (lf 140750441922748) (lf 140750441922748)) (lf 7986913369) (lf 7896071254737473241142)) (node (node (lf 7046750217) (lf 7305649320498383061004) (lf 7046750217) (lf 7046750217)) (lf 1044953874296258756) (lf 3359035) (lf 1107970729612066824))) (node (node (node (lf 13221666949) (lf 1044925283906158628) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864341) (lf 135253084520516) (lf 64325255864341) (lf 64325255864341)) (lf 1990887) (lf 864790095440904244)) (node (node (lf 96217938911367) (lf 1130538759554515012) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056383) (lf 7231952430489609371686) (lf 2056383) (lf 2056383)) (lf 1957999) (lf 14228373534)) (node (node (lf 1269899) (lf 74772159791112) (lf 1269899) (lf 1269899)) (node (lf 117111747289221) (lf 8707836088069808390212) (lf 117111747289221) (lf 117111747289221)) (lf 139104664527037) (lf 15033958464)) (node (node (lf 11611234443) (lf 130851414065166) (lf 11611234443) (lf 11611234443)) (lf 22549241872) (lf 3227975) (lf 1098963530625744908))) (node (node (node (lf 10134610055) (lf 1044926383417786406) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 127557845188696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15638241445) (lf 1671331)) (node (node (lf 44533509398537) (lf 17181139024) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980123837) (lf 140749836845104) (lf 16980123837) (lf 16980123837)) (lf 7986913395) (lf 13691617324)) (node (node (lf 1351843) (lf 1153029265873731592) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 9076843028238220197958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3449251) (lf 14363033686)) (node (node (lf 130303739076749) (lf 135249997512726) (lf 130303739076749) (lf 130303739076749)) (lf 65426915254295) (lf 3309933) (lf 1130522263255973902))) (node (node (node (lf 1006739467) (lf 127553751547952) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 8560036937906308562980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040927463) (lf 138552827732054)) (node (node (lf 14295408773) (lf 7305586267904576503816) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 140753058463792) (lf 12953575583) (lf 12953575583)) (lf 1135041812513980596) (lf 117659421818926)) (node (node (lf 88859811120685952352403462) (lf 8781623031379431981064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 9076843038133824847960) (lf 57730333745221) (lf 57730333745221)) (lf 3473693) (lf 137997836484616)) (node (node (lf 131404458746023) (lf 118758262374436) (lf 131404458746023) (lf 131404458746023)) (lf 123709622509769) (lf 3441023) (lf 1071941933532561430))))) (node (node (node (node (node (lf 1106053) (lf 1269808) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 17181212708) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 15101272265) (lf 864780748316999696)) (node (node (lf 7453250302387237781643) (lf 138004682096688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 828752495148138532) (lf 1515577) (lf 1515577)) (lf 16040911047) (lf 94567664025616)) (node (node (lf 10256777044238822162438) (lf 101164197019656) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581121) (lf 891813886658396216) (lf 1581121) (lf 1581121)) (lf 974935) (lf 1008906384169156660)) (node (node (lf 1035927981061849222) (lf 9003074032256896827400) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 57729796874249) (lf 3326247) (lf 891797947497889800))) (node (node (node (lf 4630618117) (lf 16510050422) (lf 4630618117) (lf 4630618117)) (node (lf 7717969971) (lf 2097200) (lf 7717969971) (lf 7717969971)) (lf 15101313240) (lf 11544059948)) (node (node (lf 25839664226311) (lf 1130537659237564472) (lf 25839664226311) (lf 25839664226311)) (node (lf 516147) (lf 8707755005684329529380) (lf 516147) (lf 516147)) (lf 200118431989860) (lf 15033565200)) (node (node (lf 14563844233) (lf 1153011673687425032) (lf 14563844233) (lf 14563844233)) (node (lf 1614019) (lf 9002902928456405270596) (lf 1614019) (lf 1614019)) (lf 7852597337) (lf 963882482657837110)) (node (node (lf 7046897701) (lf 76971183046668) (lf 7046897701) (lf 7046897701)) (lf 15772262603) (lf 3408193) (lf 738675560435449868))) (node (node (node (lf 2617319431) (lf 91269867372582) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447589) (lf 129755660517446) (lf 103916265447589) (lf 103916265447589)) (lf 1990819) (lf 900825483422752832)) (node (node (lf 783713206178758790) (lf 1044943975603830854) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056363) (lf 9076626837863919976486) (lf 2056363) (lf 2056363)) (lf 16040911023) (lf 138553498779678)) (node (node (lf 105014031999119) (lf 7305739390291907379208) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 972886377069412422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1139548161054703804) (lf 138553499058240)) (node (node (lf 26941055082509) (lf 9932505108) (lf 26941055082509) (lf 26941055082509)) (lf 8929188018558074372242) (lf 3211601) (lf 738675560569667598))) (node (node (node (lf 13356032135) (lf 1130534359494672422) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258007) (lf 17181769832) (lf 65424633258007) (lf 65424633258007)) (lf 16443547813) (lf 14362001475)) (node (node (lf 9731932296) (lf 1062977065811017832) (lf 9731932296) (lf 9731932296)) (node (lf 4362592311) (lf 140750642249776) (lf 4362592311) (lf 4362592311)) (lf 9224480056519836713138) (lf 15033794604)) (node (node (lf 3557138469) (lf 9076689871766028861448) (lf 3557138469) (lf 3557138469)) (node (lf 57729259987013) (lf 140751984590928) (lf 57729259987013) (lf 57729259987013)) (lf 3326217) (lf 16913268948)) (node (node (lf 1062952877763625100) (lf 7231952421693516349462) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9076798002144061571270) (lf 3309935) (lf 1130538755930636302)))) (node (node (node (node (lf 1138823) (lf 13154607172) (lf 1138823) (lf 1138823)) (node (lf 35737416622125) (lf 129753513033766) (lf 35737416622125) (lf 35737416622125)) (lf 2056415) (lf 810737553727979550)) (node (node (lf 95117487743115) (lf 17181138992) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362543159) (lf 1044925280483147812) (lf 4362543159) (lf 4362543159)) (lf 15503777959) (lf 95667175669776)) (node (node (lf 12282224791) (lf 118756383326216) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702576) (lf 1044936275599687736) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 135805189939383) (lf 109963242962996)) (node (node (lf 2617548809) (lf 9395634188) (lf 2617548809) (lf 2617548809)) (lf 128107668906183) (lf 3457325) (lf 1130522262853320712))) (node (node (node (lf 10000343173) (lf 747687708499165220) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 118759604551736) (lf 12282388627) (lf 12282388627)) (lf 843877) (lf 864786796906020910)) (node (node (lf 9961448974183116652550) (lf 1130512371275055172) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548467) (lf 9003056033251550101540) (lf 1548467) (lf 1548467)) (lf 16980484325) (lf 95668115193886)) (node (node (lf 118757323341960) (lf 747672310303211528) (lf 118757323341960) (lf 118757323341960)) (node (lf 1613893) (lf 1044942872669454404) (lf 1613893) (lf 1613893)) (lf 1693418338862825560) (lf 963886880704348214)) (node (node (lf 7046832137) (lf 1062926485121794060) (lf 7046832137) (lf 7046832137)) (lf 130305886822541) (lf 3547567) (lf 137998104920076))) (node (node (node (lf 2617434119) (lf 882796796832153638) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025301) (lf 17181491270) (lf 134702591025301) (lf 134702591025301)) (lf 7315693637) (lf 138551351337024)) (node (node (lf 44531361898509) (lf 138003205521488) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362575917) (lf 8707908129171172032550) (lf 4362575917) (lf 4362575917)) (lf 17248936169) (lf 98967589650476)) (node (node (lf 999903581552459918) (lf 7305793433487435923464) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217821732469624815622) (lf 1107994367903793222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17249050849) (lf 15034024008)) (node (node (lf 90671650296583557193433100) (lf 828743700665794580) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1098997070630109380) (lf 3318163) (lf 1130504671069667342))) (node (node (node (lf 9731907719) (lf 138001057775664) (lf 9731907719) (lf 9731907719)) (node (lf 93696104730989123407757334) (lf 135256305746036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274535) (lf 1835203)) (node (node (lf 7748434236364146507923) (lf 1108013062084804712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309039) (lf 1062958370958917680) (lf 4228309039) (lf 4228309039)) (lf 139104664576213) (lf 100067235512366)) (node (node (lf 810742502000967812) (lf 1062924286098538504) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 1108013059601662032) (lf 44535120453641) (lf 44535120453641)) (lf 3244303) (lf 698140414741495816)) (node (node (lf 61026184060943) (lf 891795194960723990) (lf 61026184060943) (lf 61026184060943)) (lf 9076798002144061472918) (lf 3449251) (lf 1130494776001740822)))) (node (node (node (node (lf 1335435) (lf 1269840) (lf 1335435) (lf 1335435)) (node (lf 35737416622097) (lf 13153894448) (lf 35737416622097) (lf 35737416622097)) (lf 1728667) (lf 138549405138974)) (node (node (lf 112711552868493) (lf 101165472284728) (lf 112711552868493) (lf 112711552868493)) (node (lf 532537) (lf 140748494602276) (lf 532537) (lf 532537)) (lf 860233) (lf 105562780467216)) (node (node (lf 100615985488007) (lf 134149546344456) (lf 100615985488007) (lf 100615985488007)) (node (lf 141300197728441) (lf 9002983986652628320312) (lf 141300197728441) (lf 141300197728441)) (lf 1112522164304265398) (lf 16912908340)) (node (node (lf 7046832167) (lf 135249326424076) (lf 7046832167) (lf 7046832167)) (lf 119310502109321) (lf 3359031) (lf 1071941932593037320))) (node (node (node (lf 11074117765) (lf 882795697320525860) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 13153992772) (lf 29140480991253) (lf 29140480991253)) (lf 1990885) (lf 13087653934)) (node (node (lf 96216999387271) (lf 1044942876092203076) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564851) (lf 91264834207782) (lf 1564851) (lf 1564851)) (lf 15906480301) (lf 1008916278297559070)) (node (node (lf 118759605043336) (lf 828737101985349640) (lf 118759605043336) (lf 118759605043336)) (node (lf 11953940559313576148996) (lf 1107993268392165444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2056435) (lf 109964048269376)) (node (node (lf 1400875) (lf 9529851918) (lf 1400875) (lf 1400875)) (lf 1062962225558880396) (lf 3260741) (lf 85221547048972))) (node (node (node (lf 10134560903) (lf 91269867634726) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 15972810832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15906709733) (lf 13422362691)) (node (node (lf 26939175837705) (lf 138005084799056) (lf 26939175837705) (lf 26939175837705)) (node (lf 499757) (lf 101160438923312) (lf 499757) (lf 499757)) (lf 17181819112) (lf 954868685662060588)) (node (node (lf 319523) (lf 8707745983091911983112) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 1153040265150922822) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 141304157438144) (lf 2064588)) (node (node (lf 130303739125925) (lf 108861718052886) (lf 130303739125925) (lf 130303739125925)) (lf 1098997070629994644) (lf 3342691) (lf 85221681266702))) (node (node (node (lf 13490004101) (lf 10402529328) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669479) (lf 7231871364596804927524) (lf 135802102669479) (lf 135802102669479)) (lf 7986798663) (lf 117661971955779)) (node (node (lf 14295408787) (lf 630578717843881992) (lf 14295408787) (lf 14295408787)) (node (lf 516127) (lf 1044953867785797680) (lf 516127) (lf 516127)) (lf 139104664330421) (lf 109962840309806)) (node (node (lf 8412526040113556504708) (lf 140746615816200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 8707908156658962727000) (lf 48933703852101) (lf 48933703852101)) (lf 3277079) (lf 747682759421771784)) (node (node (lf 96218744414351) (lf 107763145932836) (lf 96218744414351) (lf 96218744414351)) (lf 123709622509781) (lf 3416479) (lf 85222218137622)))) (node (node (node (node (lf 872488965) (lf 16846225512) (lf 872488965) (lf 872488965)) (node (lf 4362477585) (lf 15570108464) (lf 4362477585) (lf 4362477585)) (lf 15101321431) (lf 819749701120606252)) (node (node (lf 918828891648401546) (lf 1130531062167699512) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953526453) (lf 9002839860469435924516) (lf 12953526453) (lf 12953526453)) (lf 16040960235) (lf 116561923932176)) (node (node (lf 12416376969) (lf 738665108900970504) (lf 12416376969) (lf 12416376969)) (node (lf 140750441922744) (lf 1153049060304551992) (lf 140750441922744) (lf 140750441922744)) (lf 7986913337) (lf 1008911881861595190)) (node (node (lf 3825606693) (lf 7969732107153134878732) (lf 3825606693) (lf 3825606693)) (lf 972888033719779464) (lf 3391803) (lf 1130538755527983112))) (node (node (node (lf 13221798021) (lf 1130531060825522212) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 17181474884) (lf 64324987297813) (lf 64324987297813)) (lf 1892547) (lf 963869287243235380)) (node (node (lf 711647915559436422) (lf 108862053679174) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466539) (lf 7305739406784581795878) (lf 1466539) (lf 1466539)) (lf 7449960495) (lf 15033679902)) (node (node (lf 156134677839884) (lf 972852292208689160) (lf 156134677839884) (lf 156134677839884)) (node (lf 8412670172896167502018) (lf 8707908145663846449220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1153060609606975724) (lf 16913006656)) (node (node (lf 15772000427) (lf 135249460641806) (lf 15772000427) (lf 15772000427)) (lf 184723389874192) (lf 3260743) (lf 698140415144149006))) (node (node (node (lf 11208351879) (lf 1130531060959739942) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424645268) (lf 130856380121176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16443613413) (lf 1671363)) (node (node (lf 79724190736521) (lf 1044953871208480856) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058221) (lf 891820483057057840) (lf 12685058221) (lf 12685058221)) (lf 16577896691) (lf 116561924161580)) (node (node (lf 1368227) (lf 891787498379329544) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 1153049061244076102) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3547567) (lf 1835220)) (node (node (lf 846771849111306380) (lf 6125057705276382412822) (lf 846771849111306380) (lf 846771849111306380)) (lf 65426780905495) (lf 3342701) (lf 1044920335231418382))) (node (node (node (lf 9597722763) (lf 138004279394352) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 8707610890496253411364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577798375) (lf 86871082516496)) (node (node (lf 14295670933) (lf 675614716265152520) (lf 14295670933) (lf 14295670933)) (node (lf 12819292335) (lf 7305793459875714990136) (lf 12819292335) (lf 12819292335)) (lf 1135041812513849524) (lf 15033810990)) (node (node (lf 100617059360903) (lf 1153040260990173192) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 9076897081329353392216) (lf 48933166948361) (lf 48933166948361)) (lf 3359007) (lf 828747552714588168)) (node (node (lf 131403384938639) (lf 127554355527716) (lf 131403384938639) (lf 131403384938639)) (lf 15101272279) (lf 3506559) (lf 1107970730551590934))))))
set_option maxRecDepth 524288 in
private def p16746 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27da620c413076530fe2068426987b30b44e989f913fa0f6c3a64c3b8b3e16d2387c70f13ea271411e8a02987310840a54c3793fa0f6c4e94c35879a0312619c05b06b130c602d85d497ef17dc4fd45fb93f62fdc02d85fa907720e441d841c974f0bfc5d3442f866a10bc1a64c2d985a047c4fa4bf797ee27ea617c48706b930b609089fb00ae0d644fe85f713f21d341ec8a0504f230ae4f8819313e52fde1ac85fa97bb11841a145fb93fe0db44fc45f793fa0dac4fc45f58aaa0c7a2f5c5eb151e064c53e45eb833606b453945e9891206122ebc48f06b91756240835c8b9f01545de44a38a72128a2e4c32517ed168e28d8bdc814714d4051416982aa05a2198c32306610cce191833286730c8c19c417d82ae05f21a5c32506950d4619283508acf168c2b345c18b9e17022c4c5e90b110aae2fb82aa8b2f17ec2cb459f8bd617222b4c5f50ad110c62eb84308ab3175421842ab8b3e0aaa002c559000930a624383569837013460d4c0987ee2fc212fc32904bd05de0ae81769643014c59040ef827603ba273c53709cd06160af81848307057c0c143ab86560eaa0bac15d02e905c60ae817082e705740b9418182be06021a0c32706810d1e19383468a8714d42a145418a6a150229fc5350a7d0d76194835c878f0cb41e3416f82ba05ba0a5c1390295054609c8150829304e40a445478a6a151a1a1c32706850cfe193833e84f3018c13c43e589160f925e1c06317852efe1938bbe9383013402989c083cf042400d41e383c60ac40f34bd9871a2ef25cbc48717790a0e1c8832907c60a0a0fec461181107e617f8b96830f01640af8bd9091207e40fe818697fb01645f645878b46161a0c3c18704e309c41654bb9890a144213cc15f04f22ee213bc15f04ee12340c14bed82be2ff22e8c48b17d90d3e192834e84eb057c13a434f87b60d3a13ac2750ba1309e030835e984b098428a4bfd891a2ff2611c4df091a14421f2c32900ca0f941ae4c2189020d6e194805b06b517662fa85d8983f072c2278c0e983b00540634bd788b60f2c5eb459d8bf6167415540f3847a03ca60dc47306993066194848107260d6a60bc15f0ba10d161938344982b0d342b7c0af0ade16f20e1c449038613141034c13893610dc2884c1185f209ec15783188be7120c2b9c39918050cde01480e9066e041c2d885f30ae5302619380391811303e24e84a8981b03a40834c0b887e110400d45858b0a1702604c3af0685174e2fa85d30861301e0af8186980b12041c58c0388b6126a600c5c10986173c2f34bfd84ee061a5ebc32717f916ce5eb85b297ff137c2884bfd807a2ff25e1c48317852ff61ca83448b0b173c2c243ef881a0ec21f6c3ed08160fba5ddc06717752fee1fd83c107d52fe623283c917a1031619380c497ef11dc1ef834e8507122c02d835c85030a0415b82828bcb116424d456f8bd615ba1abc32906ad15de2f2857684bf01841ad425b84be0abc12d4bf58a962fce5c4814297e3107c21345d180ce17425f7c11108460faa5f6c3e306ad2fae5f58bed13fe06945184bed835206c44fa4beb9222241c0d389008a07057401b816e89ff140c21b84fe97d3153c215458f8bd2163a0bbc46902ed17be03f809a8b5f137c23284fc8a330bfc13d45158a2a10f428c45a18c020aac2d785a08b3717bc2cd4be78842109a5f2c13d01392f8e03f80be96ff05840de801a964311ec1a6c32506992c6659085290a4e2c62590cb210a5a2dfa5f0c32500a60d3a5efc22905952f7628f851d16292f6e0af848908912f66244805903092f5e2fa85628b7716ec2f985609113222428d888c97ab235c28d88da97a70e1c1b6878897a30c9c1cb803306892f3e224853709c610722f6c2e9061515762ae85ec866b0c8c19a4bcd8be616ea5e5cbcb179a28340c589fe979b068c0cb89f0979727cc50f819114112f2620d83b289c314dc2704bc7904e206c290881c978b0c8c225837906691386270841c97232e4406d80cd13752e464c480d51325028e27b8542813f027c00480a289e70c045c844ef89e613bc224414d82720532190c15d0062119c1268174863f0c84156831e9787057c13a818697830c9c0ae803f00351f8e1c585828bc317cc2f047e18fc61f8420e4bbf88d200fc1a145b98b9e16e22c1c4811779156e2ad8582810f04f4043435986520d625dec32906b52eee194848f06b52ee624681868313057c0c44bb781ee03f400d435f86520d7a5dac329091e0d7a2b5c5b50bd615aa2dbc2dd063915c62db85e50ae1176e2f585da97670b842a2c5350a892ec62fa85b28ba3123c0c3458d8bee16322e6c5d10b99172e2ae85ca975f04e409e80be975b06ec1014bab8a4a29925d4c52114652e1e14f8b86974f0a1415f820a974b05840b182ca973f2e7c1864ba3837607925d0c115025d2e7e188854c973b14d417184b90a8d2e6e02a807b001202fa2bdc5f70af52e66195832d08392e5e1148b9583760b7c1654b9385be07925c8c139021e0532062c4650689030e061800f018916b6300830b0abf157c2d645918bf61642076c0ed0035053e09c814e971f0f041e94b8d8b4a15fe2fd857e971705145c4c5ff0b0317442c045f98bf617e25c3c2d906312e1616f81e086270c3c188c5f90bf61692151c31305460c425c1c3a70761128e25182c50839) (q (ReplayFast.packedGroup 6 0x106c09e813b17820edc312803105660b140f28cb10ed606543d48185090606bc3dc4cb183961b725c1c1af116d1eee4208b830f7521060e381cb10811f863f081ef03d621923f0c41b0822105c3e481ed0fc1189e09e8139018d189615982c503ca106c31388810f5a32c41da8831039a1892658c2b3058a0794657c13b027a32ba430c7a90316065c3d389f70f71189e430841b027604f431381c903961e9c0ae8bc100360edc32f462785660b140f2841b0c4e0edc3124caf82e6057421c801a995b0bac1864625827604f431186250035189e15982c503ca04ec09e83270c4e006a655cca7073232a6654818b03421dda654c82f032a1dd2653cca70346065c4174ca7907a062c42e486185660b140f28ca7027604f44308ca9003605746554ca985660b140f28ca710c232a4655c18b108132a621c8172994f106c09d813d02be006c1938439076e329c3dd8ca902e62102654c1c70c49329e20d8327076e329c20d8327076e07243124ca78872329c0e58624994f05cc3d34b8383921e9a051c2e1014505c6126817083a712cc1e083f90676074c1e78b8309dd12be0e08206895712bc2558448955b13c427a844882330c042118119029929fe21e84330a010d7e1d2839f09020d7a1cec301021e05220a5c4230222052a1a9c4230222053208bc301022e0522152c4b3076d074e24c8353073907460e982a503a1249625083aa84132494556819d14fd081610482b90409329620f83ff084d328e2468182994300bc03d4c9f80be06022a6c2f70a99327623181728b43142411185a10a95164e23181708b0316042c94c9b8aa20c7a64cc17f0a31325e25884ad895a112264ac07301cd324e176854a8adf0be42b74c9185ee31ea63fc2e318fd023e049808e991f16f4140408f811e006a646c40d0769322e1d98c8988c20d12643c4650685321602f820699070f0c0774c81831e2ae22f8c5330616157c2f84c7f8a9e31b263ec54f085931ee283854a98f3118c0ba4c7782f609aa2cdc2230a1205ec135859b0bfa317a391c5070a121c8a63ac41f07fe10a2639c06f018d31c661f83b498df017c00d4c6d896a1512635c4b7012e0792634c42109e5319e17b8b8b0a953196245835698c715742fe4c6185f60c72285c50b0a95317e1788c5d8a12152a62dc40b079d17fe20f83f7085117362e685fe86b7122c1ad4c5988ce05c262bc3d3079e00f45ee4c55807605ba629c45d02e10c6e17c829d0635314622e8c31806205ca60ec393186103b602e80ec8313017c0c4411b80ba307408d4b9780c22e5a2dec05f0b79313e01b8172987711a461d4c2580763092626c00702e9094e01d846704a605d2624c0390681311e234803f068d30ee01f834493a700fc4e94c35807a30d2612c45d0497092c0ba4c2380ce1f8a60dc4550669304e114827e981b120412f4bfd872a126a1c5c481071617921c7c481071e126a5e2c48309352ed603189d2950711cc024801f01b208d62dd834c82d308d40b4404380862a0a544c36109352a0e60d85bb8b7601b20ecc24703b129ee233817494f308a417f827e94ef10cc5de4a0385be2e8a4fec097077127e6018805913a527de22e817293c30f444efc40b084d07660ec816e93a7120c22e81f9980e06140ba81f902e527162348174936711a40b9466980b60e4c03d45e980b630622dfc033073201ea0ffc4b709a506260ff8489031116f60ff85e889cb0f1427280ee869f01441a741c3838626ca2b7c29d063111de1ed89e0885f009c1c8c3bb0b8e17145d88bcd085d09e60268c1b03de15ba11ec48d0309070e1c88059047a0d844ef8349009a070c5fe8a0508ee0d342df857704f20e6c2418bc3180e27dc4e98261181a04944e242798b7a04ac4fe41c393be0d241c8805902be08f44fa89f90736120c4fe8185180e14ac29282ff1406281422c84df04f2070c4fb866893f327d44ff85230a5228146118a0293bf277c4fc45bd8b7a27fa4efc39100b22ed22decc4f0a422ff45024391872226ca2b5cc3b17890efe227807d004e072c046856b06690e4611e807913f6304c2de839107360e4c53d8a790d4a0f6c1ec89df1506047c53a852b0bee2a021c8c5bd13f6304c11e836114fa0e44026846d077e0d321c8c5bd047a29e41c8838d188e29da2dec9fb182608f41b08a89072627e459083bf8b7a167c1df4a8998a2049408f823d06c22a246128c489513314409589fd188e31345518197151131464f9819313e931264fe812b189227fa1c8ca79072229ea623c23d07e60cbc1ce89ff0a4e14845028c471405309659085bf0aee0d2402683f313fe14844e989f7138a28146128c0c877f0efc4fd4c4f93fe14b44fa4c4d847a0e344fc4c4b890e0d7a624c19b13e9311e2458bfe81f303e40774bc5804e2f1261ec453066930de1568284985b00cc615c45b0685304e06a89f28e1f11fc24d423d982604ac093823d185a30ac24185e504b61c3a615cc2b13e930b609589f513fe06b44f94c13986608f461e49f7986e27e211ec9fb047a27da5fbc47f18251c1637e81030ddd17ee02c807a8bef11fc5ff423d93f630cc11e81270bed08f66168bf702562fe412d85fb0be6274c4e289f513e2280c131823d0e0a0a04622c47f0ae5310e11780ee97ef30cc5fb45eb8bd62a7453a8197150d27de61989f906c6) (ReplayFast.packedGroup 6 0x57c31a83b307d6132c40387a501b60b1409d82b3027a22dc03a8329003600c401781df107a071c2dc84a30db60ddc46f40758c6a22dc09d813d118e0d8c32f87490d3a01d400d43eb900e00941c883eb0ad6057c31a82c502760aec09e81390c6200c4368801b030a081c05f80c90652171a318c807004a0e441f5856b02be18d416282b303be106c1d986dc8c4f22dc0d188368ad707142e7856b0c4d173e0188cae8ad7057c31a85cf0ad60de43dc81c7107915ae0af86350b9e15ac3d381a30f7115ae06d81c7107a11162b583ba87d7009440383eb038a314422246278f6e071c4fd45cf8c6e1eca1f5c2c505760e442418025030a081c0af8635027a04e41f580bf0192171e40b87a51026000c407431d89a20c722ddc801033e202a1f5c3930b9d0e461f58390888b19543d243918722201c00685bb100e171c15d82c504021114159839103be009431384410c36071c41c863317b22f22313c807088a0e4401286350c620d84653841b0822105c2c186268c6b04ec09e83270066006a318c8070b8e0b1422282b30722077c012841b0822105c1d98ca70c620e4c313c62710a518c6653841b0822105c2c187bd0c4f062c41d45c78722171c40344458722201c22285c78f52062c3d3444585760b141f582010836171c159839103be205c0128807001a189c22283b30c6218d40e386db00ea1b7a31ac0db105e27043e3847b00fa07ac60a4631827604f432e801a888b0aec16282010c4e04ec09e80330da2006c222863109921f82318ccab0c61189e09d813d06c61984019801b0c4e132c3f086348cc320dc3e8884f038e07ac3654655838e2002313c2b305820d841b6836b191220f446f83c90796071c47687e904ba08fc30e45c78b8e0fae1628391001a201c15d862707d6080a31bc1c7106d171e1628391001a201c15d82010c6e16ee3f083eb8996329a1c8c817027a04ec5e0841b07660574012803100360e44403813d02760574018801b1782203c20b83630caa200c0cb8193103a202c1cd8c2507a219821c8c32910250e3e0ae8031003509d626688dc804b201c16282bb027a04e41c8878b0f060fac46a80250406215c06381ed011b0384347402587221e2c13a88bf004a201c3c18787071e012409d813d034206ac4fd889717822f0c5f688b10fee23641b485ba804b04ec09e879d17820092001c363004e0eec21785c7000615a404643918722201c13a87870efe0e3a1f5c807001a1e1c13a84cb071d0e464038275083604ec2088417027a0e441b7837b115a2f040d0883a8723201c3c18275027604f41f587b5009206843d38bc1004a0e443d943eb900e1e0c1f585650b3e0eea1f5c8070f0e09d41c783eb0092011c02288530fea2f0c2d9c1ab11250fae403801f0f0601b21c7c7b90f222344463878300920dbc00f813b027a068441e8bc1116e01b42d9833286bf068441e42758f0e207400684570d3e104420b87e30f2e09d41c78bed07d60d7c2ea4797900e00343bf84d1035622aa3bfc6f900191dde38783ea8267045409946f989a21e8234fc69f0eee1eec0068457100e106c162813b0576105c09e819319521dfc5e08c25071e0ecc1e884cb04061e5c0f686f88d3f00343dd8457100e106c09d8417027a1e0c0ca81ab1952212c5e08c25071e0ecc1e880e70d3d1ef641781c70db51eee3c388070f22065442e47a383562272012c01f004a1eca3cec023003e1e9a3c3c807035e1dca25dc44309751e0e06e80d70f6d1dbe03e80cd04f117260c888308b7716ec2e4476b8092011c0228873108e09d43f846d1827604f4605462583e6211a2eec4d1111d003600688068b730cbc2dc400d9042189415982c503ca00342ee876b0da21dba36fc0db0d091b4620b8033005e0f4420d83b70da2072c36f477580fa0334046476f8bba1dca3b5c2b3058a0794312800d0bba1dcc368841b00660edc0e584a38062128c03a839b0d0a329c06680db0b7a1f5a251c4a30062329c2de807317221a12251c033005e128c23e85e48947105c25146d188361dac0198031005e0edc3dd87a703461ee423e86d10ede0e6c2f2476f882e0f4436f46d18f461e9c15982c1082e1ef412e83d50da117762ee87a48dcb035c1b483be8bbb106c1da80d7039601a415982c503ca039c34245b9882e1b7c20283d089470f5436f438b85660b140f2841b076a0384342400d8c4a002c00682b3058a079420d841105760b0420b84a31966080c37281a1035e06ac2ee838b108623ac2dc88a28bbb0b0420b87a70f721ec42dcc45d09062fb43b7438b88361894208841709460b1415d8cb304061b940d081af03560e2c1db82b303ca32c219ac5dd0b720cd23b7c44902e2139a1c5c00b001a0b0420b803f0f4e20f441a848308b62fb422484e70bca0e2c1b08839150627ea372c2c5057632cc10184110836105c25186250016003415981e505821e0c3b581cb196e0cbc3ba81a3033e1e443bf848308b62f0c5f684490ede1e7427385e507160e543c383e907be1b9265bc7830ed6072c15982c503ca106c1db86dc8f070acc16281e50c4a106c0198031076e32da368c23f0da11dd63c1803f00661dd23c1c783006220da659ccb3100232e46598ca90342068c0c284830f2132e620d862500660edc15982c503ca32cc65bc7bb0db932d624181849967))) (q (q (ReplayFast.packedGroup 6 0x3fc12d458f811216942d3859d0af6163411086370b1e073a32ec4b703c51956151830f051e0b3c36a41d18b1a0b843ac86e309ee02240e8463781e203fc09f80890dd5189e17086cd011204fc38080f109ee07462a3825b094a0742312c2d10611182625985448bbb155c513414f8a12053a2e1c03907a112b625686008b23059412d42a982c6170a0c2c05f0309079e08681e684d7015403d414f8b2e16440bd828d029d07c615481f104d50bce1798144827704ec1158b948b9302f42e4458f82ca09522bec58f0af9053e63b82a903e901760a7807f00b9175e27d82588ba30cec1dc45cf82f60a3455945c98176006a2e3c0f50035170e115801a843b085c10e86cc8b7700dc4fb45b980be301a2dbcb91131e286c06789b68b6703644c7456d845a0b2a2b4c0a90289145e21b84330a2d152e37f80a90d7d01760a6814f00ba03021a3c039068d138e27184488a1701640c044c786760ec2262c243059512b62af830c8947104c1d8446d83762e120e8c16503a105b616f816d088b06ec0f043bf898a131c22440cd819a0efa217c36f1505105e178850a87d700ac60d417188ce05c21c8c0291879076601b81d886bf0ca42e842c59632146c2918521162d0aee01f89b285670e6461642a780ce175a0bbc03f02ed09de17e835284df0bdc2a5426d8aa216da11ac4210aaa10aa0edc10f060209ea070c203040e01fc63740af896e0792046c26f054e09b203ec46303b605ca03ac39918410126407881b06ca204a017c4b701390096410801f80ea00bc1c8804900ee00340338075005e012403b800d011a0e4402f8063058a104415d8417004a06bc46387fb0fbe007c159820711d60fc447781ef0b910096012802e8093012443e81a9106101260d7835e805f00bc3b9401f893e01d416084170722023401281af0342231c3ef883d009203442318077001a1ee40098007003e01f45ed817502e609340e284e704ee07a4057856d0ad21dd2012c075011a1114439887d0ed606a42368831069a01dc2e180250f5a159c00f806c811b02340d881af10d902363d1887c80eb132c0178773011a01d444281ab114501d601783eb00ee1dcc046800d00ea019c21784a3046a0382217c5b310e508d623f845715110386239802f07d601dc3b9808d01c2007c0068041004a08d2070c7ad03561ec2046c4a308fe023422b83eb00ee00340038175008200bc3b980250822105c265870f056603841b082990a2a0d541f48bfd095a06543d6887310ee10bc43844ad8f52215c429842f109d128e251808d805e0fac03b8773001a018c02e84cb0b7202343e681950f910236006805d0576018c1628201004a02343f086248947134401787730946120c2e34075895a01d442344ad832a066443644a387d601dc006800713ee115c0ba8013005e1dcc15d82c1094609fc25684d10b8d12b616282bb00be060c26582068947057422b82c1082e093427384ac80ef00dc03b43eb805e1be41f584d110890fae0d085dc85670b1415d8277190a2fb2105cca9108e20c40c7877a83bb0454098407788c607740b9402f80ee200c02c802f100e00342e785ba80ef00bc4058193100d00be095862700ee2fb45e382c5057604e422b8483180e061414e84cb093600bc03c8be3040d01de08f812b0822105c03b820b08ae0e4c3bb8c1c8417189c03b83290566128a03bc62700ee2ebc06f800c80ef189c1f5820b00f201dc09e86090019082e22b811f0822105c09583e9058a0aec160820a8c4f047c095807100aa016402d83eb0822105c1f482c505760b0422b820b89961c3c10582850c4e200c31b87d3119a232c46181f304d20f743784637904604e431887db0fca18d61ed82690e5518c60f987050d5d189e20882c50576082c20b83e90ff21efc3f687f50ffa1ffc1ec81f30df9173e0ee85ce8c132f9425b809a8b930f7c37e44a3994e21f42e48846871f00b403d42b3827604f41c74275880e0ffc1ab402f805e038c070841b076a009434e402f81c20b14159800d03ca015402f800d000e00bc43087ac805f1dcc0068007005e128c42089f704e9128e44081cd094500be3b9800d000e00bc423818f094720c44fb8390805f1dcc01782748717017c06340e181c20e2c25145c7911e065443545b9910a0654432456b971a0c32251c2c50576003402f820300aa04e407380c2888b21f41ba887281c30e2c16282bb001a0094103844500b2018c033827701c2128c34782130d2d128e208841707e21fc4439888b07be1a92222c2c507160aec1038025088a038425187cd110a211c0f9868e888b0b141c582bb040e0094006806f088a134444784a38fc21a3a222c05907d7201c40e819710050e461c88847035e21721c8c195033a21f21c5c4cd105509d60068007032a06840d7883d10ba1ee447389b300be019c5c187df0dca231a017c025001a001c017805f071501d60d5884a805f27dc6544025801a201c3d280cd01ae1f0c02a8772801b00941f5827500190096012839102be18d401784a300ea0db41bc88ac80eb04f409d839102be01d400d880707d616f43d280db0836009431a83b301c6182203ac807005e00341c8802502be18d41f584cb0f4a036c22280748947201c0178391004a057c09d813d0652006c01881a3100101d60188626805f00341c8841b004a) (ReplayFast.packedGroup 6 0x2b52179c3c904b102a605482f28837003c003809a875f123c2244347875e0d1a068c5cd01a2106c47c44f58316068449744c182ba1e5a0d8c1df036221fc3be819d10910f0e27a84c081f30f0c07c47a3920a287c0ce8a088f430e04596479d896a13da27ac4f5035606bc44f479782c207823c8cc3b07711e2e64f823d18251e1e0e481c7135d1e0e1e280a68b67116422e82568977116c1a240d781ae16ca116c22b04590a9621b84ba845b0b0c11682a48f03025400d40f9845603e23bfc463186103462e680d101aa24323bdc2df04b1171e01a85c68d572d1c5b1837512d51956230833e868f11841a345d78bae1aaa069c9b9145a033c4c840cb8caa034c4c980cb1219034e06780d311e91dde02d803100f519564dd898901b223e22e6c9b70b9a286a262c03104d506c612384c4834b06940d88777032206a432a41b1834a06c40cd86548eef24840ce8a74834b1ddc3bd818d034a19523bdcac3031e252a3bbca9d14fa066449140d78eee264c06b890c8eef036c06e88f48b67286c2d989048eeb08ac07a80ee8ee7072c36f4683831a27ca340c6810d051b2602d80e48d1b07bc0f58a108d071a0c364821b0d191a0610f86808d5b10f421984fa897f05740b18447087612fa355c6ad041a1aaa354c9a9039a2a322ebc21304321aa2053c0a70bad1a0610982190d011a0e10a820d0d0516b617685ad18f5166e144859a8ed70aec2c985038a060ee23acc46709f903062948b708013002406047498012001c05f44e39732138c20e47358302142c031812c8e670a7418f43b798b2164c281817718aa0eda395c2cd059e1b4a38fc48b179d1c1e0dc82d305551c1617182ca8e070c4462f4231846209f237ec2ed173d139e1e284e68df30b3436a46f5805a0272375c22f04fd07c628481f08dab0bb436a46e5896614fa276c5a50bf231ea275c4eb09da10c236dc4810891137e157827e846f137c53f8512839f08dc0e746d585260c320edc10f182106161ce810f030a076a368c45d02e91b3601881748d8f120c2dc42e785ce0c32357c43309f91a7e01f89c48523116427e428d851a1c1c148871e851b0a24146870c8d2f07940f08663806e29ea330c40d076515d628485748b9b034c48241f583ea16922cbc2fb04d9163e17b814289ef0b8427b8546828b0bdc0a243b7876e104c1ea408d8b1e2e1c04682fb0b1d164622e845904b5162e25e80a504090fe61fc83c10afb0cec1e8457982c2057c101456d8a9a0bdc5c5456984aa029c0b945498a6e15b2258c20704020c3e2448c0685df244448181911201030600380c0811b163c14f808c844317341f0421d859e0c3a0b6c0a7189e0952053c25508ce0962051c21d05de1bd2046c0a302da1d9404680a705de0b8411084b085df085c10886d8811b028c04686f484df12cc2a3422185ae02240dc854904420bba0fac5f904dd028e3b282e10aa2028c0fa454985ae15e42c5813f0a92073a177c2d704ae09640b280f10ad1088611082f50b3907c617785f90b2e07c42ce45698afa04fa2a4c0f10b2112c6053808d0db105b62c7816d09ee0b642a881f58c121d620b6c2d902da1c0c17a854b09620be4330821103721b1c2a4856902f207d2330c0a70dd912c639a854b09621b1a2bec57d039d16060d38ab8830b061413f41f58b0207d232ac92b123a069c49941d183a2241c505819d1461029e053858e83bf077c5478c811281077e0ef819d035229ca31bc05500b20802313c1131931189610f82150de90f1e4a18abb031e2a5a121c2df04860f1a0efc91f032224a2053c1df0c4a1d9415c8315096a0b7c05385408c4b326c3b2454985ee08a413e85490a0a04045fa45d3832624b22c7c08d0e7915d628387328a9308a413d43c783ae0b2a0efc29f078d00be01781de8a6328244db81f3144513d62608781035a1e4a260c77d10de06c443f44bf89f6095a258c50918cd125615f81de878f02341e3441b81ba26ea1e3c2df06321cf20c2c48d03090a961e3841c84bb0bdc20b810317e5089e11381a5033227c2113c903031a24020e8c1d10336066448841d1941a06c448141b7805a077a0b6c2fd0631053e10382010912041602c8c0681d712c40b640a7849a0782046c21f05da0234143829b0c4a16942fc80a718ba1ca2053c765011a0a1c14d82ed0c4a16942fc82e10966151c27b8696811b02343b280a7020a0b44176830f01d6169a082c2d105c20bb4259854709ee0c3c2d285f90d2e0bb41708229061e169c2bd863704aa0bfc259854709ea14d40b982bb006e0a9420d82cb036e163c37340a7811a0b443b282ed061e169c05380eb8af60b4431b81d0814f02341688765014e08a4176830f0b4e15ec17084b30a8e13d431b825502e60aec01b83b8814f0b84259854709ee0bb414b86550b4e15ec2c682d10e62189c0bd8ab30a12328c56d408d843e19843b282e1096a1a7c04681bb0d9a0782046c4b505360a1c17082ed0d5e0a8c2d285a90afe17e42cb855d0e521bec20b850902f6053c2b48c770a920234053822102b603ac11384bf098204142ba86d104ba13a429884950cc6174a368c2e10d9b09342a3469f8eca198414d8b9d09ee0a1c34f46cb8a121cc2357c29701fe1a7e17682a30d3b16942fc869798ba1cc2330c297142907c60f88548829f1694176814e8cbf)) (q (ReplayFast.packedGroup 6 0x1e45df41038206047c2184103857a0b1c100840f058610540a883f1050a09741cb85230b0e17042f180d503d619fc35281030fdd17063e587c104d21f9a2c3c6ef042a1a4a291c2bd05860a1443d8849111a18d43f94487894a119c269446b80821a7c01f8327058610540ae846a871b010415d838d0eee025c5df446b80aa037c03f8be31782079c2e380ee88cf010415d84a5058e0ad40f2819d069a11ac01f8013081e0af416186db08fa11fc241846707320acc61d809700f6131402b8bfb02a20a1412ec74d0e42097435a44678f121df43cc8779093a07b46008b20859300541e941b180d20b1c16482bd078606bc0d84431901a20a4291881e833b0104252834d033a10c424184d2886320140ca8808833b01041a6847d0912119c0ce81af109110660ca885e87c7065c3bc424b8a36149c3cf87bf0f1d019e0cb880480bb1334416404187c614d43ab403b91d217dc53440158076092a009c361002600545df804100ba0dbc1b488b280bb1e341b187848083004c1b08015177e01043c486df115d005600a801300820b1c15a840f057a0f8c15d834d090611f40338c6b040601740618815058e0af410184190f1a1e643be87790eda07b42f1441986de20621f1c419015f0ecc03b83b080cf106403382bb0765019e16382b5015d005640f804100262f4c3c683751181004e020803100261b4434f80150bb2232200ac0130d3e00c436880410bb20f8a009c04100ce176415e82c7002a015402c820100ae004c40287c50b0e1faa033c361056a0b0c61d80ff0bce019c43c836b10f604ac2184067802a0164197836108d20d342f384871876015402b85c100cd121e42c836b10b604ac243406786c20af41638201081e054416187c10fb20dac1b687dd103e04ac38783fb08fa09ec03345c186c2005415d8bbf0b820af4163805500b208040f585e30d1e087c0c986f3053e22622f3c3610082005415d8bbf0b820af4163805500b2080446087d510aa21d40f585e381aa1a3a2e0c2c7056a31aa2c3c2bd081e054429c8537058610540ae881f08ba112423f847d050a0fc43188824890f0ad4161885b10a2049c218cbf904b1019e03387cb03261f3a033c067109a21a443383df04ca07bc37840678c62064c45240158062010400a8327087210fc0ba8361056a0b0c2e085d900ce179446483e391720d8c4694015856a0b0c00a8587090e1a7a00ac361006201ec1f1801500820ad4161815d0b82049c0958431011e05b40b7443180620d840208419058e01ec1f185c10256048415e8087016610c43c585e310220d8c40a45e390f222640c9885887c700c4161841502ba006c1f1858786c200c403d8041058e0ad42c385c18b82178c4628363119d178e1bb83651181170645788b306d622d2218c2c7056a05bc0ba846303c90f8e090812701dd010602083e308621f0c2e085e702560a0c2f145c186c20f8c2188777058e0ad42c3c2bb18d62efa243cbf900cd0f8e02086db07c622e4237c6db02ba11a41d7846790be065443f43e380820e1c1c483e3069a119c291851b0b821dcc46b4467881e0ca40ae853908320b24234871f11b50f8e29b88b508ce0f8c45e44678a46146c4488773117510c60ae80410f0a11a420783290a721064164871f0f3e1b6c3c9878d06c230ec1c1878f03e70f2428d879a80831f0c020837903e50c8e3bc81970ef907ce0ae83af10f2065c42c4067824e0196095825880831f0c1be838106c2119c231843308960c8c12f8a7700820194033805b0ee21de43c787950f361db423784870f3212740f981570f7e1e7a0abc15709ba09a4218858702f91f0e40f86db82ba117436d43af8a7214dc19483ae8f7f14dc1f1c48b07c614423dec51b14d11dce29b8535049a1d62243c539058e0af42438b970402132236fc37b11811b6e29c853706521b6a34cc52911ad1a5623485370a6a1a522e0c5350a36170445383c90d590bce1798c3a8d2b0f2427d46898a0e1bc22f3c5e7116a0de446745e786fa0e0c45945e3917a148c44845d98bb20db41bc88ae8bb323041b388b285330a6444d45c18a46148444d44a9886614421a6c5390a6e0574193846908910c76296852111510a6629188e4848f07244cf401d920a117400e8bc512050076267891503da11742688913121a007448581718902126a00ec49d08ea014c26185e30bce17642e0834d03260d8c1b589071212243c00e8c3b038a0f24254844d122d00760b882bb184a16ec62988f513ee001c48280d701ce0c740e5891304321a5414c824703020074481431d8dbe0c7434446958d321a5418ecc4107a9091e629824705f60c7200ec2bb121216ec4fb801d02e2245c22983390b6a176c3b9891511ea241460f891309a2246a3b9c2bb120a065c48885bb11ea039c265891307721dca3ddc2ef035206744f842e7851e0b9a331c24d0cc51ee60c68aba866b11ec5f04027804e0cd460f47b793f62c4411fc23f139d1ed64fa8a0b031e241a1c7c41b071d1ece16d856e8f630b742a886088f5b12041ab45a1852616b2273c183030210cc62641db853a076a119c23309cd008e01189fa81c315e407042f185e2168219bc323066d1ea64a9837912f11e9e12b8c3504a91e96007800701411e5e49e818f156d174e2e98abd032a25122e9c1ab0ba5173649c8ab50332) (ReplayFast.packedGroup 6 0xc5c165815d02be082a18bc31702ba057c11345418172080200cc02500322e921a6c15f02ba0d3200cc2d9003114c61c684cb926e063c559401982be05840ae8bcb0a62187400c8a0113e6132c10682030c55006630e815d02be2f2c0058161003215040c581c7041a283c4c6862b099603822a0c15d02be2f2c51084d1144d14c60ae815f179605843148167140227cc265820d040618e205fc0bf0b6d007e0b0816305b6130400f82ca897312e417184c083e702fc065402f85b6002c0b0815d002e00bc260415b82b607ca177c7bb05de28340c789fe89eb07244c744ef89de13d2291c51d1402071c510451d839a072c4f9427b855a09ea28dc15f141205744f9815f1796002c008818f120a047c095807b0cd216fc4ea8a1d06c2049450c8a17009e0f6c4e38455066d13d60af815d13ea282c0c58a1489df057c0ae8683141113b62408c2689bf081c2bc847e801f003c003809c828715ac0a144d584520a6c12c44ab860602e40a444a1859a1682243c20f0bd9121663d8311862207aa024c2e10a8500d603f803500910eae15d877f0771044e030835881db042c08984308103128404083aa8093012407642a980920aa20f3c04903cd11fe02485c881c30124070446f8092325a1dfc049077d11ae0248bb688d3012425541d38092074a233c0491559023e024808e889301245bf43bb809213ba0cec0490891006e024801a81b303641dd415b82b60dfc0ce444f80660d0211ec23d04fe0602222c26b038510fe24181048873068c0c5885e886301240488780885f1ce438982c30eb510663d18419122206545064419835e065c4814049809219ba20ac29b14f10fc614b821f05450f9e1ef8a4285cf0b4417343e381720e720f5c2d103d50f6605283d887bb0bec5d643d98d1a14c21a8c5eb06a2067c0d1818b15850d461a8818d0b010f2e26f856e878707340e38af4804f113c01343af853a17d2155c9fb09ea1e5a024c2ab080e012432c438d94ea2a1c0ca892086a32acc0c88ad8869b2a5c558819715090cb6052856c858f004c16382b503c10cae1148568843b086410e432980f203920fcc01303f10c9e1718c6c8647059c10c8a86863b12d422242c385da0b0a186c26916150bce1b489108593241c514836914550b0e16684ed0da90af617184b50a81089e11387b4855710b42a786748533040c4ec427395de2a2c0e689a484e30c0c1a9425d838e26c2125c58506a107ce51c8a4306d2243a024c329064e07cc138824b0092204c1b1825c84e30ca440a836704e6207a125c24b06560cb41388425083909c619482730029092e0f98329149e09c41b2825d14c507ce1258329064e204451f8a35101e0dac0f98a3884e70d8421f8439093509c61948327147e0d8c527415b82b6253c1b5895082b70ddc1b2895e82b305640ad82aa84bb205c40c81f314b5092e1938a3683e710945cc41eb85da0c320d8c5d30b9906761c28373164505461398270802b005452e8a5106da290a081c10313ae0f74526410387b60f644ee406587a2321c1e94041808201945d58a3080cb2ea40d685251449010652e8a1d035a28ba01dca53034e28b200ecbbf012e0aea00ac01514a60dc4520401587060dac5224013802a004c4678041069a1a7c01d8899049a235c293851d003900ee292852d003b236c23f88d2802b0054009801d11a5005600a80410d3e0ad4161839517ae0bca00ec0150026226434c8695008100560098041069a1a7c1268015091a2f54020834d002a120c00988d2802b004c020834d057621e442c801511a611f41ca8bbf096e135409581950039005600a80130082236c34f824d0a36235a00ac041069a11fc009887910b2065c469401380821a7c15a82c3002600ec00a8bf90796019200ac01500820d34081819d091a0544424819b10dd067600a8103063a005414c81038076004c0208469082a0c84164403b8082311c234801317a2040c15d803b096e238a01dc04108d2311c00a8103057614dc29a84fb007505460cb81ad109900ee29384b711e500560098041002a0e6440f401580261f0c0818041069a1a7c15d8bbf1876005407f82b5081e0b0c20a825917f2054423f83e7096e00ec450852511c5054644f887f11c2064c42f848d0a4a23c200ac0411876004c23484150642005409583d2802701040098151033a11bc020834d1192120c43a819510a906760a88013033a06bc43a419d80821a7c0a8815d08d20ebc24981b082a3010434f8151049a004c3c4879b0db6092c3c9415180260104234815d02a21e2436d83af06461e4a0a8c013008205442378875035622520a8c4930785004e020834d0026120c1e180410d3e0934009834d091a120c40f8889035e0d240208013069a1234241810305761e543c9879f096e2efc62381f30745004e0818041069a004c0a8819d03d6220c43f807708fa1ebc217888683d7004c020834d02a206740f5847d083107ae081819510c6219c03b842f0f55067616382bd0efa1de43c9847d04061e640f684990ded05461918493008206c434f4103833a119c08187930efa0f8c2338041094a11a419385390a6e2f6c269410388ce010415d84a5058e0ad40f2834d071a121c2448103119221d40cb8854820701041a68487090a122415d84a5058e0ad40f2838d08ce004c2358103012e)))) (q (q (q (ReplayFast.packedGroup 6 0x6b448c8a13140a28cc0218997019a009c4df85bd14d9010e413882903b2061c5368a590006299400083311479004e00180f914c9000e0018a1301aa010c48c801314c204ac0224013808624642f48a4d0026000c5098001147a01146128321139629bc1c885b1179a0cd408f8102808b28cc00180451425004e1b08013140a117402581711499012e000844a808b064c512404380061532009c0430007000c48c8a59008a004c0ca404594b2246406e8a248027000c48c8bc313ba01140008a3d06f6004c4e5802900da158c5d88001066628f2001c04b132e209c1d68a0500b2289452c81c7000228f406d80030315012e0008a3d104e0eb4502845500b232d4241810505fe098400989cb005a012c2de81f701be038433485fb149a0d841cd810b14c227740288128809726fc02c8a59009a012c0c5cc191499012e4ee804b000228f441383ad140a1154241810504c2004c4e5834906c604a4530812b031504a60818336809b209c1d68a0517860132009c199002606646128129140906660c58919032b0654519418b904e0eb4502804d9466067c5124001833224640268a65000217cc5094001944a00040268a65031628146128540809b0134031ca0503462892026c0010a46018c0cc8919072e01320ccc00100ea29940948a05184a28cc413803d03422774242819914250686000807514ca2f5c0948a05184a01a40808134832b06ac51241298342289207cc197144903562538a0480eb06bc5124063800230d453785291466000461a8a6f025201362938a608087129c5094013824a2462000ca25000229940218013035a14b2009c00114ca010c530804d140a004c19080628027004c53240638a4e29ba021c043123101562668a70809b00040d18a64808700040d78a64802714745304001944a000452680751232308c2a1400194b201544df804d144a116c4e580d5000211f424d8349104e0d841cc8395123229840108195142601b42b08bcd0696040c0318bc3002628cc0cf8a048003289402a89bf01aa29b407c8361073209e448c8001008503e602a8a25137e035407c845b178903e64df8a2514da07bc509820503161a3c50280e501c60e6400e405581f2015402f89190a9b284c0ca8a248a5b04ac51940f9944a14b450280f91232209c0098543832a284a07cc8270026284c01f8c5107320acc160826b1876289416f8541023e03e42248c6a8a83064c519452d894e284c51285f303422462253c18b1449112e51e836314b10cc61bc844b094e0cc2291c25314dd129e24e85b50bb6129a28ec52d1465115e22c84570a7d13d61268a7a89cb1a7c1dc44bf87fe049c2728510807700ec4fd43c38786269a19cc0290671004e00989d2890b004c5da43ad802627e2040c3ad01010b0622e86cc845b0b0411642438026090a196c2f904d90a2e1718484817f025c32e405d817e017416d84c1096a19c202ec05d017e0a2c26082e3097e193a145c05d017e0cb414544bf842618e2196c4b706590f7629a8704865b084c319428b817e12d4327405d817e0a2c02e832c85f70044327405d817e057c1ee82fb00ba0b1a196c64f02ba0c72145c0bf043e182c168815d05120a2c18e86168517057c0ae820104060ab41438193033e13041a884d1150902fe0068621017e084c302861b001a188414482d10c1a057c14b8203851632b2100c15f02c2080c10084bd065910e62038be687b30f6421c434d82be0d3425f8abb03222bf225fc18b03462b4a25cc15f02ba0e340c581a11255007e00f800c890b12d4260431d85c60c72008c0110cd50bee17d801e887326d44de81ed136d0a160af815d133626840c689a2817f087c10d8620813b057c0b185050a12141c321864d022a0bfc14240118a9e02740648011002e10ac21080be813b03240058017013612e404e40198982134400c427d994a09f2178c0890c450a3e044856a84fb0a3c1768447088214440af816308720a1c149828104fa0404156830105e2183c31f8c7b1712163a178c16302ba0bc221cc2ed090a19f21ebc2ed09090a3e176828f03d616942fc83d6851f0a3c32243d798f61992145c5a50afe17e41454317843216b2178c25501fe12fa16ccc5b084d0a7e29189950a3a13d44c5428b828a162c2a6428982be0584181854080cf022409f400d80ce0a7c0ae800d055a019c0b1825504ae10ec2238c9b01fe13ea120c15f02ba2a5c3dc8adc8447142414582230e0e166463b406780ce003417d82f905ca0b6430d862b0c5a0b4c1118167051209042ca85f918ba18b216cc00d05f20c5c31d82d905e10c5e223800d05f2110428982e50b361874284820d14490bc60ae861f02ce083454b42d9801a0be4172859b0aa21912033c4e9001a0ab403385510a85019e00682fb05f218a432086450c720b4c0dc82f0801b003429a86708033057c0ae801910fe20cc0c888488033057c0ae8067087220fa006c00b02c200440b1801700320b74165800d0f62028200cc3170ad2006416c8125088210ec0af844702ba04ac27e867b07ae15cc5e540198c5200640b081630596057440081c9100d15a6314831905b2057c0b0815d06a20c7c26782030c8218e40b3820d052a2a1a18bc019062e15a22b5c15f02ba268447b818f133515a60af815d0c520f1c0e48927032a2a1218bc16102c6) (ReplayFast.packedGroup 6 0x82616783170d8503ee037800a81eb03d407d800a8403086414b830a803f13c400f41fb803e15120fcc7030df107de2568c92830b14240c241ef85c6151c27b869683cf2cbc5b1837f12d9077e5de825f0d9107661d28481073d075e0e0800a839f07040e741d3857e0ac412c404d8a2a01320e7c2ff17bd071605980b70015065e2a882dd057a12d40f2866303c103ce15d8c5507a1033615c826c807b00f40cb4029805203ca027c04f019903ae17180ea836f114c19c414385d6050a066c479019906be17184b50a8d06ae16784868353005c07141a3858a2dea0d0c50d0461067611d823e83330afc0778448832f2f7461a8546832b2eec1ad8280806306ec31b807b006206da0c9c4d7008613220c7c38906fa25420aec111084605745f7404b8376012a0c5c03317b9061e0c3818b06ce0bca0c5ca450702242a0c3ca3514760dd4484417f8a3e2dd2075c4b5174501563b1876101d6015463f84b30a9e14fc352842d0856103464683b108362fe45f180d080ab1d8c02a876081d71d84352876318fe03ac04f854f133105460bf8ba681bb1744263815108360372017cb9d063a0b8c2598ba3006e00bc53d41078b1a0b3417481b9039e1c1a002c1070aee00120c2c1f505cd055e284871c81fb03f409840998132303a0a9c5090d1104ee284872681d7022437040998bb60262066c0cd02ad00160668004813303342ac402f860604e425b82df037603ac5018549058e0264017813b09bd045e1148184820b119419f40f98622324a066c0cd0cd903b603c80e6816302d4058800a808f0c0c023814881c302d408b40cd820a0384066865101f20c9408280ed02a6191a066c23501c20c940c583f5030e033430a4187846a1ec40c3418b81da194c3d8865a830f038407683250cb618640a9c3f5019903860a980e10ced054e1ff80db020a107c0a9865082e3154c2144105994a05c417681050ccd05c6076865682c70084005833d07a1058601c80c482bf0d5c1ac8433000e0d0a082c3f5020905761f4848b04bd054e2a78428828f14540004129867e1954232853e820b0c94283822118f503e602a861281db19cc2038c7c81c3302433340dd8752008206dc55508590366203842c819b03342e585fd192103560dd82af045e07845d180370015033628383e0813b01842ea409b8f0e0f0a047c18d033e2ada01ac1c1010d000e001803480eb000c076406d800610c2031c00309c5017600181e6808f000c23f4045800611ba017c003077d0086001846a803f000c234401b8006074a00cc00308cd005e001808e8023000c1dd400d80060672005c01b0007002c070800309dd002e0af815d00060d4403a80110016003426884c08017002c008815d000601d421d844702c6095412b80ff09f615443254011855a0ad400f801105c2193a008c2ad056a007c005c63d0016057c0ae800306a2110421d849b00f20a54022400b8006002c008802f0c0d0046001800b005e0bea005c00b002e0034310809b0c0e086c0448284800701d4220843b001605840ae80170032004406a84d109362e14001809b00420e641dc864900ea035422084d1002205740b08b850016005c001809b0876126c0108399077203844c780cd05e21a12010c01102ba058403a80d509a22e1400180190042002c00b809b0c42181c10d828e80430384094400382be0574220843b0022035424d80790416058403a84d1170a0a6c00c800b088e005c07280e70142011c010853505c209bc5d28513049e01740978147060a04a400180e10139017603a80d500320044220843b093601e407384d1002e05740b08b8500160284023864b088210ec00880d509360fcc00b815d02c201d42688b85001601e407380a1050e0064023802105c209bc27480c900c6124c07082d10be1011e07f840502a10086327827d0cf1004600c801101c20174106862f0436071406e82890c22036c150401980ea003416d80190041004600881050c9d008603a8315003d0046008810500ea154430380f902ba05c408280750aa218f4145862102ce27340af8a730022180c220843b0016054c223801703be247c26884cf0936011c0108a9105562a4c1b0806d093a11d42b285670b3e13ac54a850101b210140a880a10ad505c6092812882a3131c209857c820b0414094c15f02ba27cc504818f1209041618382a104c203e428d40d582ba057c5e5407580ea035207cc4410876057c0ae807909362f2a070c21900b9037600686070432181206ac0d5001a071402e8a2681ab035402e82190c9d036e17f820081ab057c0ae83c704820d3455d8a97088210ec24d857306c20e6c1c98ae715f62bc41f5847b0b622f341a7811f13c903360ae829e80eb0a2c005815d002e289c503805d038e07244cc8a6b09660282031c2ed0c0e0bdc17a8611051218ba02ac42117d101461048051159e063c4c040518352064449a404d8a0e0002025c30307b901160af815d071a12e4265404389ae127c26c402787fa2fc2009c16b055100060018a65000228f4009837914b1004e01380131231009e001807514c9004e0018a6500c6009c53480131426016402a8a6d00062994413882900ee118c018877f144a265c0ba81f900fa075c0d6848f1466293412181510ede142c0fd89be804f000c5328001147a28940d781970346)) (q (ReplayFast.packedGroup 6 0x51e391814682230a5438d40eb8f6600ba056c31b005d027e38a81670dcd00de2aa80d8805f1d940f3802f013e02b40f380c90eca00bc046809f096a0b8c01b81f703761a5c0d740c385aa0b44386403783ce1d94017808d0192027c25a803703c603ac27382a103e900de14684b505c6003c01b831d03c206040de86f5054214c201bc28d096a00dc0ea817503de10dc219851305421b2c56d409f8dce032410d815c805f1d943d881e7005e0234146809f173a0a8410580c3046e1b2c00040c3973a023406483fb0782044418e80c30a9626e2088c69f04a60f4204fc1e70eca03243d8808d051a0a840b18a14805f02343d882a1039a07ac146820f0222027c0178b9d0c4a08dc53f82a30e62060c2d2870102f62b1c4f1826705a207c204fc2ed051a03240b1809f0d3a0c22107c7b1019201541078163013e1ec414685ac839b07ac3d8808d051a0324259801b054201542ba851514d2083c06e83b715421b9c3a781cd13560e3c035894c841f1ec4146802f0c4a0a8c2d285f9082e1cb20f5c7b10e79027e39582d50e190226064809f011226420f3c765000a1a9a0b1c21f02c5057604f898f01130224371403f807e079c0ae81eb12c1083621b84a884070ebc101415182a22ffa104c40701da01e400180e4840700143b242018a0e1c620fcc1510bc9022604486a083ef189434d82130d2107d639c86fb0b9e1ca20f5c1e706da25e20f3c03f02ba0e0c1b5896282bb0e1c1c2815c807f00fc355838906e62d220f2cc8918e106465628191031904ce14d813283bb05ac3a141db885632342068c8a83b3198421341d781fe04020e7c2ed03ed05c620f83ff02e100e601c80e68007037c00141c1852e1cf20dfc08d0d4d06e622d846109b106de35685e483670abc24a41ab8f061dd20d3ca5d07b62912033c2d700cd068e0d181ab036606444f483db1611066e0d3819b150106365688aaf031a2c6a0d9cabf07b6278a0d5cb1503222b020d1ca9b08ee2a620ccc5370a7200320cbc05b06b9063e0b580050e8d002e17f80f3001505ae0b5818f000a1da20c7c16b031e31f4201875c831f1d8c0b5c18f02d501860308c4a831f0bb463d86010abe0872081c10307ce00020b5c16b0e2e05ac161876282f30cec263853b079d05de28381f482d7001463f8c7d080605aa0b0c4b30dca0fbc0b08c8c82d71b3c16186e8816b02d40d182c5163614945c040b589d2168c1628b7d0a562c7200cc019016a05ac0f3837b167505ae1c387a081fb1b640b3870c8147028c07e41638db2086c34d4159852e0a5438640fd8d361a2c1078690815302a437f40f781fa03da0abc483050104e653f85e4817f315c29f4097896a07ba02ec4b7017e04e404b8157076a017407180e7075231ca0abc4b7017e04e404b8a02826b04d40b1413f8536055a05ac3f3016904e609f876a822f0f8c08b404b8272012a0a4c079080a0cec0a4839f09da0e9204dc09b13f504de09b86a90396091a09bcaab04ba2be2001c003026d017e02f816a827b117c27e410b87f62e82045c10b011504d609e8134829301e419d83f9073e0d540104135883a0ea40b140dd880a037207bc04701ee04c2074c29d079502e605c80e8816f05340ac81488017021c09a80b700da3254005416b982e301c24183a282af08a4313810901e904362d9849a821304f40e740b98956043408483e301720c0c039815681d302e4072402981d206dc2b88028809b013402a40b38a2e1c3a043c1c101660ea4048808682bb0dbc5a94149829205342f78c8c82b3323401c83ee82af075c258413581ca038c037806c81f701cc07d4003800604d20a9c29d021e15bc0ed82af0479054621e86ae8297141c0ab4145812e12dc3c880be828714540a9800080bb025c16f84b700b9026624e8098827f025c25b84e5017d041e03a808b00d904061fd81dc81e7042c3754019816a0062066c2af186d02d605a818f03cd02d61bb8383070a255201fc96d0d560dc44af40198f5225aa002c00505c612d43aa8b9d017e31ac0df89fd007e1e7400c824d187612640ff848900f2074201fc0050eaa02fc25a89fd007e29ec5ce405d83c607940b582b9037a01740a68149081602d407a8198815b154418f80cd032d00160028755096613dc3af40058dce1c54002855105ba1ec41368c610ade0b9439682230df5006e1fd83c10036052a002c73d000a03cc259828d054202b419140f383f21ca2002c75f000a0f8c087811901c2022c101873d041a1bea056c1770a050016002873c81431e9405080210b85029605984ae800b00143af82d305da0a4c05684b3014a08240b3821904020fec1e0801b0b5603cc35b8589151a27ec24b83850369029614982d303d607d40a186fd0b4a141408084bd0afe022c0a2813f014a054437f40ad852600143af86fb0d721be421781f503b216ac1fd83c102f216240798167043205740d94005800a0a4c39e4005800a1cf2055c2af04f5022e11780f71905001617a81b904c20b4c10785ad035616942d3857f0b3a056411286bf041e0b4c0a281070b1e02b4055808b000907d60fa81ea841b083c250875a840712cc09f41d985a2080c35c413f80da04fa0aec521151900460ec8010827f0ee41da833d0752002a083c57b020e04fa08bc29b0602045a0a5c15d0295082e28a85750001) (ReplayFast.packedGroup 6 0x5062c8825b0d5a126a09fc44f00420712015c45108aa2cc2011c9fb004600ac4a8403180622c9c11789588063091c018413b808e2432056ca3f14c602b448d41358902077a096cc49089e039a094c13515c62bcc123893e810f04ec0434109821204a451d820f148904a612182251469049611f81ef0a6504765878b01043a2c1a084ca41146e087452940f792ee08845a840cb834e053410e824b15d502f606480eb02b902ee0e08a14814708e44e84097805e03a419680eb04361bb2026c95b041e259a024cb37169e08844ba404794a6093451b403192ca083c4b9401f803e0122016c02d0806025c10d821f18fe1b5a016c02d02c6087c0d78746805b00b406481bf03ee058c0dd803102c60c9c3b240318aae0b8c29d8696805b03241ff8403006200b40518681008e02ec14d80bd0d5a1794026811d019609445f540cb845203240b6832b0e92032a05ec2290536189c064853505c2042409f816d03e502ee53f84ff0bca153c1ab80bb0a7a136205dc54f030e04a40a340a38806028c63f84fe81470ffc201803118fe1ab4023829b05be08a40ba85e506ae051a026c0c90d02011c5ff8414806301342018031012f087c3a14031809a03240188c7f0d0100c602683ff005a0324018838f173616da018c0c905c600c417f8046809b03240fb81630376013404b821f0e8d01360b180c903ee1d9c171803105fe00ba025c283024900b6025802d04ee087c10a86f28097012c016804d0dfe085c075873c809b00b406480a305fa09b437682110dfd00b6016830306a6012e634804781920132016c271041600b4087839d017a02ec025804701ee008406ac027025d012e087802d0b2e0a7407b8766805b05041ce80bd017600b420280470b2e1d9a023c1630ece12d406a804a805b0504064839d017602f4279840b021e09c40df8303081200840458047005a0a74074c21f0e7900b6064812d098a00b401983d502ee058c2cb815101d105de0d9831d02a209fa0a0c271041504d609a8241039a24e209ac93d015a2b82092c2a70501047e0038344820730245288a5d0162089452140879476021c52e40db825604840d540b19866044c07240af8a0e1d8a038c98316da08bc5ad405d857602ba008c33b0a6a05e409a83cf074e01c4008403587fe05aa013c00900d204ac06d400980d204ac5f880b103aa00cc004807b00b601a408f812b024a01540818427081605040bb400983aa00cc0588009004e01a408f812b024a01bc2168c3f13be07140da805d00da03ec6528c3318e200d426885d7143e28741188a1883ab00240138069025604944f08ca5050e1ac41eb86c082ef01546198515020502c60138009024a01a406c854f0d76075435e400980d2047c0958125187202c4004843904d505960c08000827704ec121824b14a104ee51c81f1146d021e0e68a52804f04ec0138177023e04ac0438c3317ee040a09dc02702ee30cc034811f025604940438165020604ec0198427081614540a0c20d085a0a6c1a2854f02a20f4a043c177010e1cea09dc13b0462092c51a413b9486087451c4087804e05dc6198027023e04ac0438515041a0a6c387816b00aa07bc0b240878282047c095810300020154043816b053604ea0bbcca500d1009e0348079004e01540ec828702ed076606c854f0e7d009e0138068838b00cc03283408373089410e8b34826f2aa455282191545026e04d8137044606e201ac1c50069021e034812b084e107c208840f081601bc0398079023e04940cc81b501f601b404381cf07a6038c04181d903cb0a6c12741d985420c1412282490595073e0f281d8836b1dd462182a0834f2b94576821915ed0536571823115bd0026092812b023e01a40588421029a0c0c0048c38816310840a682b7187201cc05889df01dd01a6017829d00d21cf20b2c1a713b501a6034802f00f20a6c14e80c3024a0a1c3af875507f202a60e7805480d300bc14d829d04a61a9c12b8119050e01a40f7873d043e0fc42d285ab0afe16240da86bf02ca1c540b387650dce0c74054425784a60154095823f03de141c52e825597ee00020e7c507039d094e002802f053a0a6c095812504a6155c0f780050ece299c0fc8b8e84a700bc14d8005053a093e0b5873e815b0dfc056424d870202b2125c37d015901ae03580ac848f0dec056424386f202b2120c385015908fe1fa80ac846f0dd4056423586e602b2118c371015908be1b780ac844b0db4056422386d602b2110c369015908761b380ac84330d94056420f86c602b20fac387015907c61c180ac83df125c056405388f6014a0b1c0c902c507ae5f48004833331f400240e985fe03a20bec121097d018e0cc806280a7014c125817c83c330cc3d6801883ab10044ef857c839b0ddc056410382060a620e5c147172e135a0a1c3d90285005600a80ac838f0214071415b82b602b20dec2c90159006600c83a5015906e613981b9133a07244d641b9838e072c55341878a9e182201fc3a3007e02b20c1c1b9068905ee00e85bb028d05c636982c30db1051e1d0818701590446046811105ba15bc01740ad82f61cdc0a380ad02e2060c2ff8750828f060c3998146815b060c3a982dd0159060e2aa874b0aaa1ec43a941818a0e01520bdc74f194a1d3407cc507052e03e20bacc3b0f4d034607280d10d4d))) (q (q (ReplayFast.packedGroup 6 0x1f402280a709aa124415b8013014a1cd204ec06f01e20a9411980fb035205ac042822d0ef5019606784a5004a030c069845f09f60194270408181020274121820f16b5027659382251681022e0588146811302c408440838032033c32a408196da06e45a64079969e2dbc10e8b3680cb02040e389248033006426880868033062c268803f0032019432a4077983a0274072406581c2057c0f04021833a028a00ec0ed00fe0392001c079004e0084037809701aa0d64001801d097a019409280cb0106046403b84d280cb01e40fe84d28007007425e80270042000c04b807900e601bc03282b30976041c21f820501aa050a041c083044602b2041cb0104322c1a035c09f00d501960378079012e03541ac806500d728e4521820f14a1019604b80d500de01e41ac809e803b025c06a80bb003a01e4267806f06b201aa00ec06f00f2025c06a8359010602ec061809701aa01e400e807300de0d640848345041a009c06280b4803b02ec05e8021012e0354205807900e60074048806501fe093a00ec07900de025c06a8359017613340138021081a102c07d812901160ec4187801d06a1008603c809700e600840cc80890176102c2688c8d1856019407e80ff03f10226010807900de025c06a83590111020e04180bf16ca08c45a540bf83e208945aa408396f22d641118b6a804301e40398117025a01bc04b80d506b204240cc80bb017a01e4039811701c60084041806f012e03541ac84d103ba2e4c4fb809b0db9008607180bb00de01e404b80d5017e102c0138073018e02f40cc812f09a2323401081dd01ea280c0a08591186104be04b806f00f203541ac840b00e604a40448116825304fc084402180420192092c125165a2c941128b3a824b04945a3821d16c50496107824316a504660cf81ad026d00161d78004806b00d40024037806e001208bc1cf0009045610480048223076c002410f93be0012086cc3f0009042e21c800481b30364002410382fa0012080cc71000903f616c800481ef09d400240f1994a0012075cc7f000903a62fa800481c3302400240dd97ce001206ac41f0009034e212800481a30fdc00240cf88060012066c4070009030e2a78004817f108400240bd8aaa001205dc42d000902e62158004815b073457f409f813e290410c8a36813f088c0e68a34812f109c002408d81aa04c2044c0050206022452081f114890226111823114a501ae52b8a5f04462922034c06900d625d4121898480d709341238b6e80d32d0c4ad81f5166d019e112823712e9018626c84d701ca039c030813b007e0d1c20281fc800b00140f34039897600be0198038803731e436884d88023083c47e4005800a025c017829d01590016046801b00ce030c07480c903821d7c17685dd061212d419381af0b5200bc274855d01161d540088005024a015200dc067005e1d7c0458747096a0c9c0d784e9003600443aa401b80361acc17b800503de1d1411f81508023101419d84a307de0042033c0c90ebe0224034806701fa1ce41db89010e8e01ac25980dc80cf032404482a10ebe019c37681710eaa12cc02a80dd0009019e07480c901120a8406181c105da0c242d3857b00d21d7c03380f1021616b402a408983821d7c04483b7013e27d2056c111142900260c8819b031900160028c7500121d92054c043181a072a004c00500121d7c37283c107f602fa002c005007b0fec1ff875e801b126c3878156800b00f408a800d07da001401f850f00120f0460183ce807b32943af4005994a0014101802701d6006c3538b9b071e025c08880ce800b329400d80270012155c00286a703821d7c5cd810101a632840d7841a801b045400680270329003608a8bbb01520a0414e80cd194a04bc01e80190902003201ec0090aae09bc01e40a98a1e3294006c25f01a100266528009001a00141018556801b045435380970ebe0fec00681c1142a01a409783cd025100360df875f053a0be400481150aa200340ca8bbb034202e2006c3fb022a02f41f64009822a31d4006829d00121d7c1fd812f079a02b2006c00d18ea1d7a021c15d01ed003663a811507f603845dd83ed0a1a143c00686a7012e02f40fd82dd0175003608a83fb07da143c28683c10e6602a407f84f902660f440068c45008502a600285af0522056405440e1822a02ac140850d0a1e07ec07082290a3204340c940e1852204f426c40bd87f61434353809703ae16bc14880ca81730a443ac81a4816f078c34340a9963e2c1410e8b0c803702a405c801b0d4e0c0408780eb012e02dc05e40a9817206fc05485930d4e025c04f89f2815303ac00dc73d0eca006c05c81bf023210ba00dc0b9038206fc061875f003602a205cc119022e02e418080e102a5063e17683131925045e08b818e8323064454f40cf93462b5c06789c282ef05dc51b416d82da25c20c3c187125d05e60bc8ae081ef03dc59c41a7893a07b423a84c2830f2b241108aca82db05b45994179927a08845744177921a08845204175921208bc51a414f848e244a09dc4d700c2051a079c2b1055a053c1038bb901e5011e09d80471212090c488404783ea011a0b6c221048e2d2a023ca3b048e011a0b1c22113dd05760ae820f045e25720aec969048e2caa018c031169a25cc1108b3482a3141c63d8c630a5d053612382411679) (ReplayFast.packedGroup 6 0x8ac00b4013819a033c01e802a8023001c06680130186033c0968005025603a40398127001600f4008802300571ab40db802e8047096c0e98b9302e627dc10680b1005201e428f8080800f001409580e900e601bc093812100160334067803d028a001c0618023075627ec01584ff02d60084384402b80e6049c090812b019a033c12d80c50766104c1d4877501f5008e09380cd007a01cc03781210256033c06f809100da0044154877501b6104c1e282ad00ba03cc11e814106a100460678034800f0334067803d01720444205816100da1dd40ee4005819a033c0038005018605840f54005819a00f405880e7000e025406680cf007a004401c8345041a00140264011819a001c01e8147000a2fdc0244007819a00f4067812d00c201dc00380230061001e00380cd019e04b401e806100ee010c06180bd03b9001e01e80cd019e04b40308077008600f406680cf025a018403b800b017a133c268816d000e127422680cd007a01dc01580e500162fdc024851f037a048c14d801102961b1c109804f030d008e066803d019e04b403080b10046030c0214023819a033c0db4005819a00f4058800b019e016c0028031169a25cc01c823700e1001606780cd007a02c407280e7012a00140a2800b0a3e07740118c3b007201fc0284023828e02a426784d102f6008a002c09701050006067803d00ce000428a80050d460334016873f05a2063a033c03d015d011e066803d00ce1eb4023405b819a033c01e80750d5a0d5c0db81ef00b6294a03ac0cd019e030c034c1610171007e00f8bb280b7016c11781f5148901965a28b61041e2dca010c0210f6d004600889ed02c623fa008c011045e091c4f5405180a2019458381f51611019611b822f161d01360268b6f130a08bc5ae4011802223ea02dc911044a242a028c949128e08944a5402980520472015c05102f1008e003814713f605e4011816d02aa00ac0e484710132303c26d84dd0bbe00c42ad845902d213f2029c175041e0192025c05b00f900a604e820f04862c22006c25904b60b7c628400b819a00f4067802900d2002c006803900ee03a40258121087e02cc000814b052e2b544f38aff157a084c13483df00a5012e066803d010e00360058069019e0334006806f009630ec5e88433180e0d42025c0cd007a0222017c19702110036066803d019e00a4034800b01ca00340178c8909a606240e8400d828e0a9c0d8400b801a01a4067803d019a002c03a804b010901d601783448017003403480cf007a033400580e701ca0834045812d08c201d464784d2801710d4219800d00d20334067803d032e0424096846109a61324106800a813b2c0c1128afe801b01a407480cf019a02740938121001a164404f8035806a1d0a04fc0c308ad0276066803d010f01dc0678039010d012e090804b021101a6066812b019e01a4096803d00c201dc043c02902e90186072814700c22e5c00984d280d304ac07380cf019a02540348087012f02f40c1408780d204ac07280cd010702f40544069819e03340418c3b00d10216066803d0115020e09580e7012a033c01e80cd00d212ec03f816b00c2030c3a1407f819a04ac0738095019e0d1421984bb01ca0a6c2dc82ee80d304ac0668029007a02c40ba4029807a03341078247016200a4095890a80530cbc03480290772025404884a313fa033401e80b1048e083c48580cf007a049c09080df01f603bc3ba82af056e05bc0b5831903861b5c0b3870a8053033401e80b10486083c52280cd041e00f405880650242275c095812700fe11644e48a4b005228aa03fc0cd02560484067849b0e1e0034241872500fe09941318acc80ff0c3455f4069819a00f40588069019a0cbc0a384d102b901a60348127019a00f405880730256090c10784b3096e03a464e8a45019e00f4066814103b901f660e8c2f09ad01a60668013007a01a40588243041e2d7a034c0cd0026083c01e8077149d0196123890a80a3014410782471275014649c822f15bd001e0038913045e2952003ca47000e053c52a400780a20194034800700ce2ddc1208b68800f01a43d68583000e038425d406980a22cfc2408065166203dc0a6406580a2255c602898080a301f44ab805112f607c44b7405180ca034461d849317760142032c065079201a44c3407d83ea2952034c35f0f7901961ac806506ad019e01e80cf01ee0d64032c433023d0136033896703ea2d3a024c049009a091c1178b288033000c00c406389a2040200cc01901c90116022806312d2088c4bb4063848208d45a8404596ce25fc1178b568033011405d80e700fe07f406e8019007e133c0318065148608bc5284065819225ac49f897b12fa258424e8473077a17142f081a7098624c40f4838a80c7018c00c890d046a2902031c0190482088c4854045810e04d40354019812e0354058401389a2004c00c80f1019e048432a814707ca01a408980e50301004e00c84d10106004c02280f102560424153877706a101160418044801f003c1ac404581e213440a38025854e1062009c0f10162006406780830186134405e814700ca1d0c0378127025603c425280250186034c0098515041a0114288810308860a9407d81a9010a018a022c48d015613540b54013824e04ac06784cd01861344069809d006a01cc037825b0efe)) (q (ReplayFast.packedGroup 4 0x401b800501f21cfa002c00101860362000c0070002001405d800b004e056c01f84d10202035c5df8008801703c43d68c3301e20092004c019013602da003c00101e2001c0f0800b000f03c4000801900aa00340038bbf001e00fc019844f068601ec222846500ae016432f8009034608ec388400f977e0acc6018483044d001e0068001002a003c0198006801f0004002800d007e018c022400d800203c46328c050081002e000806a800f000408680bb000a30ac26883b4800b0004002801501e22fdc078801902c9001607880050032106c1ac400581e2001461487ad03fd001600c800e8003001c02380050016030c000400b8016001406680cf001a1954082853f0001003600280cd019e01a4000400b800e03340298176800f001400380cd007a033c141820d17a2042401e80cd17ed001e01e8164800b0334067803d001600140958073000e04b4006804b0022004c00d803b17ee04e400b401381d62ecc00f8c9d13f600ec5168483011d0046066803d000a003402580cf000e04b4095800b002600445fb8017962605fc032401180520304040400d819a033c003812d000a04ac093800b007a030c00880df001a13fc04482c104aa070c0108200801b00140088007019a030c067812d025601bc093803d0026022412d800d18a2) (ReplayFast.packedGroup 2 0xa0004085800101e200dc02a8115019a06640f2800101e200dc02a80cd03321b140018741030a1cba001c0f1000200dc02a80cd021e000c194805f022a0a84076801d0176052405080ff012602341e9811b09ea11b426882ee800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16746 : (runProg 6 (evenMask 217) (s16746,get4 s16746 0) p16746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h46 h60 h63 h64 h76 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s16746 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6294 u16 16) u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1195 u88 88),(R (R Z7406 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2279,Z3886⟩,⟨⟨(R u65 Z227 65),(R Z6474 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1410,Z7498,Z1410,Z1410⟩,(R u113 Z2604 113),Z4799⟩,⟨⟨Z512,(R (R Z6779 u16 16) u80 80),Z512,Z512⟩,⟨(R u93 Z1591 93),(R Z7689 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2996 u124 124),(R (R Z5567 u42 42) u48 48)⟩,⟨⟨(R Z983 u84 84),Z6869,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1834,Z7840,Z1834,Z1834⟩,Z3465,Z5988⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6330 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,(R (R (R Z7429 u16 16) u80 80) u88 88),Z1254,Z1254⟩,(R u109 Z2412 109),Z4326⟩,⟨⟨(R Z298 u78 78),Z6516,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1461 u84 84) u124 124),Z7520,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u113 Z2713 113),(R (R Z4871 u38 38) u48 48)⟩,⟨⟨(R u76 Z600 76),Z6795,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7730,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u60 Z3060 60),(R (R Z5664 u39 39) u103 103)⟩,⟨⟨(R u20 Z1001 20),(R Z6959 u88 88),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R Z1867 u104 104),Z3596,(R Z6026 u64 64)⟩⟩,⟨⟨⟨Z88,Z6382,Z88,Z88⟩,⟨Z1329,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1329,Z1329⟩,(R u113 Z2514 113),(R Z4462 u62 62)⟩,⟨⟨(R Z349 u103 103),(R Z6572 u104 104),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1494 93),Z7581,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u63 Z2805 63),(R Z5292 u42 42)⟩,⟨⟨Z724,(R Z6823 u88 88),Z724,Z724⟩,⟨Z1760,Z7756,Z1760,Z1760⟩,Z3206,(R Z5732 u42 42)⟩,⟨⟨(R u93 Z1082 93),Z7082,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2110 109),Z3649,Z6108⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6430,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,(R (R Z7472 u16 16) u80 80),Z1360,Z1360⟩,(R u113 Z2554 113),(R (R Z4596 u38 38) u42 42)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z6632,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1533 93),(R (R Z7644 u88 88) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2927 113),(R Z5475 u38 38)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6849,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R Z7795 u64 64),Z1818,Z1818⟩,Z3351,(R (R (R Z5823 u39 39) u48 48) u103 103)⟩,⟨⟨(R Z1143 u88 88),Z7309,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R (R Z2210 u41 41) u47 47),Z3818,Z6154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z2289 u124 124),(R Z4016 u38 38)⟩,⟨⟨(R u14 Z261 14),(R Z6484 u88 88),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u20 Z1415 20),(R Z7502 u88 88),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2614 113),(R Z4806 u42 42)⟩,⟨⟨(R u76 Z539 76),(R (R Z6783 u16 16) u80 80),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1627 u16 16),Z7699,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u63 (R u60 Z3006 60) 63),(R (R Z5600 u39 39) u103 103)⟩,⟨⟨Z988,(R (R Z6886 u16 16) u80 80),Z988,Z988⟩,Z1838,Z3512,Z5996⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6344 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2484 u80 80) u110 110),(R Z4362 u62 62)⟩,⟨⟨Z308,Z6528,Z308,Z308⟩,⟨(R u29 Z1477 29),Z7546,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2757 u38 38) u56 56),Z5208⟩,⟨⟨(R u76 Z607 76),(R Z6806 u88 88),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7739,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 Z3067 60),(R (R Z5675 u38 38) u48 48)⟩,⟨⟨(R u20 Z1005 20),(R Z6975 u88 88),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u109 Z1906 109),Z3616,Z6050⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6404 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1346,(R (R Z7457 u16 16) u80 80),Z1346,Z1346⟩,(R u113 Z2521 113),(R Z4518 u38 38)⟩,⟨⟨Z353,Z6580,Z353,Z353⟩,⟨(R u93 Z1498 93),(R Z7589 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2839 u103 103) u127 127),Z5420⟩,⟨⟨(R Z771 u80 80),(R Z6831 u104 104),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1765,(R Z7770 u104 104),Z1765,Z1765⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5753 u38 38) u39 39) u103 103)⟩,⟨⟨Z1108,(R (R Z7193 u16 16) u80 80),Z1108,Z1108⟩,Z2176,Z3691,Z6118⟩⟩,⟨⟨⟨Z141,Z6444,Z141,Z141⟩,⟨Z1380,(R (R Z7481 u16 16) u80 80),Z1380,Z1380⟩,(R u113 Z2558 113),(R (R Z4628 u39 39) u103 103)⟩,⟨⟨(R u1 Z408 1),Z6656,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1555 29),(R (R Z7652 u88 88) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2946,(R Z5488 u42 42)⟩,⟨⟨Z908,(R Z6855 u64 64),Z908,Z908⟩,⟨Z1822,(R Z7803 u104 104),Z1822,Z1822⟩,Z3373,(R (R Z5855 u48 48) u62 62)⟩,⟨⟨Z1148,Z7347,Z1148,Z1148⟩,Z2237,Z3830,Z6210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6312 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1204,(R (R Z7419 u16 16) u80 80),Z1204,Z1204⟩,(R u109 Z2321 109),Z4210⟩,⟨⟨Z277,Z6496,Z277,Z277⟩,⟨(R u20 Z1424 20),(R Z7507 u88 88),(R u20 Z1424 20),(R u20 Z1424 20)⟩,Z2626,(R Z4821 u48 48)⟩,⟨⟨(R u76 Z545 76),(R (R Z6787 u16 16) u80 80),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7709 u104 104),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R (R Z3046 u124 124) u127 127),(R (R (R Z5617 u38 38) u39 39) u103 103)⟩,⟨⟨(R u20 Z993 20),(R (R Z6935 u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,Z1853,Z3536,Z6006⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6354 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2505 49),Z4382⟩,⟨⟨Z328,(R Z6538 u104 104),Z328,Z328⟩,⟨(R u93 Z1486 93),(R Z7556 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u120 Z2773 120),(R Z5261 u42 42)⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z6811,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z7743 u104 104),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R (R u60 Z3074 60) u64 64),(R (R Z5688 u42 42) u48 48)⟩,⟨⟨(R u20 Z1009 20),Z7017,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R (R Z1971 u104 104) u110 110),Z3632,Z6058⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6412,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1351,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1351,Z1351⟩,(R u49 Z2529 49),(R Z4547 u62 62)⟩,⟨⟨Z359,(R Z6606 u104 104),Z359,Z359⟩,⟨(R u29 (R u14 Z1503 14) 29),Z7620,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u120 Z2877 120),(R Z5436 u42 42)⟩,⟨⟨Z776,(R Z6840 u104 104),Z776,Z776⟩,⟨(R Z1791 u39 39),(R (R Z7775 u64 64) u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u120 Z3305 120),(R (R Z5772 u42 42) u62 62)⟩,⟨⟨Z1118,(R Z7269 u104 104),Z1118,Z1118⟩,(R Z2184 u110 110),Z3763,Z6130⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z6454 u88 88),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1388,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1388,Z1388⟩,(R u49 Z2586 49),(R (R (R Z4642 u39 39) u62 62) u103 103)⟩,⟨⟨Z459,Z6668,Z459,Z459⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7659 u64 64) u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2979,Z5526⟩,⟨⟨(R Z931 u84 84),(R Z6859 u104 104),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1826,(R (R Z7807 u64 64) u104 104),Z1826,Z1826⟩,Z3417,Z5968⟩,⟨⟨Z1161,(R (R Z7398 u16 16) u80 80),Z1161,Z1161⟩,Z2241,Z3864,(R Z6246 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1212 20),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u109 Z2325 109),(R Z4247 u62 62)⟩,⟨⟨Z292,(R Z6504 u104 104),Z292,Z292⟩,⟨Z1440,Z7513,Z1440,Z1440⟩,(R u120 Z2660 120),(R Z4852 u42 42)⟩,⟨⟨Z557,(R (R Z6791 u16 16) u80 80),Z557,Z557⟩,⟨(R (R Z1653 u80 80) u88 88),Z7716,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R (R Z3050 u124 124) u127 127),(R Z5641 u62 62)⟩,⟨⟨(R u20 Z997 20),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,Z1860,Z3574,Z6016⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6366,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1321,(R (R Z7446 u16 16) u80 80),Z1321,Z1321⟩,(R u113 Z2509 113),(R Z4414 u62 62)⟩,⟨⟨Z334,Z6548,Z334,Z334⟩,⟨(R u93 Z1490 93),(R Z7572 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2780,(R (R Z5280 u38 38) u48 48)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6819 u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7747 u64 64) u104 104),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z5720 u38 38) u48 48)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z1976 u104 104) u110 110),Z3639,Z6078⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6420 u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1356,Z1356⟩,(R u113 Z2550 113),(R (R Z4560 u39 39) u103 103)⟩,⟨⟨Z366,(R Z6622 u104 104),Z366,Z366⟩,⟨(R u93 Z1527 93),(R Z7637 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z5459 u48 48)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6845,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1813 u103 103),Z7783,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3323,(R (R (R Z5797 u38 38) u42 42) u48 48)⟩,⟨⟨Z1138,(R (R Z7300 u16 16) u80 80),Z1138,Z1138⟩,Z2197,Z3811,(R Z6140 u104 104)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z6464 u88 88) u104 104),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1406,Z7492,Z1406,Z1406⟩,(R u49 Z2590 49),(R (R Z4654 u42 42) u48 48)⟩,⟨⟨Z495,(R (R Z6733 u16 16) u80 80),Z495,Z495⟩,⟨(R u93 Z1580 93),(R Z7668 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2992,(R (R Z5552 u38 38) u42 42)⟩,⟨⟨Z936,Z6863,Z936,Z936⟩,⟨Z1830,Z7819,Z1830,Z1830⟩,Z3451,Z5980⟩,⟨⟨Z1187,(R (R Z7402 u16 16) u80 80),Z1187,Z1187⟩,Z2270,Z3880,Z6266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6298 u16 16) u80 80),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1196 u88 88),(R (R Z7408 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u76 Z2281 76),Z3931⟩,⟨⟨(R u65 Z232 65),(R Z6476 u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,Z7499,Z1411,Z1411⟩,(R u113 Z2605 113),Z4802⟩,⟨⟨Z531,(R (R Z6780 u16 16) u80 80),Z531,Z531⟩,⟨(R u93 Z1593 93),Z7691,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2998 u124 124),(R (R Z5579 u48 48) u62 62)⟩,⟨⟨(R Z984 u84 84),Z6871,(R Z984 u84 84),(R Z984 u84 84)⟩,Z1835,Z3496,Z5990⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6334 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2421 109),(R Z4334 u38 38)⟩,⟨⟨(R Z299 u78 78),Z6518,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1468 29),Z7525,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2731,(R (R (R Z4876 u39 39) u42 42) u103 103)⟩,⟨⟨(R u76 Z601 76),Z6800,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7733 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u60 Z3061 60),Z5666⟩,⟨⟨(R u20 Z1002 20),(R Z6971 u88 88),(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R Z1869 u104 104),Z3613,Z6034⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6386,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1335,(R (R Z7454 u16 16) u80 80),Z1335,Z1335⟩,(R u113 Z2515 113),Z4470⟩,⟨⟨(R Z350 u103 103),Z6574,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1495 93),Z7582,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2810 u39 39) u56 56),(R Z5298 u48 48)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z6828 u64 64) u88 88),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1761,Z7757,Z1761,Z1761⟩,(R Z3207 u110 110),(R (R Z5736 u42 42) u62 62)⟩,⟨⟨(R u93 Z1083 93),(R Z7107 u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2116 109),Z3651,(R (R Z6110 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6432,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1368,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1368,Z1368⟩,(R u113 Z2555 113),(R (R Z4603 u38 38) u48 48)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z6636,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1535 93),(R Z7645 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2933 113),(R (R Z5476 u38 38) u48 48)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6850,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,(R Z7797 u104 104),Z1819,Z1819⟩,Z3352,(R (R (R Z5826 u39 39) u62 62) u103 103)⟩,⟨⟨(R Z1144 u88 88),Z7321,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2223,Z3820,Z6156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6306 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,(R (R Z7412 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2318 109),(R (R Z4018 u39 39) u103 103)⟩,⟨⟨(R u14 Z264 14),(R Z6486 u88 88),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u60 Z1417 60),(R Z7503 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2615 113),(R Z4808 u48 48)⟩,⟨⟨(R u76 Z541 76),(R (R Z6784 u16 16) u80 80),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1628 u64 64),Z7703,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u63 Z3018 63),(R Z5601 u42 42)⟩,⟨⟨(R u20 Z990 20),(R (R Z6932 u16 16) u80 80),(R u20 Z990 20),(R u20 Z990 20)⟩,Z1847,Z3527,(R Z5998 u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R (R Z2485 u80 80) u104 104) u110 110),Z4370⟩,⟨⟨Z314,(R Z6530 u64 64),Z314,Z314⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7547,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u120 Z2762 120),Z5211⟩,⟨⟨(R u76 Z611 76),Z6807,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7740 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u60 Z3068 60),(R (R Z5681 u39 39) u103 103)⟩,⟨⟨(R u20 Z1006 20),Z6990,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R Z1920 u103 103),Z3617,Z6052⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6406,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1347,(R (R Z7458 u16 16) u80 80),Z1347,Z1347⟩,(R u49 Z2525 49),(R Z4526 u42 42)⟩,⟨⟨Z354,Z6586,Z354,Z354⟩,⟨(R u93 Z1499 93),(R Z7597 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u120 Z2867 120),(R (R Z5423 u39 39) u103 103)⟩,⟨⟨(R Z772 u80 80),Z6833,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1787 u39 39),(R Z7772 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z5756 u38 38) u48 48)⟩,⟨⟨Z1111,(R (R Z7200 u16 16) u80 80),Z1111,Z1111⟩,Z2177,Z3719,Z6120⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6446 u64 64),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1382,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1382,Z1382⟩,Z2575,(R (R (R Z4630 u39 39) u48 48) u103 103)⟩,⟨⟨(R u1 Z420 1),Z6658,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1556 29),(R Z7653 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u60 Z2950 60),(R (R Z5489 u42 42) u48 48)⟩,⟨⟨Z926,(R Z6856 u104 104),Z926,Z926⟩,⟨Z1823,(R Z7804 u104 104),Z1823,Z1823⟩,Z3375,Z5954⟩,⟨⟨Z1154,Z7353,Z1154,Z1154⟩,Z2238,Z3854,(R (R Z6236 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6314 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1206 20),(R (R Z7421 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2322 109),Z4211⟩,⟨⟨Z285,Z6498,Z285,Z285⟩,⟨(R u60 Z1426 60),(R Z7508 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2628,(R (R Z4841 u39 39) u103 103)⟩,⟨⟨(R u76 Z546 76),(R (R Z6788 u16 16) u80 80),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7711 u64 64) u104 104),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R (R Z3047 u124 124) u127 127),(R (R Z5620 u38 38) u48 48)⟩,⟨⟨(R u20 Z994 20),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u20 Z994 20),(R u20 Z994 20)⟩,Z1854,Z3542,Z6008⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6356 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1299 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2506 113),(R Z4386 u38 38)⟩,⟨⟨Z329,(R Z6540 u104 104),Z329,Z329⟩,⟨(R u93 Z1487 93),(R Z7567 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u120 Z2774 120),(R Z5263 u48 48)⟩,⟨⟨(R u76 Z615 76),Z6812,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z7744 u104 104),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R (R u60 Z3078 60) u64 64),(R Z5693 u48 48)⟩,⟨⟨(R u20 Z1011 20),(R (R Z7068 u16 16) u80 80),(R u20 Z1011 20),(R u20 Z1011 20)⟩,(R (R Z1972 u104 104) u110 110),Z3633,Z6062⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6414,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1353,Z1353⟩,(R u49 Z2530 49),(R Z4555 u38 38)⟩,⟨⟨Z360,(R Z6608 u104 104),Z360,Z360⟩,⟨(R u29 Z1505 29),(R Z7622 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z5438 u48 48)⟩,⟨⟨Z830,Z6841,Z830,Z830⟩,⟨Z1799,Z7776,Z1799,Z1799⟩,Z3306,(R (R Z5781 u48 48) u62 62)⟩,⟨⟨Z1121,(R (R Z7293 u16 16) u80 80),Z1121,Z1121⟩,(R Z2185 u110 110),Z3767,Z6134⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z6458 u88 88),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1391,(R Z7489 u88 88),Z1391,Z1391⟩,(R u49 Z2587 49),(R (R (R Z4643 u39 39) u62 62) u103 103)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z6680,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u29 Z1567 29),(R (R Z7660 u88 88) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2989,(R (R Z5534 u39 39) u103 103)⟩,⟨⟨(R Z932 u84 84),(R Z6860 u104 104),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1827,(R (R Z7816 u64 64) u104 104),Z1827,Z1827⟩,Z3422,(R (R Z5970 u16 16) u80 80)⟩,⟨⟨Z1167,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1167,Z1167⟩,Z2242,Z3866,(R Z6248 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6322 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1213 20),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u109 Z2326 109),Z4314⟩,⟨⟨(R Z294 u78 78),Z6508,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u76 Z1442 76),Z7515,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R (R Z2678 u84 84) u124 124),(R Z4854 u48 48)⟩,⟨⟨Z564,(R (R (R Z6792 u16 16) u64 64) u80 80),Z564,Z564⟩,⟨(R Z1655 u80 80),Z7720,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u60 Z3054 60),(R (R Z5645 u48 48) u62 62)⟩,⟨⟨(R u20 Z998 20),(R Z6947 u88 88),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1864,Z3575,Z6020⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6368,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,(R (R Z7447 u16 16) u80 80),Z1322,Z1322⟩,(R u113 Z2510 113),Z4422⟩,⟨⟨Z340,Z6560,Z340,Z340⟩,⟨(R u93 Z1491 93),(R (R Z7577 u64 64) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2785,(R (R Z5283 u38 38) u62 62)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6820 u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,Z7748,Z1749,Z1749⟩,Z3195,(R (R Z5726 u39 39) u103 103)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R Z2053 u38 38) u39 39) u56 56),Z3642,Z6082⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6424,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z1357,Z1357⟩,(R u113 Z2551 113),(R Z4583 u62 62)⟩,⟨⟨Z369,(R Z6624 u104 104),Z369,Z369⟩,⟨(R u93 Z1528 93),(R Z7641 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2893,(R Z5464 u38 38)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6846,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1814 u103 103),Z7784,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3328,(R (R Z5802 u38 38) u48 48)⟩,⟨⟨Z1139,(R (R Z7301 u16 16) u80 80),Z1139,Z1139⟩,Z2198,Z3813,Z6142⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6468 u88 88),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1407,Z7494,Z1407,Z1407⟩,(R u49 Z2591 49),(R (R Z4666 u42 42) u62 62)⟩,⟨⟨(R u76 Z499 76),Z6769,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1581 93),(R (R Z7672 u64 64) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2993 u124 124),(R (R Z5554 u38 38) u48 48)⟩,⟨⟨(R u20 Z941 20),Z6864,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1831,Z7820,Z1831,Z1831⟩,Z3452,(R Z5982 u88 88)⟩,⟨⟨Z1191,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1191,Z1191⟩,(R u76 Z2272 76),Z3881,Z6270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6300 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1197 u88 88),(R (R Z7409 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u76 Z2283 76),Z3990⟩,⟨⟨(R u65 Z233 65),(R Z6478 u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,(R Z7500 u64 64),Z1412,Z1412⟩,(R u113 Z2612 113),(R Z4804 u38 38)⟩,⟨⟨(R Z534 u12 12),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1604 u127 127),(R Z7696 u64 64),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2999,(R (R Z5590 u39 39) u103 103)⟩,⟨⟨(R Z985 u84 84),Z6872,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1836,Z3505,Z5992⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6336 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1260 29),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2467,(R Z4336 u38 38)⟩,⟨⟨Z300,Z6520,Z300,Z300⟩,⟨(R u29 Z1470 29),Z7533,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2734,(R (R Z4877 u39 39) u103 103)⟩,⟨⟨(R u76 Z605 76),Z6801,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7734,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u60 Z3062 60),(R (R Z5673 u38 38) u42 42)⟩,⟨⟨(R u20 Z1003 20),(R Z6973 u88 88),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R Z1870 u104 104),Z3614,(R (R Z6042 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6398 u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1337,(R (R Z7455 u16 16) u80 80),Z1337,Z1337⟩,(R u113 Z2517 113),(R Z4506 u62 62)⟩,⟨⟨(R Z351 u103 103),Z6576,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1496 93),Z7585,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u120 Z2817 120),(R Z5301 u62 62)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6829,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1762,(R Z7767 u64 64),Z1762,Z1762⟩,(R Z3208 u110 110),(R Z5738 u48 48)⟩,⟨⟨Z1095,(R (R Z7188 u16 16) u80 80),Z1095,Z1095⟩,(R u109 Z2128 109),Z3689,(R (R Z6112 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6434,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1370,(R (R Z7477 u16 16) u80 80),Z1370,Z1370⟩,(R u113 Z2556 113),(R (R Z4626 u39 39) u103 103)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z6648,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1553,(R Z7646 u88 88),Z1553,Z1553⟩,(R u113 Z2934 113),(R (R Z5482 u39 39) u103 103)⟩,⟨⟨Z883,Z6853,Z883,Z883⟩,⟨Z1820,(R Z7799 u104 104),Z1820,Z1820⟩,Z3353,(R (R (R (R Z5830 u39 39) u48 48) u62 62) u103 103)⟩,⟨⟨(R Z1145 u88 88),(R (R Z7342 u64 64) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2235,Z3823,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6308 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1202 20),(R (R Z7417 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 Z2319 109),Z4194⟩,⟨⟨(R Z270 u38 38),(R Z6488 u88 88),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u20 Z1418 20),(R Z7505 u88 88),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u113 Z2616 113),Z4815⟩,⟨⟨(R u76 Z543 76),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7704 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z3041,(R Z5603 u48 48)⟩,⟨⟨(R u20 Z991 20),(R (R Z6933 u16 16) u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1848,Z3528,(R Z6000 u104 104)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R (R Z2487 u80 80) u104 104) u110 110),Z4374⟩,⟨⟨Z317,Z6534,Z317,Z317⟩,⟨(R u93 Z1484 93),Z7552,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u120 Z2764 120),Z5224⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6808,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7741 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z3072 60),(R (R (R Z5682 u39 39) u48 48) u103 103)⟩,⟨⟨(R u20 Z1007 20),Z7004,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1960,Z3619,(R Z6054 u88 88)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6408,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1348,(R (R Z7459 u16 16) u80 80),Z1348,Z1348⟩,(R u49 Z2527 49),Z4530⟩,⟨⟨Z356,Z6594,Z356,Z356⟩,⟨(R u29 Z1501 29),Z7603,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u120 Z2868 120),(R Z5426 u48 48)⟩,⟨⟨(R Z773 u80 80),Z6837,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1788 u39 39),(R Z7773 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z5762 u39 39) u103 103)⟩,⟨⟨Z1114,(R Z7203 u88 88),Z1114,Z1114⟩,Z2182,Z3722,(R Z6122 u88 88)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6450 u88 88),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1384,(R (R Z7484 u16 16) u80 80),Z1384,Z1384⟩,(R u49 Z2578 49),(R (R (R Z4631 u39 39) u48 48) u103 103)⟩,⟨⟨(R u65 Z434 65),Z6662,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7654 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u60 Z2961 60),(R (R Z5501 u48 48) u62 62)⟩,⟨⟨Z927,(R Z6857 u104 104),Z927,Z927⟩,⟨Z1824,(R Z7805 u104 104),Z1824,Z1824⟩,Z3384,Z5960⟩,⟨⟨Z1155,(R Z7354 u104 104),Z1155,Z1155⟩,Z2239,Z3860,Z6242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6316 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1207 20),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u109 Z2323 109),(R Z4219 u38 38)⟩,⟨⟨Z286,Z6500,Z286,Z286⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z7509 u88 88),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u60 (R u20 Z2643 20) 60),(R Z4850 u38 38)⟩,⟨⟨(R u76 Z548 76),(R (R Z6789 u16 16) u80 80),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1639,Z7712,Z1639,Z1639⟩,(R (R Z3048 u124 124) u127 127),(R (R (R Z5627 u39 39) u48 48) u103 103)⟩,⟨⟨(R u20 Z995 20),(R (R Z6941 u16 16) u80 80),(R u20 Z995 20),(R u20 Z995 20)⟩,Z1858,Z3563,Z6012⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6358,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R (R Z7444 u16 16) u80 80),Z1307,Z1307⟩,(R u113 Z2507 113),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨Z331,Z6544,Z331,Z331⟩,⟨(R u93 Z1488 93),(R Z7568 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u120 Z2775 120),(R (R Z5269 u39 39) u103 103)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z6813,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1735 u38 38),(R Z7745 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z5700 u48 48) u62 62)⟩,⟨⟨(R u20 Z1015 20),(R (R Z7069 u16 16) u80 80),(R u20 Z1015 20),(R u20 Z1015 20)⟩,(R (R Z1974 u104 104) u110 110),Z3635,Z6066⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6416,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1354,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1354,Z1354⟩,(R u49 Z2532 49),(R Z4556 u38 38)⟩,⟨⟨Z363,(R Z6614 u104 104),Z363,Z363⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z7633 u88 88),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z5449 u48 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6842,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z7778,Z1800,Z1800⟩,(R u120 Z3310 120),(R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103)⟩,⟨⟨Z1127,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1127,Z1127⟩,(R Z2187 u110 110),Z3769,Z6136⟩⟩,⟨⟨⟨Z180,(R Z6460 u88 88),Z180,Z180⟩,⟨Z1394,Z7490,Z1394,Z1394⟩,(R u49 Z2588 49),(R (R (R Z4644 u39 39) u62 62) u103 103)⟩,⟨⟨(R u76 Z488 76),(R (R Z6716 u16 16) u80 80),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7662 u88 88) u104 104),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2990,(R Z5537 u48 48)⟩,⟨⟨(R Z933 u84 84),(R Z6861 u104 104),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1828,(R (R Z7817 u64 64) u104 104),Z1828,Z1828⟩,Z3424,Z5974⟩,⟨⟨Z1169,(R (R Z7400 u16 16) u80 80),Z1169,Z1169⟩,(R u60 Z2250 60),Z3868,Z6258⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6326 u16 16) u80 80),Z35,Z35⟩,⟨Z1215,(R (R (R Z7427 u16 16) u80 80) u88 88),Z1215,Z1215⟩,(R (R u109 Z2328 109) u110 110),Z4318⟩,⟨⟨(R Z295 u78 78),Z6510,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u76 Z1445 76),Z7516,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u49 Z2682 49),(R (R (R Z4868 u38 38) u39 39) u103 103)⟩,⟨⟨(R u76 Z595 76),Z6793,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7721,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u60 Z3055 60),Z5657⟩,⟨⟨(R u20 Z999 20),Z6950,(R u20 Z999 20),(R u20 Z999 20)⟩,(R Z1865 u104 104),Z3589,Z6022⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6378,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1323,(R (R Z7451 u16 16) u80 80),Z1323,Z1323⟩,(R u113 Z2512 113),Z4426⟩,⟨⟨Z343,Z6564,Z343,Z343⟩,⟨(R u93 Z1492 93),Z7578,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2787,(R (R (R Z5285 u39 39) u42 42) u103 103)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6821 u88 88) u104 104),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1756,Z7749,Z1756,Z1756⟩,Z3202,(R (R (R Z5727 u39 39) u48 48) u103 103)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56),Z3645,Z6090⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6426,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,(R (R Z7468 u16 16) u80 80),Z1358,Z1358⟩,(R u113 Z2552 113),(R (R (R Z4590 u38 38) u39 39) u103 103)⟩,⟨⟨Z372,(R (R Z6626 u64 64) u104 104),Z372,Z372⟩,⟨(R u93 Z1530 93),(R (R Z7642 u64 64) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2895 49),(R (R (R Z5473 u38 38) u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6847 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,Z7785,Z1815,Z1815⟩,Z3333,(R (R (R Z5817 u39 39) u42 42) u103 103)⟩,⟨⟨Z1140,(R (R Z7305 u16 16) u80 80),Z1140,Z1140⟩,Z2199,Z3816,Z6144⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6470 u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1408,Z7495,Z1408,Z1408⟩,(R u113 Z2602 113),(R Z4686 u62 62)⟩,⟨⟨(R u76 Z500 76),Z6770,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1582 93),(R (R Z7677 u64 64) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2994 u124 124),(R (R Z5560 u39 39) u103 103)⟩,⟨⟨Z962,Z6865,Z962,Z962⟩,⟨Z1832,Z7821,Z1832,Z1832⟩,Z3455,(R Z5984 u88 88)⟩,⟨⟨Z1192,(R (R Z7404 u16 16) u80 80),Z1192,Z1192⟩,Z2273,Z3883,Z6278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u76 Z2286 76),Z4006⟩,⟨⟨Z244,(R Z6480 u88 88),Z244,Z244⟩,⟨Z1413,(R Z7501 u88 88),Z1413,Z1413⟩,(R u113 Z2613 113),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨(R Z536 u12 12),(R (R Z6782 u16 16) u80 80),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1606,(R Z7697 u104 104),Z1606,Z1606⟩,(R u63 (R u60 Z3005 60) 63),(R Z5593 u48 48)⟩,⟨⟨(R Z986 u84 84),Z6875,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1837,Z3506,Z5994⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6342 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1267 29),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨Z306,Z6524,Z306,Z306⟩,⟨(R u29 Z1473 29),Z7534,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z4878 u39 39) u48 48) u103 103)⟩,⟨⟨(R u76 Z606 76),(R Z6805 u64 64),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7738,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z3066 60),(R Z5674 u38 38)⟩,⟨⟨(R u20 Z1004 20),(R (R Z6974 u88 88) u104 104),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u109 Z1905 109),Z3615,Z6046⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6402 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1344,(R (R Z7456 u16 16) u80 80),Z1344,Z1344⟩,(R u113 Z2519 113),Z4515⟩,⟨⟨(R Z352 u103 103),Z6578,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1497 93),Z7586,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u120 Z2820 120),(R (R Z5305 u48 48) u62 62)⟩,⟨⟨Z767,Z6830,Z767,Z767⟩,⟨Z1763,(R Z7769 u104 104),Z1763,Z1763⟩,(R Z3209 u110 110),(R (R Z5745 u48 48) u62 62)⟩,⟨⟨Z1107,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1107,Z1107⟩,Z2133,Z3690,Z6114⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6436,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1376,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1376,Z1376⟩,(R u113 Z2557 113),(R (R Z4627 u39 39) u103 103)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z6654,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1554 29),(R (R Z7651 u64 64) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2942,(R (R (R Z5483 u39 39) u48 48) u103 103)⟩,⟨⟨(R u20 Z894 20),Z6854,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1821,(R (R Z7802 u64 64) u104 104),Z1821,Z1821⟩,Z3359,(R (R (R Z5845 u42 42) u48 48) u62 62)⟩,⟨⟨(R Z1147 u88 88),Z7343,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2236,Z3824,Z6164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6310 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1203,(R (R Z7418 u16 16) u80 80),Z1203,Z1203⟩,(R u109 Z2320 109),Z4202⟩,⟨⟨Z276,(R (R Z6490 u64 64) u88 88),Z276,Z276⟩,⟨(R u60 Z1420 60),(R Z7506 u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2617 113),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨(R u76 Z544 76),(R (R Z6786 u16 16) u80 80),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7706 u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z3045,(R (R Z5609 u39 39) u103 103)⟩,⟨⟨(R u20 Z992 20),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1852,Z3531,Z6004⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6350,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2490 49),Z4378⟩,⟨⟨(R Z323 u39 39),Z6536,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1485 93),Z7554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u120 Z2771 120),(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z6810 u104 104),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1712,(R Z7742 u104 104),Z1712,Z1712⟩,(R (R u60 Z3073 60) u64 64),(R Z5687 u42 42)⟩,⟨⟨(R u20 Z1008 20),(R Z7011 u104 104),(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1969,Z3620,(R Z6056 u88 88)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6410,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1349,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1349,Z1349⟩,(R u49 Z2528 49),(R Z4546 u62 62)⟩,⟨⟨Z357,(R Z6604 u104 104),Z357,Z357⟩,⟨(R u29 Z1502 29),Z7618,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u120 Z2871 120),(R (R Z5435 u39 39) u103 103)⟩,⟨⟨(R Z774 u80 80),Z6839,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1789,(R Z7774 u104 104),Z1789,Z1789⟩,(R u120 Z3304 120),(R (R (R Z5763 u39 39) u48 48) u103 103)⟩,⟨⟨Z1116,(R Z7240 u104 104),Z1116,Z1116⟩,(R Z2183 u110 110),Z3756,Z6128⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z6452 u88 88),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1385,(R (R Z7486 u16 16) u80 80),Z1385,Z1385⟩,(R u49 Z2579 49),(R (R (R Z4632 u39 39) u48 48) u103 103)⟩,⟨⟨Z455,Z6666,Z455,Z455⟩,⟨(R u29 Z1564 29),(R Z7655 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2978,(R (R Z5524 u39 39) u103 103)⟩,⟨⟨(R Z930 u84 84),(R Z6858 u104 104),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1825,(R Z7806 u104 104),Z1825,Z1825⟩,Z3385,Z5966⟩,⟨⟨Z1158,(R Z7362 u104 104),Z1158,Z1158⟩,Z2240,Z3861,Z6244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1209,(R (R (R Z7424 u16 16) u80 80) u88 88),Z1209,Z1209⟩,(R u109 Z2324 109),(R Z4246 u62 62)⟩,⟨⟨Z289,(R Z6502 u104 104),Z289,Z289⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z7511 u64 64) u88 88),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u60 (R u20 Z2648 20) 60),(R (R Z4851 u39 39) u103 103)⟩,⟨⟨Z555,(R (R Z6790 u16 16) u80 80),Z555,Z555⟩,⟨Z1645,Z7715,Z1645,Z1645⟩,(R Z3049 u124 124),(R (R (R Z5630 u39 39) u62 62) u103 103)⟩,⟨⟨(R u20 Z996 20),(R (R Z6944 u16 16) u80 80),(R u20 Z996 20),(R u20 Z996 20)⟩,Z1859,Z3572,Z6014⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1315,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1315,Z1315⟩,(R u113 Z2508 113),(R (R Z4392 u39 39) u103 103)⟩,⟨⟨Z332,Z6546,Z332,Z332⟩,⟨(R u93 Z1489 93),(R (R Z7570 u88 88) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u120 Z2776 120),(R Z5272 u48 48)⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z6818 u88 88),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1736 u42 42),(R Z7746 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5709 u39 39) u103 103)⟩,⟨⟨Z1042,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1042,Z1042⟩,(R Z1975 u110 110),Z3637,(R Z6070 u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6418 u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1355,Z1355⟩,(R u113 Z2549 113),(R (R Z4559 u39 39) u103 103)⟩,⟨⟨Z365,(R Z6620 u104 104),Z365,Z365⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7635 u88 88) u104 104),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z5457 u42 42)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6843,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),(R Z7781 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z3313 u124 124) u127 127),(R (R (R (R Z5794 u38 38) u39 39) u62 62) u103 103)⟩,⟨⟨Z1128,(R (R Z7298 u16 16) u80 80),Z1128,Z1128⟩,(R Z2188 u110 110),Z3774,(R Z6138 u104 104)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z6462 u88 88) u104 104),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1395,Z7491,Z1395,Z1395⟩,(R u49 Z2589 49),(R Z4651 u42 42)⟩,⟨⟨(R u76 Z489 76),(R Z6719 u88 88),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7667 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2991,(R (R Z5543 u39 39) u103 103)⟩,⟨⟨Z934,(R (R Z6862 u64 64) u104 104),Z934,Z934⟩,⟨Z1829,Z7818,Z1829,Z1829⟩,Z3427,Z5978⟩,⟨⟨Z1186,(R (R Z7401 u16 16) u80 80),Z1186,Z1186⟩,Z2269,Z3875,(R Z6262 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6328 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1218 20),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u109 Z2409 109),Z4322⟩,⟨⟨(R Z297 u78 78),Z6512,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u76 Z1451 76),Z7519,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2708 113),(R (R Z4869 u38 38) u42 42)⟩,⟨⟨(R u76 Z599 76),(R Z6794 u88 88),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7722 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u60 Z3056 60),(R Z5658 u48 48)⟩,⟨⟨(R u20 Z1000 20),Z6952,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R Z1866 u104 104),Z3591,Z6024⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1327,Z1327⟩,(R u113 Z2513 113),Z4446⟩,⟨⟨(R Z348 u103 103),(R Z6570 u104 104),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1493 93),Z7579,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u63 Z2802 63),(R (R (R Z5287 u39 39) u48 48) u103 103)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z6822 u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1759,Z7754,Z1759,Z1759⟩,(R Z3205 u110 110),(R (R (R Z5730 u39 39) u62 62) u103 103)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R (R Z2055 u39 39) u48 48) u56 56),Z3647,Z6106⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6428,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1359,(R (R Z7470 u16 16) u80 80),Z1359,Z1359⟩,(R u113 Z2553 113),(R (R (R Z4592 u38 38) u39 39) u103 103)⟩,⟨⟨Z380,Z6630,Z380,Z380⟩,⟨(R u93 Z1531 93),(R Z7643 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2921 113),(R (R Z5474 u38 38) u42 42)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6848 u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),(R Z7786 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3339,(R (R (R (R Z5818 u39 39) u42 42) u48 48) u103 103)⟩,⟨⟨(R Z1142 u88 88),Z7307,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2209,Z3817,Z6146⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6472 u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,Z7496,Z1409,Z1409⟩,(R u113 Z2603 113),(R (R Z4776 u39 39) u103 103)⟩,⟨⟨(R u76 Z501 76),(R Z6771 u104 104),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1590 93),Z7688,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2995 u124 124),(R (R (R Z5561 u39 39) u48 48) u103 103)⟩,⟨⟨Z979,(R Z6868 u64 64),Z979,Z979⟩,⟨Z1833,Z7830,Z1833,Z1833⟩,Z3460,Z5986⟩,⟨⟨Z1193,(R (R Z7405 u16 16) u80 80),Z1193,Z1193⟩,(R u76 Z2275 76),Z3885,Z6286⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16746 ok16746)
