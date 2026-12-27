import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s29887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 792726454291169416) (lf 9298059832039456702516) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101206729) (lf 9002758780282980319240) (lf 15101206729) (lf 15101206729)) (lf 134706483601589)) (node (node (lf 13490004103) (lf 16912449603) (lf 13490004103) (lf 13490004103)) (node (lf 97318457409704) (lf 9150593984532266614870) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728715) (lf 1153056753933271052) (lf 1728715) (lf 1728715)) (lf 1153058410315284712)) (node (node (lf 1220629) (lf 138546787516432) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 1044920335634071572) (lf 417835) (lf 417835)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733)) (lf 3260681)) (node (node (lf 1368227) (lf 9150485872852442087464) (lf 1368227) (lf 1368227)) (node (lf 126458200129670) (lf 17181311131) (lf 126458200129670) (lf 126458200129670)) (node (lf 7584194661) (lf 1099008063262589036) (lf 7584194661) (lf 7584194661)) (lf 3260741))) (node (node (node (lf 1089541) (lf 900809546275553310) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 136351656640566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 9076734907762302648328) (lf 117112149942421) (lf 117112149942421)) (lf 9298276040562678857908)) (node (node (lf 3020038157) (lf 783718697226534928) (lf 3020038157) (lf 3020038157)) (node (lf 3557072917) (lf 1130511267736879112) (lf 3557072917) (lf 3557072917)) (node (lf 8523603999) (lf 7231799298206673846292) (lf 8523603999) (lf 8523603999)) (lf 141304224719085)) (node (node (lf 30238650327047) (lf 100066161770526) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056347) (lf 1130537656955863062) (lf 2056347) (lf 2056347)) (node (lf 7449927719) (lf 8707800041680603316260) (lf 7449927719) (lf 7449927719)) (lf 3162391)) (node (node (lf 99517413499013) (lf 7822230229749414133804) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399305) (lf 1130533262801600592) (lf 14027399305) (lf 14027399305)) (node (lf 62129856929839) (lf 1153055658179723332) (lf 62129856929839) (lf 62129856929839)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 819750800632234030) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 117661971955796) (lf 130304812884109) (lf 130304812884109)) (node (lf 16577716439) (lf 8559955859918876213260) (lf 16577716439) (lf 16577716439)) (lf 140204444672215)) (node (node (lf 9961376916589078724614) (lf 1135001672419213328) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3691405351) (lf 96767426265100) (lf 3691405351) (lf 3691405351)) (node (lf 17248821469) (lf 8707800032884510294036) (lf 17248821469) (lf 17248821469)) (lf 115457101795695841518534718)) (node (node (lf 118209782210711) (lf 9371909846634584522782) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 1062939682415673380) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642281) (lf 140749300875302) (lf 66528037642281) (lf 66528037642281)) (lf 3178789)) (node (node (lf 96218610196615) (lf 1144008871808729132) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315480589) (lf 1108015258960576620) (lf 7315480589) (lf 7315480589)) (node (lf 62129722695761) (lf 1153051262549065832) (lf 62129722695761) (lf 62129722695761)) (lf 3342697))) (node (node (node (lf 10134610055) (lf 13422362691) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510375) (lf 16912449648) (lf 97318524510375) (lf 97318524510375)) (node (lf 1549304248285167688) (lf 1062946278478807052) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 9372063017957162926262)) (node (node (lf 1224988445433233416) (lf 14362001424) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161174) (lf 1130511268139532302) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990887) (lf 1044931880640380950) (lf 1990887) (lf 1990887)) (lf 141304157634784)) (node (node (lf 1302559) (lf 7379517376979811090472) (lf 1302559) (lf 1302559)) (node (lf 4899512325) (lf 1130538757541249062) (lf 4899512325) (lf 4899512325)) (node (lf 1117020816129425576) (lf 1044942877501489220) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457327)) (node (node (lf 7046766631) (lf 100067638165556) (lf 7046766631) (lf 7046766631)) (node (lf 16040681615) (lf 8707529810309797806088) (lf 16040681615) (lf 16040681615)) (lf 66528306159701) (lf 3277175)))) (node (node (node (node (lf 77978150488493595035746308) (lf 286736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957384) (lf 9150539922645040398388) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14430150867) (lf 1044931879700856840) (lf 14430150867) (lf 14430150867)) (lf 136905641205973)) (node (node (lf 900812293645844612) (lf 1135017065582231619) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 1130480481410842632) (lf 1466419) (lf 1466419)) (node (lf 1663131) (lf 7674584203072756809742) (lf 1663131) (lf 1663131)) (lf 140754200461544)) (node (node (lf 5704425477) (lf 92369580261406) (lf 5704425477) (lf 5704425477)) (node (lf 1548459) (lf 1130537656821645332) (lf 1548459) (lf 1548459)) (node (lf 16443613413) (lf 936845490522816548) (lf 16443613413) (lf 16443613413)) (lf 3211535)) (node (node (lf 29140078370853) (lf 9150539916047970631720) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 1044942876092203076) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501029) (lf 140753864360052) (lf 8389501029) (lf 8389501029)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 963870383332311094) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098999269653364932) (lf 9003074032256896827400) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69827109511255)) (node (node (lf 9463480452) (lf 900812289282998288) (lf 9463480452) (lf 9463480452)) (node (lf 93091568025196665124454420) (lf 1130531058946473992) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827031) (lf 8707601874500905631764) (lf 1827031) (lf 1827031)) (lf 141304224522429)) (node (node (lf 10256777044238822162438) (lf 109961766567966) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499765) (lf 747687708499165220) (lf 499765) (lf 499765)) (node (lf 1908967) (lf 1153035864822644772) (lf 1908967) (lf 1908967)) (lf 3326231)) (node (node (lf 8412490009117514285188) (lf 100067101294636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 1062977065811017832) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503521126143666995246) (lf 9076843033735778336848) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3473761))) (node (node (node (lf 13221798021) (lf 900815593925050414) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 138552693194836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510272597) (lf 1153003977374351372) (lf 6510272597) (lf 6510272597)) (lf 136905775308983)) (node (node (lf 96217938911371) (lf 954858784151683088) (lf 96217938911371) (lf 96217938911371)) (node (lf 7986405399) (lf 1130517865075179532) (lf 7986405399) (lf 7986405399)) (node (lf 876645) (lf 8707908119275567382548) (lf 876645) (lf 876645)) (lf 9445881521099733975230)) (node (node (lf 1237129) (lf 94569274638376) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 1130538757407031332) (lf 12819292335) (lf 12819292335)) (node (lf 108807751488355205487820840) (lf 1153029267886997542) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326245)) (node (node (lf 100617059360903) (lf 8264961095818015064110) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315431437) (lf 1130538762373087342) (lf 7315431437) (lf 7315431437)) (node (lf 1657386792662138960) (lf 9076870070726705397868) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3375473))) (node (node (node (lf 1237127) (lf 14362632278) (lf 1237127) (lf 1237127)) (node (lf 131403519221927) (lf 139654889193596) (lf 131403519221927) (lf 131403519221927)) (node (lf 1007711) (lf 7674728317161321299980) (lf 1007711) (lf 1007711)) (lf 8121147509)) (node (node (lf 1225023080250834952) (lf 16912449552) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3691421737) (lf 1130533258372415502) (lf 3691421737) (lf 3691421737)) (node (lf 1990819) (lf 1153029266813255702) (lf 1990819) (lf 1990819)) (lf 3227907)) (node (node (lf 1288081174635470870) (lf 9297978760649094119464) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 125908377182341) (lf 114361021718608) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020815994978472) (lf 1044949474571255888) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178809)) (node (node (lf 57727112224777) (lf 109963242962996) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978771065159822) (lf 1153003977105915912) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 66528305913909) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 109962102112272) (lf 1335429) (lf 1335429)) (node (lf 3020251147) (lf 9298167918430513791028) (lf 3020251147) (lf 3020251147)) (node (lf 14430134419) (lf 140749300629512) (lf 14430134419) (lf 14430134419)) (lf 139104664461493)) (node (node (lf 11476770955) (lf 138546787516483) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 1130485978969063432) (lf 12148170899) (lf 12148170899)) (node (lf 16980353237) (lf 140749300678670) (lf 16980353237) (lf 16980353237)) (lf 2072827)) (node (node (lf 14295408787) (lf 9297915704756752678942) (lf 14295408787) (lf 14295408787)) (node (lf 1564843) (lf 1130494776001740822) (lf 1564843) (lf 1564843)) (node (lf 16443547813) (lf 1098975077108449316) (lf 16443547813) (lf 16443547813)) (lf 3457297)) (node (node (lf 88255274378863047984037892) (lf 9150593959243499175976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 1130534361507938372) (lf 7047094345) (lf 7047094345)) (node (lf 138554371817700) (lf 9002947964452679057476) (lf 138554371817700) (lf 138554371817700)) (lf 3178841))) (node (node (node (lf 2483200005) (lf 92369916395560) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 1144014369366868022) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002017000365523092) (lf 1153055654153191432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826975031351)) (node (node (lf 11543879812) (lf 1144006672784883728) (lf 11543879812) (lf 11543879812)) (node (lf 134702322458773) (lf 1130537656016338952) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826975) (lf 936845489449074708) (lf 1826975) (lf 1826975)) (lf 9445872513900345131196)) (node (node (lf 14429642899) (lf 10604118046) (lf 14429642899) (lf 14429642899)) (node (lf 1024061) (lf 138000521789476) (lf 1024061) (lf 1024061)) (node (lf 16040911015) (lf 1153051257985663012) (lf 16040911015) (lf 16040911015)) (lf 3473693)) (node (node (lf 30239724216359) (lf 123156845821996) (lf 30239724216359) (lf 30239724216359)) (node (lf 876619) (lf 1130538761970434152) (lf 876619) (lf 876619)) (node (lf 17114718439) (lf 1153051260938453072) (lf 17114718439) (lf 17114718439)) (lf 3195235))) (node (node (node (lf 1543577607) (lf 1116991674574110772) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 136353804124246) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120885321) (lf 8707601870102859120652) (lf 8120885321) (lf 8120885321)) (lf 140204310323415)) (node (node (lf 10671480967) (lf 1116991671687872528) (lf 10671480967) (lf 10671480967)) (node (lf 100617327796375) (lf 1130533258238197772) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 792723704437309462) (lf 942183) (lf 942183)) (lf 141304359002337)) (node (node (lf 1269907) (lf 7379481348182792060968) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 1130511269750145062) (lf 17114325167) (lf 17114325167)) (node (lf 108807751488355205353373736) (lf 9076734924254977064998) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260711)) (node (node (lf 8486285992611741450374) (lf 123156980039726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712331) (lf 140754334695542) (lf 1712331) (lf 1712331)) (node (lf 16577896691) (lf 1153056760509939822) (lf 16577896691) (lf 16577896691)) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 15033172035) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384938639) (lf 1135017065582559304) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810643) (lf 9002947933666353479692) (lf 1810643) (lf 1810643)) (lf 8121131113)) (node (node (lf 10109185075051545919507) (lf 109958679560208) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1405189058061565992) (lf 1130485979774369812) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 7852597349) (lf 8707908120375079010326) (lf 7852597349) (lf 7852597349)) (lf 3326211)) (node (node (lf 8191210140077751713934) (lf 117659019165736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404100) (lf 129754184507500) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906726059) (lf 1107999869354557520) (lf 15906726059) (lf 15906726059)) (lf 3326265)) (node (node (lf 128104447402149) (lf 12080513076) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416017) (lf 8560027915313891016712) (lf 5436416017) (lf 5436416017)) (lf 112434676557187077582258228) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 136347495456784) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 116560447045686) (lf 15772000427) (lf 15772000427)) (node (lf 5704818709) (lf 1153029265873731592) (lf 5704818709) (lf 5704818709)) (lf 9298276040563618513076)) (node (node (lf 1155085) (lf 10603446288) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 1130494775062216712) (lf 16308920467) (lf 16308920467)) (node (lf 8523620447) (lf 1153035863346249742) (lf 8523620447) (lf 8523620447)) (lf 2072701)) (node (node (lf 954862087049461892) (lf 783713204097630238) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466523) (lf 1044920335768289302) (lf 1466523) (lf 1466523)) (node (lf 7449944167) (lf 8707745998485074772004) (lf 7449944167) (lf 7449944167)) (lf 3195157)) (node (node (lf 95119098552453) (lf 95669054717996) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027399365) (lf 140754334285892) (lf 14027399365) (lf 14027399365)) (node (lf 1135037413930598572) (lf 9003074065242245660740) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342681))) (node (node (node (lf 10000343173) (lf 783720904101576748) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 13422690376) (lf 130304812916909) (lf 130304812916909)) (node (lf 7986667543) (lf 1152999579327774732) (lf 7986667543) (lf 7986667543)) (lf 140204444672243)) (node (node (lf 17043571204103) (lf 11543085072) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098977826827436180) (lf 698139315498287116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 141302345490641) (lf 140749300727828) (lf 141302345490641) (lf 141302345490641)) (lf 2089087)) (node (node (lf 12282159239) (lf 9150485867354883948574) (lf 12282159239) (lf 12282159239)) (node (lf 138551150149804) (lf 936838890701586468) (lf 138551150149804) (lf 138551150149804)) (node (lf 1908841) (lf 1062946280223637542) (lf 1908841) (lf 1908841)) (lf 3408159)) (node (node (lf 88859811084653856798556166) (lf 139649520484396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772246155) (lf 1130534364192292972) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 1153056758496673872) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3178857))) (node (node (node (lf 2617434119) (lf 100063074869302) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 136354475212896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120967241) (lf 7674593209172499939340) (lf 8120967241) (lf 8120967241)) (lf 9372063017957968363734)) (node (node (lf 9346855575561) (lf 954863182198259728) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 140754333827084) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925349) (lf 792724803948953622) (lf 1925349) (lf 1925349)) (lf 141304291885304)) (node (node (lf 19059081228) (lf 7822230227550390878248) (lf 19059081228) (lf 19059081228)) (node (lf 614467) (lf 1062940781927301158) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 9076861025044543668262) (lf 136904835899561) (lf 136904835899561)) (lf 3375405)) (node (node (lf 2751782949) (lf 139649654702126) (lf 2751782949) (lf 2751782949)) (node (lf 1712271) (lf 1152998479547695112) (lf 1712271) (lf 1712271)) (lf 16577880243) (lf 3342709))) (node (node (node (lf 9740205152082650513412) (lf 16644333688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959783715651726) (lf 1117009263874408532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1827027) (lf 1153049057351761932) (lf 1827027) (lf 1827027)) (lf 141303956300021)) (node (node (lf 12013723795) (lf 1117009263874179088) (lf 12013723795) (lf 12013723795)) (node (lf 499763) (lf 96767426330644) (lf 499763) (lf 499763)) (node (lf 7315693605) (lf 1153052356557783062) (lf 7315693605) (lf 7315693605)) (lf 3383707)) (node (node (lf 319523) (lf 138549740404776) (lf 319523) (lf 319523)) (node (lf 1646727) (lf 134152231018612) (lf 1646727) (lf 1646727)) (node (lf 9224444023324234301610) (lf 1099005864239333480) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3350935)) (node (node (lf 97318121808009) (lf 7822320306140008218676) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750363153) (lf 7231871349203642138632) (lf 53331750363153) (lf 53331750363153)) (lf 136905641320661) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 1044931881915957412) (lf 9371846808334429126708) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15034097864) (lf 1153012773199069192) (lf 15034097864) (lf 15034097864)) (lf 139104933028069)) (node (node (lf 11342520453) (lf 17046986878) (lf 11342520453) (lf 11342520453)) (node (lf 11879694508) (lf 9372062999808240975958) (lf 11879694508) (lf 11879694508)) (node (lf 2056403) (lf 1153003977508569102) (lf 2056403) (lf 2056403)) (lf 140754200477940)) (node (node (lf 3556941843) (lf 139646433361936) (lf 3556941843) (lf 3556941843)) (node (lf 11585104751533025017898) (lf 1130531059751780372) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16443580645) (lf 8707610890496253411364) (lf 16443580645) (lf 16443580645)) (lf 3293449)) (node (node (lf 1400995) (lf 9298059825442386935848) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 17181311099) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 1108015262517346412) (lf 8389533805) (lf 8389533805)) (lf 3293509))) (node (node (node (lf 872488965) (lf 774711505823563816) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 1153035862943596552) (lf 134705007206597) (lf 134705007206597)) (lf 2023543)) (node (node (lf 106501) (lf 810740295393411088) (lf 106501) (lf 106501)) (node (lf 7852171301) (lf 936833943771676680) (lf 7852171301) (lf 7852171301)) (node (lf 15101321431) (lf 792723704303091732) (lf 15101321431) (lf 15101321431)) (lf 141304224719069)) (node (node (lf 47832447049751) (lf 7896026205547059920926) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 1130538756467507222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986798631) (lf 8781587017975575740452) (lf 7986798631) (lf 7986798631)) (lf 3211543)) (node (node (lf 125906229502117) (lf 810742498443296812) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012041) (lf 1130537660848177232) (lf 15638012041) (lf 15638012041)) (node (lf 69826572574823) (lf 1153056757691367492) (lf 69826572574823) (lf 69826572574823)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 819750794189783086) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 123159530176596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14967038103) (lf 1153002877862707212) (lf 14967038103) (lf 14967038103)) (lf 140204444672183)) (node (node (lf 9961448974183116652550) (lf 1144008871808172048) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691405335) (lf 96766419492876) (lf 3691405335) (lf 3691405335)) (node (lf 17248821457) (lf 9002947938064399990804) (lf 17248821457) (lf 17248821457)) (lf 141304358953199)) (node (node (lf 7896026205551422750854) (lf 1134993975838375966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 1130533259848810532) (lf 4228243487) (lf 4228243487)) (node (lf 62129453998121) (lf 7674728331454972461094) (lf 62129453998121) (lf 62129453998121)) (lf 3195173)) (node (node (lf 127005338443943) (lf 98967723868206) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315529797) (lf 1130538762238869612) (lf 7315529797) (lf 7315529797)) (node (lf 1657386792662171752) (lf 9076897090125446414440) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162479))) (node (node (node (lf 11208351879) (lf 14228414548) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510351) (lf 17046683760) (lf 97318524510351) (lf 97318524510351)) (node (lf 1549304248956272712) (lf 1071953477733564428) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 9372058511608756486326)) (node (node (lf 10035389073414974177288) (lf 15033171984) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1107986125593821334) (lf 1044920335231418382) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892515) (lf 1107982275423682582) (lf 1892515) (lf 1892515)) (lf 3162371)) (node (node (lf 34636696838159) (lf 7822239234749645635624) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115941660810297348) (lf 140754334040102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 1062957276011003972) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506479)) (node (node (lf 57727112241161) (lf 7896026217641687826484) (lf 57727112241161) (lf 57727112241161)) (node (lf 1958111) (lf 1153002877594271752) (lf 1958111) (lf 1958111)) (lf 68727329415253) (lf 3309943)))) (node (node (node (node (lf 1106053) (lf 1335312) (lf 1106053) (lf 1106053)) (node (lf 1044931881915941000) (lf 9298113875234985246772) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16309199059) (lf 1062946278210371592) (lf 16309199059) (lf 16309199059)) (lf 136905641205941)) (node (node (lf 1138699) (lf 1144024264971190339) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 1130481580922486792) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956932425629850) (lf 792724803412082702) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1024123)) (node (node (lf 5704687637) (lf 7379454321087469649950) (lf 5704687637) (lf 5704687637)) (node (lf 1548443) (lf 1130538756333289492) (lf 1548443) (lf 1548443)) (node (lf 15906676933) (lf 1044931881579905060) (lf 15906676933) (lf 15906676933)) (lf 3244303)) (node (node (lf 29140078338053) (lf 9298113868637915480104) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047028805) (lf 1130531062973005892) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 140753998577782) (lf 8389500973) (lf 8389500973)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 900812295390167080) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 9150593966940080570422) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 990909030104334484) (lf 9076861008551869251592) (lf 990909030104334484) (lf 990909030104334484)) (lf 69827109511223)) (node (node (lf 94567463469188) (lf 954855485616750608) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322573477) (lf 1062934733338279944) (lf 134702322573477) (lf 134702322573477)) (node (lf 17114587351) (lf 792724803814735892) (lf 17114587351) (lf 17114587351)) (lf 139104664527069)) (node (node (lf 10256777044239291965446) (lf 116558836432926) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 1130494776941264932) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 8707908128071660404772) (lf 15638257831) (lf 15638257831)) (lf 3375389)) (node (node (lf 8412526037914533249156) (lf 109962706092076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035209) (lf 1130533264412213352) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718443) (lf 1153049061915164752) (lf 17114718443) (lf 17114718443)) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 819754099167117364) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 139652204838996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167561) (lf 792723703766220812) (lf 5839167561) (lf 5839167561)) (lf 140204310421719)) (node (node (lf 10671480971) (lf 12080021520) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258023) (lf 1044920335097200652) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 1153049057888632852) (lf 942181) (lf 942181)) (lf 9445881521099197104318)) (node (node (lf 1220745) (lf 774711502401011752) (lf 1220745) (lf 1220745)) (node (lf 12819292319) (lf 140754334023716) (lf 12819292319) (lf 12819292319)) (node (lf 108807456308923179341512744) (lf 8560226090190170095654) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162407)) (node (node (lf 127005875364007) (lf 109962840309806) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061718728716) (lf 140754334629998) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1657386792527921232) (lf 9076897092324469669996) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3408241))) (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 9371900862525073948744) (lf 131403519221903) (lf 131403519221903)) (node (lf 680011) (lf 1153029266142167052) (lf 680011) (lf 680011)) (lf 8121147497)) (node (node (lf 1204243) (lf 17046683664) (lf 1204243) (lf 1204243)) (node (lf 8120623157) (lf 1130537656418992142) (lf 8120623157) (lf 8120623157)) (node (lf 1089999768121016482) (lf 8560226081394077073430) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3260675)) (node (node (lf 1288081174635470862) (lf 9371765736944066543656) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125358554284229) (lf 138002669371472) (lf 125358554284229) (lf 125358554284229)) (node (lf 7449976939) (lf 1062963873080770640) (lf 7449976939) (lf 7449976939)) (lf 3211577)) (node (node (lf 7046766601) (lf 116560312827956) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (lf 68727329169461) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 109955995164688) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 1135006070466281524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089988771796639890) (lf 7674728314962298044424) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104664330421)) (node (node (lf 13624254603) (lf 1144050653250650179) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 738675560167014408) (lf 16308936883) (lf 16308936883)) (node (lf 138553499295956) (lf 1153029266276384782) (lf 138553499295956) (lf 138553499295956)) (lf 2089211)) (node (node (lf 12147925125) (lf 94568603549726) (lf 12147925125) (lf 12147925125)) (node (lf 1564827) (lf 96767426347030) (lf 1564827) (lf 1564827)) (node (lf 15369543845) (lf 1107982276363206692) (lf 15369543845) (lf 15369543845)) (lf 3490065)) (node (node (lf 88255274414891845003001860) (lf 1134999473396514856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416009) (lf 1130537660042870852) (lf 5436416009) (lf 5436416009)) (node (lf 1135037413930598572) (lf 9076734940747651481668) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211609))) (node (node (node (lf 4630683653) (lf 92366493474856) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 116561655005256) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653250196) (lf 1153056753664835592) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 113039213253971786519593014)) (node (node (lf 1171471) (lf 783720896249823248) (lf 1171471) (lf 1171471)) (node (lf 846776247694688404) (lf 1130538755527983112) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17114587295) (lf 1044931880506163220) (lf 17114587295) (lf 17114587295)) (lf 9445872513900345000124)) (node (node (lf 10671546503) (lf 136350046027806) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 882795697320525860) (lf 12685058221) (lf 12685058221)) (node (lf 2023655) (lf 882802295128490022) (lf 2023655) (lf 2023655)) (lf 3490077)) (node (node (lf 56628540153895) (lf 11543642156) (lf 56628540153895) (lf 56628540153895)) (node (lf 614411) (lf 140753058881640) (lf 614411) (lf 614411)) (node (lf 140203773452463) (lf 1153052360450097232) (lf 140203773452463) (lf 140203773452463)) (lf 3228003))) (node (node (node (lf 2617319431) (lf 1116991671687995444) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 138552827412566) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510256201) (lf 1153011673955860492) (lf 6510256201) (lf 6510256201)) (lf 140204310323383)) (node (node (lf 11745222791) (lf 1135006070465789968) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 1130537656284774412) (lf 135801968418983) (lf 135801968418983)) (node (lf 843843) (lf 7231862349700968775702) (lf 843843) (lf 843843)) (lf 141304358969569)) (node (node (lf 1269899) (lf 6715425583125804515368) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 1130517866820010022) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915977) (lf 1153035864956862502) (lf 136904835915977) (lf 136904835915977)) (lf 3309863)) (node (node (lf 8486322021408760414342) (lf 11677859886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027415695) (lf 792710509358055432) (lf 14027415695) (lf 14027415695)) (node (lf 16443662547) (lf 1153056760912593012) (lf 16443662547) (lf 16443662547)) (lf 3391859))) (node (node (node (lf 9740061023700435124228) (lf 917539) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7010555477762724118670) (lf 9298276015816687157320) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1810635) (lf 9076734909961325903884) (lf 1810635) (lf 1810635)) (lf 8121131113)) (node (node (lf 10134659219) (lf 1117002666804314128) (lf 10134659219) (lf 10134659219)) (node (lf 171531867439144) (lf 738675560972320788) (lf 171531867439144) (lf 171531867439144)) (node (lf 7047258181) (lf 1153049058022850582) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 1843359) (lf 123156577386536) (lf 1843359) (lf 1843359)) (node (lf 125358554259588) (lf 138004548419692) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040943819) (lf 140751448440912) (lf 16040943819) (lf 16040943819)) (lf 3359035)) (node (node (lf 97318121824393) (lf 136351522422836) (lf 97318121824393) (lf 97318121824393)) (node (lf 7584096337) (lf 8707601867903835865096) (lf 7584096337) (lf 7584096337)) (lf 112434528969722038816768052) (lf 3473789)))) (node (node (node (node (lf 1335435) (lf 138546787147792) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 117659958689846) (lf 11745452171) (lf 11745452171)) (node (lf 7852433429) (lf 8560226073697495678984) (lf 7852433429) (lf 7852433429)) (lf 9298276040563618382004)) (node (node (lf 1140957195) (lf 900806791724777488) (lf 1140957195) (lf 1140957195)) (node (lf 8929043885775664726162) (lf 96767426232328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510338079) (lf 8707908115977032499214) (lf 6510338079) (lf 6510338079)) (lf 14020088513050675347516)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 1130531059885998102) (lf 2056371) (lf 2056371)) (node (lf 7986815079) (lf 8781532974780047196196) (lf 7986815079) (lf 7986815079)) (lf 3277077)) (node (node (lf 125905692598437) (lf 7822203208151649861676) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 1044949473161969744) (lf 15638012101) (lf 15638012101)) (node (lf 138554371768492) (lf 9076861041537218084932) (lf 138554371768492) (lf 138554371768492)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 810742501865848876) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 136352864600136) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426781003799) (lf 792714907673067532) (lf 65426781003799) (lf 65426781003799)) (lf 136905775538391)) (node (node (lf 25839664226311) (lf 900814488306286608) (lf 25839664226311) (lf 25839664226311)) (node (lf 9002857884217955877012) (lf 1130484879725854732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17248821471) (lf 7674728321559367811092) (lf 17248821471) (lf 17248821471)) (lf 14093884496544902529086)) (node (node (lf 14429905047) (lf 954849989938020382) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 1130517866685792292) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 1071953479478394918) (lf 66528037642343) (lf 66528037642343)) (lf 3473695)) (node (node (lf 88859811120682653817520134) (lf 7822320301741961707564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315529803) (lf 1099008061853302892) (lf 7315529803) (lf 7315529803)) (node (lf 62129856946281) (lf 8781713156148537688168) (lf 62129856946281) (lf 62129856946281)) (lf 3211625))) (node (node (node (lf 9597689991) (lf 1116992771199623222) (lf 9597689991) (lf 9597689991)) (node (lf 11142328842320922066958) (lf 138553498501216) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12691900407449786155080) (lf 882802293383659532) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 9372063017957968363702)) (node (node (lf 44531361898509) (lf 1116992771199516688) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 1130493675953225742) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990885) (lf 7231871356900223533078) (lf 1990885) (lf 1990885)) (lf 1157564759124410592)) (node (node (lf 19059408916) (lf 9150395800859894513704) (lf 19059408916) (lf 19059408916)) (node (lf 680003) (lf 1130533259983028262) (lf 680003) (lf 680003)) (node (lf 128108474212521) (lf 1153051258119880742) (lf 128108474212521) (lf 128108474212521)) (lf 3457325)) (node (node (lf 22542605918217) (lf 9150539919346505515054) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730767) (lf 792711608869699592) (lf 16040730767) (lf 16040730767)) (lf 16309182643) (lf 3162487))) (node (node (node (lf 9740205152083120300038) (lf 16643981379) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8781505959783715618958) (lf 1135023662652325972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827019) (lf 9076861010750892507148) (lf 1827019) (lf 1827019)) (lf 136905775554793)) (node (node (lf 14161207443) (lf 1135023662652096528) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 96766956363796) (lf 499755) (lf 499755)) (node (lf 7852564549) (lf 792724804888477732) (lf 7852564549) (lf 7852564549)) (lf 3178761)) (node (node (lf 352291) (lf 139649252048936) (lf 352291) (lf 352291)) (node (lf 14430052487) (lf 138005085290612) (lf 14430052487) (lf 14430052487)) (node (lf 1941613) (lf 1108013063494090856) (lf 1941613) (lf 1941613)) (lf 3547567)) (node (node (lf 128104984289445) (lf 8265042163909842763828) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843385361) (lf 7674593206973476683784) (lf 62127843385361) (lf 62127843385361)) (lf 136905641320629) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 8560081976655523119240) (lf 8265096207105371308084) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728595) (lf 882802293115224072) (lf 1728595) (lf 1728595)) (lf 139104933028053)) (node (node (lf 13490004101) (lf 17046683715) (lf 13490004101) (lf 13490004101)) (node (lf 11879694504) (lf 1135043453861691504) (lf 11879694504) (lf 11879694504)) (node (lf 1728667) (lf 792723703900438542) (lf 1728667) (lf 1728667)) (lf 136905708437736)) (node (node (lf 5704425491) (lf 1135043453861691408) (lf 5704425491) (lf 5704425491)) (node (lf 1564861) (lf 1062934734143586324) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 1153012775078117412) (lf 15638241477) (lf 15638241477)) (lf 3326217)) (node (node (lf 1466531) (lf 9371846801737359360040) (lf 1466531) (lf 1466531)) (node (lf 5436416069) (lf 17181925552) (lf 5436416069) (lf 5436416069)) (node (lf 68727060930605) (lf 140753327489132) (lf 68727060930605) (lf 68727060930605)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 810740302842593320) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 139650191573046) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330671253) (lf 8707908112678497615880) (lf 121510330671253) (lf 121510330671253)) (lf 69827109511283)) (node (node (lf 368653) (lf 819747494782369808) (lf 368653) (lf 368653)) (node (lf 7852171285) (lf 1130517864806744072) (lf 7852171285) (lf 7852171285)) (node (lf 1843423) (lf 7231862348601457147924) (lf 1843423) (lf 1843423)) (lf 141304224653533)) (node (node (lf 10256777031044682629126) (lf 819742001116659742) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548349) (lf 140747891458070) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 9002947946860493013028) (lf 16040927463) (lf 16040927463)) (lf 3277079)) (node (node (lf 6641602578041397330052) (lf 9297969755648862617644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035269) (lf 140751448268880) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856897071) (lf 8707908152260916215888) (lf 62129856897071) (lf 62129856897071)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 11678277678) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 14227996756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16577650839) (lf 7231799293808627335180) (lf 16577650839) (lf 16577650839)) (lf 136905775440087)) (node (node (lf 9961448981879765196806) (lf 11677319184) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3691307031) (lf 138000521592844) (lf 3691307031) (lf 3691307031)) (node (lf 1153045214564942032) (lf 9076734914359372414996) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304358953151)) (node (node (lf 1237141) (lf 1144001175227334686) (lf 1237141) (lf 1237141)) (node (lf 8523341871) (lf 1130534359360454692) (lf 8523341871) (lf 8523341871)) (node (lf 66527500509225) (lf 8560172046994641551398) (lf 66527500509225) (lf 66527500509225)) (lf 3260709)) (node (node (lf 100616656707719) (lf 100067235512366) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436383245) (lf 140754334613612) (lf 5436383245) (lf 5436383245)) (node (lf 13577312605488510992464) (lf 1153055660595642472) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3244399))) (node (node (node (lf 1171591) (lf 14227767363) (lf 1171591) (lf 1171591)) (node (lf 105015240155303) (lf 138555109113976) (lf 105015240155303) (lf 105015240155303)) (node (lf 1549304248956256328) (lf 1098975075497836556) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 2039929)) (node (node (lf 1225023080250851340) (lf 917520) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107989974220062870) (lf 1130531059349127182) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990891) (lf 140749300744214) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 52228882882575) (lf 819747498674798632) (lf 52228882882575) (lf 52228882882575)) (node (lf 125908377215173) (lf 107763951951940) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150634525732254580904) (lf 1098986073030033476) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424565)) (node (node (lf 2751766537) (lf 8264961099116549947444) (lf 2751766537) (lf 2751766537)) (node (lf 1826959) (lf 7674521149379438624776) (lf 1826959) (lf 1826959)) (lf 68727597867093) (lf 3342711)))) (node (node (node (node (lf 1138821) (lf 548880) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8265105214304626065460) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1071953477465128968) (lf 14295916691) (lf 14295916691)) (lf 136905641074869)) (node (node (lf 1006739467) (lf 117655261069379) (lf 1006739467) (lf 1006739467)) (node (lf 3557187603) (lf 698139315229851656) (lf 3557187603) (lf 3557187603)) (node (lf 15101305045) (lf 936845489046421518) (lf 15101305045) (lf 15101305045)) (lf 1040507)) (node (node (lf 10182981059645083369476) (lf 756691606333358110) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056381) (lf 140754333892628) (lf 2056381) (lf 2056381)) (node (lf 15906676901) (lf 1062946280089419812) (lf 15906676901) (lf 15906676901)) (lf 3375377)) (node (node (lf 88253503491431971867082756) (lf 963862686750916648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899512329) (lf 1062957274601717828) (lf 4899512329) (lf 4899512329)) (node (lf 139104127639725) (lf 8560226106682844512324) (lf 139104127639725) (lf 139104127639725)) (lf 3539277))) (node (node (node (lf 2483134469) (lf 954855490918711336) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 9371954895824997842998) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1098999269653364884) (lf 1153051256106614792) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66528440148023)) (node (node (lf 11543879818) (lf 1116985074618007568) (lf 11543879818) (lf 11543879818)) (node (lf 134702322573461) (lf 1130533257969762312) (lf 134702322573461) (lf 134702322573461)) (node (lf 14967038111) (lf 7231871355800711905300) (lf 14967038111) (lf 14967038111)) (lf 139104664527037)) (node (node (lf 10671546515) (lf 117658348077086) (lf 10671546515) (lf 10671546515)) (node (lf 499757) (lf 96768030367780) (lf 499757) (lf 499757)) (node (lf 16577847527) (lf 1153049058962374692) (lf 16577847527) (lf 16577847527)) (lf 3391773)) (node (node (lf 8412526040113556504708) (lf 116559775957036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 1130534363923857512) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773485231) (lf 9003074071839315427408) (lf 140203773485231) (lf 140203773485231)) (lf 3514795))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 123159664394326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120885333) (lf 7231862344203410636812) (lf 8120885333) (lf 8120885333)) (lf 140204310421687)) (node (node (lf 11745222795) (lf 900818886352863248) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 1130531059214909452) (lf 65424633159703) (lf 65424633159703)) (node (lf 827459) (lf 9076861015148939018260) (lf 827459) (lf 827459)) (lf 9408965512754617893054)) (node (node (lf 10067542152) (lf 9297933724652820332584) (lf 10067542152) (lf 10067542152)) (node (lf 17114325175) (lf 96768164585510) (lf 17114325175) (lf 17114325175)) (node (lf 108807751456828358694338600) (lf 8707800042780114944038) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211559)) (node (node (lf 6715398561535624495238) (lf 116559910174766) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1495254455284219916) (lf 1130538762775740532) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 7986913395) (lf 1153055660864077932) (lf 7986913395) (lf 7986913395)) (lf 3457393))) (node (node (node (lf 1122313) (lf 15033172003) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 9150548940839411433544) (lf 96218744414351) (lf 96218744414351)) (node (lf 1558312547588390986) (lf 8560226075896518934540) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 8121147497)) (node (node (lf 1543675923) (lf 954873077803057168) (lf 1543675923) (lf 1543675923)) (node (lf 8120623145) (lf 1130538755930636302) (lf 8120623145) (lf 8120623145)) (node (lf 1876069) (lf 9076734915458884042774) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 10671546511) (lf 109962437656616) (lf 10671546511) (lf 10671546511)) (node (lf 116561655931012) (lf 127555161251944) (lf 116561655931012) (lf 116561655931012)) (node (lf 16040960235) (lf 1071971072335528016) (lf 16040960235) (lf 16040960235)) (lf 3277113)) (node (node (lf 97318121824421) (lf 117659824472116) (lf 97318121824421) (lf 97318121824421)) (node (lf 6510223433) (lf 792723703497785352) (lf 6510223433) (lf 6510223433)) (lf 112434676557187077582389332) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 117653516083216) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1144013269855240244) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 8560172030501967134728) (lf 1744981) (lf 1744981)) (lf 134705544077493)) (node (node (lf 11476787339) (lf 756691601501437968) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 1130493675550572552) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 8560226076996030562318) (lf 1826911) (lf 1826911)) (lf 2056435)) (node (node (lf 14295408773) (lf 6715398556030482104350) (lf 14295408773) (lf 14295408773)) (node (lf 2056383) (lf 138000521674774) (lf 2056383) (lf 2056383)) (node (lf 9003074085041038983332) (lf 140749300858916) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522833)) (node (node (lf 88255274414894044026257412) (lf 9298275998224501112872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 1130538759554515012) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833233580) (lf 1153035866970128452) (lf 130307833233580) (lf 130307833233580)) (lf 3277145))) (node (node (node (lf 4630814725) (lf 1116985074618007587) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 117661166649416) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 792711609138135052) (lf 1761367) (lf 1761367)) (lf 113039213253971786519461942)) (node (node (lf 17043571204107) (lf 810742494416699408) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098981675319574692) (lf 140747891343368) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843297) (lf 1062946279015677972) (lf 1843297) (lf 1843297)) (lf 9445872513899808129212)) (node (node (lf 12282224791) (lf 138549069316126) (lf 12282224791) (lf 12282224791)) (node (lf 16980091061) (lf 1130511269615927332) (lf 16980091061) (lf 16980091061)) (node (lf 16577781927) (lf 936845490657034278) (lf 16577781927) (lf 16577781927)) (lf 3522845)) (node (node (lf 88858040197222780681601030) (lf 136350985551916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1925323) (lf 140754334580840) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 9076897076931306881104) (lf 16040911023) (lf 16040911023)) (lf 3309923))) (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 139652339056726) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120967253) (lf 792724803277864972) (lf 8120967253) (lf 8120967253)) (lf 140204310192311)) (node (node (lf 11745353871) (lf 1144013269854748688) (lf 11745353871) (lf 11745353871)) (node (lf 135801968418967) (lf 1130538755796418572) (lf 135801968418967) (lf 135801968418967)) (node (lf 106994141370981130044981282) (lf 7674584207470803320854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224751841)) (node (node (lf 4093812749) (lf 98967321215016) (lf 4093812749) (lf 4093812749)) (node (lf 1144019320927797406) (lf 1044926383417786406) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 136904835915945) (lf 8707908129171172032550) (lf 136904835915945) (lf 136904835915945)) (lf 3326247)) (node (node (lf 8486322024707295297670) (lf 136351119769646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1827025) (lf 8707493781512778776584) (lf 1827025) (lf 1827025)) (lf 16443662515) (lf 3195253))) (node (node (node (lf 9740205138888510980100) (lf 1335408) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651750) (lf 9372062992111659581512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2056413) (lf 1153035863212032012) (lf 2056413) (lf 2056413)) (lf 991349)) (node (node (lf 12013707411) (lf 1144024264971190288) (lf 12013707411) (lf 12013707411)) (node (lf 171531867422760) (lf 1130493676355878932) (lf 171531867422760) (lf 171531867422760)) (node (lf 7047258149) (lf 9076861016248450646038) (lf 7047258149) (lf 7047258149)) (lf 3482023)) (node (node (lf 1835166) (lf 11275206696) (lf 1835166) (lf 1835166)) (node (lf 1761481) (lf 130853696135278) (lf 1761481) (lf 1761481)) (node (lf 16040943787) (lf 1062977067220303976) (lf 16040943787) (lf 16040943787)) (lf 3473723)) (node (node (lf 128104984289447) (lf 138550545711156) (lf 128104984289447) (lf 128104984289447)) (node (lf 6510223377) (lf 1153011673687425032) (lf 6510223377) (lf 6510223377)) (lf 112434676557187076642734132) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 123157516910646) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 8707800026287440527368) (lf 64327135043605) (lf 64327135043605)) (lf 9150688575524852891828)) (node (node (lf 3020038157) (lf 86868935032848) (lf 3020038157) (lf 3020038157)) (node (lf 1482805) (lf 138000521560072) (lf 1482805) (lf 1482805)) (node (lf 8523604055) (lf 9076861011850404134926) (lf 8523604055) (lf 8523604055)) (lf 1711436586065756220)) (node (node (lf 30238650327059) (lf 7379508364282998194206) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 1062934734277804054) (lf 1400987) (lf 1400987)) (node (lf 7047274535) (lf 1153029267752779812) (lf 7047274535) (lf 7047274535)) (lf 3293461)) (node (node (lf 99517145063557) (lf 98967589650476) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490495625) (lf 1130531063778312272) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1153051260133146692) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 11544059948) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 138551887888456) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577650899) (lf 7231790286609372577804) (lf 16577650899) (lf 16577650899)) (lf 136905775538359)) (node (node (lf 25840603766799) (lf 94565516541968) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675319459988) (lf 738675560435449868) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 141302345474257) (lf 1153029266679037972) (lf 141302345474257) (lf 141302345474257)) (lf 14093884496544902398014)) (node (node (lf 100615985488019) (lf 963857189192777758) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 1044925283906158628) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642341) (lf 1098975077242667046) (lf 66528037642341) (lf 66528037642341)) (lf 3490079)) (node (node (lf 88859811120685952352403462) (lf 9150485875051465343020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436432397) (lf 1130537662727225452) (lf 5436432397) (lf 5436432397)) (node (lf 62129856946257) (lf 9003074085033454960744) (lf 62129856946257) (lf 62129856946257)) (lf 3260777))) (node (node (node (lf 11208302727) (lf 13422362659) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 139653010145376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549291054145634376) (lf 936845488912203788) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 9372063017957968232630)) (node (node (lf 44531361898505) (lf 13422362640) (lf 44531361898505) (lf 44531361898505)) (node (lf 855784546461073558) (lf 1130494775464869902) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876131) (lf 7674593214670058078230) (lf 1876131) (lf 1876131)) (lf 141304291885280)) (node (node (lf 19059408908) (lf 9297969753449839362088) (lf 19059408908) (lf 19059408908)) (node (lf 1613893) (lf 1130534359494672422) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 1153055656166457382) (lf 136904835670185) (lf 136904835670185)) (lf 3506477)) (node (node (lf 57727112241189) (lf 9371954891426951331886) (lf 57727112241189) (lf 57727112241189)) (node (lf 1958091) (lf 9076437670186895654920) (lf 1958091) (lf 1958091)) (lf 9224480056519836713138) (lf 3211639))) (node (node (node (lf 9740205152083120300036) (lf 16912449571) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8781505959233624260750) (lf 9298276022413756923988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056415) (lf 1153051256375050252) (lf 2056415) (lf 2056415)) (lf 141303956300009)) (node (node (lf 14161436819) (lf 1144030862041055248) (lf 14161436819) (lf 14161436819)) (node (lf 1007677) (lf 138000521658388) (lf 1007677) (lf 1007677)) (node (lf 7852564517) (lf 7231871364596804927524) (lf 7852564517) (lf 7852564517)) (lf 3211529)) (node (node (lf 417827) (lf 7822320299542938452008) (lf 417827) (lf 417827)) (node (lf 1892567) (lf 135251742646390) (lf 1892567) (lf 1892567)) (node (lf 7584194667) (lf 140753059053672) (lf 7584194667) (lf 7584194667)) (lf 3178821)) (node (node (lf 128104447385737) (lf 900818889037381684) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 8560036922513145774088) (lf 62128917192721) (lf 62128917192721)) (lf 139104664576213) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 95668450738192) (lf 155655) (lf 155655)) (node (lf 1044928033423917192) (lf 954862084565925940) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7718215763) (lf 936845488643768328) (lf 7718215763) (lf 7718215763)) (lf 139104933028021)) (node (node (lf 13490266249) (lf 1117002666804314179) (lf 13490266249) (lf 13490266249)) (node (lf 11879678120) (lf 129752774959212) (lf 11879678120) (lf 11879678120)) (node (lf 2056395) (lf 7231862345302922264590) (lf 2056395) (lf 2056395)) (lf 140754200477928)) (node (node (lf 3556941829) (lf 1144052852273938448) (lf 3556941829) (lf 3556941829)) (node (lf 1548467) (lf 1130533258775068692) (lf 1548467) (lf 1548467)) (node (lf 15638241445) (lf 882802294994272292) (lf 15638241445) (lf 15638241445)) (lf 3162383)) (node (node (lf 1351717) (lf 954855487496159272) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1130517868833275972) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194605) (lf 140753461706862) (lf 7584194605) (lf 7584194605)) (lf 3375437))) (node (node (node (lf 2483101701) (lf 819747502097350696) (lf 2483101701) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 9150485880549023481910) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 134704470204565) (lf 1153049057083326472) (lf 134704470204565) (lf 134704470204565)) (lf 66528440377399)) (node (node (lf 94567463469188) (lf 11274616848) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987297813) (lf 1044920334828765192) (lf 64324987297813) (lf 64324987297813)) (node (lf 17114603743) (lf 7674584206371291693076) (lf 17114603743) (lf 17114603743)) (lf 141304224653501)) (node (node (lf 10256777044239291965458) (lf 9371765731446508404766) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094074925) (lf 140754333909014) (lf 4094074925) (lf 4094074925)) (node (lf 16577798375) (lf 9076734923155465437220) (lf 16577798375) (lf 16577798375)) (lf 3293463)) (node (node (lf 8412526040113757855906) (lf 9371756731943835041836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455598217) (lf 140754334384208) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574767) (lf 9003056057440805912656) (lf 69826572574767) (lf 69826572574767)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 11677491246) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 136353669906516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108007568553951382) (lf 7674521151578461880332) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905775440055)) (node (node (lf 9961448981879698046982) (lf 900815587817930768) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7986405415) (lf 1130511268005314572) (lf 7986405415) (lf 7986405415)) (node (lf 843877) (lf 1153035863748902932) (lf 843877) (lf 843877)) (lf 9445881521099734106334)) (node (node (lf 10134659209) (lf 6641602578033813061672) (lf 10134659209) (lf 10134659209)) (node (lf 8523341855) (lf 1130537657895387172) (lf 8523341855) (lf 8523341855)) (node (lf 108807751488355205487820872) (lf 9002893904764476096550) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309861)) (node (node (lf 127005875314855) (lf 7896026214343152943150) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315529741) (lf 1130537662861443182) (lf 7315529741) (lf 7315529741)) (node (lf 1657386792662171728) (lf 1153056760107286632) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (node (lf 97318524477583) (lf 139654620758136) (lf 97318524477583) (lf 97318524477583)) (node (lf 778315) (lf 140749300662284) (lf 778315) (lf 778315)) (lf 8121147509)) (node (node (lf 1225023080250851336) (lf 16643981328) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653868811560468630) (lf 1062934733740933134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 7674728322658879438870) (lf 1925283) (lf 1925283)) (lf 3219847)) (node (node (lf 1288063580368977934) (lf 9150404808059149271080) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 117111478853765) (lf 138001864065092) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117020816129196200) (lf 140750643134532) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3424567)) (node (node (lf 7046766629) (lf 9150404814656219037748) (lf 7046766629) (lf 7046766629)) (node (lf 1958031) (lf 8707538817509052563464) (lf 1958031) (lf 1958031)) (lf 68727597867061) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 109955994902544) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 1008905280094470196) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 1098975075229401096) (lf 16309215443) (lf 16309215443)) (lf 139104664461525)) (node (node (lf 9597722763) (lf 1144031961552699459) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 1130484879457419272) (lf 12282405043) (lf 12282405043)) (node (lf 16980386013) (lf 1044931880103510030) (lf 16980386013) (lf 16980386013)) (lf 1007731)) (node (node (lf 12147925139) (lf 9150341752166807830558) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 1130493676490096662) (lf 1564851) (lf 1564851)) (node (lf 16443547845) (lf 1071953479344177188) (lf 16443547845) (lf 16443547845)) (lf 3408145)) (node (node (lf 88255274414894044227608610) (lf 9150548923247225389096) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259970569) (lf 1130533261996294212) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 8707800059272789360708) (lf 139104127590573) (lf 139104127590573)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 92366493253667) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 1116992771199991862) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098995421161226388) (lf 1153052355618258952) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69826975260759)) (node (node (lf 94567463469188) (lf 1134999473395925008) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702859460773) (lf 1130534357481406472) (lf 134702859460773) (lf 134702859460773)) (node (lf 2089183) (lf 882802293920530452) (lf 2089183) (lf 2089183)) (lf 9445872513900345131228)) (node (node (lf 12282159251) (lf 123155906297886) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 96768030105636) (lf 8389107757) (lf 8389107757)) (node (lf 1958119) (lf 9076861023945032040484) (lf 1958119) (lf 1958119)) (lf 3440925)) (node (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1130537662458789992) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 9076861048134287851600) (lf 16040943791) (lf 16040943791)) (lf 3539297))) (node (node (node (lf 1006706695) (lf 900818892459933748) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 14362214486) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 7674584201973245181964) (lf 8120967255) (lf 8120967255)) (lf 135805995245751)) (node (node (lf 96217938911367) (lf 954862082686615568) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730988573316399126) (lf 1062934733606715404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 827427) (lf 1153055654958497812) (lf 827427) (lf 827427)) (lf 141304359002361)) (node (node (lf 1302683) (lf 6715398561528040243240) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 138000521805862) (lf 12819226783) (lf 12819226783)) (node (lf 108807751488355205487591464) (lf 9002947947960004640806) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227943)) (node (node (lf 8486322024707362447522) (lf 117659421818926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1495254455284170764) (lf 140754334679156) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 111830139851395719213236274) (lf 1153056760375722092) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3482023))) (node (node (node (lf 22541129293829) (lf 15033720928) (lf 22541129293829) (lf 22541129293829)) (node (lf 105015105872015) (lf 1117002666804641864) (lf 105015105872015) (lf 105015105872015)) (node (lf 1827037) (lf 8707800028486463782924) (lf 1827037) (lf 1827037)) (lf 991351)) (node (node (lf 5570207763) (lf 963880277192015888) (lf 5570207763) (lf 5570207763)) (node (lf 8120606761) (lf 140754333843470) (lf 8120606761) (lf 8120606761)) (node (lf 7315726437) (lf 1153035863883120662) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 14966579351) (lf 116559507521576) (lf 14966579351) (lf 14966579351)) (node (lf 125357748953220) (lf 138004279984232) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906726091) (lf 1098992670099800144) (lf 15906726091) (lf 15906726091)) (lf 3309881)) (node (node (lf 92919941079177) (lf 123157382692916) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965257) (lf 7674584199774221926408) (lf 7583965257) (lf 7583965257)) (lf 112434676557187077582389300) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 7516741648) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 109963377180726) (lf 11611234443) (lf 11611234443)) (node (lf 7852433477) (lf 8707745983091911983112) (lf 7852433477) (lf 7852433477)) (lf 9298276040563618513108)) (node (node (lf 7453250302387237781643) (lf 783713199668314128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 747682759421771784) (lf 16308953267) (lf 16308953267)) (node (lf 6510338135) (lf 9076734911060837531662) (lf 6510338135) (lf 6510338135)) (lf 2056427)) (node (node (lf 14295670933) (lf 95668115193886) (lf 14295670933) (lf 14295670933)) (node (lf 1466539) (lf 1130511268676403222) (lf 1466539) (lf 1466539)) (node (lf 1892455) (lf 7674728330355460833316) (lf 1892455) (lf 1892455)) (lf 3358995)) (node (node (lf 99517413531813) (lf 9372062974519473537064) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028745) (lf 140750642962500) (lf 7047028745) (lf 7047028745)) (node (lf 138554371817644) (lf 1153049061109858372) (lf 138554371817644) (lf 138554371817644)) (lf 3293529))) (node (node (node (lf 9463472261) (lf 1116985077504344104) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 123158724870216) (lf 103915728511117) (lf 103915728511117)) (node (lf 7986667603) (lf 9076437672385918910476) (lf 7986667603) (lf 7986667603)) (lf 113038991888536552793096246)) (node (node (lf 25839664226315) (lf 819749693805658128) (lf 25839664226315) (lf 25839664226315)) (node (lf 1098981675319574676) (lf 140754333794312) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 193520556818512) (lf 1098975076034707476) (lf 193520556818512) (lf 193520556818512)) (lf 9335178535360133824700)) (node (node (lf 14429708439) (lf 139648580960286) (lf 14429708439) (lf 14429708439)) (node (lf 16980091053) (lf 936838892849070116) (lf 16980091053) (lf 16980091053)) (node (lf 1892519) (lf 1044931881714122790) (lf 1892519) (lf 1892519)) (lf 3359007)) (node (node (lf 88859811120685952419553314) (lf 138550008840236) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663115) (lf 1071986464089030764) (lf 1663115) (lf 1663115)) (node (lf 17114718383) (lf 1153055658985029712) (lf 17114718383) (lf 17114718383)) (lf 3342691))) (node (node (node (lf 2617368583) (lf 900819991971561526) (lf 2617368583) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 15033303136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120868937) (lf 7231871351402665394188) (lf 8120868937) (lf 8120868937)) (lf 135805189939383)) (node (node (lf 783713206178758790) (lf 12214255632) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015642742935) (lf 140747891376140) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892581) (lf 1153011674626949142) (lf 1892581) (lf 1892581)) (lf 1157564759124410592)) (node (node (lf 156134677839884) (lf 7379508369780556333096) (lf 156134677839884) (lf 156134677839884)) (node (lf 565315) (lf 1130531060959739942) (lf 565315) (lf 565315)) (node (lf 136904835899593) (lf 1153049059096592422) (lf 136904835899593) (lf 136904835899593)) (lf 3244331)) (node (node (lf 1384489) (lf 138550143057966) (lf 1384489) (lf 1384489)) (node (lf 1958097) (lf 9076428662987640897544) (lf 1958097) (lf 1958097)) (lf 16577880275) (lf 3277173))) (node (node (node (lf 79791760605864921497911300) (lf 917571) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781442908838841073806) (lf 9371909876321398472788) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810587) (lf 8707908114877520871436) (lf 1810587) (lf 1810587)) (lf 991337)) (node (node (lf 14161191059) (lf 116555749425168) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 1130494775867523092) (lf 516157) (lf 516157)) (node (lf 7315693637) (lf 1153051257046138902) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 303139) (lf 136350717116456) (lf 303139) (lf 303139)) (node (lf 1892553) (lf 138004682637422) (lf 1892553) (lf 1892553)) (node (lf 15772246187) (lf 1071984266475061352) (lf 15772246187) (lf 15772246187)) (lf 3522875)) (node (node (lf 128104447402121) (lf 139650057355316) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965201) (lf 792724803009429512) (lf 7583965201) (lf 7583965201)) (lf 139104933028083) (lf 3539325)))) (node (node (node (node (lf 729663413244969092) (lf 10603749406) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15771984011) (lf 12214730806) (lf 15771984011) (lf 15771984011)) (node (lf 134704470319301) (lf 9002947931467330224136) (lf 134704470319301) (lf 134704470319301)) (lf 9298262528114529304756)) (node (node (lf 139277) (lf 1144001175226662928) (lf 139277) (lf 139277)) (node (lf 3557187621) (lf 882790748243132424) (lf 3557187621) (lf 3557187621)) (node (lf 6376054815) (lf 1153056754067488782) (lf 6376054815) (lf 6376054815)) (lf 1711436586065690684)) (node (node (lf 47830836371475) (lf 810734801861902366) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056363) (lf 1130534358420930582) (lf 2056363) (lf 2056363)) (node (lf 7986864231) (lf 8560226089090658467876) (lf 7986864231) (lf 7986864231)) (lf 3326229)) (node (node (lf 125906229469349) (lf 7379508371979579588652) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638077641) (lf 1062963871671484496) (lf 15638077641) (lf 15638077641)) (node (lf 69826572574827) (lf 1153052359644790852) (lf 69826572574827) (lf 69826572574827)) (lf 3473755))) (node (node (node (lf 10000375941) (lf 954857689941966892) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 139651399532616) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134423) (lf 7674512144379207122956) (lf 14430134423) (lf 14430134423)) (lf 140204444672231)) (node (node (lf 81604190059559036492267526) (lf 1116987273641295888) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 1130494775330652172) (lf 1499191) (lf 1499191)) (node (lf 15101305041) (lf 8560226080294565445652) (lf 15101305041) (lf 15101305041)) (lf 14093884496544365527102)) (node (node (lf 118209782145171) (lf 9150548917749667250206) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 1130531060825522212) (lf 4228309023) (lf 4228309023)) (node (lf 66528037642313) (lf 1107982276497424422) (lf 66528037642313) (lf 66528037642313)) (lf 3522847)) (node (node (lf 100617059377319) (lf 954857686519414828) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480645) (lf 1108015261108060268) (lf 7315480645) (lf 7315480645)) (node (lf 62129856913489) (lf 9076861061328427384936) (lf 62129856913489) (lf 62129856913489)) (lf 3309929))) (node (node (node (lf 1122439) (lf 13423108168) (lf 1122439) (lf 1122439)) (node (lf 11142328850567594819598) (lf 16643981424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956272724) (lf 1044931879969292300) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 9150697582724241866934)) (node (node (lf 44531361882121) (lf 14227767312) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 96767426281486) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925351) (lf 936845489583292438) (lf 1925351) (lf 1925351)) (lf 141304291852512)) (node (node (lf 156134677839884) (lf 100066832859176) (lf 156134677839884) (lf 156134677839884)) (node (lf 5704851525) (lf 1130537658029604902) (lf 5704851525) (lf 5704851525)) (node (lf 1117020816129425608) (lf 936856486444400708) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359023)) (node (node (lf 2751782921) (lf 1144009971320356910) (lf 2751782921) (lf 2751782921)) (node (lf 1663119) (lf 1152999579059339272) (lf 1663119) (lf 1663119)) (lf 2007157) (lf 3252619))) (node (node (node (lf 11342520455) (lf 16912769148) (lf 11342520455) (lf 11342520455)) (node (lf 97318524526761) (lf 9372062998708729348180) (lf 97318524526761) (lf 97318524526761)) (node (lf 1826971) (lf 1153055654421626892) (lf 1826971) (lf 1826971)) (lf 141303956283625)) (node (node (lf 7748434236364146507923) (lf 136347495825424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 1130511268542185492) (lf 516139) (lf 516139)) (node (lf 6778560549) (lf 7674593222366639472676) (lf 6778560549) (lf 6778560549)) (lf 3227913)) (node (node (lf 1351843) (lf 900812291967615016) (lf 1351843) (lf 1351843)) (node (lf 1761415) (lf 138005219508342) (lf 1761415) (lf 1761415)) (node (lf 8389501035) (lf 1071986465498316908) (lf 8389501035) (lf 8389501035)) (lf 3195205)) (node (node (lf 128104984289417) (lf 9150485879449511854132) (lf 128104984289417) (lf 128104984289417)) (node (lf 12396716473473078722576) (lf 8707610875103090622472) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 139104664576181) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p29887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a9c6534f438e261ce279ccf431e713d5e10e83229ea714a41c0865f0736174468b8f491a493d0e29482bf1e863d3c66a8f531a2e0e6c7aa4f5380523d4c03e8eaf9d5e1dfa7aac13b07013d4e1ab802906c6106403e84150792329c3818c4f01e61e8c01f876f05e23d4614e81189e9f0afc028807b16731c0c3d1876f05e518d66948b390cfe34942e686370c6a147c73f4f4d8a5219247a5c67b070234941cd8d171e9300a478f4f4580a201b47a38d1706ae00a41b18661082a10641e48d27194e313c21c803f1e8a04a27a3c11b0a520e6c1c08435029a11840948047082a3d1607581188cc300a41b18f1f082a349428186609e87199433a8d250a063cf46844f418736345a79fc5030c393cf62958f3b83ea158279cc52b03023cda759c179058a3acc03d4f379e36074a79ac67d1a513cce1348e709e630a741784f2f8a1e0dba782cf050ea93cb674b8ef89e57147416286771df23ab4793422f846e08bc1914f2989ca16e2793c4ef0a993c960128145194d3c8e2c98f2189ca185a78fc35709f63c7620b83629e3707d46844f198d8634a278bc4a502e93aae1ce8eaa9e2701ac29b839d070205247894f158812111a789c4a9007a111c204836c9e23174428784ea9e1f052c6534f0d88320d8a785c0510252001403c4f09805201e2783c2cd1df13c163bc87c10a913c0e0138023189d3c063df80791dff1e8c3814efd8a660b9602f838085c70b8c18782e49df700dc76a4e9b82ee3a6a77cc1791ddd3bde0bc82c703c206ec756854e9deb1d3c385c7df0e153bce0bc81df03723bc647d80789ddf147402c81ba8e4b05e407682c5037604a43a882bd8f8e1c9215cc2bd060e0ae2776cde102d138a60358e289dd704dc25684469c6f0d4471b4621874a14142af461b82fe01040d2459b8c42136c30d45978b3613642cb475b8f9e1d6a774c5e70bd22922773c20f04b93b9628981ac884310842454ee38ba21862770c5d10a1e186276fc34905b93b6e33b8eda9dbb135c26c85b89db719d46d34ed98ef21f020c8c177005a08940c84ed7811e035a76ac08f01553b4e34986910db519862e8861c8cbb197427086609adb35ac6b685bb1ad13b460c08ecf8a6a07523bbc3030ef61dda3b3c7e70ecd3b36122824d042e02a2765c08f01513b260a980a89d8f102c2ee4ec58fd61f526bdc6771af53b0e0c18217003d3b0616381ba9d7f005c2754ebd808e10b275dc26b05093ae63a287d78f8e1f5a75bc28f06453ad60c0853109d53ace0dd88fb9be21bea469c8fb11a6179446748fb8bce17a447d4eb180ee1d0e3a18eaf8fd61bf2756cdf10f712c261508b089bcf1a2c6f34eab807a0dc2754c4eb0d2a175c2454ea7808e0dc2752c5250ac13a8e016803518793a8616389609d3f05dc0c8469b8d161a6a74ec68b06561a6a2e9c6950ba6122a74dc2a109ea00c40c94e9989e60e2c2a64e9785e21d2c3f487689d2b184c3594e93826e12b40b840b189660d4c36540ad815a00340584e9187ea0392747c693095619543644e8d8c1e17f42754e8b865e162c34f4e898d22124430286b69d0f160c6f34e858836056a741c3b50d2e12bc2d586cb062215e235ac6910d661ad42e8850909d53a06023836c8dcf1bf4372c0090dce1b9273fc4b70d7e39f66ef87a48e9311143a44d7b8cde35ea73dc3510d9939e628381f10ac51c7627a81908ddf1bbc38e4e77873e159a73ac41f0846122a739c4b502e939c60c0852b03ea07423a4c2db0e9139be31b84cb0a9939b628185609cd70e7c734c5290701399e33b866f1b513996727876a9cbf001c0008e5f05e11b3634986cc9cc71f1c3b64e6182fe012400f4e5f821a1c643b54e5d8a0a0daa72dc50b06d51c663f587188f871fa43e14e5987a20f5421f848a9caf393c3dd4e558a2601241b74e538f461e0a728c7931c9f1fac3a14e4d886a11823a4c5d10cbd1bce3798748812f054c04b4e4b84ca09841914e49880205d2723c7c70f2939161528a089c87066400f473787b2390a37cc7370df21e9425b4e4387ae09e2720c69303aa14c429a86cc9c7f06040ea4e3d842a09fc13c4e3b8222045400f4e3987b22da2712ce25096d38de34984af0b6e1b2a71ac1810a6e0752719c7810e371f1c38d4e318ba2185a717c48f066a38b634886b49c571fac3bf4e298a6e074a713c7130f4d38963f787a69c471e0c3d187469c4315741d64e1f88c238763bf87eb0f25386e3bf87eb0f7538661a289ca9c2f1f242e34e15842a09d2709c5270abd3846281861909c2157a2b4c4d70cb5159e2b384d70ad11fe639987f48f9b17243e4c7f90ff61f2237ac6f50f9937fe1968dfe9c1f377c3f64e038652380a706c2e71c170c5c13e4e09830606141914e07842a0922702c5410b911a76345869c9c071a2c2f3869c8e5b1bd438880e48e271fc439646f78dee1c4a700c1970666090a408c811003d37966f285ca9bff161434f4dfd851e37ee10a8333064537e61248df7832e0a126fac50f06e137ce3a08df18fd21d2a6f7c8010ec31f3c3b0475f8ff61d7a6f6c0f3003d37ae204842c9bd306741034de78b8e1a7c6f2c7cb0fdf1fc43f74de38ff61cda6f0c8030e7b1eb439e4ddf8ff61fe26eec33304891cce37b87329bb702740ae8dd981ca375e39687f10e1d22fe052809f117d37562bc831d0915) (ReplayFast.packedGroup 6 0x33542678d271f0e01e438187a30ea63b0472644cf9f0e14a426784c7088a0e041cd8d1709f634942e8865f057e0b6c67f80531f393c760b18f8700a201e438187a30ea61f6c726cf7d19fd1f6e26784c70c6b0b140dd426580860dba11bc24f0b510596295856082c7058c0eb8b3b166e077c67f8d09030214ac7cb8e7103a6313c132816505a208bc056416582c634240ef8cff1e66348c11b8f97189e075c0378f951a4e147c295818103a60afc3328cd508723d8c2e686370fba1f6c3f587e90efe1e4472641639a12058c029804f1f2633fa0b1cf87046e01e438187a30ea63c746938ec119fe3e5c62782371f0e01e478e8d270df61fa439087050ef21f943cc85291e7e342459d8b370302074c7388f91057e0d24644816319aa0b44117828682c7199421c812b02c6059431a84629e3b1c143bc87990dfa1fac3bf8f870cca19ec6928e4d9c9a3c7c78e4f3f9a1208dc33285590aba15540fa8cff02f2014c1c087e31f0e01e437e87050e061fac3bc87a30efe1e643a981bb0a46349c33d8e4d1a491f8e16382c51eb6349a330c77f08321fac3c98464846f198411b8c4f1f2e3d1a11bc661046e3d1a3c1cca701da04a211bc66100de075c59d8b37030214ac0e881d30692342479982611a463da468b8f950f060b4411b83228f07349c28f8cd51a4e10e415f82e10cde0a3c14b8f9f0f061dfc3d187eb0fc61e4c31b84610b9a3cfa7cfc3571e3e0d8c79fcd25082a3cfa7cac52b0302075c0e8826103a62cec59b8f4b046f08dc14346618cc239b6029804f1f2a33fa330ce6d19fe19846938f871de23b0629181791d813e7677881ba9cdb3e1c7364f9b9f2234227c5c5051f153e66206848a9f2f03647cacd091f273e446444e6d9a1201e40fa8f691a2e14a437e87eb0efe3c7c7368d249f23099c7384f8f89c6007a7c6c5011f17010c7ae485b80a201e2330c85b19fe19847c3c0211edb00a468b8f5f8a0a3d761cd836e8cc3014c03c86fd0e061fac3d1877f0ea61dbc7af8f5d00a605e429381bb05e2134c14e86611ecb345c7a6c5051e993d4e21e848a9c9712a4245485b8a4e2cec59b81811e3607440e98f6905a60b6c68b8cd506ae00a402880790dfa1fac3bf86611e3e0d8c69284151a12140c2e88617066a392a131c03f015108c63f5877f1e3d01ee68f885b1ea601ec0ef8f6d19fd08861318231012a08827a9c07b1e8e3d9403dc4cf098e3e1c693807b1ea614ac2768f1b0ac60e6c7c4cd291a2e19fc27d8d249f0f3cd47a94f858c7213aa7a9c4cf098e3d4c6938f7d00f733fc029807b0e061e8c3a98ec09f070afc0ea4f81895e1b327bfc6a10db13d4e26384cf1efa33fc029807b0dfa1c0c3f587a30efe1d4c0dd82bf1ea611147598cd49efb14a42768f3b1a113d2e16982d90645216e68f8f4b10b53dee1cd85629ef31de43f24f778fd61ec426a4f758302074a7a5cf4b1e8d3dce3f487da9e973d2c7b6c5290302075c0e88d0904ce32240278f6d1a2e3dc61cd8f6f8a0a3daa7b6c02900ea1bf43f5877f1e3e3d8a7b5c5290ac53d2e29481d71ed2345c0148f6519fe014c2b085031e9634927b2c5291ec93da6294839b1ecf14142b24f658302075c0e88d0904ce32240278f3d0a0a140c68b8d2500523d2e78f8eaf00e93d1e0ef8cfe9e6f000c0614f1d8a0a345a753c0050251216e68f885b1e6e1994280807d0dfa1c1438187eb0ef21e8c3bf87990ea63d1c67f817900a63934692867b1e96349a726c5291c9a0e6c68b835700523c72726c3811d4e39327b1cd251ec319fc6944ea7882a3a9a7a3cf3700fa1bf43f5877f0a52140478d85630736345c0148d2906ae0d8c20b867f1a493cde7a38d2700fa1c0c3d187531e6e33fc7aac17900a63d2e2918ec09e6f01f47a38d270cde14a40c08f371e953d3e2b6859480fb01ec000807c9e9714a428086fd0e061fac3d1877f0ede0bc414e855f1e960e6c1ab8d169e9714a4280855f0736345c0148f1f06c6349420a8d290d42166a7a3cf4719fe014c03d86fd0e061fac3d1877f0ea61dbc7ae8f4b00a605e4294850105e206ec14e84d30cc2345c7a6c39b0abd3d1e7a3800100a201f466a86fd088a0b6c3f5877f1ea53d1e294850100f61bf438287eb0ef21dfc3cc8f4b1e8e3d4c21a8461082a157c1cd8d1700523c7c6928f391a513d1e03d86fb0fd21c8438187a30ede1c143bc87990dfa1fac3bf806d057e0b6c66a82f1053a3d1c68b83570cc13d2e29485010cea34a46928f390abe10541cd8d171e8b0d5c01483629e6f0afc79b4f219e42164279cc5d10d42185a42dcd1f1a423ce467f80530a5201ec37e87030fd61e8c3bf875310b63d1416282c719aa349c2228f4a9e8b05e40dd8f418a463cd4693485b9e82014c03d86fd0fd61dfc38187a30ea63d7c3b78f4519aa216c1638d27088a3d4a42dc05302f206ec42d82f1144e148c14e839b1a4e198468b4f4580a601ec37e87eb0efe1c0c3d187531ebe1bec3f487210ede1c143bc8799058a0bc414e8f449e83014c03d86fd0fd61dfc38187a30ea63d7c3b781790a520afc7a781bb05e233542698523053a349c7a68f550cc23d027afc0530cca19bc33a8d291a4e34942e885031eb23d7615f82c51ea63d6e2228cd49eb305e429481bb0a42348c361855f06ea196279ccf391a413a9e20b841b1a2e)) (q (ReplayFast.packedGroup 6 0x1ec33b8d090a72060429b8381075a1ca4693851b0e96013c644826703aa0b5c168876d194e03cc023801f0442023c3df8c4f1cbf1e8c04f870300f91db6117853700d206046848bef0e96013c644826703aa0b4416b82bf07be0f9403d87291a4e146c29c8381075a19dc72f82210f7a1efc3e387a30eda1c0c178807d054a027c6928c4f0a1e3b3e0218372844301ec59d8b370a9a3c9c2788d211a52349411086a1064608e42cb4e5f96762cdc20a8e5f054a39d4692474b845e2fbc792807b0e52349c28d8539045e01a429b8381075a19dc68487050ef21f043f2854d1e4e132c690874b0c670604134856d03aa16e415f86b90c651d2e03d8d270a361f042a684f11a4a3c9c69084ed09961f943cc8b3b166e34a4350874b1d9e1b7425284c101f60ed42c840fb8ba6122c07d84129d9f060435c84af0c6639ec7c1474b8d421054211841f08ca164425a856f0dba12bc245472980f608bc29b8bef0cee34247a98f9b04ce348c6448519009e3cc4792422f97de01ec684853919aa01443838d27045e33fc10385711e561d2c69087e90df601e4781823b050d1c1e21c8728845f01ec29c806b0a6e0e041d6818117de335402886771a122cec59b8f191e6e01e46538f030e0e3eac28c8d2304d23b3c16c82d3045e0a0a383c7bd0f8e1e543b687b90fd21c1c5f78f1919aa014403c8f030006008479b8ca700f614e4035853707020eb40c086771a122cec59b8fb31f5a3ec47c38ecf049e099c13f8c89014e031c04981611e2e0fa27d9c06b030209a41f183dd1d9e10847d8c2bf05b20b4c178822f053a3ebe053801902313eb620a811108ca007c76584b501260fa4258817481ef03dc2454f318e061e8c3b787050ef21f0403d854d1e4e13b42788d211a4a174469486790d42197c79886189e331c143bc87c100f614e4035853707020eb433b8d0916762cdc0a680471f561464691826907c60f742108f190b7213641b944259e521962210c42508413eae023807b0a9a13b42788d251f4b109c1b947298cda0b243948e6f8a3639ba7d0c17904aa06e21b1c35706c518d60bc81ba8ae305e428e8634844315c41104f9b84d23d4a7bcc6c30cb13d8606c80769ea7019c0c082db1d9d3cc615f8f309e73142479c4e6f8f821f9473747298ef21c143948f0a9e6f009403c4f35819a007a792cf2500f13c760c082db1c513c6e2b7848a9db314242b686a10b213af63828ed90a95391676c87049a3f16dc73d47d59d5e01e23d8c4411ea51e0e1f2848a886701a4222838083a73cdc039407b9a3e14a403d838303a633fc0bc878300be0e0421a87e30866199475e84ed0a0a140c2808d171a4a34841ab84171c8a349c2e685230c6e1f743f587b10faa13542f6c57f0bd93af668f852900f60e0c3c18fa91a111c9602c87249c8b3e94219cebd1a4a19d468f87830866141472244339a3e14a403d838308661e0a75ecd1f0a5201ec1c187830a0610ce21985648f07074c67f807b0706347c5f7805303be3af4005806919aa0b143c18d270a4610e41c6871f0e4a345c6928ca70a0a109c1b847839a3e3cd43c14ebd97de074c67f8d1f0a5201ec1c18381086a1f8c75e8d250e3e349c222838d1a2e14140a68f13808e0dba75ecd1f1ec21e0e5f78d1f00f60e347a68d168e3f077c02985230cd23de20e9cd1f0a5201ec1c1818100d60e0478e86650f0607dc0e986491a4e3af469285cd0296329c1528f13194e349468b8fa10fb204ec3bc8cd50e3e3e7275ecf611a3d1e0e68f806b0f063ccc6844e7f893239fa3c1cd1f1e3a19945f78fab1f5a1e0c15f8f1b1f0d1e0e6938d230a3e34942e68d1f00f60e3468b850500d614a41c18381086a18dc3f287790e523af4204843f06e2335402380510f053af668f852900f60e0c0358381071a345c28284a91d7a347c0358f9a9f5b347c79a8f1c9f57347c7b08f1d80f60e0c68f85291f563c740fb85650a06349433a8e45829639127d5cfab17dd3af61f4847306de3af472e4fab9a3e01ec1c68d171e363da27d4c1ff0ac53e9e15286691f3d3e9679a8d1e9f47141401e836e9f4313ec20e85f29f3f077c74bc2c71d2e3b027b2c0c31eb31fa438347c58fbe1f127a0c7251e1d1dce3fd8773060501ee68f807b00d633fc02f8bef00d23354026800b1eb23d047b24f6d8ab213aa7b2c2c503be05e40dd874b0fd21bec7b680789eb333fc0ef8cd5058a3d942918d271e9a345c01480790dfa1c0c3f587a30efe1d4c78f8d251a52140c2e88f589e9b14a47a64f6583be0b140bc852903761d2c3f486fb00f200a47b24f9d81da3e5e20c803302193e5620d84609ecf12942624f4f8ba21962092c5011e9d001600284b5024a05840ba4e4d866a0aca03dcd1f00f62fbc7b383a30866022401b8e4c9f27016429187249c8b345c65384191a4a0ae42178e449e8f329c69282b90cea3d1a7b3c07b17de3d9c68f4f898a0a158a7c3c1811c513de676085cd0c6e3de43aa4f7d8c920b8a7b3c3a311b910ce0ff8d08885f10bc23884329ec73c3c07684190252118439487790f313d6e29385609e8f0a944ff4f3f8a06159278ec52b03ee0ea47b34e6d80661064076836302521df40b1c7e90e4101ee68f807b02c6393604f8c4e899f00fc08c4163899e058c7c58f88899f058c26781df1c99133e73681631e3a) (ReplayFast.packedGroup 6 0x360a7cac0371f230f1463d4f838a3a078c0dc4f7980a6078c79b427184e214c471f4ca784e2329a09ec01f027a035a7b1c5bf1a1d3d1e14782b29e830a5c27c4f3b843a13aa79cc4791e6312041f44f2b887218da792c4df0b213c8e25881709e33386c2a34f178cee151a787c6771a153c362928f038a021582780c5030a4e19ec2b04ef7869a0c8a779c48f0d5d3bbe72384629dcb01642b846618cc21e523b6c4f30ed93b1e2eb86a89d6712342154ead823e1b92755c5d10cf21aa2751c4f30cee06ea74dc4f10ce6153274ac4391a25349e258834b02e11ba637480c2818b349c0624e9380663c7a747c0930151376e20c8dda847307dc11c4e8b8a4e19ec7a746e98e161ba2743c1f300ba335273dc73f08d939e60fb85628aa30dbc1b6850f0859153e2a884c70a9d39be0bc82c50ae207840dd874d099a1b926fac4271be939b602f803d0702135c1b747e98cda1fa2720c05f1cd138d60a5842c9c5314141b74e0d896605c26ffc2bd001137f61a48e0c8efb1b8c3be4ddb9baa13cc01987bb1c560d8a6eac4f30a9534a629783809a4f3bd40da4d258d1217443434d238a160dba690c3b7003d347e12a8d1781863bd40dc4d099a1633fe0f08cfa99ab09a4653c53103a11fee38d80088fe314dc1c047c1873a1f023f4c51d1ded1f9e0298ef28fc3077c75947df8d163a1a3edc32d1bb508be28e822e884b14b421247d380a63e7a3e7c1e11e551f1e0c08e408f6f1a5c6ea47b58a4a3ea238fc2c70e3d1ece0298fa68f5b01643ed47ab8a023cea38ec1770e391e8e3458e8a8f431a4474a418f82ee063a0cac177032906360bb818c832705dc0c941bd82f206f20dac179036906e60bc81b8836f05e40db46bb8d1a1aea360c68d0d811af634686bc8f3f1a2c6ff469f8d161a7a35fc68d0d7d1e561c587948ef719e479c473f8ef61cfa39ac77b0e691c563bd87148ef31eb43d546f18ef21bc23b8c7790ee11c163bc87048ddb1e8c37647978f461e5a393c7a30e4d1e2e3e7878a8e231f3c38847658fce1d922e7c7f10b9d1bae3f886ea8f131fc43c447178ff61c5a078c7fb01e11e763e387e084271f7c109478f8fbe1e3a371c7e90dc5173e3e985ce89ab1edc26a479b8f6a13523bac7b309a911b63d0846c8eaf1e7c23647178f3611b2375c79d08d90c0e3ba830284271d5c10940f18e2e03c2004c6eb00111ba637480088dc71b8c00446ed8dda0022378c6f1001132262848f22989f05fc77244f98d2a3b1a0c8c4f903212fbe0188ea29677053c7494b3783ce3a6a443c52b1cf103fe0a880fe8bbb1a542ee46c78d261b1a364c6930d911b2e34986ca83a306040e841cf8302073a0d6c17f035906ae0bf81aa834f05fc0d341a982fe06a20e6c181039915e634b85788d671a4435946b18d221ac2357c6910d5d0a6e0c2829a834b05fc0d24171829e05c235bc6910d6d20de198869c8fd712bc68f44338a6610ca3f2c0631f211f8e1a68e8e81631a4c058437b80d638d2130c12d003d01ee1c5837a800b00140a4807a8443174433141bb8a3a05e411081ba80f700141308cd500f6015464485371a12093602e818103e6099c0e84247848e0c2412647c1807a3cba11cc05d011101ee03d8261000a017411c83830716345c01e808903e634223bfcf1f1c3a11923aac5bb0a8d03ce1c580f284c3001466a8cff00b201ec28e823903c20e0c7a08261000908e666a800500f619dc11c8cff02f214740f082c51dde1d543bc87990f823a642a68d1709da0e74755841508c2098621a84391dfa349a11cccd500f619dc002805f030214dc68481f31c52074415f826904ce08e41c0843509520fa424083b5088e1924327888709d613b40a58ca71e8e39b42878d16847301ec6848181000a07cc71482bf19aa19dc1ce8d170fc601ec27981810a6e001402f81f303a209a4691851904c238a433b8b3b166e3d2c11c85470efe1eea11cc07b0b76348411c82868fc7349c21c8f628eff1fac3bf8f0f0f2b00cc079476d8a360884783474b8ada1642394c50b04c91c861428dfb050d1c1e1a48dfc8e0705b406b457183c215c2354c52d1ef118ce756854a8aeb12ac73d44418ada13aa1bdc0331d32386c079422f83c219b476082219d5a1532002c07b17de07ac00241d5849e030a002cbef00f60e5c00240f386ae13cc786400581e610d46848bef00f619dc002804d00a601440278cff19aa32240c08537088a099c69381d5057e050473787790e0a01f404f8ed7189d0016117814500f619dc0798bef0a7233543838d27000a0dec0358cff040e1f8c4c0864912c10016079807b0cee2fbc66a87071a4e18cc299843d088208bc6848b3b166e001411085190a3a348c67f826903aa192432a85b90aea15cc7a5848b1a521aa436c422180f608847d58d16800b01ec5f78cd50cee03cc21a87b90f7a1efc3f487c70f461c843ca870308c6001403c463380f614e40c08cff040e1f8c41b8649104d08be5f7807b0cee03cc21a8d09194e3cdc38287030ef21e8c3cc87c10fca1d4c7ca84631a4a12d40a68445088601a4693851b1d8239bc2a68f2719fe0afc2658d21030214dc0ea86331cf634a435086dc81e708bc0a280f2844300a47808e9881e72fbc0798cff00a601ec28e8677194e3cdc38187a30ea63b0469385331e6103ce117806917de))) (q (q (ReplayFast.packedGroup 6 0x39c47c58f651b9200b46158e771ab2148438586fb00f20e0c29483d90ac6327428382551a5e1c0c0dc470b9b9214840e98f8b1eca37c43854e7783a639c47c58f65005a30ac2958fbf00f21c04731839f1cee3e1c44385630cca0afc697850305e20a8c6e54fbf8a560e0c2b388870ac6199469784ed0a063e1c6e582bf0546064c732ce6505e13e2e0168c2b00a6013c6ac87e519393dee7e3838d1f7d1c6e38d810c9ce337240fa8d590a4200b4615805303f634bc0e98f650e061c2e0dc82551f811c0e0168c2b004e1d4c77f807907060e346cd80431c51074e0168c2b1b5e0e4c6e481d303ea3564290802d1856014c0fd8d2f004e36bc7b28fbd193a023c38580790df637c47db8cf500c21c0a385c02d1fa630aa0e9cdaf1eca00b461581d31ab214ac3f28c9d009e03747e6807d0dfa1bec7158f5900d639c412780c300061c2c6e58f1f1b361d3e2828f7a8e17140c2b0867f1b9d074e7b28dc9005a30ac02985211f16327406e825503721d3c3a9870b1dfe074a7c5cdc90a4200b461580531eca023c7e68f8b00ca0e6c6cd802900f21f9c37d824f1be2035c7db816d19e93e2e7e8816d011e00b461580651f16366c01480d71fa7093c3f34fd1835e33d41718fcf858a25827e6c02d072630aa7e2c02d1856008401381a91a5d3efe2828d9a9f7b148402980dd1f77095403b88fb03713d960168c2b1f763efc6df8fc51eca31ec0208fbc9f97366c016838d18553d966c18fbf1b7e00840058f651f93356401681df18553f061ec8c9c9ecb00b461587e51ce23274127804f011a036403a8f650df53efe01681eb18553eee0168c2b1f7631ec7df8fc11f8b3f14697850703ae3f1e1c18f6a9f8b00b40f28c2a9f7f00b461580231f7e327402780d900ea1bec7ac8fc1005a30ac06c808d009e3f1469781db1ab2360c03581d51ce13f1629481d70a0e3d746cd83c51b5e0e7c2b14fbf805a30ac7e28fbf1b7d3f1603281d7005a30ac0f18d591b06099c7e1c53703a13f060f58dbe9f7f360c3f281df1ab13eee0168c2b1f763ef60f28d2e9f77075c0168c2b03d6360c6df8f9b84663e6a7dcc0330542064a7dbc059058a18d27dac51103553ece147834905c13ec623784469f570ccc7034fa9822e37aa7d3c13101fd3e6e28381a89c9710247254f95806a13fc7c482a10f0a1bcc0c94f8988320d8a016c02d1b0537fe2958507049b3dd40e881ab0e0e06a2016c02d193a052c666824d1ab201740f98dff07063e2479880891b3600ec01b8d2f18f605dc0468f870fe204ec67a805505423bea7c4cdaf1bfe0e0c1268d5903e60e441c28dbf1b3614ac7c44f31807a0e9c0444f178a2606a26ffc24d1ab23a1c6e481f300ba052c6668dff18f600dc044839d07460e846cd8dbf1b5e14642df84f30f2a38ac737c7bb1e2d37fe1268d5903e63e1c15f805d029633340168c9d011a00ac73783a10fe2022421a803d007604ec6cd8d2f19ea0d5c0bb805501da37fc0944e6f849a3564743802d1b5e39bc1ce8ebb878a366a737c05d0fe212a40a48f31088d0ea611981a8849b05247378dbf1d7609340a58ccd00be14a41d183a9070202246cd84a9007610642238d2f081207644be4e6f83c2147475d824d005a327402b814b199a3e54697803b0cee01ec6cd8513035208cc63d808d0056052467a80ed1cdd3e5627a8b370a3a393c3dd8f918cee153275dc24d029633340eb81ff03f236fc697851d166e395c7cd424d849a36bc1c1802d193a015c0a58ccd1d7636fc28e838b1b36017c01e808903ae07e46978b370e8237c40dc825507ae372275dc383005a327402b8179029633340ff8ebb1b36017c29480890ac600ec01b85031a5e31ec6e582a7011a3e9c77dc03306ae03b43fd8f9c9d770e0c7d1424d87060e441c28dbf1f46366a016c05b005a075c1268fa91b35093601681d7049a34bc75d8dbf03c2356413382849d7700b40eb803b1d760eac2838daf035208cc7c84ebb805a075c02d8089007634bc126c1e703b236fc3f28d58805b3eac0ff8dbf005a366c12683871f5909360168d9b1df63e547d6402d873a00f47d581f91a5e07fc6df8ebb18f600b427a81f31ab209346668df5028e372c67a82a300b2064c6f98570849b3eac0ff8dbf03f234bc1268b371c9e1eec7cd83911f5b0f646d7471b8e361d127d5c05b029633347d58dbf0752366c0198fad007634bc27f82a103261d1438d8f9d1f4d3eb602d808907063bea1d4c03d075202227d5c24d0296333433b807b1b36016c7d4c03d1f3f0e740444efb80b63bec6df81ff07460222126c5170a3a09346ac4efb9d763bec7c88dae9df7016c1d0808903e607e46978d591df6333459b87471ca61e5277dc14719ea01641628ea29d7700dc1ec8daf1f3e3ea475d81f303f23564697851d1f56366c1c38efa9f570e4427a851d0a961eec3de8e4f1cc62cdc666839d1bea372c33b814705460bc41628cf49d7700dc02d80891d760e746cd4ebb9f5634bc02d803701120e0c7d483d91b5e3e7c75d8efb1ab2145c1264fab806e02ae04780aa9f53023c01b81e71a5e02ae11980aa9df700d427a854b0f76393c74f82231df53e9e0a48cf49f3f16fc1f38dc89f3707e4697867709ea153275dc51d1f363aec6ea4f9b8f761ee47158df10f2a33340a38ee519e93aee2df8dc91d76) (ReplayFast.packedGroup 6 0x387c1b14c7b807606a2615c3a31c812f0e3f082a31cc91dde28185051b310c0e01a87e11c463c7a016c0611bd9000e01683e7000509c6031827084bb13d401386fd0df6393c6f8871d03263e0c193820f0a3a014c7c1863505160cf412e876106051d6625386c88ae300a4266c7d51e3d0b060128f371d5e03ca0e9c063194d00b6266802c8183147475e402d8eb200b46158c9d009e0b046cd80290eee01dc37d8df10dfa393c0e98d59018233d416285710f5a06d46df824f1f7e360a060c14501812f06272861c8eef32740168c2b01ba36bc3bb84c31b9d1dde0168c2b193a03746d780c10eb20b046cd802903a6356402780790df637c40a28cf50ae236fc1cf84028eb33f2c160c4cd0581094e27a80270a3a013c37e86fb1c9e37c438e81931f0618d4145832704a2094c3b98759045513360e98fc885831ddc63d8c9d005a30ac1608dbf1ce236bc06e8fcd09990b06160877718f600b46158c9d009e0e5c6c180ad04663aea266cbc30583074c6ac802d1856327402786fb1be20b046df851d09991dde060804703a6356464e802d18560b046df81e30a3a1ddc6fa8dcb09e20e5c3388f611c8a15323bbc1d31ab200b461582c11b7e147464e81e307063d8437d8df1009e133631a81d31ab20304162814519e90ef62828f12858314140608155808e3d72077c025071a3e22060cccd005a30ac0e98d5903be009464e804f1f76131c2668fc11b5e037403986fd0df6393c6f881b90c6a360c127825104a60b04141822301823f1469740c1805a30ac666802503a635640ef8c9d009e037403987011c8e1bec7ac86fd02f22f041198c7b011a1b941e283bd02aa03bc0828d9b0eee395423683830182127c24d845c9f8b0a840c64fbb9f7636bc7e0c3d700053eee0168c2b0726074c6ac802d1856077c6668025193a013c06e80730dfa3eec6df8e2b1f12366c1cd88dc9f7f0a1414181fb04463a7c6974fbb805a30ac666802503a635640ef8c9d009e03740398eff0f7e1bec6f886fd1c9e147459b83951f0618d46978d830a9a093c142828305d6065c4654e778a2639da7d6c5d505353e6e0e887071ee93d9677f80729deb011428882b103553726021836c83a7074c6c14bc3805a01f461543e38a2601241b941d387c6000c134853103ae074a1f1c00307c636fc0358f3287c7000c64e802d18560f8c5e1802d1856013c7b08c7b1b923aee697802700f137260168c2b03da08cc02081a90a263c246cd43e3800609a429883e31a5e07b40e943e3800600b461583e317870e541eb8dae87c7000c134802d185614c401386fd1c9e1f846e58b37199a0dec0358eff0f7e14e41eb83e30b720d3433b854f1b9234a41d6850f1d6a17540a282e087c7136400183dd07c60f5c77f87bf0a7200b45e18bbf0cee153c6e48d29075a011c7cd4dc980060f5c6d787011c8e10d41f984628e37139426c861c83a701ac0e8400380063aec64e400383a636fc6e48f650e363bd469784f50a32000c7d6854a80071c6c0018c7b1eca00b46158e5f0f7d3aee0e98dbf1dea34bc27a871b000631ec6e485191eca00b46158ebb1ec10a0613382809ec3008c0278f609f5b16fc7d64ef59f763bfc3df871b03a636fc7b28dc90cee153c2df8ef51b5d3eee38d800318f63d940168c2b1f23027c03e4ef59dea366c7c5c3991ca93bd677f87bf1b92074c6df85191eca3af633b8e989cef01241b84e578046146406f85bf1d7a01da38dc02d1856074c1cb8dbe8007074c6df802d18560e5c001413d8e36064a001cd83005a30ac001804f193a023c0298d590302014467a804d03a636fc73b8d2f09ea372428c8f6504ce0dec09e83d9008600fc6d78d9b199a16fc6ea8e571f71000e0e98dbf1cee34bc27a80031b9214647b2802d185601e475dceff0f7e3e4273bc0031eca00b46158e77193a013c03c8e77193a3aec6c14e77808239da75dc02d1856013c02081d31b7e372437d8eff1be21efc75d8d59018709547c1400383a636fc6e4802d18562f0c5df80010042000c0138029004a34bc6cd8ccd0a263dbc6d78f8b1f7632746c182331f8a07b46ac825501863bd47c14fbb8a260f7c1f28f9b88420dca7c5c02d1856037473b8c9c9edf0e641324ebb9b92074c6df85191eca08cc0f681a909da14442a686731b9539de76a82331b05074e0e98d829ce314141d282649bff011c6fa4d1f879a1d5e3c587568f1f07c46ff478387be1e0a37fc78f0dfd1f861518fbe887f140c33f855e83a73d946e4802d18563e2c0e98c7b1ce207d46ac8521087e1f8464e808d01b2347a3f0c02d18560f641c98dae887f372473881f51ab200b461581d318f63e2c7b2843f1b5e3f04221c521004603647dd443f9b9239c40fa8d590a4207ec697802d1856074c63d80231f163d945e18bbf01be3e6c7de80770fc2327437e8cf500ca393c73483c5088610fc1ef8d9b091614147898ccd0542064c27e8dcb08463972738c1d31ce239dc7b78eba9f7f13f40c94f7b8542255a75dcdaf1d7631ea738c02d18563dec7df8d9b0a0a14a47384fbf805a30ac0e98c7b00463e2c7b287d51cee00b461581d318f6008c78f8dcb0a063daa73bce771f37074c63d83c50736366a73bc39f1b5d39c61d285628e17045c15b4703851e0b820e9c02d185639c40e98021004e3e6c69741d383a6)) (q (ReplayFast.packedGroup 6 0x411c18e80990616092c77c5047884e41161c98aaa9df3109c55580df073622ea269c15102a641120aac1551556109e830805f007a411c1ce84dd06dd055604c8155084e01ac1d5442781660fac244847f07d2055401181510726134c0eb81ed03ea3d845a08ba90dfa13d47278193078a1f8459b829d171a2eec5828047084e0462269c26920a105565ac81df07263d8447d808d01b6013c5ac8d17176e417458e817900463d8437e8e4f16e214bc16286351df2134c5d486e501da2c140aa8b4103f61d3c8304155878a1f845c6877702a941765ac804f20ba0e4c7b086fb20c637c431a82bf20bd418e28e852317522efc219839b20c30f145c6505f809e05440a780690286111476080029a2f09542908d16a0bb077c5ac505b870601d205fc1791eb237c40dc81b5017e134c08e86e2a0b312840b5505796b2078c5d4505589de078c2a5505386621a7a828c06b1f851fee0a78174821b1fec0864f0d8ada0c4c18c85011e1a3ad431e82e0a09f14042b1504d87562b040328adf01b2017c54d504b89ba007a1d3c50b007a0e9c1b7504982761924170504782a2054c01e801e9177029445d504582fe00ec00f4f1389423c4a821c13b029941066f981b8a06f009c0118abca04701148114e4985620462220c56d1d690eae5998ac107562db481b8a9b004607ac1cb8f910dfa3bfc7158e4f0f7e19dc7248b6509e63c7c0608e991f1e2de45a685170a322df428485d1030211045ba4e4982a2054c7308e49165a007c27a81810a9a14745a6503787562db4560831d061640dc0bf818104862cb410181e7014a208a81bc3ab16da2ccc81b904102a2054c00f5041807a00ec01c8b65165a2be40f38f94a06f0e2c81b83830716348c5b25037807a2d927c7c51b0cd61532724c049008e2cb459b8af8875705440a983ab1c92007a7b2c1e500f139e60ef80789c932ccc0bf830b063a090c27385010b29266e0a881531f1d0eae59983ab03ae41142948501029e39242b143ab87563d941eb904287573d945b28ac120823d945b283ab15360e345998ac1063a0c2c4cd804504863e4437e8e2b1e922de42cb86a11701266e7b28b6507562a6c1c68b7500422b0423b848515f2012c21584191f221bf471580ef098e266c0f88b4d0fce09541ec8ade9337027c45543ab9eca2d94599850115820c741858477090a00ec01c824315f210ac20c90450756266c2958e7893372dd418e8313169a09d481b8adf04aa266c04e88c8a08b3d94821cb65158241061e28b68a07f1bcc26a4f6596662b0418e830b009200f41218b2d153607947b25033858e254a7b2c39b0a5200f454d804700922cb423b84851eca188472e85970c0a10b27b2c02116d2037c1c9807d0dfa393c5c0843f0fc22de2599d03316e22b0481f8b65007a2a6c0248b2d00420c741898b3307260e5c5b48b6d07b214a439b8adf009e03647b281d703b607445a64b33807a2a6c0248b2d03ca2ccc0c8503f95820f245b8503d87b22b9a81dc38300f93d960c88e5f9eca1d1a599ce5f0e8d2a7e54f8049007a2a4a54fca9f00762cca81cc3d9000940de0a9814f01ad40d629581d0a0670c2c18e824916e22b048198b2d044a05440a983c707922da45b2801f030213745a6836f074e0e9454d820503b6208a819cac116e205440a98e6107922d92818c15102a605fc00f47a189220cd43d0502f814a0572479c45308aa23ca816c50b0a1210a2815c4ad0c92050422350298d2e15ce2b9848aa04f126434686eaa04b102421550238562404a810c21b04f1407e2ff861109d5407624b849914a9138627084d70c39406e80c87af9c4e12da23dc7150f5d08b6240847b088d08a611682fb04514066196809d02b9405e1a986de9a072fcc69581e31a054056272861ea02714440d6501186a209ee32084ab0d9109de13d831104ed04c62548131088d403e0df82e29ffb19547fe500d8f961722805c4a70da640261a886caa00f18ac50b5005882203fa801c471088d400603181cc9fff161c052822a9ffb04ec1704ffb868e128435f4ff9876e025a7fbc3f31c2d3fbe28681a89f7f04047df415f865a057c2f587350fee3fba5e0ce2d0a122f042ca4f2989c23ca27fac06703991d8e39e87629fe7169c35d4ff1841e08aa7f7c58b0d3507060e0801e9fdb1b5430386b29fd7072476f4fcd893a3f327f4c5df106d3f9e2b685090b211a7619585eb0d393cde70b85c708ce3cdc3e54fe5891e0cdc25386d1069a38b436486cb0b1a3f4a6e7c49f068e18a46e78e1e83a7074c1714fe38b4e1afa7f0c28f056d3f7e3028fda9fbb12846fa4fdb866e1b547ecc48f0d653f5e29881ce9fab1b447164fd38a5a1ad2206c40d01fd3f460ed8d369f9b18a435e4fcb8a82172a7e4c6a104893f1e0cb82b49f830df42754fbf8bbe0ada7ddc063003d3e0e2d38e169ebb0fdc3ef4e179c2e1afa79bc78907993c4e1a386bd1bc205aa75ec52d0cb13aee18b82449c8b10242144e418bca1a72711c4670799387e2f288369c1f18c435e4df5868218ac35e4dcb9b960f2a0afc327014a042c0af4dcf9c1e1af26e5c78b0e6136fe28881a69b5f08642c84d9b885a10a46ccc0471a45360e284861909ca16426acc11b0c460b82697c1bf04e533d628381a6999b1c4439d4ca78832119472380330f023e2264ec4190066) (ReplayFast.packedGroup 6 0x1ed60f381e116511df601b803b007a00843da800b006e0eac01d806d03ae079c5798a9f09e619dc1c58c9d086a1df23dac30b06320acc58c8b01167a2b2c07682a1171213fc5808477090a10ac7cb84190dde233c3a3809d0329134e0eb815102a6201c5b684d3167a07643da8b54900f201c40781e11699203e02e8ec90755201e0eb84d303ce05440a981e116521ed60c0805d003d1df6743848908fe3f0c3f8826707420fa2269c03b017d133e2808f6a82ab05440a9904a827b05440a984e7003d02fe11a8fee805f00bc0aa8b9f09a602fc5c6813d168200d4017838302aa2e7c1cf8ba903d21df403c87b5160a04f45a08155173e00bc1cf8ba903d202fc5c684ff006a0e0c0a886fd1c56393c1b181930e3a105414e84cf014a2b3a3bec1550efa2e7a3dac13d168205545cf802f073e2ea40f480bf171a0e0c160877d809e40f209ec0bf171a00bc1c18155173e04f40058021008200ec0228b3315562c141cf8ba90f2a1df43c287051ef201d403e8b59009e075c7e1826715cd1df609e803b1556010456780d910422b9a09ec02f02aa2e7c09e839f175104f60178155173e04f4269c3a1155504f605f8b8d09e614e40bf802f070605440a980291cae007c82b804d05822c1403c86fd1c560d8c7a484151c922eea05fc155173e0e64017c02f017e2042079c4fd054e04f205fc02f0efa134c5c6802f001602fc0798aab004e2d04289836e817f134c5c6802f017e107456780d9100d02fe418802f00fe05545cf84d3171a1074567808d1062075c3da8b59005e013455588390df6203c05f4839805e01340394831805e201c2698b8d1062036420e8ace90631ed42698b8d10623dc482b48318f6a02cc5ac8155173e0c74189883111420f5c13e483182aa2e7c407c255101d20460328ae6901f0f5c5db44d396e200bc269880780be2aaa269c4d316b21ed6035802e89a700bc269877d80d22c72269c11b09a61df40d7802f009a0c4c18c82dd03be0b144b08ea303f62ea23bec4d3005e2d040ed84ff00520134005815100f21bf47158e4f06c63e240c984151ea22c12269c0f3071a2aaa129c50703f6158a079c05f005f094c5d487b5171a0e2c0798acf04a62ea43da8b8d09a62084573808d09e600bc1ab831d0616201c55580d91176203c125804503422c14466810b02060d8c027877c900f134c3da8b8d08ee03cc567831d0616121401c803b08562c141258419014a26ea269c155173e0f643da8b8d01e62b3c1298ba902aa2e7c18e81510616054c5738811071e2aac1eb801f09a6092c40348118f6a2e340798b33159e05440a9881101b22aac04481d703f2052c5a08f9516091ed60798acf02aa2e7c18e81510616054c730824b0f6a007c41083d7100f2b9c0c08b59063a0c4c5db827d04aa201c04e8838904305541ec8b9e8f6b00f4555831d01e60c2c0a981511cc2092c5678253175205545cf83d915ce03641cb88ba884f029445a40f384a62ea420e8b8d0f6a008401b8041007e2aac5a08b0503d203cc20e8b8d0f0a1bcc21347b584a62ea40aa8b9f07ae2edc28c841d171a13cc0a88153014e395c00f83d904462d640bf8ae71682015c12a803503ba20c23a7cdf31d3d10760218ec884d70c741858153015202b4020824484a709ac20e8aab04a6097220ec26b0e9e10745ac87b502aa2e7c7388b8d063a0c4c1ec83d715ce2edc13e8255071a25423dac1db16820104818441d8e9e05545cf826b1ce22e341858477063212142958e57008200fc2b18b41160a140c5dd82bb08620a9c20e89f9119e01c44ac474f84d62dc40eb8155173e39c45c6802903f62d0427f84270e8e394c0778b05007e3b22213c4ff02a63a7c7dc8223160a00fc053426b82aa2e7c5678b3307b20f5c5738bb7011a09ac55580d9009e109c0eb81f51a2e2d62213c155173e0f645738acf04d62aac06c8529063a0c2c3a78563171a141c125838d117509ae599831d0616094c269824b050d097601b808884a70c74185815303fa07fc1d58245006e029a0aac155159e097418e830b04a6091405642539042109c0aa8acf0086094c1ce815302a2017c00f84dd07d609ac23f848907d21ed41c88ba89043054c0a88155159e109c021825300be007c1ce826b15ce097418e830b029e208405688110112091405e827f1091094e0aa8acf084e010c1358ae704ba2d045438aab004e0374027899b1cae2d6482280770dfa1bec1298e4f1be22ea43f08ec11e9a2eec33d8bbe9caf05440a9818100d6007a4cdc1d704d609745a083eb091211fc0ed8b7116b201ac4cd442787d612245c6826b15ce09745a08155159e0c74185847f015a3b241118245001600dc55580dd0712013c21381d703b62d644cdccd507d1109e27f80351d623a7a135c25d168205545678153029e2dc4056822300ca109c06b8b8d049e09ac133803509fe3b245db8b59006e148455581db00a620c68208e9e884f0554567804316e202b412e8b4102a2054c0a7806501ae007c4cd826b04ce09fc5db8b590e9e2ea40ee85bf106109760aa8acf04ba08cc5b8425d8082054c057415584ba0554573815102a60194730906084bb109c555802301be05545438b411df22ea41ca81e909ea41745ac80531cae097403b505d82aa2b9c04c8153029e018c599904784ce035a77cc3c5171a)))) (q (q (q (ReplayFast.packedGroup 6 0x3756123824b042a0a1231ec63d0c8e13aa697c5df0d35349e25483e89a2f0d147c14cff8092029a062c057018933d63468e7e91430e5c4504ca78a3a415264ec0531cf119861c5866090430e2c4104c4f868a3f8a3aac5190ea91c7627e871c977f0d347fe4131882204c2060c1e101812eee1998fc6976f0e5c7bc4ba980623f125cfc03f1d1d030e02980c28d1f00cc7c445cf8d1e173a5c6c1e719fd084e0bd821297130cb48174b6989422da25a6c34116992b8e19a8ae297030cc40ae466b895e19aa44dc05f1135203e0fa880e8eef14043bb4b3d871a3d223d5c52b0f5523362588b3c855b143446640f5855a03d2424c50f10912df60248f168fe301ac3f84b798092313a5bac3471bc6377c2508b6902d2188c08d844696e30fcc25b4b6d8986100a5b4c3470d792d9619887130fde056c7df883696b30cd408b8613056d2d560df8ede969b12747074b41894e0d343644b3d869e03540b84b338a6610f41c04b298c1a10b258ec4eb0d2a0a4c6fd4b198dc238da589c1411a4d2c1614783330e0e37dc15942cb9bbe1aec165877283a712cc1a986cd026a074c477410d811a00ac0864b019cfa1af257cc3491a5d2bce25983530d912b9e09a834b05b92b8e30386b0959f0c5c183819704892a5e13a8279011e3eea549c3331d760ad2543c333032e3aec7e3466b8b6218fc36341678cd60d4c494833b06a2272c46e80bd02ce28d424f816b0e761c44567466b813e23720b3ca93150e28dc253835113960d4c49488dd017a0cec1888305152e1b4c36286d1147628f40b38acf013228e446e84c307ee160c0508d6b000626ac142866b049607ec6d241678e1a1c3c6f187ef02ce046c22384091c3e28ca567c9cb1252237405e8ae2952f2b3c5498a87146e129c1a8835312520cec1828e2d152e28f2571c8dd14722b7e1fb80e4952f272c46e80bd098a0fac51c8583152d2b3e5438a37094e0d444e583531252237405e833b08e212342478a33147a027c198815d0e561cd46f187f702d6059c24f811b146a111c3208e4114752b2e04f8aab86622a7e0ae87350fee1a7a54dc6410d052a4e549857b06a2272c1a9892911ba02f419d8a97813e0394386870f1bc61e24711816a952723741fb8a38951b018c7684a8786a639ca4ddc5ab09d51be637c816a9337027c0ae496180ca3b5a4a8c63f1f0923be1a98e0c919f01740f98088919b010411f81ac916b00fc7d740f581ea3eb2450c4f31e9219c478c489b87420972424c0471f491d56277875490730e8c7d1482183c23a8a408c5fb056d1df62848f208e3b0a9c0c946338c6606e237dc2c503750e9630286b2828701840a140af815e0e9454d44d38716376a1d2c3a500be0eaa1d2c3a51d9111fe0a48446874b002c01b83aa858300d427f8e9e834f0e9469140af8e3a00bc0578393071a2da44188b64815f02bc0328adf0e3a395c0348b13169a014c0bc81a7029e0b048268ac100fa008c04686fd06fe0de4477889b10263ab2160c0af06261c7472b831d00ca09cc00b8b4d00a60b04294802f0a02069c23f84d31f1a01e45b286fd0df638ac6f88f1f0efa2de45ba856d0b7213ac1bc85d1087e1b22057c71d1cae2d3402982c1034e00bc0a881530756007c2698f8d02fe2d9459684ff071a01e437e8e4f015e3a7a38ec00b0756010c5b2838d00160eac01f8af900822cb40218b65034e3e52221c4ff1f710b06017844305820e0c394881085832db4221871d058200bc5b28b690a163dba160c8210886069c5a680531d9200fc1608af89043110c38e882107ae2da2410ce57008201b418e83131c7209e410590508e3b110c4108839008600fc0d38b6515f21c7456f804f05811c760d383e716ea14642df8dd50f76393c38e80ac90733b2422148218886134c017471d834e00bc111823f0e3a2cb2269c15309a502be11180ae89a700840138b2d047e02ba221c4d3075601ac22180650016069c01783d7106220845a648318732348a410cb75206e0eac026904d0efa1d4c77f807710232db41c78b648efb14840dc825515bd110e1d5806500d601340d384d307ae3e2c5ba8b65169a2b7c5b68ac1071e110a269c3130756019418e806b04e601a40d3802f169a2b7c5b68ac116262da401183951f7a3d845ba86fb0ada14bc6f88f0716fa16e43618b8083ab389434f41a7805e069c26981d703aa0a0454d83ab00d6077c5a6428180821df20eac4d31536079459641a7805e075414081a709a620e20d3c28103ae02fc02288110a0208d40d3848989be16520d3c501046a069c2b086070b2d0a060eb848908fe0a0440788210a56335413480671e1a073a410c39f07d1204626981d706160c6441c82b7046a33d20eac1d5005d201e7198f9c8503018c40341d589a607544088821154d0756269883103ae053c0c380bf046a0114020802100920a040ea8a9f151a2a9c2798677071639cc65341d589a620c40eb8849009e07ac5658b89071a023406c80750df63d640ea9050906320c455381e1152d21260f58ae2907320e454981d9152d20e60f281df165120460f58810906307ac0ef8b549043079c0f58a9290232a9c0f28b3c901f14ac827480782a6053c823477d8a1a08fc0d444d38292052c26983a303ae1df43dac05f01111df60eb8085099d134e269803b0efa1ed459e81d916a9) (ReplayFast.packedGroup 6 0x2eec15985df0202322a54fc331062e2b3c700857b153d1a7e19883330e561fb40ad8b811fd21a7c0808099056e15ec18b82489d4b3a942b090bd8a4e1b3285dc11b1e311f4639987d0a17318ac78950b7817a24ba84bd097180542d60d18503056942ce5da81e7169542c65da81eb156d42be293865a80b7016c044800d01ad42ae5c08dd701c1043620d810ca0f712bc33589bb0d953bb624f8347169a048c77650658686427a5c6cb8d15e540360e8853502920b820e2c1c505093c66080814c9a4312c479a817107d204cc6904b059806079468247cd829e05240a58f231e6a0a4407f848306451f2e0338f22838b05d43e581f514ae27440cb8333029e2a3452e86dd0b4e1f3414781c5038e0acc835810f0b722f2c83247cd94ba1b7452d8a1d0f9a2c143438a58960b27441a290ad14ad2a360a7869304e22c1414781c5021e41923e6cf53151a3c8a3e5c1751d46295c4e8819714b642ac52c87cb0b4e1f3403682070a72379e2ae900c8f9b1f2c35c86dd14ae27442d390ab14b2287419e819714b61f340ff86871bf2188c3fe86ba8f9b081c60185390aba0b1c51b86bb07f61f323e5ca5d096642ac52c8a57032e296c14e8de70f3e28dc6fc83fb0e1e1f2c83d806d040e14e433e8f190b9141ee437819701ce02cc477907b029219fc1034de794ba295c0cb8a5b053a02c42ce879f146e0cc46fc83fb1bce1c3c3e5857b0b9214e4103806d029603a404c8df6a157274450e833d14ae296c85590ad9fe61ff46fcc3311bf142ae33286e110de297457980b1215a42ac0cb806d040e14e452e86650dc202c42ce8a5714b60a743cf900d946e0cc46fc83fb201942b6296819706660c5c10c8fc70566174427585030296081a855c6650dc229740588af30a5a1a4c0a7833306460a4c32f8a5714b60a7459d879f016628dc1988df907f61c3c07350a981aa09ca853c26b0e0d4196199832320ca044c7614de1842a09cc70a80b30b3a378482c50a580ba3dd2851c3830a99428634a84eaa13f169c7bc8de19bc23fea84ec49d189d426e324814105c142661e3869ea12f2fd40ee8c26a11b0a3c83487070d2a423284aceb90be509c6259835304e1424e09a834b1e6a05c2848c1451199423e63380d919213fce3158ff2a11b0a3c38383490d2e3832845c4a90fe141063069040a1131834843c117057137de1998df705654216036814ca107182c0cf82b8843b08747dc5081876a16ac2bc507f9e86266a83ec19d05711f1e1a885b304ea14d478b42718f8e09c478b507b832e0d4c8318bbb05720a4479a8fa2a0f30c441255077837e2b9a83ac113056541ce8368174a0e33bb45b44d5996d235640b44fbb822e0a447dd506f829223bc0ba4faf830a3eba836c13711992a7e04c8a9e9f571fbc3898b810d3e02642bd8faa9f7f16dc7df4df98fde1c4c1998b6502b62e0441b869f062e040404c85df1bf141ae34b8219064541a619981a30c160ad27bcc4a11ef10b2e165825884c304cc1304df98af637e2833c14b0571419619983230566068476150618346182c15c505d895e1b2a818c10f02263cd2396c72d0e753eee096840c9e6b03448184b8d9d0625423cfc9ef0f3e29723f3c34302d51e7e5c689b10f3e295a069c0d31e690b3e0a882911bf506ce16781b30fcd3e165dd8f498566177c0808331191741540ad4b8d82ea12cc1a98b8d051e04d447782e10c861b841f386ca971b21bc5c685b71f752e3650e835309662e3413885ab0b623d2457986e120c227444b98285036234fc1648cd902da05246458bf701ba07ac69a839f1a6d3d2643786c31a76021c0cb82070ab613ac14985d1177534ee4e88973050a3d225c6ca1d06a612cc0588f171a761b843e3867d20ba295c4e88973050a06c469b8b8d0b7634e41408f849f77053c1a986931bf60a4410a84b301623c5c370867920c63f147dd81709f8b033c7e250638342044c15c50618aba417282fcd53058a33ba69dca1d06a612cc0588f170dc219f43e38d3b20bb021c0cb82069a7727444b98285036234ea82bc0bd06863ac282ac7f9106d41363ad87309a5f15ec697504b8c2e0ada823c175208b04d4466504185722df4217426b815e41342bd826aa07b046c0a650378ada0912818c0cb003d1f1e7a987c700c623ba138c2710f8e019c0b84ffd841a0c8a7f7c4af0d9137e66fc82b89fc7051415c4fc7862e0c2415a4fc58192007a7e1c2930bb93efe1a88f17042a03544668fbb9c7a3c7413e45758c8215d27dcc3b50af13ebe148801e9f4b12cc09981709f4712cc0a281708ca70cbc2c5869f0fea1ccc817464d8ca619327cec21b04f93e3602183ac9e77382479d83229f13018c7ba4f85813e31527c1c29306453de605e816a9ec3136c26b865e857737dc15d4f598646382410c84ea8baf175c2754f51895e1b1a7a4c1b11a813c8602e81cc9e3316743664f1789660d4c3664f0d8b6613aa326c64d09d53be620584289d93021c1d64ebb86ca1452758c49f02d53ab61a58322875301041d44ea3851e2b9a747c713133539fe091849f02d139f62c183f71bca39c273cc7ef1ce3160c34f4e61822e10ba724c7f50e66266a71cc713203138ce80c87350fee1e8a712c28f1c1f04d4170479f8f3e1fe480c4e0d89d618f40e582de9bef0c5c12545e38bc63dda6edc10102b5)) (q (ReplayFast.packedGroup 6 0x38fa6fdc09f05f51ffe7fe87fe9bc30cb404e820f2032413411542cb868a1d7c1654ddb822641f269ec64305c134ee1988e4918cb0cc473847ff865a0ad415b81870ffe376a606cc0d013a0cb44e88a5720321cc43ad85871fe130360d989b097fb161c6374beb8a7e172a5dfc58718f92d66299865a945b0cf41a28a2c963b0a3c5df46e78dce01e2567d05520312a360d782008fff413411347cd83ce34da3b0c09d215514965f581e717f908fe24184750855073e398875b0451071629290bc836706cc0cb81c510de073c5dd82b90526040408b8a5707ee027c3cf8a430e621e2c11f857b0b1e16341e784eb06be0ddc51b423f838a073c0d98197057204043cf87310e22027c52b83f717760c3c7e39063047e0ccc54986b1049609fc36f8ecb01ca27447d190b684b3085413f8244839f05d40e2886f0366065c1998a57013e09642bd858d0d421aac80f81cf14ba0bec4e8827f03860d3c70a852504050bee1fb83450b4e3cda12cc09f0366295c1fb8175047e296443781970666096415981010226043c0a2879f1d9a1cac398827f1bbe1c444e880e5016623bc52e84b11f86424c50e4259813e0fdc0e28613148621bc0d9819706660c3c18b828f159e287413f89d10ffe266c17d825914ba2a3454f8761040e020c3e64a9f8b563c823b0cf170a4e3ee480f4259867a3f0c2d388010e221d8437a80e904b2172403681af0a72081a3ffc7310e2203940598b3b0ecf1134526423f8366065c0e286071776418c15c830f052221bc54f817483a3375c07441cd839a342c7e88c08839b3eac0f181e919f506ce0e681c50d2208fc0d9828f02ea053c5738dfb03a106ce0e6823f12e62c7452b81c50d220b3c1278a1d10de05d40a78dfb05122d648318fc5013e0fdc59d8a4d211e21bc0e28c0d0d9e29741a08631169a1ff43ff88010e261d9c388815901d20404012806d00e240f40d94b59838a3fcc50e4b1d850a073254fc1450d3d08fe0ba834f050907360e681c50d22429c11f413982723faa11fca1d12e607140e6823f211e21bc34882cf042a181c83181751f8a2c7413c423f9bc207320e7caf31fa602c20e6c1cf038a0ccc4b989d1039a2a7c50e81b105da296430390631a7a05d404f8c551d963c8c0a282b9195608fc20d8e891485073e69d8c65061e07145ac9069039d2d664b9908f1439073e52b8973143a27440d8830f16b2290c18883330c0e1b3c52e8f9b0b4e073c69984171a7931961888333038a38043d08f9b061e25cc50e8fd718ca3fce303908e98cb0ccc3d08a43056a08fc04f8c65082e316a7ebc97315c6423a7e1c33d1fe53eae5f681dd17ed3e6e1b983e30086090a7c2c5310b713c862d8901e9c030ccc308858f0d613036199860715c6163c2c68235056a0a4c34484eb0a4e1a0a0e7c1cf1fae3c842958c0d03d635da6f3c623023641c23cfc09f02b107160e2879f1bc30d3c0ba479f838a1e7c1a981748f3f07141878a5b06661e7c0cb8f849a770d2c0ba479fa0a21e7a646c6291e25322e080892f8662056a3cfca5d13a2071419d8a5b14ae4194497834b143a1e7c8568a588f3f1e7c0cb8a5b038a2974199830f0566274452b814b040e14e42d38de68f3f0a140e28175069628743cf86dd1a751f2e207863b0bf63f0a3e3cfb909d515d6198899a838b3eac0e28c8d0d26429c0e28c8d0b6e296c0e287cb1f56323410a82790f8e24bc50e833f0aea293424f8e008f8f322c3e34c8d94ba378449784a1068e3eac0e2821514b6380413c859d191a3fea700c92f016638040b54de19f561f2c43781c5029e378414781cb037e429c8468f9b12e63b4c0d190b52165378652e8a1d06823eac0e2821514b6378413c859d2002296431586bb191b32343fe50019f56071410a8de1200209e22bac57509561b848044fab82ea1f2c0e2826704d209fc7d588ef1e3a3c5a7d5c14f038a09fc4b987cb04ce21bc19986dd1f560a3c0e5870720d611f434a817109d6052485a90b09f5709fc7c34ea38b6e09f23e5c1c51d4638543e5892f0b6e323c52e47cb838a1f2c751c1751f563a8c50e81c504fe25cc806908f85da2962806c1c5200321bc58ec14f119a16bc2da814520c22c727d5c1c5042a035413e4e8f86623a3a7cdd0a71c1f1a5434b84ea9c03323439c47c7829e085434987c70e0e3e6c7c4806711dd378606a81c4991f0d1c6f04c8d86623eaa61ac28f05b91f2e10a90a885870fdc1e6420da11e30420e2c1c5041a07343e581c702ea0ccc147814f20d62eec0cb886f058604d41058e0105c11f2e0ba81c5041a07340cb82c31869073680681cd02ea07463e5828f03a214d470741cd93a225cc0e781cd200214ac0338c8f017a3c8c497420d841a287454fcea302e908360e2820d0f3f065c10082c3832e296c199814b153e0aca106c17512e627440d881c5041a0b0a34fcf351e450b0e0e28d40841b296c4b981b106620bb452c833d0d160a7434f8ddf0f3e336416182c90ee634fc1068c8c8f3f052409b8bf7149a01c45a6879f146d32364b9886f066619f433c8d3720c607ac3e68bf6986b082c29587cb1c7d2f6e5ed8c3501be323285ac3332169323e6478bdaa17f2a740f58b6ea01b3c8402e828f20191f2e03187ca9fd32f6c5e980db180d323e0f58c8e9c03174428184ea9917065c1998331153e) (ReplayFast.packedGroup 6 0x52410585010b210706063818704fe03d436d814f069e1d948228215033621b471e8273038607c40e0834f1fa6176459d82ad0be2362a156cd7b145507061a7814f1eae428419140f5830e0d3c0a780c704fe085439786911c1203d470382430b1a163c0cc80d51c7a09cc0e08eb481eb03ec0a7834f042a1a4419190451c1209fc06a8273038603d42c6858f055a13ac2fb85db0bb223340a48b3b028a082c341855d0d4a1ca42188299140a283422589fa853312543958ddf143a2d3452640f584fe08541a78273029e1a441918259033207c40f780f50152006414d85d90d0903d67d680f501f205320e0c299038121b606a81868e5f061c1a7814f018e09fc36e872f0ecb2e14704472f8dba061c1a780c704fe085406a8e3d04e609fc46685af02921cbc12c820b0ab21642397c19b03e234947e942998d2a0a64191400f8032003c05445d584b21ac4716819b0baa277235dc713092b0ca44cd4187830e05d2193c33106860c9a0c3c973030e1d7c07d812b93de28741758a58824f04ac003812685531a4424884090f05061e4e88a5d0ebe031c07d89ef143a0ca40c386dd066e295c04f899b1bf60fdc39587310af6377c3c58e89169a313c5218a4d08ce0f2c1af8375146d094673f87f90d39061e07d89ef0652125419b899b0e5e1d9439887110d1a287414589c90e561dcc1d28a430216027c52b85a707ee0394074825100da0aa40c3855d1cba28dc201835f1abd061e19b81870412082c2c682ad1f0a318a154c337074a290c50e828b055207d42ae8e5d146e100c1af8d4285530cdc0c382350d75061e35885df0552061c35dc37b040d125607d8a1d1392295c2d3886d169a313c35d8a4d092a188c09b8eeb0d0e1a0c78a840f0ab2187a436ca5b01f627bc60687fc8ebf0d2c07d89ef14ae0ca404f899b07ee1cc438880e501661d7609a8f228e1305fc0c082028d83192434343a589220e92115c037015108a614a82e08423169c6c340c7818e26c20c5c0fb05d627ba081cde31bbe40847fd80b304210386043814c818f0384081817502c20274196824f01f627bc436887114ae2874145902f0b0e0fdc39587310fb61c443ad878b200208a411583cd009e062c063446b84221b02081c10302e908462ce827c8207411407040f18ba2196a063c21108d6031c466870902361b9408180f08def0ca404f899b07ee3762193d07f1ef103860708174853f14a427542898b0e3782070c0e11361096e3028688844f181435740e181c203ec4f740e193a2083c04e832d05120a0c14f833d12e6295c50e813511de02cc12d815702020a84113875d0dee4214070425b841e0274196872b0e621d7c388875b01ca0384113822b0b7a01b40c38a8d04b50b2e01b803f02990a7e107809d065a0d4c80c87310eb6089c150897315f63e8c107872b053e1d7c56180b31daa095c020803715190a2607d89ef17061b7c4e88327041e40647f8872b1bbe295c52e85a70d1a42741658773149a28741448eac97072744141820f1fe2406404e8b8295f72bec14f4b8397060a7e193829e9fe30d1452e4a2d9fe2413481749dd892218724e4ca2d13920d044ee50758aba0822606c33118190c0614a8b54853f1cac39887730eb60c0414f822683a7190c0e9425f8a1a097a7f1c1c904e53f462fc84f884bf00ec0d5425b84be0bfc12d4fc7827641447be46098c1217e40d94fc38a06187a7d5c4b11e293e9630486889cff0ca4085815a867f0cfc73f4f0d8026002c0544ea58a063a9271cc34f1f8538ce2938662981b1c4c3f7815b054a20da540c5030c311ffe50e82e913dd1d9e30484ea8d47006c00880a88beb010401f82b28be318ac3188a80858717d426585f0836716b478640fb9c660cd43488c0d036605d40a7834f1c1226c404e8fc71f5628743b380fb1bb61ffc18b82911f8a2cec52682c30dbe3e947e8801e858706cc4d88e330d9e29745a68e390ff903ee52b81b3136202746068e330d22181c30986a30dbe4064398878b0966053c466906d01f60ebc2c382c28ecf30340ba8fc7036626c404e834f1c660cd4348814f1c124064398875b0ece1acc6ed86b10ffe11bc2bd829104523f140c38fe302e11d9e71987a1148630343038a5920da1d9a7e3c1b3136202746068175069e38cc19a8691029e3824143907512e605d450e908f03660a1c4d8809d181a0d3c0a78e33066a1a443038fc70ffd41d614790751eae407c3ff5093808e0aca846c335203e41f615b8045056941d614781cb186a0b7c0b6852d04ed41c60ce9074a0b312841a38168a0ab0cd430984910d6d40f601b88cea0430d1c82c500d9f0e09f27cec52d1f3a007a804c1e1180540061fb80a101d138ce0d98e329ffb3e1c13b4ff389ca137c32f4feb84363fe213ac183030209d27cdc0d31f353fa61da8e4a8383034c1398ff903813f5e28685929c6726c47198a5a9c1b0a3c30585fb1c193d5e34b8f569fa716bc2da84ea9fa302b47fc4fc7862e3f0e06a88cd1f8314c403382729f570a3c83b4f9b84ee40840e4801e9f071a547c1453184f209cc2988f749e6f0d4c25986cd088a23ba5edcfe917b6036406e8c5c9e4310442454ecd87d20ed47e04ead8696426a6acc4a1068e378c6ef8d589c930acc28882b682df05bc07d4e3f851e3ab234dc5830d353806101820b00ba))) (q (q (ReplayFast.packedGroup 6 0x29240ec835f17f209a48064a93916a302a4d8c8b50422141428085070cf631444d889b7152627d41748a230c92294c2258a4921ae2fb41518c0e9363141c2828211116a31444d88c0b981627d41748a231917192461549b18a0e26c45f64c5183ca0e346834c0b8a0e19ec8334a578ab20a1c14282150ab21404283889b07ae430c12549e5806a06524d8c98d0ab21404283858721aa07646058d39219230aa45ac211131a141428085070cf619f457182270e3a1abc24788b5135a114c4d848b5916a27ac0c4c189039d22d62c3835f1a32114c4f24211931a156428085070aae19f41088a3d12da2b8c113871d13d228cc4d5810b031202942c38ca9116a3142108c98d0ab2141428085070aae19ec293867d14ae188c4f490c70c8628fc108892916d21ff438987ef0d3a322c5194211947e136409a88cd139616e41428210a18f25b44f482e9142d295e8448a330b06431a4c6c557147219f433d85070a0a15642ab8a5721a6419c86790e1131a112c87250e18c9225942198f8719d20b146a450d3a1c219ec2838a57057219f41c6841721a543968448986a1c3141c52b90891489295e4f88557147219f433d85570a0e141452b90e1085e0ba450f864921ca052c86750e5885e0e340a590dea1c315644ba4a578cfa19ec2ab85010a0a295c5308a450bd6438252bc2270d5e123c52b8a3908a62912871c403000943861af8da0a19f433c60c50dfa1be07645fa50df8fe22c12600c7f1180143762408473085126fe2c589bea1b711e426250d99b5a105c6c743ed87ea0fb447850c7a18e373286bc14b085d43560f28d0ca1a7052c6184c8b991610ba868c4991601433e0f28d1ca19b00141518db69ab734c40ec8d5aa1971fc4864c6491f0d1dfe20b877ea18f105c6ce494d8b0e2532862ceb90585430e18483050ab2155c1ec900d04fa19243f850c1891a37aa78dd02d0b221a5c78d50bd925e42de7a181688e170a3c38550018c0e40027f5c3471f992726194815a8e3b0cdc4e445af80621c72066c0cd1fd508762d7821c863b0c74057857b0616092285ac02700092a5e13a8a96a1630d044e250ad92f6257c7768908a083045c82050ab860a0b827d1c32d1f4542a60d082b29d53043c75450a78932126c24b89408fcf02f43f345659a4a1592850c47d090e0fa284dc7a7096d423e0348380a0ff14dc27547c7830a1f1a83bc42d0856185413247c7862e0a4c3e3504d843e15e215dc2bb06d9412e26b8380a05f1204239842ca02b1c4c6f35001866a1ada479c8f310052c0658084b69fe328fc2298a4a8ebb0d2c3ae4fad861e0c1415a4fa786f62c4c3f84fa3866226da27cc29309f138fe0a78e3e9d5310447544f79827630d27aec38d060522a61f683f511513d6672a836b1d02143c15c4d35980e077c69a4f238a06141c15a4a838c5618c45284a7f813e23aa15dc049057529de53f844f08aa29da53fca83089229fa692c17f1a493bde0ce804a9d9f0cfc4344eb59712244a756c28f069a0b72754c2911f4d39e678e82769c2b395470a44f98c0213e270ac42b056210a206bc00d0016035a703c2b9056e0ccc0d44dfb86663d626f3cb89136934de511833f14a534960c082009a031c4c5c44c8f8a163b3a606c22b1813098c0a64bf780be00ec0444bf18d260a3c77b4beb9ec238c25c6c0590df514965c681eb03c214925c6cb8d03b207942924b8d9a02077c5f84b8382da053215dc3330086011c15d41a38346140c5494afb95f634dc0f58bf695f7077c0f08c08945b28b452884551481018e087811301a50186030806318692b0e19f88d6951b0f4472548f38ef212da476c8f311f211644764a5994b2291c2298a3a94bb242449982ed1241296622c8455146528b62278449148d28ae15b85d11c92412a50ece7f0ecf3d0c19f45f98bf21d9a508c3ef17d5283e24884af1d061abc7168e8d060a16c436542278922089a0e7c0a50b0e073c5c44a0d814a161c5164a0589223a3435949fb989e39e43fe49ef8a1240542c849e5831227ba0a1c0d918e9005600a814287b70f6c6b949dd8b8235ca07cc2d501f1274601b8eca802b006400a80d68baf175c24549c98b1e180c358420384060804043855e8fff0a8c1508cb681f303e42ec829a8ebf142430f4301825e0c0207dc60d0e15031e0ba80c701f61d7c3ff41d1813e07444cd4973868a3de2436c2551a811d962548b748e5f104407f831b09151a962998ea88be30d240df834709422d546f382de88830cdc2fb86b281eb0cdc19140c781ea031c19b84408b4b14342c840f581ea05d229dc01b002e035a0c5c34d095e10c42d586cc8257169429d85c881eb03ec4f78329133611043af80f514ae287407d818b0d9e04aa0c5c7310dea0d4c349814f1c1202c42ce83f70b8e062c2bd8a590d62180c5c645d58c823c52220ca5b1a76295a218c4af09d619342d886cc81eb03d452e42ad8bb6104414d40f592e603d40ba429984fe06fc1a48c8e844309fc0df83491c2907066088c6701be35ca0c3c68704421a2207ac0c7030e03d419b8325060e41dc06a834f1c7a167459d80fb053228447ae8a0e81eb053c0c3834f018e08540e08691064603d413f80fb0dbe17542c7904501aa38f413984410bb22cec6c582990be227920e0c187069e031c13f81c104b2035471e856d119a) (ReplayFast.packedGroup 6 0x1f4c3328ea78db22ed25bcc1d703f62d5c7aa87531dfe3a145bc829d0cde1f4a742c1fb16ae014c0eb8233159a008c03980d901be2b941ec8b9c8f3b333c585838703ae1e743b68e8516b613bc2dd83971d4d3a163b6866d0a360e1c0eb80531eaa1d4c6f88eff0f7234e43e9829d1d0a37345c74e858eda075c5bc823315a2008c7c88073072a03645d083d915d134665a98f8b16a11e765858ccf070e075c742876d1a3213bc3ce8b5a9a3319b428d85490f7237c475383951eaa34645ae4ea78a3619b42a48ea71d73014c1174ea78f7e3bfc3dc816316220b2421c8f0a9d0b19b428d876d0f3a2d6c5888b5d09de17040288d190a9a1efc77f8dcd099534661c784ca8edb1a5c348876c8f3b014c7608df10f721d4c77f866d0a361f4c14e8397045e01e47c88f2709da00840d6823504662b42265c52f191634621c3c1fb15fa2aa454c8a910cda0e1c2658e0f0a5e2aba265c1d71e0e37c43dc87510f3a0b1c336851d0a92132c7954e0f8d2e1a442dd8aad0edb08d47eb438783ae3c1c6f887b90a3a2bf434b869502fe322c55084f30eda15241c38aa509d6143455685bb1abb0f5c5574b0b999e07ec18d831505ba2bf40eb86950d262c2c5548a9915222acc28e8ee50a6637c4645865b0f722a843328e9896171a5c243832108fa11d40bf8b0b16ae2c445b080510a661a94645851116a22d7c7078dcc9617014c6ae85170a662ec45918ee50ea637c477f87b9072e2c2a6e6c38f1e11357602986970d2a1a4c0bf8c8b09d613b42888d5d1d0a3a9c6e686629d4f2c8c5e686730df5373628e80530d2a11f43498483088e196c33286fb0a9a2c5c5908dcd0f753a166ae8b8b0ae22eba707c6fd1b9b38ac59e4d5d872e0e345c54b0b9f2201e474d8ad5004a2f341199023161534e627785bb0a91333e57e82090a5205fc57e82090a0e383a57ec1f915fa333c69c853319160e2c5b34d3983de05246678afd03f200ec0eb817f1a720e445b54d5b87160e445c34d398706017c23e8483088e0e0426b8517063e121c18d83d9029603fc00f809704ca0e2c5ca8b1716a22bfc21c87249a330f5c5c34ccf83f207f45b74afd83fa07e45b78ccf03f207bc0eb8afc969f14cc222866295fb37c45a7851d1dca2c5468c8b7f0cda00ec57e8b670a2634c61ce836e95fb01ec0a38afc9a3337c47728b150d2e121c190847d08ea05fc29984330d4a322c1d0850d16ce2dac1e18b72999f07e40f781fd03ae05fc3dc8b6f169e333c5bf851d1d362dec34b80c10cee2d9c2a78f271e222dcc29683a716ee16fc5b54ccf8a3a19b42a7854d1e4e13cc5b98b6719160e9c5b585bf195314bc5bb4c8b8d2e1a540bf851309d5314602e803b03de0222480c50f218107561f9858303a917ce2c3858b120113ee20b84fb0be5303e28e854c980319ec77146338a3a18ca45aca8d0fe1226e2d38cf48df30ff405e86f8865f0cbc2c281d48df3126c37c42118ace084429385628f5b0cd42478fec89a31c4c3f78e85106d065601884fd0329064633d867d0cca0e0c45a81d71802226c268819103fa07dc6a98d491aba341420b80350fc230ac3a2843518a1064645a867d0cf60e0c60084d103221eb40eb8665071a300c6078c310fe22fd420b8435006a1f843a28c519c8e117c25a84028f5b35240fa8d6689a3199433e867b116a30040eb83830a4e13446d08d6703fe094c60c8d1d004e10cc5e182c519d113461c184330cfa22d41c68c5109a207f43d64c518cfa19ec45a838d186207fc6c444d18cca19f445a8417071a075c62882a309a22fa40ff8ce498a319f445a8bf503fe345244dc1d707060fac0c881fd03ee30ac219843518a20e146d08d1d113633a43b482c500b2058c7538bc298a30e146a44c01870610cc6004c0f83fa07c460147ad83f63042268c2c505e21da42688df10f5913463b587691d8a37c42684c0b86320c4c16e4c019ebe2fe60238b05807a053200ac16d0029295e15082a3199d263620d8958916b018c29383830ac506460c88c19070a308a0c8c393071a3652031c5ef00c608444c685590a0a141c2ab867b0a4e19f433284331856064432490a5116a0e14002803520be2f0c6db48b587de36520c8c19114ae17ba0c8c0630a0a1404283867b0cfa2c143b58e4f032234c46ce87d71b9906462ac85ef0cfa19ec27685070a0a08440318b050ed6393c6b383850321226e6d08d1d19d222d46a441919a2a00d40c8819318ce226c8664b058a4e15642f78c2b0c9242942ab843300c6141c33d867d0cca35046728d151b1222d616282a305e113462f984d11f6d1f5e01a87e08bdf018c108898d0ab2141428085070aae13b433d867d0cca22d42f787d718622fd4549c035082e0a8c86287e08faf19f433d84ed0aae141c2828559131a08440318501116a30642f7c38d1a3a368433280270546064c5e187410e8a0afc6f887d70bde13442198f871a923edc67449b19d72064a45ac583185a0e346ce40638422156428285070aae149c33e8063219e0e3486f8bf50c920764582806b1ee9018e031898d0b06156428085070a4e19f46ad805d19163dd2031ca93136222d410885590a0a141c2ab84dd0cf619f44748285050e01c4031864914a6112c524908913ea2fd40ec82a31801018e10a88e900e2288c17489f505723eb48448bf500c6)) (q (ReplayFast.packedGroup 6 0x99c2888ae5175e013c2b8438783762dbc161c2c3070e132c5c8438785862afc1c38ad51ab9152e0f180530c650e1e1618abf00f60f5c11880290cee05fc34a869709de0e1c2758511178e1dfc25a86910d261b745e543878a6e14cc5ae8eb917910b0e55f807b09de14e411885bb0a322b541618b67153a42fc014861b0a9638ac3df8eff11421e5464e87b316f50b0e55f8ad50a3201ec2dd82c30c3638ac2f1807b09de08c40bf81eb0a961ee43df8df11dfe20cc5c985110a2e0e1c31b8b5090670f24118802903d61e5464e8dcd009e1ecc569804115d51ece000817f0a223bd43d945e3957e01ec2dd851915aa0b0c30d856b000213bc34881eb1326177c2418475085220cc2f1461b8a3216ec27782310f7607ac2a542c380f613bc1188e6f154201ec000847509063b141e48a8904660ea430d8511053a2ac433b8417058610a44df4ad580020e823d9c51715ed01ee0dd879d07ae000456a876d171e2ee428c83a1155a00a43d98b8f046200040558bbd1dea08fc583866500f502ae78f8e1b01551ece3b680010f660e861d08bf695ab16945b94ac9863e0c5439b9050957f2afc56a8ba0957f2b745c383c9157e2b2256ecb87015a2b2456e86970d223f5a56ec3c917412b563b68b6a957f08cc5b54abb878e2b1a552c001177a0a0456945a58d2e1a442d24a8b80020f0c1e28a31960e0a0455d423f8a2208fa417ce8716cd178e41785e3130d28a611980ac90b3260c4be85eb12ad1fa65ab8623062a0c6c16f81df058e25923eac6970d2609a47c2429f853e2ab23d9c1eb15591e765d5876d16dd18de0ef8f54847f000434a86911dea08fc30b429f8eda2a72118c383000208c45fb829e846308c40dd8383072e39545c5462f971e16663b68b6687130b1c4b3429f84620e0c72a8aa084630e2c0dd838300020e345fb8aa880032bf400081f1046214dc645829f07160e34554429f95420e5c5c54231853e16641c4800103da07c40eb817f0a2e143428882308a2701446e6423196de08c45b9851316d508c60148b7b0ce6153c11887ba8a2716ec1eb8b76853f0a7c000817f0a25166600081ed0b3214dc64583948a27144c28b4599800207b42cc850d16e51666000817f0a2f1a5c34a907e872b0f0c5b34389800207b457e8a9c853f00040f68b66845f1a5434985350cb1082634a869316b106b61c88aa4815719c474c40498ce22e4a000cafd035a000405581bb04122d5c1178665053e2ec428b80490b320e541c48b028b33075c5d88f550ea63bfc1198acd004639541c18c9c8a2f0a7c5c5802903ae2ec47aa87531dfe014c1c68078872b408c34243898f661f4c5d7829d20250a7e23e829f02fe11d434b848706421a9214fc4d70a262e2c02981d70d2e1a543498433088a0e0c33182bf053e18d40da8521049e16e45d6429f80523bc2117c00103761a443498ea6837705fc283801481831a4c36c40ab80022bf455481fb1539005634b8695053d00060d68afd03ae0c5418d8539041208bc0dd8a991542147427980c10002015c545838905be2acc33682c7002a152470783e7155d005657e8ab309e614740eb86950d221eec3dc8e2b1be23dcc0db824f002a10d431b85cd071601ec5588363151e14443ce4041808202aa1c4cafd0d2e121c190847d08ea05fc35283d90a1a2a941e18aac81832bf428e81d70d2a1a4c06087b91be23b0431a8ab3057e2d3a0ddc677045e2bf429c8209035a075c0bf838916a2014c28e81bb1eaa37c43dc8599072a2e1c1eb8b911a72145a2ccc51d1e4e145e3b68b8e83771a543498b95070e1114299843309da198c1c182bf03750e2633b8afd0a7208240eb84f3071e0e2471587bb0a9e153460785190eda2d745ad83d70b822d4a1c4c1d70cee145c1c784f307123bfc3df8c0f0b310e260eb86770a2e0e242cccb3d16bd145e1c784f30052075c34b86950d22144428b851b0a9a1eec3dc87bf1c5637c477f8f451eaa105430f819d032e16645ad83c900f22afc0278ed515b9145e288838f09e61a5c2438695064211f423a817f09d61a9428b854d0f7e3bfc317479d882a0ac430f462f96c20e260298dcc870f1a5c243832108fa11d43528b94846f1f547a2422f9916145c2898afd0a7208240eb8697090e0c8423e831508ea1a4c18d817f045e2a640bc86a50a5e0b7c5598aaf0cda0b1c707876d1462216455684ef0ad634e43dd8f770c5e0df4514422f846e075c57e8539041208bc2898697090e0c8423e847502fe1a943b68b5b0006014c1cb87e8846f075c57e8539041208bc0d68c8b0a5e11f4289817f08ea1a5c24383210d4a01a42778517071219b41c3854916ba1ee43df856b072e1f0c77f8f9100fa2afc7b78b5301ba2b740b682371dad0e262778c8b0a2e2d845e48053072e19dc79386330f7e095477f8aed1f222b54119808f19fd0e1e3368f051ea908be3b68c8b0a261a5c243832108fa11d40bf86a50a5e08bc5e485bb000508be645852f070e2ee45ae84ef00a60e5c11743878a260d742dd85bf1a322e847aa8f6f0ea62b4477f8023072e32720d6cccf03f6075c58583870f3a2d5c0298f550e9a1d4c77f8b7917160d5c014807900e60e245ce8ee3053a3c1c742852302f2404c0d68baf09da14342e68bab1eee15ac1eb8bac9e0f010456680d907b22b92771c6910d26) (q (ReplayFast.packedGroup 6 0xe26020800116962adc0f28b63040e0e2211fc07b176a01cc02080011696084455b830d06362f3c15a82a3072e27fa03dc073008200045a58211156e0794186831b00f62f444218bcf056a1a0c15185cd10a21f4c11f8b631732141428b48438a06005403d8bd104222adc039804100022d2c0c08b63058e1f4c42b82a1071a2c346ff8b9880f701cc0008b4b0d2e1a54186831b0a4e17d4031867b032213ac5e782b50546213a020c665008217d43378bd080e7210c0208211156e210c5da80730302145c0008b4b004e079415f807b179e143c5cc838f0fe204ec5938b390375228e73182f2908701cc0c0851700022d2c1088ab703ca009c2818505179e2e643f087471ca62cf2039c31506360b7c21982dc802f0c5418d801700d601a416e401780d6013400b8697090e0c8423e847516c601cc5e8806904121a9459380630d12143c1628bb510422e62039c06900022d2c1088ab703ca009c5b1804d1d821d4c77f82c700e60dfc5938b63009a00045a5802702ee0c7c23e831500ca2bbc0b880dd174e0f5c5e5827d04aa210c48a89c7023e02d4376421184222e122fac6950d2642ba108c001169617d41088abf158e2d8c45181ff176a147433b838b17320f5c1d38bcb178a2b5469c48a380be2afc0008b4b061a0c6c12e88a301112b1e55f800116960c3418d903d03e6233c451cad900722c3415982a1013e228a55fc5f500022afc5a542118bea00045a58211157f075c85981d916c640f402e880f1e622afa108c00116960c3418d821116c607cc4678039161a0acc7bd4211835e2b745da81ff15a608445e8482b89ae19622fac001158e20ac8598bb50bea2f4428d8acc8beb2e9c34b869515ba2d8c0c0903d0a6a13ac56c85f50a160f145cc4add80022d2c27a851d0cee153456ac7bb0f72393c6f88b371dca2c340a38b26959b00045a584f50cee15343dd8e4f166e052c586482b958e00045a586970d2a0c3423a86910636120c0ff8acd16c607644158ad317a2149c27585031e4614145e7842910b12b4e18a831b0c460b7c7504acda07a203c2fa4ac7974e2b1c1c28b98958f2e9c41c839117692afe5cc8bc507922b622facbc5174e0f1c56c431d849209140478e4280c30d2410a828f0e0e0b3c0a9831d0bea007c0308fe295770c5c18482b28bdf159c29385ef0ac52a9636f87a09517129c3634a318932313a514c3fd11370d1444d486d992221b46c34a0d893218ba4d8d09703b607a46ab47cd9a1207643e6498d844a35aa450c09f18b920ce0008b35082e2d1a339c31f106519b633686730cd2371a336cdd30cda3712419c001048920be1968a0c8f9f150463c477990061de45b843ed87e60fb23d9cd010f4d1e7619b8e2c8f2b0d4c13d47859bc60cfa126c00104991dfe1a58e248edb39c42c187f30f160f3a37cc607066a0ada347c28f069a34f2319c197057118be1fa84b68c37183473045e3891e129c36884c48b4b128c26245998cf202c22a5c5830005151e6f987e087530ea449744b9897215d2265c3430df112e604f8dca891342645c04423878a0f0c55543a98ff2414a1c3c0371f190b0e2e88f5305b6197c33186791c6d0a7e26b8488847f13f401a89b109f508c606c8072837701440138f648353184c38540c388563cbc216407b8ce62f0a03bc50906d6108c20f86a11e3612e42014075806a0d8a024c5331e21010633b8bb48003000464583771caa0006000807507d60104828806b05860122020c041009306a45b3404180ee06ec03a807b00ee012403a823100021a5c34985c109de06a45a88ca70a961ee41278df1078e2b1c1d4804109ae2b8406185b9172106a61c380778376012403a82310d2e1a540bf81a9171e2eac01483c515a208fc5dc852f09d614445de829f16b614740f1805316e6010457480dd00ee3bfc3df8e9a853f06a411f8bb9000201ac66a8b72847f06a45b981a900ea08fc5ad800120a216741f58266847f06a403a8b8f078a2b440dd8bab009200a411881e31f7a2ba40208b72835301d400082810eda16641e28ac4809306ec02481a9053e08fc2a38b73047e151c2658a2915a1132e11f84cb078a01d22a3c6970d2a05fc286876d195213aa265c6970d2a05fc5c78b910a1a0e5629784ea847f18bc28c80750b7e08c400084f3047e151c3dd8e2b078a1e541ca8aa51dea28c21cac2310a3201d42df84f3047e151c3dd8e2b1d26052c545423f8cca08fc33885a5177906a63ce804980ea01240d4807b070e2e440bf86950d2e14bc2758511172608c40008475090610a44178b5103c21f3c58b8147061a0c6c57f8e49054a2632161ccd504cf099c85041a980ea0f0c550404980ea01245508a9d03520f1454441a980ea16741f5804121410126161851900ea16f42b58231000206a42888395070e01243aa87b90f86132c57080411575132e2d4824f04aa41445a841a9807601d400081a9099608cc1ca44cb80ea2aec1c3c3c300e90b0e03a807b87862e2a03acabf058601d40dd8ad5155101d616181bb17160e1c03d81df16ae06ec000905104ce2b94027817f0a2e14445d7802904622cf43c2870500ea03645148acc80f70e1c16181bb17162afc03d802909ee06ec118800109962d5c0298c9d0ae21bf45d78e2b0a223bd41e4868f07523102265c1bb046200040bf90510a2e) (ReplayFast.packedGroup 6 0x1a4c59b82a10e8a398c36c82f10cf2161203dc14703ce01ec11f814b15e108fe33b86910d262cdc15087451cc61b641788679058e2c8a03dc67709ea016437d823f007a37fc03d423f8d221a4c1338d5a828f0004186831b165619dc0f0823f056637fc0a38b35161e13cc1c58b8c847f0004595823f02922c3a11fc51d03c2000434a8691058a01644108b351bfe143c57a86190e4a19e421c8b48818301cc000823f01822cac33b81e10a3a09a43ec8147161e0b1402c8ee510421bec6f88b3507221ee4002854907ae0e9c5a285bb168509a60008b2b03c219dc1348b0f058a3cb2134c0010cee2d1c18d830d056a14e423a8483028e10b457a841b141210cc34240c180e6005c33b826908fa03040f3823f00020c6c18682b50a721a5c243832108ea1a4434986d90dba1a1425a8efd086a0dc45af8b5305460c0c42789fd16a21a942e0850b16b50dc66078eef0f790306348869304ce356c01e814b00f501ce00b84fb018201cc0ff85670cfe0dc40a587d886e313ec060801700e607fc2b3867f08ea120c21f8505007a38d41b8443f863613ec00b80c100e607fc2b3867d0cfe10fc000830d056a11d4241842913d60c6c18a82df00020c3415a88330aca105c5af84cf1799159618d831505be2d442678b94887f000418d830d056a07fc18f831508ea1a44241852b207a4294407856304960b84282814708521f640f28b8f15a210fc20b8bbc887f02944d041e583ca162c2c189a283cb26942c38a1280e713ec00b80c100020c3423a86910636120c0f28a95087e159c2f7867f15660ad455882a30aa214ac4078563155a14142148aa1082e01cc50545519566000454a831506362a6416f84cf83b240ca21fc1f5099e2ac4294843e899f2a640008a950d2e1a5418683150636177c33a82a3056a133c2a88ab2899f188c16382df109615ac4f341e589f6030400b81e503ea075c00084cf0b2615942b88b468b270004595831f062a0c6c1c9838d000a2cd41ec83d70a0a154400a8adb04fa2d1416f8b4904aa0b1c420457180022cac0298571166a14140008b2b062a0c6c2a8801505be2d241638856899f13ec060801703ca07d40eb8027099e15942a8871f0de6164c5b046f3804e154438f800106360c3415a866f0de60a8c3e9471f96be2f3464e88fb0c6d154618a831b08660b742a846f396be0a8c181884f16a2141400a45938fc21d0c64e456589f6005c34886930cfe1b62267c4fb0182005c34886930db214a421f81e503ea1a5c34a847d08ea120c33e8559002a3afc0088e69086a111c2678371028a10b2267c38d17262e5438f8b5083cb159c33f85650b260e4c000831b061a0ad423a84831ee2133c21481e50d2225fc4c188590b062ef22c9c0011ee2133c59a83c31685159600086910d26159413380048acb3dc40f285670cfe1a44349826717463d745c340c189f6164c3488695002e15943f4847509060304413850508522dec3798a9d16ce105c1c689f8904f1a5434b8827002a138c2b148279a4a15aa060c6910182005a2b2c0010d2e1a54186831b056a3c8c33f856509d614ac10085668acb138c2b246f380022cc41518b7a8b2713ec00b80010d2a0c3418a8691063605240a582b30b2600dc11c82dd0aa21bcc3ec87e98cfe2a02379c48308fa111c000831b061a0acc18a831b05ba2c545bf82c90872278a2c9c00106360c341598697063e11d434884830486164c2fa883908561bcc28187d9133e26841af8b9308362bfa3ecc0010fb11bce34886970b261bca3ecc7d9168e0a9457a46f38d221a54000831b061a0acc24184750856187c37988330fb2267c4d289a306be160c5c747d985462c22379c83f0029164e28085928beb00045988ac5044a2dca2c2c2c916c115ae2aa8f6c8aa319f42fa44fb96de000459f80170d2e0c7c34a83150d260c6c27d8aa903ca009c2a8820716ae014c2b586f317620b7c1638ec1104e25ac3a68e4f0fc22ebc2c284eb0a5e2eb41c98b9d0fd2169c4a783d904f91616348896900022cfc01384ed0a123a7c5d5858512c91bce5ab8001167e009c0f28695062a1a4c18d84330a662c6c16e82c50cb6199433c8bc3175d15ae00b84fb0aa22d5c0008207167e2aa40f2831506362b4c5d8843316360b747e7455180022cfc554802703ca1a4434981810aa22c6c2b581bb0dfa393c13387e1173a2ebc28b850f0a122e2c1e18baa8ad72aa41348393173915460c08001167e2aa401381e502ee0c3418d84330a2e2ec4276866f0aa20e345c5850f0a161f5415a8baf0d0a2eac5d682a30fc21734429851f0ad640fa2a8cbb10cde000459f830d063615445c5850f056a2ebc34282a313fd15460008b3f03ca3e540a28b0289f7000459f8017061a0c6c134814b02920acc58182a109f608460f98e87042113ee58d831506360b745ab82c513c10e2633a8bc284d31a44349826789861b7211fc00109ea13c45a341ad872e06b2108c26720a101ee23a84830aa101ce2e684fd0cce13ec3ec86f3140e16144f240418a1e145a00bc0011696084455b81e5002e01cc020807b176a13d411f820908662c9c1cb805103761bec77f8b630f7e3b44865854d041614641348bca847f01ec5e8868700f62ed4039804104222adc000823f0712060428b8f8706f614241058269072e2f145e585bb14dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202c00e887f1a7621d2054c6d30f2900760b9881d109a1b541d3801d094e057c13d86cb0b3a15ac2f183eb0daa1ce439d87130dea1534113825b0af6145a00ec3a7109a1a44008801d02fe006c40581a71fb60cdc30280a91c12046404f8ab905422af20d3c80b0302060c16f888309420d1c41e8855065202740d3872b1bc6377c82c902112e60b24059846b1089069e008854d02ae04040d342df8022202c36a8181030a0b7416f81450292069c2a880110036029c0c0817f050e159429284cf105a042c61d4565891e138c26e83a10ac5154636a848f09ce13740c0817f040e19ec2ca86ae874f213400e80110daa0c141d281190daa0c141d283a70aa215942b5cecf10a915961a488691016415c42245518e721c4c2a643a78daa123c1828e2d074a128c262854d0e56378c1d3454d9cfe218a1d3c1810a920cec26e80110e621bd41d388551106218c250810b02d20b142008373195a0d7c42f454982763df21d3c3eb0af619041d386870b3a145e29c85c510e9069e36a848f044e18142178689085a069c86d45138956175227dc2a11cca2cda27ac6df1c5913ce18282dc899f027441144878c263ea223dc5f3117a160c46040e781ce11ec25b447d83d62fb2230c61b1caa422222dc5031c611106328864b09d510fe24d87e6885319042fb8303074f12ac36343a188023d9a1cac48f09461314113860521823914023883086e31b4419a86b2862b129c24786c903ca1b2a181c5b113750a8e01381db00a61d3c31a42698a4e1764275426785920b1469f425999c60b1c66c423f810a020400f42318d6611bc23b86c91c122542016c08f007e00b203ec38d00f9084619b84410e3a38b42c684ea83cb14b4716856d0d69057e3218b4080eb13fc0af8eaf00e906ee2b68394835b174c73a861e831f013c011823081830c6c348830d00020acc30f40ab8ba219e432f407b895e0ed42d583e880ef197c5f8865880e7143c35b4067807a34c2020c1f90741006601e836c802f01cc33b80ab03ae005c03b80730a72006402090cb0d0901060c080408033005c0008695061a1a4418d80190a1e37fc15986188033005c03d800106360c3415a89ff0fb2011c03b8181003203040338dec818301ec000831b061a0ad44ff80ab062a030417082e9144d030603d847d00020c6c18682b513fe1f64080869114e61a4c53a80ab03ae01dc241822f20a223340c789388033005c03d800106360c3415a89ff0fb2011c080869114e61a4c53a8077030211f418a84830032051434f8939018208bc0c7cb750e5624ba060c31500f611f43498a750636120c22382e114da3bb451340ab802e01dc0c085170a1e01ec039867700020c6c18682b50a7202ac34289ff0fb2120c3f8847d028a111a055c073002e01dc0c085170a1e19dc000831b061a0ad428587f100f611f43488693090610cc0558957140227fc501864906f6233412c891d133e2dd43f687a2815710cc3f881810a2e143c28580ab01821efc77f818f05462c820c7c7d902be0a8c0a58ab082bf009c42d40c18302145c276854d0a320a8c5e387d516f502ae00084350d222d0c5a380ab08c21e5c3df8755168a1f5459840ab8bd628f200bc07b00ee01cc00b800102be2cd459880010cee1fc421a81810a2e030454a81eb005202ac2a787bd0f7e391c77f84631b9a01f402783f520722b6a055c0010faa2d1428c85bb01562d0c2848b4682bf01dc0c0851700f601cc00b86910d26063c060815f0faa06b45c885bf04ce2e1a0d6c1e70cee13b40d682c10e8e393c77f87bb1d323e3c28c8aaf1792144c2198b1e835b1a441118597035a0f642c38bb90b7e2e820d6c48708fa1a44349826707d1057e0c085170182079c33b84ed0d22153c3dd87bf1c56393c77f8b3714e206b401a80750582057c0c941ad95422bfc0dd8145162d063e03b87f10a6e01ec0c080730a72000434b847d062a1a4434984830cee079c0c7820b1f0e41444c18985130240ac324890b0d0a2dd470685f90fda255c34e897c831f01cc0f3867700ee060428b87f100f6005c000831f061a063c5b38b7b0a1206b4122860b137a02b42fa41ad806a19dc21a84ed0d221a4c0d6859b082a0d8c3c08e4708b612d436b41ad8cf2120c23e847e831f000418684750636120c2ef82a306060ad421489f90836052c57f407b80ee01cc00b807b072e0e2c55080c116cd01ee00b807300ee0e441cb807b031e06b41088b6a831f0f5c55780c116ed01ee0c085170a160e5c03d8aad01822dca03dc51907220e5c03d85df0cee000418d830d056a13c4348823f152a079c1518d390f76393c0c7822303c908fe060823f16d501ee1c8839700f6060428b823f1746143c6ad423f80020c7c06087f10a6e14e418a8ac90e6e380418a86910d260c6c26190490dad0306348869304ce084203dc18115620e2c0208aa080ef01cc29c801700020c7c190830d0636030403d8207047e06b41b88269072e2a54558838b1542143c6ff807704ca0acc5478aad1512092c1508225128d0dc61cb8a9884d3000418d830d0bbe0ad429c820701820c541cb8a950546154421982dd15220b144a9423f80e614e4000807b040e25b4060c00103ce0784595407b80e6005c060814900f5051e33c859b1dc210aa03dc14703ce01ec5888677047e052c57b423f8d22) (ReplayFast.packedGroup 6 0xbf41a9814f06b22cec15483751112208c40943599082056c22a886482b7056c43d42fd82b6210c4498841089e116444783751115056e421888506ae15340ad880d1081056e1ab85130912210440d835b06b212ac38b82fd0d161e9c389815b0ae51a2e42084b716e20fd440b44ab90821cac3d2815b09551226420835b06b21a2c1988845104e125c38b872b0f4a1fb424448458a260d5a40dc49710d515ce4cd881a89572dc4448430b80ce053200dc4ab060a0c2c3659029003515b6255840909221a443578e2d0c1e0c14185801b0ae61b2a23cc50f06d5056e30284910d9e06041138305064a056c080842f085a142c23c86c90d9615b4374435786ae05d2421c84106b60d6424c90270f4e2dc450688168c8b191431d81dc8ecb10243b2484186ae21c241fc56f1c59207e2c786b68f6f0ed42c687b68a2704dc289481581060c0403f801e8a2f190428b88ee901b21ac22488648f1b0d4c59d47579f321bea25cc6d11c6d0d5e40a8757110a0d5c1ac880d02e6027c25c881f079622043c686d10e2a38dc4238877107b02f456f4815902a21841f8880c8eaf1a3440a886102e6203440f83f109420d5c1ad8359013e1d5a25cc35706b212e241dc4a31e2920ce21c8b6890630dbc273482d86da0dac005904a90530dac72d850f0d5d2096189830b01e920661a880f4902b20540b9881e902b100441288150bc6221240ac825091e0e841ba88250daa20a4250868d06b60d6437587fd10323fac40a48298d1a12841ab835b06b2027c38b878707960fdc43b47578eae0f2a412c8251101209e4468d3b1029209640688239a7621da410c4ff071a08da381c28f1c9218f4381481d8de605c2407cc2703be355a2b2c09f0aca1f9a405ca0d0f93389c24a45c98b921f247fd406580ca39a23f4c48f0d6d1f660ec8ec08fab09fc57c47d3861e382a3bcc77914611ee63698a8a8f470ff480d4193854e064a3cbc5cd0cce3caa0c9d0950325069e284856f03b9006e00d81a6805b006c016423f803608fa181c01b0605110600d84408377006c0dd41e580360792108c01b042110a600d842881eb006c07a40618036018218ec01b0639012600d8048802b006c00a45d78036175a3c7c01b20611e0600d8a048eab006c50745f9803617e2130c01b04c1080e00d82028317006c0c542e780360b9a16fc01b05bd1d3e00d8fd28367006c0d94609803618223a1c01b153d1c7e00d8d208577006c15d4709803641ea34fc01b0d3d034e00d80d28df7006c79a46f380363f12326c01b0c991ad600d86b48dd3006c4a8463d803618f236bc01b1c751b1e00d901e8d77006c7f244eb80363a320eec01b09d5007e00d801e81e7106c01880f283b7340c0ee8d5503b630920eec1e903ba2ffa352c3350c391a8e0ec8d568d3b2f641128c2c83c726c484b8d0503c634b233ec4b50ce73efc0ba401b803621d44058d3b10fd122624484b6865f0ff4197461988020fa200dc01b101517d61a7801c808b2df4022842e82ab10841b481548be71b5477945d583423eba02ec05d0076144412645c581da015437145ab80aa023437445a58d421df22cac295200903ce07680f28b27018c7d24237805208da266c029071a13322c2c0ed059204a22b8c98d18b909d61a4827481831a5406042c38a6a0b0a2b5c0b317b514ee000878e89d312342d24269891a0e820c2c18504d1139e2468e4483530cd40d444e389fe279226ec50318010656153819482bf1b4c0af4431861a19ca18ac00116610b9e29a8f9c84eb09d47cd42df8692383215dc4a91d99099e72d82ba84070d342184011802242320d1c5010345069e25584410d91060e14b85dc83031b3c1d2417f852a04bc76f40f58da20c5200ec69101e9006e00e869100360cdc0bf87fb1c1105fe0c0801b066e060c0bf84dd069e0b7c1fa86a3049615ec441884510ea126468b418180360cdc13384dc8037004400d80a709ba0b9c133809f066a0d4c16f81a70302060c10183f501ca02cc751828289bb00740ba42e785be20f444188752032126438987a716e10b7e00e886e84071c3c3898203203220ea101c6bb0e1d069e10181a702960b7c173809f030205fc62581d918a90b9e0bf8823104a028462582a118750b7e0c2817f1c99069e101809f05be20a200ec2e7013e1a8c633887505ce1a8c247801d1c5a0cdc41e809d177d00760d383370039069e27384dd0b29007600e82e70d4615ec27384dd0b2a09fc04f8845034e099c40e853b09d1007600e887910ea0b9c35184e309ba15844148541013e31e2274c0bd187101d61c6807485cf05cc25d86d1003a138c2748879110620741a3857105ce2da4401873d20b2046c2c2865b0ad63c54431837508ae217a2c2c181030a3b7a173c181030a188c315862910aa21a409d834905cd069e04f81a710e900763d6801c8ae321144058875103a427c4414565817a1cb22a8c333056515361a986411676145e1f38f16899f400c262446b8da609ea133c14f0d260d4c70442038302138c26e826702fe080a133c70904ce19f4692818102920b8c12c885484cf1c242ae8d2503ae052c0a4818104ce19ec6728d411b1632e421c8f9284cf05fc15c868302fe06444278a571a2909661338258874f19bc68942fb9e920ad216fc18102fe31545e981db1895069e17d8882803b)) (q (ReplayFast.packedGroup 6 0x12d400b87fb06fa0dfc2d084910b26122a2d0c4b502ea18641bf837d08123bac311906d08060fb40c8845914be13942d080cb07ce1b5c6d9861f1b560e2c1cb85bb1b2a308c6d88625807a348a30fcf4d1c2210ba272c4db09ca3ca42af85911b6636ac2dd8db08c3302c41f3878c8bc312d436f86e11da60a440ba459389220ed41db84eb0dae10b21f0cf410b010a4619b8491081212a40a7878d09160ed41f08f170c9619442c084eb0d6d019e093829106ea12d40ba8409096a1e541f684031dd641b4311806703230fb42f04067832236ac1c583971b2a308c2c98066852312d40938e730a2604dc36e83370521049e1ba81268b9f234c28bc8f911a2094448241278a2e049c476451786ea12d40ba813720da049c28b83ed0b9e114c47e88f7113623222e7c8c711ea226c47845c9810637522d0c78d1626196a0a1c1511e41049e1ba812682630cdc301881e824f296425a813102ea41b409b837d024e192481586c11f8e15f420786830ab2084430f412787da12d4201813102ea1e545d285c9092612d420183ed02ea04dc677906d02c22e9400b843506f6354c0938db90b9e10f43d88cc70f062e7c0a58142824f016429182cd024e1c9c3a9863503ae1682098c4b5080605d483681370a2e1b7419b861916261924815834b20923f1c1f380cb0262103c1be871f062e16040cc80831812092a30cc4b502ea1fec09b85170dba172609b851720da0fb430c86230b9217862f08a3e8c330cdc09b851707da08b42be8eeb02620df4207829b0b021adc30181dd043215e4835859d067633d47f845cf8b9e172622985c91495173e2e785e18932386458045cf9406042c53545c9893212dc3d28ddf09961af22e3c343118916d66398c2101b2325a2d1c37b040e0a122d0c2851ae5167e2cf89f314ca17ac523459f9dd227d42f289ea8afb11c47d84243842a09fc121453d9046203a26ac097045a0ee432244cb868a42c2203c5530aae077217cc34f10390a66207844685233eac1488e888287308c0a18c988523163c2c68644851b04ec7d942378b1e1872109c295003907261f988fe8177090c12385011b5d02de3958494801303b409481070011028655d8fc9057101be10e84ea802308dc496829111c2293c1fb80b70b8a00444d780a10b0e01bc5288b890fb61cc4059878b0dea0f341d784a50b8e28442ce82f880df293c47085c5016e0a4411b892d002226bc2c380a107ee123c36a87ad13da125439887110f1603a41e783a1071a28d2008ca4f066e206452a84a1068e08541fb848f080e29440088e2d0af6385c2ce809f0e5a02cc0378349053209f413c89710f5608ec3e7406f94aa286c32e8a8301763202008c337103229541fb840714a20d1c3468215044612941278867091e027c39680b3017202d42658349053225c42a085c90b3a168c13e81cb0b3e072400889ed0652125439587311bbe1c4437a8b6901d214f4312806f0f361dd43768213051a1dca008c3490d221c1c14782cf02a6121400f87b70021132e19b881914aa294450d865d1506130c6b8827f05da25c2203c33710322954252848f0daa1eb410883a51c5a27b42da8a410af6027c24a872d0e6202cc3c583cf079a0d7c1d782f98c3228d2148c8e1149e0fdc2e280b7091e273c11b892d0aca20bc2508817135e29542bd83371fa908de0b980b682571c7437440b7949a293c47083fd016e407425b87a70e261e946ef88e1203626bc3648a550b8a202c4cd879f13da0bdc0808cf50d7a16740958a83208e286a095c215066e181c8318fe105720adc0cb830f0522034c80640bb8476362a05bca4f11c20ff405b89af013a406480d873108ce1e2c2c383cc816f19cc47083f5149e273c05b882f135d02de4e78a4f11c2132c47085c5057a294404f80b716e228b422c845508ce04ac4f684950e621c443c586f501ca03a41e5853d01760bbc11b412b8922045c82a86130b1e1634216840b060607742998f16816f238404f88670b8a1e9c3d487130f121c4437a84950f3e266c07280e9025615f429e89ed004a0be405980bb016e1d7450d8407148241542d0857b06ba0f3a203c1050de213542f084070c4e173a15ec35309660d6a004c2bd00110d5e3678356908b18e40d945a1822e184c21745818b1e16340ee44cb949e273c265892c8a7b14f42c085ca8afb16842be85c6908729545418a1a8a6b14d433145c58b8a294a420c32902b910fe21f8de30f4a126c3174387870e3b2a413c13503a6190c807480d901a2832381c333029e0a3c09a834b0eba41ac3c78702904707ac804468f826a1a3a2b9c5731281203674787a68b8b293c69d88e08a3f147c2e685c48f8b027c40645c58b521f143ba415b82b617122d5c15b0b551b9e0ad86e6821b056c086400982b60022378c15b0de11b8e0ad86e28eeb056c3ba479b82b61e6a40dc15b1eed13560ad84d48ddb056c37646e582b61b9240bc09f0e11204e2f58e9c901b37645c040e3a0423334071472d8e5a40823d9c6d31c6d1c2605e80e50e1a1c3c6f187891c461f9a364ca55139e28a4527468b9f0601da195c32b03a915ce49f862b124512ae19b80f486b312bc1ac448986ba10ba1adc6cf0e3a0d6636486390e110bee1998197051e0bea1abc66b04210bf63d98b7082b721040ad844f10d621040ad845906ae) (ReplayFast.packedGroup 6 0x27d214dc17100ce03ec4f889f7203a0ff44798a3082e303ec46580fb02e226744f883fd0fb6406c05984970f1a27b2148c5db0535095e0418e2082e303ec4fb8257133903ee14881710696004419782bd01f6113c47342bd8696004422782bc846b1e8408b833304690af619781170696004424b84b1057a184c82a8a5f0af60ff404f84b70f4e1e2424483ce89630cbc07d84b0846b08d405044b194ca34ec52f40fb9f76045c199835301f6183430d906120c60a4c181846107321c7a197c34b145a0d2c00884970462112446f8a4514920ff46fc909a852305c4258834b0522004424b844f11ce26d452f8de1065e15ec82a8a64896305c41a58a2d05230a0c1a583530d1e09c435184b10c0e1b3c579829106b11a8e844861b1caa1a8c5be44b1802212c437cc44911bd12c624b8449135a29141978a48869712d43c6854d0696121c37083e701610d2e033854d0f1a02cc1fc834b105e11544d643f991ce26d452f828987fa1f6a0d7c84d108505c60b881af11ce211c47588e5068a218445c41af835e299c4238a63051226e20d7ca2914be113c3e781ae82e30fe44758a6307fa20bc4dc80670e06407425b87a70f521c4c38884b11bf229a43038a7f0f3e03940748101016601b437c8633061e0a144bd817100e23fd451f8afb073e34d21fcc3f900ce0044381849910ca1de44724865868a28a44328a1e87f30d140d788b910c223920d7c499145226cc1079019203606bc39583f9143e377c51c8b4d10df0dd4008486b9172194c474486587ea1d8a12bc49910c908d63099055046a421a0d7c345051e1d743bf8ae70166188c0d786bd1bde095a432c3f52035218624c85a70b0e3fda42fc44f0021211e22787ce8ec718c4868471d8c1a03ec38586890d060a4c719430b86160d62118c35304611ac665a82a1054a34348098d808c870d343218229825e08a20a0c6b10282217a358c38507220e4c60a466b8a5a0772279ce5b10c10a5618384f282230a54088840c89eb0cd480084f48bef1d8c773425b910e3eb2095c6cf0255086610c9080824b1d540c0825b060a049482e410f821e044c00f45dd8812211a1abc54110c904ae38e83370cd607bc1ab830f02563a0c2fb86b0825711c42c685810d5604ac2ee417d8a1610ba0bdc17b02fa1dca0d0c1a1003d03d619a80f490d301941f448679e861f9a366c48d0859193632686cc90cb170c1e38e0490c70f443d8486187c6092a35bc3370b1e140c35b485f9b1a0e3460d485b87b209da109c2150692084a42cc6d3202113f632087b8832713f40c948578436007a3eac7130fde1f5242ac9bf14f508c619986930d9e181c571871d0b1a08c2429c21b1039214618b8309056d213e5c488b8909b2a0c3148a20909718b44934847892240b42b6483f8b6e035479b48238b0e298240fc37d0bf120761a48eb6901f1bd47e547fb823642da3eac331217a2e040808099056e34bc12441ad835a1a122fbc5f703b91ad61fa86b48e5f027c05288c2846f102411b46f182a21cba0e4c3f503910d6e79486f082571b3c09541ef895e0d6a02ec1ef00b913ee33b84fa872b1b541ca47cf80ce00423dbc2150fa9116e33d845a835b143c0d642318d9e08c227dc1e709f5018619980608f5719d454944298d9e10a23cdc0b31e722dd23cac3350d8e1aca3c7cb89137110a630184288eeb03b42d54743814a22e21dcc3b920991bc676e81ba8ddb3e8c0ae41d586620752364c6971fd11ad61f989028bab086481b4595817202d43764097812e175412545698d221244725451589b615a2215c5810cae0b8a10bc217012d00e601e80390855060e20781828143065c050419b8336145209fc13f0b29060e3278182828f051c21646a3810e41d234fc69f082e10640a58cc28d3f36440a5841b197519ce33981e103ce3412339c6a31a59196e26b8f24855b121415645bb9c9e0632272c5d31f850ab624182ad0645134647388d708b30bac4654141872e0e2c6094067896a05d4033906d02810d2e22a8a4480cf019c1ba8a5880cf16ec033419186621342033c19100ce049e462865b11c9019e03387cb0696049c1be8458824f06441ba84e5024d064625a8190824f049c51f42f9895a04dc17c434b869616ee25a907289a313443fe44e588a616ec7f844878922121a1a5c34b09ca239446284b50322196e475861987e6226a272c4e5069712d403386df02ea1e3480b86e10f1e0d2a272c375096a064436e83f5096a019c201860720c605d40c887cb1d5204dc34f867306fa1bec187833b029641a45dd8fa70ac60aec1428afb0b3a33d44bd44598b022b8a185c60b0523018c344414180ce12d40ba830b028212d4033817506161a4c30c82910dc1099e1b5850f04cd0d2e09b8ea90d3e06848318abb0c221d0c3508fb908823c5a0c8c54d02e9050636f87a102821ad425a86df08123bac1ba86230a66100c0c8865b08b2139452f430b822e186c09b906106150506589878f06660a3c1a58141200a42a434f46b586ea0fb2339c6071d5204dc83186f9061e1a7a325c83f0d69191632a82e28c6b24ac73f891a8c4f39dc123461f946639fc4f44237866e11c420786b3046e38b22fac2150be90aa60a782a88bc335cc64880dd182116ee4068a488b43094451e4127901a28f2033c12700ce17841ba84090952))) (q (q (ReplayFast.packedGroup 6 0x2b402580b10b2e1b84065cd8518ce027c23d40b181960614058804b03920aa442f40cb8162012c0e481370f1a217a025c0ad030a02c41f684b5008a04dc07c83eb050603ec1a980e701a2032c36b81250b2e012c35883f508f5012e1b3808504ae012a092c6cf0c0a1d540be835881cf02b407c82830eba41bc4778bdb04e2051483a804b04c23fe418481810b2e11ec35840b1896a01140c2813701f20a0c0738125025a1b841ed80b0825b12cc349814f096a12441548011033a0f4c0968756833b02b40e2412d81a2032c36b8403010a2e0a092c0e7026e1e340088497089e12dc80a87a681cf04dc0c280e7026a190c0e9875d0df6020c08a814c81cf061409b84b5008a03e414185130022125c056812d024a039c0f64125896a01140c2813701f2144c00884970506049409682710b2e02b4201819d01cf02cc06880cb02da039c36b9084833b41bc477820d028a41d40258261034a3fe418b821f033a19e40e186e8833b3c5c7e885b10606101c2fc8eba80970d9c2178dbf009504b625b81f10f4d0496367812481f320fc3f58e372122411446680ad01f204cc09680cd003e06747f986e108660d9c217820f86ee13aa0cec3530d26053c367819d0c7218fc19c842f06d23cea103c43919bd07b68378bda838b317422788be83870d94217419d833a182478b419d8c12166209bc1c5033a06140a78011095a04dc78a853306fe41b40e180fb03da0fd43118499096e43443d3834509961c4c3f789d70c92380c6f341f18e26213a0f6c185033a00440a784ad026e3c54299837f038612c20e2c14f030a067400884ad026e3c54299837f0bb6070e20485930ad1067e2c189b6833b125c022819d0386067c40583f52036268a0cfc7a3033d070e02281c3142a0bf44d341c38366270435a901a83670ff40d3c7c9096d067624b81a711ca125c5b882fd0c3222cc0ce9045116d069e48182fd1185067e022880b133906763d28ddf169a23aa0c2c185033a237c0cf878d135a02cc1448a44833f06740cf88df002226b424b87a3089e29e20cfc185033e125c2a68010833f06744d6819d11be1e8c522419d830a067c3c680b308aa15341fc4185830a06740228a4b101627aa0cec8df030b061424c819d1cfe1c4c3d38449096e114c00883f506ea23720cec19f20da03ea0c2c045033a1cc43888449030a069c0088b1311d626e4059809d1d21069e022819d0e261e9c4fb83290e56276447589b9144a083c145833d0ee611a4317419f889200420c2c4490309067673f88d52032269a0c2d06d002105d6314884a82df29a47768a22808b0a740228230822724ec224893c819f192414640c9851e04e408780c182a6214a022c4b502ea030402280d50192209c1a788ef0266051415c8851019e420c08981ed03f609f44228684822709e413985ad03e21ba434240cf850e14c2064c5fb0d1d030602280c1096a035483740c1808a033c19a811301820324477812d026605140b781851e2e16cc2d686c7056e0ae4149819e830b23bc0a283351ec23fcc0c2819d1bb6194c363419d826604b41a7814f04c20b9c10d868a830b0cd4259834f038a061415b416f91de0cd41a782870ef218442ff81b30d45033e30d804481930324067810f1705044e1478135027223bc5c180c9021d011682281a7096a02b402288cd20da4244066814904c2376c0ce8ef7022617ec30682070aba3d62089c045119a02b406682611bb642440a48ef7033a2aec83680d5069e28b435583670fe209f2060c13702260be2022d091008a21441438e38808b069c46681c30266424483684b5008a4104249860b0bf603040b783b503ba14d42a98e688a6b14cc34341c3896a1b72022c0ad119a41b484880cd029209840e182b9008a28b20e1d06d212203541a78a2d0ec6070c55d900c838741b451686010c2a004424b88cd0266069c25a86db069e053c00082af05563cec1bb8f871cd214f445481c2840f081c36e85348d5741b43b18a2c85f33aa417c41c3838612da0d3c691066a069c1478135027238fc76f821b0396043c15b41a7834e181c3558ddb119a098405680cc8d57069c3038335069e0354466812d02660a1c3bc41c38f4e1c4c3d28ddf0e3e40644a441a7866a1a441a784b50dbe1e84836881d015a035446680cd04c2376c83886110bfe0c5c3a7827d03861f1c0d386ab02dd210e67284391b1520761438335069e035446690911c7204b409983170ef239242ff874f1ff90ad6147881d00020ad2347c60b0d1e06cc05845358a6a1a1a347c60b0bf619e4347419f833e06ca3bcc5310ef20c5c83e477990ae14c23b1c6150c021d3a0b7c14f02dd1c7e4528b4d11610ade1a7814f1eae1b1c15b46a39cf23c5a347c1b31e2d194e0e18de88c3712d458c45db94d2194c4dc44b180ce21aa244c08f003d0d2e3f687f51bc61ccc0b490bb125d028e051810902b10cbe22487ce8227044c0a642bd86620a6e1fa87af133508c607d8e7283df04ec0b8c6570a6e0b8a07dc0fb138623141fa817113b208c40f780670e0600444e284cb0ec508c64ea884703df05c44ec8499118a0fd480d899882e323140f781710462275c69d89d283df275442381719332274c46283fd20361f6c24b80b30f1a273a07dc0fb119605c407d829b0f9e27c40f7844f13e507be1a981ef1a76) (ReplayFast.packedGroup 6 0x45c309842c817f02fc3db830101a502fe11080bf04fe06fc0cc82470e9614040418204817f1edc05f823d04fe06fc4e88200817f09fc11087b7037e08540478f0d001e3b2c115831d03321d2c280820480e324d447483eb01c6294c0848a3d002e29840aa81cb14d205bc0ad80b3013e02fc3db897900e203a438687150382031a0add0211e261ce43118713069223a41148b89092a26dc06089f482ab24d424f88e9033a275a084c0450802296a071c04514b6038c2008a3c81c7011449a815503a608541c18a5b094623a404f81cb14d2071425f80e3149210243b2872b133612543cf832513ea040470a907704962b5c78d40e391d2027c0aa8383082a038c73b8dc906d63a04287826718a631fc62182a713e9038e0228a5b11d2027c1f5838306be115c25f815510fa31ac5cb8f0d045e33a4118806d0296097411580e3197a075c045810b0212056c3b482f4846323a460c807112f209fc6b3422f8706005c72c41d3926a29841f589d7008a23a452d809f033a20f4233870f0e261e243cf83cb02020d741af8a49091a40920e5ce37038b01142618a5a82ab26dc474809d017f011452d80ad0b2e02fc2618c7c8027004c1db8154838714043a541c1808a296c0b989351bc640840599059023612946ef84a1068e1a343b286bf0d7a294c2ce8623087637f423683af07d210043f841b3891e1b5426241b18d2a1a5c0ee414f8aae1574369815f0272053c20083590bc60c3c182831106760d4c1ba81b1036623a444c85c5050a239446b81a105d2127c41781230e72232c3ea88b88367053c2ae88a68363155c0a781391189064e0d8812319b106463b38574830b127c0ce414f8aae04e42ae82850da610040a783a30bc1053e2ab81390aba0a14369835906a625841d181c082731b4c09c814e812f123c04b414f86a21d6209cc845201504de85e87390fde0a9434d413387de1f7a093c6051b36089a081c6c9103d03f633a86770cde370a07dc51909a5035606a898b0bce256206ac5e50bd22572063c44b149102fe5308587136d025e36a821080f30e0c03c4067889a261a025c045018e238a022c097017e12d409c86990dba2034025804501f608540338e73069e03f412b83330272235c5a6844f0322239c38e88de817f025c025804501f608540338e73069e03f412b80bf01aa29841308a2281ab02fc04b804b008a03ec10a80671ce60d3c07e814f04ae125c1fa84b70f4a1e9c6ef8713169a1e7c4cd810105ee113c67a90d101aa2334510859d0c4604cc303827d0d0a418c29d82b8817f025c025804501f608540338e73069e03f412b88e511ae0d0431881c2812f025c34c8257092e04e40e240978096011407d821500ce39cc1a780fd04ae125c1998139096a29a44758a630d2206141fe82cf14fe12dc3d387a90e261c443cf81010206181c831863305721bcc074806d029a04cc7e08233017e025c23984f48207012c022813900ce12d45528a7681fb0ccc3818e3f026a1dfc1178c3481f31a440c980c08097040c025880d024d012e07c8103024e27d412b849701fa03e41fa84b70f4a377c0258b4d13c1049e07c88ca820703e409b404b84ae012c07d8103208a03e448d4103866e03ec1a48ddf042a03e45b48feb0206188c09389f2826f04e44fb40fd81f209cc4f540f981fa202c07c80fd026e095c24b827104f104de40588e881fb0ca412b849701f203f415e80f904ae125c194828901fb04e414d890681f303e409b81cb01f6012c12b806703a612443028231030a03f40d942319016235c776889883a7095c2248a190462074c130c3410c620ff486841cb826e03e402583370396124474486050262163431e8f410d0a14a42c041cb84ae112440588de826f04dc12b41b3a12210b209bc497026d049e0e5860507c23a22089ceed11ad03ee093811301f6202c0d9423180961be43e74137827204da0d9c13900961f3c24b811301f604de475813914fe04dc4204113836608c409c894505160a4408982310366098449e8139128a0a2c1fa8919068a434431889250352202c48f4291901a250a089c1b304c2044c118c139051609848538b710f4e1c4c24a8230851706cc09c889f113a186444b41b3824e10fc0d9880b046106ce118849b027206cc4ef4289827223541958902824f04e409341a195862262050c27f014104e6144828b0cfa0112064c2151c7a4032060c333018203241478f4702720682144c2890522246c1458fbf00950a460b08e72851708c4144c04b0f9e0a2424b832b04f10a2602580f902561f3c24b8a61036623a213cc2bd11c909c619588e881f309c41308011092e03e44734273865e012a138c85f04c3019c02542578f9e012a109c52b05c5083631e868683e3190434341ed860e42aa0eac5fb060506960d28a670c5a28920e9ca450892293a0e4c33f143d071653481d514c5070e1f990d0835f1ae40d741a79b9213ca0d2c435109906761fb8564832705441094185829e17d207ec0fd0521025e18b8096830311cc32540a186660282018c031032505f62b88004826f0fd43d7412f81a61f4a096c58b104504966d28d8d079231b2088c12f022103e61fa81a68097012c73940a5814a22da07bc35b1e71039e3958de31bbe20cc82c40d18232054407b40b1813e22ea025c185096a011409b80f90506)) (q (ReplayFast.packedGroup 6 0xea62e8866a84a7094c226801084a7012c368825315160f5c2f1425380961b443f188d70752123c20a86650ba20eb4129861108b10eb62e8865100961ab42c088191172239441788c48753012c36882711196113400887e305d6235a1cbc15302a208fa1c9c3370b0237521c1c03d0689030e24680c283a70e0c0e941c5870607120e0c38303810d8e1c1836283330e0c0cc438d8706153a00dc38d00350e462a1801a871f0e3c00d438b8716006a1c2c3f100350dee22b801a86c30fec00d435f86c2006a1a9c39300350d0e228801a8637112c00d42e9872e006a173c39100350b5e2a2801a859f14fc00d42a9813e23a212bcdc904ad08c61cb8230818f124406341898922062205ac529016909ee02b82e884e703a43ca417b861a05ea138c271009509be3d6804a84cf0a74358425d836237ea128c1b10bad07c66608353187d04ce1c2801a81530974025846b06261a4c27e83dd057a099c21482510da61674054885903e214e40a7801b026609cc4fa4133865204cc49a89d7068623a2128ca4513e20944530426780961b4c54d425d80961b4c12e42539c5a1a9435742338c760a620f2c8e5031b35b40c6831a832309bc16b837a831b35b42df85c11afd042e4b7810b12a906262fe8ef882cf08047ad82e2828305041d6801a82ab006c2b3814081eb0fbc00d40e9891e012a067c05f07a20af41c040b7819e3f1a05ac39f04a5028e1af801b91ba006c1738a38803705540518a3f0da202d43d089e9065223740b9801b133624a451a872b093e378c3f3827a816b28cc0aa80a3147e1b441198a3b016a27a40b380f4816b028c51f82eb089a285c3f18a34816315ec56540a3816a0ecc51e80b1014602dc49440b182aa028c1ca80b0814705540518173125102d60b98154814728cc46e81550942064451a84a301d228ec0518a3d0bca005c70f8251159e1fb44f489ab1bc6377c5ba89731bea12141d489ca814703a451d88dd147241944e586b9068e1284519885d0312406430f8e7f0f3e028c4d58101020a099c07c8a17055242e435e80b9016a165440187470e7a0bb482c896d031a02840cb8efb1a390626167872a81d3064451a88dd146621740aa83b3147a1b5424787ad052227a430f8a3907d60ca4085872b0e62378c3c5897320b240844e58055016a0df404f80971356161c0c480e9079e25b401481e50dce047450b43b391ba34ec51c41919466064450b843511ba05541e5811b07661ff439c897313960f4c51d8b690c463ecc4f480b10b410f4e3fe8fea876728cc0c88a1711ba1c4c80c861f13560ecc51d86291b9e3c4c51e80bd01f2272a1d9c7130c3e0ccc14783b302a90f2e5198191142e23740aa90590e721c4c80c861f089a26ac1478a3b06660ece3d68b651479064646e816102aa287422689e914761eb40c88a3c87531c1c50b43a5a1820df427543718d06139434342cf9bbe12841a3866f0d7902de0aa86b9147602dc50b862b1dda2da400888030e7a416408d883b0a2a14cc07882f6816f28ec0aa80b711ba02f478986230c52004409d883a816f272c1678017069202dc4f480c1135502de46e8155147602dc093c4a1068e378c6ef90590d7a3fac08d8126859f0554680873920b2046c3fe84a1068e28ec7f586bd024f188c41d801081830b3c06040b182e628e449484a1091e1b543d688dd13d228d424a819d01621cac4e58a1d1bc6285c82c81e5023625b40988189135502c619486d50466123c24f8a3f0d1a28cc1138fdf024e15ec202836901620fac51c885d1356237468f818917121f6c0e883b30e5602e40e780271bc61b9c08f905883230644494436988e2436a1adc4a3099d0d6604f8426869f0dac72d834e86a70f241e38cba846708cc13dce37139508ce0b984a702ce24a446e86cb095609ec2ce89ab046600421a7c6030be50d161b7890106d90d0e05e86f6868339fc3fc8812863b27c418e8a850bd629e2180ccb30b8232d206ac0d506022652197c4db10550cae7b18d0a863b179c2f48a7a863735d42de8d7686031a6406a89890bd6256a17ec2fd0b06253217ec94b0b16264a17cc4eb008d0bde023883085d314847d0404789ce011c86042e79a7628f2039c36b1cb601ca15ec48d1c950aa61548a3a856f34ec53e42a9a00e28fa0e3c1c70b020c7214dc17300950a4e1bf808884fb3a04582836c80570cc413e802a852312940d9402b89421a34015428b869a1932144c30520f109fe24786b684fb12844fd42799cee424c1b6427387de160c0ab421181fa14944bb41e5837e0d2482c81e52041083636a83a48263084409884df0c8e084c1064271891e0dc2130c60d218109763e584fd0c821a1c3418503060506be6c289dd1af906960d781a514a9095e72d86268057160c01541e58166046c80782dd060e07943e9423d8cde371a0abcde520a503a60748dd702ad07461fb81d084670d0c05e85f720ad08c633b819882f70c6c0b5c001056500ae1988c6507522aac3f6802b1bc605ec0b4877502d508be32d904e840b0a4c40840458cee01120cac41b032a39440e5401b8812123c34884a3104a15b42ee848b0ade006c22087810a5e2a2a022c0450cc1074e022845c8397011422f41c5808a118a0e0c04507fd0666022846482b701145214155808a28da084c0451321038e0818dea818f) (ReplayFast.packedGroup 6 0x4374217814b0fe2019410083e90b6e0a0a136c26d03d6141c28285010a06156436f86d90d32130c0eb80051b1e1eac6d6426d84da130c2ac86d90a0a09b428381eb000a140c2ac81d70d3209fc0568271117e0f2433a8d9084e331c43d58c6884db156436f4265815a2282113c2271b2109466a78cdd1aa219a41648bc28463009c72f87e0806b30bc6188c1917ea09ec01a854680a3014c0288cdc844f006c60f421b8da23bca0f5c1eb0ab6082e1c288e483d7156c07a41d38c2609c20e6c4c30281071636a82268323297c2c389b4831f054c00f416d800a42d401a8c1282d3059c72e816282cf1234025416382c636541a98c1882c704cc00d8c2281e311c409d846f0096111c324848d04fa03a414784bf01e2050422d816302aa2d545dd828282c7012c246813b097e09f4078802c826b1f9469340f1809612fc26080e9091a04ec238846f088e192413e828f029628ac182830906663de40568c510572116c6448ea908ee11d407880830e4232e46b380451af903c602f801f0526233c7fc81d707ce063407841098c9215f207dc867203103c66be8cb91b0e03ec6b340ef8946378c3cd902081d7309c1c58c18814f31a41c58c6c80d7086c10a80a680d3176432c403f882e0b3429185cd0f2e1f7476285ed103500b6016835302663012016cc070036357a014c27717da001c332802905d20d4c00d8d0b000a341c2948620805300a413b8bed00a633ec29b805119a2001c33286750cde34443a48d128053001c1d3803f005a342c293800704a2199413b8bed062a2cb41cd839f1a0e00a426680791a221c0428185d11c8e07740e9841508b6012c30e85e3091e0cd474580f1088a1ec40b385771e9500fe0168d0b000e075c33a83f2805b19dc003c277000e3344016820b007e0afc1628f8719f500fe13b8bed005a342c0f582e9000e3344028803f167201e201fc27717da00b468581eb05d2008c0148c4b1a0e0e64002803f046210546478d0d0b820e3445187bc807f07ac3cc877105e500b613b8bed000e3344028802d1a263a541648069038a0e6c1cf87910f32341c0028df102c61c1401486370b0a04a482d8cfb194603ac06f80dd00d6312c642803f091101a613b8bed000e00b400d8d0700d208047b84069a1161fc478a8e5c805b09dc5f6802d03ae077c67d80690036341c8658f6880d309dc5f6802d03ae0e6c68383e107e500b60038cd1005a01a413b8bed00a20e6c1cf8d0700520f8403c8d110e02140c33d8e4707e20422034c2770bdd00b613b8bed005a328c1e9855b073e09dc5f6800719a201441cd8d0700520f8403c8d110e02391c1f8804a805b09dc78c800784ee2fb40b48d07003604d4685839f000a001c1e28c4a800f03bc0eb827717da05a4683801b026a342c1cf800500d200a40c783e503321e4c3c88e2b0e321f0c59e83631a22132426384f71a1a001c06e83f7190a05b476b83e7049e16a468740078a5201a413b8bed0052006c18a8b2d20b6001c0278053190a33ec0c8802d1f1240d465182d104da3e5c191829d0d5a090419c418f84ee2fb40b48d07031e006a077c27717da05a4683801b01de063e3808e4707ca0662077c27717da05a4683801b00d204d4685839f000a0f14625903b01ba32140b683e7005a3b5c6878ca3049e10640cc87930f2238ac3e180ef0992131c1fb85a882d304d4685827717da14140e6816906a6001413283d900d2312c6428e6b086a063c72e8701082a391c0e541cd826a342c0eb8f7082d304d41cd8d0a826b09dc29c81351a0e05040b481cd1d321efc77f827717da373402783d91909073613b847c82d314e413b81410a320f6a09ac27717da0ba429c81351092328c1cc800502d233ec0e68bb705863bfc27787bf1a1a0e341b9832a82d309dc5f682e9026a0e64002850f0a72082c0f58f1d1a26146c0b490a3071a13bc1958d0d06e73b6468a416984ee2fb40f582e9073200143de87bf1c8e3bfc118903b082a037c1b98043189504d613b8bed05d214e408d8b2f1a2213c410581eb058633ec7c3905105b604ec09a8d130d0a243c28d85cd131e20d43f5849f214610dc4cb87bb068e206c0b483b11cf50b0e13b8bed05d214741f790a284ef09dc1ce82c287cb10641f642c39a0e09dc1d18d0b029601146514277862a2cb4161800507ae343c1f283d9190a033c683838b1a1630ac294843504ee157c2b1866503ae07dc67d827b0ea2391c05181ca84ef0b0c0028b2d07ca0c540678d070716342c2808d0d04ee00dc1e48c4a84ef2cb418a82c3000a0f940678d070716342c2818d11082e0f4461582bd07b232141eb8d0f00be022411c855919f609dc12a867513b5033e01e80ce87cb0b0c87140cf86de006426b80ce858704cc1738d071072342a128cf0f00960d0c21a83a707460e7c5f682510cea344474585e308b6045c26e4251a10a10cc1cd8d07073e14a40368b2d0586013c0298c8519f60f941ef8f1d05b63d4c710855b1fe6197471b825107eb130402542c387ea3c7416181d7099a34421fac06d19f608040ef84cd07e73c0468843f18ba219ec0e28199086a105474585e30c2d0fbe3df8eff176e0fb60a28ca287c3105c59e8e1d03310f6e1eb8d0e87a70ba400d8d0b077a341a1e5cdc71b7216fc6e843b38b0e0eb2060c34901810eb607a82cf0b95)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc7fd8b690b3a027c04b86d5148e3fac3158a410072286204bc15b11be27ac194899b0e621e2c52283f7094a0cdc2478e2d0d6615ec2c783cd075e0fa42008097148e187427082cf0ba6157c5d940978236056c247809702620df450c81231481035613780f9148e3f7450c40cb8fa20eca05dc697063e0c8418682df0569023e0b9815a80730dd4016c13b009600e40b8802d16da12fc02880170426023c05d80cb01aa0a1413e80eb03e6020c10d82e281ab095c6be838b1acd032e5b680ad0b2e0a0c06540bb897e2db42548829012a02de19b8fd91c5a16042e88298812b005c056828306fe0f441d587b11af622fc62f838b18b5023e09d804b005a005c25f8b6d02e2023c04a80b7050e403c0df8c0b052a060205bc02d0096025405684bf00722db4047834900a2005c1bf83d10e6e0eac3d88309051a2f047ec4095811e012c0168051002e12fc5b6813b02e212a40608337046e38b4223864f0b01023e09d802d00a2084c5b68039011e02b42cb80cd012a0a1c6338d85117e35f416b82fc812b205413e80ea811f012c0168051002e2db401c80c1017e166c04780d505d20e2c6188da102960e0a047c02d00722db4028813b0426166c2cf8dc480a300b45b6813b02e200e42a486490d8209f434185030ac607dc01dc1f502d900b609d808f0596014402584a9027602543248447090a120c0f6822d011e2fe40848291046615240058171007200b401d888701763ccc09a403b8d0a050402e803a80a304ec04a864903da023c005800d021e06da01dc68500a21d7c2e4402d8276023c04a8bf90a9200ec0a0802d03ea0a1a01dc13b00960254148808f17f2165c324835b0072020c0a5803b016e0a1c0aa867f01e200140be869f03e20a844d040f181ea082a04ac08f027605c401c8095010600f401d803701e203dc0a886d902aa0cdc6ea83930b4a060a0aac28700c9054609d86550c8a1fac82840f1811e025401e804b029600e4254813b098a123c0788213044d0256047813b01ee025209fcbdb03c903de09d8212812b2fe40a0408f86fe012c09f8369007204ec047828f012a1524324904903da06dc13c814b039a19fc12d4095963a012c1b4813b04261b6404a8335029606da04ac28f00960da401c813b039a10f40f68278811f012c09f83690072054436a808f01120db40aa408f8276012c09f836902a21b5410984710072120c24084a901a2104400f840f029a03dc047809506da080419b81f90492071c21541f9866e233c0fc82e30496195c2c0420181a60a0c03240f780960da436886d5090200e4254813b07d210f480782e303da03dc7c2871b0fd1054609f84710072120c24084a901a204ec0a885490c92053446782390d0a1f0403241518276084c0a8416984ee35e427d8cb682a300e42cd813f06da054421e80fd0a2d054601c859b070a167c128413f86fe05a409f815302a2007a0b4c04b095204ec2238649007213141b680f102d2052c100823084a3369c1c58d90846312a4262836d091e089e2cd82270b9e0e146638d95008a36aa113cdc505ce36da100c4a90276111c324820082d305a40a0413f809612a409d84470c920dfc01c84c1002e1ec41b683b7003e04fc0a58201039900e6025811106fe005c01c801f02a60edc15e40398096123409d8409022a00e40a6421b87a21ec472b8c0a81ab03541c8831c8427159c01f821281d703ac174801b1b2d084e10082130abd08062b3803f1c2507be797814083d707ac5cd82e9154507ae1a982e7154d06060c087b0836f0a3c00b81ef0276410c7a38e4918a230d417183130c9e077407883b50f6106b61a3802a8347028c455407d81463682032c06502660e2c6b440659abe0b9c6b04051835a050201fc051007e141c28285030ab601f41ec83d700ca07dc0b6cd6700363042032c1d710da359c6a0816d1b0e148413d8065036e10cc1638c9e82db1d3472780290fae362203ec051007e141c28285030ab6075c0ff81f500fa30646d08d491a3a009c3f087411be218dc6d183d907ae10cc0328d9e80fb140c283850507b20f5c00d8bdf006a300a032c52104f63edc6414051807e07ac6b981ff0a0a00fc2ad8162807f012c261803e809b3964847403f84da012c2818501043607ac28385050ab6156427681d7000a013401f805102da089c3f087471dfe11ec6c7807d1839014610d81ff08f635aa01fc4ed0ab2156c28185010a0a141c0f5826d0096013410d803f00a207fc0d185cf1add01462ad85030a0a07ac11382230a0e001427681d702da3a7c3a38eff007e1564280826d0096013410d85cf05722a1c0fa806518260514028823080cb239400281d700fa1eac2c18c1c807f088c276855b0a061404282850703d609b4025800509ae139c86e8065211e12bc1f486c30fe230ac01f8d431b26304c29182c7054500fe3f88c2b02ee006c100866f183a307c5fd803f17c901962ad8064840312bc1f48c2b0d863082026c2010446086c0eb8271009a09441bd827f9a762922128c2b721b2160c532404d800a12bc27390dd085e05140a5816d1d3e1fc473480650e82013478683e91be21b0c12887d90b6909c613884e700220d0c52f4271948a0dec52f42018436080413880ad013e31bc6388c69082e2152138c00503ae02b404f8c6f0b0609c2100c4af09ce) (ReplayFast.packedGroup 6 0x2fdc7c3805f011200dc03e806d03ce07646a28529008603c46a1406d92de017c04480210cca0a840bb806d114e042c48482f504de04143b5876f12f2393c2ca8761175101f66508ca5195a30f40ec82c5013e229202ac05f00120dd40448037005a3e1c5fb814902960e2c03e805502e6332c1ba814b029200245fb802d1f0e017c044803700fa01541498009005a05cc20c8f8717ee19cc4b74055871604cc01682930162001402a8cbe80fb0dd4099805f0012022401b802d1f0e2fdc0a58293029214a402180b1000a07c402ac1330832015462c83c91a9901560ec81a312c6027c1628c46808705cc07b8566807f02b41ac89f118c231742de8c628013021c004804302e600fc3438017014d00fe0a481c7008608cc0548665001205c404380830296095c016807f03ae0a6c01f81ff03fa07dc2aa81b103ba0ed409e81430916007c10f83d907ae029c09d84d50af20d54056824104460ab414e825900520126178876b1c9e0b045d48cae8087021c14880870012010c0b881730106052c12b807f0292071c049837d0092007a021c055001205cc0a580870106095c149859b008615ec07a859f0a2e01f414640f58296021c0418257052601542cd8009005a03f410480a782e201fc041809307a2063c3d840438296021c0418257052601542cd800902e2021c041814b04ae01fc0e383d70126007c0a983b907a20df400b80430916103c0cd81dc812705c40a4814b038e0f443784055801205cc0a580870106095c03f81491d52007c053829100aa024c33b8d968127054c0bd817102e603d41e4808b01261ec41c5823c80ab095c149817304f20a4400f815302f60a740b881d700860edc0cb83331d8637dc12289d103e61ec408a80a319d2368c6498d4900aa3a5a08aca7904fe23e207acdc107163672053c07f01063aa400f8153029605ec0048171010e095c14981c705220edc245840f0086065c15c85090c2e0df42c0409586f624aa021c1710085022e33b8c788093012c021c0ad019a0252004c14b010e020c12b82930012022c0a580870106095c078814b0526021c01681490086339c05388db058a350c1488048814f0dec46f408b811623940a580870106095c14980088117052c043808304ae0a4c053808a8187071c0b384090416052c23f80131652051a053c087016203d42c180190086363a045c1c70366002447440438012021c05188de8013021c00c81d701620e1400481ff03fa09ac0028d5f0146010c1118431048e0b041158091012609f43a282451c8e0cdc21a81cb0cca19bc33a859b1b6e36d41fa87b08087021c1c2800903fe0992004c08700320e140048043011607cc6af408b810e0e140eb84351a8614740a5814919761c946734043810e0e2a004c0b1010e00641c2804307ce04946c68c95001e08ac056835f0146022c14d892b0012352c024c1f300c9002605e80b91b1a088c0eb843502f2002400282c10e8237c437181b5037204742918ceb088a36a2004c1791b1a020c0cb8119197e05246758efb058a0022021c0870032071c0248087070a08ac0214049870a0edc1f489d10087027c0534013838e010c0a5811506ea005c14881ef028209441bf80130dad010e1ba840904e607e410581c702ce02c40168017052209dc0618e5503d6010c73a87830d920f7413880490db21fac2d1813e816302c413083750532396c14880f10547050476d869f148d0a660b3840906ea366a130c0b1038e142413081670812082c1bf86a10b2e360c2c88f1b0666045c09e8319215109862d2877d01d205f2058c29b038e06cc05889350152071c0d980b114d202c414c81c7036615ec1ba80ef04c22982077cddf1ff6167407740b181620a62130c7870e560d8404f879f092a0f3c08089f50146098413f4299838e06cc14d88e5015223a444c81ad11d50a4e2048272852314a407c428d959629f213ec0ad0122377205bca4712de2904176802d1431012e05b804a84f338bc02541c5838a012a13bc3830095033e067804a8187030c02542739d66012a077c0ef009509c61d2804a824f049c025426184c2012a136c6cd009509a61b4804a84b70be40254047808e012a12bc3450095094617b804a84970af40254249869e012a106c20d009508e67ef804a846f0e54025414f829e012a0d9c1b3009504e609c804a846312e402542278f66012a10dc7b90095084e3f4804a841713a4025420384d2012a0afc15f009508062f1804a83f3430402541e59fb6012a0e6c6bb0095071e251804a8383129402541b7894e012a0c5c6d10095060e36a804a83031b4c025417d898a012a0b9c4c3009505c625f804a82b712f402541558976012a09ac1350095044e08988ea82a31004025413b87ae216a09ac4c301d504c61d0804a821316fc6c340f98ace00fc2af40f78ac6018e03185030d0502be0c5820304320b542bd80af20d5035632d8f02814339a40058e28812f070437f903a811f023c495815b148a237c19b848f012e292c36888191c5a27341fb857b102d025e495815b11be12845228337091e0284716858d033a273404b872b092a27ac07c827314323bb41be8a408143056c46f8a4520ca273404b872b0daa291c06a80f914321e7c08080a105da25ba06ac8df092a27aa04bc15b11be0cdc40c8a4b1bc6377c82c902101aa)) (q (ReplayFast.packedGroup 6 0x11e02382e719e5011e022803f19d101161e18cf7078a3124056823b19c900fe1f581c102fa059c1cd82e7026633cc72e8ce8805714a402640298542110c27181d704460a1a00ec33114c100660eb82850001003e2da8047186e03745eb4007840e35c2000c007010e0002003c04507d600cc0048011000e00641a18efd0fe2052412c82e3016d001e1f5806480030a6c0228059000202140784001808a0fac01987b5000e00cc02283eb06ee02041cb80090022052c007801d085e25d40008f8700c200a432e820101b500a634481812159000600e804507d600cc0008d7b0d0a25da000c1c100120004828824d09b614340c685b70cb206cc04988a680030004004814902960a547f0825f0356063426d84d907ba06bc1fa86c3091616e40bf8412803b00240a48fb50a220aac157805d18f601842e8825d06220cec03b826f0cf200747568975012600aa00ec009029201141f580330cc6035c18180c2801f00cc02283eb06ee00240a480af001e007401485d10156198c32f80d70402030c7f381ae805300a40a582b90ffe255200ec00f015e00a40e08149008a0fac019814b057e0a5400e822b13a202b41db809107d2088c2ea8245007e1ffc0b48675009100fe28483a8803b052c0a4800f052a3d1c15f80af005200cc02283eb06ee07040048bef071205a400e86790366080c4ba89ef035d007602283eb02963d3c100859b1b0609cc10182471d8e00fc17e8266801f02bc0148033008a0fac1cb8009002205240a58f8720a20b6415f82d3001e2fbc066823f081a03fc134838902d219e4755877b12ee0634033400f80520114019814b001e02b40358a970aa200744aa897505421ffc7f38300815f00a40198377010205240a58d7b00c23e1c82882bf03da0d241708229062e0a5c00f8275019a02b411182450b0201247f387fe80c30524171825912bd0116019814b00c2038c0a8804480c30e74022c033029600240228e6d01c5011600480111dfa05240b9884280670024615400783ae05041cb8081010a052c0718033195e32cc33b81e103ce001c6558537049a14341e18cb48067075c0a080810296038c0048085072e01146b08033083201843328d7b0cea0bbc2998d791afa17447a786c5015603d402e8fb50a220abc75680af18f503d620c803300521f3427f82db06c6201c670406183320f0c1e287931aea317c715828106c613fc014404583ae052c33b804503c2079c5b38d331a0e3e1c8288537049a0174286842f1aca358c20d82a50b8227c453c826f00c22152071cd5f1ad2011465840d781ae002434489750f9a14440718533030d038e0048011053604e450f89310326274a06dc65f17d63d842ec8e070355035e3438d7b04b228ba061cd73021235f205bc8db06c228ba053c8d70246226204dc1510fe1024e69d8978805722bc44a802b1161023632e83491dbe05fc01e812e811303a435b8286809f00240a040478b6a036c06f8bdc807b197429686590bb20b72018c40b0ba209b200cc03d003218941b781c509ae030c172402f8a0208bc2b181e5053d0056017801502e630b200ac01b002900be00a81330036307200ac031005e2eac5c78505002900be0448031005e011c1e883d9011a01fc049837d0496013c6e48e811cba01540268c771992326c6de800302b6036420d86670d0223e2049c02f00fe39541ec83d70fe220b405081db0106024a027c02f00fe39541ec83d1049637247408e5d18ee33246958c9b1b7a33c40768177009e0a9c086408d808e05cc6ce40478112011c1a98d8e808f0224018802f008e026c1258e5d0119011e0448031008e026e050808c812734ac64d8dbb1aaa36f4664827b1be616ba023c3b507ba0f7c239808900620df40178047011b0d4c6d240478a0a38a472e83bd0576096c02380e30ba213e47084089806200bc60b8c250a0a0dac1b783bd02ce002c73480e31e9900c601782e9182e2ab41738c1d006230a403fc47903820f4473a403185ce30745568539005e00c400183d508662f9c72a8bf307a201543f8882d03b610840798be08063173433882e7183a2ab429c802f1caa2fcc03f841502ce22d40ed803117c2020e0e083d1084101fe72a8bf30ce237247408bd517c2106c0188391013e239203ec24b1cb901b60e0817c80c742745b4891680b701f403680630d42016c0aa83f502e607ac0a08e5b083e3c6a03ec173016101b603186a100be196c1c0406380b605cc03184d70a16050402f80210701018e02d815507ea05cc03181411caa396c6cc8d230e52366c128902f00162ccc3f883811a52196c14f83e903061a9c14d80d704860842031c0f100c6002477e40638c4a016c3428173029610bc151405b82aa05cc294850101f2060c2c881c30ade02c4434405780ae3a5a004c0090042016601e805f1f3d01560b888628087028c46c40378ace018c7b5402180aa017c0048375011200dc010802d1f0e2fdc0a58149053610d403e804319fa334c626817900b203b416281290e461c9c3728753011a321c02d83e7049e346c29081bc80870a6c0a5814900120a4c1ba802d17ee3e1c02f8089006e015403e8021086a010c52e80b706f6106c03688ad12ce041403f82c5013e311203fc17719b6315c090809b013a1b8c3a08ba880db079c0ec8d451a8e14a479f40438526) (ReplayFast.packedGroup 6 0x275c00d89f501ce1252017c0190152089c008818513ad008669d8018803f00645308a6312620c9c00c8d3b159615d44398a63126215fc2c4872b0e6a12841a38ddf0fee1afc35e851f106d006600c88e5003e0084470829b113206b4474818311ce0d0c01780190042238400f88090d72239414d8899006a06b4474818311ce32347e687fd1002200c38986f50e7a113482c88df0236047c06388cb1392210408381010b56169c1ab80e1114d00be00c802111c2127400f81730d721a3447284050536226401a8113035a23a40c188e70c5232347e680b30ffa1c4c375884f06ee3ce4763844d11be102c0d485811196000c1e088408043007c0b9801911ca0a6c44c81ad11d2060c00988df11ce0dd41bd401f8032239400f88e70042237c017829b113206b409388e90e561e8442788cb006e27242c6810104e100be470801f11ce008446f82030685008600f88e7004211344704021803e008401c84d080430064472801f053622640d688e9082a0cd4011401f803e237c00c88e5053622640d688e901d209bc4658e7f0e56378c82c811b0262002200fc0190d72239414d8899035a23a4106823704720c1c18288e1109e044c6ac872a803300bc47588e711ca0064129823111be23140e988cb105e0bac45c81cd11ad006647388e911ca31943f986f5008205443f68de30b06010c0098021053623842cb8aab03420264088803f0032238414d81510342044444c8141003e0d9c03d80b301a6171c758403f91d223944738c650fe61bd402081510086004c4708021007e0352021c8e711d2239463287f30dea010446f844d10dd008647388e911ca31943f986f5008205443f68de30b06004c14d88e11556068404c811100420066043823f114e033400c4021838223a447288e718ca1fd439987f30dea01040a8884f0432160c55580990fda378c00988e10536068400f85390042055c2e188cb084616742f387770515007e0e0811102a205041bc836506ce0a2c00f83dd07ce085a020c8e511d2160c1d6403f810e23a44728c650fea1ccc3f68de30536226442781a1093e02fc2e3834a805f23ac017812b007d00be47288e90b06010446f802f0682232a017c8e9066200fc0c0829b1132010c1879069005e086c0ea8682805f00fc021830f20d202a4470815f11ae060447286e91d061e143f6869b0bbe2eec344814f005d010e0c0830b1fdd010611388c511d202a4470818102be0104465820308c1010646b833d0662239414d8899014e068424f8136807f239445c8587005602b401f859718c2089c141403f91ca20bc11888c4807704c40048b97063639640084023838203a4098817d007600240a48023026900060438287000100ee0748072806f03a43ce403591320d1c475402b813e1d0a00bcad70012005c0a4817117b20ba40158c788067065c199830f1f5a0a2415981170ef900a60b98c6e804f1cd439f809f13361e7c0ce84950dda0c940808d3713ae27d4147816b0181008e1cf82908017002c0774021866606dc1a682fb1d4a1c2a00dc0bb0181005671b8283015a00045e98ac10d26054400a82e918b6011462f4015815a0a0c000801b17a5003600e899a801705cc004c00d002a00240058033004235f46cb8041029634b466580ed05423e5c37787470051008600680150012002c1eb802101363bf417186871ea206941c58da2802b00240058033001a017c010814b04d209cc0088efd1a521a1c18d834308720f2c53c400d8012002c0108c2a8013002c0048e6c8017002c0b1800d002a36ac1a98c26802b0ba41738c22801b02841058e5c8017002c019800d004603ac00b8055002a01fc72a87f10106078c01382e917ea30c40798be2804f371469680f31995008e55a82e91765005602a882c801b002c0758033004610e400881c71e2a0f8c72d8dc9002a11e4011843901d619b4740800c804730cc1748dc6801b00341748c3117ea2f8c34e8194801b37146968c79199608940ca400b8046002c1e88e6b038e0a4429483d9001a005c019805102e2009c01a8bf9172e324c12587b11b4600dc0a68c0d0592043c63580a500960dc201bc00d01b230346354035802e2ad403e8c18804f008c0058e6b052205c4028800d00660d7400d8035156a19ec0818c0d18660b245ec809f0085008e71480230036009c0e3843507b22f7c1488529002e00cc01a85030cf6158c78a822d0afa075c01b803b180500de619866500ae148c14e872501a22f8a01ac01b004e0a4400b8ab507a205c43d88682804f0f645ef829100661fc460183d7002210e461985ef0cf6075c01a80b51821008e0198c1907b2324c1eb8d9f004e1fc473480111a923c3421c817904aa31ac6d1802301b217bc2d581d7058a047c062402787a207045cb801704960dfc0b88143003e009c05680cd050605b2013c017172e1ec460c8291044605346d18665002e00cc06880370d060a7415882c903ae0bc468e876b004e16ea019c03f19de05440198cf3007e33bc5928b2707160ba467480cf17d100ce019803f19de05445f48b25164e006c67480459cba02840b38a8c807f0114674803f19e601146748047073a2fa4101813107c603a466b81e9009233dc647850b18921d2c06f8cf90b7e025a024c047008a33a41ce8cf317d20fac2e088e5078e037462483871905))) (q (q (ReplayFast.packedGroup 5 0x291400f801316da38da02ac05f02c2015201bc05f02c200dc02ac021149201c4009403794c2274c01b805480cb019419b804f006a0176004805f02e61a441a1837b0022023c148805d0115013e02f80e900da016c10980670522018423c804e80cf00241a1801080cb002419b8151040200d41ba8011093e019c047806b14c601244ec8065008e0bac3988a250f161bd40378213043a083a037c00914c600bc2bd858f079e3f2c1ae897b031206ec11040658012298c017849f0d2201944fb833f20aa08d439d857b101e25ea035c00901d204c40a882010022019c047849f006a1a340938629191a3fac39580b3006e1ff4420815902020ddc02f833700d610142058f390dd63af42c0800304260eec1df841f1b2501ae02f80c704da270c7bf806e80cf1134004406594c628944fb804901822762030c01300bf1994004405d87a2092c0a9841d04c60a4a026c32d0099012e0df808d201d0036015800d0e1e1c4c75a804b0f1d006e00d805680130a6c00440278b2e006c0134059936e29842c38027805e009a02bc12d136500a6059800c804f00a463e4019804e006202ac7c5003101465658018809b074400c400f801e0062025c72d003101260ce8018808f125400c40458ad60062021c5750031010682b8018807f266c00c403b9cfa006201cc0b9003100de05e8018806b027c00c402f87ee0062006c0e50031002e27b8362801300640058a5f1262002453180a902be089c0088a1f13a6127c19f80fb0e7226cc389812b0019002600c89310d720d1c250801f01d209bc0c189f1026212543fd80088037161c0cf400b8032006c01780350072027c00c83f70016062c71b803713aa15ec384400b80320704533868d094241944ea803b13e612543958de31bbe408482c8b691ff602cc08d86230b3a002c00881a5087637f438b83af01360fa2005cde320b2046c1ba800a8077085419b869101822884776801106ea121c0d3802302e60a440274039806a00bc00d803902a2080453383750022039c6f3403980320d844da809d065a06446f381d10e621e2c37a83cf071e172a01ac1c1003603a40c181b3006a04c4056802b002d00d611c808f038206cc0c1869101d204c412480a3007500be0e08019003603a4499826f030606cc1f5802f047200dc047809f0c6a15ec398878b079e04c4051402f838206cc0c180e90032244c04e80ad0262005a00dc019003634ec49a401b803200845328071005e29a483289d7003602c4077821d0e560aa44cd879f092a1bb4192810113ea0814830837d03b9006e0178a69002205bc00c82a907ee006c056859717fa26da00dc01920ca) (ReplayFast.packedGroup 4 0x113414d892b086a059c03686d9003614a47a68007001a075c0fa81fb05c600140078d9319da01d4610401b8012004c1d18e668033004400bc3750027004c030806680270024000829b0129003e000800900be05d42b9400d80be02242b0400180260004006802b01e202b4007818b00b62db400d8c6e801b03c4056800d0056003e00b8c74801b017c36c800d0056003c00c87fd0e2605741928b6d009d00660048feb16d20044315802d1351003e004832d007e1cac3988ddf0dea3fac5b483b3002218ac0168a1e801b002453189b901961e3a000c37500260064056815104020044000800f003a1054004872f02c2298c4dc878f005e161c02681cf0e6200343c586f500720f3c7e58820801f002402f80110c5232340598045001e0a1c141865d0a6601a42f8401d801211345254019815a165c015802700b2015c02840138026019400c801f14c2274c021872b1bc6010400e401f8042275c024849f003b0dd42e24019802600741ba8009004200bc01a80650b8a127c00c88051fd629a434985b7003e030411089f505de25e200fc3510b6e019469b873b0e2200a4064401d80120194009815102c2298400e801f00861a4c39587351bc61fdc7018e4113e2291403085c501820722009c05f001201940b080f106860dec2e2803700aa)) (q (ReplayFast.packedGroup 3 0x1af417f8fff122608841778908800f05441a18008800b0184004805f02ce01b436186d90026197475586a9065e10940c4803106920d9c0a2803d1db6012c0b24003801219bc00282010536001c005800d001e000c0e18f811ae2002402f8597047600cc33a8d831b69003e00089310002160c49a400d80be000406a89110a962432005c1d71ae21fac14240079cce0022002c0091cce00040048019089a0a6c495816700da002c00d80070009002e3378008800f017c00480010026113449586d9028a33146108d71004a19d46da8f7f0c1e000c79e8d5100a6077c03c86fd1c56002c7a68d92800b000402f80090032) (q (ReplayFast.packedGroup 2 0xb3c1ae890902a23b22001c035000603a40c582010262017400a4003801219bc001800502a2017c0008931004224d40168921000e246c19a848702e6008a003c2eb0011001600b800380be000400489371262004424e802f004224d4003844d000624ac32e81a9000a246c02383290e561cc46ef875b00c6) (ReplayFast.packedGroup 0 0x53600240008931006a00bc0018935066200ec3b685390a82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29887 : (runProg 6 (evenMask 217) (s29887,get4 s29887 0) p29887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h32 h38 h44 h64 h72 h76 h80 h92 h96 h99 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u92 92),Z5615,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u103 Z2061 103),Z6815,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2982⟩,⟨⟨(R u76 Z176 76),(R (R Z4547 u32 32) u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5854,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2322 109),(R Z7036 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3099 u108 108)⟩,⟨⟨Z459,(R (R Z4899 u72 72) u120 120),Z459,Z459⟩,⟨(R u29 Z1477 29),Z6210,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2549 113),Z7495,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3355⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5379,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6490 u24 24) u64 64),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u38 Z2746 38),(R Z7679 u24 24),(R u38 Z2746 38),(R u38 Z2746 38)⟩,Z3637⟩⟩,⟨⟨⟨Z35,Z4214,Z35,Z35⟩,⟨Z1091,(R (R Z5660 u32 32) u96 96),Z1091,Z1091⟩,⟨Z2171,Z6861,Z2171,Z2171⟩,Z2998⟩,⟨⟨(R u38 Z263 38),(R Z4785 u72 72),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u28 Z1321 28),Z5992,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2398 45),Z7178,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3195⟩,⟨⟨Z529,(R (R Z5247 u32 32) u96 96),Z529,Z529⟩,⟨(R u93 Z1498 93),Z6284,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2588 49),Z7541,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3422⟩,⟨⟨Z926,Z5436,Z926,Z926⟩,⟨(R u99 Z1851 99),Z6612,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2791,(R Z7767 u64 64),Z2791,Z2791⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4374,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R (R Z5732 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u99 Z2232 99),Z6911,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3031⟩,⟨⟨(R Z322 u39 39),(R Z4811 u72 72),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u28 Z1362 28),(R Z6054 u24 24),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u80 Z2477 80),Z7267,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3237⟩,⟨⟨Z557,Z5302,Z557,Z557⟩,⟨(R u29 Z1566 29),Z6382,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2646,(R (R Z7577 u24 24) u64 64),Z2646,Z2646⟩,Z3488⟩,⟨⟨Z968,(R Z5505 u120 120),Z968,Z968⟩,⟨(R u38 Z1934 38),Z6683,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2852,(R Z7836 u64 64),Z2852,Z2852⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4515 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1175,(R (R (R Z5748 u32 32) u96 96) u120 120),Z1175,Z1175⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6977 u24 24),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3050⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4853 u32 32) u72 72) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),Z6132,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2512 113),(R Z7337 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z724,Z5353,Z724,Z724⟩,⟨(R u38 Z1725 38),Z6444,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R Z2676 u120 120),(R Z7646 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3540⟩,⟨⟨(R u28 Z998 28),(R (R Z5587 u32 32) u96 96),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u103 Z2019 103),Z6759,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2949,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4005 u32 32) u72 72) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1040 u92 92),Z5635,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z2110 109),(R Z6823 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2986⟩,⟨⟨(R Z190 u72 72),Z4583,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1254,Z5956,Z1254,Z1254⟩,⟨(R u109 Z2326 109),Z7087,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u14 Z477 14),(R (R Z5197 u32 32) u96 96),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1486 93),Z6224,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2553 113),(R Z7504 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3384⟩,⟨⟨Z894,Z5400,Z894,Z894⟩,⟨Z1831,Z6546,Z1831,Z1831⟩,⟨(R u38 Z2751 38),(R (R Z7686 u24 24) u64 64),(R u38 Z2751 38),(R u38 Z2751 38)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4270 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),(R Z5694 u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2183 u108 108),Z6875,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3005⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4789 u72 72),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1332,Z6008,Z1332,Z1332⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7210,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3200⟩,⟨⟨(R Z536 u12 12),(R (R Z5258 u32 32) u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6350,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7545 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3430⟩,⟨⟨Z932,(R (R Z5443 u32 32) u96 96),Z932,Z932⟩,⟨Z1860,Z6654,Z1860,Z1860⟩,⟨(R Z2810 u39 39),Z7806,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4382,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R (R Z5736 u32 32) u96 96),Z1145,Z1145⟩,⟨(R u44 Z2243 44),(R Z6931 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3035⟩,⟨⟨Z340,(R Z4819 u72 72),Z340,Z340⟩,⟨(R u28 Z1370 28),Z6072,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u49 Z2491 49),Z7278,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3260⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5316 u32 32) u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1590 93),Z6396,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2650,(R Z7596 u64 64),Z2650,Z2650⟩,Z3496⟩,⟨⟨Z979,Z5527,Z979,Z979⟩,⟨(R u38 Z1943 38),Z6696,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7844,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3826⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4530 u32 32) u96 96),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1181,(R (R Z5752 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u45 Z2304 45),Z6993,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u28 Z3056 28)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4857 u32 32) u72 72) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u28 Z1415 28),Z6152,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2519 113),(R Z7361 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3321⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5361,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1758,(R Z6462 u24 24),Z1758,Z1758⟩,⟨(R Z2680 u120 120),(R Z7661 u24 24),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3581⟩,⟨⟨Z1005,(R (R Z5598 u32 32) u96 96),Z1005,Z1005⟩,⟨(R u103 Z2027 103),(R Z6778 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2962,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4010 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),Z5645,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2122 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2990⟩,⟨⟨(R u65 Z226 65),(R Z4715 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z5968,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2361 109),(R (R Z7117 u24 24) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z489 76),Z5206,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1490 93),Z6244,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2557 113),(R Z7509 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3395⟩,⟨⟨Z906,Z5409,Z906,Z906⟩,⟨(R u44 Z1835 44),Z6556,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2781 u102 102) u120 120),Z7745,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4298 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1125,(R Z5704 u120 120),Z1125,Z1125⟩,⟨Z2187,(R Z6882 u64 64),Z2187,Z2187⟩,Z3018⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4798 u72 72),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1353,Z6020,Z1353,Z1353⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7230 u24 24),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3206⟩,⟨⟨(R u76 Z542 76),(R (R (R Z5264 u32 32) u96 96) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6356 u24 24),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2614 113),(R Z7560 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3455⟩,⟨⟨Z941,(R (R Z5459 u32 32) u96 96),Z941,Z941⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6668,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u103 Z2830 103),(R Z7811 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,(R (R Z5740 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u44 Z2250 44),Z6954,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3042⟩,⟨⟨(R u103 Z344 103),(R Z4835 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1400,Z6084,Z1400,Z1400⟩,⟨(R u49 Z2496 49),(R Z7308 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3293⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5330,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z6412,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2654,Z7610,Z2654,Z2654⟩,Z3503⟩,⟨⟨Z985,(R (R Z5537 u32 32) u96 96),Z985,Z985⟩,⟨(R u103 (R u99 Z2004 99) 103),(R Z6712 u64 64),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u113 Z2921 113),(R Z7851 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3831⟩⟩,⟨⟨⟨Z160,(R (R Z4535 u32 32) u96 96),Z160,Z160⟩,⟨Z1193,(R Z5784 u120 120),Z1193,Z1193⟩,⟨(R u109 Z2314 109),Z7013,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u44 Z3066 44)⟩,⟨⟨(R Z429 u13 13),(R (R Z4864 u72 72) u120 120),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u28 (R Z1437 u12 12) 28),Z6172,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u49 Z2524 49),Z7383,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨Z776,(R (R Z5367 u32 32) u96 96),Z776,Z776⟩,⟨(R Z1762 u97 97),(R Z6474 u24 24),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2714 113),(R Z7665 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3587⟩,⟨⟨Z1019,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1019,Z1019⟩,⟨(R u38 Z2043 38),Z6800,(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z2969,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4039 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R (R Z5656 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z2151 44),(R Z6847 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2994⟩,⟨⟨Z247,(R (R (R Z4773 u32 32) u72 72) u96 96),Z247,Z247⟩,⟨(R u93 Z1299 93),Z5980,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2385 45),(R Z7151 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3158⟩,⟨⟨(R Z510 u78 78),(R Z5231 u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1494 93),Z6270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2576 49),Z7526,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3413⟩,⟨⟨Z921,(R (R Z5420 u32 32) u96 96),Z921,Z921⟩,⟨(R u99 Z1845 99),(R Z6568 u64 64),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2785 u102 102),Z7760,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4314,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,(R (R (R Z5713 u32 32) u96 96) u120 120),Z1136,Z1136⟩,⟨(R u44 Z2199 44),(R Z6900 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3026⟩,⟨⟨Z305,(R (R (R Z4802 u32 32) u72 72) u96 96),Z305,Z305⟩,⟨(R Z1357 u92 92),Z6034,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2469,(R (R Z7237 u24 24) u64 64),Z2469,Z2469⟩,Z3211⟩,⟨⟨(R u76 Z546 76),Z5274,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6371,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2628,(R Z7573 u24 24),Z2628,Z2628⟩,Z3462⟩,⟨⟨Z959,(R (R Z5463 u32 32) u96 96),Z959,Z959⟩,⟨(R u109 Z1917 109),Z6676,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u120 120),(R Z7817 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4499 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1170 u24 24),(R (R Z5744 u32 32) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2259 44),Z6963,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3046⟩,⟨⟨Z354,(R Z4842 u72 72),Z354,Z354⟩,⟨Z1404,(R Z6100 u64 64),Z1404,Z1404⟩,⟨(R u113 Z2507 113),(R Z7320 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5345,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,Z7625,Z2669,Z2669⟩,Z3527⟩,⟨⟨(R u28 Z991 28),(R (R Z5541 u32 32) u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z6730 u64 64),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,(R u113 Z2934 113),Z3849⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4542 u32 32) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1198,(R Z5847 u120 120),Z1198,Z1198⟩,⟨(R u109 Z2318 109),(R Z7026 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3079⟩,⟨⟨(R u65 Z446 65),(R Z4886 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),(R Z6186 u24 24),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2529 49),(R Z7394 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5371 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z6482 u24 24),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2731,(R Z7675 u24 24),Z2731,Z2731⟩,Z3613⟩,⟨⟨Z1027,Z5610,Z1027,Z1027⟩,⟨Z2048,Z6808,Z2048,Z2048⟩,Z2975,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1037 u92 92),Z5616,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6817 u64 64),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,Z2983⟩,⟨⟨(R u76 Z181 76),(R (R Z4550 u32 32) u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z5861,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2323 109),(R Z7067 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u14 Z465 14),(R (R Z4900 u72 72) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6212,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2550 113),Z7496,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5380,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R (R Z6491 u24 24) u64 64),Z1818,Z1818⟩,⟨(R u38 Z2748 38),(R Z7680 u24 24),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z5661 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2179,(R Z6862 u64 64),Z2179,Z2179⟩,Z2999⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(R Z4786 u72 72),(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u28 Z1322 28),Z5998,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2409 109),(R Z7203 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3196⟩,⟨⟨Z531,Z5252,Z531,Z531⟩,⟨(R u93 Z1499 93),Z6288,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2590 49),Z7542,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3424⟩,⟨⟨Z927,(R Z5439 u120 120),Z927,Z927⟩,⟨(R u99 Z1854 99),Z6620,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2792,(R Z7768 u64 64),Z2792,Z2792⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,(R (R Z5733 u32 32) u96 96),Z1142,Z1142⟩,⟨(R u99 Z2233 99),(R Z6916 u64 64),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3032⟩,⟨⟨(R Z323 u39 39),(R Z4812 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u28 Z1363 28),(R Z6055 u24 24),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u80 Z2481 80),Z7269,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3242⟩,⟨⟨Z564,(R Z5308 u120 120),Z564,Z564⟩,⟨(R u29 Z1567 29),Z6384,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2647,Z7589,Z2647,Z2647⟩,Z3489⟩,⟨⟨Z969,(R (R Z5510 u32 32) u96 96),Z969,Z969⟩,⟨(R u38 Z1936 38),Z6684,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7840,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4526 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1177,(R (R (R Z5749 u32 32) u96 96) u120 120),Z1177,Z1177⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6978 u24 24),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3051⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4854 u32 32) u72 72) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1410 u92 92),Z6146,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2514 113),(R Z7341 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3317⟩,⟨⟨Z741,Z5356,Z741,Z741⟩,⟨Z1736,(R Z6448 u64 64),Z1736,Z1736⟩,⟨(R Z2677 u120 120),(R Z7647 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3542⟩,⟨⟨Z999,Z5592,Z999,Z999⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z6763 u64 64),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,Z2952,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1041 u92 92),Z5636,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z2115 109),(R Z6824 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2987⟩,⟨⟨Z194,Z4587,Z194,Z194⟩,⟨(R u29 Z1255 29),Z5960,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2328 109),(R Z7095 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u14 Z478 14),Z5198,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1487 93),Z6228,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2554 113),(R Z7506 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3385⟩,⟨⟨Z900,Z5401,Z900,Z900⟩,⟨(R u44 Z1832 44),Z6548,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u38 Z2754 38),(R (R Z7687 u24 24) u64 64),(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4274,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),Z5699,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2184 u108 108),Z6876,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3006⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4792 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1342,Z6010,Z1342,Z1342⟩,⟨(R u109 Z2420 109),(R Z7215 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3201⟩,⟨⟨(R Z537 u12 12),(R (R Z5261 u32 32) u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1507 29),Z6352,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2605 113),Z7552,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3451⟩,⟨⟨Z933,(R (R Z5454 u32 32) u96 96),Z933,Z933⟩,⟨Z1863,Z6656,Z1863,Z1863⟩,⟨(R u103 Z2827 103),(R Z7807 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3762⟩⟩,⟨⟨⟨Z87,Z4422,Z87,Z87⟩,⟨Z1146,(R (R Z5737 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u44 Z2244 44),(R Z6947 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3037⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1375,Z6078,Z1375,Z1375⟩,⟨(R u49 Z2492 49),(R Z7282 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3261⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5323 u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1591 93),(R Z6400 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2651,Z7606,Z2651,Z2651⟩,Z3498⟩,⟨⟨Z980,(R (R Z5532 u32 32) u96 96),Z980,Z980⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z6700 u64 64),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7846,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4531 u32 32) u96 96),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1184,Z5773,Z1184,Z1184⟩,⟨(R u45 Z2306 45),(R Z7000 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u44 Z3060 44)⟩,⟨⟨Z406,(R (R (R Z4858 u32 32) u72 72) u96 96),Z406,Z406⟩,⟨(R u28 Z1417 28),Z6160,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7371,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3323⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5362,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6464 u24 24),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u49 Z2682 49),(R Z7662 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3582⟩,⟨⟨(R u28 Z1009 28),(R (R Z5601 u32 32) u96 96),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2030,Z6793,Z2030,Z2030⟩,Z2965,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4011 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1065,(R Z5648 u120 120),Z1065,Z1065⟩,⟨(R Z2133 u97 97),Z6840,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2991⟩,⟨⟨(R u65 Z227 65),Z4727,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z5974,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7136 u64 64),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z499 76),(R (R Z5211 u32 32) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1491 93),(R Z6246 u24 24),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2558 113),(R Z7510 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3397⟩,⟨⟨Z907,(R Z5413 u120 120),Z907,Z907⟩,⟨(R u44 Z1836 44),Z6560,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2782 u120 120),Z7746,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4299 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,(R (R Z5710 u32 32) u96 96),Z1133,Z1133⟩,⟨(R Z2188 u108 108),(R Z6883 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3021⟩,⟨⟨Z300,(R Z4799 u72 72),Z300,Z300⟩,⟨(R Z1354 u92 92),Z6024,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2424 109),(R Z7232 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3207⟩,⟨⟨(R u76 Z543 76),(R (R Z5265 u32 32) u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1531 93),Z6362,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7568 u24 24),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3456⟩,⟨⟨Z945,(R (R (R Z5460 u32 32) u96 96) u120 120),Z945,Z945⟩,⟨(R u45 (R u38 Z1880 38) 45),(R Z6670 u64 64),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2831,(R Z7814 u64 64),Z2831,Z2831⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4459,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R (R Z5741 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u44 Z2253 44),(R Z6958 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3043⟩,⟨⟨(R u103 Z345 103),(R Z4836 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1401,Z6092,Z1401,Z1401⟩,⟨(R u49 Z2497 49),Z7310,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3296⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5340,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z6420,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2662,(R Z7611 u64 64),Z2662,Z2662⟩,Z3505⟩,⟨⟨Z986,(R (R (R Z5538 u32 32) u96 96) u120 120),Z986,Z986⟩,⟨(R u103 Z2007 103),(R Z6719 u24 24),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2927 113),(R Z7852 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3835⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4537 u32 32) u96 96) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1195,Z5786,Z1195,Z1195⟩,⟨(R u109 Z2315 109),Z7014,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u28 Z3067 28)⟩,⟨⟨(R u65 Z434 65),(R Z4865 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u28 (R Z1438 u12 12) 28) u32 32),Z6178,(R (R u28 (R Z1438 u12 12) 28) u32 32),(R (R u28 (R Z1438 u12 12) 28) u32 32)⟩,⟨(R u49 Z2525 49),(R Z7387 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3328⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5368 u32 32) u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6476 u24 24),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3589⟩,⟨⟨Z1021,(R (R Z5605 u32 32) u96 96),Z1021,Z1021⟩,⟨(R u38 Z2044 38),Z6801,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2970,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4043 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R (R Z5657 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z2152 44),Z6857,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2995⟩,⟨⟨(R u14 Z249 14),(R Z4774 u72 72),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1304,(R Z5982 u24 24),Z1304,Z1304⟩,⟨(R u45 Z2386 45),Z7158,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z512,(R (R Z5236 u32 32) u96 96),Z512,Z512⟩,⟨(R u93 Z1495 93),Z6272,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2577 49),Z7527,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3417⟩,⟨⟨Z922,Z5424,Z922,Z922⟩,⟨(R u99 Z1847 99),Z6606,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2786 u102 102) u120 120),Z7761,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R (R Z5714 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2205,(R Z6905 u24 24),Z2205,Z2205⟩,Z3028⟩,⟨⟨Z306,(R Z4803 u72 72),Z306,Z306⟩,⟨Z1358,Z6036,Z1358,Z1358⟩,⟨(R u80 Z2471 80),Z7249,(R u80 Z2471 80),(R u80 Z2471 80)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z548 76),(R Z5294 u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1553,Z6372,Z1553,Z1553⟩,⟨Z2633,(R Z7574 u24 24),Z2633,Z2633⟩,Z3464⟩,⟨⟨Z960,Z5466,Z960,Z960⟩,⟨(R u38 Z1927 38),Z6678,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2841,Z7833,Z2841,Z2841⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1171 u24 24),(R (R Z5745 u32 32) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2263 44),(R Z6972 u24 24),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3047⟩,⟨⟨Z357,(R Z4846 u72 72),Z357,Z357⟩,⟨Z1406,Z6116,Z1406,Z1406⟩,⟨(R u113 Z2508 113),Z7322,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3313 u96 96)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z5349,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2670,(R Z7626 u64 64),Z2670,Z2670⟩,Z3531⟩,⟨⟨Z992,Z5569,Z992,Z992⟩,⟨(R u103 Z2013 103),(R Z6736 u24 24),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u113 Z2939 113),Z3850⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4543 u32 32) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1199,(R Z5848 u120 120),Z1199,Z1199⟩,⟨(R u109 Z2319 109),Z7029,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3080⟩,⟨⟨(R u65 Z447 65),(R Z4887 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),(R Z6187 u24 24),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2530 49),(R Z7489 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5372 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u99 Z1800 99),(R Z6484 u24 24),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2734,(R Z7676 u24 24),Z2734,Z2734⟩,Z3620⟩,⟨⟨Z1028,Z5612,Z1028,Z1028⟩,⟨Z2049,Z6810,Z2049,Z2049⟩,Z2976,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,Z5633,Z1038,Z1038⟩,⟨Z2083,(R Z6819 u24 24),Z2083,Z2083⟩,Z2984⟩,⟨⟨(R u76 Z182 76),(R (R Z4551 u32 32) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R Z5869 u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2324 109),(R Z7083 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u14 Z466 14),(R Z4901 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1484 93),Z6214,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2551 113),(R Z7500 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5381,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1829 44),(R (R Z6492 u24 24) u64 64),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2749,(R (R Z7681 u24 24) u64 64),Z2749,Z2749⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4262,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R (R Z5662 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2180,Z6869,Z2180,Z2180⟩,Z3000⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R Z4787 u72 72),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u28 Z1323 28),Z6000,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7205,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3198⟩,⟨⟨(R Z534 u12 12),(R Z5254 u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1500,(R Z6290 u64 64),Z1500,Z1500⟩,⟨(R u113 Z2602 113),Z7543,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3427⟩,⟨⟨Z930,Z5441,Z930,Z930⟩,⟨Z1856,(R Z6626 u64 64),Z1856,Z1856⟩,⟨Z2794,Z7803,Z2794,Z2794⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4378 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1143,(R (R (R Z5734 u32 32) u96 96) u120 120),Z1143,Z1143⟩,⟨(R u99 Z2235 99),Z6922,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3033⟩,⟨⟨(R Z325 u39 39),(R (R (R Z4815 u32 32) u72 72) u96 96),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u28 Z1368 28),(R Z6056 u24 24),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R Z2482 u108 108),Z7270,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3244⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5309 u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1568 29),Z6388,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2648,Z7591,Z2648,Z2648⟩,Z3493⟩,⟨⟨Z970,(R (R Z5521 u32 32) u96 96),Z970,Z970⟩,⟨(R u38 Z1937 38),(R Z6688 u64 64),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2863 u24 24),(R Z7841 u64 64),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3821⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4527 u32 32) u96 96),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1179,(R (R Z5750 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6979 u24 24),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3052⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R (R Z4855 u32 32) u72 72) u96 96) u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),Z6148,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3319⟩,⟨⟨Z742,(R Z5359 u120 120),Z742,Z742⟩,⟨Z1752,(R Z6454 u24 24),Z1752,Z1752⟩,⟨Z2678,(R Z7649 u24 24),Z2678,Z2678⟩,Z3566⟩,⟨⟨(R u28 Z1003 28),Z5593,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6771,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z2958,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4007 u32 32) u72 72) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z5638,Z1042,Z1042⟩,⟨(R u109 Z2116 109),(R Z6825 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2988⟩,⟨⟨(R u1 Z195 1),(R Z4679 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1260 29),Z5962,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2356 109),(R Z7110 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z483 u12 12),(R Z5204 u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R Z6232 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2555 113),(R Z7507 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3392⟩,⟨⟨Z904,(R Z5404 u120 120),Z904,Z904⟩,⟨(R u44 Z1833 44),Z6550,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2769,Z7742,Z2769,Z2769⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4286,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),Z5701,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2185 u108 108),(R Z6877 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3009⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4796 u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1343,Z6012,Z1343,Z1343⟩,⟨(R u109 Z2421 109),Z7217,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3202⟩,⟨⟨(R u76 Z539 76),(R (R Z5262 u32 32) u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6354 u24 24),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2612 113),(R Z7556 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3452⟩,⟨⟨Z934,(R (R Z5457 u32 32) u96 96),Z934,Z934⟩,⟨(R Z1870 u108 108),Z6660,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2828,Z7809,Z2828,Z2828⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4426 u32 32) u96 96),Z88,Z88⟩,⟨Z1147,(R (R Z5738 u32 32) u96 96),Z1147,Z1147⟩,⟨(R u44 Z2245 44),Z6949,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3038⟩,⟨⟨(R u103 Z342 103),(R Z4828 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,Z6080,Z1380,Z1380⟩,⟨(R u49 Z2493 49),Z7285,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3263⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5325,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1592 93),(R Z6402 u24 24),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2652,Z7607,Z2652,Z2652⟩,Z3500⟩,⟨⟨Z983,(R (R Z5535 u32 32) u96 96),Z983,Z983⟩,⟨(R (R u38 Z1948 38) u46 46),Z6704,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u49 Z2895 49),(R Z7847 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3829⟩⟩,⟨⟨⟨Z141,(R (R Z4533 u32 32) u96 96),Z141,Z141⟩,⟨Z1186,Z5776,Z1186,Z1186⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z7010,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,(R u28 Z3061 28)⟩,⟨⟨(R u1 Z408 1),(R Z4861 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1422 28),Z6164,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2522,Z7375,Z2522,Z2522⟩,Z3325⟩,⟨⟨(R u80 Z755 80),(R (R Z5363 u32 32) u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z6470 u24 24),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 Z2708 113),(R Z7663 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3585⟩,⟨⟨Z1016,(R (R Z5602 u32 32) u96 96),Z1016,Z1016⟩,⟨(R u38 Z2041 38),(R Z6794 u24 24),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z2967,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4027 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R Z5649 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2136,Z6842,Z2136,Z2136⟩,Z2992⟩,⟨⟨(R u65 Z232 65),(R Z4768 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5976,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2382,Z7146,Z2382,Z2382⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z500 76),Z5223,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1492 93),(R Z6248 u24 24),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2574,(R (R Z7511 u24 24) u64 64),Z2574,Z2574⟩,Z3399⟩,⟨⟨Z908,Z5415,Z908,Z908⟩,⟨Z1837,Z6564,Z1837,Z1837⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7747 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4301,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,(R (R Z5711 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2189,(R Z6889 u24 24),Z2189,Z2189⟩,Z3022⟩,⟨⟨Z302,(R Z4800 u72 72),Z302,Z302⟩,⟨(R Z1355 u92 92),(R Z6026 u64 64),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2435,(R Z7233 u24 24),Z2435,Z2435⟩,Z3208⟩,⟨⟨(R u76 Z544 76),(R (R Z5266 u32 32) u96 96),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1533 93),Z6364,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2616 113),(R Z7570 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3458⟩,⟨⟨Z957,(R (R Z5461 u32 32) u96 96),Z957,Z957⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6672 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),Z7815,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4470 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z5742 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u44 Z2254 44),(R Z6959 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3044⟩,⟨⟨(R u103 Z346 103),(R Z4837 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1402,Z6096,Z1402,Z1402⟩,⟨(R u49 Z2505 49),Z7312,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3302⟩,⟨⟨(R u14 Z688 14),(R (R Z5341 u32 32) u96 96),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1604 u96 96),Z6426,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2663,Z7618,Z2663,Z2663⟩,Z3506⟩,⟨⟨Z988,(R (R Z5539 u32 32) u96 96),Z988,Z988⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6726,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,(R u113 Z2928 113),Z3843⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4538 u32 32) u96 96) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1196,Z5787,Z1196,Z1196⟩,⟨(R u109 Z2316 109),(R Z7015 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u44 (R u28 Z3068 28) 44)⟩,⟨⟨(R u65 Z440 65),(R Z4867 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u28 (R Z1439 u12 12) 28) u32 32),Z6180,(R (R u28 (R Z1439 u12 12) 28) u32 32),(R (R u28 (R Z1439 u12 12) 28) u32 32)⟩,⟨(R u49 Z2526 49),Z7390,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3335⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R (R Z5369 u32 32) u96 96) u120 120),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z6478 u24 24),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2720 113),(R Z7673 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3594⟩,⟨⟨Z1022,(R (R Z5606 u32 32) u96 96),Z1022,Z1022⟩,⟨(R u38 Z2045 38),(R Z6805 u64 64),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2972,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4210 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z5658 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,Z6858,Z2156,Z2156⟩,Z2996⟩,⟨⟨(R u14 Z261 14),(R (R Z4780 u72 72) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1307,(R Z5984 u24 24),Z1307,Z1307⟩,⟨(R u45 Z2394 45),Z7165,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z524,Z5237,Z524,Z524⟩,⟨(R u93 Z1496 93),Z6274,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2579 49),(R Z7530 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3418⟩,⟨⟨Z923,(R (R Z5432 u32 32) u96 96),Z923,Z923⟩,⟨(R u99 Z1848 99),Z6608,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2787,(R Z7762 u64 64),Z2787,Z2787⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4326 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R (R Z5715 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u99 Z2229 99),Z6907,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3029⟩,⟨⟨Z308,(R (R Z4809 u72 72) u120 120),Z308,Z308⟩,⟨(R Z1359 u92 92),Z6046,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2475,(R Z7256 u64 64),Z2475,Z2475⟩,(R Z3234 u64 64)⟩,⟨⟨Z550,(R Z5299 u120 120),Z550,Z550⟩,⟨(R u29 Z1564 29),Z6378,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2639,(R Z7575 u24 24),Z2639,Z2639⟩,Z3465⟩,⟨⟨Z962,Z5470,Z962,Z962⟩,⟨(R u38 Z1928 38),Z6680,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2843,Z7834,Z2843,Z2843⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4513 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),(R (R Z5746 u32 32) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6974 u24 24),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3048⟩,⟨⟨Z360,(R (R (R Z4849 u32 32) u72 72) u96 96),Z360,Z360⟩,⟨(R Z1407 u92 92),Z6120,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2510 113),Z7324,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5350,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1712,Z6436,Z1712,Z1712⟩,⟨Z2674,(R Z7631 u64 64),Z2674,Z2674⟩,Z3533⟩,⟨⟨Z993,Z5580,Z993,Z993⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6746,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z2942,Z3852⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4545 u32 32) u96 96),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1200,Z5850,Z1200,Z1200⟩,⟨(R u109 Z2320 109),(R Z7030 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3083⟩,⟨⟨(R u65 Z452 65),(R Z4888 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1472 29),(R Z6188 u24 24),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2531 49),Z7491,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5375,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z6486 u24 24),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u38 Z2737 38),(R (R Z7677 u24 24) u64 64),(R u38 Z2737 38),(R u38 Z2737 38)⟩,Z3632⟩,⟨⟨Z1031,(R Z5613 u120 120),Z1031,Z1031⟩,⟨Z2050,Z6812,Z2050,Z2050⟩,Z2978,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3994 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1039 u92 92),(R Z5634 u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u45 Z2089 45),(R Z6821 u24 24),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2985⟩,⟨⟨(R u76 Z187 76),Z4579,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),Z5935,(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2325 109),Z7085,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u14 Z476 14),(R Z4903 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1485 93),Z6216,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2552 113),(R Z7502 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3382⟩,⟨⟨Z883,(R Z5399 u120 120),Z883,Z883⟩,⟨Z1830,Z6540,Z1830,Z1830⟩,⟨(R u38 Z2750 38),(R (R Z7684 u24 24) u64 64),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4266,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1116 u24 24),Z5669,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2182,(R Z6873 u64 64),Z2182,Z2182⟩,Z3003⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4788 u32 32) u72 72) u96 96),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1327,Z6006,Z1327,Z1327⟩,⟨(R u109 Z2411 109),Z7207,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3199⟩,⟨⟨(R Z535 u12 12),Z5257,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1505 29),(R Z6292 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2603 113),Z7544,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3428⟩,⟨⟨Z931,Z5442,Z931,Z931⟩,⟨Z1857,(R Z6628 u64 64),Z1857,Z1857⟩,⟨Z2796,Z7805,Z2796,Z2796⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4379 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,(R (R Z5735 u32 32) u96 96),Z1144,Z1144⟩,⟨(R Z2238 u108 108),Z6924,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3034⟩,⟨⟨(R Z326 u39 39),(R Z4816 u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u28 Z1369 28),Z6064,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u49 Z2490 49),(R Z7271 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3258⟩,⟨⟨(R u76 Z593 76),Z5314,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1569 29),Z6392,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2649,Z7594,Z2649,Z2649⟩,Z3495⟩,⟨⟨Z971,Z5526,Z971,Z971⟩,⟨(R u38 Z1940 38),Z6692,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7842 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4529 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1180,(R (R Z5751 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u45 Z2303 45),(R (R Z6981 u24 24) u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u44 Z3055 44)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4856 u32 32) u72 72) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1412,Z6150,Z1412,Z1412⟩,⟨(R u113 Z2517 113),Z7354,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3320⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5360,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1753,(R Z6456 u24 24),Z1753,Z1753⟩,⟨(R Z2679 u120 120),(R (R Z7651 u24 24) u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3575⟩,⟨⟨(R u28 Z1004 28),Z5595,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6774,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z2959,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4009 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z5643 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),(R Z6826 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2989⟩,⟨⟨(R u65 Z221 65),Z4691,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z5964,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2358 109),(R Z7112 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u76 Z488 76),Z5205,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1489 93),Z6240,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2556 113),(R Z7508 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3393⟩,⟨⟨Z905,Z5405,Z905,Z905⟩,⟨Z1834,Z6552,Z1834,Z1834⟩,⟨Z2778,Z7743,Z2778,Z2778⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4297 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,(R Z5702 u120 120),Z1124,Z1124⟩,⟨(R Z2186 u108 108),(R Z6880 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3011⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4797 u72 72),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1351,Z6016,Z1351,Z1351⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7228 u24 24),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3205⟩,⟨⟨(R u76 Z541 76),(R (R Z5263 u32 32) u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1509 29),(R Z6355 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7559,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3454⟩,⟨⟨Z936,(R (R Z5458 u32 32) u96 96),Z936,Z936⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,⟨(R u103 Z2829 103),Z7810,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4430,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R (R Z5739 u32 32) u96 96) u120 120),Z1148,Z1148⟩,⟨(R u44 Z2248 44),Z6951,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3041⟩,⟨⟨Z343,(R Z4831 u72 72),Z343,Z343⟩,⟨Z1386,Z6082,Z1386,Z1386⟩,⟨(R u49 Z2494 49),(R Z7291 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3291⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5328,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R Z6404 u24 24),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2653,Z7609,Z2653,Z2653⟩,Z3501⟩,⟨⟨Z984,(R (R Z5536 u32 32) u96 96),Z984,Z984⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6708 u64 64),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2916,(R Z7848 u64 64),Z2916,Z2916⟩,Z3830⟩⟩,⟨⟨⟨Z153,(R (R Z4534 u32 32) u96 96),Z153,Z153⟩,⟨Z1191,(R Z5783 u120 120),Z1191,Z1191⟩,⟨(R u109 Z2313 109),Z7011,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u44 (R u28 Z3062 28) 44)⟩,⟨⟨(R u1 Z415 1),(R Z4862 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 Z1428 28),(R Z6168 u64 64),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u49 Z2523 49),(R Z7376 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3326⟩,⟨⟨(R u80 Z757 80),(R (R Z5366 u32 32) u96 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6472 u24 24),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2713 113),(R Z7664 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3586⟩,⟨⟨Z1018,(R (R Z5603 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u38 Z2042 38),Z6798,(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2968,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4035 u72 72) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R (R Z5653 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z2150 44),Z6843,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2993⟩,⟨⟨Z244,(R Z4770 u72 72),Z244,Z244⟩,⟨(R u93 Z1293 93),Z5978,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2383 45),Z7150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z501 76),(R (R Z5224 u32 32) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),Z6256,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2575,Z7523,Z2575,Z2575⟩,Z3401⟩,⟨⟨Z920,Z5416,Z920,Z920⟩,⟨(R u44 Z1838 44),(R Z6566 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z7758 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4302,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,(R (R Z5712 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u44 Z2192 44),Z6899,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3023⟩,⟨⟨Z303,(R Z4801 u72 72),Z303,Z303⟩,⟨(R Z1356 u92 92),(R Z6028 u64 64),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7235 u24 24),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3209⟩,⟨⟨(R u76 Z545 76),(R (R Z5267 u32 32) u96 96),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1535 93),Z6370,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7572 u24 24),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3460⟩,⟨⟨Z958,(R (R Z5462 u32 32) u96 96),Z958,Z958⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6674,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2833 103),(R Z7816 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4474,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z5743 u32 32) u96 96) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2256 44),Z6961,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3045⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4838 u32 32) u72 72) u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1403,(R Z6098 u64 64),Z1403,Z1403⟩,⟨(R u113 Z2506 113),(R Z7319 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3311 u120 120)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5342,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6428,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2668,(R Z7622 u64 64),Z2668,Z2668⟩,Z3521⟩,⟨⟨Z989,(R (R Z5540 u32 32) u96 96),Z989,Z989⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6729,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,(R u113 Z2933 113),Z3847⟩⟩,⟨⟨⟨Z164,(R (R (R Z4539 u32 32) u96 96) u120 120),Z164,Z164⟩,⟨Z1197,Z5842,Z1197,Z1197⟩,⟨(R u109 Z2317 109),Z7022,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u44 (R u28 Z3072 28) 44)⟩,⟨⟨(R u65 Z441 65),(R (R Z4885 u72 72) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z6184,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2528 49),(R Z7391 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5370 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z6480 u24 24),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2726 113),(R Z7674 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3596⟩,⟨⟨Z1025,(R (R Z5607 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u38 Z2046 38),(R Z6806 u24 24),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2973,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4211 u32 32) u96 96),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1088 93),(R (R (R Z5659 u32 32) u96 96) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2170,Z6860,Z2170,Z2170⟩,Z2997⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R Z4783 u72 72),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨(R u28 Z1309 28),Z5990,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u45 Z2395 45),(R Z7172 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z525,(R Z5243 u120 120),Z525,Z525⟩,⟨(R u93 Z1497 93),Z6280,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2586 49),Z7540,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3420⟩,⟨⟨Z924,Z5433,Z924,Z924⟩,⟨(R u99 Z1850 99),Z6610,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2789,(R Z7765 u64 64),Z2789,Z2789⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4342,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R (R Z5716 u32 32) u96 96),Z1140,Z1140⟩,⟨(R u99 Z2230 99),Z6909,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3030⟩,⟨⟨Z321,(R Z4810 u72 72),Z321,Z321⟩,⟨Z1360,Z6052,Z1360,Z1360⟩,⟨(R u80 Z2476 80),Z7266,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3235 u64 64)⟩,⟨⟨Z554,Z5300,Z554,Z554⟩,⟨(R u29 Z1565 29),Z6380,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2645,(R Z7576 u24 24),Z2645,Z2645⟩,Z3467⟩,⟨⟨Z967,(R Z5490 u120 120),Z967,Z967⟩,⟨(R u38 Z1930 38),Z6682,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2846,Z7835,Z2846,Z2846⟩,Z3799⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4514 u32 32) u96 96),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1173 u24 24),(R (R (R Z5747 u32 32) u96 96) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6976 u24 24),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3049⟩,⟨⟨Z366,(R (R (R Z4852 u32 32) u72 72) u96 96),Z366,Z366⟩,⟨(R Z1408 u92 92),(R Z6122 u24 24),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2511 113),(R Z7335 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z5352 u32 32) u96 96),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u38 Z1723 38),Z6440,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2675 u120 120),(R Z7644 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3536⟩,⟨⟨(R u28 Z997 28),(R Z5583 u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6747 u64 64),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z2946,Z3854⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4546 u32 32) u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1228,Z5851,Z1228,Z1228⟩,⟨(R u109 Z2321 109),(R Z7035 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3089⟩,⟨⟨Z455,(R (R Z4898 u72 72) u120 120),Z455,Z455⟩,⟨(R u29 Z1474 29),Z6196,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2532 49),Z7493,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5378 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z6488 u24 24),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u38 Z2742 38),(R Z7678 u24 24),(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3633⟩,⟨⟨Z1034,Z5614,Z1034,Z1034⟩,⟨(R Z2055 u39 39),Z6813,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2979,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29887 ok29887)
