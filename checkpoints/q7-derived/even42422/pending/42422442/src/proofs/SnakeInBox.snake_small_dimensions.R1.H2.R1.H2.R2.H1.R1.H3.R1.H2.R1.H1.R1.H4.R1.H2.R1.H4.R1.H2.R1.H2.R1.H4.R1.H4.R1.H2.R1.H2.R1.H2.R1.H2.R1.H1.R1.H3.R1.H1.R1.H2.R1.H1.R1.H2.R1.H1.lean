import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 1153030365385375752) (lf 57349)) (node (lf 237585) (lf 7084360451406527102992) (lf 140753998102576) (lf 237585)) (node (lf 565315) (lf 139650191573046) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1130538755527983112) (lf 16577798375) (lf 16577798375))) (node (node (lf 40133852274697) (lf 79169669586960) (lf 972855590743572494) (lf 40133852274697)) (node (lf 90673421238059478307651620) (lf 123155503644696) (lf 1153056757825585222) (lf 90673421238059478307651620)) (node (lf 16040681615) (lf 1008900880974118956) (lf 16040681615) (lf 16040681615)) (node (lf 7584211049) (lf 891797948437413910) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140973581) (lf 783720904101576748) (lf 7969741119849947774998) (lf 1140973581)) (node (lf 64325255864357) (lf 1143997876692221976) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603593) (lf 1008905279020630068) (lf 48934106603593) (lf 48934106603593)) (node (lf 7047159865) (lf 17181138992) (lf 7047159865) (lf 7047159865))) (node (node (lf 118207768879251) (lf 1144031961552699459) (lf 1153030367264423972) (lf 118207768879251)) (node (lf 499755) (lf 9371810766343270563868) (lf 499755) (lf 499755)) (node (lf 17114587351) (lf 1080981565829988424) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 1130538762238869612) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3440987) (lf 639588116121894924) (lf 1597579)) (node (lf 303139) (lf 864770298930003984) (lf 8707836081472738623544) (lf 303139)) (node (lf 97926681115943859833552900) (lf 688204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638249700) (lf 891797947766325260) (lf 15638249700) (lf 15638249700))) (node (node (lf 1006739467) (lf 83567984533528) (lf 8707754993589701623822) (lf 1006739467)) (node (lf 26941189316623) (lf 6715398552731947221016) (lf 1153055660595642472) (lf 26941189316623)) (node (lf 7584096329) (lf 8264961095818015064110) (lf 7584096329) (lf 7584096329)) (node (lf 140753663525096) (lf 1130504672546062372) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 401425) (lf 98966986260532) (lf 8707745990788493377558) (lf 401425)) (node (lf 9002857885867424759956) (lf 10469605404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 1080963973643829302) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 891820488761327684) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 684626313834856464) (lf 7969876236634862157862) (lf 5972893719)) (node (lf 2056363) (lf 1080949679992766492) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 123153624596556) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 9076437670186895654920) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 7305793435686459179020) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 1008885487811330064) (lf 8707755023276515573828) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 16107143280) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 1130511268139532302) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81000833945388945089052676) (lf 85767007789084) (lf 7231871355800711905300) (lf 81000833945388945089052676)) (node (lf 1071961176664260750) (lf 819738699897421848) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 1144009971320127534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615604) (lf 137999849750566) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7748434236364146507923) (lf 105561438314560) (lf 9003074039953478221846) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9371720694350722990108) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 1008911876090298432) (lf 1827019) (lf 1827019)) (node (lf 141304358772929) (lf 972886381565771846) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 101715094462613) (lf 9371648630159615164432) (lf 140749836845104) (lf 101715094462613)) (node (lf 12685058221) (lf 105564659515436) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 9372026976508780085344) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 1153003977105915912) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 1153051256375050252) (lf 2617368583)) (node (lf 3154485291) (lf 702645109854011416) (lf 1153051260133146692) (lf 3154485291)) (node (lf 57730333745161) (lf 7084369473998944649260) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192090799) (lf 882790749048438804) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907479523460) (lf 12215148598) (lf 8781695095570539806740) (lf 774704907479523460)) (node (lf 11216124835161333661712) (lf 83567984574488) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122610110881991) (lf 8855301945472603127860) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805189939383) (lf 138001057775664) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516071190661) (lf 5637767235) (lf 1098968476816900132) (lf 99516071190661)) (node (lf 3825655833) (lf 810733703155580956) (lf 3825655833) (lf 3825655833)) (node (lf 6241820701) (lf 9371954901322555981888) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 1130538760896692312) (lf 3547567) (lf 3547567))) (node (node (lf 1269907) (lf 7084324422609508073488) (lf 1062968266563715120) (lf 1269907)) (node (lf 12819292335) (lf 105565196386356) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 1130504670667014152) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 7969822176946659196936) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3391829) (lf 1153040260990173192) (lf 548871)) (node (lf 532505) (lf 8264952072126085890064) (lf 8707746009480191049784) (lf 532505)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 698139315498287116) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740205143286557491204) (lf 1080943082922860560) (lf 7969822180245194080270) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 6420241640352802766872) (lf 1153049062452035672) (lf 130303739125925)) (node (lf 130856783528134) (lf 1008900882853265452) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722695729) (lf 1130531059885998102) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473615) (lf 94562832375852) (lf 891795194289455126) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 9371909843336049639448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348761) (lf 1008905280899776564) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338057388088) (lf 891813891691561016) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118209782145171) (lf 131949717749827) (lf 8707908128071660404772) (lf 118209782145171)) (node (lf 1548467) (lf 1008892084880998428) (lf 1548467) (lf 1548467)) (node (lf 141302345490649) (lf 131949717749832) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440925) (lf 1130538762775740532) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3195235) (lf 6789140486433576091660) (lf 1089541)) (node (lf 1400995) (lf 9371810759746200797200) (lf 9003056044246666379320) (lf 1400995)) (node (lf 125357547602052) (lf 1015884) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 1044920335097200652) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 1080971123154092056) (lf 9002983963562884136974) (lf 13624254603)) (node (lf 61026049777679) (lf 7895990173451506008088) (lf 1153055660864077932) (lf 61026049777679)) (node (lf 1513271053890715664) (lf 8265006131814288850990) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 16577880275) (lf 1130512369127571492) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 100066497888310) (lf 8560181045397803286550) (lf 79724123619464)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 123159866687640) (lf 963870381587398710) (lf 123159866687640) (lf 123159866687640)) (node (lf 115457101795695841518534718) (lf 1044942876092203076) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1677893641) (lf 9371630615761105649680) (lf 8560181054193896308774) (lf 1677893641)) (node (lf 4362575925) (lf 8855401011470265925660) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 139646433460300) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 7305577260705321746440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 9076680866765797359628) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1008885489690476560) (lf 8560262135479863541828) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 8264925065921484406828) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080994218402152620) (lf 1130531059349127182) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321394720907) (lf 963856087936163868) (lf 7305793440084505690132) (lf 86321394720907)) (node (lf 26941189365777) (lf 8264961083723387158552) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 9371954891426951331886) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 891803996086911014) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004497941) (lf 5100863523) (lf 1153052356557783062) (lf 29139004497941)) (node (lf 135801968418967) (lf 783712102706954268) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056403) (lf 1008911876090331200) (lf 2056403) (lf 2056403)) (node (lf 141304291655872) (lf 1062958374113345606) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 119309428007063) (lf 100065222246416) (lf 1062957271447273520) (lf 119309428007063)) (node (lf 4362592303) (lf 123156845821996) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 698134917183275016) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 7305658325498614562824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 6051207674188580175886) (lf 4765048839)) (node (lf 11745452171) (lf 8855139800492854706200) (lf 1153056757691367492) (lf 11745452171)) (node (lf 1925323) (lf 864785692092792876) (lf 1925323) (lf 1925323)) (node (lf 140203907735727) (lf 1044920335634071572) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96216999387275) (lf 1597512) (lf 1153055654958497812) (lf 96216999387275)) (node (lf 12148170899) (lf 1080947480969412632) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 98961684234292) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 138001997414448) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810733705035423890) (lf 131948912148547) (lf 7969822192339821985828) (lf 810733705035423890)) (node (lf 11511056563710617616408) (lf 819740899725983772) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101304989) (lf 5637767240) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 1130533264412213352) (lf 3260681) (lf 3260681))) (node (node (lf 10478164998020038557708) (lf 8855211853688846254096) (lf 1062977062656868400) (lf 10478164998020038557708)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1130512367248523272) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 7305793433487435923464) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 9076842994153359736840) (lf 1204357)) (node (lf 794689) (lf 819734301850910736) (lf 1153029269094957112) (lf 794689)) (node (lf 1613893) (lf 139650862661696) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 747682759690207244) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 878296495538143256) (lf 7305793436785970806798) (lf 84122371432581)) (node (lf 130304812884109) (lf 774702703623634968) (lf 9076897081329353392216) (lf 130304812884109)) (node (lf 130856783495310) (lf 7084360467899201519662) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192107241) (lf 1130534358420930582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 1080958476085649452) (lf 140747555078166) (lf 26939175837705)) (node (lf 103916265447589) (lf 9372026936926361485336) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332377) (lf 864791189114060854) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089211) (lf 1130531062167699512) (lf 2089211) (lf 2089211))) (node (node (lf 963870386017198226) (lf 5756068777307456864272) (lf 9076861023945032040484) (lf 963870386017198226)) (node (lf 1564851) (lf 85767544733724) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 131948912214092) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 630578717843881992) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 7231871351402665394188) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 1008885487811231760) (lf 9076861034940148318264) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 16107044948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 1071941932861472780) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 10940022812) (lf 9003074035555431710734) (lf 1155085)) (node (lf 131403384971431) (lf 7084360455804573614104) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 963865983540854830) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 1062939682415673380) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 107215269232704) (lf 8707836062781040951318) (lf 1543675923)) (node (lf 65424633159703) (lf 6715389547731715719196) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 1008906378532257846) (lf 680011) (lf 680011)) (node (lf 140204310388927) (lf 1071964473856475204) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48929945329673) (lf 6641530507245635469328) (lf 8707908129171172032550) (lf 48929945329673)) (node (lf 4094074909) (lf 1008892086760243228) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 1144037459110920276) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 9002677715489687502856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 1153030365653811212) (lf 13221798021)) (node (lf 127005875364007) (lf 1143993478646038544) (lf 1153040265016705092) (lf 127005875364007)) (node (lf 7047028805) (lf 810742495758942252) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 1130534357884059662) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 85770229014556) (lf 1153029266679037972) (lf 95117487743109)) (node (lf 62125695688721) (lf 864774696171208728) (lf 62125695688721) (lf 62125695688721)) (node (lf 47834326425623) (lf 819754093865517108) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 1044926383417786406) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 5637734467) (lf 7305658340891777351716) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 9371729701549977747484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 1008911876090396736) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 140750777180230) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007049) (lf 9664364560) (lf 140750642249776) (lf 119309428007049)) (node (lf 516151) (lf 100067235512366) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 698140414741495816) (lf 6778560549) (lf 6778560549)) (node (lf 3211577) (lf 882780298319101960) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 7231862345302922264590) (lf 13355786375)) (node (lf 26941055131685) (lf 95667712540696) (lf 9003056051943247773766) (lf 26941055131685)) (node (lf 5167996941) (lf 94563100852268) (lf 5167996941) (lf 5167996941)) (node (lf 17114718439) (lf 1130537656821645332) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745239183) (lf 15033720928) (lf 7231862349700968775702) (lf 11745239183)) (node (lf 16308920467) (lf 963853888912982040) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571270) (lf 98964368588852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913369) (lf 138004279394352) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237015) (lf 139646433067075) (lf 9076626836764408348708) (lf 1237015)) (node (lf 106115288703129) (lf 9371765730346996776988) (lf 106115288703129) (lf 106115288703129)) (node (lf 794719) (lf 8322121800) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 1130538761970434152) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 7084333429808762830864) (lf 140753058463792) (lf 990878240020267148)) (node (lf 141300197744825) (lf 105565330604086) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 1130531058946473992) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 9002893888271801679880) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 9076897037348888281096) (lf 1204359)) (node (lf 4362313745) (lf 819734305340571664) (lf 9002902921859335503928) (lf 4362313745)) (node (lf 46734412128261) (lf 15033172040) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960349040712) (lf 828747552983023628) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83572078723204) (lf 878307490654584856) (lf 9002893891570336563214) (lf 83572078723204)) (node (lf 1062952877763674252) (lf 8855211858086892765208) (lf 9003074085033454960744) (lf 1062952877763674252)) (node (lf 5167980561) (lf 810743598760230958) (lf 5167980561) (lf 5167980561)) (node (lf 1153054011731837160) (lf 1130494776941264932) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3288473613) (lf 1008901984982138926) (lf 1153022669743390742) (lf 3288473613)) (node (lf 103915996881045) (lf 98966515908636) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288969) (lf 864791192335286326) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347516) (lf 1130534360702631992) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910037) (lf 6715299469142098378768) (lf 7231952430489609371686) (lf 1677910037)) (node (lf 1466539) (lf 85770229088284) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 1080981565829988428) (lf 843877) (lf 843877)) (node (lf 3211553) (lf 1152998479547695112) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 1098955282677366796) (lf 2483200005)) (node (lf 810742502000967812) (lf 79170474967056) (lf 1153055657374416952) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 139652339056726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 747682759824424974) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143965709) (lf 878307490923020316) (lf 6789077440436839301140) (lf 42333143965709)) (node (lf 131404458745999) (lf 8855247886883911794712) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610181) (lf 95665833738286) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 1130537657895387172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 963877535526600768) (lf 1153040261929697302) (lf 14161191059)) (node (lf 101717107957927) (lf 774704903452196892) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 9371954895824997842998) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 1107993268728021060) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5973155865) (lf 702640711807500304) (lf 1044936275599491120) (lf 5973155865)) (node (lf 8389107741) (lf 1144000075715805212) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 1008923972597448790) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 7305586267904576503816) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 8707908114877520871436) (lf 1543577607)) (node (lf 1035923583015338118) (lf 6641530511643681980440) (lf 9076843027138708570180) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 8264952087519248678956) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 1130493676355878932) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 702640716170477700) (lf 11544059948) (lf 8707836061681529323540) (lf 702640716170477700)) (node (lf 62126769446929) (lf 8265006119719660945432) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151126) (lf 864790089333997620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 1071947981182058534) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516071190675) (lf 131948912115779) (lf 882795691481890852) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 810733700471226396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 8265105220901695832128) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 1062968269717995608) (lf 3350935) (lf 3350935))) (node (node (lf 7969822186296669536392) (lf 9664692240) (lf 1098987168514752560) (lf 7969822186296669536392)) (node (lf 1040447) (lf 123156980039726) (lf 1040447) (lf 1040447)) (node (lf 15638241445) (lf 1130494775062216712) (lf 15638241445) (lf 15638241445)) (node (lf 3473723) (lf 1098953083654111240) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 8707601871202370748430) (lf 11208417415)) (node (lf 59926672416805) (lf 10201137176) (lf 1153051260267364422) (lf 59926672416805)) (node (lf 59928551661581) (lf 1008900880974053420) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 85222217875478) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 1335420) (lf 9076536757075279380502) (lf 1187857)) (node (lf 64325255864371) (lf 963853888913047576) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061472918) (lf 1008905279020564532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986683961) (lf 134150821412912) (lf 7986683961) (lf 7986683961))) (node (node (lf 5838659591) (lf 8322187331) (lf 9002893903664964468772) (lf 5838659591)) (node (lf 105565532897432) (lf 7896071240443822080028) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101321431) (lf 131948912214088) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 1130534364192292972) (lf 3211535) (lf 3211535))) (node (node (lf 188431) (lf 8264925050528321617936) (lf 140753326932016) (lf 188431)) (node (lf 1153027620231151800) (lf 117659958689846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 1130534357481406472) (lf 7986798663) (lf 7986798663)) (node (lf 3293511) (lf 8560181037701221892104) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 8560262102494514708488) (lf 90117)) (node (lf 532509) (lf 810727102596153360) (lf 7305793459875714990136) (lf 532509)) (node (lf 581699) (lf 12885491776) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 140747891343368) (lf 15638257863) (lf 15638257863))) (node (node (lf 9739988966106397196292) (lf 107212047974416) (lf 1098956382188994574) (lf 9739988966106397196292)) (node (lf 90673421238059478307651596) (lf 131951596797976) (lf 8707908156658962727000) (lf 90673421238059478307651596)) (node (lf 14966907023) (lf 1080958476085788716) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913457) (lf 1130512368188047382) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140973577) (lf 810742501865848876) (lf 8560036930209727168534) (lf 1140973577)) (node (lf 64325255864341) (lf 8265105198911463276568) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401685) (lf 98964368687156) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825560) (lf 17181925424) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 100615582834823) (lf 1080987063388209187) (lf 8560262117887677497380) (lf 100615582834823)) (node (lf 417835) (lf 85767007830044) (lf 417835) (lf 417835)) (node (lf 2089183) (lf 117656066375752) (lf 2089183) (lf 2089183)) (node (lf 3277079) (lf 140754334613612) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3490139) (lf 8559955859918876213260) (lf 1335443)) (node (lf 319523) (lf 8265006115321614434320) (lf 9002983986652628320312) (lf 319523)) (node (lf 15302435010) (lf 14362001484) (lf 15302435010) (lf 15302435010)) (node (lf 16108036326) (lf 1130512367516958732) (lf 16108036326) (lf 16108036326))) (node (node (lf 2885804043) (lf 107212584878104) (lf 9002902898769591320590) (lf 2885804043)) (node (lf 61026184060967) (lf 783709902878392344) (lf 1153056760107286632) (lf 61026184060967)) (node (lf 6510157841) (lf 864786790799114286) (lf 6510157841) (lf 6510157841)) (node (lf 7986913395) (lf 882795697320525860) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 100066497462326) (lf 9076680872263355498518) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 10469670940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034163414) (lf 100063880216630) (lf 15034163414) (lf 15034163414)) (node (lf 14093884496544902529086) (lf 1130512371275055172) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 31337759301641) (lf 8264825971336519286800) (lf 8560172046994641551398) (lf 31337759301641)) (node (lf 2056347) (lf 85770229153820) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 1144037459110920268) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 1152999579059339272) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 7969876222341210996748) (lf 11074084997)) (node (lf 1368103) (lf 1080943082922999824) (lf 9002902928456405270596) (lf 1368103)) (node (lf 5973286983) (lf 139654083887216) (lf 5973286983) (lf 5973286983)) (node (lf 132507057823917) (lf 972862741193359374) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 107212853313564) (lf 1044916484390125588) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 819738700165857304) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 8265105211006091182126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443539636) (lf 1130504672680280102) (lf 16443539636) (lf 16443539636))) (node (node (lf 1220629) (lf 107215269625920) (lf 9076861016248450646038) (lf 1220629)) (node (lf 135802102669463) (lf 6641611578635998052380) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 105561438355520) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 1130522267014070342) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 119307280507029) (lf 94567664025616) (lf 891820483057057840) (lf 119307280507029)) (node (lf 12685058205) (lf 11543314476) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 1144037459111149664) (lf 7852597349) (lf 7852597349)) (node (lf 3309873) (lf 738665108900970504) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 9076897039547911536652) (lf 4764852231)) (node (lf 11745468587) (lf 702645110390882328) (lf 9076870048736472842308) (lf 11745468587)) (node (lf 1663051) (lf 819749695282135084) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1130511268542185492) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 12886237248) (lf 9003056024455457079316) (lf 1171471)) (node (lf 1466419) (lf 83568521445400) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 864790092823658548) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280365782) (lf 107762541953072) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 99516339626117) (lf 13086916684) (lf 1107975676205858852) (lf 99516339626117)) (node (lf 4362543157) (lf 9371756723147742019612) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 1080969472007602240) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 140751984877656) (lf 3178761) (lf 3178761))) (node (node (lf 1269899) (lf 774698305577123856) (lf 1098997064119550000) (lf 1269899)) (node (lf 17114325175) (lf 12080185396) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 882790748243132424) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 8560117987306438590472) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 8707908112678497615880) (lf 77978150488493595035746308)) (node (lf 794649) (lf 810727106085814288) (lf 8781532985775163473976) (lf 794649)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 698140415009931276) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205143287027277830) (lf 1080971122617221136) (lf 8560117990604973473806) (lf 9740205143287027277830)) (node (lf 103915460010125) (lf 6641602569237720039448) (lf 9003074076237361938520) (lf 103915460010125)) (node (lf 122059348295822) (lf 9371954890327439704108) (lf 122059348295822) (lf 122059348295822)) (node (lf 7584194609) (lf 1062934734277804054) (lf 7584194609) (lf 7584194609))) (node (node (lf 139279) (lf 94568939356204) (lf 972859988790083606) (lf 139279)) (node (lf 93091568025198314593222676) (lf 8855446045267516456984) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401673) (lf 9371954894725486215220) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 1130512370469748792) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118209782145159) (lf 131954482577520) (lf 8781695104366632828964) (lf 118209782145159)) (node (lf 1548459) (lf 1080949679992668188) (lf 1548459) (lf 1548459)) (node (lf 141302345474265) (lf 139646433460296) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490077) (lf 140754334679156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3309923) (lf 7305649320498383061004) (lf 872488965)) (node (lf 1466531) (lf 79169938063376) (lf 9076843020541638803512) (lf 1466531)) (node (lf 125357547602052) (lf 17046683724) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726091) (lf 1130531059214909452) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 83571205759000) (lf 9076770939857856561166) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 783709906368053272) (lf 1153056760375722092) (lf 91276186993368266130636814)) (node (lf 1513271053890682896) (lf 8855301942174068244526) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16577880243) (lf 1130522264732368932) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731948684) (lf 105557948653632) (lf 8707754997987748134934) (lf 9731948684)) (node (lf 31339772698647) (lf 10469998620) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034163352) (lf 1008906378532192310) (lf 15034163352) (lf 15034163352)) (node (lf 141304358953199) (lf 1130531062973005892) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3825410069) (lf 85771570872336) (lf 9076689888258703278118) (lf 3825410069)) (node (lf 4362575917) (lf 963856090486456348) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 1080981565829988436) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 7969660047360073564168) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 1153029266142167052) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 9371954874934276915216) (lf 8707836088069808390212) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 8855220876281263800364) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957302050988) (lf 1062934733740933134) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 95117487743115) (lf 1008892084880957468) (lf 7969876226739257507860) (lf 95117487743115)) (node (lf 62125695688749) (lf 8855256894083166552088) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426915254343) (lf 7084369478396991160372) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800663) (lf 1130512369261789222) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190542357) (lf 10939367496) (lf 9076897045045469675542) (lf 46731190542357)) (node (lf 135802505322663) (lf 7895990175650529263644) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 1080969471202000960) (lf 1728667) (lf 1728667)) (node (lf 1157564758318907584) (lf 1130533262130511942) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 101715094446217) (lf 105562780467216) (lf 1071964470836232240) (lf 101715094446217)) (node (lf 532543) (lf 131952938975276) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 1130480481410842632) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 8560036922513145774088) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 6125057700878335901710) (lf 9597689991)) (node (lf 15772016811) (lf 702645113075236888) (lf 8560262136579375169606) (lf 15772016811)) (node (lf 1663115) (lf 8265006130714777223212) (lf 1663115) (lf 1663115)) (node (lf 16175194287) (lf 1130531059751780372) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 1597516) (lf 6125057705276382412822) (lf 9731956875)) (node (lf 16308936883) (lf 83571205799960) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 963869282075738164) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050110474928310) (lf 118757658394672) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 810731505810817156) (lf 131954482479180) (lf 8560118002699601379364) (lf 810731505810817156)) (node (lf 106115288719541) (lf 7896026204447548293148) (lf 106115288719541) (lf 106115288719541)) (node (lf 15034196124) (lf 117653516157000) (lf 15034196124) (lf 15034196124)) (node (lf 3293449) (lf 1071984265065775208) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 774698309066784784) (lf 1071984262045827120) (lf 103914386137229)) (node (lf 4362575929) (lf 131953475846196) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 972862740790706184) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 7969876220142187741192) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1153049057083326472) (lf 1335429)) (node (lf 1946361873) (lf 819734302119346192) (lf 7969885253729721565240) (lf 1946361873)) (node (lf 46734412161093) (lf 622664) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 1130494775330652172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 684626317392527492) (lf 810731499300347928) (lf 7969876223440722624526) (lf 684626317392527492)) (node (lf 846771849111306380) (lf 774702703892070424) (lf 1153055659521900632) (lf 846771849111306380)) (node (lf 1071978770662473870) (lf 810743595539005486) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363565) (lf 1130537656955863062) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1140957193) (lf 1080971124496269356) (lf 7305739397988488773654) (lf 1140957193)) (node (lf 101716973625493) (lf 1143997876692549656) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 864791189650931766) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 1062950677531951160) (lf 2056435) (lf 2056435))) (node (node (lf 963870386017198214) (lf 83572547584016) (lf 9076897052742051069988) (lf 963870386017198214)) (node (lf 1564843) (lf 963856087936237596) (lf 1564843) (lf 1564843)) (node (lf 140752589668572) (lf 8322187340) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440927) (lf 6789032397843495747592) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 828739301008605196) (lf 1409392645)) (node (lf 99517413499013) (lf 1080943082922901520) (lf 1153051259327840312) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 1015892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 1098963530625744908) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888523) (lf 13087506460) (lf 9076861011850404134926) (lf 24740957888523)) (node (lf 105015105872015) (lf 810731500642664472) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1008901980485648430) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 1130533259848810532) (lf 8389566549) (lf 8389566549))) (node (node (lf 3422740499) (lf 105558753960000) (lf 8781623039076013375510) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 7084324429206577840156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844770111562) (lf 8265105215404137693238) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9445881521099734106334) (lf 1130534361507938372) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48932092846101) (lf 6715317483540607893520) (lf 9076861025044543668262) (lf 48932092846101)) (node (lf 8389107765) (lf 9371954881531346681884) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 131949717749844) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 1153002877594271752) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 8560262104693537964044) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 85772107743256) (lf 8707908145663846449220) (lf 127005875298439)) (node (lf 4899512329) (lf 810742496027377708) (lf 4899512329) (lf 4899512329)) (node (lf 69826572574823) (lf 140754333843470) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293082253) (lf 107212853706780) (lf 8560181044298291658772) (lf 95118293082253)) (node (lf 35737416605713) (lf 864774696439644184) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 8264961099116549947444) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975031351) (lf 1130531060959739942) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801122309) (lf 13086916680) (lf 7969741127546529169444) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 6715425576528734748700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1080969471202066496) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 140754334302278) (lf 3219847) (lf 3219847))) (node (node (lf 828746454143238280) (lf 117657408552976) (lf 972886377069330480) (lf 828746454143238280)) (node (lf 8523341879) (lf 105564793733166) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 738675560167014408) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 891787497708060680) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 3539327) (lf 7305649321597894688782) (lf 10134610055)) (node (lf 26941055131661) (lf 98966247473176) (lf 9076843028238220197958) (lf 26941055131661)) (node (lf 7315497029) (lf 1080958476085690412) (lf 7315497029) (lf 7315497029)) (node (lf 16040911023) (lf 140754333892628) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 15033172035) (lf 7305649325995941199894) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 1080947480969445400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 1144013269854912564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913337) (lf 129752774836272) (lf 7986913337) (lf 7986913337))) (node (node (lf 3691192343) (lf 117653516222531) (lf 7305793448880598712356) (lf 3691192343)) (node (lf 105565532897460) (lf 864776895194464284) (lf 105565532897460) (lf 105565532897460)) (node (lf 8523604055) (lf 139646433067080) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 140753058881640) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651873428) (lf 783705504831881232) (lf 1071986461069115440) (lf 990895282651873428)) (node (lf 141300197728441) (lf 12214403126) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986864231) (lf 1062934733338279944) (lf 7986864231) (lf 7986864231)) (node (lf 3211591) (lf 9076680864566774104072) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 1153055654153191432) (lf 1335431)) (node (lf 4362280977) (lf 9371765723749927010320) (lf 9076689898154307928120) (lf 4362280977)) (node (lf 97926090784102505085681668) (lf 16107044936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131957033582820) (lf 1130504670935449612) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 83572548509830) (lf 89620398800920) (lf 9076680867865308987406) (lf 83572548509830)) (node (lf 8707709974640019669132) (lf 774702707113295896) (lf 9076861061328427384936) (lf 8707709974640019669132)) (node (lf 7584096333) (lf 9371756733043346669614) (lf 7584096333) (lf 7584096333)) (node (lf 132507124990184) (lf 90170355744804) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3288473609) (lf 1080959579020197934) (lf 7305793441184017317910) (lf 3288473609)) (node (lf 134702322458773) (lf 100066027552796) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 9371810780636921724982) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675216444) (lf 1130537659237564472) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 13745439023113) (lf 7084234350616960499728) (lf 7305739406784581795878) (lf 13745439023113)) (node (lf 1466523) (lf 1144000075715411996) (lf 1466523) (lf 1466523)) (node (lf 876647) (lf 117656066375756) (lf 876647) (lf 876647)) (node (lf 3244321) (lf 639585917098639368) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 7231952416195958210572) (lf 4630683653)) (node (lf 1026919682631049378) (lf 1080943082922934288) (lf 1153056756886061112) (lf 1026919682631049378)) (node (lf 4899528773) (lf 131956428636256) (lf 4899528773) (lf 4899528773)) (node (lf 62129722466349) (lf 85221681004558) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 89620667236380) (lf 8707538824106122330132) (lf 42334217707533)) (node (lf 855780147877691534) (lf 810731504132325400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 1008901980485746734) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443654372) (lf 1130538757407031332) (lf 16443654372) (lf 16443654372))) (node (node (lf 12013723795) (lf 1008911876090257472) (lf 8707908120375079010326) (lf 12013723795)) (node (lf 105015777091751) (lf 7895981168451274506268) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056413) (lf 9372026953419035902006) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 1130538759554515012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48932092846089) (lf 702640712344371216) (lf 1062950674377408560) (lf 48932092846089)) (node (lf 12953559221) (lf 95669054717996) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 9371954913417183887446) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 8559964864919107715080) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 9003056020057410568204) (lf 2617319431)) (node (lf 1035927981061849222) (lf 6715317487938654404632) (lf 1153049061109858372) (lf 1035927981061849222)) (node (lf 7047159881) (lf 8855247897879028072492) (lf 7047159881) (lf 7047159881)) (node (lf 13503584177088541573166) (lf 85222083657748) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 774698310208405636) (lf 13087637548) (lf 9002983966861419020308) (lf 774698310208405636)) (node (lf 11215908654132681342992) (lf 8855301930079440338968) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215052822) (lf 864790089602433076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310323415) (lf 1130538757541249062) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626131) (lf 8322089027) (lf 891802890870849572) (lf 99516339626131)) (node (lf 1515577) (lf 7896017197248293535772) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 8855401031261475225664) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 1130533263338471512) (lf 3449251) (lf 3449251))) (node (node (lf 972878684850667656) (lf 139647641436176) (lf 1107994367903711280) (lf 972878684850667656)) (node (lf 12953575607) (lf 131953073193006) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 85221278351368) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 140746615554056) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 783715955024183312) (lf 9002749776382260445198) (lf 13355901063)) (node (lf 59926672416781) (lf 10201169944) (lf 1153052359779008582) (lf 59926672416781)) (node (lf 100344827939107644646129676) (lf 1080958476085723180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946281) (lf 137998776008726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 1597564) (lf 1153011674626949142) (lf 9346855575561)) (node (lf 29140480991253) (lf 1008889885857841176) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1080962874132234292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597337) (lf 138005084799024) (lf 7852597337) (lf 7852597337))) (node (node (lf 5838921751) (lf 139646433132611) (lf 7969885242734605287460) (lf 5838921751)) (node (lf 105565532881048) (lf 8265006121918684200988) (lf 105565532881048) (lf 105565532881048)) (node (lf 1843423) (lf 8322187336) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 1130537662727225452) (lf 3244303) (lf 3244303))) (node (node (lf 778255) (lf 8855220860888101011472) (lf 140753461166128) (lf 778255)) (node (lf 140750441922748) (lf 123157516910646) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798631) (lf 1098963530357309448) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 8707754990291166740488) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3293521) (lf 8707836055084459556872) (lf 90119)) (node (lf 794653) (lf 810727102864588816) (lf 7969876246530466807864) (lf 794653)) (node (lf 614467) (lf 12885524544) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 140754333794312) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760533807327459983364) (lf 107212048007184) (lf 140747018207246) (lf 79791760533807327459983364)) (node (lf 90673421238057828838834188) (lf 10201563160) (lf 9003056061838852423768) (lf 90673421238057828838834188)) (node (lf 16040648847) (lf 8265105209906579554348) (lf 16040648847) (lf 16040648847)) (node (lf 7584210993) (lf 1130522263792844822) (lf 7584210993) (lf 7584210993))) (node (node (lf 26939175854089) (lf 864785690951942188) (lf 9076545764274534137878) (lf 26939175854089)) (node (lf 64324987297813) (lf 8855401009271242670104) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603545) (lf 1144013269855010868) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338862825528) (lf 882806692436803640) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118207768879239) (lf 1080987063388209219) (lf 8707836070477622345764) (lf 118207768879239)) (node (lf 11585104751533025017898) (lf 85767544700956) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843297) (lf 1080987063388209224) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 1130538762373087342) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3318163) (lf 6051207673089068548108) (lf 1597587)) (node (lf 1351843) (lf 8855301925681393827856) (lf 9076770962947600744504) (lf 1351843)) (node (lf 13222035588) (lf 15033172044) (lf 13222035588) (lf 13222035588)) (node (lf 16108036324) (lf 972862741059141644) (lf 16108036324) (lf 16108036324))) (node (node (lf 9597722763) (lf 83568521404440) (lf 1153030365788028942) (lf 9597722763)) (node (lf 61026184060943) (lf 783709903146827800) (lf 9076870070726705397868) (lf 61026184060943)) (node (lf 7583899665) (lf 864786791067549742) (lf 7583899665) (lf 7583899665)) (node (lf 16577896691) (lf 1130511269615927332) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724123619464) (lf 107214598111286) (lf 1153029266813255702) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687640) (lf 1144014369366540342) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544902398014) (lf 972885282054144068) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48929945346057) (lf 8855121781696298680336) (lf 9076680881059448520742) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 1144000075715477532) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 131949717749836) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 6789068426640514777096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 8560172032700990390284) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 79173159387152) (lf 9076689904751377694788) (lf 10846928735012479320070)) (node (lf 7047028807) (lf 17046683772) (lf 7047028807) (lf 7047028807)) (node (lf 131957302051044) (lf 1130522263255973902) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 81000834017453136398098442) (lf 85767544659996) (lf 7969822183543728963604) (lf 81000834017453136398098442)) (node (lf 8781505959233624260750) (lf 819738700702728216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 8855446057362144362542) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 882796796832153638) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 1144019866924638272) (lf 1153051257046138902) (lf 46731190509587)) (node (lf 100617327796375) (lf 6715398554930970476572) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 105558754033728) (lf 1826971) (lf 1826971)) (node (lf 141304291786976) (lf 1044943975603830854) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 101715094462601) (lf 95667175669776) (lf 972885277557686320) (lf 101715094462601)) (node (lf 12684992669) (lf 11543347244) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 1144046255204171888) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 7305649318299359805448) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 1153055654421626892) (lf 2617434119)) (node (lf 11611234443) (lf 7895909108658213191704) (lf 9076897070334237114436) (lf 11611234443)) (node (lf 7181279307) (lf 8264961094718503436332) (lf 7181279307) (lf 7181279307)) (node (lf 132507192058031) (lf 891797948303196180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3154255887) (lf 13087801408) (lf 1153049057888632852) (lf 3154255887)) (node (lf 3691421747) (lf 963853888912949272) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 9371810779537410097204) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365750) (lf 138001863180336) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 6641530511650192507012) (lf 117653516156995) (lf 140748494602276) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 7084369465202851627036) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 9372026958916594040896) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 140754334449752) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 774698305845559312) (lf 1108004263508508720) (lf 1286173)) (node (lf 17114325167) (lf 12080218164) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 1130511267736879112) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 9076626821371245559816) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 8781695088973470040072) (lf 1106053)) (node (lf 532497) (lf 9371756716550672252944) (lf 9002893914660080746552) (lf 532497)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 738675560435449868) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205143287027277828) (lf 878287699444989976) (lf 9002839848374808018958) (lf 9740205143287027277828)) (node (lf 130304812884133) (lf 6715389545532692463640) (lf 9076861052532334362712) (lf 130304812884133)) (node (lf 130855441318030) (lf 9372026947921477763116) (lf 130855441318030) (lf 130855441318030)) (node (lf 7584161841) (lf 1130533258909286422) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473615) (lf 107213927055404) (lf 1044917583901753366) (lf 3288473615)) (node (lf 101716973740197) (lf 1008889887736987672) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401625) (lf 1080962874937835572) (lf 5973401625) (lf 5973401625)) (node (lf 1024123) (lf 1130522266074546232) (lf 1024123) (lf 1024123))) (node (node (lf 819738705199775878) (lf 1144046255204073539) (lf 9076843009546522525732) (lf 819738705199775878)) (node (lf 1548443) (lf 85770229055516) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942040) (lf 117653516222540) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 140754334695542) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 7969732107153134878732) (lf 1409359877)) (node (lf 1351717) (lf 79170474934288) (lf 1153049060304551992) (lf 1351717)) (node (lf 1630279) (lf 14362001492) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1062934733606715404) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 107212585271320) (lf 9003056021156922195982) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9371729699350954491928) (lf 1153056760912593012) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 9371810776238875213870) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1044925283906158628) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731948680) (lf 107215269199936) (lf 1153030366324899862) (lf 9731948680)) (node (lf 65424767508519) (lf 139648446742556) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 100063880249398) (lf 778333) (lf 778333)) (node (lf 141304358953183) (lf 1062957274601717828) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 5972893717) (lf 6346382602065745772560) (lf 1153030367398641702) (lf 5972893717)) (node (lf 8389140541) (lf 9371909845535072895004) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 1080987063388209236) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 8559955857719852957704) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 8560181039900245147660) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1080943083728535568) (lf 9002983993249698086980) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 9371729710346070769708) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307833233580) (lf 1130533258372415502) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95118293049483) (lf 1080949679992627228) (lf 8560172037099036901396) (lf 95118293049483)) (node (lf 35737416622097) (lf 819738703387082776) (lf 35737416622097) (lf 35737416622097)) (node (lf 48934106488855) (lf 819754093060210740) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 972868789379727398) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 5100863555) (lf 1153055655092715542) (lf 46732801155093)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 105561438388288) (lf 2056395) (lf 2056395)) (node (lf 141303352131776) (lf 1071965573368102982) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 119307280490633) (lf 9664266256) (lf 1098986069003108400) (lf 119307280490633)) (node (lf 8523358271) (lf 11543740460) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 698136016694919176) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 1153012773199069192) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 738668407435853838) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 9371648634557661675544) (lf 9002983994349209714758) (lf 8633859947400709554314)) (node (lf 5167996997) (lf 8855301941074556616748) (lf 5167996997) (lf 5167996997)) (node (lf 17114718443) (lf 1062934734143586324) (lf 17114718443) (lf 17114718443))) (node (node (lf 96216999387271) (lf 1335380) (lf 738672805482364950) (lf 96216999387271)) (node (lf 12282388627) (lf 1143997876692123672) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 1008905279020531764) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372058511608756486326) (lf 138003205521456) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 810733704834072708) (lf 8322121795) (lf 8707691955289546227748) (lf 810733704834072708)) (node (lf 101717107974297) (lf 8264961085922410414108) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338135) (lf 123151745384520) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 1130534363923857512) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 9371720687753653223440) (lf 1099005860212703280) (lf 121506572181645)) (node (lf 4362543153) (lf 12080611380) (lf 4362543153) (lf 4362543153)) (node (lf 7986815079) (lf 1130522262853320712) (lf 7986815079) (lf 7986815079)) (node (lf 3293509) (lf 8560172030501967134728) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 9076861008551869251592) (lf 1597573)) (node (lf 4362313753) (lf 819734302656217104) (lf 8560181064089500958776) (lf 4362313753)) (node (lf 46734143692805) (lf 688200) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 85221546786828) (lf 1908841) (lf 1908841))) (node (node (lf 684626317392527492) (lf 864780748853870616) (lf 8560172033800502018062) (lf 684626317392527492)) (node (lf 1062952877763674276) (lf 774702704428941336) (lf 1153056759033544792) (lf 1062952877763674276)) (node (lf 6510190665) (lf 810743596075876398) (lf 6510190665) (lf 6510190665)) (node (lf 141303419363561) (lf 140754333909014) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473613) (lf 107213927448620) (lf 7969822184643240591382) (lf 3288473613)) (node (lf 134702591025317) (lf 94568469331996) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972287513) (lf 7896071254737473241142) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056427) (lf 1130533261190987832) (lf 2056427) (lf 2056427))) (node (node (lf 963870385950048390) (lf 6346364587667236257808) (lf 1153055656032239652) (lf 963870385950048390)) (node (lf 1564827) (lf 1008892084881031196) (lf 1564827) (lf 1564827)) (node (lf 140752589668568) (lf 139646433132620) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473695) (lf 7305541231908302716936) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 891789696731316236) (lf 2483134469)) (node (lf 125906229502117) (lf 79173159288848) (lf 9003083065844430651448) (lf 125906229502117)) (node (lf 15503909063) (lf 17046683732) (lf 15503909063) (lf 15503909063)) (node (lf 68726792478765) (lf 1107970729880502284) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217674763) (lf 783715955829489692) (lf 9076897040647423164430) (lf 42334217674763)) (node (lf 131404458746023) (lf 810731500911099928) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 1080959575597318190) (lf 16309182611) (lf 16309182611)) (node (lf 8389566517) (lf 1071946881670430756) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 107215269298240) (lf 9002983967960930648086) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 774704902646890524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 8855401025763917086774) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 1098986069473263684) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3825410057) (lf 7084252365015470014480) (lf 882806686598234160) (lf 3825410057)) (node (lf 4094009373) (lf 1080949680798302236) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 1144046255204073556) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 6789077433839769534472) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3187075) (lf 8707836057283482812428) (lf 1105927)) (node (lf 819750800901554310) (lf 6346382606463792283672) (lf 8781695121958818873412) (lf 819750800901554310)) (node (lf 57730333745221) (lf 810742496564248620) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574767) (lf 698140415546802196) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049477) (lf 1144000075715338268) (lf 1153030366190682132) (lf 95118293049477)) (node (lf 62126769446957) (lf 864774696976515096) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 819754096549871668) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 1062940781927301158) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 83418980840614172431630340) (lf 117653516124227) (lf 8560036937906308562980) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 810733699665920028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 105561438453824) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 1044953871208480856) (lf 3227907) (lf 3227907))) (node (node (lf 972861642219094152) (lf 123154966773776) (lf 1044943972181000240) (lf 972861642219094152)) (node (lf 516143) (lf 11677532206) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 1130493675550572552) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 972852292208689160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 878285499884830736) (lf 7969732108252646506510) (lf 11208351879)) (node (lf 24741897609229) (lf 100065759117336) (lf 1153049061244076102) (lf 24741897609229)) (node (lf 5167947789) (lf 94566322077740) (lf 5167947789) (lf 5167947789)) (node (lf 17114718383) (lf 738675561106538518) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222791) (lf 15033983072) (lf 7969732112650693017622) (lf 11745222791)) (node (lf 1482805) (lf 83571205832728) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 98961684267060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815065) (lf 138004547862576) (lf 7986815065) (lf 7986815065))) (node (node (lf 5838675991) (lf 123151745450051) (lf 7969876235535350530084) (lf 5838675991)) (node (lf 864792845495992472) (lf 864776895462899740) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778327) (lf 117653516222536) (lf 778327) (lf 778327)) (node (lf 3260685) (lf 140754334580840) (lf 3260685) (lf 3260685))) (node (node (lf 990895282651873420) (lf 783705505100316688) (lf 1099008059235991600) (lf 990895282651873420)) (node (lf 106115624304824) (lf 12214435894) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927751) (lf 1130533257969762312) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 1153029265873731592) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1153056753664835592) (lf 1597575)) (node (lf 6510092313) (lf 864770298124697616) (lf 1153030368606601272) (lf 6510092313)) (node (lf 97926681079912863791333380) (lf 1015880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033582820) (lf 882790748511567884) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 83572548509828) (lf 83567716098072) (lf 7969885230639977381902) (lf 83572548509828)) (node (lf 1062952877763625100) (lf 9371720692151699734552) (lf 1153051262549065832) (lf 1062952877763625100)) (node (lf 6510190609) (lf 7084369475098456277038) (lf 6510190609) (lf 6510190609)) (node (lf 140753663541484) (lf 137999715532836) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 139273) (lf 107214463893556) (lf 7969876227838769135638) (lf 139273)) (node (lf 6936804533563976614036) (lf 105563585773596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973286937) (lf 963870381587365942) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050138345532) (lf 1130538758749208632) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1677910025) (lf 684626313029550096) (lf 9002839861568947552294) (lf 1677910025)) (node (lf 2056371) (lf 963856087936303132) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 1144031961552699468) (lf 843843) (lf 843843)) (node (lf 3277089) (lf 8707502788712033533960) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 8707691942095406694412) (lf 4630814725)) (node (lf 1026915284114751620) (lf 79173159321616) (lf 7969885260326791331908) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 15033401440) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 1130504671069667342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217674757) (lf 85766739353628) (lf 1153003977911222292) (lf 42334217674757)) (node (lf 1071961176664260774) (lf 9371756720948718764056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1080959575597416494) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 140754334023716) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161207443) (lf 1080969471201927232) (lf 9003056025554968707094) (lf 14161207443)) (node (lf 135802505339063) (lf 8264916049926136627228) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810587) (lf 1144014369366966326) (lf 1810587) (lf 1810587)) (node (lf 141304358904033) (lf 140750642962500) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 84628054252196339615170568) (lf 8264843985735028801552) (lf 1098979471933243440) (lf 84628054252196339615170568)) (node (lf 12953559213) (lf 98967589650476) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 9372026971011221946454) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 8707538817509052563464) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 9003074034455920082956) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 7084252369413516525592) (lf 9003074065242245660740) (lf 8486322024707295297670)) (node (lf 5973286921) (lf 810742499248603180) (lf 5973286921) (lf 5973286921)) (node (lf 13503584177088541540398) (lf 137998641790996) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 774704907479523466) (lf 11678277678) (lf 1153040261795479572) (lf 774704907479523466)) (node (lf 11216124826914795126800) (lf 864774699660869656) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748167) (lf 864790090139303988) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323383) (lf 140754334040102) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86321931657349) (lf 139646433034307) (lf 972867685371478052) (lf 86321931657349)) (node (lf 3825655861) (lf 8264952078723155656732) (lf 3825655861) (lf 3825655861)) (node (lf 6241820749) (lf 9371909865326282195008) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 1130534362850115672) (lf 3482023) (lf 3482023))) (node (node (lf 972878684850651272) (lf 6420241635954756255760) (lf 140750776483888) (lf 972878684850651272)) (node (lf 12953575599) (lf 11677958190) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 137997836484616) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 7231952413996934955016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 864770297789153296) (lf 9076536752677232869390) (lf 13356032135)) (node (lf 59926403915789) (lf 10201235480) (lf 9076897071433748742214) (lf 59926403915789)) (node (lf 16040681671) (lf 94566322110508) (lf 16040681671) (lf 16040681671)) (node (lf 7584211053) (lf 882790749182656534) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140973581) (lf 17046986878) (lf 7231871356900223533078) (lf 1140973581)) (node (lf 33538930286629) (lf 1080947480969510936) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 98964368621620) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 135250333057072) (lf 7852597305) (lf 7852597305))) (node (node (lf 84023517546404981246148614) (lf 1080981565829988419) (lf 8560181053094384680996) (lf 84023517546404981246148614)) (node (lf 516157) (lf 8855301932278463594524) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 139646433132616) (lf 17114603743) (lf 17114603743)) (node (lf 3293455) (lf 1108015261108060268) (lf 3293455) (lf 3293455))) (node (node (lf 1288081174635397134) (lf 9371729694952907980816) (lf 1108019656671526960) (lf 1288081174635397134)) (node (lf 140750441922744) (lf 131953610063926) (lf 140750441922744) (lf 140750441922744)) (node (lf 6912794663) (lf 1130537656016338952) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 9002902895471056437256) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 9002983960264349253640) (lf 155655)) (node (lf 204817) (lf 810727103401459728) (lf 8560172056890246201400) (lf 204817)) (node (lf 680003) (lf 12885590080) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 698136016963354636) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205138888510980100) (lf 79170474893328) (lf 7231952417295469838350) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 139648178307096) (lf 9076843038133824847960) (lf 95119232770189)) (node (lf 16040845455) (lf 8855446056262632734764) (lf 16040845455) (lf 16040845455)) (node (lf 7584194665) (lf 1044920335768289302) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973577) (lf 878307491996762156) (lf 882787994900496406) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 963853891463200792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288983) (lf 8265105214304626065460) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 1130511270958104632) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118209782161559) (lf 1144037459110920259) (lf 9076770951952484466724) (lf 118209782161559)) (node (lf 1564861) (lf 963856087936204828) (lf 1564861) (lf 1564861)) (node (lf 794713) (lf 123153624596552) (lf 794713) (lf 794713)) (node (lf 3391773) (lf 140754334629998) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1153003977374351372) (lf 7158066364012550996100)) (node (lf 1368227) (lf 864770301614358544) (lf 1153040264211398712) (lf 1368227)) (node (lf 125357547602052) (lf 16107044940) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976939) (lf 1130522263121756172) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 107212584943640) (lf 8560262105793049591822) (lf 11476770955)) (node (lf 61026049810471) (lf 783709903683698712) (lf 9076897092324469669996) (lf 61026049810471)) (node (lf 1513271052548505616) (lf 864786791604420654) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16443662547) (lf 891802896575283236) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 100061195821110) (lf 7969885235038023893014) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564376728) (lf 100061195894838) (lf 14564376728) (lf 14564376728)) (node (lf 14093884496544365527102) (lf 1130522266879852612) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48932092846103) (lf 684626316519211024) (lf 1153029267886997542) (lf 48932092846103)) (node (lf 1548349) (lf 8265105201110486532124) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1144046255204073548) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 7231790284410349322248) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 9002893890470824935436) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 1143993478645710864) (lf 1153030369411907652) (lf 10847144912193109418018)) (node (lf 4899528713) (lf 7084333445201925619756) (lf 4899528713) (lf 4899528713)) (node (lf 1080994218402152620) (lf 1044920335231418382) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81000834017453136398098436) (lf 107212853379100) (lf 1153022669609173012) (lf 81000834017453136398098436)) (node (lf 35737416622125) (lf 7896026202248525037592) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400518164) (lf 1008901982364893230) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896983) (lf 1130511269750145062) (lf 7986896983) (lf 7986896983))) (node (node (lf 46732801122323) (lf 1144021520621748288) (lf 9076870023447705403414) (lf 46732801122323)) (node (lf 135801968418983) (lf 783712101901647900) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 963875879145537600) (lf 1728715) (lf 1728715)) (node (lf 141304291786944) (lf 1130531063107223622) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 119307280507017) (lf 98965710602256) (lf 1044942872669356080) (lf 119307280507017)) (node (lf 1564735) (lf 11543412780) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 129752774959212) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 7231871349203642138632) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 6051198666989325418510) (lf 4764917767)) (node (lf 15772000427) (lf 8264843990133075312664) (lf 1153055658179723332) (lf 15772000427)) (node (lf 5167996939) (lf 864785691555921964) (lf 5167996939) (lf 5167996939)) (node (lf 17114734831) (lf 972862741596012564) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961448974183116652550) (lf 1335368) (lf 9076861015148939018260) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 1008889885857742872) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 98961147363380) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280234678) (lf 108862053597232) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 702645114753925252) (lf 123151745384515) (lf 7305739405685070168100) (lf 702645114753925252)) (node (lf 4362543129) (lf 819740898920677404) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 1144019866925105216) (lf 8389369885) (lf 8389369885)) (node (lf 3227913) (lf 1062977065811017832) (lf 3227913) (lf 3227913))) (node (node (lf 1946329101) (lf 774698306382430224) (lf 140751984590896) (lf 1946329101)) (node (lf 1144019871287656622) (lf 12080283700) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9003074085041038983332) (lf 891797947497889800) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 1153022668803866632) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 9003056017858387312648) (lf 1138821)) (node (lf 794641) (lf 7084369458605781860368) (lf 9076680890955053170744) (lf 794641)) (node (lf 1728707) (lf 12885917760) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1130493675819008012) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432583) (lf 10939990040) (lf 9076626824669780443150) (lf 84122371432583)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 9076870059731589120088) (lf 130303739076749)) (node (lf 130856783528078) (lf 1144008871808827436) (lf 130856783528078) (lf 130856783528078)) (node (lf 13577312605488510992432) (lf 1071941933532561430) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140957193) (lf 1080958479508570156) (lf 1107967979624464406) (lf 1140957193)) (node (lf 99517816152213) (lf 1080947481775046680) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 864791188845625398) (lf 6510288981) (lf 6510288981)) (node (lf 1040507) (lf 1044936279022436408) (lf 1040507) (lf 1040507))) (node (node (lf 963853893275631750) (lf 139646433460291) (lf 9003074047650059616292) (lf 963853893275631750)) (node (lf 2056381) (lf 1144000075715379228) (lf 2056381) (lf 2056381)) (node (lf 123709958095064) (lf 123151745450060) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359007) (lf 5239505895649074839560) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 9002749775282748817420) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 963849490866438160) (lf 9003074058645175894072) (lf 10773348923200854310916)) (node (lf 12027736542807803314182) (lf 15033172052) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 1130533258238197772) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 1144021517937393688) (lf 9076842997451894620174) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 6715425574329711493144) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 95663149350958) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1130531060825522212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731932296) (lf 105558217089088) (lf 8560262110191096102934) (lf 9731932296)) (node (lf 65424767508503) (lf 6420241642551826022428) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 1144014369366573110) (lf 761939) (lf 761939)) (node (lf 141304358953151) (lf 1130533261996294212) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 31337759285257) (lf 6420169578360718196752) (lf 8560262118987189125158) (lf 31337759285257)) (node (lf 4094074925) (lf 8855446047466539712540) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 123153624596564) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 8707529810309797806088) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 8707754992490189996044) (lf 13221666949)) (node (lf 100617059360903) (lf 9372026932528314974224) (lf 9076770969544670511172) (lf 100617059360903)) (node (lf 5973286981) (lf 7084360466799689891884) (lf 5973286981) (lf 5973286981)) (node (lf 131957302001836) (lf 1071941932995690510) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 86321394720901) (lf 1080971123422527516) (lf 9002893894868871446548) (lf 86321394720901)) (node (lf 62126769446959) (lf 9371765728147973521432) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426915254295) (lf 819754093328646196) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 1130522264866586662) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190509573) (lf 13086851144) (lf 6789149506826970382372) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 8855220867485170778140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 963875879145603136) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 1107994370387132486) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007061) (lf 9664299024) (lf 1107993268392067120) (lf 119309428007061)) (node (lf 4228309039) (lf 139649520484396) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 698139315229851656) (lf 7852564517) (lf 7852564517)) (node (lf 3522871) (lf 828737101985349640) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 6789140487533087719438) (lf 11208302727)) (node (lf 1417261) (lf 94568200896536) (lf 8707908146763358076998) (lf 1417261)) (node (lf 7315497035) (lf 9371810775139363586092) (lf 7315497035) (lf 7315497035)) (node (lf 16040943791) (lf 1071941933398343700) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 14362632278) (lf 6789140491931134230550) (lf 9731956871)) (node (lf 16308953267) (lf 83568521478168) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 1080962874132201524) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 127553751547952) (lf 7986913385) (lf 7986913385))) (node (node (lf 810733705035423876) (lf 13087244364) (lf 9002839860469435924516) (lf 810733705035423876)) (node (lf 106115288719513) (lf 819740902410338332) (lf 106115288719513) (lf 106115288719513)) (node (lf 8523620447) (lf 131948912148552) (lf 8523620447) (lf 8523620447)) (node (lf 3178765) (lf 1130537662458789992) (lf 3178765) (lf 3178765))) (node (node (lf 846763051944411276) (lf 6641611572038928285712) (lf 1108013059601662000) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 139650057355316) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274567) (lf 1044920334828765192) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 8707745983091911983112) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1153051256106614792) (lf 1138823)) (node (lf 6509797401) (lf 8264961079325340647440) (lf 8707755016679445807160) (lf 6509797401)) (node (lf 55531042086981) (lf 14362001480) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161865) (lf 137998104920076) (lf 7584161865) (lf 7584161865))) (node (node (lf 79174032212100) (lf 864774695835664408) (lf 8707745986390446866446) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 7895981166252251250712) (lf 8781713156148537688168) (lf 1062944631225090188)) (node (lf 7583932489) (lf 8264952088618760306734) (lf 7583932489) (lf 7583932489)) (node (lf 141303419347177) (lf 747687708499165220) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 139277) (lf 95668450983982) (lf 9002839852772854530070) (lf 139277)) (node (lf 134702591025301) (lf 95667980976156) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 8265006136212335362102) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050675347548) (lf 1071957876786708536) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1253401) (lf 6641512492847125954576) (lf 972868784883105830) (lf 1253401)) (node (lf 2056383) (lf 1080949679992700956) (lf 2056383) (lf 2056383)) (node (lf 140752589652184) (lf 1008923970718318668) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490079) (lf 8559919828922833928200) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 972854491231944716) (lf 4630618117)) (node (lf 125906229436549) (lf 1143993478645612560) (lf 9076897063737167347768) (lf 125906229436549)) (node (lf 14430036103) (lf 123159664394326) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930637) (lf 738675560569667598) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740957921293) (lf 864776894858919964) (lf 6051207677487115059220) (lf 24740957921293)) (node (lf 131403384938639) (lf 7896017195049270280216) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 95663149383726) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852433461) (lf 1130534359360454692) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 963875879145463872) (lf 9076770944255903072278) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 774704902915325980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 1008906380411404342) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 1130537660042870852) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5972893705) (lf 702640711539064848) (lf 972878680487821360) (lf 5972893705)) (node (lf 8389107757) (lf 9372026939125384740892) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 139646433460308) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 7231799291609604079624) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 9002983962463372509196) (lf 1006706695)) (node (lf 1035927981531652258) (lf 6420169582758764707864) (lf 9003056050843736145988) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 7896017206044386557996) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 738675560972320788) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6346382602072256233604) (lf 1144021518205829148) (lf 8560262109091584475156) (lf 6346382602072256233604)) (node (lf 62125695672337) (lf 7896071238244798824472) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 9371765743541136310324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 1130533259983028262) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86321931657363) (lf 117660831105096) (lf 828752495148138532) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 810733699934355484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 1144019866924777536) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 1130531064315183192) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667668) (lf 131951059927056) (lf 1062958370958917680) (lf 972878684850667668)) (node (lf 8523341871) (lf 11677630510) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 747682759421771784) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 1044909887320358920) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 702640711203520528) (lf 8560027918612425900046) (lf 13355835527)) (node (lf 26941055082509) (lf 105563317338136) (lf 9076861042636729712710) (lf 26941055082509)) (node (lf 7315496973) (lf 94563637755948) (lf 7315496973) (lf 7315496973)) (node (lf 9372026984762366017710) (lf 1130493676490096662) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 783705509597364358) (lf 16107462768) (lf 8560027923010472411158) (lf 783705509597364358)) (node (lf 31339638579237) (lf 1143997876692156440) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076770979996205891734) (lf 963869282075770932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815033) (lf 138004682096688) (lf 7986815033) (lf 7986815033))) (node (node (lf 3691175955) (lf 131948912214083) (lf 8560172045895129923620) (lf 3691175955)) (node (lf 101717040857240) (lf 864776895999770652) (lf 101717040857240) (lf 101717040857240)) (node (lf 1040479) (lf 123151745450056) (lf 1040479) (lf 1040479)) (node (lf 3162383) (lf 1071986464089030764) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 783705505637187600) (lf 1108015258624950320) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 12214501430) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 1071941932593037320) (lf 7449927719) (lf 7449927719)) (node (lf 3260743) (lf 7969885227341442498568) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 6051171644292049518604) (lf 1204363)) (node (lf 10625756967207180632080) (lf 864770298393133072) (lf 8560262128882793775160) (lf 10625756967207180632080)) (node (lf 97926681115941660810297348) (lf 17046683720) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033582820) (lf 1130511268005314572) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1138699) (lf 107212584845336) (lf 8560181040999756775438) (lf 1138699)) (node (lf 1433647) (lf 6641611576436974796824) (lf 9076897090125446414440) (lf 1433647)) (node (lf 7583932433) (lf 819750794525327406) (lf 7583932433) (lf 7583932433)) (node (lf 140753663541480) (lf 828752501791981604) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3288473609) (lf 107214463926324) (lf 8560172038198548529174) (lf 3288473609)) (node (lf 9002857885867424759972) (lf 10469572636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103971162662587912732344344) (lf 1008906378532159542) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 114852565098911132447113276) (lf 140754334187576) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410071) (lf 684626313297985552) (lf 7305793449980110340134) (lf 3825410071)) (node (lf 1400987) (lf 1008892084881096732) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 1080987063388209228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 9002650693891923230728) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9002839847275296391180) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1143993478645645328) (lf 8560181070686570725444) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 139653010145376) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 882790748645785614) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217805837) (lf 107212853280796) (lf 7969732111551181389844) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 7084369463003828371480) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 95665833803822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443654324) (lf 91269867372582) (lf 16443654324) (lf 16443654324))) (node (node (lf 14161436819) (lf 1080971125838446656) (lf 1153049058022850582) (lf 14161436819)) (node (lf 101717107859607) (lf 8855211860285916020764) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 963875879145504832) (lf 1827027) (lf 1827027)) (node (lf 141304358904001) (lf 140754334285892) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 84122774184073) (lf 702640715028725776) (lf 1107986671322202160) (lf 84122774184073)) (node (lf 12953559197) (lf 100067101294636) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1080987064193646688) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 9002686722688942260232) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 9076861010750892507148) (lf 1543626759)) (node (lf 1400875) (lf 702645109585575960) (lf 9076861041537218084932) (lf 1400875)) (node (lf 7047028745) (lf 9371756731943835041836) (lf 7047028745) (lf 7047028745)) (node (lf 16175194347) (lf 1130504671472320532) (lf 16175194347) (lf 16175194347))) (node (node (lf 774704907278172292) (lf 12080930868) (lf 8707908119275567382548) (lf 774704907278172292)) (node (lf 11216124835161333678096) (lf 9371810764144247308312) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311441748119) (lf 8265006135112823734324) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 101165472088112) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339658901) (lf 139651063988296) (lf 1044925280483147812) (lf 99516339658901)) (node (lf 4362543159) (lf 8855247889082935050268) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 1008911877969543232) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 1130537661385048152) (lf 3514795) (lf 3514795))) (node (node (lf 1286299) (lf 6641602564839673528336) (lf 1044953867785797680) (lf 1286299)) (node (lf 17114341567) (lf 100067638165556) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 828747552714588168) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 7305739390291907379208) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 89619861930000) (lf 882783596853985294) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 117657945423896) (lf 1153055658313941062) (lf 90671650296583557193433100)) (node (lf 13624729743) (lf 1144008871808434220) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946225) (lf 1130511268676403222) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854093) (lf 17047249022) (lf 7305658333195195957270) (lf 26939175854093)) (node (lf 31339638464533) (lf 83571205898264) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 1144013269854945332) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852466233) (lf 138005219033136) (lf 7852466233) (lf 7852466233))) (node (node (lf 100615582834835) (lf 117656066375747) (lf 8707755005684329529380) (lf 100615582834835)) (node (lf 499763) (lf 864776898684125212) (lf 499763) (lf 499763)) (node (lf 1827031) (lf 1008923970718318664) (lf 1827031) (lf 1827031)) (node (lf 3195157) (lf 1108015258960576620) (lf 3195157) (lf 3195157))) (node (node (lf 237593) (lf 6715425569931664982032) (lf 140753863868464) (lf 237593)) (node (lf 140750441906360) (lf 12214829110) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 1107970729612066824) (lf 16040927463) (lf 16040927463)) (node (lf 3178833) (lf 9076689871766028861448) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p34544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18242708438864f088c19353f18f5a1dee424877aa7df16e42d693ed89ce10e29f5c011001a06329f4c00d031d0c9e2f8806504950c8e193838906454c1603e9304a7cf15ec2c953e58b06199c399531187ca4c42361c3ad07520eac62e4193807e024c00b80da8323064c00c81908d7f0894024823882cb04d40b2464f8d86169435f464b8c9e168c32553e38e1a158c05d933f0c7a0a0c9f0c8610f6f211c3db4d558d6a1adc6aa53df8922122405680f6a7bb098415642418bca09029edc0a501ad4f6635285e10d794f4e2dd8026a15b42b49e953d7826a063a9eac5a10b4619da9e9d08921161bec84650ada15a1c0437e90a8a15b429c37f90aca573150c245505b855a1c3c95c48378fba20da82bd05b20ae1bf4829505b8e021bfc82d422f844200d413e822ea7a31a949df53cf826a05aa9e6c0a501ed4f2e05280daa7931c443a446eb8d4a1b02373c6e70b5a1baa12ec2270c1e09729e3c3dd2625165e29a8596a78b15ec2c785978a7212222cac5970a6a16529e1c569268d21ce43987db870a1f9c3ed53c1866a21b43e6c8510f994efe303872b0dc94ef620492bea777083c103820d15b14ee637286e3069a13ca9dbc34309e507d60ef81f4a76b0834103820114b94ece05280d8a66f078c0ef80d8a66b4cd499b53b18452099401347f1885e1fc4045538780ba4e1a9d7c32d04954eb61ee83f4a75703bc09653a980ba00bc9c35291803616f291bc5fd085f100c21744238812108a912d2370dfa1bec9125237a46e1c0494853a78a8a122a9d2c40300d210c29d1c2e707494ce60e39338a3531bcc378921e9f9746a47fc80691f9546a602d805d23514e86125939fa5761d8a9cec13d09be12da9cdc57b09154e66305806f04b14e5e04c809b00d604aa9cad39514161acc50353958d6a1adc5225393810e1e863d0939190ae1d923e0c8490f814e3e30c8249271b4aec4174805904a20129c5c8550f794e269b187fea70f100c21780870fe31fc442a876290cf219c4348806a70b08144d5538388be11146f4538184c60aea738cf1b05fe39c29bfc1510d6639c29bec06b09154dee3598be6a6f312fc9bbc85f10172144405537588124dce0228428a6e316f438986a90aa14dbe10189caa6db079c01980c6a6d7013c214536987920fba427c85f0e0e1d6e3ad884ea6cf156438b441d880210729b2c79f26c721543f85361865a2fca9afc221045d2dce5b9820914bd1c663868718a17306a40ce81b521714d76101899aa6b701ac038848aa6b301cc24553579d0e07e472347178e1a1c5a72ace551ba206646e74e558352067472a53558e1a0ecc38c53538bfe186a9a8c07d09154d1635d871326894d3e20085c508a210729a6c7730f454d2e5408517185d4d262ed86baa68f15ec2c753458d4e154201cc2ff0b8e00e4118534384c602ac07b40e1826a059a06ec0dd001e03829a0c7110b021b7c39b533f876e18f438e533d8afa1c443a0933b87be1ce21ffd3010f2505be23487150b0619b439c83930c6105a60b4801102dd0ff611280430bc60c5411f409d87fe0e1c1fe409b813a003404d533980da026a3a9c04f08491d4600587530ea11e164288784a66f477c8dc86f923dd4cd699a91b70dee479299ac7010dea46fa999c3e50e754cc62eb8422a65f176430f532d8b8e08ba995c227067e096a994c4e508714c9e113860504b14c9605582af01ed42be17783a4a1570b9c1a8508fa64a42bc8558701211d4c9699290a70dee4222992c6f90dea422a39dc7110e754c8e204822500a2009a728c5dd08551dfe42b877e907f215441f4e4f9ca2393c2a844278bca014421347ed904a1fb2990c8570f414c7e35286e88f4f04dc1d247598eb21e9a057c1e3015d206e420881aa63b183c12d531b844e097298cc13b03194c5e09a818c8f1715a43c553158b661af2989c26305814c4638885830cea1ce2987c3bf07f54c363f5877390921dca6a5d30d0e821cf46a5530d9b3e1cfc6a452ff83be4bfa41dc84910754c2e2b48b98a6131a9435d530790ae1fa2982c61104b5002600480010b9218fc20e883b10921faa409c86910251ed642e87b4a607204c43488589033209c40c53018eb6205a97fc3bf03e94bf63f688250f494bee1de92e08e6b1c4439a52f98fd2215c41852f78d6a0ecc38d52f58c52191a979c30910ce21a43e252f184c60af2312c5a10dc9188e31185a10c4921163af88628ebb1d7442252d1876a4b42977d2b310b14bb6435885b25b94bae1008a36a5d30ef41fa52dd87624b72973c37125614b961bf8334858b0e6416252e3845208ac1d252e184c60a6296fc36319e54b0638692c0a5bb1c342b386b50e351e1e42e8786a5b74b2c1f752d9875a0eac63a47c790ba1f1a441c40d081e154243fc88310fe009a96bc503095e130a96ac4af09b14b4e31c8282a5a3159c31c871ca59f0b9c13183c107494b3638683630d6a0fbc38c92cb90b61f82964c3c3258f057c0f952c583ea07c41e1816aa5870b9419a52c18ace1c6a95fc5e108514af63cf92bb90aa1ea23f2c87307de1d863b087e4a5731c9c43787bb908e1eea3dcc8690f714ade09a802690b7217442d478f90d21e3a95ac8710f2f209c3cb52b390d2219a958c3bb07e91f7e43388690fbd1e2e1e281f48ebf1d7c3c541f383be07ca957c4690911) (ReplayFast.packedGroup 6 0x45ec222842ea65b116c221917ca5ef1844a1752d3a68e15eca6a52d1a91e1bdc8c352c58c1e4ee28d4c1df258921a62f8938e90bb1704a4848578c0e52e242ac3b727c521461db92d29093073ca0a48478cfe5142420c05b283d20b62049404905701a49fe48278dde46a2412c2212659208e386933e8e3f1c3438f4231844208c220dc401083510862008420849b088c126424584460912218c403086109261118248848f088c12347238e1e1c8a394c70f0e511c96387872490431c34968480f8e1a4bda38dc70d0e3510ce20184328e3b1c3438e47278e1e1c9a3f3c45527e51f3e3f387ce8f1b1f9c3c647d9904e1f623eec827101d1db63ee876c8eaf20943ab47f9904a1fe23bec8250ef91ff642387fc8f9321443e447d790ba1f5a3aac85d0ea92076434881c8f9721a43e5479d90821e72401c84910051e6e424879a8ee3215c3b8474f90aa1d3a2cfc82d0b3d207e415859e8a672084299481d903a14ca3ecc8230a651f5e40f8532870b1f5c1c247d58fb20e123aac7d50709002e3aa800a8e9f1d3c00547578eae002aa04c5db28114fbe0319444a73b01ec9f7435788160d5a120c22504814e661139398845f172c117440f881e4e729f2c71127c948de03492368ea710243a954df87ba4ba299dc711267539462048e50a6631024998532b80f24caa997c605265d4c9603a93248f17077c3c5414183c20502357c7130d5d09b6114826c8e671c4439947378e221cda39cc7110e710966113825884af089c12b41ef83be07ba0f8c1df03e107de0ef81f6847f089411f423b844a08ea11ec225047909561138254884b102421246318e2a18c2179c22b05e512de20784b68473089411c52c187724b0298ec0792639524e2c19492a84b01e4a12534187c64d02213c409084d0a761bb83bb06f10a5e14b838b0539537629c848ea90719ac34d54038286075a9f9c03b2805035e00f80d6887301c4205860927e610e426e847d29061542a6dc0f10255536620584e506ad535e29a94d58a72122aa69c5dd08554b3e1f092cea9a301bc12d47b18fba1ec2a67c06f290d533619c83a4a997079c06054af8c0e52ba9c7c22305461a0c9c754c9a71a1862a63c04527f5531631492aea987168435d531d844e0d3498e540fa81e1862a60c33f00f24c5a12dc22704b552fe273852690132174404540388021714a0154a78806529aa5ec60f06824c7aa5dc1390aa152e627186e2a96f088c1548248a96b0c5c327548f8c1a523a20fc401083d52ce205807d0c2210e2125c223049552c62f086baa95f1cac37140fb81f6021aa56c5db261152ae2f7842ea60b089c98254a981e6009aa53c4cd0861502e111940aa94b072429354a389ae205e299881710a22082982c33f260952862f8941ea93f02a42a8549d80ee50baa4dc5c50bd61a0c30c543f8d4a1784a1f425b8c1e096aa4cc1a9011120de3b688370c31525e41b876ca92b1b3457654938cea4ccaa48c6890c31210e0e58842a88f4e7c04144ed89da511a9f6c07b27d9120e2418550a91f102c03d84ef087120e630186208923215c41c448d891a1504248548d81ce1dde42a8776a8a309ec2e4847928a1522e0d48082a9131ea416e538b84464e2aa43c1cd1087010404c46598cb21ec43ee8842a90b175c9b554838b1614aaa40c73d28ff15f42c9547d84f611e4061547b87da0b7aa3cc0f1013551de30286208fa721a43e983848f07065c29347698f0621043b4547584460414150808b273e0912a39c3df0e7e0fea0aac4bb00760552a0fc223283d51c635286e2a8df180437485a50c4151b62e986290d221922a35c599085d51a625e8be6a84f0734a31541b80d2506ca135467844e4c12a32c1bf0131518e0208092a837506c3d85461877a0a4aa2fc32927d551760349426a8b71a549a94429881210a2a2cc42f01ce1dec3fa545597e65154601543d87320aea3f4c7e910ae01a4a1e538b84920b7c3d4d38b0f51515e0c386e2a8ab0f6c1a7838907e9514e30294328f0321543c0442b881210aaa0ed41d01110236111808ca8a3189c31f544f826205f2a26c047256d4fb6301840b27d9512e20585d7085551262d785b1004d4ff6201833127fa509ca08d4110ff110ae025842aa88f13ac2a853298816180499454458bea10ba1a3c34706960e92a21c599270d20a642b88290b3d51063019432a87f0c5c360543d8fe648daa1dc01f01bd4ebe2e9861c811b17ec9d7408b81160004046425b8682096a9b5c40926d550e634b861ca86f17f49c35435a80e1912a19c5d70c4150c6301942f881610e29c8d3910fd150b60f5816ca85700c49b954298baa4c22a13c2230bfa092aa12c6052655508e113825aa84310242eb8428a743088c0d1832b2742022aa0fc2a1049150763b6941b8fba1fec91b541983a2026a95fc00d003a4afaa0bd3070fe5505618b816aa8271b9c37486072679504641287ae89c716cc33b44df89c6137c2a8540fa6c620baa06c1eb27b5502e1518248a813191ca03c5b30d754dce20085cd0972107a27cc40b26e513de27b853f09f1501635285e10b79500e25d841ea80317849ba53ff833a0222193c331064d4ff62fc84d508611dae412876aa7f7071c9fcc06d01310d5e306807108710d561aa839106ad4fde01f812327954fd62ea86208073088401c53f380e2)) (q (ReplayFast.packedGroup 6 0x41c41a590770c0a4fd412c9423064641ec1f0830319b253541fa8ced077e08145aa434ba0e241bc83683ed20d21a3460b8c030dee306c0bd93f320fa2fcc60c834b040a0fd41df8b1ea0e341bc83683ed20d241ac19594548067147c3f390b70bf21dec019803f261a41a4835907303a243e483747e78a3e42dc3bd8033007e17e487590ed011e53ac83887e6a1db4c343fb50eba1d601bc0fc90f721da1234346860b183643be3358258a1d70744a784d7f877e07ca28fd0b70a3e41cc2fc906920ea13343bd8d7e8a3f147c85b877b0bf2459c047915120e3181412c90ef0919206e87a90eb0b0e50123fbd4eb0fcf07e4031949121d5147e85b877b006600fc0cb85f90fce454c834907720ea41cc2f784cd00ce10c43fb881b0b0e4fc428f907109721bd4380907b20fa52f483752d38b7e10a28a9c7e70bf21dec85b806f091a4b4c30582590cd607e487a90f721da161c3468d848fcf42dc3bd8033007e17e48a981cb22a241a4833907720d641d483985f100d2133421887f3260e1f9c9f89070a2a342dc3bd85f925a645440fc94fca2a742dc3bd85f925a6454aa78d4ff29e253f603090f32923524487654f1a9fa53fc195950129fe17c4030824b0f5e1fe491b94eb83f243ca8b3d2d30216459a87cc32b283542de3bd85f900e20d5ca1892f721f2074485b5471891e511605480d8a82f0ba40a050f98bf2505c038943106ae07e487a90f70dea43e2a0bd44520e943be33586228ef743bc2fc877aa61b01bc04b51878c0251c2877c033007e109280fc2270c16508c01380c185da0502019c5f92a1200cc0e681d10ef643bc060901f20e2419c23a81e729ae07c45c140c1aa1200cc8c385f9039a07443bd90ef03f203028b5d30d29cd030681290f321e245a4050803708ea018c060876f0ee64d8c3f5946aa1df01c41ab943125ee42de1aa90b720d241bc877906aa16f07e485b477b8ef645aca8394f08ef71dec0fc90f3087643c23bdc071286207e4a0b400b8ef6002aa0bd0f708a243c2019d5090bf245c4019901f20e241a483a944520e6019c266941720ee45c4a865417806e17bca7394170861511603894312a1641da8bdc5410b1d00ce019950922e25112019d187006654248b8917aa71f200c3f54033aa1245c42fc807106ae4bdca718032a1df0cac5f950b7a1ee43bc37b90f88067461c9f1803303960d54a7581f921ea43e48758587065a347a019c1f9204a43d487b90b722d243c405087e7006611d4986d30d018145c69c78071286245c48ba84512305543683a85f920d2541c83984cd1aff161c9698d7ea7e31bec9f8550b86ae1bd483e5445a30e541c8bdc5f925a604ac8b35169a04a079c85b5167946207e42c390f4a2a745448a990ef22ce542c8b45153a2f60caca2290f4a2a343ac8a891532a17161c2668d7ea2f73064a0d917aaa130114212517b8b0e45eaa83c071286154160229420aa0743d422190f29d4f3a9c7548550aa0307e487b54ff83f243aaa7ec1f921dd539623a841ca8d751ac20e45f98bf253928bec5d3217f1a4430f45f9a9fa01b48be94310bf2010401f90bea9fb01b48be94310bf20114008938f038e063aa78d073087641c28bed17d29cb01b42fc8011031d4b4660c8c130936306a8bed2d10bf20044022803f22fa010485fc1c70122461c51794d725a607c451889b7145a13fc81681e7217d4b462fc801100da063c03694e325ee523c2fc8011008a00fc8be81c701224b449f1918729e145f6036917122fa523c97b818f25a307140e392d122d14e3697c94eea63b4e34a77517da9ca45f42289172a2e3116c2279176a29f53bc2e2803b106223a6983841e8bf317e403688e92862025c04c93fb01f20714969916922ce161c2218d7f099645c498e9405229d53ee283851b15c953e6235848ea9ef4e2491b54a180c25282a7ac5f1049153be2e28618a9c71824a1748e9a9c623a28b5d07708a241c2474c5f900da53bc4748097013203e40e2906f22d245ac8b3915700c6161ca79c5ef0d1a10bc9c4d389095553c62c38a30a9df17e4036948f29d6071404c54eda0ea116c83b518b8d1a1a148c554eba2d245c437a916aa9d35044a2e50798cf21a2c9d79078a9cf11d49a754e5888a10ec8bb5451a8a248da8c4c68d0d164622a71c1c70a4d538629f8547091553569f98622a973032401353f38e8602723cec86b10b620823bac0a103ce00cc060821f0f3a1dd29f8c4290bc241ea996c56903e1461e0858117203d455607393f1049123a6996917b088a460a2fcc06d012e02649fd80f902564554113931d25ee1234969860b04b2508c14f817f084a4e3ca22907522f6461c03185f9085e1fd43bd80e7013e23a40135155a2aa123496993f3288a41d48a9917b22ba018ca48d2370bfa0a84a28c7fb0f620922a22c5871831505634a8622a80b48dc3fa880309564ff633c8622a7e74e3ca6993f320ea454c8bd915d230a018c2fe83ed05421a2c9c553f38b0e4cb422185ff0bae456c8a890730c3e0a843358bd8a2ab50bca4794310bd218248aa92d10b0e116c60c93e3a68e15eca6e5155a2be41dc8aa918b07da0a84030868527154ee63058258a71f4e3c8bd843b22e94e3e227844322e54cfe25585850a51299e56c820314cd4b4683a918322a6461c030808d0be201843d787f925a2) (q (ReplayFast.packedGroup 6 0x10e682f806b06d247dca4390e70872079c8c8829704ee0bfc58a8bbd078607ba21cd05f21ce079c21c835b06d23e047be804329d61764a99823f047a46cc8a1835507820cac0f78b1a887310e494d540fa81e10ba97cc41d25f2186207fc06101fd20be1a591b2887347dc37e92a72802497c21c84510d1a4cfc82f803f29de20cc3e094692322178c41791b300de025c11e80f904de0fb4170482fa3ee0da437e92a72802497c21c84510d1a4cfc82f803f29de20bc95d90692a6242cc8a1952f80d6048c0e38094a8d310e48fb86fd254e500492f84510d1a53bc41893212a5e00f4a29c23105ea193a21cc3691f023df4a29929b0bd617bc95592a524ee10e424281c72a49514e1b491f72a72514c8d985fd0bee49dc95293ed090a450c859806506560a84122545386d217a41ad8f811efa01bca2994eb24be521c9fa919121ce0c8c95382ff28d154e61b485991f023df43d593212a7246cc037945329d6497ca4391912a6a439aa9cc3690bfa17dc93b92a527da1214a925537806a09dc9af553580760bfc118553380864feaa98c0650656092aa97c5c50b86497ca0092a681ff028407f8cd8aa27202c29954fd8bc608fa1fec53509e90da68fb83fd00e20da494d868d2a26306c34d860923ee1a6ca41848504b242cca7e91b286d30ff41b491912a3f176441c551386d24644021928d2a264a6c2ec844f2a3b10a492f551388b64a32a79c18102810ff6a7983fca9fb0a845ea54f3a4ee4a3422194f2a9ef0fb460154f39efa3e041b4919129d646cc2ec92772a3a03e494691f70b0e53dc33c86850c3e17fc95254eb808601bca8d54558bb208f21fed29b06d2464494686fb254e1c041fe92308fff4c84418861886d34a34a8e87ff06d2048c116829723ee417c13b945524ee110c5e15455808a1214a1091f7254a1a1494d869b08b631ca3ffd4fd228642cc1b4928d0b0e4a343ff806100c646cc93b93052462514ca7547ff8ffe541494d47ffaa3a03e494691f708b61a34a7984ab24ee1ffc95d94a128a929be98292308fa3175c27c4369a4be4a3422787d106d2072c53747d1a4be4a34a8990e686d30da48a1928d03421f42537d28d2462497c8fb844f07da161c6018c1929aa53aa3e8c369228654743cc812329f91e6692f822d23ee417c14b827708ea2a4a1b4d25f2a3a03e494691f700da29bc22785872a5a48c41f681b92a3e1e643e8821f03ca54bc87381bf06d154be01e85d12a520bfc3f7875904610da60b2931705ea0ca41b4551f807a174498393212a5208c487382f52a3e4f3aa96c1c527f1087e1f681b9043d29be116951d251a47dc020803f0122439c82f829704ee06b453755298976107aa8fc1bf038a48c417f90e6a04b1a348128618aa3b4a348fb951d005201140218041007e497c8c890e720be12ec13b844f2a3d5476a94951ca8ab46cc9829454aa57018415085f1271554a60368096aa4f0a2c11c551daa3a5496a7e9142aa3b547482f803f294d548e26684430861547694694512a3a42caa90c043052d547e2e8935f25fa107aa8ec06b016247dc04b80450086497c8c8829704ee113c08a89e2aa3718142ec942304b208fc967823caa33179411f5517877a0fd4a8ac3930531544e25d8c14aa2348c487c9142aa1f010c11c550da166026c0e39450aa17521492f550383f24fec8a1550180de024aa7fc071012d53f60fc90b28fd31fa420f54f18126003c07b54ed8082025aa75c7012535539e1ad835506562fe2a5ec6fd254d529e0358096a92300f42e3861910624c849af826f27ed51ae08b89cea8ab1c04918545183f2450a834c5f120d1501622f943125354fc63a6874507e21cea9c7c5fd00d20a8ca28506f8bde11142179363105e41ba9c6c2b70c164c6a9a7c2b727714cfe9c685f8a63b12d4355814080cf019ca53517186de0fd28b5c68d13ad45a601b847522cf129c40087ff260e4d8ca35515585ce0c728a9c60f04b109ae13585bca2a30b041cc8269004e050429fc53f0a8e123a87bc141004d41ae9b1906aa1eb15142a7848aa1e716ac32250f18c5e43b6053826ca1d717e423a90768ef30a840868061014200dc23a80e70ef24c1c20e859919b142de2ff917ca0fb174c9a9507b88e64d3a83cd34f20ef4e3c25350758076042c0508475299541ce1f183a4a0db1aa4a57506b905e53ba834d4a10d1a4c72833c42f0d02503a812c82f06974d8c91b4033869601bc019881b81361fde04c87f5807e04aa2fcc03729cd14a635294ae8697206c83687f72a0e41cc83585f920d20d2c01992370fea200c04d80f9204a06842949074a04b41cc57284cd091a41d42ff9079267d206e2fc94ff204a00cc2fc834b0fee419c40d50718b9a107a40dd2370fea200c04d80f9103614a631185290cf241c2812c7f72a0e17e481290f28fef1fdc2fc9069204b0d2c01990668fef17e41a590250fed41c62c284aaa0df4b4c30c5025806617e4038809b013203e40148045007e01040fc9024a0cf29e40ba8c16a04b43dc878902522d2028423a916a8017002c073434b8066149c1a545418a82164a66cc2a122a91f9e2d0937486970d2ca7690752a0e110c839477b80de026228fc6010c410d2e01985f9069607e4a81434ba2e201140388098806717e43bd851f039a07443f3906720de00cc047906d07da) (ReplayFast.packedGroup 6 0x50143b58835068a4a94000929b0bd653bc2708618a80b29bc8a1834502fa417c1b49015280a0154a05c05b021e01748d9808b24ee550497bc4e725ed50161a28369202a05f482f93ff80564ef6087808694df0d141b4901502fa417c015805927fe29bc8c88369202a01641a2817d20be4a94000929b0eca4c1c41b85f909c316fc270925ea753013418d94fca0cf0c5411f4a6f86d2405402c834502fa417c95280012536171c41bc02b0bd6044c3408781906e021a270c05108510d161b490150002117c94d424189c213742a8417d80024a6c1b4901508be0da480a817d24ee419c02c805b228646cc982817d24ee0da480a906700b646cc3088057216601648a1805514de000494d82412322171c3c092a50bd63e047be923123ee1a0ca3382590c320f841a282af106220d41d293210ed6209401c808b04de439c07c80472819419e5378001253609048c885c70f024a942f58369202a4ea40444a6f80024a6c12091910b8e4a942f58a6f20ce4ea63b5883525a717d430c4a6f82fa49dc1b4901500b2016c8a191b3036a29ba833c78106d2405483380868cb70da40d4901484834ea4024824121ce4a94000929b0bd60da480a80f90d0206a4045876b106a53bc30c92d324bd090602482250f0205f493b840b254a000494d85eb06d2405412090b3014a01dc01381352286016483380870ed620d434094ef0cb6497a120c0490f0247dc1b4901500ae4a94000929b0bd61a0c1528105010e1d9c3b587c1106a0b74a77861904de497c2e1824106364a9a9d4d067254a000494d86810d36275a833c369023a405241fc28707491e061b49015005e4644018842724bd196e2f2842882fb0da480a805d254a000494d85eb02fa012c92f85c5281e000494d92a50beb1a0c8fb417d86d2405402e92a500024a6c05185bf0b8a5472051c5eb20cd00061b4901523ee046c00092770f324a94000927723ee028c9c791b2814705f492f92a5000249dc2fa8369202a028c7c08f7d00ea196c9d491908cb70144a8d42b3809e4ef20bed2a5000249dc2fa8369202a00c49c34001814647dc9528369202a3e047be807702fa000402c805b228646cc9f6950d251a117404587650ece4cc498393211006497c15991912a360124a9c905e85670da480a93ed251a117411380770816539432d905f21ce0294a26417da3ee4a94051868500ee180c1b490150566439c016952701061d8c3b392bb0f021f0432e91b3107e501422e845309924a3492f93ed0bae450c098817d065210a498d804b00a20a7c82f919127df09dc16e483fa54a47dc1b490150566439c016952701061d8c95d865d23661d9c40187652642028c03b8f811efa4cc492f953920be196c8c880492a35196e1b49015005a180c2e88231060a54ea159c369202a20fc32d82b2907f0da480a84532a150ace8fb92a501461a1403b840b06d2405404387650ec61d9c98392bb0f82200c32e91b3044e20fc82f80a5008e0acc0138135228520fe41f804d009e4644a72925e907f129c23a942124bd0ace0b892a523ee19748d980a300ee180c1598258890711fc241465d8bee502a159c04723ee4a9405186851f023df414f82dd05be09bc1f4865d07da48c441f82b32a8520fe0f58047014a01dc20592e3004e04dc0ab815b074a0abc1ac83748cbb03c49ed40a3a3ee4a941b490152166028c918883f257619748d9942528a14cbe2538f7f90061d9a41fc0a3246220fc1b4901523ee041402b8763010e020c3cc92772a4e439ca85879924ee0da480a8457251a4fb4a0c483f86d24054014802f005a464487387778bb20c4c11f40a386d24054051865b806200b492f948521cd028e1b4901523ee041495282a500ae553c3b2876326424aec9b1883f0cba46cc302877724ee028c32d8679265e464417ec2fd0ca64a9a3bbc79927dd19762fb88408ca70c04aa542fd8baa186a051d1f7254a3dfc1528369202a0414a4680572a9e1d943b187670f821ddc07380a328f619e495d932120be15dc1ec86530e4a507c43591b3265e4644a25925f0ba208c417e82f70ea9196e32d859b0cb952361b4901523ee041495282a500ae00ac050948d2a9f0da480a8087010606ec0d181af251a450c87393ed290a49dc220925eaa9b174420e554b8b9e08c2aa4c2ff17c553962e894e4aa8f00ac9c355458bea00ac08993868fd30b9c1a945cd8b9a12f43f45543a36617dc1245541836e4a32a9fc369036a4052a92d4252a4954f6043939f049154ee9fa92a6aa730da480a81110d0a11d4253552786d240540cd81b122864fb4946548da91a1d8aa86c369202a50949f6923103764a32a81c44724ed53ae229925ea83306748a153978c2209623ccc369088e40523b7c369033a405221cc3112a4d0da63b7803f06d210e4918941902464feca92477983a202623b7c369087248c40e8876f008a4e5a3b7d1f720be0464a75914324be100401b84750f3242cc050805f0ede01c40379277236610ec3bc476fa9d6450c82f8369087248c40e891f71086026487380430262464411082770e9e1dbc061479986d210e491881d129d6450c03588430132439c02181990f324642a75d05f06d2531c92f91f727f6010c8c8829704ee51a623a8bc4887351a41b48439216604ac01f9502a8d30da4a86843980d610e401f8123012d)))) (q (q (ReplayFast.packedGroup 6 0x15a46bf528d8da61c9293bc3d324bf1b34392523185ca1f4a8fbc3af0aba02fc8d9c15103d146469778724a2871d6c42f50ef8086026240cc81910e1439e42f875b0e1542ce06981f4a0e30a4c1338644a0bf013c72850158bb61af47c0c5b30c893df61ed836b256129be026823891d3176411d482f8ad24bfa40ac1ff17151f562b481f48f370f6c1b783f88f331744a9b4777837e4f5a32dc043047918be2ea85d724b9173602b8105010507b6023816d03be07b42a8436980e64ada18dc5fd04910bf6a9b811127250ae603a938c804b171c01787650ec64c8495d8825046253d41d782610049092e017811127260ad20bec10f011500962f8805b29ea0ae4125400182fa0004242802485730b941e78165855a1eec3ea4025a4ee00948c8800102fa087c8d985fd02ca0da480a802f023a4e1a0b2c17d000212143cc9276804b05f40008369202a00942429502804b00040be8025090a49da012c31b000205f410f91b306d240540b2929b0bb20bf4873802d0eee009415c831506224a9c2e6823d0c5e1dbc92f840911d24c8a317c369202a00b402d87ef0eda52622e6c369202a00b402885cd24bd0ae60b2929b0bb208fc028804920be497c1b49015022611d409789ce804b1ddc1b4901505fa439c01681652536176400085ff02fa087c8d985fd0636089402d8f811efa004411f830d062a0c4495380252286066c0448765260e1dbca8e4025804a007c09e86af0b7a18bc1d282b90cb603da3bbc369202a0bf4873802d000205f410f91b300b648c40d7941c8edf12f483842fd82ca4a6c000831b06d240540be821f2366016c026877724620bf409a879b0ec654fc3b780888f3700040be821f105d05961b49015000205f410f91b300b6059440a879b21ce01349d48313254e08fc2e185e524be00c404487650df64c1c946841f039e1adc539479b82ca00040be821f23660da480a805b0f3520560b2800102fa087c8d98369202a016c9188815275252f23b7c0310056497c82f80a5264505961b4901502ca06d4918416586d240540b283130352439a32dc0f9270d05960cb876f2286059432d90e682cb0c6c112817d009a04d40b2823f0472169c01388e9a762029414c431b86d240540be8073228606740be807300ee49dc1b4901514de4a6c22682fd0002087c8d9831b06d24054226805b06262056873879b805a507218dc369202a05f403b927714de4a6c226800d0002087c8d9805b047e16fc2f285e324be4a9c0188be301121d9435b88e885fb00040be821f2a2246ca10fc075269d05f640a90b3043e05f40e0945082fb50341b490152166015ca02925f006243bc0438763257605f48d992a5043e50341b490152166015ca02925f006243bc0438765264220540be91b30b3217c494d82fd232208c417a837706d24054a02925f00625034859805721de021c0be91b30ec64aec1948245054247da10fd0b328a2087ca168369202a48c40da940d2166015c0be91b3065251d48fb421fa1665144918940d06d240548598057280a497c01890ef010e1d9c3cd8765260e205409a81c3251a4dcc953940f0636161ca0c821f23ed506640a81e5283205b2a16c815026a50341b490152166015ca02925f006243bc043876326c605f48d9818d032201ec26492770bfa10c218dd40f281a0da480a90b300ae501492f803121de021c3b29321102a0bd418d541986d24054a02925f00625034859805721de021c3b29307083a4c8440a804d008e464482f80bf26bd503ea02925f102a17449d49190863708c418d9190a81b0da480a940529d5502e3e987b3050550163a98814a7ff0bd4969c1cf02d14aae024823ca54b507c8fb4815a1ce205494d92a523ed43be87790b2a54b05f48d98369202a00b48598057020a52843d7876b08be021a40ac369202a00b40be91b32166015c40a952724ee17f48fb8105283e1ebc3b58447010d20561b4901514de464400085ff005a42cc02b91f7020a2054a9d50ef86d2040c80a4a6f8bb200042ff8620902b173c18280830f4208c217ec04d0eed05f640a929b02fa5494918417d86d240540da8815253647dc5379191216605f4000860b05f929be40a929b02fa29bc00042fd86d24054017810500ae020c3b2932105f929be2ec9352907f011ca164815a16605f41b4901523ee0414096916a8fe30964967942282cb013418c8239078a059221cc81509ad0d160258424856b171ca9b425787b64b9a0bed0b323ee00040be929b0d2a4aaa0bec369202a0414000860b02fa43bc1b4901500ae01f403c9277228611342f781a30fe105f61b490150cf20414000860b00ae3e047be923102fa095ca339423056a0ac493b8019001a13848c88345074a0c3417985a5047d05f69188369202a19e408280010cd605f21a2c369202a015c270919108720d1482f44e18bde1134270417d86720cec000860b06d2405402b8259002e003403e9277089a17bc0be919109c300bc2e3878082fb3e047be817d068a417c21c883e868b17bc1b49015089a551a0bec239047a0c442d1826d07490006952800125360d14270919102fa171c2f592d282fb29bc8a1834502fa417c1b49015106a1dac07d90b300e6502c1b4901502fa417c1a288350ed64ffa2fac5c70bd61a0c3ff953681f700ac02b80fa89c34a94000929b0bea) (ReplayFast.packedGroup 6 0x1d1aaa5c81d1016551e23684beaa874b6c38d55418d722dcaa9fc57724ed450e2af870722861c6aa9dc3ef25961c72a93c5692a4d54e639e8594aa4f1e2c0f98047019a055c0135525839e1642a8ec2e516e70ecc5b9551187a215d40bd86d103fa0cd43e68792aa0715a40f9525f8aee497aa75c6cd0e4a4d3c382422d845a300ca75820d139933361e28ccca9d708b4a818c03078a53aaa81c22d06fe540c601550d8f1a2042a81cccd29d7080c58f54998d961c92666c56921650dfe60c8211180508b61de837f199a08b41ef940f07ea4b9c1b78bf318320814a4c8b1f1b0f034c6c3549984be52645f154bd8c9e47b2a4cc3d105ca3074386855907661f4c9b3c859101d361e0f782990526057468f422d845a307a6bbc2931a3f177c11f4ccd861633b46664cef963e08044e64ced877a503a666c37f045a0c2c50183bd25d62e3c2b481f30286057c1de879b1a4a33cc1728d7d1b161ae41d9855f06ba2dce18487c910be1c6a501c741183d24960af832092471d1404e430b99de2732156c3bd254d08b6156837f077a33bc491879b07f602741c98371183a0d6c5018d1f14223334492855901a60ecc35a880f03de0a4c42f8143045a1f241854a0386b615dc366927710d621b442d94510eb61c1c60c8559101e143c6744923855a33bc156837f077a248c1b78371140624946768d87040a2e32501c57716e6284451a8a2d2932280a5b9c0d303de072c09749238aee0f6439083bd0e8a0fd41ed8b731246361c6918cf10d9a0d74392886d1af61d6c2878d1d8d6e1c1a491cb73077a0fd41ed857707b2248c4928ced8aee49dc435885b1a3a2e2496e8cec9a3b08142ac880f16a9249668f820516cd248e1de83f507b60e443278d7710b24acc393872524ee194436286cb124a248c5088d1d2166034c2bf85370a72545c35784890c86190421a85bc9aef51449b38d7713e633b29b3c55926ce203c3198a0301a6545a5b9c3bd07ea0f6ca758b731b0e28d410294bd171953ae68f8a11040a2d9ca5ec15f29792dce1de857724ee21ac42d8b7329d6540c6bb550b8d620c82a81c205170953ae0af8a2d297b034c0f74b738d66157c96087170c66545c5b989cc99df083c60c42ad86fe0ab41de879b013a0dc42ca87210a420724373864f19de360ea2892ad0d961b3468e4cef9a4633c46c18d7b0d9a05ec35b914a996315e4290859090df13f49a342ad855a15dc1ec837f0e8621bc1b78371196233bc39387250ca219543668b67193e08049e380f1142133be1568b1f10d6216c156837f10de0dc46778c1c9a431adc6bd4cefa8a24b02658cb8b1b12348467792ed24ed21be3a18577077a21bc5c58d8907ea0f6c690927710d6216c96086b31af121bea6f857707b221bc39387250caa1b1436586cd0af632c464f81870a4213d4972c537268d21be60e886b10b621bc58f83b90ace1c74319951690df02c4435885b077a0fd41c892e510dd52562909346a5cb158c31b87170e3a1acc1dc8b8490df216c3c38b8325824b741dc856703d21ac4673814306410ab62bb83d906fe0ef4417856903e605740ab80cd02be21bc3a182ad29be0dbca4a8c1d28a252f4435885b25ca0ecc5f154bd87ba098c39392770ca2249449193c7057a01d401354959a424adca4a5499a56e27caa4acd791ade33bc6c4855d101d0ab61bf886f077a15a40f9815f0e8620bc06982ad18362f5416889cca91b1484a3ac437030a13da515c5a51f0121be1bf8569077a07cc04e81cf070315ec2c842ad983615dc1ec8c1d17aa0ab432a8a2a855b15dc1ec8bd501ca1954393886b10de216c3dd82ad07024b94a28c6b30d6a33a2972c7190e3618dc2af8d6886ff0dfc53c4d6d8ad251ea518c6b315da52549b99276943b49dc359887f90d6216c9b3437f832e08240ff820b28a221fc518837f143a3062659c3610d9a49dc359851726e528760cb874307f60e4c50e8b7381a62c7a50ec12b025e0a4c03590ee93e7157c407437f86fe2e0c4f98d6c86ff28745b9837f13e62e2a1bfc57707b251d48598cb30aee0f64393886b10da216c3e6837f07ea0f6c5c68b670ac618dc0b983610d9a4b9438e437f87b20d6c5c685630c6e203c38e8b5506fe3df45b381730d9a0cd2a3ac5530ad22e145c6863719661c9c435885b1b0b1acc38b4cb38ca219545a380f1278d2dce3908197171242cc06985350a7207bc6bb8d8716e61d1429586b30a2e52d49494b739b0a15dc1ec819707ea537c1c983db19660a641498d1f0caa01342ef81730e4e191443886290f2e07f40718125013201c42494a3196e651d42b48d40943b3064a078b8f13e7034c417487f840e07fc4db820b14621e2c066819728a215a40f98047041228740ef940f146e51ec519948d0ca219544f993c704c60f7407a887f012a04d409b815b074a193c9ca8e939bfa0674749548da81e28dc2bb83d9145728ac3938a3510d6158c31b885b0e2e1acc516547b8e864f9aa3ad45116e642cca3a8ad1040e2872a3ac20d04122672a28c3bd078a2dce5b9820303fe2b42a26c6b502a243a2a25c86b10b6203aa16c325283b0e6414a541987260a52a07c3df0e820feaa06c55f0d661c6aa02c6b325814ea631e8bb4a71b4bbc38d53738e0e4d3e3ad886ca56f4bbc93b52b1901612fa953c3dd07f54a961ee82c0a537)) (q (ReplayFast.packedGroup 6 0x347240ac22d079615dc96883630e424f0c27e8521102a35d443686cb0eb6348438352d196ce33a45b38c51075615a49a38b670a4233ac365872510d6216ca068cf09a3b0d8c68e52b78d9655c26c1c3e50e7133be33486c526652e2e1018c02970b216ca024b678ad24b22570c5690796306ca409495183e305c2bb86cb0e4a21ac42d8b66902b35f4a4c8d748d8730745e186c305aa18e41f787e110b6514438c430b845a20541858ae1170a0efc1dd8c1b0e86360c1b78b8b19dd360e11688150616306c9f98ae0970b08b440a830b15c22e141b893f3183531d63a18594970b08b440a830b15c22e1460d874322e24fcc5c5c59506b60744290812d01c62f8c5f98c1705ca54423e2c7cb0f892e1695b830b18ea2e145c54c75a56e4bac9688815045a0c2c57087430f36165429086e718ea193c6c152f38d9a4ab2975c815045a0c2cabf8ae0a5a34bac5c752b7902a08b4185958f15c135ee172835d01ca5442570cae1178635ec8b88c190ae22fcc60e8c15183e287431e8c12a2a315644074d218d6a34826bdd4731835215613082c910a92e161008a32945f1ae418448bf82ae226e25981408617226c185889b102a22fc5718cee917f307c116881517860f642bb8c1d117e0efc2b481f302be0edc31c94510e32216495987250d964d1c4dbc521182d22fe40a889b045a2f0c5c28c1d076e0dbc2bb83d9136e080445f885925661c9436286cb1af62e1a4dbc57707b226dc410885925661c9436286cb145e35ee2908187291a076ca7681d698eb28d41008b8c970b2fcc2bb822d178631d45c292b710412e161168bc30c7235ec1db8577102a49dc435885b281a1c6435a8b85077e07cc0af8ce89af70edc2bb8553256e1c7264fc0bf20c131d644d8c9f18ea080451a4c9f845a205444d8bc30aee0f6451a8201171a0efc0f98d7b0286057c67883af05ca1b341ae86b725e61c9263ac56917192bae2bb83d90da6564a571c569077e07cc1ef87410afa54941fc489b902a08b444d8bc295830eec1b883f8940701d412a489b983a2b8c50192a70f362b0444d8c7515d5280e64f8a0298eb21ac42d8c74993f21ac42d8c1d18eb0edc5b3d40d1829280e560874114060dbc1f88c1f15ca2bac32880f105862d1ea33848c94072b8c9d68a0315ca19545ea4a0394062b0259ad56d10bd2bae2bb8ae524ee195464f4ae9830e0d4a572c3d90aee1c9a571cac115c62b92573c57d0b212b961df8387071202743a08b1f183a307c41083d90aee216495992770e4a2fcc36286cb06a6061c60b4ae387760efc1ad836f163e30745f18bf30ace1ad41728b7302a23052570c3bf163e081460c4ac18cf24b42559c46b015d2a8e0af81ee9523177c11e48bb87ba4b9a422c3b523ee1ae43c68865104520561168815108a5624638863718e92116422822d102a29e410588bb0aee0f6433c864b1522216495987270cf21a14340862323d1138e2d684e2952330746098bc3076e297e2b1871c94630984a0548738e1e1b3417288730e4922ee60c83bf1135227e2b4947e9137503c60f4845902a08b45b38ae7108a0f642bb88bb1522226c44f8a5f15d6208442c92b30e4e1c9493b86510caa1b2c5608aa315ca0f6c0788f7d058604ac096848d15664f8a45dc1ff166a2e340ff8b67076e18e451888bb10d6216c45fd40d170922ee45d88bf0aee0f645738b670e4e1c9493b86510caa1b2c5609347168e2e1c1ed80f11efa0b0c095812d091a2ace0b4824f007e139c8a84a318aee0f6429a85390aa61c7442c92b30e4e194432a848f01e22d1a422cae7102a19e4116884503fe2cd45c783df0e8215f45c68737076e18e436293e70aa61c743258b8510be145c359875b25521c1c327835b07760fe2422ca9114be2bb43a08aeb0c72208443088630f6e1d7c1da8ae115c602fc8fb957715662a8c1dd92a6902b08b4ac69591102a28c457481ff15222bb41da947329022bac57083bb0aa618f4ac2945115c61c7c42291f695d31d0c2ca8b35171e4cf4a399481171a19a45c183a70776154c3868b470c7a5614a28852707aa098438f934110b248c45604815902a2ba2518c5770e425644ac687430b2a4fcc27e835b289a0dac560959915d628c4571559983fe2c7aa26d58502d2193ca2681ff171a2e1435a814d21d1513652f8aeb289a2b8aacbc84f25815656383934f0e49564e0bd87298e524ad40fe5591ab1a563e6b68c1aa8ff1d04a3f558d9832082c53c558b8fa61ecc14055898c7218ec6b855878b064cea573d58714be0814573558783fe082c5c44b6796ce081c0ff89b696cf297c100899c95832b040ff8b66ab0b2acc0ff8b54ab070bec0f455818ad24f9aabfc667267955f6411884503d155ee07882c0aaf321843db957784c20b2c14148238c7a158c38f43078ac6208a138c38304e20c1aabac66b01e2123aab9c5030d661c1aab8c4af0a061362ab7c5790b2555b640584c2aaa311acaa8556b8c9e4a4aab4c6d70dba559e32186410b7955962b99498aac70f34392517187b645c2ab0c56f24ed557e1e280d303de055c0ae808f2762361aaaec4af10cf140c36584c310ce1c92aadc6670d3955662ba83d90d9646468c89404a80705c4a01555381a2554aaabc26301e219d41f282c0aaab195439355538196009aaa8c0eb015d553e2ca858f0afa) (q (ReplayFast.packedGroup 6 0x3d9c412879f25761e040be8083089a016c7a492f71da91e060f08197035e4fac0c78f130652139c19f8f4928ba3b523b3c0290b9a3a2c9f68f4900ba522a2e6c0590336020a10ac1b108ba05f2082c76526424d7c2df842280130e341cf829925d60024082821504f6173423b81191075173610a827b03be01140208e8f1cc2079c58a4215805237240228043008238747278e0d042a38a42ff93f51c12383470e838d07361d9a10ac8250f4a1fb483d41059cde4bac01481e103c61a2c08f810526463874a0585c908a641dc20e41059cde047c34581051c4201fc00492eb00520e341cf829903be393c70685cb0f021e8c3d287c10ed60b842428e070252173410a89ac820b39bc00492eb1e12381c2238029020a01740438765260e4c847338e0d0b961e02733c02903c2078c9918e669e1300a408f8447270e17f410f8e108f03393c9af8e0c8b83017434485c1089a17bc3c04e7588be12147a24e6f822209ec03f838d073e0a6441ec477107704bc4f247a9907a1fb420e47679c660c9425e830518a900261cf87a9053e4bac014838d053200243b38e751cde09e42e5935f0f4620ec7848df7008a3cc2784ce6f0b9609e4313867f0c7e3c5c022940a9ceb0e341cf8299053e1d9c73a8f091e2f04646e44f09808604547064e758b9200a413c935f0f4620ec73a956d1c6139d62e484110c4e19fcac6476780521d9c33f8e751b9201140218e1d1c9e38342e482dd26be3a7e99087be9ceb19fc13d82dd0f7e12449908847045e39be7378051008a374a737cde300863a8a3b3ce311bee09ecac24009873e0e543d482bd053e4bac01480091c9e39d42e5935f0f461f0408f868b05b900261cf83950f520af4975838d0532047c02681e303c24c8c14f802900123a7c33f8767262a09ec16e87bf0f8612443b58847010639840cb819b035e39f4782833f27d51d9e33f81e303c24c8c04387650ece4c1c3e08e6e9d3f38c47988e8f84f655b2004c1e303c24c8c0028e9f0012022c3b28767260e1dc43e08e8f1c6251f47984e8f8cfe39be16e827b1ccf38742e4940b0839002602c805d03c6078499181971cde00240c7818d1cce0cfc73281af1e11399e02c8009260a3a3c27381af0376399a004c67f0c4e382c0048e7c9d1f19fc3138e191e0a002613d8479001139be02c805d1cde3d3474781af260a3c5a74fc005262a3a7c2298f30a62b114c70e4e9f8cfe09ec16e87bf0ee2502c0614e758052393c7068eb5022219fc16e87bf0f8612443b8876b108e3a8c0278e571cea020c0028477018539d60f08197035e066c74f8e75067e06323d4d2eb071a0e7c14c93151c9e55fc33f95892b1e56446e981112a4a1ea474b5525a62a0e341cf829925d655fc33f8e4f2a4a2f2aac8c5cb2b1e0e341cf829925d64c54abf867f0c4e393c11787a3107611dc31f558f871a0e7c14c92eb262a55fc33f8e4f2b1d513e02c819b289d563e1c6839f053252645e58e112a4b549412c5589871a0e7c14c92eb262a55fc72795891c1a172c022867f0c4e00a4ac7935eab134bac022838d073e0a6498a957f0cfe189c72795890b9608bcac7c7a310765636a05863eab130114ab68ea2aaff393cabf5585808a5612abfce3103be2c54abf8e6f009e5616ab68f30aaff079c718551183be544298ad2eb071a0e7c14c81e103be078c991804d262a3cc47188e6f08f209eca88c1e7166d4c560f181e126464bac021838d073e0a64313867f2a2238746e485c9262a384412c86110c0a3884714844100ba028aa88c27b2a2255b623c8bc4aa4b181434d551184f6378ca4c8ec504b218443028f211e52017422685c1106d52661518bba8f530a8c2fb805b05ba1ea4124544d89ca0d4a98ac2a30bee016c32c82488927102c2494e4f9c9e4c547164e4f84ee09ec7584e399c720a941508ed89c73153c2a2853d0a9638e41518e4ea5d70e341cf829925d63bcc70a95111d3609f40f081e3289a11e4a4c8ee2aa230e341cf829928a1523676282a11c7d51460f081e328a14bae975838d073e0a640f081e3291a09eca88548d83c2078ca468e0d04f25446a26940b2933102446c8026a91b07840f182252646009ca0588eaa8a308f411285a7004d51360f081e312162434013540b88ee11cc70e52eb871a0e7c14c81e103c638b49758027044a3ac413b88d8a5d70e341cf82991c5a102479692eb1d6209dc23a890ca66717bc9c347ff8ffe209298ac2791c194bae2d3823ca5bf08a411382baa5b309a416052d18b5a16843604d83840a26d2675c43b08a63f7a674c45308a2404a5c5cff508be496a185c0ef086e1232116c30b041208b453c437f8b4216ac326869a86170c2c601422d861608b41bf46c387560b1c3614ae18bb64c543234aa380ee13ea161c57f086e124a15fc2c307260afa433c3c315452056078866b058108b61858b8b04591b0e1308282845b0c2c1168c0288db15d41ec84af0aba1adc43343eb8e7a19a46c1422d963e205460f881507d615a4a40822c87d715a4a4a8b6707d64b7c2be858f09fa0d8c6758cf119d215d438694510abe12bca06885910be207440584bf08da4b42116c22d25b20f2c5b386c315c23622574c6df15d14b461b18ce69aeb05c407181fc936f15a4a4a4815a786205411683cb0aee4b4427e8d1d0d9626da68ec725269e) (ReplayFast.packedGroup 6 0x1e8485f494f8bba4dd24a4c2771d451d462a7842d274d1bae0f181e1264608940428043004e1bac01c80070ea21e0470e48e5a16e38a23a8c1e303c2089402180272646177c3a8804303be239411f83131cc2079c45948e5871a0e541fa8f0507da23923a8c4750876253a375c40b010a0e340ef83951c423c8423a88c303ce07fc1018e65114624c40e583f48c9307840f188d911b6009a20dc42d1cb50bf61808bbc800b10ec01b84a722d220040028771018504460788128810b00e491b8111010a051400340b39e6202cc71f41458a9e151485b84888167087c762408583c2077c0f18e291bde3d14015811f088e100c02e8649010a09dc756822526463ca45c18949129e02cc013804d1cd205143b28086828b4c1c3a88145083502167148def1e8a047c324805d088e00ac0f081df03c60bf4756822526463ca45c18c71129e009c02682331cd2339c0a48151010a4e4420d42fd80ba111c01582fc8c930174223802b03c2078c23a8f2926463ab417ed44305f904460039077007248dc79e86491ed61a146f7811f1c52078c0f0840b0222089c01380291e52114c23a817d1d5a013473486eb1ee63a1a375c1e303c2102c1138027005238a40be8ead009a39a423a8453023e4c1478781af0dd53dce02c819b1efd192601c92371e7a37bc08f8e2903c607842058111044e009c01481df0c923ca423a817d1d5a0134734821f0252079c4dc4649800e18a491b8f3d03c607841cf838d0bba4c8c14986490d263dca7bfc4a71efe021279ec0070ba604443089439288208b470184531e793bf6149864a8dd74cbc3754599810e4e7c32e41118222180c2a7839f0a8a0e540f18599057a3bf424752f79d461a149f7484180b6511c32e4599a2fa001a088d23700720e7c0f0838d03c638a46f78ed102224f4c7b585991e524c8c1498ead04ee1dbc4e14599a7a63dac02d8111005611d422980870eca1d8c98392bb083a166442092f6a7a7016c088802b03c2078c34282a30cba1eb43d787c10ed60b74043827708a63ab49918f28a77b04944e24031805600c470e534d98d6081459949fb93f64ccc4f082cb14494cce16382cf13d127ee4ee89fb05aa27c298ad34d01854bde2428e46a5d70284a2c52d39bce10fc6f15237800e08b478990778bba108a78bc45f04593c4e22f84511bc53bf609780f69df302fc4ee4edf8d7a39e62d9864c89c301742704e5b8a9e151424449ad80d221a23b7c48502511bae08f808a8d830174218410583c2077c0b340398072041477780070dea3bf437d8f168073041477789ad00721b0422f8dda8d8301142288ee280a70784273818e8073041477789ad0d8200a47758e1503be014c022804300823b8c74d8e5b0bf211d43f78759046200e476f81d114f605245904053820a3bbc4d686c11e2600a47758e15000e376c73c93bd20ee014c76f46c18b8a171c77180511d35014e3b29321260e00a491b8efd0dd63b8c029804d1cb61dbc77c86a5062a1b02029c02903be3a6c02993ff04611bae0148051009e3a6c72d823105ea0c143758ef8a46f1dac41a85ed0c3219e43778ef9073e0e34a04864f04660a4a83bd0770dee3bf283bc6fd1e2f52b477c4e7983c2017402d80591dce3afc73c84e7032a0d3419f8efd0dee3b7a789c9ad00523bac0828e15000e16fc2ee85df0bb63b8c77c8f1300a63bbc6ed84591d36077c78b87a50462194c17a92d31dbd3c5e3f694e49e273be474d8ee3071a0e6c0208e5b064a3c2625e8e8f860a2f9a727c1e103c616e49e949ad820a3bbc003839f03c20e340f189ad004e089411385a90b6e0a4c75f85f11ca2393a737c5a90851399e30b822c9c9f38547718451267e19e432449ad9c2a1024771847511d523a602e81bb011120ee0f081e32891041600387a10ba6041430e47a18a9e15142ff860309111e0621d822c8eff16ac326476d8ba61882219d45d0f5e1fe42194767865a2f7a11dc1e1072a0e6c0c7819503920d42117c45d0459041634b8f00800f4bac0038ef31c2a041477180511d3609f40228ddb005208bc3d187a50ee61dac9988eef08ee044c22f80c3000a021a10ac7a1010504160038e151de64bac1c6839f0532172423c810504fa3a6c0268e5b0086376c01481df042a1dfc20e87eb0fde1dcc3b6823b0bc63be425e8cf5172202dc0a487668eff11644748eee842b010c6ed8237042a11642208eef10723b9a10ac04d1cb6010c6ed8029083a1fac3f787730eda08540878767810a0014a654215809a396c02181a91bb504160038e151de60e341cf82992ad9002608c847513c9001e00492eb000e37cc021838d073e0a640828f2d1c5a393ca34415583a251e2003c009071a0e7c14c92eb020a3cb47168029022205f4758804d000e3d9c22c8155042a3d242428f770d0617ac99f421588b24cca0aac009071a0e7c14c92eb020a3cb40148e2d02fa3ac402680071ece116472580fb0eca4c1c2fc40079e5a114c796817d1d6217647368111042a1d943b1877f26c6001ca8f8f49246e3b54302861d0cf245a2003c5d9000e017402d80591e923b54745860326564fb411d8f131eb20bd40d78154842b044410a85cd010e3d64745805d27da3d220bec7990f4a1fb422994e4820b38b40148051008a013c7278eb11be639b40888105042a3d642e68e8b0ece))))) (q (q (q (ReplayFast.packedGroup 6 0xbc0be80770862009c1138ed5045a16742428e8b0dd63dda218c025000e38b41cf838d052a05dc0918df300963cb4125c453045905f601280071c5a0e7c1c6829502ee048c6f988331e9105de0ef80dc81f7077c0f1801501bd0096116817d004a01c47a4844508763d9ca828f2c804b001c7168049044a07840f19323004e102c796843b1e91001e05880fb1c9600940bb80071da90096012887b02fb37cc22984271e5905de012822510f637cc08980fb1c9607840ef81e302fa4c8c796847511d62c84013804d02ed05f6015805b010e1d8c9b192bb00ee01cc7a48e8b0bfa51740bd8430804b21ec6f9802b022603ec6e38eb102fa3d9c22f85c711ca3b5402d8837010e092c01248e581f6392c058800780ea001a0beceb102fa4cc4796417d90f637cc015817d1de522d602d808690f703ec72580b110f51d3e2fb868108a24cfa07dc54f016203ec6f9854501c6122c038800682ef079c73640fb81c6153c058854501f64d4400440fb816203ec22f84531ece3cb42eb8429001a001a07dc0a100ae3b543a78e8b005603ec3b1817705423bca3a7c22d0b3b111c22f845d1e923d9c9f68f5882ef088c95d8249048a16740bb874e90f701ac003483d888e39d2419c44704591fbe1018b208fd7302c1018b268eb3159c1dc871c8dd70674420465d80fa4e5a324c2b50bf33a7c16e42df85422eea16dc4472a8905160048ddb05be373403a82db071a0e7c0a282991be6372413d85f90c9237246f9827b0d1611dc63d46498d2a380a2fccdd71bb60e7c1ca8df7057a52620a2c2db00120b7c6e680770289106e15194890cb90b6e00482df1b9a01dc6f380751bae17f40398dd11b92376c12d801b1bde0b6c1518df70d1a1114415933f1bfe378c303841b0c5220b46fd85c32049106e6ed8dc904b60e7c1c682991be609ec41e42db9b9a376c6f780751bae015403b8de70bfa09243d687c10bf237cc00681df08360b6c32480ed040626aa324c1df04062c5a20ec32b17a10b7e00482df1bce01ec20e45f984f61a2416e42df80120b7c03c841d83f2374220dc26f08350b7e16f8dd6883709dc5488dd285bf00246ed85fd1b92028412d805519b1096e004825b1c2a043c07e8ddb00d638ea12dc11b022a04246e4806b1c0d021601e85d1010a1e62059c4550459021697e841c8013021432482271ee60b7c20d8009007311142288f208013106c16f86490012182c12c829f0072096c08c8651010a089c7b982430bf23c8405985ef00c64baa2fcc1e303c2192411385f9004e00e4004821f04b6046423a812b110917e601c82df0d1a192404282271ee6096c08c839f071a010c14990eb0dd5106e01c82df0c9202141138f730012182c12c821f04b60e7c0f0838d03c6102c013804300820a4c20d86eb0bf21fac3f787730eb20ad471b90751cad1bae02186eb1785106e34684510cd61bac5e542df800e192404282271ee6002485b821f0072096c1cf81e1071a078c794847521ea102c013804300820a4c7568e6904ee544212dc009000e239401c86490012087c3058259053e0214113854f03c215140f1825b00860b7a12dc2271ee63874228868d1c0e04342a781e10a8a078c12d82df804e102c245425b9c1a089c7b98e1d007a17140208e090836096c71a85ed29de453c418883309764c843e08e2504620b7c0e882f507d20dea20dc0411c1238341c6839b1c320c74aa44009810a1924113854f03c215140f1800900862402004c039010a192443d841b044e3dcc1cf838d072a0a4c48780290082396c9cb829f058222d408c894901e200224a4cf291d463cc497b8e9f056922d67148e1d08a222d2487c54f03c215140f18901804e1e862058488883709bc20d804328a1106e1138f730dd6106c2288e2904ee3ab220dc2271ee61bac0f081e308361e8420580270052010445a811904ee11d4756918b20f122d60ef8e0d1c5238c470485d10d1a17ac8a7949b10624c841188151163d21ee32480070ba651da375c9491c39001623a80048c9302141cf839503c621ec32486eb057a396c07b840b03c2078c45a88dd004d22d60ef8091162e07fc53846eb90f6001c01c80850dd60e341cf82931e0a2e0c45a47a18a9e151429e854b1c4209dc753464990f6001c01c80850dd60e341cf82931e0a19243d0876c8c9322d448086491d2e0a8c75a464984ee19244878ed11d8a3b6422885f4921f0a8c7988f6b08a21a342f8933e920338441518e30916b153c2a2853d0a9612147108ea71e8a09dc15a868d0f4a1fb42fc8f211ea23dcc349890e90f70e341cf86eb0526021401c800710f622d471c946d120209dc48b82b50f4a1fb432485f9291919260228648922f391c1508ed092033a5c1508e36916b21ec1ca839f05760e34375829303be3c3c48088b5017e245a787c03910f60e541cf82bb071a1bac1498085000e3dcc79e8f0f177609dc75184511d593c3e2a785451e1d3dce0f081e3081201140134f3d872a0e7c15d8bd49e1f51b4247487b873e3c141c686eb0526021401c80070a9e07842a281e31c423844703840b091e21ec01380451c3a3c3ca3690691c5121ee1ca839f057600e47088e07021a0a84095887a9e1f3874a3684511c513c162168085000e396c5c1894f045a1114743c43b1e5139964478e6183fe22c25c1c0070ba6) (ReplayFast.packedGroup 6 0x199c2c183e32ad21cea70cc2eb074938562d285a10dd10a6e14d83249c230e9497182670b791e8620687a09c1b08d414b4e0b859a2f62704c6a90b79381e2c187329c0701bc12a4dff815609b26fdc233052d37de18683a49be70c4c14b4def8dae16f26f1c63d1bc537ae3db86c294bf18dc52f429b87320a6a6f1c0bb0505197e32f86630b79377e1e181f28ccb15fc24746618cc219942de4ddb87a653aa3bac7fb2abd03f607e87748ec715ec3b140678bfa019a051c445014523a622588e884e30ebc1384a1d8ade28726ebc5e108452ba61eb95548dd715b437548e5859a4cca01cc03911c917361f18ae8805b00b42e64925878624926e9c03b2a51374628c94fa9b9f0184a0f49178aee245a434c3d310d1373601e954c9b93181c6e4431b80d20c6a029c07b00a518be2e9862e9b8f115ca154d79838253023bbc06d0eed208e1db882299b30f148594a91875a4b324d8d2db26a9246e91286ef0dee1bd49114919884e534c149491787b21c92434c573251920ee2be83e30e6d20de30684eb285d20ae1e295268ff7034c43347ad8782077c06992cf0a7607da3b1c48f0a7216323a8c2cf26d11cd63a185928dd713fc96a45c38782507418f459d875a50322a7c48f279a01dc244454587ca19a439a442f808e07aca1d883e851b177c146823c80cf019ca089530810f07840f1808684bb176ca1a40a380d2028a11dc07b09ce08ea124d4c9049105161018d488057001c2a78545005616743fd814504ba170c6f3425d8ff61d420a2c59d00561fec6e687631bd6376c0a280071bde1a3422d825d1bce018c2f794d3085e41ac6f1425d8ec600ac2ce8def1bb61a343fd8dcd021a05140ef81e3081609743758dd7054252843d687c101be09bc16e425d9bd637bc22d8ddb0d1a0514006804b008e378c6e79069106e12ec6eb8d79229e17b42f58dff1bee19ac1a0825c8b8b171422a88688ff700ac2ce883b00ee379c3b18deb00e6374403a8dd70bfa01546ed800708864e3ca91882b1bee1fec6ff87b10c0e0c6c14f8dc91c0520ee3b1802b0b3a37ac0a285450a7a163c2c3883b1bc6243e227822c907707840f18409009623c4013459d8b3a20ec41ec06b121d20ee0038763045a20ec03890f4907720f42a7839f03c215141ca853d03c60024a69858f1076102c37580270576123c48b8ee31e4a38fc76285870542246248bc395073e0aec228844f1eaa3bac7218ecd0d220a8448c84a1123520ee41d8f41089e3c8241dc43b08863c922cec83d0b3a025a3b1c763122e20f40388097122e1d8c038883d0012001ca69883b285e139c4d8854f0a8a048c24790b726ad26c6004883d012e048c4cb8e3f03f239f24cbc4510459245e116802b028a001ca69876310723c4c6f748379bbe05141c6839b008e01246e7831d2a92374a3b1c02b000e1d8c41b814529a64b4c11648378ec6001c41b800929a600e411647638ec600ac6f780070a9e15149be800929a62394116483d801a00fc00447638c46001c3488e5a8b87123c301917c820b0074948402b820a00ac72d4599840a2972015c007216e00aa193c5d12a69096e12d8997029626c212dc151029a2642082c02b1072001a015c07f000e00ac11694d31e2608b4015800729a6114c7944087844a012401340318d1a1382015c009122e336403a81051b8e00ac7088ec92a8a3b62015c00919b201d408289171b8e0c9c039805504b617c40438031005600b470a8e211c1637ec7188e09135a4e842e18e19287e38ca043c5f10012015412d80870ec64aeca7a859905464e1c77345998be2096c9c38f4c864f002402a825b1dde38a47688f6b00561662082c00919b201d448b825b107a04147a28e291da200aca1b410599b220f40048055001a096c19387af0ed6021c045802b005a065c0828e08864f33646f9883d000e18a412d83270bde4e1c01885dd0c890c9e48b8cd91be620f45488007001201cc03a8ec91d020c9c7a786071b923d42548c00900e601d402a829f01da381c7a28ec9152253d2703c00900aa096c7038e291da200ac2fe953c9c0f002402a825b152253d48b58ebe9523002402a825b0f5e1dac043808b00562a426fdce291c16384471a844d105537ce0038693122e3d446f9802b1c5211341164df384b6002448b8cd900ea001c3498f511be6111ca1b8ed09be717bc226825b270d3726314872b0d2619da6e3c44708be3d1266cd0f5122f002412d807f122e371c7774917801201dc03e825b00fe336448b8dc788be01dc09489cc99b30e540048077073e01f415d825b00fe4ef24a4c04912912e0e2e99438963f01ec2784a91833a382a538c18703ad25262ef828f0479243e09180089203112411648e59d0e3d1243dd3b510f520e62e9883890f74d744c8483780d643d22cec54f0a8a4d6a0bbc43d045903ee2f19066804b0e7c1c681df03c6036406e80490529001e2a7854501f6122c01280071c5a1674025840903c2078c0388e6f004d009607d8025000e38b41cf838d052a04b40bb46eb83c2078c113807d004d167601280fb000e38b42ce812d073e0e340ef81e3007e0a5406f459d9e5a03ec72580251d62001c7168177266e09bc01f8df3020e114c02b84318ba200f40bed39326bd03ee77980251d62001c716839f03c20e340f1829501f605dc07c81231be6)) (q (ReplayFast.packedGroup 6 0x3a2e16982cd177539a687a8e689c670b1c4e14ae9981e301c7198c088fcb2a3c56e830715a51f1600c800d02d90ec62ba817b03f90e161e687e52ac905965f48ae907be4c3c57483df29ca0e1461d8ae92622160c99d865107be059439b43358f8a0c220b2c6c517922f641658b2717f62f245ec8c3d05ca0f3c130833502c90e1657483df261e2ba41ef94e515d24c442c1933b0cda19c41ef87370dae30ec47a88f1164e2f245ec83d50b7a0ec41658261070a0dbc7458c3ca9cb0ef41fd4ea3817e0a0a574cbe9187e53941df948b15d253ac4ea4ae9987653941df92a717922f642bb83af15d221ac42d8ea3187953ae06981ef261e0e4c1498d1f8532013468f54e597d230fc59394e517f64d5c61e54e5a4664bd61b7809ca4672c9c1c2c1ff15010cd61d8870d0ace18e43e9958b10b20c0497a4165859609841d883cf05ca1c341c281650f9a07e419a4e8b8e1a1ad42b388210c7248cc43082830f6e09d474552338d6a18e491c85db2465537657492ef14bd532e9778ae8a9934bbc38e54c1841a302aa1fc3a506720aea581c64f1a1247fa564cb03159150ee2f186bc9a1350eca1f8d08a8771ad4a1d5067a952419a581c17316050d2606a815d03dd04ee1a4813aa953007c00c80f69c13220c7048550827704eca50c6ab05e552760b881fca3670ec42b091b2a9330954701807903a54d9e3668bfa86670ccc9b35435a86a0c1aa46c20d04022dea965d2cb26d1522e61d849f18492d361008b4ca74305ec9d05489830a01ac0ed547d8722453a3edc4770e3d09d61d7827506020bdc3ed54478c72511a548c639152151de4f98c80a8db012c9e5433387660cca9b8c60d26e151a62a48140a8b312bc20984bea8ab0f441ec8d38a8a309841d78754a893158c40754478d6a1c6297ac3b30e3d4bae97a862927dd38e671c8da1191218ec6df4e39a5d618dc71c52eba5d6321aa21c6d10a061c1a918c3cf246150fe35b8daea8771acc68054398b0616f46f786710e7550de35684b305e550d6977953e85f750d417d8cdea86b0d8c1ae8d16a85714d4a6e541f87c24bc225ac4b50d5d507625a81409f33046408f8f98a823007c00880d886670b9419954098766297a9ffc03f01b14fbe2d08676a7a70bb41a943338e1e1b341994dbb8aea36ea9e0c86b2ac94ef635286e49d7f0f8c75f483f8c0616f217dc35f19a5035e02380d7107d09fe17d827ea74f46f457091baa7430f4c36993c110d11f6e3ed88650e314e4e2ef9392a73f0a549cbc0490bb208fa9c9c043047d4e4696e938fa5de55929b1c5d9052d28be0a88a2ea6bb19ac34e535b8ace0544aa053578ace4d4ea25953ea6a30144a8c53458baa1af29a1c3dd07ed024e008801901254cfe14c8295009253f299bc049008e0c72699d3371a6634e299bc6cd0da236ea999c5c70461059e0068166a65f005c00680daa6470f0c97b52fda522010c18e52f782be453c43352eb8c7a367a96ac5d90baa0c8a764c57f1d912d1e5a382bea5a716cc2d586e890a718e414147cf8f9e214a966c60f0dd14a36740928ca5574f8438c5157a376455c13e9032a5230c7487a823c850b4f84142466f8cde19cc2de528d857e4b6412780269c331c4c70c5237808e01241914f6b9ed60b027a2c5830a9e14e42358e2c820304040838f44a44b1a9431286baa3172b642868d58a2fb206426b516b896615428b4c32121ea4d128a7d0f525560c728a1c859281943d618e85e3064142fe29884be85070edc14193e10e3d42ce6f18d48a0f3158c31b871ea0eb0edca06506b8abe1c5a834c04102cd419e039818c86670f3c95987cb06661f4a7bbc3df1eed40961ef873f158137362398dcc9bc70edc41193e11bc5408630686e489b31b44257850302f613627cdc60f0dc93dfe1ef873f07ed3dde39f83829e7b17fc79e4f73a79a00349d94f6b8ce6508c15d4e4b9c96302a705ce0b18153d9e214842700960a4a771c3c104663b8a7acc60b0ced3d560af81d28c63559c31885bc9a671b2c6994f5185ce0d3a7a7c3c102c603540f74f4d81263c9402081ee9e934ddc38b4f459f36044c81041019f3604047c84f4180da063230ed3530c3a3cf6300873a9e634d0c9e682989e5b15fc2444f2987320a4a792c03f01293c8635d83249e2701aca784f0f8c021b92758c6511d613c1625b85509de70f5cab2430f861e0e92775d2272272068c8044ee78c0e138c3724ee3807e0a4a76cc2c10576182c76ac06f28453b46333869e9d9b15fc1f186df1d693b26a7084f29d8b0eb438d4ebf8dbe1cea75ac6670e750cce19987229d631b1439d43838cce0e0a756c5830cce153a753c22b1c693a8e61d8a5f184924961c889249d2f1c5413383a49d1718e413082809d0f527424747398092036a1c1c5830e710cce1c182a706653a0607a94a8866f0aac1c183369cfb1acc28b91429ceb4f3400693ca9cdf1aec18f4e6d80f20962734c6bb0641396e0ad8163004d395e1af8bfa9c970d9c5404b0382f62c0a723c39907160c7a721c159004d124e206849295932b240ba8d329c7f0bac3574e3b863e0c84026823c9c7318e463c4e378ac6159c5ca463188d218c271ac2e9004d38ce36895729bdf1b746f74e31857a38941604e2d83e638840fa426ba5c609ac1d24e2980925152712c0752845388602380da9c3b) (q (ReplayFast.packedGroup 6 0x3406f4f5582b24e124e2c58501561d241dd86d7025e0dc41fa8391266e27140af87fb252127161dd86d7025e0dc41fa8391266e04b407780a501be1f944e2828f0c863d5418e86bb0b72390a4e2c9c50d3654d43104e33918e1acc46949c58fca16b42d78e431cd11b5ea9280ab0b0a1d248cb815f1c6619acaa086d701560dc49648f7d03a6535c273820f0ae227244e889d3138a206426c4fa1823a042c7d0557fa9661232ab9c10d020155b62a1854d091d55a634a848caabf15fc2794f8f823e04647c75541aa4a55040ee815f232d555603d942eaa8b18442de532fa65e07d2332c665285d264e4e5836713255506aa09544aa9b3f7421f8fde8c63481c220921480a3014421242678b7a099c31854f3a7963faca799002a0cf1684a174c4d859231ba166c2cd05a631327aac391070e0c7a73ac01f0022036a36bce751c6619ac34a86932a8a1214aa0821f1efa3d54833851b0dad55061b89524aa470894aa04e759c6619ac05595451efa39d478295229f23150c2a684889ee70eec9d64f5587820dc4a6f95171e623dcc0398f548daf161429586d702423e42aa4ce5b03e555162c280ab0e914f2e9e59249088249aaaa0c229052953ce21f8ff6a797113422c923c938b27144ed8ef313a528de51f8495146d48de91b93caa70b12cca794e338b0a549405587491c66465e10793849407280c8a987e89c670dc4964815f1c66165a10bc20f042d43e635d8e3a8daf46dc88591970dae43e48e9553da0ee1a6aa03c5db280e1932a9ac5d50bb20c7a10bc9ab042e264a0b1c163084954a6a948ad50a12353aa94c51109fe2b5aa93c6d1226d0a6e4f689fd058e28a2028c05105352dae3668b6a9f273e4c08c8fceaa47273c4e189d113b62764a9189c8aa4b083c7c8c20b1325058e1e18163009607ba782c11d022e04847c842e985d23c1273cc5a51cf13c161ce82eb1e09548e31e8a1caa334cdc06f55118b5216dc326465b8bbe196aa79c2e929e51dfe2d0877ea9f7003c00680f6a9eb0f041904e1187823842055c0ab0e7e530e10894c2a83b05fca0e455b8ab2156c2aa8ba2a9e30e1c39d4e43808e390aa75c211040a2dd2a16c3c1285916661088598a987081458e459984161662a4ec0411c860262a41c2e90649505e0208324a1ef072c0e290f6a58f28843598a26a55f01c46fbc043012d0c461888df6a0e71c441739072a51b38549844fd594ea0d7c53b451b8a36146453c429b8782012c027829a9e430e641c583249d5b50bc2d684b69d170ba474544eb89d6120a745c159028139be21383249b07176428f4ae9841e08446c1446995d211a2055c73f0cce160c055848f0a724b24108820b14ed35c62518d709c6b4b8c71a83a49c6707740e984e70a4511a65e9846917812ba67458e32912b16b4a6147e5844a168e1158894892714e475640ab8e7e02ac36e8f4f0786199c2c180d301de03ac3d081ef02b6396c9d88225052502ae055873f0cce160c2d18391078e1f9424948958b7616a473747e58f4203ac07783c30fca057c43392c7019e14dc97b835b112a009c0a081710302038c108857103fa1e4c3ad8ae917e1225611285bb0b523c823f2c7a101d603bc1e187e51cb608942dd85a90d760de418f47e58f4203ac07780e30786377c0f78537019e08442b8820b112a1f94013885902821e3ca4e4f458c7a0a0a249c5a307ca124a6f7d03704fa45722d1c3c303be199c2c1871125c61cec2d183c301de03ac3d08e5b1bbe07bc29b8539019e1224013948f282d1ce628c822c8d4b50bc24445a38cce160c39d83c30e22077c971849301ea03cc35285b90b451b76108820f13951a962c186670e7e02ac1e1871103be4b8c39d849301ea03cc35246d7a3be3f5422691d28d4b0f0c71685390f42122472d860d291e07bc37480db007e13940ea826a8b470bac3528e5b064a1ce40f744938e7e0f0c3338f4510ce09aa234c2c9139508de2ac85570aaa364a055c0ab255e160c333849307c61ceca7a82370dba1b5c1e1871103be4b8c17383a50e7e168c0ad928d08d237bc13644698156160c3338469091d168e95785830cce124c1f1873b29ea1b7436b83c30e22077c97182e7074a4cec1a082bf0b463a5c6f7d5671bde08d414b80d304d54abe23594828b4709b42d194ea8157077c1e1871107c60b9c1d280ab0cce160c39d94f5046e4b8c39f94f102b653ec957826b29fb034c09754fb8cce160c03587a1004d53c60ef83c30e220f8c17383a50156199c2c1873b29ea1b5c971933b29e20d0ca7d826b8b0a4eec105826aa9f7199c2c180d301de1e840fb80270a6e0502a7ac2e70786057c1b6933aa55f08dc333858307c61cec36b83c30e22077c97182e7074a1cfca78815b255e03c494685852776082c43a52af8cce160c1f1873b0dae077c1e1871105ce0e94971823729e2056c055826d0b6a009c03b92aea9e30b9c1e1933b068653ac2d385a31bfe4a340a085371bbd53ae11e8f20846f058c11b94830a72377aa41c6670b06123a11bc0150cce160c1f1873b0dba1b5c1e1871103be4b8c11b95670466035414b42378786058c11b93f703dd09ae108899a846f0f0c333858307c61cec17381630dae005436e81df0e2253ac1358237064a52b42ea9482a9d7003400780f7019e04ba99dc3210d4a39a2719ce331389) (ReplayFast.packedGroup 6 0x10ec92453858b5e4e12230d3cb0896118422b923eaba710f42248fecaba311547fc55cf88de20723d0c57b0f4157362c585891105572e1dd83faab93199c24455c78e2215f444155c5897a1082a66d1e509aa442a19dc33b299918fe314862d0581166e6e7859b0c7d091e19682a3048d570e0a68149164556e65f38b19029629caad6c06f1085022602c808882fb0174017817cab4f171c30c4089805e068c044559b877e4a9aa9bc3b70c72156438e408588ea02122fcc69b052e31ca2e7c5cf04ee17e4a9b54c38b96566aa55d12903f2427a3f5d4c30fd54fbe31493ef0c8950ee61d86171831107e01e841ea7771834416537d9e3e1c047ba53719eb61c0478a4cbd854632f29b0c5430a76569a9a8d5a31ee94ae602d95b8916b17c408f868d1169453e2a6854326f943d603894d901324fec0e883529e870fb46024ecb8d36309a741c63307420e3c14c8e1f08ee09ec63d424980b60922701c54d2571018e03194aa9bd31aec79b4c9d8d2a3e42609c47318252d967b58e0295d31c4c388860f06821b92049c09302d5280e26a832f17f1268e1a893608bc73dd43778f8a815f02bc116431585462f52057c0af084e0c54223843b1bc90c560578427062a37a42298f2289f356b46f4843f1bc909ae13593bb1346082451140af815e01ac2a183150a9a122a057c043062a026405784090b4e16bc11f838f073a2ba4ad485e327ea0e8e7a3843b1e5502be0218099071e0e740578c9d26e24d42057c043012e0e8c00f8099062a0e3c1ce822515d2521c0e880af2aa6453c11c40af8086026418a854d0742025c1d18ae903a2521c9fd838f072e02bc07483f509f2280c7a88b6508763b2c7858ee91d06398e19583ed17e12d961c7839707ea14ec0f98e1f1d8e3b947318f071cfe079c1f6832b16c90e8e021839d0a92089401383a3193b0c542138ae995d2113c21d8f4295d33c8c2218f2689f30e841c78239047e177c14c43a3a7f6521c0a0431587460c5464e90f5008601c404c84f91f120744a6c8ae889f30c5427c8c9ca6e350042f150f5ab8613e47954315862a570c1d184271e550c561d18461084e1c4c3888f27062a50ec79d43158dee1bbc78383151e6d32761d184271bc9106e34180610835178ea4381d106410e8e22883a2849b088c35183310b3e1ec412643a3ab86114c6f880430746177c2f18f6f1ed201c404c838f072e0e7422784731eae4feca4381d129b23a241a98e6b21ea3c447b8832f0606333a1d1d5c308a637c403880430132102c38a854d0e260e8c2a183970a760e74112954526e216f47b88609089e3d5c9fd81d11d120d4c788832f1939570e11285d9107d56be38987110c1a56baa26d467289a52caad8d5b11e361bec78655458e2a1c4c2059544ab831c4c388860f0dc556fe38987112875408638987112041525e22d8deca877183427286e2862b1c4c18a48b58c32525c45a4315862a50eaadec6091e8d56ee33f841aab7319fc08f841aab6f1c4c38886e30dca132419494e8ab6b1b2c7c654e9a9d21ea2ad9c4e90dc520fe38a8713081620faad8c7010dfa3d7aad7c4e50dd956b622684591e45110679f84411c0956ae1c783970e2256861fa87469e1f1c4c3888f0e9f13116c2288f269e3b3c342248f0a8bcb179478e86fd1f11179637b95a089f3179427c4ae99e76299e37b8f06937b2ba4a468a23040626f22ccc59914ce08240ff8b7aab473c7c37b8f8c9ec3568c7b055a9888a11447914f619ec23c3264ecef11da60e841cb82bd1eda0a8c7788f11071e0e5c1fa83ed1939569e2c793c8ab4b139c0e38190ab471c0437a8f1cab431bbc78d4f618dee3d82acfcf471e5611046f8559d80d20922acdc27926bd530603082a1049140b613c902c9d3f4d7c526ce9f05c128eea608a4d0c7a28eaa60c63b0c7228f2a32c3bf03dd09262f88248a1bb1b74a6089d4836701b40209464835f06bc80481b31f6506be0dd81af21b94e96a53848c908f01ac04a47a98bfa4e9201bc479006e1ea442355998942125c61255939fc206847da5591990618f46c847c58f8a53b2ac7caf3153202fc534558d8fda1082ac4c06f04b1059e00c8166ab0b18ec5e649b187520b5431c89b0aabb0dc497394e7813a0f7c3a25337909e3b128b3c363070938de1ec9564966b27cc35c8b349c5301d499341fd87b207f2332c665091913662ba84d891d300bc47443b187a20ec225ac5591c6d0e7e17884b4871b0e7c0158633071a0a62439c5732ab90f4e1e988729b0f0f146c34d1d8876459a4a4c17129cd1b5e1e68d1c890f561424386d7025a252434a84850b0a058c295822d0a3253ca4a4c12f29fa0324067812d01de252434d8e29266e16a4a88c5b10c414cde99b85350b2e1e8430193f52b114cde1e18ddf2a924cdc9c2c5a70c4125264a49511280e4e14ac4c3c31cb63a9c1925585890e43e2aa0c4e72aa94e162d385b50c994cde2d785b11cb545a67f58451200543e6102820b14a5390e18f82b3063927161db871a890f02ac2c2848706e21d223f2c38706a5121e9c289c5090e120436b80eb01de1a4c2c287e51c861feca614e438782548c3fd92e72a2e0e441ca83970ad6220c72191688fcb4e1436b80eb01de02ac2c2874907764b9c0978391266e453c0ac87e5004e16e42d390f8a70b04b436b5291802e)))) (q (q (ReplayFast.packedGroup 6 0x23676e85fd01063e3478f80af1d7a019c702802f0e261c443b588e91eca02347c586530f3e4aec18d95311d2a01cc2748e530dda0aa43038f86811b1c4491240839dba015478f80af1d7a019c702802f065a02343d593210ca63e2c041807b1ea6241ca0d40839e3e02bc75e80671c0a00bc76e8055011a1eac99086531f161ebc3b58e950112068c0418907083a3d4a483d2bf0881107603b81071ca5019e78f83a1072e0e74781806700d601bc0368e5305763b7474a834f05421072033cf1f00ce241c057838f073a21747c5831f26f62fb2486c713072e1c441ce8351069e1804ad9485d8e262172483c0af1d7a1c4c17a8301268a3e2a42ec5d50d7518665ef835f17c1019e78f8067089302bc75e82f506020fde3278f8a80cf3dd4033935129b23d4c2f780af1d7a171c78183f728023cfc01e843f04624c84418861910ba19e412e8f8287ef3dd478f86fd1f15019e78f8f65121a019c76e822707ee551422485d322a64d743114449a6fa3d921fbcf651ea608b400a82270e2a1c4c224843d1eea3cfc30285d70b79019e7b28f1f07ee3a544838f530886019a483c397073a090c1a790211d2a090c7b28f1f0a8615247c684f5099e25221fbcf651e3e0fdca47890c87ef3c7c7818f6504860e3c1cb83f707423d4c48e89071f0e0af4151844307da328a48ecf651e3e243637c8f8c920f181c22195b691ff010403681bf012923ee2d086e291eb0e5c1ce86c5134523ae1dc80bf2af9236e1cc838b0639192613b86489147228c9a682031679235e388874691a7005406794b8918f42e47d281991f69230e45c8a7706c629ca45cc36506ce2f82288d5c32b71142653b820314a513fe27f85058a0a30bc2848c2c8a0b14442828c3689ff29f454084ff14fd22cea94918a810f00540438008915f00449f448ad915a11dc2399042915b415423a924a828b53ac0a28b94914708141088b328daf1b2c36b48918d66157c439488d8afa1cca441c53b0a86164a43ac3b903d110361ed840c8f430dac85545b987ba4bc2291c0d3052510361b587e888171acc4e2440981e20afa00ec3bf22e1005600e840d002a102c244857f0a4608b207bc0af1d563a9425c8eb880730e84acf4021888a117c7f4401d8f42005601c85b911ea00542b4947b0b7223d400a95c70042251c2b481df0812220c05783a1071e03dc01c8651003a1a4c14a890712622b942d3d2ef060d008610480210b7223d400a95c70ca222bc572886b10b6169caee88748b4f03dc01080150b7223d46668891060e228a204c5b90af623d207bc021128608244564021804200542dc88f516ce533429095c709fa24b44af8953123a255c36585730dad008600e80150b7223d42b481df299a00e420584090d2a57341c784f9039a07ca00ec5b911ea560400ac0390b7223d44468743003a102401085a7055a234c07b801502464e142dacb8b0459005600e8021007216e447a8743055a234c07b809d299a00543bc812e8b4f16e447a8039111a1d0c46185a70b6a1934459488d8072199c46388b90b7223d4a668947111a148449c89352ab2250a469c40b081a4e6a463c8d30ca2231c42c92b304062b9446b48c78406231a469c6670071233e23a90589167005401080df11d622cc64f88da918723ac47d863d11b522a61b794de8b7316e4453c495045916e645386510b7257cc5728205041621ac46188a310b60efc4b7896313e6247c1b892e702be57a2453c0392b9223fa445c53509f522161de941929c9187e20992668c3708fc14a45afa9922b9201cc885299a33a44c595c70e22169c2dc80392b9a16bc30d861f1186234c31b86bb1c664aa230fd5c7111a169c00a85b9004207fc45688a3114e18dc67686b301be224405f86bb20b9186e46781ff115116be01c87112b9a262c2be95c70b7208b42d783df0e6e222c1de890d0c3d16be2d784971186080c49845af919e080c49f40398b5e169c20584090c3600e4116498b8b6a169c322496b894208b248ac91512d64a8c379922c92d71bbc37e923a922b48e495686f725412436486898b122a18ec4b7488b8a421e6ca0948858b5e16d433b840b081a33a42bd848b01e208b4442896b0932222a442d5f7092e2212afbc499094a25aaacfc0af052933a611688f5094212544b54b8b99d22e2a27cc4f92b3d226625c8898abeb0efc1fa55f3842224c230fc5af0b4e102c204926124f210fc30f929ca79702ac1c145238a464f2a463c8d30b3a231aae4c40b081a160cae455f181a604aa318c5610d6e4b5a22cc4590c623f8aaf7c16b03dd37ce6f99516abdb09dc0f45563a6e6558aaa6c33124351166aa6844d08b2480aaf5c6b32a854bb636592ed122d57a61c88e68abcf0dc404e5543875a550a96dc3b325b627caaf2c2e706d6578e1ed834eabc310ec79f4899897643a2446c88d113207fc45c488d8412080c44655dd841a2262ae3c1df0ad2571a489d2ef0b392436486896b0c7a244a486c6370c722432a66d3cb0459474ea6691d2abb715e42795035a3ae456c13e9034a7030f749c053cba79657749c295daabbf0fb48e155dd889e4f2aaedc40b0812110c22d923eabb3199c37253cb8b5e169c20593cb2bb2188493555d988164f2c204845124794f2e2d785a70c424f2aaebc3bd28e54f2e20493caabab09dc82a53cb888a) (ReplayFast.packedGroup 6 0x3b5a046c0151ed202bc38a87130bce3dec04685e90be216f41138ed6811b02bc75985d1007a53bc41893072642107c35b8230806f005400980af0e2a0e84389838f006e089c3028ae90b7a188c5c193f50b7e175c34a8295011a38a407b822d00ea02bc0aa8ea51e5e09e40fb93f7023211dc70f41f78a9a150c6f2811f2aea270a0aac453089e07dc7ad81551be907de03a80af0a9a150c23981191baa09e4aba812113c90466057838f0a76210c9fb81f7023209e40d1c27b1c1d0466057839d071e0c9459b8c7718fa4dfc62940f7815e3a7477b8ef51dca3bec77f8221007a189c23984010be61a8c40f87ed1b9a57142298e5d2b5a3772046c0130c461a54ab640378026068ca0a8603044651045c193f5006e3bb477a8ee51df611cc22784b91ad100de1d08397057a180c31085bf015e0e3c14a86230cf21534a2080f700e219949fb8119006e3de40468f3308e62f1201bc24d1dae3b1c709844f006d09361518bd50a262f5a08cc0af1eba3aac7678f5f1c4e0a8c08c85ce81ef0e841cb82bd015e0e3c14a8253049a03dc22784531bd903de5e180f704f20c5476b40f7815e3a6407b82a3195d093605783a1071e0a546fc8f5d011a11745e14223ab7e0e741cb93ed06b2180c05783a1071e51045c193f50c4238c414a85bf0446022475b8e991d663aec73b8ea51d720a8c2fb862700ca10041264089873a0e5c1ac871101123b6c76b8ec704f211cc63f86cd18c5022618d808900ca0cc40008f85024209e4add40899d220224746431b97a22efc151808c84470e741cb8359015e3b0477a8e9d1dee3bfc7728e7b1df6088c2fb862708e600f420083310d4634b440f86b32b19094e0578ec71e5e37947528f3304f24ae20d1c013020b3274311408d815e3adc13c8f7881130a8c13c8bba80cf17f40348432802702340098f5300ce068c0448f7500263d4c04695e10bae150c38885490a3e3e340828e9509f6135461c4067811a02247ba80131ea6019c300825280cf02340098f530a86152403384f109f65784082d4c7088e3812033c0131ea602247ba808d020a3e340338397073a1b345fc83590c0a094ea1995e080cf02340098f5300ce068e2218f6480cf5294033410581123dd40098f5300ce13240828f8d099613547b294a51d29041638987110c021b8a046c711020a13240468edd2b8256d460f408d802a02247ba81a31f0e17fc08284c900263d4c0578ebd0e2a1c4c38888e7183a307c9fa85bd1f1616fc2eb8f3f011a1eaca2e83290da61bb47c641a3802619447c8410580263e4400a8c1701123dd40098f5300ce02bc75e87150e26150c2a485ff11ce30749fa85bd1f1616fc2eb8f3f011a1fcc3d48edd284a2ba427d408d807a4c1c990841f0d7208c2044c0131ea61114033808915d23b740578ebd0b8e004c7a995b70c0e3e1c4d68f028113004c7a985430a923e340448e05089a023474a84fb09aa305a046c0131ea60224702844d015e3af40178f8d0bde171c30a840304421c440468edd0bc6068c194810528ba53a47c187ab0f621b2c36393210b3e362c31a88248347004c7a9844d015e3af401785ef0b8e1c440d1831b0da2094c360936526bd0c6ea7486cb1a49094e13786150bc611340578ebd005e17bc2e3840304421b4436486c10fe61fe49908829106a08c431a95a705ea3e0c33c8ae083471c446c586cd1a4504163899348811b004c7a980670e220cfc2268c1f0d9a2fca044cf8d045a004c7a98615087e023479f4083888a08b2009c0150e2a1c4c04480831eea180c2eb85bd002610a2041c08901063e3430a822d08be3814046d4010bc502261168f3f011211447ba40899e7e02242298e048113180c79f80891eca02bc75e838f073a01c4a4393f51ce60c947848f8a8113022479f844f002a020c7c686f51eea180c38a8713011a239c2de408d8baa1bc47c5408981063e34a2086f51ee9020e11680831eea56fc7b2860d01121c543898071020a38142eb84571e7d0226adf8f6501121174702408980ce020c7ba95bf1eca18340578ebd071e0e74a2093f510863cfc7c58e73064a22647474083ab7e3d9403cc45b0459019e0338f1f00f23c3c7c686f310ba3e2a03ccf1f0e223dd437e95a3244a3e2a033c08301123d4ca5980671eea4df4ad184e51ec9019e041822701123d4caa2861100f23c7c0578ebd00ce38140178397073a17542eb8f8b1e7e194c3d287ed1b8e3d94994954106a5022600a8083044e1c5438980891eea181404685bc81133c7c0578ebd00ce3814017844d0b8e068c74a80890eca4c8422482308347020c1a695a281070ca478f80af1d7a019c702802f072e1c441ce8edd06a20d3ca478f5328ba1eac3d793210ed6194c4748f8b1eca11242748231230e171c7ba40799e3e02bc75e80671c0a00bc1cb8711073a020c194807903463b741a7818b00f63d4ca2e87ab2642194c7c5918708924ccc7ba41a3810602bc75e80671c0a00bc38a871300ea01f4129824f1ca63d4c082808d1eea11342f78bd501ca4e1a046cf1f015e3af4033838f073a17542eb95351f1611041808be280f30e5c1ce835100f20d4a041cf1f0a861524041807d00f23d4c74a808d1f1a13ec501408d8e261c447cd408381063e3404690211ea5023676e8f1f0a9a150c21685fd011a1ebca9893591d29)) (q (ReplayFast.packedGroup 6 0xfd446b854d0d2a150c24480af07420e3c00988d70d2e0a5434a87110e92153430180712a0e148433293f701162a2c1048c4e80670e5c1c783f5015e0e8438985430a920bd49a281a3043a094ca4294cf039a235c48686950d2e3c3c15e829505b60c0c038806b09f602240194303a90e068a16dc041279d094e1cb838f07ea4d8210ec0af1dc23a741808efa834702bc0d18ea11d720c0c72c41a39ce20c041828e5e811702bc0458e9d1c2e09f477a40558c0a3b5201dc02900763cac02a822c807702bc788838f073a068c721803a834702bc757830105fe3dbc1598e6a80ab0154208805680ab01540578eaf1e223bc41c78397073a094c10e830105fe3dbc73581b305663a2479581a307ea3b4c1a78e6284a701c40578f111de20e3c1cb839d063e0c7402081b3056602647448f2b25ce068c7698f511cc5087638983970e220e7401d8f2b034608747698f11072e0e747b8824d86a21d9a0d1c397073a52cc2278f5709ce513202ac0af1d5e3c441c7839d1be2093418f8f6f06022f8c0d1803b9de202bc7578055177a09e413b803a849b37c47888ef105b6047c12989cd062a3b4c12688f51ee10c56473854d0a86551432e85db2aea3da43458c1a85b73c44778838f072e0b6c1fa94f685b7028c27c425388a6028c795424d8e260e5c388839d043b523c306834f0dc9068e2298f2a82fb172c74f403b9c56534c7b4403780de0e841cb8b64805308b401b80291de200a401b803b08b63bb2046c45f08a2379201dc03b08a256fc7728eff011a028e38994b0811b1bbc77d405d88be525a02bd5a9074500ee77884451dd100a601d9509005100c622d8ece805300ec02a8037002602bc02b8031011a028c8c48eaf1d663754754811f00ba1704014906e8147028c9c18bc281473da46f88f47023e172c223817c811b015438a85dd0c8e1a4c7c8403180aa02bc38a80310bba534c32386790d2602346ea8ea91c1e0b6c75b408d84ee38ac6e58e23023e1382018c0af00b2047c0468eb31ed200c47a5408d80b2022c02580af04f21a2c7578ea900ba41ba02bc03b006e015a02cc0af1baa09e46fa4057868a015c02a808b00b23da46f88e2b0d1611dc08f8c7b13ca1dbc34d405980ae022c02a80af00b237d46e5847717890166346845f023e0162045c0af0116068c759408b84f209dc71740598bf21dbc4f1405780aa1c542ee864c80ab02bc1d0838f0526534c01c403b802a00dc05787130076022c7578f2b0ba2023413780a31be2114c08f843102fa015402b805900b63d1c7248e891da6121419f82270c224c6c7b6956701e21a1451940a387420e3c057829304de3abc2e8803d04a63b4c9af879f0f4a4aec3f6821d1e8e028c0e881cb1eae39ac2278dd2843b10ec1a540a3807e01c404a81231c9208b46e7844f0bf63d5cadf8f70811b00dc0458f2b015e3abc01d8013071e14ec388822d08a6113c6f88f5703a20234051956d1e26048c71581f504ee11d459b81ff1525028e34992ea811b0e841cb947905824b7c349808d015e0e841c78efc811b02341d08543072e0e742a4803f049a028c70182bb0c2252cca689305284643d427a40a3802a00fc1ce85490246029487b8094811b01c48a7408b802600ec4cb868d015e3a942e3808b04de09dc70f808d1d8e028c6f2845f03ef00bc45a40a39d8e02bc75285c7071e14ec01f80a3298239040358123012a4f6c0e581f2814700fc76395a900e2025c07c81231c8254ac1f488d70d2655b2046c0af1d4a022c13b8e1f1e2e379401f806f013207447c4822c811702bc752868d011a379422f811f005e20943d187a50f82200c3b582e101160874255408d87420e3c057808d05263a942e3868d007e07dc79982531d8e028c7918071012e03e4091841b1c81094e00a803f073a152411395ad00de4c34a9681412aa507de00a83a1071e02bc149803f0a921a4c12681f70c164cacad6806f261a032c80f424d8e224fba111c06b279907de76380af1d4a171c1d08397053e0aec2428f232b525672046c68d011a37945e195a91f12074409081f70d262f2a0fbc07107420e5c0fb861104b255ec04d41f79e6602bc75283a1072e3b1c15e82a3083627743248e410246387a046c0af1d4a117c0178c73104a1a4c9908f33106217acad3403b806e02bc1d0838f052a00ec7528f2f04f22f0c04685a11e5602bc797868d07420e3c14a845f2b523e246f295411cfe07e4720848527ee1a6c741408d9e561c4c0fb808d1bd107de0578ea51e5e09e41d0838f052a2f0a046d5a91f1256fc3778f3a807700dc057808d0076179c0fb801504461a2405787150e2611cc2288d6f01ee252c34d8eb90b7a181c3778eba8447005405783a1071e0a5438a87131d5e09e4239868b18e231ec485843b0d3656f42de41f7802a02bc1d0838f052a1c5438985e90b7a07dc757827908e6242a0fbc45108e6252a01dc037011a02bc1d0838f052a07dc01d85ed0be211442398c7104f23aec5748e9883ef1ac405783a1071e0a5401b835b0e223abc13c84730d1631c463d8c7f089e1a6c3858651109605569598ae48077114401d4119807e026201dc6890b9203dc23980af25f200eca5a8e5881ef1a242e4803d04f21ffa046c0af1d663da4346803d0ba2114404680f729de20c4990945281ef17b42f8800115d2) (q (ReplayFast.packedGroup 6 0x223c3668173220a0a8415187288b7b223c3668173221d168e11281b9070e168c1e9459f83720f6c47043d383720f6c47081b907be23f42cf81b907ba237446c88df0aee0edc1e9459f83720f7c47e81b907ba23742cf892103720f6c1e388e10e1e0b94a2888d88b3f06e41ed83c7125221ac92f43d384c20f4a0dcc01303710fee2cf88b0845708ac13e827b22c108ae8178279207106e60dc822b07f60eec22b85a90b76089435e88d923fe09e48ca43fb87f608ae0dc8229045616f41d281df116223e446c82050c7223c43a188f68b7b0fcc1df88b111f2236431c88f727e6167e10288f0837300ac97183bb077e0e9c0dc83f30b3e0d6c73292f5116223e4470856705ca1ad438f885f0f9228bc476459f8776237a25cd16d237609dc81e41b9837202742db85a9044e08a42dd88df11f21af435a919d237a48bc3238693057a48d415188dc837302742db85b10b52089c2dd822b1162237c47c88d90eb2218c3af81b906ca0d74323888f11c21cfc25c945706a106e647c856711be16a42dd82250d6a1af48fa918f05fe57b20dac1b5035a06dc0dc8fa4836b06d47f081ab1f5506d60da81a9218915360da819d2229150e3ef936889f316dc2d483c509c31914a9144b9844e08acaf144a7894e111c22990c8894f3ea421d8fa688af237c35a88f888ab0e1c1a7444d8cd21cea080c1012ae63e3a224c0bb01722d02220c44124421bc491744418de61be49454433947627944f4863713d510c6a3385b8883f574c7f440d9802e003406c441d82f60d7436883d12585106e173836d06410e8e28984130aba131a1d0c3a922cd0da61639368869b1574209847a86971574aa3881c867f1b6c36a80328637098c06680f315650c562be874107be1cda182c6b506c64cda181c56915cd0c06052804700290bf631486090065091e2f9824685b71ba483986e2802b00541b442b3802a5522133c0151c21095600a826684a70054753424d802a38d2124c015293908c600a8e5a843b0054a1c41a3802a19ba082c0150cbd03de00a8e808147005470e408d802a20aa045c0152acd018e00a866080af0054aa9404d802a1dd201dc015276100ce00a85bc804f00540134031888a4e240314029809a546a009c029006600c4009822d015e0e3c1cb839d00ae022ca47954106a21684ad2808d26d60c7405181a308be00ea045c057072e0e741a795af0116028c07b84511e7503de22880a314cd022e02b8397073a0d3cad785e480b72fec10789c880af0e749c1861500ae500438983970e22531c1a785e50fce1b9201bc03f2a5d004e1168013005200cc01880370c2a016c02b804500de0e5c1ce809900de071c02e4037805200cc018805b2705004e01480330062016c01b9383005200c401b805b006600a40578711183e307400980312b5619e41c7839707ea4f24601808b14f20d9c7508f0b1bc2086c270408b879a148460a8c1701134e3c2ce4037802600a40188033045a185402d8057008a56ac01b82b71ca21a6a01bc05b072e0e3c1fa93c90c2a015c022806f072e0e7401b94c701320d4c29095c0810b157c59a405b8c220e741cb9541289900c601980290e2a00c4113805b1ec256c49dd808480bb454c1a9825480b7016c0188227006600a402e8f27010a5514044880110623bb4a4d8f5d090a3914346810d094e56c423985db1eb502260578eab007a171c9839321046202242ed808a80bb00c4019802900ba021638985430e2215249628f6080bb00cc01480af00ba1c04750405d8062016c019802900261c54388805d1e0e3b8407b8085020a19e43418f591e3104167708f07020a092478c821d0bea386a124cee11e0e02bc1d0838f0d263c5414a827908e631c2082c7150e223d6465a8f19054a17ac2fa8e3d2922386a042cee1071e0e5c29d87110d1a021470d821d0cd6041210ecf192ada17aca4840f79dc215342a18de10cba1a3408f8c1b2aea273202ec7010065016e01480330062016c35895b080b7089c02d8f0d1e3a3c6c22a95450bc23c1a02dc7011ebe3e2400a82270e2a1c4c2f085bd0c1e3d82018c033006201740198029015e00c43888013071e0e5c1ce8f612b6203dc02d95a083ef4bbc48b40f785660c749ec405b8cf202bc02d87011bda3bb47558ecf0b8e07da02dcf61015e3c347508ee11bc23b0c78385c7049217c402d85c501ee0a7c78c8dc926e100c60148033045a00c40d98397071e0fd410e825307da1c04776421d815e0e741c7831d043a2f82018c397071e0fd41ce834f049a00c4129c45b1e1900c6018832b08b63a12126c5430a762fc4108858f17f5087632781a2820b0fd49a3874a811741ec7ad40899e1a0c047af405980b20224629863718b5022631e863919f5016667e8c5d0c76343201dce011bc20e5c1ce824d1bb100ce01d8029002602bc1d08713071e00cc04493452b561a5c14a808b00b204140d19485043a094c2298f0706023cda129cc1d17861ad413c8f7a843b02bc7528eb308a6304a082c0af07420e3c14a8be3177a114c223810504f23a94a208ea8820b3cbca208f4a811708746ee8be308a6111c77294411dd101660578de11baa016417e8dfc81130e3c1ce95352a2220fc0824033807600a4057838f073a00cc42e831e806700ec0098029072e0e3c1fa9361002600a40198397071e) (ReplayFast.packedGroup 6 0x13f4280843912e225b418a84038e1a1b1420144398de6165427e849706061dac21c898e8ed7140418a8f770d8a262438684038aea100a379c50103d226044b284971eee25f2280c71f12820c0c0f4871f126e24ac28084398aea14ca181c71f060624ca201c407080610e2181c6f312f60c543628303118a1dbc4bc870d12a207a44b984070806142c2ba843886071bcc0f4897b0e822b8c29383028de707a44b986f312a11cd64ad86f387b21e7a2b0c6170e05084e3878407080610142b986cb294507a60f485610a42084c0f485610a4213f4379876b11551bce0ff81e8842707fc45241e9842623040f482130ac213f444f897112c215dc299896c8427084c0f485790de621dc3d885690e691bce0f4856109fa15e43798569105e35fc66685930162050c3a187ab12a2125c4bb47ab8802101c202855d0982203440587fd10be11ec3ed86370f551f6e4c4830712211bce0f4856109fa231445e84970de51cd639a8888842703e410987db129a1ec44ac47db893212944b442138ac207a429087db113a084c6b688bc8fb715840f48521093222841098d6d11811b0620084070d811bce4668f7711aa23442bb853283d31c7c49581e910fa126449741e98e3e158449989410abe13f420384010d6612fc405885f10221e342908897125e208c4828ccd116e052c1dc87db03d115862bc86c90e3e158437987df1256125c49747df8ac21bcc36a8971092e2572379c6f30b2a1ea63a1874113191bce38f893d2a722512337c5130ed515862b0870f0aee19bc435879107b215dc2bc93470a6e1c9457286c50ca213d46ba93e28ac31bcc2b088d08e3f08b438f87a912d91f0635b84c48f53258428986da8e3f089c38f89770f521f7a38fc71f0f8254e23cfc50b0f3d1e9635c93788e3f1fcc3d287ed12a2142c4b9851d114a15dca4a89790aa61c7a3f6c51304591ea628989588f4b1f043d28203278623123d2c7ed0db61fcc3d2897f292a15a43d447f392f61fcc289895c8f831f043fc84fd0fe625ea3fcc7f909fa080c46286db11a110e633784388ff313f411385ef0fbd1fce36d898e8f8313f43e085210fda082445247ed84121b6c45547c189fa1e943e086db12fd1f0627e87c08fcf1094211800d20cd1f7e4bb86db13111f063d289728f63125c24f88808f57125c4ad47a9840623423d2c3cd0f3f101c201879e8f431b2c8be95648f3f1b2cab2857322f91736173836d0b991dd63eb93c08edf159c2b0c56112f11dae2b38401080e501435993788ecf1d0ca7247658a662312394c81d22851c7e3868407080a20743eb885910d63b1437889168de7159c2b188c08ddb18dc3ac46e9926e25cc3a085330aee260236dc401080e1acc2af93790b391b563a085948d9315a42c7452d8d9214b2299c55f0a651b26980886d1c6d1b06359855f097d14ce2008407080a1c3435992b10a6514be1dd93a2898b131429784c68d5f160c75a46a384c60e24176829525c2012401346899ae23682337c405080e1f5a296c52f0a5a1b2c26b466186be0d841ae8ab08cbf283c1078d168ca701dca18464780e2210a2fdc559289655822f7c569290117061e281f4858b0e4416245bb82463c9200dc01b0bf516c600d85ee8b53006c2e0430180360c0217ec01b05f90cfe00d833e89f3006c469401580360052159c01b0565095600d825489c3006c704424980360922118c01b0461087600d821c8347006c0d141058036041207bc01b01ed028e00d80a28117006c04540638036018a02bc01b00ad023600d808c88af006c4164033803600ca013c01b004d0fee55f8a8d058e2a821f5ca1f040626e21c2c75b0a6508a69fa86a0844b0f5c82d40238e9a47e200dc5b10b5208a42dd822507f6006c47183eb041208341e58569111e21e45b3852311be008c46c836311f21af422b85c711ee5204a4a88fd11de1b8c71b83850d9621ac8c9885b04f24d5200dc3fb003633b447e85b10b5216ec2708879040e080444788b1003a2d9c27c86e50d7a115c470874325e513861fd801b19da23f447c83bd0452089429184e1116239843a1888f0b2a1484476955911dd0fee478864707f6083c00d865301a621e2329c229044a518400d40a181624cb201ac0a10069191e471821111e118d620990988c634e3471b460ba41a1144914460786c6550a02fc23304a5002e02f80a1001517f6176889a8bf701040d98027027213d22fcc5590d6a213c40745f586de1b9a2f9c0430ef517be0f080570719142629081cd263a1b8a0f5c50903fe082458e40d783d6035a2f6c7fb1b0d17ae2b288ea805302bc01445e582a218c2225c44b2ba5178e1de9342889b0f9422645cf87b61e820fec57703f900e61c78038879f02bc74e427584fa09d21cdc3e1287d0cde1e7833680a341dc02842b387860aca12ac10504a90ba61cd82e88b930ebca2345c785aa2a4210ec3e304390c4605783108b8b083ca4645c18b020cfc39b45bf85de1aba2dec3df074916de1f283a48a470f14291459f87ca167a270c5b70b52138201ac035262a4d7a2d1c2e52741167e33a82bc87d722c410188e287a7185c94e4227892e08b20dcc57d07d506362af86b30a064cda011c3a90756240a00dc1b907be23f42dd81b907be0f6c2d886e50b3e0f4c1ee83c7044e006c01185a306e206342de857711ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f40a88a7291432bb42098b008947128c05c80bb165d128e77c89ae889311244e080bf13d90c6634a88a085a7128c51b42d185a203e416942fd89c60bf2177c2ef2b0d0c3e18c830e8b731d0c2dc476b86e21daa181c517060523961f488c28a5f0f6c29745bb80d616ea188d4df04c60f741c683bd062109d638682748a23065c288485d8dba27923abc6b316ed10662bf885c882f106420b875691c734641838c6086d30eac1b446f3875a1bca470c0570255237e3668abe91bb323431b8c8e85a30b4465582d7188d0b4616882c918d923666268cac85a70b6447282d318950bf69ea82fc91af0f7413184032abe10c47b5408784c6021a464c263119238c2012c02b004a0e32469c04311a5235648d928491a7010446d8ee291a3109c48c8294919b225448a48cb8e26022c01c46778d3e1a7424685d3086a1882258c4b109ed18a631485ff0d2219da280c5db06490bbe1ef8500821b0f6c3b24107820e047c0868fa2810f093c17780870749232611f8693052919b62c0872b09f50096319802485df0bbc128866c86230c4414948c58ba64d8a460c399028200ea45ec5811d7d18962d28624896312c437242558afe557c27a84350db209522dfc4b10b7d17f60c485fc8b7f1b642df429999fe1b3466741b1a73e0a620d7c1af1fce06c491348b784c60ef46bb92fa916b168487945498a961522218c485086122869ea945a8c7f0f7413183bd25f6228431f86448f4f07843d348b1a0e20a5a0d8c1b1218d22ae2ac855715e92296a5494fb02d5228614c85df052515262a494370749227640193169133344c68884131a1d225e9f580e0911f284424a8a1280a3108c2f080509113109c14b4107a10a041c7ed4887895a12fa440c47d048121f60f0916a8e2333cc5c781511af9096e12d89bb1342052450345b78e22098c2db4877878a07ca42ed4e109f5198642e866110ed21e60c58189004d21de1b38363155d21763308abf06ca332a41fcd5519c61acc66e48359c8e0a4a1b0c36117e10ff629b83fc90630b9c1ac482d896213ea261c6b309850c3e057830e9057120caaf44a3894612746b941a5a44e44640d28fe69053120c27d4825819a20460c288108fff03343ff45c1878a14dc25985c103e603540b546dd8dba465a408c181004d1b76a9286dd078a057440892c902be0dc47aa88670a6e14d40668027030a074c03780712bca13ec99d839105d62b049df85969023083c40889cf0936275a408c6dd041e575c00e8811148e291450385fb1429204636e820f2bae28dc2c386dd003a083c4088a0b1432207e35b881daac21b341ae937290231b74107801d1022229c5024811845a12542fd8a12901b104c1164803803200340b540938082024a3dac5130d6e1c2a384c7090f5d09fe3da83a90792098413f94508fff035401347f98a4a479a3f9cd5d0d9a34523efcdbd0d9a34d2355cbf90d9a30e21f2c2630e220f9433483a525e21abc1a3c3470d564b323edc06d03291b06360820113a51f5e80a933e8f830b949ad46c193a61b045c98499170d1b0636087ab13a635b43e08d99093236023e0c49f094a35aa3d5c7ab13a6351c24c8d3e8f63157c2b18d8c8f5708344e94349878a0d22360c6c1186d1ea641093e110a11e7e97789f28eaf1c243ab476f96d62eb23b5c15f03ad05760ae80d528c916e6335869d0b721a7a3b2c713215d07a60a08026801707a4005475783d2207a384c1e90ead178e30b87088b7318cc01585d3077a178c13193c70b7219043028e2500661c4c19d473787c61cd639e83828dd30d143a9932c85b7386416d46c1841e274a206d33b0819181e35a86068d4707dc183466f8d8a39f2336c08b0d45187ea0692ef2ac116a632986988adf1d0498845338e86566a28cc6b30c3d10061f186df080d07a6200820503d1140633685a8898312c471f44398152009a200c40103d1101e2c186c0880710dcaaf44018802143c201440582be3d5443384f9030a023c0ea4403880214644a844018dd2100c0f48439041610041078734880310042ac856f0e1e101c2028211103a216426083a7078a0efc38e89050c7a24ba260c559080a101c2b7870f103a21640f780d3098214cc4b044c1860e125448444018ade1c3c0a184c1080219ba260c1430ab215bc3878407080a1f5c200886b122e22943668500887307a44b6849512b5100620384050abe544c20084070abe1302201c40303d307a447944038dd2100c4c784390e3e262424d896c8807100c39b85710a6625ea39bc4030ae2084429989330e3e258424d89768e6b15c429988868e3f0f7c39f930e8d831cdc39d86670e99100e0f48987080607a43608f7713091b060f486c10abe25d2360c1e912ea07a436086b31016217c38b863712cd1bce18382c725951ba646881e9119615c43b24403880625d236dc17f030613e2337c2111265140600e8926887308444a0440383d21b6c49d4303829a1f02109c5270b2907a618181e90426157c201873512fd100e28082130aa651fc181855f131d084e28084030e82084c4ae87a9092e25c2109c30303d21c7c109895512fe144c37442138606140c109440383d2165427e843912aa100c109895c880707a421c89550b2a13f428083150806256a21cd3e7060607a42b48439119219bc4bf44398b2a13f410986f30b2a) (ReplayFast.packedGroup 6 0x5be07e816f15e22a4c57a83b71c6e24d4435416f81fa2a040b78a85054a03f403283c9160a2a5c532882110b24acca9f8f7d158d0f261ec8e37026621ac54a8b8514a90a961ec83c9271e0a921e4ca9714ca2be44228ab682df15a4293934681fb019454080fd199a33b45368b1115ee2c2458986ed10b2217c409880b160213642f28acf1efa2af207eca8100ca0f241f4816f15e62bc457b8a9314c22bd499e83df062a1d0498888210ace19443628595154a216442f8aef09fa0f5416587b910160fe405080fd27b905be1e483fb150e1d042ca84fd267a19c4325816f26220c5420c845788ae2bf45318a95154e23a437683b92af1115e18a86c50e820f7c359845707f31acc3259597280a0d6c43183f90ebe0eec8d9864f00b24aa222bca570ac629a452a88e912051066325958f11d211d4930845725521acc53e43fb961e29ac5838b13153623a405f83b5267a0c543a093110aea19443628aab15fe0f5416595770f661ee440993dd03f255c21e4c89f15ee2c2454e929b0286227c2b49347162613f42b1830710be202c58080a1895e130a032c0650142266c569849915a10d362578728817b0f6409940a180ca2b4c3348a810142297405e816315be2b741dc8ad5281a21843fe885f1016216495983c9151e1acc2b28ae5122e194446f8ad10616104c28984bf098a14c40a181e702a217f41a68ab111c2015c31980eb052e08cc01343c98c7a02fc56a85650d660c1c42f886110161ff456882ab8826144c85f834c817b019454080bd0cd104ce2d39564817b2b5c0508a5d15ba058c56f955915a902865698ccd151e2b741db863d0142158c2b485790b1e2b5456884fd0d665034209885f10c2202c3fe8132814317bc56f83d915a62b7456b8ccd151e0edcab2886b10b60282032ca8100ca02f44a542a58ac60c1c4078a8a817b21ec2b493470a8a13f405e856310f615a4359859d10be218440587fd045a104c25f84c50a62050c99681f301620f141a6863d09322652044c3cd011102f610689a080cb19a454080650406298457785ef15ee15dc6668a93075615a41e58af50abe1acc2ce863110b22bc495980bd0e4e2a9432882c70616181c0fa8ab484ff50aca7194d6844b015ca90812e80cb2a044a9806482c71cf4a4095390cce4f94a1585970d3e03bc99440658cd2019454040b58c7a02d418340a18ac609fa032c57b00ca02844a880f1120d028603280a10ad24d1c27e80bd0ac62a2431e830710be218440587fd154e08b435984130267131425f81430a62252499640bd8cd603c4488957f057d02864a68939155501960f58699150e028405e8563053e0f9c2b4813301c603bc0fa866100ca1bcc1fd8333151504ce2b4934703be1a6454380bd053e08941e181f50faa149c18584370cc643c40968e1900da1b9420c40bd95362b341d582c70d9a0d7c2a18916814302840f540b59bd62182050c699150e15ec0ef8569268e13f40508563054a038c07781f500ca0b1c545880f0d6a0c1442c885f0d8a25143c7880b03fa2a54116801302e2104c443882880cb158c1d6870f0792058c54588930c7a098437983070b5e216443086570f1e1ee43e987b703fa0aac36195310266019405e80b50e110a960508563075a15a49a38699150e0f2411281f50a4e0c2c0c584370ca21064362872310d6216c13fc307122a1c6a112c5630d322a1c1e48225151615dc303880f0d6a216409592b30e4e193c1a28a95045a0a9431a422591ca1bca0b1c5630792181a050c569268e13f434c8a871536098416380a1157607d457f8577045a149c0b184130616062c328822503f2441a050c2c70e1e0d8c1b487e110122bfc11686b7082613140a180a104fd1a6639e94812a721cd433393e528560f8c2cb80ef09ca4ca49698e150c9a1a624aac4990459158671b86cb0a1621b43ad85608fb315d428184af0fb1254e66681ea92a3080c52b494d840629aa4a5c20d133d19a653d82271505151656e820d134d0af61ed873f0cd20af42a24913922654fa4a4c0b108f5251e6b68a60928b1b2c54b49438d9629924a0c6cb160d24fe34e869f1072165a49eca9d16262af45368845160109a61c582691c5924ee83b93310d4124e633580f1057e04ac246812d00fa033c04c41f58786377c0ad84f903e91dd638784af0ee9236e24b849f1339107ea798461083d0a2614488da926f08d41bb450191620e64280493590b6503457749338ffe1e2a2fcc6d10bf124c64988b57029a2e42498c149029633d215ed2a7013a0e2c1a082bc925f2164aa5885e925b10b4a6b42d185a227ea495c2cf167d24a61b59154924f10b426b47d9aa8e1f62490d5911b650e6e1de826305760e6c12785b0923f0e641c58320923b198c34f49198c76358a48ac6b315291eb61f093a28a471e9c0b540ed81d203b40134087815e021a187c7ad061e148a483d575025604b42358906922303c4335812d02560c2c08c431184c623bc0698310921b03c43358b46921703c43358676921304ac0968907807e037a482d0e7101d240e13082cb050523f61db861e91f3082c4538a7a91ef37cc3198d8491eb0ee4a6e48f38c764ea2478c63d1b8923be1df80d30a46347ca32449d892a127451a485381620984165885291db190c70648eb95320c1c58748e98c6e18ec54d48e794a6)) (q (ReplayFast.packedGroup 6 0x1b2c600441fa9e6107c230844b2ba11f66223926a8eeb010ca0b467baa6a38ea258c4b109e502ae20680ab10f511be11881ee8157082c055867b07aa13246e885850a4a15b44558f7d03221b9c3968acd159e2b145618e370d661dd4237887e8e5b05eca93467b899216142928dd10e9222ac7b1821115be2b4c56a8add1c6e1876359886b0fb221c2055c0ab077651cc0558f7d041602ac264819107be13246e885850a4a21a4264817b0da244e489b8e1525a61cac396864522661874898912f0cf62a0a472c6b31c2a4c2489a40ab8422082c56988e5099216142928ad50a0e2b7435980ab27964f9494983e32519239624d8ada90d32b2c24d8ac2881b2284206886911ca23a436087fb11d523a67be95d70776083c47489d301a6082c58381ef16122b1c57c8df30c662872472c8e5110623ae1028b2491cb0eeca398f7d11c923a6105820514c9239610588e5152e2c1c56388fd15f121a620688a1041608144748869164923a6582849b15e123961058b088d1f1a3c7588702881b229c20648e3840a2caa206c8a111f2083c471840d10bb0814590440da04a0dc41dd815f11b628e451f8a3d10ba0edc30f8a1305ce061c20648e391be0dc42c2892291bf0f7c97348db9eaa057c43380c9019e13e4408808f03a50ce6048833886030c040ed48a18422229c602489381d6122a443c86d2602136243dc819114e324a42bc2e70786057c43386db0a89206647c8bdd1032215c102887b0ff62c5a43dc20506e20eec43d8f7f04ae220c5a48b2f16a223f45a24883a5ce0e441b883bb25ed21ee102886912d62d3a434c3710b0a579c3a283df2be9215e10788a713e9206610888a719491f6640487d88fe72cbc16a8b4e8d5b1ab417947b98d961fca3d9c6d114351d9e4718d108ea31acc591472982862242384c35f0e111c9e1678b288e470b1c49547098da20632375c6d310d2206437546ed948e21a450a4275875e0f5413a45cf8ace1c341d780bf050a0c1c42c88630fa61d7cac142f9883a1f3ca2142858c7a02fc142830683d302440e581e885ef1d140b2428182fe4f4a13ac2610c721c3414082f704ea173a140c70d2b160be49558280889f063c8b44195802200340ca418f889e116c22e8fec80f701ec0c746c38bb63b7a34ccd09247119ce0688dfa80bb01741a7416f981605bc61d41a381e2068c15f4669830605fc02b46578afe204427d463fa4e61e0492c46358cd61022074c0e925b111561c484548c0f144c6a045ed84062e9a2f2c2c717b10ac6158833a8bc7038c1ff45cf859628c222bc50d08ad151697e81d28a87142c2f1452f8aee36ea28cc3e90fd5130e1b18be8898350f41ac43ff89b20ffc1d844578d964dcc77943fb84c617b2177c36d05dd0f4e0778026879346cca8685e4873707bc0a1951c8673023c01342ef85ce4c8a155c20317610996058886684b70d8c3a8416182b205840134213867e13020b7c2cf17b103f6132955080df31ac05f8b7a80cb2a04032806f055603f44cf8201128d03f6155874305de05bc7bb8c7527ce220c07e821309fa08b420984990d6614f44c8940510b2217c959880b15ca245ca9f84c50ca21b144cc825b285614bc99285ce85df35b4155ca7b12aa236c4d242a58ae61b2cab8930328190a761ec889084531ad41d986308427269c1008a6a82df26841008a6281fb26a41008a6c80df0194540806f02de03f41168a7b0e8624ec10987430af2164c2b4876707260f6c54283bd0aa6027449f86510cc60a74319822905490a7614a86a1126e1882114c4130e42146491292690d9a29d2109c7430af2164c2b4855312762a1414e893f0ca2198c1098519152a18f42d74213a80e08a20b7ca8100ca01bc3a1821281fb3ddc543406f80ca2a040b7806f15fa2bcc58786b301fa3334534940510b2217c959880b2a7e08b4565851308263df42628151157103f65878afd0d662bcc2ae8a9911d618f442f886110161ff411682ab016220bcac7406f82de03f40328a81044e2bd42bb8aef05de2a4c666806f14c22a94a65940485df2bd4577855f0c720edc2d786510caa0c2c55280f10256046409642a58832298a14ec3b9076e29520b7c0fd00ca2a040b78ccd19da2bdc5888b13160229b42b186370d660ee483c885f10c2202c3fe822d1142144c15581e7098905be0b78af316222c3c3a0889f26221654ac784fd08ad05be325816f15ee2a4c57a8aef0e820bbc31c86b3255208b42ea83d282df05bc14e83dd0ade03c449e812b12123df494880a71ed50a7615287412682503c14e809c854b23a45898a9d155a0b2c2b18b01153a2ab453686b304c23a8a0b7c89f092e2bb207ec065150203f40b78ccd054a2bc45308af52ab22bba152c06f054a2a0a037cccd07ba537c07893c70c7e4e04096867301a2032c037932b2846009c7be839b067205a4a3442a58af633341e483fb054a18dc2b187210ca2215c000894308330ee42d743fb960e29ac71b886b10da20249808aff09b217945668f7d15750f2639093ef0af63334152c2a50e4215dc1fd84191efa064437383c902f61b4c8a38685221d10662bb85630832537454f86b50c6110661d983b914b10fee53288f515510fe695a83b08793296caac8ac4854b25045838a6b15fe245c2b983d90aca140c257877510da118c98089270911) (q (ReplayFast.packedGroup 6 0x8141078f770929126e0558c3e892b35b46e1420f8156357c2f78d66840b08141078211113e3112108c0ab1879083e6b1849f1a99082e0558c0a840b289c0558a51113e2922055c211040a23e424d820b041e12544dd849509b2270405583bd0dba1b0437591711365082e24d820b0c3a083c055801d1176125436e86c109b2141c26d8587092a02ac36e86c10ada15642ab87390dd627fa2abc49501561b7436084af0ada13642ab8a0c8c3b083c055849b092a082c36e86c109b2007426d861d0b0f28fc3758a1289b7161c05584950dba1b042b6855909b2291c3768a1504521b2c436887102f6281c980879703fa136c96480e31259187624d80ab0416161c24a86dd0d8215b42ac84af0c3a1ce443d876510d6202442d87ad0d624e541b8892525cd1eb625f84730e2d1d9624a80ab0dba3bcc3604739895e1ae230ec49509b2276a24dc4950416126c39c820f0156125430e87f30dba1b0426c8a290dd6021c507461d841e02ac24a86dd0d82156426c8a291442287c4f883d70c391ae638689f30d7224ba30ec70d0c3a559239cc20f1369126e1078495144a126c50f420b841e1eb43b287b909b2082c4d380ab0dba2914360801d0e711eb64df849510291d965138495111d0b6616c82d513d90c6e4ed82d9188509460ef815f06da455405787ac810f0f140ef831b0cd6098c1f0876525e20944043808b0529031607b94930cea0312447c20b15b9215e16c82d513cd213e3a69340858b4b749188858818b0314162476f8c0a0d522aac5550edd07c635f8a6f03e120a640888bf004d205610588148fcb0e243f2481f8d961b4468d481d8c6a03c4335957e902b081453547b9892a23e236bc72b09e9125610280ab092a1ab602694fc892b08b424a8b208d13098c33580f1102a187e1f08b4687a703f41e944c78abe131a2b8c5030dad14be39087b8850b0edc142451ba1f248ca050c55f01410b3616688d8818b570406242138b4a084a12dc3a904b5143e28d934a89430f2c344449d8ff6215a220c3bd22e1107e2b8852e875f21ec64b4347827e1ab207ec0cb01f9031e2bf88288037521c00d40c587320d1a001c0c700060312169c4410001054e20f822c8157054c5e3850f1142054c1d7801d01561adc169881d114e318a169c8a105a6054c1d7871f114e31fa055c1530156314c24a8c50875f081458a42d382a60b4c63d849518e50b4e0a9849b178908de11b93ac82a7083c0a989d1041e08b40a988a1103e02ac250884f1eee0ebc24e82d30c3e00744474657886e195a427c495140912860a984a113ad207e0a991968e7329443758a188bf717ec6f7827b205917ee8c295d523c10e2e92590d9097a4a2a180c30103b9054e39c8152846f0e2c11b415382a613664508f7712d6309c24a8c1a8533185c60e41539142054c00e829909b208b424a8c2b0bf62fd226cc8a102a60a6400e8c4509b2207c24a8d20903f20745ff44d99a5a207c6c942999142054c055801d09b2228c42c92b3109e245c453829891470edc183940d19e9213e0558bee89b333f424a8cf082a722840a984d906de061c1ed917107120d4c362884f11c6454442c92b3122e23f2427c8a109b20f6c0a9818706de45c41d3838906a61b14055884f040a21765ac8b6303ee503226cc85d09b2081458d85fb1659136610284d890bb02ac42783b7040a2d645b1861f16a513665dc8ba3103e2dba11bc0f12549054e45380f9114202ac42e88ab0cf21c7c00e88a302a6366c6ce85fb1a51054e11b815309b2364a0a9c2f902a634ba455c85d184602ac4558c2111420be400e8bf4915733ec2508ce682a712bc2b686b707b238dc365887310d621b40a98809260212fc95b84d702f23472451cccf19ea33dc3758cfe88c30f740788460909f08145b045578d6e155c386892f22a10be635b835d05f1206635b9458902719ac79647f3841e28823e7c63d12311e9620087488f371e941834767841a290a392c6c507c6101a391c6391b51131e35c89f326ee131a344c3d907aa32b22a1c41d0f9e150a2fcc3e306b116160b681e1297512762c2849d0d1228f22e7c449147d150e1ae86d10a85169e2d392768ab709842e744d99a4e141c26c45558d961b445b844d986ba17e2243c2c71629103639187f2815702ac2aa8557081a082c577440d8156154c964855a88174c0c26c40ab8156228210bc84f138902ae47c88df11f2085c05582110ae2121c42b840b07b21034365872510d6216c3b386eb180d102e10b80ab090e215c1088d570816346c42c881309b21032243c211041e16145138a2113c228a41db861f05de197a10bc0ab042208145c0858511462dfc1db840d0eae18c2055c0ab110623e2055c3bb05ea161424380ab042e4a9c7be890d0e89121e1dd858506e222ac3cd809d25ce45c41c88903040a206420683d5090e4bf4483814316e222445b7479b8b0a22ac2068819077608143a2879b11ea240e1028b2291eb240c1ea890711ea4e3c5b849078dd62cb2481cb410dd62cc2455c37111560272375c17b0dd523f61028b2c91eb2dbca9b8bfc8817102c6b348dd91ba31fa42bc36d10ad23ae3598b6891d31d2491348ab9ee61d22434d46710d2508a416c82d0d7521fe58d835f16390c3e1f0826303be0c3a205cc6f0816355a434c60f09ed118676c812c8897) (ReplayFast.packedGroup 6 0x314102883f03e2354c6b2855f045107c60f88c10840b0814062857505ae1d9c2b8820d149d0b5e102820f018a0b5c42b83a105b3083452342d7840a083c1e5857506c60ea406286b70a0615c416c83ef0fc61d6c3858617183d083e06280a107c2016c2b481df078a098c0f9814305361adc10782e3074a1d1c1fb429b841a2742107c3cb0aea0d8c1d486b70ae20c243e387e106360fba102cd63180e031435b8d6703e3158411640c5841e303414d86b5040a016c2b480a10c9e03145e082d70b92217c3ad8c0703e21874281916105fe1c2c30b8c02859b15d4386855f06990a6e607820f841a081610289cb13b2270c1e585c713ad081602d80a1018b13240ef83c5011a0d242db80190189016e0558be9040a02ac61782f900b5081600e90dc822b02ac5e440e5841a082a050c115040a2d9c05080e52536227c64a814319360f644488c9881cb04541028b670142324410689ee814308145b3811501424a6c44f8143041e0a6c94d8143113e2d9c00e82cd07ae5594448887119a21e5c07283b08537283450383d51121083e08a820501420a6c00e8b6719aa083c68142cd9a0a083c66b40a1840a045405082cd092a08342b48b6719ca0f54ab2886b10b6127c627907519b9127e1e281f30e52337224ac20516ce04545008a0d0112281a166c205022a0a6c1068b6719c50a6e1028b67022a282a050c0a1041a0a6c050820516ce045466d8b67059a215462742cd8ac62d9c2b483c503e620fc66e814329024b5c670880b0c6e217c38b429b814208145b38115041a338a050c20516ce04545008a05040a2d9c08a8a0b075a02844ef8563016a0c1c058885f265a202c0a1939525ae281a050c20516ce04545058569078a07cc5029395140e050c2b1871b0a064ddc0504205815608144fc80ab19760834654801d1942042c1ff425b8156288c1668a40840b02ac14d83d5040a096c6d88a411a62559407283f884b7081414d825b015603941ff8bfa84b702ac50b8a4b110e54fa102c01d022a125410283c302be0b9c1b6841b0d620454102815f07860a6c99d849f075a096a24fc0ab0e92358451186cb1c16480224ac01d05a302ac2ac84d8853702ac14d8c2e859302ac6a842058156081466f42a78156340214dc115054e127c16482d111be0a6a164c0ab054e0b2414d84951491127e0558a09041e334a164c0ab0ab10a9e1538115093e1bac00e82c88dd7077c10283c302be0b9c839836d1cd216cc36ed0ed10cd0b260558c6b14460b2413086b32165127e08a801d09b20bbc10242a78156045415389d5041e016a249c0ab17d10b4610682cd81561c2450b42a781560f8c5f483c502be0b9c1b6841b26760d4444a8e6d0fd10a6e0558a23041e345a102c0ab041a28220bdd5910c7218dc63b4115822a08341538569040a04540bd83cb0d6a15d41d9829b0ae218c42b18a3885370d8c1f48a470c3a4b6c0a1887705350a9e0bd8205022a0ecc35a825b841a0a9a0bdc17b041a04520bdc17b0bde04540bd8569040a0f2c35a8363059a290c516850b0c2e1c2c3ad89f70fc6096a166c36307d2187496d814310ee0b420bdc205022a083405583e914820d8c17c818d0e4a285a08ac17b022a35b424f42238d961eca0bdc205093e04540bd822305ea20fc1668ca718d20b241308de31a890b3617a8205107e127c08a817b04460ecc2af85ef092618c41664493840a127c08a855f0bde124c1148cac8927127c08a820504460bd441f864f01ca1d92111ca210abe08a42f78a2882f7045424f820502f635142b182290bde355a0bdc2050e72045624f849301560bd4102864f1a120ecc1df84c90446007436e817b28e61b9c19b81148dbb02ac65d8d7b1a6105ee2af86dd015605ec1ff8ca082f73ddc24d817b0b0d1b7605580e51eee08a466442239eee0a9a08ac109022a046c85a90630446406219bc0ab1a650a9e0558a411496157c318417b87aa0ecc386817b05ca1b4c1d88aeb0f221e543c987550f761f341538336892702ac10283b30d6a124c6b086310abe3542249c205092602ac51186b5195231ac16482612165124e0558205093e35441e286ed03e6124c0f7449f893e1b7437582052536050c44f83b30fe61edc3dc8cb68fe7187466046eb97a6127e37586dd093e081444f83b3094a1edc6da8d910f731ad42b186308f6f1bb494d47ad8c7218dc633449f8dd6039436e820505ea20fc327849f05a21d968418117023a40e41118fd8893f1ce46a9849f1a891ce62b483c503e61bb60a1861c8dd71b7410286eb13e24a6c44f89f702860a744fe46eb8dba0814375929b113e050c2ba83b30c3a290c52394dd14711bae36e82051442157c5128569101e187443081430f6e4cb40f980b1078a0b444f0826110a11b7628386a78156522a30ec4af0a0602122c3c0ab17f515b6055880f13e6158c6c7420593b208341024559841a292224cc20d0a0d081624c82051ada08422abc0ab17b1141e05589d4896f1a9c25b446d887e08b2102c499040a084494d81430a0e32fc2368cb88a0f141c102849904224a6c0a18557094a36ca2abc3d70d6e21cc2ae8c288a0f081424c82112536050c522846d1479136e0558c2e8933289c6a684991a851296252822c89b302ac6af44958156227c6638daf1a6e083e07283fe82cb02ac0b242058156)))) (q (q (ReplayFast.packedGroup 6 0x2ac6cf443181562eba20ec0ab1b59102e0558d60880702ac6e043f78156368a1f7c0ab1b850f960558c8a87af42240fc9114801b003400c95ee875708245be43a98e8e4a6c3a243a1814a048c9ff43698412303a1a6c7130e2a00ca1a4c3872a290cd6038942e821302ac69c835d1a15040e0848102866702ac5a64305897209e413d902885f311fc12042298ad2377a0b1c3350a32080c0b1822905f20c141e585c716550c16101857d05aa2d642818b5516c2185c31c86b320ea1c2442f886116a61d6c3ae83e30d1d0be60b1822905f2080c16a83a116590be61018b188453058c17c820304520c145da9539290213f42a9930b17462e3440c88070f96107439b8b6e860b08a4594836303721cf4a9c948109fa154c407830510ca1b14368876110760da45a242f982c60ccc114820305f22ee42ba83a10ae20b1c40e8b488667080c0b1822906660be617c8bb686670eac1e58333069220745a8434986c60b1c96d8ba4866715d41e586b506c61b2c31895950aa621ba114c2290752080c38683ab16be06e4a4085751686154c5ab8b59069a0aae23880b484530ea410183ab16c61b2c42e41638556058c19982290692080c5d68b3b07960f5c167955716950f5e1b192db17390aae10182ab16550ec60558b268557080c1998163045a1ad41b1850b0c2e1c2c426885b13e62c8a0b1c229055602ac2f68203175a058c5d442ab81560ec415583b10452080c5da816317710ec6199822907610f1e04880568763080c05583b1176602ac25a880f10b21f2c20e8b6d07c6101c3628b890a160c121d8c3b1167215d42af84af0a061ae459b43b186c60f2c1d8955702c62e845a7872725b50ec65d2855f0a0618742ce8b9b10be202c40c871086670ccc1d4c20316c10cce1998203075a2d64359855f281a217c40584af0a0612fc5ab841316a90d261018baa845308a419987210d96080c5b083ad10b908a6114833584062c92114c5730ae2080c5d18b910ac608a217cc5730ae20be2199c20316b5015e02b812e85f3080c5d0418f831e08b2179c0ab18b251dc64442d9a26a07e485442d785ae0b62081cfd90206420a16cc8d5123648a437c929e85af1ac4413891b250e1bfc915425b810a046a107c0ab0c0e35420c7c44f031e117c2299248823702ac327869882273f3c0899032810b02ac2618c0a807707c40ae805b0d820f1401d826307ba00742a488b7019a204404288d6811b160436b408583e200ec15694df003a0f141ee826302ba016c36081df0a42073c08d801303e61d141d28539010a0bcc00c8f6b0862204a042c5a50b5a232201dc05b0d8200ec290808d030a07c42b485790b221d0c0ae8403095a10dc212929b028602140a9c15318661ad45f341538d661adc5f640858c46193c11681530c2e3104618808517d5054e9389257087a4a12042c513010900ee0f8815d04b60b5c16c801d0c4a08fc0a9805b0d82025c01d8157030207520a9c0ab03e2016c36082d9003a096c31282d71a120574212820f0a3e061421b84030a6e35fc0e58152841f02ac362820f045a144c617403b878a00ec3ff829285ef02ac17b410b8216420a16bc0ab04b61b140f8815d09fa046c00e8d09041e0d6c61f94550aee5652107c0ab003a57d41e38c3f17f62fa42bb820e823702ac16b4109823604247cf425b83e2057402d86c1078a0be412d815706661ffc01d92ff07fa07046bb951686670be402d94750d810be617c81f105b200740ae83c5012e0cd41ad81cf03e607bc2a993cd06663e840559367187d0cce0558a0913f229245258333142d0cd605582f903e2057402d86c1012e57d41c88829019a3c144ea42f983e2016c360815d05f10c6e0c281cd00e207cc29b888a86131a5c0d842f98156005c27e86570a6e35fc0a18c3d184a2fa46178c190826131a177c1f922950b6605581f102ba0b5eaeb864f1a1202ac212943b0c46495c116843b08a649c4a7f900e85a3403c419927085371e7c48b425b86920f140f981ef104a0ff2128c25123721bfc8ef42518dfa1bec8db4205a22e07e484641f1a1ba15a40bdc05b292a1b0205ec6bd0c864cfa050c0ab1605016e02d80bd01420f0c1b893ac817b02ac05e805b16ce0b440bd82ef041a0b246a48c6b0cbe1acc205882282f7016c5b382d1017a0bbc12d40bd80b62d9c1e180a10992077c131825105a2096c35383e5066e1b9c3a481212401016e02d817b113e03140f88bbd17da2fbc05e8be483e3028402d817b2536537c0e793c282f705ec10680c5138d05ee0628be0810f021c33580f5168d031606280a100b64a6c0a1889f02f607c41d986b50c3a2fdc172835d066a10720f8c1f11c6e21b43e6841d17fd07c669e82f91b6d05ee94d8143113e14cc45481f10d6a187461a8e3710d6216c0bd935483e331146198e3710da1d6c435880907b21b2c35b850310e61314381852d087e3072062c1f1018a15d4102857105350816050805b037208344ed41f1981e07c4114855f180d07c6062805b014206e460840c5840a07c4062836305ae0be42d182d885af15d41068a1b0ae22852102c0c503e20812107c35d2b290816102835d05f2168c6ab42059a36344c5fe86b70ac2343a0f8c0c5040a07c4106820f0ece0224527420f818a081435a81f1041a0f2c1b1820f1362274404489ec83e3) (ReplayFast.packedGroup 6 0x165c9f3465f8a56143c91140bb8e921eecab540b9817202ec58a461d8e1e1c341f7411b8e92046a0ecc753084a01140ec45a385264e4c1a445018782140414b4233878219cc11985018a020a4a222c45b088a400a22dc45d08b6110c7fc445d88be11743ec443b841220fa1b3c37b08750d861b383608877230c4634021845a10ec228802087a710dc293405380a639520adcfa708a23eb2093c5991e9e0f0406981ef02b60f4c093444b8d561b442254497845a125c1d5c1ff075516769048475207915061208eac846308242a041278462049a2a0c1ff16e9119e6c68d270da63652118c3c101fa33640f7823100e2535a232c7cb2511113e05a8daa8877113c229843b1ff1113e7f68447247d10f61e583d5087d10c629c8540883b058c41f44178a7245ea209c3fd2929100e2908178831b0804594417996fa02d45d441338412019205ac133016a080c1048a68816b065c10180b4828f140c25787a08267079410480b5816a15d40998b0f176a2d9c6668beb1b66193c6c48da50d6e140c257855d0826192c37488191e6a4974ae7880682672ca405a8133199a2fac1b183cb18624b6c044818d0d8a2f2c1638c4329262f6a099cb6700c902d61e583e90862197c3a68767028e219c3fd843d0162168c09980b508064c4422741478ece0eb41f4874d0f262fac1b186b5083a046c32784af0a0618740c6855f0b3a051c16692930d8e1b3c42f81c9101610f48a684bf08ce11940bc84168d132fac0a68ba085ab1d049a042cf85aa171c16787948c831d14ae542d585960b5421f460ba3f21a1c8f845598e9615622fec04b284115ae16581148ab302ac8fd4543a5fa0772297c52f103e3572289c7470b2913ae83b8888896b1acc2af93368603048c18044ab8d6a1acc62a449f84021d8223ec2070ae10c7e2ed831e88b308042ac44418402144a20fc449016e2e6a1fdc8dd07f618ec39143fb91e2369a1fccb370c722e621e3cb3f11e62e5a19bc51111cd0c763a192a685c3141c15dc201076102be1ce80af0639092636687148363010401f9464830b1ecc105418185ce016c0af83c32646219c96486c10bfa4cec29b8535030e1ffc27d807103a505be0cb87b682b305d42b841098416045416a84a8805b00b43b4944e80731ab401c87ea817b1d3417d811a807303f40848039030a20440c083c6807304241de80bd07ea0e4407e803911360ce40e940398d5a03f408480bd0ad60ef41fa839311a20f7c04e87450afe0e5c2208039025a04bc07780d102c2161423f8309045a11642c3835d092500e605e8109077a0fd42bf8397072a1ab407e808f067213ac0e682491d9210d401c41098882161c07c80bd07d20ef41fa839307be110419b86e7013a1d1433c816f07221ab407e835d02b204b407180ef06ba107c0d881090d4e0fe493b41b182c2158410883b10362126a0acc3390ac208441d8849b092605640d8c4b50772542c318416f84de46fc17087c3100a12ac468920f08a6114421d8fe52456541c90d40bd817a1ab40b7844106e23ddc3f9416f8d5a1faa0b2c89527e902f605e816f0362555c1fd874502ca058c2a48709181e1a64976840a84ab098c078938105760f841b941b1817a095422081b0852b1a2c342868d252d09563a680ab014106c611685610952124c2a1858682df1fec1b887ea817b02f40c281c50302015a05ec0bd06b604bc09680d301de015c2d88f55096605bc27e81cf11361eec2b5839d018e1b1406983b12b2e08420b7c0bd025a03bc24f8057096616c409780d303aa557c0b78435119505be25981cf0ad620aa0a2c4b3113623041c48294817b15fc07e808f01220ce442181d11eaa12cc44d85fd1182557c27a838905e210d424f808b0362576434d403981fa0ce404888110966023c212849f0072226c2fe88c107120e4417883f5011602f43dd82fb0362182c116403981fa0ce40488811009a15ac24f868902de1094259808f0b62006c0e681372abe095401c855108fa1a7434d94290f7619041c383bd02891906184839307ea05161a782fb241a48bc239814484ab03f419c8091102212cc02686430c820cfc12a87f387620844249858726ae126a12dc7a504b5127e2549599093d13ae259801b039a15ac275955e8fc70e2479441e9838a07a23f0c3cb075a54ea3e6c6b309b5096604783391eaa538a0b7c08f04b102ae055816e8bcb02ac2f2406581560192037c0ab00dd00c605580308f9702aca1d47c781562b223ddc0ab1a111ee60558e3885f702ac17d47b78156392a3d9c0ab1cad1e7e0558d4a8f2b02ac62447938156260a3b3c0ab1b7d1d960558da08ec302ac5d844ab815612aa3aec0ab19a51d560558d2a8e7302ac68b47298156363a393c0ab15f51c960558d308e2f02ac6d74715815636c2389c0ab19091c460558d968e1302ac6ac46f9815636e2376c0ab15b11bae0558d488daf02ac62c46bd815633e2353c0ab1a0d1a660558cde8d1f02ac685465f81562c2a32bc0ab1619185e0558c648c0f02ac64445ed815631e22e3c0ab18d5168e0558c868b2302ac640457181562a022b0c0ab186d15660558b3c8a9302ac5bd452d81562eca289c0ab1729130e0558b5c897302ac5cf44ad81563092254c0ab1875127e0558c18892b02ac25444718156330a227c0ab198910fe0558ca8887b)) (q (ReplayFast.packedGroup 6 0x14b60ef850da76a08240ff89b48987301c58e815117c1130603685ec83bb07740da80648973004400c8098896f1844302802089570d4411644a789060be425b446185f23ab222fd48f05ad02d629780b50fbd113e2278d52800b1a14002424d923e093222ec52f0406155222dc2f90a4d114e09c84478906111631180208813023c9d5415b845a056ca1884a687f7073419187ba87e71acc35a8d048767088c4e9427ba06a09ec8158279209d09ee13b827b22fd0e8e4ed89d113b202244e5436186c23f521a8cceb1fba111c9014237846e08b21a1c59d08e640ea199cf7306650c761a192a1063a4ab21a1c3430dde1bec94a4343a5461bc4944431d8dea4a4a0adc15b08a6117c866431b81722e4405b8c76862308244e543058d1e1c540a8852c85c3109c72142c38d1a4a72158c209041505760ae803905c1057601c815d05620ef401d805b02be219c964801d06e21b0406685391eaa2044013876b03a60c6c035933b05d64efc16142b185620c0e01c8506857b35dc1a442b181f20aecaf3803a855f0eec494414d829a2faa037c06f0dd50a6e1d683b70b8d092612487248533081c283418186da060212ac263042d07a604781e8846f116c22e84451fed085e02c846082eb1adc5d1416b833a3eba02cc2370ade01620a4c5a511f5016611b814902ea05ac02c93f30d8a07de6218c31053631020a6c6b50531052602c8f7d068209541b7835b046e05d40a6816b00b21b140a48b15055e1ad4acb84fd0b2a1d0c0ff8a98829305ac0fb86b506de05d40a68065042e309c0a48b28842f05ac0fb86b506b608dc0a680590d8a1d0c2ca84fd2b2e085c2b18b20855f0dbc158823682eb05d411b82af013a0c1415794df02ea05340b580590d8a2cac6148bcd122e21ac3c391f718650abe0ba81f7829a0dbc157806482eb05340ba81f706de01940ff8b2c83ef05d40b586b529be05ac33c83fb26aa218c3af814d165a2f3c61591f7186905d602c8f7d02ea537c1a0825482eb05ac35a80590d8a1d9c0fb9354829305242f5414d82d60f7402c86c5003a57d4188806506b605d40a683b31cfa30d448b83b310d6216c52f85c9178905360ba801d00ca0f74afa8f7d029905d611b83dd2bea0d6c00e80650a6605ac02c86c5184e05d462042998d6e36ca0bac3b30d6a158c38d885910be4acc3ad870709fa143448b86c90af236f20b5cf7d17da3df414c8beb02d608dc02c82bd113e1d0436f8ced162a4bd404e8b5b0c7229641a1864b02ea451215ecf7d00b21b1415e831117de2f943518bbc857b05ac7be8b18853305ac11b80590d8a3df418e8533057a0e9c42e8b6082d705ac11b80590d8a3df4a6f809d27e61d0414c8c5d18be245c435885b09564b0214ccbef17d61b1448b879d17d908de181821105323df426180590d8a08dc347891710d6216ca0282a6860708dc24d821105320164362891710d6216c4f984b900b21b1448b886b10b64b741084299853201641ee95f5068218d215bc6d7060e1af214cc2371efa0bda11bc23707ba4c3c97a851a846f016439582370682102211bc0590e5608da02cc29900b2084214cc2b706de016414c82b1950a310429982af83fe2caa14cc2b700b20dbc7be8065029b19e4311864f17da08b414c835b18661ed40a686b7109a438c404880310860c0c229900e837b47a433e91ea80b30adc02c816b86de033e0ff806480b33df41f08351062a1afc3a18059165205ac0678b2c82d721ac42d8b19281227cc5c840cf95ca194407480f12626242202cc3510d7e1d0c15b83f3062a0dbc1ad8f7d062220bc1d4864b019e01940a1805917d6309c35a8563101e2dcc42f82e30f0a202c15883e10c9e4f3c0b58f7b22820d643d381a1033a0abc0de928a8563309c31e8c83074631ca02cc3110ece016435a83b306a21afc3a182b70622192c1ad8f7d0e32217c3ad93c309fa193c385868d23e906f60a184fd0c9e06f40fc90b080b30d4435f8743056e0c541d48f7d00b221649598bef15ca19440788769025901660788f7d06a21afc15b83110e8601643258001062a130436587230752050c1b7806503be0fcc096807f05621da6ad682be8e4713f437886c90e3215e41db8c56898333fc1838c5e856319441ad8ae510da1e140de817103f2130472682b08d7f0adc1b78f7d2b362c6435a81690c9e0cdc874423984721afc021812e8bdb22bc04c435186a2566c1d8435186a219e4a49874486a312a415b836f06a20564488856086a30adc1b78f7d06a2038c03285ed0e461eec32785050a4a44d2391c36f00ca3df409687770f76193c282852521b6124c0a684da8bdb0adc1b7891086a30adc1f994731efa0d44261852d03fa1e4442d89f309710d46188849b0f7607f43c8885b06a21b5ca2485ec86a312b441188590f1e07f215bc2b7046d0c163a08c44856f0adc04e42d3860a455a15bc3e1275a0e241a882b7077a173c391874305a61d863b087672b0a30a23b3c6390c6e2f123b0cc27179618f462042d387c257d47be857b025a04ac484803f0152122c87a864f05a51c8e9d683bd1efa0f84afa8211022a0ec424984ad108a136a2e7c6930c9513061f084c089b3082426c441f84de107c2e7437f8c060dfa369d3312a791b3e2fb94b68d8f06a40ce90bc8d573ecc0cc8fc08d132fac0a486888ce7) (q (ReplayFast.packedGroup 6 0x10043a482e70afe143c295922702224edc2784111a3ce10d43b3811102524024055848504961b4c9284767808a1dd492893f5132e4a223adc49d001e005c06480eb013204a2167c2cf09511d5e28a820a849f0f8407886350cd64b64127942b05650b3e3dc864b059e47e239fc1ff07611c8e32587b923f1115e35a845685330a642b8471b8e7e572a2e4c0770b911c6634582c28a47098c1f092cf0a451c5613082cb0f5112662d990ed1c310e3e103820d14ee0e3c24c470b82e6161a383cb77101a2dd21bec37d180d133e312862088db133c23641f783ee2faa236c80d1fd505de0bb9093213a11b4853417782ee4244059909e82ef05dc48090948deb225416b46d1803a0aea02dc05b0d811966a6985ec831b399c0c646279fe61e047ff45f78f023ff2248c0f907d70fac37a84908aab15ec2aa94e328e11556a22939a87f753641fd42f58da21b2c69d42198a5e08642aa4129820204a428342a98c4e0bd42fb82a90cb10f3e1e7915d0e0e110c8ad4707879e4574487807922b21f448af4705833a01921fdd4b306a90f3e1e7915f07f63c5c7e143fb879e457c4cb808322b2456ca0094d922c21bbc8b143cf87f63f0c1e7915b0f0254148ac43fb879e20cc8ad43cf8e0a3a6c1fd83cf00e21c1c2e4858b22c91c1e1fd950700e2148440d43fb87f61c167e1824b288245621fdc6030a564fd40e883fb22c11bd61f486f503e204ca37ac20d13710e6e1e2803b19b2034c2a9839a8de350ac9f346cf88ee3e5a040c0810ae11b1e10380648d7f15a402d8cb10d8116a6038848c8a931824aaa406faa86171c21f826100dd0a0e1dc83b71629099610482c880df171c375863d00de0994141406f8b8e1bac0378f4486fb1acc607415196ee20345bf87570abe13f426484af0a4e12fc403880b2566217c1be8b8102a22ddc2af8757095e12fc40392b31016217c1be8b810a921cf435f863716f90df6ab2837d0e3505462a4815109fa14845bb8b79101a15742578b7f0d7e18cc31b8b7d27ce199c2cb85a928551afe5bb87571e9212fa0a8c5950a9104162908162809b1a8c0e8804d020a1b541b881cb25360dbc1ad81530d7e31145968bef1802159ca8e815118691afe73385771bb62c6c5ef8bff25ba1ad442f875b0e0a1c2c36687ed17ed1a8e0e8804d020a1b54351837103964a6c1b78beb17fa2ca4620935718851aae73389d68b470e4c2d146a3820a01340e88c748cfb15dc1ec82032322303a266c20109990fae1f582190921195e86681e7208907a65bb820d137504160f481050bcf179c4d5820d1639179e100936e84ff399c13f8b288a1314241008203258d1426284820d0eae303a284c4cd0d6626fa0f1c83f041a4e52082c1e9009a07140e881cb011e078c08292e50a120ce428e841d2a12193c2dfc5bf08861e0492645bfa4da243c92145bd8af6224a28ed4e30b790c6692b890f250904160f1804d038a04141b986df0799041602681cb012210940f181c503a252542ca92e5079a1424a68864f06e61d1c19c85bf0c6a03ac07e942b2a1e0c6408285cf0bcd078e02681c503a2078c28e8f55067216541e6872b0b7b03ac9f1453b9cce05e413fc2030715078e02681c503a2078c13f427b8bf6110c13d438b9cce303213fc08f04fd078e1b6809103d201340e281d1039610947aa833903c64d1c2ca80eb01fa0f34289853b0aa650ac312890d244a19449df85cf047a0f9c1758f21074a0e9c1c582030fde2c5422c863d16550e2e6078c051782301c31e87ed07151036101840c8a3b023c02681c503a209fe9a392e51d160ce4075827e8a133a2c06083728933080458e44158fda2dda0f4c04d03e2072c2b481f307124cb40e880c925ca07a215ec393070e0af2026c0c506de013486e42f38292147a026c0c506de0db40e8849304160844179856102c6112426d804d095e0454256880d0a110bce3d2934109b61fb405d41b1a20201e4221890f220643fca2090fc81b7057417940c5838a031410583730932023c06d92c910ce13e429b8e8a81b71fac062c4150a0e0aec1b8849302ba161c0e281d10396077c1df9465036203146bf82110d8214ec2a983fd26a639d406d94a10936029c2de441586e2124c0e8809104221ad421284ad0c9e136c40687ed249908b620a822c8a17147411644498a1608b2221c4430459107e224841e8bcb0f0441a44138d8e1aaa1e6c5210825051e1e68146801b0f14006426984c609a2228c45121d5060624e818089d70d14275446f878611ba0b1c3e902c514b60cb852c85e30bc4a0e42f580c21b3a062c2f501890e3e07c81f0842716cc10940af871e02ba284c55d0f3509d61658274869b071c2844267869a099a270c34d09c1172e39e888c8b8b15a499680412351166e34c873905921f042a445158bca045226cc4d90cad133e28a822c899b26ec1018a208997283c10189b2893f27041018a28892308045ba4459965a16bc595444180e62a8a199d1d3099a132c88742dd84f2172c15082dd0f7e1ef424892bb0b350a5688491d3099e476a040c081045906f60de80e506e257d40de83c310ce057c072837128f906f62e2837108b211041998855093d047e14a81bd0d021a1c8f941138226047c7c9441f883e31fa2f6c021090a1a7a2e4c6030adf0be4a174351845a230c1bd809b06a1) (ReplayFast.packedGroup 6 0xee431b81710b5d0b6e1b2878882e319444e783b914be2164959878f122e05c436589d282e307fc03289170d8a141c29082db02e207f407193e285b7141c0ff83cd00c90b3680086d31e2e49d4a1082c7809604ba155c29713850a9e0c393ce853728f44df80bf13d509b629086e707664e5432790b484d727244e389db13564d5c4ec42658a1a0192127c3ed243908f626d880d0959005e00b8096838b243c03c91c680772d9c01d41c1a38a265c8ef416f87120172064c4930422126c22b8560814705bc03780a30192016c4de40c9814601bc13540a380de141ca3983bf057501be7bb87eb02de3ddc05180c9038a101c1f181c10b06113428a87b3047a0e4443392c908124c8c27c853700de3a2a11ec52509fe0de48db41c583821464333823d0d3650a40e285831e7a028c0648f7702de077c1e182db073219ec12792d3121a1b741bc424f8422028c06481c11eee05bc24e824f0a4a13fc032851523c61acc132423d814603240e086670b0605bc319802b0a320f0c11e9073049e094e316826d1bfe53e211ed2d31c2a19320e2c0a302de0f8c39792d31c2a1934aad41c19eee05bc38482c90146084414d8667019207040e286ed0f6e08f439c83e30cde1aba11ec32905f5071624e92c90e72178ca1540c9814608440b781c10e3e032440e820b05360f2c0e2823d0b221b5c5e285750abe12bc28186b8847b193c3dd823d054e0ebc35e82ab059908f61b18557058e46f20e2c7130d4e11c41b185cc83833ddc3f540c98422028c0b7871f06b6207410583cb0a2a124c96d84da80df4b242a985390a6a219c06483c3038207140b78195025a01cc129806f0b42199c352406f814608440b7823d064a1ac444a931f089a10f43ab806e870701dc01042fb842205bc3e381910a4a13fc03282090e720b2438488e50e59028eaeb816f007213fc29280a303221f1c3db8379222909c690883ed23a1028e01c816f0a4a09c41f186791eee1fac05183831166034c27588ad0f3d09c61f487eb01a605bc3568525014613ac28788ad095905be108816f04e206f417d820a8737131425f81430a6225240f742fb87960bec1d8816f0b3604cc0b782fb076209c41cd8581080a4b2427e855309b657ac25a8cef0a29166e3fd813287370d6c46d87b685f709c40f287ea84e305bc1ef871a82df3ddc766837302de019417d82710762080c2cd427185f6082c1d684930796161c26d82e50c9e1eec8de839b0e1a27cc42c885f0fa61f24138811482df1eec327816f032e3b341ba865e866710cc3258000853306f45b38065062206f45b386c6837b141c14c81bd02ba437214ac33305291e6e1bd87688de712b408a82110de6155a3cac0710246121434d811f184e1e543cd80792496536400080990d461bdc1e3479b984e20346184795919e494a3c9c69b023e12a23c8c791132e1e049374791a4a6020c92044a5894a2554613478d84020d02266c78d137d11e63f681e884fb11e413e8bc488430e1ca0c4215807a1082017c02f042a530a0f4c4cd03d11e361018c0e8f13142c3c3c6b512091e1693e878124c91df63be878110663fba3bed24104963fea2e6c7b1058e1bcc2e64777825a04441fc8077090a0dfca17475b8eb63f9c4198f17243a5104916407f9e2e01fa3bacf9508ee3fea3b5cfad01063ea23b4c7690496265c7f147699fba3c5c903475b9fce092c908407f80fe0084273819d0e0f092c88f41f58ad207d236dcc0718122c741e48be08943128458e8be118224e4460446d38da61e044198ff48da7400412592468d9f080c5ce467d83861b6c996463b8496402a2fbc6cb2aca4d3c38145eb84062caa2e6d5eb1b1905d60ba8b608b3b4a6403c928a8b0b303c602863d178114ae0c787e7046d1196125822f2495105696a8323112a18820abc07701d611fc0b0802702ae16121fcc3f9248620cc7f843f9849617da1ebc1dd0ea6063a17ac2f50fbd0f1e2ce847706850d061e38b150c760fe219ecc0f0f5a0cf4636416b82d606a40cc8fbc82d705ac85d433d8c721f3c61342a18d9e402a122c0e70ad205a4032822f03520912133cf172511091678b824b21ae4cc4865421b8436494412590088437243c1178ff483b30e1c85541b183fe08245bb4189a5aa1882088c3452a1204ba073cf7d01ce04440f541298f121e34405886525823b143838b77082a1312073c129022214d429b83290a420db47aa81870b9a13cc0ec818903b60ce45388595013e03f4075814300c2095c3a34061a7c6505407c85390a6a4fccaba865d0316018407383ed181e2c745e08c0506fa17aa073c3d7210e02cc845406183f206c4150806101ce1df43d782448317062c0fc907f121e42020c5d10d00f2442a0c4c1290a42061c29b853506da13cc0ed8a7100e253b20c0c2010406133433e8a28825304447be87ea822315a40c08f7d0a1e14ac20087490222188c23241118ad2086c7be86d30302143c29582e70ed210043b581290e92479c29e8111067a1b8436c8341031218d428a418981a623b413341118da615a410d8f7d030214ac1ad83c30a6a14dc27a818b031213e43ad811110f11dae3a492508ed30f0c6eb87531cdd1d9e926816524911b4e2b48f7d080215a47be81810f6e143c29588e8843715a40c080650a0e086c7be820a82530b2440686ea8223))))) (q (q (q (ReplayFast.packedGroup 6 0x7401680d700ea0074108802d03ca159c04288630ebe216495980a310ea050c05080bf0eba185c4228724817f54fc18240a3817e0f94a9f86168143007406b83bb005a0794062850703fe01941b892e70722150c2a281c7025a04bc0529518810b00b41089405060e164400e802d01ae01d60ae80ce805b028439480a1005a007410880d70762126c03a808502e6031428383072a7e21c43cb81fd01c657c42c840a1805a007410880d70762126c03a80850aee32ca042c0c50a0e1d540c285632892034c3ae946511ee1c9203ac01d0b0e2164959953f093500b61d88065003a035c03a815d0422028442c886110c64acc3fe87dd005901d60ae8882805b007406b815d09360efc10889172a7e092430b87550abe1acc31e880d0fda0e6a00ec0751efa055431980c500ea141c02c855701460214108801d07621d6442c92b3005a076c347402d8762031428380590aae0f54105956503fe1a9c0168064803b0214051807502aa0844062850700b20f6c987801d0d2601940938859022a57d41ad83bf0aae0f5430e83b704c21f4c171863300560324009857f04a60e920aac0a3018a01d428380590aae0f5404281550762124c0ed820b0c0e1d9405f80cf005a1be41e48716841707fc032802d0416156c976871084174bb438941db87aa0fbc1f2855b07ed05560518075010a00740328493024e21649598211095a126c2b18ae50ca21e4c30a82da824f0844050c56d056d01d603a820a810b0314283806f010a095c06285071efa049a042c257010a0f6c97480c50a0e01940ff83b101a65194097800d1085021612b80750f6e1bb43a48075018a303c34c81ff07620f1428380d30d6a19e466c81ef0592193c2a981430a2e131c83284510f0d01d60518085093500a603a8028810b0fa4390874901421a7c35086510c6602140ed815510b102161f480c50e421d2428380a104fa0fa404287ea84fb1a840968659025d02861f48721014204cc10183b104fa0216062850701ae1274042427d818a141c35680d7093a1eec327877683b708441d6871d0abe082439340a187d21c843a480d704fa3c0478180a101ce0a148ee8435288218840ed85d323ce220434e42858f0220cc8e895051fb502861f48749014109f61f48721018a141c3a4890b04fa00e43ab427d841215c206bc0d7056215c20c2c617060e1d5206bc185018a141c01c80d6830b03142838039121a061437982110e72102c37594350b8d09ce23984772091096e3c091ce84af0314181417ba842042e02282c681cb1974714848c818b0aec07280f9077e02040bd847d024203143dd864f275a042c7ec806b022e4f3481c40c581ca0204090836f0f76193c0628fd8837b193c7ec417b81f206f2040c17b01f2020402d847c810305ec07c81bd077e0204090802d0926084426d81530c9e161c2af9353093651cc12b417b81f215a4103817b00c906de0db854c84af12a43118e6723d908e621180208457089c25289d683b7243c8e8418b87d6273a0b7d11f03f242520b6c02d02da039ca4a416d805a148409b818702da076c53887c529da15a40f8803b077e4cba0b6c13706de07c42f34137805a1484a4a80e70222193c09b804d02da054c1e1416d831e185432781530ece092c80341378afe00b42908187292a0f3436f818b0dc21b6407392e52bb61024364859503b629c4048814302da007c09b816e8317105c02c95750a2505be08885530d9201741c3839307b6144c0b780b10246037c0458309031604a632781530b3a08ac6078b1d025221d2115c3ed0fde11cc906416f870e193c088812b0b46121411c810f0d2e054c107816f162a080c5e0420f838a07020b7c16f207e09dc8b7416fa0ae0fb413b8273181e2c741428c04821f193c34d8621021e046c0b782d307da243c41f822b0c5d05be5e283c707da2f0208dc5fb115a2f12087c3cf0176043c8e2827d206d043e487864f239a1bfc8da40bba3c2243c8e4402d8176437401c8401005a1d2448580d6805b00b405d810f009a43740478401030e01741c9816f023655420b7c3391eaa021208dc02d01764374200803901ae1d240878091011e048c33b93b9023602a441480de8237061c016804d06aa02ec08790dd011e01741ca8013080215fc24584ed01ce0212087d0dd011e0e6417683392aa213e43f540d78e96042439140bb805a01340c383db02de1b44283402d81760ebc3dd864f0176141c090802d06de0f6c0c38fd903a61eec3278507024205741fa80d7021e40e205dc02d02ba0dbc0c3825722e2074c217812e805b02ec2008749030e1324194811b06da073c32790dd0f7603e4874914d005a406a08dc0bb08021d24009818721ba046c3f2825b05ce039c3f482e1072a04b417c86d2823702ec27284010e92061c0e987530da502ee08d818703b64d041b6836f21ba00e405d80a1041e042448585148237061c22681da810b0134042811a82df023c02c816f22e111361b790dd087b1d340378748880f188428f876e880b08bc221890f1fd10f2e90a950524050f0e117890f1fe10ebe7be90dc86cb2034926432593ae273c31b817103ca141c19289c301ba192c05f90610e82276a192c17113b633b428341718772273c2b2850702e2275c3a180cf27e60dc42ca852113a64e5431842fb86de4fca0b8c9cf0aca) (ReplayFast.packedGroup 6 0x147400642bf8b8a003215dc5cb00190ade9e2800c856326dc00642ada7360032153c67300190a4e1e6800c850b55bc006427585aa0032131c6c900190986218800c84bf4b940064257882e0032129c51300190926201800c845308a4006423d8e6e003211ac6d5001908ae374800c842716e400642118e6a0032105cc75001907f62f7800c83df35b400641e5869a00320dcc1b90019076e18a800c83ab4a6c00641bb8ec600320dbcb67001906d63ea800c835f20bc00641a5870200320c2d5390019057eaa7800c82bb33340064159a9aa00320aad3e3001904ee996800c826b4d1c0064127a67a0032092c579001904562c4800c821b148400641098af6003207bc73d0019036e2be800c81af1d0c00640d38e820032067c595001903362c9800c8193163c00640c58b1a003205fc58b001902f62b4800c8157243c0888079012648fa050c90f2405024e0068595282a4f12043c1d7009a075201dc7190c1500e611792828047008c12589972021008e92c8f171fe50076085802080330ecc1994015801a15a41e281f3001a005401183c504c600641f087a7126500660068ccd0076008c1e28f4d003a098ca1185a1078a3d9c25b4015801a333401d801506f6006401193d7078a3d3400e839d072e57041a9942300ca4b440f18e9280470034666803b100600e200cc00d078a15a40f9800d199a00ec401800d1266003400e8ccd00760f140ef8011003212cc09a8023001a15e4307861109f5008ea1180130a4500760068ccd007601940068ccd0076007400a83750142024c01181af113a02aa011c00d199a00ec00e801506ea19840508093017a008c0da800d003a333401d8087262d02f60068ccd0076007400a83750cc2028404983c503be1d1c2be85b700460d1c0c8813b163e4c62055ceeb034a06ec0d38fc08147540c00640a1801a15a4050800d199a00ec00e801506ea198404983c504c6193c00988d10ed2505415f800d0ad2077c29381e305f20fe2050d3e70019024e0068ccd00760f142b4809303e5021688f925909aa48fa03ad3c3001900e600683c52a05007600683c50ad200740f94033894a08ac4e7402d8f16003200ec00d003a03543c5401d801a333401d93cf001a0054666803b06f6077c1f083c50039008e0db9592803b0d3c1ce8522802b00341e2826303be4a6c41783dd055a033406a8023021a00b4a0f9381002a120400e94af06b20bb407b402d801a14cc1e2826300461f5c41780d529be333401d80652536077ca80833b1af23a4c103939480470034a6f8ccd00760dda00ec00d199a00ec2b481df0af217040098550801b00340118033003a0bda011c2b10045003601c807507c600cc0168023032e031428380d3010a0164afa946511de0034a5a839901421b7c45e93b90bf20a9c020812e814300cc3dd8023032e4f5c2928505226a05642b0408580ea00cc0118197003a1d34427864f0f761494282929280eb00cc0118197003a01d41ba80bc80eb00b41ef92e90066008c0cb83768067008c0cb801d014200cc05580c900ea00cc0508023032e007442780a280eb0314283802d00ea021406980d7084e00cc00e80a101561d2c11e91d0810b02141ad80330142008c0cb801d0952136405580bf095a028c31b8563109e47e43f093ef081610fc32a8558817f00cc00e80a10156008c0cb80c8810b03142838033087901d63f58033806600b41e08023032e0074320839300ea0a4c042831328ca146a042c085005901d60628507005a034c01c4033805a008c062850700ea02fc0118197018a141c7be93eb019e00b400e80330a02005498b806d024900ce016838d003a0f7c05f8f7d010a008c0cb81910b024facae583c1046a03ec18682131d2e00cc19f867127e102fe0628507005a008c03a802d0782008c7be8085007207bca5a870b042202fc00e87cd0f9644f206bc02d0782007414b87e3063e22c2067c02d018a03f428340a1805a031428395570046065c0508599061e035a050c02d018a141caab80a0805b00743dc80bf003a12a401687450c960b0c8fc40a187ba0074320402d805a02fc00e86750c961e4a016c02d00730ec40ff8022805b00b408a80bf003a12a43dc864b007247e48f4874507be57d42ab87930e56000437791f50c9e0c5c26d84ad042251942ae88528073007425482cb0aad00b600e874d059d008e2b880c50a0e00e400e864b0f7200b4011801d021200b60168065003a0284973815f07be0ea4af340a1803a01940ae864b0f7202fc32787bb0f964a62016c571003a1facaae83b10fd60314283815d005a016406786070c2e1b5c38683b901b60f449ab82e510b20f9405087d2819f124c3f5802d018a141c02c8587005a1fac10882e507620074254882110b21c341da80c50a0e0f449ab87d30936028612f80ce805b0ec43f580a102ba04542ab82610b0e124c016821081431fac2ab815d003a12a41b7856b022a124c10880a10d6a18e49d340cf81e219d495240c9803a1d343db8379238102fe00e8622814700743a680ab09fe1fe2050c0c50a0e0274108801d095202143a2811507be0fd41dd849306ba09d42c380590aad021600e94e725d101d6069873e80df22d49d7401d818a141c037801c805b0ee438682c4803b0074108802d00ea1d541fb953f10d6216ca02872880eb)) (q (ReplayFast.packedGroup 6 0x1a241138930817703bc2b74095885a01c419a800f01320be43fa406180c2035c05d862320ee063c04a809a8177057c03080d7116a188c515864b01a641dc12a82fd021204d40aa818f012a03bc091825d0176039c0c780990366010c280815281cf063c19a825f09ea1b94073815282bf018406b90770c46005a030c0610c4601840f880bd02bd07c60f8820f04c907c60309077012b063c00b808700e222d4a174061841e41dc34b80f7042e005c2168095001e07c4360835700c1025600b8071012a3c9400882bf04c9083e1078217011a086603a81ea841f083c046806500ea0832107c06f041d085e34b820e80c3061c0c5806103d22034927420fa0ee063a106c49704610806aef920283f7042c72841f7932e45d207fc0ff234107b69249183214e00d623a803481ff265c2f880ff2125075e821899720a506962cb81a4802f005c16d41cb880a04a60948feb0f023fda0e2d5070ca604b20dfc2090679061e365810e82ef08641d941299066092c91e410f893e08341008b8081971e34219401f831607a4406801e818b0c9c95e8246803f193c23c81e32499003e007810d05620134092801f0167179c162818d0d55003e086818705620134092801f001e02cc9248033058a11e2059c10d0166049400f8df7021a02cc0c38087009a049400f80c529fe180ca76803f01950316086812504be061c02684f109e650a40df92430646054a007c10d0166061c04381250562013400f816d001e025ca7693ff00860314087823f006611cc162818a821f0ac40868087024a007c00793ff009a180c065c0cf0c46505420a8621058a231408740c5819e097c09284f101960712059c187009a0434092806d291201c4aaf816d0a6e03140598129039605da059c61502ee075c05981f92235075e0fc9126838b48fc93590d3209a12ec0f38b22830f0494086801f030e104402681c524260f2ca0086fb24310716a828125021a007c0c38045038a003ca5388112955072e0fc9128838b1c04092810d003e061ca82926b28021bf49364187808a53fa094c1290c450586346868b2505046e14b811a825313dc300812501ee12c200bc0790886243c91f400f801e005a064d205132e487a049c0c90c061884064810d024a024c026807125aa007ca764093821a17542eb80a10562024a064c0c9021a049412f80cf09e2032e300862301ee133a064c10d030e097caaf40bb863201e44cb924c8157193c41f80a18786401c125924c810f0434067806f010e417c086818f037e0a4ca5680a1021a097c0928087037e13cc149860d03960b1411a816d0c4a3e0437240a1856202844aa849081430494086818f003e0ac44e781e90a1211e41b24087821a033c0378087021a033c050804d14e2049400f82b1295a097406b80f7266a07a409080ab138226d44df8913136502ae24f81810d9a132a043c0a1009a04340eb894f019e01bc05585bf010e1bfc16d40ab89de0b5a050d077021a033c0c7806f8d2e01ba049c37d0bd6080c3a8408d8212007a043c2e108860282030c4490fda1b3c6a7401f8126007c030812b0222098c055804d0122023c04680eb067220447aa80870c9e09fc0a98318814f183437a408d86ae029a043c0610126007c09584850d360614064811104c602ac026808f010e02341fe80a78dea50ba046c485009a023c1ab94ad02da21a4075820f02c2054c04680a707da21fc30c8c0f17e24d5c60840a7a46a4674914874f2419023682b903e80c3007c095825f01260244a83860301d605b4408862309ea0614267401f819e085ca0a808f0126085ca71816d019e097c048801f102213d49e88087028609640268301016203242a9811104c602ac03086930252071412882d880c3023c049821729c6097c048801f102213d436280cf011a096432880c90aa6098c05580610fde17ac0fb8637075a080c22c4061981e30346028b1d182218dc20c401f819e085c0538695030a023c04994e302da519c31a80cb009a0c0413180ab003e4cd484781fb00c2303c6028bc117e2169c60840618406121c58b401f814e0134180808f0126085ca7180ab04c6007c0b694670c6a06141f380cf0d2a032406585cf013e182432885530a7a0444a4793bf277a021c24c90ad02860e9c03081ed0b0a02ec2f541ed8b3a1164101837c817716143f7835f08e618f48da82df2331007e0678217014e1a5400f801304be095c049804d03da193c22f8086814f085c06580a70126023ca71816d28ce02c40888263015602ec2cf8252847f4a0c48792528177033c2e78761017610346078c0d17822f4c38a8b1c842f013418081548157024c0268091011e0b1404e80d304be02ac45a864b285e4ba412a80fd10220bf419c8e8b02aa048c15e40ab84ae013404e80d3058a024c04880ab2a2e4ba412a83010196108424793d504b208fa055c263009a056416280930122023c055830101be0b0c053816d02aa0274069821709c64f5477386bb05ad02ae088812b0f2a121408f8c2712421fb445640938156044404982da85c3484c3c0920485b70b6c91e808324910b6e3c0899724d502ae22180aa801b0bec006426d84da0032122c24500190186030800c85ab19f400641f583ea0032082c10500190b4e35f800c859f1bc400642c98aaa0032163c5bd00190b169f9800c8587) (q (ReplayFast.packedGroup 6 0x4ac054803f004e14fc002801d01be00ac032810d039a071ca1781411d1623042d083890c3500ae246812d00e204ac01f819701310076008848d025a01c4a6c9487010d004600e8011000a044431187610f21004600e80bf0026004424187610055014e02980648023017c00e80eb01de02fc00280130a9620dc2e4815f0b4201840088429010e037c09787610f29021e08a80bf075253c40f94061817e004c2a580ef08c1017e0778115017e004c02f85470a9604e42a0848880bf1d4c00e80bf000a004c02f883d0246073424180650c461e440df81ff035e0d0202fc75301d603bc0978047004e0784223401d81d603bc05f8005002616c402f802700c200743a98452803b0014077806100be007407580270b6202fc0098087015a109c22d8444815b05142934087800a018402f85b1022a02fc0098197021a074c212815b010e1084311811f004252cc2418837027e008c39d835905e9021e311812f05160a1c0ae80bf000a004c08f8021184e52cc241813f074a0fc40bc844f029e203429d80f91fda49548d18841238d01860ae8123052e0d242138623023e309c877810d03a2073497481790a76113c406865680bf0044112401d81de16c407580bf0026009c09e848327f6188c2758020800b001402f806f003a394403088b52a824fec010401d80be00140308115116a188caa0801d267200842ee94c50c890076002806100be021c45a95410c46192c1de81fb003a03440208043116208cc2ed81530419021e02f800500c2021c0e39077088a22d4aa0401d80be001400e8060810f017c0028061010e02b400ec8b500de550400e40ad810e017c0028061015a417ca5f8444815b017c03080bf04ca21dc3254087807e02b202fc00501ae1a5c349805700be41dc010806d010e23fc79280fd82760992043d077004212340918087015b0044045c2bf03d5021e83b93f9004101fe03080570a4d017e0308005297e015e319802b01ee1a5c06b800500c202fc00980870386071c83b80212a824e74a47877f081e008c43b8483025a061c360400580c2001406b869701ee1a4c83b807f00ca021c02b86c100be074404580ac81d3016c0c340e782ee49944cb929e815b07340e8805b012a52cca6c92af06aa0c8c1d1844b02a604848fe40958a120832045c64f280e225446983352749017e002806100fe019404380570d82016c83b80f70d2e035c04581d300be52b4327802306da05da045c05b07463c1406c804727660b2202fc0870d2e1b0402d8633005603dc06b80bf09fa004c0e9805f01160db437381770045022e1ad80870d82016c07b80d703c6061c08785732ac5017e0e9808b06da20fc02f408b8dce207c011405f8042016c045805f02bd022e08189b51452303c9768a0080bf008402d860d030e008a02bc06100fe019400280870c6600ac07b80d7022a02fc009805f29662074204942f0efe2254306815d01fa022c097812d00ae02c40688291051e055ca4181050db5022e0ae81d1039a02441aa83e7011604142508c0e81170f04126405f80c201fc0328005010e41dc34980f70d2e035c009802103a207340488095041a022c41f8323051a106c19086e705d6017a045c08f039a07440438633005603dc08a80bf01161b9c0a480e70dc607942d98e790672238405684e081cf1dfc307815d08aa106c0b1408b839a07443498697022a02fc073815300bf024404783230cb60a340458e690836184c1c8805f01d25262073c08f010e39e41cf815d067223840b180ad05d253d204ac08f039a0744319802b01ee035c2ed94ad0c9e501c44a86bb05121fc41e08e1906aa24341f3407fa0ee001434b80d700c2045405f807f01ce02541048c0f02863514359820d0bb652b4416414380fe001406b8061017e1a5c349907701ce0824607809509fa18cc0a1815d280e083441f830b03e9083610689970f0249c2106d2430106495a0a1c56303621acc835880d10be218440587fd098a12fc0a18531041a11ea107d1c70106470a04ac6330056004c17c843501290836106819908ea083a106c4750327446c041911e81cf1e0c030407f80c2065c03f852681773edc4cb8fba80ff001406b819704ca1a5c83b8061002602fc3498633005602ec0738021048210dc23582b30c9e078c03f80f1a01e265c7f840e78082509c42385a88177065c1328197045204ec43b86c30326078c05d90cf04963ec205dc1a903323efa002d0770176018408a94c5006603e403780210c9609bc0ae86450bbe00140738123041a0fa40788083132e41048b981f12386293415a420d841a019473383aa841b043429d40e7800a02ec019864b02ba1234a7080f10e8e19b429d400581760184019864b145603f40ae806f000a04ac24694e10162039c032820d01e3034c12a93ee81cf008408681cd06723a2ca5780c1020a18fc36d80d30895001605d8061022a5314019864b0c8a176c2ef815d00de0084091800500ca02440e881cd0bca041415e815325d2130c8714005806602ec030806f0042048c07880ef022a531432586450bbe057413780f9041a034c9f782270a02039c87090c32046433400290d2844f521c0104217a23607e4848420fa19a020c86440bb916a02ea0f8c6810d1a472a0afc0770add02ee03080bf0c66004c019802b0176025604a812c81cf) (ReplayFast.packedGroup 6 0xdf41fc403b82f604340e280d1000e12ac1f6812f025a02940588029058a070c0c182d502fe009c02484150db500a63118007007645c41ed805907120444014808f038e017201dc111000e00740868029039a071c1fd820f0076048c09d853b240e195c1f68b1c807705bc041821680530434097812d004252cc03b942f0c1a0d5433488b50ec200e2003c10d03a204bc09680b1022201cc03a803b0c460db40108077090a0424008942f01de22d40038028807701d4039811103a204b40868623004201dc2428109002250bc45a860d0076008c39980b481db1b1415d852e80eb0744088810d01be07140398075036e0db436980f70dce117404340df825a008413e84850113001434d40758222074408681c501be1b4a039c11103a204b4086836f00e6035c09485ec80e70444096810d0c46008403b8485285e049c45a860d000e0bd401140618896008a014c10d02c6113c1248beb0792356a00ec135021a040c00e89970f0210440148791004247540e8868b242a309c1f682c5180900a609a810d020600741258781082204dc044812f01a21a2c6138029039e3ea4030841100ea01246c180fb272e188404383f906da17fc25e82bb08cd018601481cf0f02040c086801d026a0224125841100c22f1407f8165285900a609a87810206043400e813708220224068868b184e092c07c8fdf058a0fb46a2822d00523f14030817c805304d43c08103021a007409b8411011203443458c27058a092c7ef83ed1a8e04bc09680a51bce012403981d31f7203b444c832b00523f22076c7810206043400e8135011204b409780a5026e1044068868b184e0b141258fdf07da351c024807300ea101a071d4150da501ce6a280e300e6009c0bf83ff113102260e881c702b202248848f43222502260e88159039a043404485d525aa04e409e81d102b2188c04881c7039a023c08680ed05e603dc0fe841d022a4762076c3550fca4c9c05183e1083a07e414080ed214504f666788991a4e0d8c35b921882730ca402a8e15027102260e881590c46071c08686210a3e101c2ff86050576022409cc139065e0cac8d54139aa9a466a044c8991a5e349c69480891a5904de01c91d703a2485c0ac8f42826b0434081801d0f0211cc23a8039209e071c091912b03f2428200ec997038a52cc20494e3285e1a6c08f85ad0b42309c0d1801d08e620348d88cbd252d04c6a8394e30d3d040e0028997049610440868103202604a60e286d282070014086810302520cd448e88b48253265c3c09274822b093c6024103800a04340e290b7054d03fe0968007007211cc07f8021090a3b2a07fc781021a037c0e282cc81df02f406640df817e004c09680df0c064fb4329810d02be01940ef81691ca9037e0bd864f02a60fe2068c0d10f02092c7e940d19fa220cc8e14007800e4ff401dc11f025a12140888020800f5424068800727fa1e4408f807129c600ec05f801311010346a8493fd023e1a2c3438ef1238e00ec7778781017e4754038888129c500e6068803926621df2068c03901a23fec041900a81a33c5c419926e815b52140ee4039815a00e44cb863a815b00e406f80d1015a243c80280bf202d037e1258df481a304d49f680070b9202b47de81f91f3902b612580398072037c23280d124a64fb405680df01a2494c329909708ca4fb40fc9120815b0434056806480731f9c06f80d1086a00e4aa0875301924cc486f819b227500e6998803881bf03447f793312015034678b8fef01a201e480240d18fce139c3a9816b0193019408687e6815b44840ce8fee815702ac0418997219102ae8698781219902a604192448143020c78b8ffe810f189c1258833248901f6327814d041901d621385d9004101867e98ffb04f23f1201ac37b10620de2005c11100c2188c005818f011a142c032400b831e002c03081c1006a048c03a80ce806b429c4cb9092801700d40054075800a058403e403580ea02a400b8071011a43ba005c00b048602a403a801700e200d404680e30232028203ec8ad184d01d6071812c806b038c09680a9006a010403c890f011a019409a81a1017a038488f403580f2243c0468065015206b4866400b81c6002c01a807d011a01944878443233e01d404381ad2181021e020864701c246640d390fc80fb243c1178fc6806b04b404687f50ef5002e05580e301f201f44cb812d011a019405491af038217cc03a9183007a002c90f803520a600fc043819f01c244ba005c5f32306088430880712b5a4c1486b80992b1244bc01f829f0262002c82940358ba209dc01a407d8156038c8d0812d0c2201f48e280f9011a02b4924868d0be645d404c9589007e0a7c3249042815b02343bd9327007e536a055c0170153018431140a181f2075c05481c104ee028405489970ba207b2054c1f72305028607f924880c301840c780a9011a0192030c075019e1a5c050806501ae142c0308129038a04d40d8823108da20340d4819d048a432c44b911c8143033c06b8185011a072c0e281650562024c09b80a10156080c0ba86b507e623ac4898b588153033c0c7801700e2065c002869b090a1fda043c0c90356435c4cb90ca80c3095c0678695056e01c4301951f0cca01d41d0811a80bf1e04892402b91861e6a00ec473132e47a2008c011091a04b40388115091e)))) (q (q (ReplayFast.packedGroup 6 0xe8401f82c8803f007c115801f1bae0434998805501ee002c21281b929f60c7410887310375015600f84231bae4cc40b6810d0c4a0c7416b80d700aa01441b94055803e375c998810d02da108c312831d01ae542483b8039001601544aa818a80ab273c4e1863d0999007e086801f031e015400b401f821a082c158800b0126007a02ac42d001d00ee0a4823d1c290036086800700b613f4360805500fe0984048803b0c2a0034284810f07b217da006c03b00fe098402a810d00b2194c003805b2862036408093ed01221b0400682c506e217d4111826d02ca4e54177403b821a015403f82610122065c0648059010e003401d409182124f94333860d1d0d021e216810d000e1b0402d80e9031607a40878573028e06040a8407f80aa065c064842d021a001c36080130212016402d84fd01ae03dc05f807f01d200e404380230c1a1b8ca1786a901b2062c0f4810f281612bc2ae870f0ae6154426b8463102d021e07b80d70d82042427e86150ca65054284848f031607a4087870308c612bc2ae870f0ae60e1202ac10d000e1b0402c805b00aa4cc404880d701ee03a404391870a120fe2048c05900aa022699886d280ab0164003802120ee0d1404480831e2e01543ba89ce811300e404482a128d63e5a044c11d1066273c23b904c80b3542404480f703a20b14086800700b60164a6c81492612025408680f705e501660868089000e01fc07b81d1058a1eac0e3805b0122028435880e92a1213f40008059248a476c90d847302420fb450f405981061e0412d8703241e448c79c80590242212c42684d309a228844e7880906950286086805b03a2071c048950901421e1407487aa8143043402d85088123542419a83fb2a0e225428480e681130744086808929b20cd4a8388cc8113024400381d1058a022408695090f56016c07481e90316203493440898122001c086805b02924c249ba81d1058a14240444091812253649f240918cce0a9a047d28110664072045d275132e491a044d2670f0249fa042c19f0ed101f6239919924160aa48434073932e44fa034c0690325017e02f912c80d3265c3c0912880c7081c53b404f8a06291419289ba805300a41158029298e013c27380630ea601a4086805d084e179c157833680d31dac039883321a5013e02e86c10a4e018c01487e7009e531c211814900d203a4006803280f7042424440739e2e1daa027c06301b60f8c02784e7291e152439d404f80c601740148073021a09d4212804b009e03f2039c05d0052531c213852700b607240e18dd7064602cc0a982d080d30284808883324e5018e014842500c604349f5406380520654212405d8052531c1a2812e8053018c01084e700d20174014852680d3018c010939d081e139ca59948f0476008c02e81090a9204b40098483089602fc3994063838e4fe402181b3097213047a084e700c612e49fc803f0115018e055806503aa0abc288406198861b345fe405da672008427394a500ba0b14019405d8042139c3d5939d291e55542d585a10046018410e805d01d201ea030c02109ce064402d85e680bb139c0bf852680af02ec78b870680ab020c08b8f948093491c041925a806304b40958071023100be315864c803b01cc3c0899724290046a6786050311001e086801d000e00a4008817b038a00bc1628031039a0154a37805700920174a0a827080bb0aec2254049809217fc076405782f6483c02b805987da473a02bc2c50cf203e402485e90bfe18049319245234a01a48e782a32715012631093f50bb24b5402c4031800e00bc162810d002207140bd802901a212ac1f6803128de021a018c0e301d900be3118011822200bc047810d002200c4a718089026100c60038011058a00a400e810d041e017401880f71da100c6373852f01524962008c02f039a001c00e810d009200440918031041e1e443458c2708ee411404190408063043400e8007005200bc0e680490022048c048808f29665364a718795023e309c23b834304e62ff419690308023043400e8007005200bc0e681c70092023c01894e300220b3a018c0f9041e1e4402e868b006201f446f806080631b9c17a909b24b200c492240498092015a030c38b02dd015e00288b504c20cd41564049824604ec002809d0a76496a017c029021a04b40178111004200ec03b94e3285e18340088e06805f04b40cb80f904fa03dc373803b084e042c728869b0072121415c844b014246347e591ef005e404201dc6e700c100a601d800700520434024808501be07340e383fb00ae14dc29c80c1058e0ce202bc10d010a037c0e383fb039a0424048808f0026033402b869b0146048c03182f129c2393ca4f833880c7018ca57939906a9028e066812b0012120410f855120da0d52042c10b0851012601d8029009201d608880de8093168401d8029000e007408681cd038e0cd4a8480ab041e0174039804901061bdc923924501ee0522024c2c50092176c34d86a10a52021460440498b4a0b1492b80490bbe1a6c35094af0fca106c41f4049a2ee0c8c0244073a40e020c901405d84020fb404192068077001c01482c5003a04340bd803b039a071c20385d525aa176402c8105014607f417987e480b320fc8679179241a012617f8be0807704340e2817b000e00a416280d109560fb401d84070baa) (ReplayFast.packedGroup 6 0x6e06b80590eda1a72001c00b0022082c06b801701a255040014019800e00e431e89d8802f035c49d4011801a04cc00389cb001a018a005c007001a026a004c0071cea012c21c40078032188c004800b000e0044091956880230064311800b000e035c34b80170972059408882bf00ca06c4118805b101a497423b90468017002400c86230222002c34a86d2801704b409780a5001600643118165022200241fc802f002e0a9c2cb830b00ca035c02d82b308750026009800b0032188c0178011002e180c018862100ee12142e980eb08fe1a7405f887d0b92009c004883d008e014a00cc111003600740968021090a049c00c401d8016004c0178017000e02fc00f801700ca002c0148111003a01a200dc01700ca002c00d8007017e004c014802f0222005c011801f00d1008e0058007017e004c0178017003a007e01884dd107a120a00ec199033e002c003801709720444055801d008241a4424815d041a00143c8876101ae08241be401b801600a40178111002e015c0968021090a1394011807500ca067404281990032006c7d68fd7201a52d434280f1029a3df4030401b801600a400c811100ae005c0328199010a0674010812d090a05cc088899703e23e9c5fe94b506d6053407840198222005c096801b003e00aa008c017024a0112003c0cf002e0114001804300921e0400b84e90022001c3bd91ac800f000c2748011008601243c08411011654cc8c0812501de4a04027867923ba005c07c800724f61a4401d847305ba00dc85240118006010c02484110f0200fc0089051003200f2003c781000654cc8c0841100da1de40708007018a4352027c7810822188c04540498006010c02795090091013e0018043002e54149238527099213a4934804f000e00443bd91a7065a019a027c0170006010ca8292470a4e13240368779284a469ca2f80668087005c2738044806f000c01b80170a4e0984009883d09be02f403284e900861e04828803d0356004407090d48087000c01b80170a4e0984a848013107a137c05e904b000601b402781e7164100f607c8411019e000c003878100da54cc42191dd21aa460413b87990f461dcc9b64019a0a211d49234007a43a1e049084003800e010c00c848500061a7c41c869c8007005c007800b00ca010c038803d0006188c0cc948721a2265c8724019801e010c03880190255010e00b8045002e003c001812501de010c032800b002e066402e90d48087005c01e800f000601940cc804280bb059ca43405b83621acc1b440438016010c0358781009f521c8684043a9ae0a1201ed509001d001e00780070136003e01e800f00863c5c4cb8ff500ca1d4c20940438006010c809804f0086404c3b680432026016c80093311fea00e4239805d090a041c09689ce80bb010c809869d0c45016e2168088809f181430186011f9a4004047833109aa019a021c03d0006003c382403d84364cc401e8079045e404a01ec21b2662099c804401b80d60e0a001c0cf00063f0478b824b227e4cc48924003801e0194027807129b254248928073008650c4a8f911121f6016c07c8003204e006601f80188007174401e810908ea09dc24a8801260e1dc410a80030186052c04f801b2179016e007809a809f44b402f80832a0a44fa021d1110cf21a2c342914520fa4522008c35b00860104007809d00ba0d84461801103b24552026c1cb005f003c29340198132005c04b40018212000434f81a50d3a123403d85d30a8e00bc293851f0882084c9ef4017801e002a003c017000e023200bc00105a6179a000c001001f001c00680328003003c00b808d00b60034360807f010e00048b883bd1386275c4e7864b01ba10cc027808123c20b2c2514001810e003400b808d00fe275c007804d013a1b04069805b0dce0ecc4e78019009e4794037928f27de545c00094110c6e1f6c3968a1880df1a0c33f928700de0002043c017011a01fc0268f73001e027436080d300b6021a00cc0d30dce0062043c9d91356276c97689c680ff01fc0078017011a013404e86c101a6016ca0880dd077a45c437381210fb60a54a83933480ff003c00b808d009a0274360805b001a0014a8b807f08920206065905480ff003c00b808d009a027436080d300b6021c20f828306360a74a0182a4802f0204007801700fd020611b8017801a188a007c00d0c460204a848081001e10b4086801681030204048837106de0434158823504d60434005408181220dc40908093297a02441b88121012606f400680810319024e048837102a5024608683d68033035c0ed8018810f0a6c04380b9016e2e62043c29b017231f200ac2b30029015614c8264808b149c005403ba4f21e04930401f83ea07aa006c03b001a015433c80cf003e1a8c0e582370d2e3c142138044803f003401d801f0cf2024435180868123033c329941502a9021e00f800d00ff1f9c0c7403b858a00ea022c00b04f60aaa01dc00d001600ec02a801f008a1eac224807f031e029c19a407faa0e180c10d8621000a176408d404580fe00ee043800d003e00eca8280ac807708dc02284290bc200ec16b4087803e1f9a03fc00d019e005ca0a82b680b3035c34f4055801a015401f801f0016016c06c83a10591015602a81cb0bfa08da02ac01f0016016c00580d9285e50c42d0842b031e)) (q (ReplayFast.packedGroup 4 0x1234301801b168e0f84160826904c9000e005838f00160034001801d06f5000e003800d001601940028003001e14b400880bf00264cc42e484aa802300343ad800f800e026a005c0d7000219ac34e80110ed9001600680cf01ae0862001c007132500060058003002e001400086670c52035c31085d91109002e001800501ae002c27585b4800b001c00680650006099414c80bd005a21dc1bd864f1172078c06a88a5279e0812000c0070002006400b80030212033c31080050bb20a5c12b854e8003001c00c80e5002e00340328003001619e49fa802f0c4250cc2ec8643007200049f683d309ba139400f8013001e02fc0128421018e00d42e188b9040e01f44e7401f800e000c06b83bd1e6219da000c007002e0064a19801f01ae000200fc007001a0d4400ec00700a9006600380590006002c0068019003a0154015401d8052016400680650ea601441b340198016063c212800729f6055200bc00b0b42198c00b8239086a00bc2954017800e04243008603091212349ef854729f61104a10804c8007001c00580030cc60044234877f06fe1a6c24694fb28420342008c66301ae1dfc34e4003800e00440f780dd01ae3ddc0058017000617b408089ab13b205c44ed40038022000c0f7800b0eda001c06e80d71f32001c4e780191385) (q (ReplayFast.packedGroup 3 0x1c0194001800219ac00180050c3e4c4a002c0070002000c109800d01e603d41328001017a0052001c007001a0004335800300b209940038001001203d4079866b00060164006800b000a11bc09d9463000e003403288b902260c42002c007001602f40ef8001001203cc335800300b2003400285bb28da3884010802b000e39d405784a7246d002e05e8001001203d4079866b0006016400682b306f50026006800f000e0004002800d0cd612341e98109091e11ac00180590016388406e8009045200aa005c007000219aca15800300b2002c0da8269070e0b02005c007001a0992001c007001a000433580032856) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34544 : (runProg 6 (evenMask 217) (s34544,get4 s34544 0) p34544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h40 h60 h64 h79 h80 h84 h88 h100 h102 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s34544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R Z6855 u64 64),(R u1 Z3 1)⟩,⟨(R u16 (R u15 Z779 15) 16),Z4827,(R (R Z7687 u64 64) u88 88),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5362 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z6024,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z159,(R Z4011 u100 100),(R Z7111 u88 88),Z159⟩,⟨Z1117,(R (R Z4947 u20 20) u84 84),(R Z7796 u64 64),Z1117⟩,⟨(R u103 Z2019 103),(R Z5489 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u40 Z2846 40),Z6258,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u40 Z357 40),Z4314,Z7325,(R u40 Z357 40)⟩,⟨Z1322,(R Z5041 u106 106),Z1322,Z1322⟩,⟨Z2244,(R Z5633 u106 106),Z2244,Z2244⟩,⟨(R u60 Z3072 60),(R (R Z6490 u64 64) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z542,Z4691,(R Z7538 u64 64),Z542⟩,⟨(R u29 Z1470 29),Z5147,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2420 109),(R Z5775 u100 100),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3422,Z6684,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z6889 u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4852 u106 106),Z7713,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R (R (R (R Z5383 u20 20) u84 84) u102 102) u106 106),Z1737,Z1737⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6066,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4087 u102 102),Z7140,(R u1 Z195 1)⟩,⟨Z1154,Z4967,(R Z7841 u64 64),Z1154⟩,⟨(R u40 Z2047 40),Z5527,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6360,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R Z4462 u126 126),Z7357,(R u40 (R u16 Z373 16) 40)⟩,⟨Z1356,(R (R (R Z5079 u20 20) u84 84) u102 102),Z1356,Z1356⟩,⟨Z2275,(R Z5668 u100 100),Z2275,Z2275⟩,⟨Z3211,Z6534,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z572 16),(R Z4744 u106 106),Z7590,(R u16 Z572 16)⟩,⟨(R u93 Z1497 93),(R Z5174 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),(R (R Z5809 u102 102) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z6746,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z6992,(R u65 Z63 65)⟩,⟨Z934,(R Z4884 u106 106),Z7736,Z934⟩,⟨Z1822,(R (R (R Z5413 u20 20) u84 84) u126 126),Z1822,Z1822⟩,⟨Z2764,Z6132,Z2764,Z2764⟩⟩,⟨⟨Z269,(R Z4155 u102 102),Z7217,Z269⟩,⟨(R Z1198 u88 88),(R Z4992 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,(R Z5571 u106 106),Z2158,Z2158⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6404 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z455,(R Z4547 u126 126),Z7389,Z455⟩,⟨Z1395,Z5101,Z1395,Z1395⟩,⟨(R u109 Z2319 109),(R Z5712 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3300,Z6574,Z3300,Z3300⟩⟩,⟨⟨Z594,Z4767,(R (R Z7642 u64 64) u88 88),Z594⟩,⟨(R u93 Z1531 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),Z5865,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,(R Z6778 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R Z7030 u64 64),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R Z4912 u102 102),(R Z7762 u64 64),(R u29 Z1044 29)⟩,⟨Z1838,Z5443,Z1838,Z1838⟩,⟨Z2817,Z6194,Z2817,Z2817⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4266 u20 20) u84 84),Z7279,(R Z299 u102 102)⟩,⟨(R Z1227 u20 20),(R (R Z5012 u100 100) u102 102),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2220,Z5604,Z2220,Z2220⟩,⟨Z3045,(R Z6452 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z499,(R (R Z4595 u102 102) u106 106),(R Z7509 u88 88),Z499⟩,⟨(R u60 Z1423 60),(R Z5125 u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2336 45),Z5746,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,Z6648,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4802,(R Z7668 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z5988,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,Z6832,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R Z6868 u64 64),(R u1 Z11 1)⟩,⟨(R u16 (R u15 Z783 15) 16),Z4833,Z7692,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5367 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z6034,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4035,Z7121,(R Z165 u20 20)⟩,⟨Z1128,Z4952,(R Z7822 u64 64),Z1128⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5501 u126 126),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2853,Z6272,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z361 16),(R Z4331 u100 100),(R Z7334 u88 88),(R u16 Z361 16)⟩,⟨Z1330,Z5046,Z1330,Z1330⟩,⟨Z2249,(R Z5645 u126 126),Z2249,Z2249⟩,⟨(R (R u60 Z3077 60) u64 64),Z6498,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z554,(R Z4715 u126 126),Z7552,Z554⟩,⟨(R u93 Z1485 93),(R Z5152 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2467,(R (R Z5784 u100 100) u126 126),Z2467,Z2467⟩,⟨Z3454,Z6704,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z6948,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4858,Z7720,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R (R Z5388 u20 20) u84 84) u102 102) u126 126),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2708 113),Z6078,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4108,Z7155,(R u65 Z227 65)⟩,⟨Z1167,Z4973,(R Z7847 u64 64),Z1167⟩,⟨(R u40 (R Z2054 u39 39) 40),Z5537,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨(R u113 Z2933 113),Z6368,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4506 u126 126),Z7364,(R (R Z402 u88 88) u104 104)⟩,⟨Z1360,(R (R Z5084 u20 20) u84 84),Z1360,Z1360⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5674 u102 102),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3237,Z6546,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z576 16),Z4750,Z7599,(R u16 Z576 16)⟩,⟨(R u29 Z1501 29),Z5179,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R (R Z5816 u102 102) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z6755,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z6999,(R u65 Z67 65)⟩,⟨(R Z959 u20 20),(R Z4896 u126 126),Z7748,(R Z959 u20 20)⟩,⟨Z1826,Z5426,Z1826,Z1826⟩,⟨(R Z2783 u102 102),Z6148,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z275,Z4167,Z7248,Z275⟩,⟨Z1204,Z4997,Z1204,Z1204⟩,⟨Z2189,Z5580,Z2189,Z2189⟩,⟨(R u60 Z3003 60),Z6414,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z471,(R (R Z4553 u100 100) u102 102),(R Z7394 u64 64),Z471⟩,⟨Z1402,(R Z5108 u106 106),Z1402,Z1402⟩,⟨(R u109 Z2323 109),(R Z5720 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z6582,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z601,(R (R Z4787 u20 20) u84 84),(R Z7647 u88 88),Z601⟩,⟨(R u29 Z1555 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),Z5954,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,Z6809,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,Z7054,(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z4917,(R Z7768 u64 64),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5457 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2822,Z6210,Z2822,Z2822⟩⟩,⟨⟨Z329,(R (R (R Z4276 u20 20) u84 84) u100 100),(R Z7291 u64 64),Z329⟩,⟨(R u93 Z1286 93),(R Z5017 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,(R (R Z5610 u100 100) u106 106),Z2225,Z2225⟩,⟨(R Z3049 u124 124),(R Z6460 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4607 u102 102),Z7515,(R Z508 u106 106)⟩,⟨(R Z1434 u20 20),(R Z5131 u106 106),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2359 109),(R (R (R Z5754 u100 100) u102 102) u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3355,Z6656,Z3355,Z3355⟩⟩,⟨⟨(R Z696 u13 13),Z4809,(R Z7673 u88 88),(R Z696 u13 13)⟩,⟨Z1606,(R (R Z5347 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2575,Z5996,Z2575,Z2575⟩,⟨Z3633,Z6839,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z6872,(R u65 Z21 65)⟩,⟨(R u16 (R u15 Z787 15) 16),(R Z4839 u100 100),(R Z7696 u64 64),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1712,(R (R Z5372 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z6050,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z4064,Z7128,Z178⟩,⟨Z1141,(R Z4956 u100 100),Z7830,Z1141⟩,⟨(R (R u103 Z2028 103) u104 104),Z5510,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2867,Z6280,Z2867,Z2867⟩⟩,⟨⟨Z365,Z4355,(R (R Z7342 u64 64) u88 88),Z365⟩,⟨Z1344,Z5053,Z1344,Z1344⟩,⟨Z2255,(R Z5654 u102 102),Z2255,Z2255⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6512,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z561 u79 79),Z4733,Z7559,(R Z561 u79 79)⟩,⟨(R u93 Z1489 93),(R (R Z5158 u102 102) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2484 u80 80),(R (R Z5798 u102 102) u106 106),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3462,(R Z6719 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,Z6961,(R u1 Z39 1)⟩,⟨(R Z907 u20 20),(R Z4863 u100 100),Z7725,(R Z907 u20 20)⟩,⟨Z1789,(R (R (R Z5399 u20 20) u84 84) u106 106),Z1789,Z1789⟩,⟨Z2731,Z6086,Z2731,Z2731⟩⟩,⟨⟨Z247,(R (R Z4126 u20 20) u84 84),Z7164,Z247⟩,⟨Z1187,Z4980,Z1187,Z1187⟩,⟨(R u109 Z2121 109),(R Z5545 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z6382,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),(R Z4520 u102 102),Z7378,(R u1 Z408 1)⟩,⟨Z1380,Z5090,Z1380,Z1380⟩,⟨(R u45 Z2306 45),(R Z5688 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3255,Z6554,Z3255,Z3255⟩⟩,⟨⟨Z580,Z4755,Z7618,Z580⟩,⟨(R u29 Z1506 29),(R Z5185 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),(R Z5846 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,Z6761,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7008 u64 64),(R u65 Z71 65)⟩,⟨Z980,(R Z4903 u126 126),(R Z7753 u64 64),Z980⟩,⟨(R u40 Z1830 40),(R Z5433 u100 100),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2787,Z6156,Z2787,Z2787⟩⟩,⟨⟨Z285,(R Z4183 u126 126),(R Z7256 u64 64),Z285⟩,⟨Z1211,(R Z5002 u100 100),Z1211,Z1211⟩,⟨Z2204,(R Z5591 u106 106),Z2204,Z2204⟩,⟨(R u60 Z3009 60),Z6426,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z478,(R (R Z4563 u100 100) u106 106),Z7492,Z478⟩,⟨Z1408,Z5114,Z1408,Z1408⟩,⟨(R u109 Z2328 109),(R Z5733 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R Z6598 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z611,(R (R (R Z4792 u20 20) u84 84) u106 106),(R (R Z7651 u64 64) u88 88),Z611⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5328 u20 20) u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2532 49),Z5966,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3582,(R Z6819 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,Z7085,(R u65 Z118 65)⟩,⟨Z1096,(R (R Z4938 u20 20) u84 84),Z7784,Z1096⟩,⟨(R u40 Z1928 40),(R (R Z5464 u100 100) u102 102),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u103 Z2830 103),Z6224,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4294 u20 20) u84 84),Z7310,(R u103 Z336 103)⟩,⟨(R u93 Z1299 93),(R Z5023 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2236,(R (R Z5615 u100 100) u126 126),Z2236,Z2236⟩,⟨(R u60 Z3055 60),(R Z6472 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z512,(R Z4619 u102 102),Z7520,Z512⟩,⟨Z1451,Z5137,Z1451,Z1451⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R (R Z5759 u100 100) u102 102) u126 126),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3373,Z6668,Z3373,Z3373⟩⟩,⟨⟨(R Z719 u80 80),Z4815,(R (R Z7677 u64 64) u88 88),(R Z719 u80 80)⟩,⟨Z1639,(R (R Z5352 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u49 Z2579 49),Z6008,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3642,Z6845,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,Z6881,(R u65 Z25 65)⟩,⟨(R u16 Z791 16),(R Z4847 u126 126),Z7702,(R u16 Z791 16)⟩,⟨Z1730,(R (R (R Z5377 u20 20) u84 84) u100 100),Z1730,Z1730⟩,⟨(R Z2651 u20 20),Z6058,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4080,Z7134,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1145 u88 88),Z4962,Z7834,(R Z1145 u88 88)⟩,⟨(R u40 Z2043 40),(R Z5519 u126 126),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2887 u104 104),Z6352,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u40 Z369 40),Z4402,(R Z7352 u64 64),(R u40 Z369 40)⟩,⟨Z1350,(R (R Z5075 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u60 Z2259 60),(R Z5661 u126 126),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3180 u64 64),Z6520,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z566 16),Z4739,Z7578,(R u16 Z566 16)⟩,⟨(R u93 Z1493 93),(R (R Z5163 u102 102) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z5803 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3470,(R Z6730 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R Z6979 u88 88),(R u1 Z43 1)⟩,⟨(R Z930 u84 84),(R (R Z4869 u102 102) u106 106),(R Z7731 u64 64),(R Z930 u84 84)⟩,⟨(R Z1815 u100 100),(R (R Z5407 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2749,Z6118,Z2749,Z2749⟩⟩,⟨⟨Z262,Z4148,Z7177,Z262⟩,⟨Z1194,Z4987,Z1194,Z1194⟩,⟨Z2150,(R (R Z5557 u102 102) u126 126),Z2150,Z2150⟩,⟨Z2965,Z6392,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z4532,(R Z7382 u64 64),(R u65 Z441 65)⟩,⟨Z1388,(R Z5095 u106 106),Z1388,Z1388⟩,⟨(R u109 Z2315 109),Z5701,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,Z6563,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z584 16),(R Z4759 u102 102),(R Z7637 u88 88),(R u16 Z584 16)⟩,⟨(R u29 Z1510 29),(R Z5192 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),(R Z5855 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3536,Z6770,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,Z7022,(R u1 Z90 1)⟩,⟨(R Z985 u84 84),Z4908,Z7757,(R Z985 u84 84)⟩,⟨Z1834,Z5438,Z1834,Z1834⟩,⟨(R Z2810 u39 39),Z6180,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4254 u20 20) u84 84),Z7273,(R Z295 u102 102)⟩,⟨Z1221,Z5007,Z1221,Z1221⟩,⟨Z2212,(R Z5598 u100 100),Z2212,Z2212⟩,⟨Z3041,Z6434,Z3041,Z3041⟩⟩,⟨⟨Z488,(R Z4575 u100 100),(R Z7502 u88 88),Z488⟩,⟨Z1412,(R Z5120 u106 106),Z1412,Z1412⟩,⟨(R u45 Z2332 45),Z5738,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3328,Z6634,Z3328,Z3328⟩⟩,⟨⟨Z615,(R (R (R Z4797 u20 20) u84 84) u126 126),(R Z7657 u88 88),Z615⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5335 u20 20) u84 84),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2552 113),Z5980,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3594,(R Z6826 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3986 u20 20) u84 84),Z7090,(R u65 Z128 65)⟩,⟨Z1108,(R (R (R Z4942 u20 20) u84 84) u100 100),(R Z7790 u64 64),Z1108⟩,⟨Z1943,(R Z5476 u102 102),Z1943,Z1943⟩,⟨Z2840,(R Z6246 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z353,(R (R (R Z4306 u20 20) u84 84) u126 126),Z7318,Z353⟩,⟨Z1311,(R Z5036 u106 106),Z1311,Z1311⟩,⟨Z2240,(R Z5620 u102 102),Z2240,Z2240⟩,⟨(R u60 Z3062 60),(R Z6482 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4667 u106 106) u126 126),Z7528,(R u15 Z530 15)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5142,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2409 109),(R (R Z5770 u100 100) u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3384,Z6676,Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4821,(R (R Z7681 u64 64) u88 88),(R u16 (R u15 Z729 15) 16)⟩,⟨(R Z1655 u80 80),(R (R Z5357 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),Z6016,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3649,Z6850,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,Z6863,(R u1 Z4 1)⟩,⟨(R u16 (R u15 Z780 15) 16),(R Z4828 u100 100),Z7688,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6026 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4012 u100 100),(R Z7115 u88 88),(R Z162 u20 20)⟩,⟨Z1119,(R (R Z4948 u20 20) u84 84),Z7818,Z1119⟩,⟨(R u103 Z2021 103),(R Z5490 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2847,Z6260,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z358 16),Z4318,Z7326,(R u16 Z358 16)⟩,⟨Z1323,Z5042,Z1323,Z1323⟩,⟨(R u60 Z2245 60),(R (R Z5636 u106 106) u126 126),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6492 u64 64) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z546,Z4693,Z7546,Z546⟩,⟨(R u29 Z1477 29),(R (R Z5148 u100 100) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5777 u100 100) u126 126),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3427,(R Z6688 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,Z6911,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4854,Z7715,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z5384 u20 20) u84 84) u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6068,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4088 u102 102),Z7142,(R u1 Z206 1)⟩,⟨Z1155,(R Z4969 u100 100),(R Z7842 u64 64),Z1155⟩,⟨(R u40 Z2048 40),(R Z5532 u100 100),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u49 Z2895 49),Z6362,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z380,(R Z4474 u100 100),Z7360,Z380⟩,⟨Z1357,(R (R (R Z5081 u20 20) u84 84) u106 106),Z1357,Z1357⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z5670 u100 100) u126 126),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R Z3233 u64 64),Z6536,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z573,Z4746,Z7591,Z573⟩,⟨(R u93 Z1498 93),(R (R Z5176 u106 106) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),(R Z5810 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R Z6747 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,Z6994,(R u65 Z64 65)⟩,⟨Z936,(R Z4885 u106 106),Z7738,Z936⟩,⟨(R u40 Z1823 40),(R (R Z5414 u20 20) u84 84),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2773,Z6142,Z2773,Z2773⟩⟩,⟨⟨Z270,(R Z4156 u102 102),(R Z7232 u88 88),Z270⟩,⟨(R Z1199 u88 88),(R Z4993 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,Z5572,Z2159,Z2159⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6408,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z459,(R Z4548 u126 126),Z7390,Z459⟩,⟨Z1396,Z5102,Z1396,Z1396⟩,⟨(R u109 Z2320 109),(R (R Z5715 u100 100) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,Z6576,Z3310,Z3310⟩⟩,⟨⟨Z595,(R (R Z4784 u20 20) u84 84),(R Z7643 u88 88),Z595⟩,⟨(R u93 Z1532 93),(R (R (R Z5317 u20 20) u84 84) u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R Z5868 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3550,(R Z6794 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,Z7034,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R Z4914 u106 106),Z7764,(R u93 Z1070 93)⟩,⟨Z1871,(R Z5445 u102 102),Z1871,Z1871⟩,⟨(R u103 Z2819 103),Z6196,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z300,(R (R Z4270 u20 20) u84 84),Z7280,Z300⟩,⟨Z1254,(R (R Z5014 u100 100) u106 106),Z1254,Z1254⟩,⟨Z2222,(R Z5606 u126 126),Z2222,Z2222⟩,⟨(R Z3046 u124 124),(R Z6454 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z502,(R (R Z4596 u102 102) u106 106),(R Z7510 u88 88),Z502⟩,⟨(R u60 Z1426 60),Z5126,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2337 45),(R Z5748 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3351,(R Z6651 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4803 u100 100),(R Z7670 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),(R (R (R Z5342 u20 20) u84 84) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z5990,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3616,Z6833,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z6869,(R u1 Z18 1)⟩,⟨(R u16 (R u15 Z784 15) 16),(R Z4836 u126 126),Z7693,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5368 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),Z6038,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4036,Z7122,(R Z166 u20 20)⟩,⟨Z1138,Z4953,Z7824,Z1138⟩,⟨(R (R u103 Z2025 103) u104 104),Z5502,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u40 Z2856 40),Z6274,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R Z4334 u102 102),(R Z7336 u88 88),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1333,Z5047,Z1333,Z1333⟩,⟨(R u60 Z2250 60),Z5646,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6500,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z558,(R Z4716 u126 126),Z7553,Z558⟩,⟨(R u93 Z1486 93),(R Z5153 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2473,(R (R Z5788 u100 100) u126 126),Z2473,Z2473⟩,⟨Z3456,(R Z6708 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,Z6950,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4859 u100 100) u102 102),Z7721,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5389 u20 20) u84 84) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2713 113),Z6080,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4115 u126 126),Z7156,(R u65 Z232 65)⟩,⟨Z1169,(R Z4977 u126 126),(R Z7848 u64 64),Z1169⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5538,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u113 Z2934 113),Z6376,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4515 u100 100),Z7365,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1368,(R (R (R Z5086 u20 20) u84 84) u126 126),Z1368,Z1368⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),(R Z5675 u102 102),(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨Z3242,Z6548,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4752 u20 20) u84 84),Z7603,(R u16 Z577 16)⟩,⟨(R u29 Z1502 29),(R Z5181 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R Z5839 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,Z6757,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7000 u64 64),(R u65 Z68 65)⟩,⟨(R Z960 u20 20),Z4897,Z7749,(R Z960 u20 20)⟩,⟨Z1827,Z5427,Z1827,Z1827⟩,⟨(R (R Z2784 u102 102) u126 126),Z6150,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z276,Z4171,Z7250,Z276⟩,⟨Z1205,Z4998,Z1205,Z1205⟩,⟨Z2197,Z5587,Z2197,Z2197⟩,⟨(R u60 Z3005 60),Z6416,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z472,(R (R Z4554 u100 100) u102 102),Z7395,Z472⟩,⟨Z1404,Z5109,Z1404,Z1404⟩,⟨(R u109 Z2324 109),(R Z5721 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3314 u126 126),Z6584,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z605,(R (R Z4788 u20 20) u84 84),(R Z7648 u88 88),Z605⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5323 u20 20) u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2529 49),Z5956,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,Z6812,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,Z7082,(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z4919 u126 126),Z7776,(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5459,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2823 103),Z6212,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4280 u20 20) u84 84) u102 102),Z7307,(R u103 Z330 103)⟩,⟨(R u93 Z1287 93),(R (R Z5019 u100 100) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,(R Z5611 u100 100),Z2229,Z2229⟩,⟨(R Z3050 u124 124),(R Z6466 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4608 u102 102),Z7516,(R Z509 u106 106)⟩,⟨Z1440,Z5132,Z1440,Z1440⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R Z5755 u100 100) u102 102),(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,⟨Z3357,Z6658,Z3357,Z3357⟩⟩,⟨⟨Z714,(R Z4811 u126 126),(R Z7674 u88 88),Z714⟩,⟨(R u16 Z1618 16),(R (R Z5348 u20 20) u84 84),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2576 49),Z6002,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3635,Z6841,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z6873 u64 64),(R u65 Z22 65)⟩,⟨(R u16 Z788 16),(R Z4840 u102 102),Z7698,(R u16 Z788 16)⟩,⟨Z1723,(R (R (R (R Z5373 u20 20) u84 84) u100 100) u102 102),Z1723,Z1723⟩,⟨Z2626,Z6052,Z2626,Z2626⟩⟩,⟨⟨(R Z188 u84 84),Z4069,Z7130,(R Z188 u84 84)⟩,⟨(R Z1142 u88 88),(R Z4957 u102 102),(R Z7831 u64 64),(R Z1142 u88 88)⟩,⟨(R u103 Z2029 103),(R Z5512 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2868,Z6284,Z2868,Z2868⟩⟩,⟨⟨(R u40 Z366 40),Z4356,Z7344,(R u40 Z366 40)⟩,⟨Z1347,(R Z5056 u126 126),Z1347,Z1347⟩,⟨(R u60 Z2256 60),(R Z5656 u106 106),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6514,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4735 u20 20) u84 84),Z7564,(R Z563 u79 79)⟩,⟨(R u93 Z1490 93),(R Z5159 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z5800 u102 102) u106 106) u126 126),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3463,Z6720,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R Z6971 u88 88),(R u1 Z40 1)⟩,⟨Z926,(R Z4864 u100 100),(R Z7726 u64 64),Z926⟩,⟨(R Z1791 u39 39),(R (R (R (R Z5401 u20 20) u84 84) u106 106) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2734,Z6090,Z2734,Z2734⟩⟩,⟨⟨Z255,(R (R Z4128 u20 20) u84 84),Z7165,Z255⟩,⟨Z1191,(R Z4981 u100 100),Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R Z5546 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2958 60),Z6384,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4527 u106 106),Z7379,(R u1 Z420 1)⟩,⟨Z1382,Z5091,Z1382,Z1382⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5693,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3258,Z6556,Z3258,Z3258⟩⟩,⟨⟨Z581,Z4756,Z7625,Z581⟩,⟨(R u29 Z1507 29),Z5186,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R (R Z5848 u106 106) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3527,(R Z6763 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z87,Z3864,Z7016,Z87⟩,⟨Z982,(R (R Z4905 u20 20) u84 84),Z7754,Z982⟩,⟨(R u40 Z1831 40),(R Z5434 u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2792,(R Z6168 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z287,(R Z4184 u126 126),Z7259,Z287⟩,⟨Z1215,(R Z5003 u102 102),Z1215,Z1215⟩,⟨Z2207,Z5593,Z2207,Z2207⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨Z479,(R (R Z4564 u100 100) u106 106),Z7494,Z479⟩,⟨Z1409,Z5115,Z1409,Z1409⟩,⟨Z2329,(R Z5734 u106 106),Z2329,Z2329⟩,⟨Z3320,(R Z6600 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4793 u20 20) u84 84),(R Z7653 u88 88),(R Z612 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5329 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z5974,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,(R Z6820 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,Z7086,(R u65 Z125 65)⟩,⟨Z1098,(R (R Z4939 u20 20) u84 84),Z7785,Z1098⟩,⟨(R u40 Z1936 40),(R Z5469 u100 100),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u103 Z2832 103),(R Z6232 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4295 u20 20) u84 84),Z7311,(R u103 Z342 103)⟩,⟨Z1304,(R Z5025 u102 102),Z1304,Z1304⟩,⟨Z2237,(R Z5616 u100 100),Z2237,Z2237⟩,⟨(R u60 Z3056 60),(R Z6474 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4651 u106 106),Z7522,(R u15 Z518 15)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5138 u100 100),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2394 45),(R (R Z5760 u100 100) u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3375,(R Z6670 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z720 u80 80),(R Z4816 u100 100),(R Z7678 u88 88),(R Z720 u80 80)⟩,⟨Z1645,(R (R (R Z5353 u20 20) u84 84) u100 100),Z1645,Z1645⟩,⟨(R u49 Z2586 49),Z6010,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3644,Z6846,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R Z6882 u64 64),(R u65 Z26 65)⟩,⟨(R u16 Z794 16),Z4848,Z7703,(R u16 Z794 16)⟩,⟨Z1734,(R (R (R Z5378 u20 20) u84 84) u100 100),Z1734,Z1734⟩,⟨(R (R Z2675 u100 100) u124 124),Z6060,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4082 u100 100),Z7135,(R (R Z192 u84 84) u100 100)⟩,⟨Z1146,(R Z4964 u126 126),Z7835,Z1146⟩,⟨(R u40 Z2044 40),Z5520,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6354 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z370 16),Z4406,Z7353,(R u16 Z370 16)⟩,⟨Z1353,(R (R Z5076 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u60 Z2261 60),Z5662,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3181 u64 64),Z6524,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z567,Z4740,Z7579,Z567⟩,⟨(R u93 Z1494 93),(R Z5164 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2495 49),(R (R Z5805 u102 102) u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3471,(R Z6736 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,Z6982,(R u1 Z44 1)⟩,⟨(R Z931 u84 84),(R Z4872 u102 102),(R Z7732 u64 64),(R Z931 u84 84)⟩,⟨(R u40 Z1819 40),(R (R Z5408 u20 20) u84 84),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2750,(R Z6122 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z263,(R Z4150 u100 100),Z7183,Z263⟩,⟨(R Z1195 u88 88),(R Z4989 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,(R Z5567 u106 106),Z2151,Z2151⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6396,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4535,Z7383,(R u65 Z446 65)⟩,⟨Z1391,Z5096,Z1391,Z1391⟩,⟨(R u109 Z2316 109),Z5704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z6564,Z3263,Z3263⟩⟩,⟨⟨Z585,(R Z4761 u106 106),(R Z7638 u88 88),Z585⟩,⟨(R u93 Z1527 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z5856,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,Z6773,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,Z7024,(R u1 Z91 1)⟩,⟨(R Z986 u84 84),Z4909,(R Z7758 u64 64),(R Z986 u84 84)⟩,⟨(R u40 Z1835 40),Z5439,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2811 u39 39),(R Z6186 u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4256 u20 20) u84 84),Z7275,(R Z296 u102 102)⟩,⟨(R Z1222 u20 20),Z5008,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2214,(R Z5599 u102 102),Z2214,Z2214⟩,⟨Z3042,Z6444,Z3042,Z3042⟩⟩,⟨⟨Z491,(R (R Z4583 u100 100) u126 126),(R Z7503 u88 88),Z491⟩,⟨Z1413,Z5121,Z1413,Z1413⟩,⟨(R u45 Z2333 45),Z5739,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,Z6636,Z3333,Z3333⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4798 u20 20) u84 84),(R Z7658 u88 88),(R Z616 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),(R Z5982 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,(R (R Z6828 u64 64) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,Z7092,(R u65 Z129 65)⟩,⟨Z1111,(R (R (R Z4943 u20 20) u84 84) u102 102),(R Z7793 u64 64),Z1111⟩,⟨Z1949,(R Z5477 u102 102),Z1949,Z1949⟩,⟨Z2841,(R Z6248 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z354,(R (R (R Z4308 u20 20) u84 84) u126 126),(R Z7319 u64 64),Z354⟩,⟨Z1315,(R Z5037 u106 106),Z1315,Z1315⟩,⟨Z2241,(R Z5621 u102 102),Z2241,Z2241⟩,⟨(R u60 Z3066 60),(R Z6484 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4671 u106 106),Z7532,(R u15 Z531 15)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5143,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z5772 u100 100) u106 106) u126 126),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3385,Z6680,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4822,(R (R Z7684 u64 64) u88 88),(R u16 (R u15 Z733 15) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5358 u20 20) u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6018,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3651,Z6851,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3694,Z6864,(R u1 Z8 1)⟩,⟨(R u16 (R u15 Z781 15) 16),(R Z4829 u102 102),Z7690,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5364 u20 20) u84 84) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6028 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z163,(R Z4016 u102 102),(R (R Z7117 u64 64) u88 88),Z163⟩,⟨Z1120,(R (R (R Z4950 u20 20) u84 84) u126 126),Z7820,Z1120⟩,⟨(R u103 Z2022 103),Z5494,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u40 Z2850 40),Z6268,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z359,Z4327,Z7330,Z359⟩,⟨Z1327,Z5043,Z1327,Z1327⟩,⟨Z2246,(R Z5637 u106 106),Z2246,Z2246⟩,⟨(R (R u60 Z3074 60) u64 64),Z6494,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z547,Z4695,Z7547,Z547⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5150 u100 100) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2435,(R Z5779 u100 100),Z2435,Z2435⟩,⟨Z3434,Z6696,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z6918,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4855,Z7716,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z5385 u20 20) u84 84) u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6074,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4095 u106 106),(R Z7144 u64 64),(R u65 Z221 65)⟩,⟨Z1158,(R Z4970 u102 102),Z7844,Z1158⟩,⟨(R u40 Z2049 40),(R Z5533 u102 102),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2921 113),Z6364,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4476 u100 100),(R Z7361 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,(R (R Z5082 u20 20) u84 84),Z1358,Z1358⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5671 u100 100),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3234 u64 64),Z6542,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z574,Z4747,Z7595,Z574⟩,⟨(R u93 Z1499 93),(R Z5177 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),(R (R Z5812 u102 102) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,Z6753,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,Z6995,(R u65 Z65 65)⟩,⟨(R Z957 u20 20),(R (R Z4887 u106 106) u126 126),Z7739,(R Z957 u20 20)⟩,⟨(R u40 Z1824 40),(R (R (R Z5417 u20 20) u84 84) u126 126),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6144,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z271,(R Z4163 u106 106),Z7241,Z271⟩,⟨Z1200,(R Z4995 u106 106),Z1200,Z1200⟩,⟨Z2160,Z5577,Z2160,Z2160⟩,⟨Z2999,Z6410,Z2999,Z2999⟩⟩,⟨⟨Z466,Z4551,(R Z7391 u64 64),Z466⟩,⟨Z1400,Z5103,Z1400,Z1400⟩,⟨(R u109 Z2321 109),(R (R Z5718 u102 102) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z6578,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z599,(R (R Z4785 u20 20) u84 84),(R Z7645 u88 88),Z599⟩,⟨(R u93 Z1534 93),(R (R (R Z5318 u20 20) u84 84) u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R Z5871 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3563,Z6797,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R Z7035 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z4915,Z7766,(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),Z5449,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2820,Z6198,Z2820,Z2820⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4272 u20 20) u84 84),(R Z7282 u64 64),(R u15 Z308 15)⟩,⟨(R u29 Z1255 29),(R Z5015 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2223,Z5607,Z2223,Z2223⟩,⟨(R Z3047 u124 124),(R Z6456 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z506,(R Z4599 u102 102),(R (R Z7511 u64 64) u88 88),Z506⟩,⟨(R u60 Z1429 60),Z5127,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2338 45),Z5749,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3352,(R Z6652 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z671,(R Z4804 u102 102),(R Z7671 u88 88),Z671⟩,⟨(R u93 Z1594 93),(R (R (R Z5343 u20 20) u84 84) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z5992,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,Z6837,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z6870,(R u65 Z19 65)⟩,⟨(R u16 (R u15 Z785 15) 16),Z4837,Z7694,(R u16 (R u15 Z785 15) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5369 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),Z6046,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4052,Z7125,(R Z167 u20 20)⟩,⟨Z1139,Z4954,Z7825,Z1139⟩,⟨(R (R u103 Z2026 103) u104 104),Z5505,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u40 Z2859 40),Z6276,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u40 Z363 40),(R Z4336 u102 102),(R Z7337 u88 88),(R u40 Z363 40)⟩,⟨Z1335,(R Z5049 u126 126),Z1335,Z1335⟩,⟨(R u60 Z2252 60),(R Z5648 u126 126),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6508,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z559 u79 79),Z4719,Z7555,(R Z559 u79 79)⟩,⟨(R u93 Z1487 93),(R (R Z5155 u100 100) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2482 u104 104),(R (R Z5796 u102 102) u106 106),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3458,(R Z6712 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,Z6952,(R u1 Z37 1)⟩,⟨Z883,(R (R Z4861 u100 100) u106 106),(R Z7722 u64 64),Z883⟩,⟨Z1765,(R (R (R Z5397 u20 20) u84 84) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2714 113),Z6082,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4116 u126 126),Z7160,(R u65 Z233 65)⟩,⟨Z1172,Z4978,(R Z7852 u64 64),Z1172⟩,⟨Z2083,Z5541,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z6378,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4516 u100 100),(R Z7369 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1369,(R (R Z5087 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u45 Z2297 45),(R (R Z5678 u102 102) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3243,Z6550,Z3243,Z3243⟩⟩,⟨⟨(R u16 Z578 16),Z4753,(R Z7604 u64 64),(R u16 Z578 16)⟩,⟨(R u29 Z1504 29),Z5182,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),(R Z5843 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,Z6758,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z7003,(R u65 Z69 65)⟩,⟨Z962,(R Z4899 u126 126),Z7751,Z962⟩,⟨Z1828,Z5430,Z1828,Z1828⟩,⟨(R (R Z2785 u102 102) u126 126),Z6152,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z281,Z4175,Z7251,Z281⟩,⟨Z1209,(R Z5000 u126 126),Z1209,Z1209⟩,⟨Z2198,(R Z5588 u100 100),Z2198,Z2198⟩,⟨(R u60 Z3006 60),Z6422,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z475,(R (R Z4555 u100 100) u102 102),(R Z7396 u64 64),Z475⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨(R u109 Z2325 109),(R (R Z5723 u102 102) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6586,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z606,(R (R (R Z4789 u20 20) u84 84) u100 100),(R Z7649 u88 88),Z606⟩,⟨(R u29 Z1557 29),(R (R (R Z5325 u20 20) u84 84) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),Z5958,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3575,(R Z6817 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R Z7083 u88 88),(R u65 Z116 65)⟩,⟨Z1091,Z4920,Z7779,Z1091⟩,⟨(R u40 Z1925 40),Z5460,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u103 Z2827 103),Z6214,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z332,(R (R (R Z4286 u20 20) u84 84) u106 106),(R Z7308 u88 88),Z332⟩,⟨(R u93 Z1292 93),(R Z5020 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2232,(R Z5612 u100 100),Z2232,Z2232⟩,⟨Z3051,(R Z6468 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4615 u102 102) u126 126),Z7517,(R Z510 u106 106)⟩,⟨Z1442,Z5133,Z1442,Z1442⟩,⟨(R u45 Z2383 45),(R (R Z5756 u100 100) u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z6660,Z3359,Z3359⟩⟩,⟨⟨Z715,Z4812,(R Z7675 u88 88),Z715⟩,⟨(R u16 Z1623 16),(R (R (R Z5350 u20 20) u84 84) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2577 49),Z6004,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3639,Z6842,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,Z6876,(R u65 Z23 65)⟩,⟨(R u16 Z789 16),(R Z4842 u106 106),Z7699,(R u16 Z789 16)⟩,⟨Z1727,(R (R (R (R Z5375 u20 20) u84 84) u100 100) u106 106),Z1727,Z1727⟩,⟨Z2628,(R Z6054 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z189 u100 100),Z4078,Z7131,(R Z189 u100 100)⟩,⟨(R Z1143 u88 88),(R Z4959 u106 106),(R Z7832 u64 64),(R Z1143 u88 88)⟩,⟨(R u40 Z2041 40),(R Z5514 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2871,(R Z6292 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z367 16),(R Z4364 u126 126),Z7346,(R u16 Z367 16)⟩,⟨Z1348,(R (R Z5073 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2257,Z5657,Z2257,Z2257⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6516,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z564 u79 79),Z4736,(R Z7565 u64 64),(R Z564 u79 79)⟩,⟨(R u93 Z1491 93),(R Z5160 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5801 u102 102) u106 106),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3464,Z6722,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R Z6973 u88 88),(R u1 Z41 1)⟩,⟨Z927,(R (R Z4866 u100 100) u126 126),Z7727,Z927⟩,⟨(R u103 Z1808 103),(R (R (R Z5402 u20 20) u84 84) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2743,Z6094,Z2743,Z2743⟩⟩,⟨⟨Z257,Z4134,Z7170,Z257⟩,⟨Z1192,(R Z4982 u102 102),Z1192,Z1192⟩,⟨(R u109 Z2128 109),(R Z5547 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2959 60),Z6386,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4528 u106 106),Z7380,(R u65 Z434 65)⟩,⟨Z1383,(R Z5092 u100 100),Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z5694,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,Z6559,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z582 16),Z4757,(R Z7633 u88 88),(R u16 Z582 16)⟩,⟨(R u29 Z1508 29),(R Z5188 u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R Z5849 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,Z6768,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z7017,Z88⟩,⟨(R Z983 u84 84),Z4906,Z7755,(R Z983 u84 84)⟩,⟨Z1832,(R Z5436 u106 106),Z1832,Z1832⟩,⟨Z2796,Z6170,Z2796,Z2796⟩⟩,⟨⟨Z290,Z4187,(R Z7264 u64 64),Z290⟩,⟨Z1216,(R Z5005 u106 106),Z1216,Z1216⟩,⟨Z2209,(R Z5596 u126 126),Z2209,Z2209⟩,⟨Z3037,Z6430,Z3037,Z3037⟩⟩,⟨⟨Z483,(R Z4567 u100 100),Z7495,Z483⟩,⟨Z1410,(R Z5117 u100 100),Z1410,Z1410⟩,⟨(R u45 Z2330 45),(R (R Z5736 u106 106) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,Z6630,Z3321,Z3321⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4794 u20 20) u84 84),(R Z7654 u88 88),(R Z613 u80 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R (R Z5330 u20 20) u84 84) u100 100),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2550 113),Z5976,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,(R Z6822 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,Z7088,(R u65 Z126 65)⟩,⟨Z1101,(R (R Z4940 u20 20) u84 84),(R Z7786 u64 64),Z1101⟩,⟨(R u40 Z1937 40),(R (R Z5471 u100 100) u126 126),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u103 Z2833 103),Z6238,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4296 u20 20) u84 84),Z7313,(R u103 Z345 103)⟩,⟨Z1307,(R (R Z5027 u102 102) u126 126),Z1307,Z1307⟩,⟨Z2238,(R (R Z5618 u102 102) u106 106),Z2238,Z2238⟩,⟨(R u60 Z3060 60),(R Z6476 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4655 u106 106),Z7524,(R u15 Z519 15)⟩,⟨(R Z1462 u124 124),(R Z5139 u102 102),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z5768 u100 100) u106 106),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3376,(R Z6672 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z721 u80 80),(R Z4817 u102 102),(R Z7679 u88 88),(R Z721 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5354 u20 20) u84 84) u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z6012,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3645,(R Z6847 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R Z6883 u64 64),(R u65 Z27 65)⟩,⟨(R u16 Z796 16),(R Z4849 u100 100),(R Z7704 u64 64),(R u16 Z796 16)⟩,⟨Z1735,(R (R (R (R Z5380 u20 20) u84 84) u100 100) u126 126),Z1735,Z1735⟩,⟨(R (R Z2676 u84 84) u124 124),Z6062,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4083 u100 100),Z7138,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1147 u88 88),Z4965,(R Z7836 u64 64),(R Z1147 u88 88)⟩,⟨(R u40 Z2045 40),Z5521,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6356 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R Z4432 u100 100),Z7355,(R u40 (R u16 Z371 16) 40)⟩,⟨Z1354,(R (R Z5077 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u60 Z2262 60),(R Z5666 u100 100),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3182 u64 64),Z6528,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4741 u100 100),Z7585,(R u16 Z570 16)⟩,⟨(R u93 Z1495 93),(R Z5172 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),(R Z5806 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3472,Z6743,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,Z6987,(R u1 Z45 1)⟩,⟨(R Z932 u84 84),(R (R Z4874 u102 102) u126 126),Z7734,(R Z932 u84 84)⟩,⟨Z1820,(R (R (R Z5410 u20 20) u84 84) u126 126),Z1820,Z1820⟩,⟨Z2754,Z6128,Z2754,Z2754⟩⟩,⟨⟨Z266,(R Z4151 u100 100),(R Z7187 u64 64),Z266⟩,⟨(R Z1196 u88 88),Z4990,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R Z5568 u106 106),Z2156,Z2156⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6400 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4539,Z7385,(R u65 Z447 65)⟩,⟨Z1393,Z5097,Z1393,Z1393⟩,⟨(R u109 Z2317 109),(R Z5707 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3298,(R Z6566 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z589,Z4763,(R Z7640 u88 88),Z589⟩,⟨(R u93 Z1528 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),Z5859,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,Z6774,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,Z7028,(R u1 Z92 1)⟩,⟨Z988,Z4910,Z7760,Z988⟩,⟨(R u40 Z1836 40),(R Z5441 u126 126),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2812 u39 39),(R Z6188 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4258 u20 20) u84 84),(R Z7277 u64 64),(R Z297 u102 102)⟩,⟨(R Z1224 u20 20),(R Z5010 u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2217,(R Z5601 u106 106),Z2217,Z2217⟩,⟨Z3043,(R Z6448 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z496,(R Z4587 u100 100),(R Z7505 u88 88),Z496⟩,⟨(R u60 Z1417 60),Z5122,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2334 45),Z5742,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,Z6640,Z3335,Z3335⟩⟩,⟨⟨(R Z617 u80 80),Z4799,(R (R Z7659 u64 64) u88 88),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5338 u20 20) u84 84) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R Z5984 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3613,Z6829,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,Z7093,(R u65 Z130 65)⟩,⟨Z1114,(R (R (R Z4945 u20 20) u84 84) u106 106),Z7794,Z1114⟩,⟨(R u103 Z2015 103),(R (R Z5479 u102 102) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u40 Z2843 40),Z6254,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4310 u20 20) u84 84),Z7322,(R u16 Z355 16)⟩,⟨Z1318,(R Z5038 u106 106),Z1318,Z1318⟩,⟨Z2242,(R (R Z5623 u102 102) u126 126),Z2242,Z2242⟩,⟨(R u60 Z3067 60),(R Z6486 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z536,Z4679,Z7533,Z536⟩,⟨(R u29 Z1468 29),Z5144,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),(R (R Z5773 u100 100) u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3388,Z6682,Z3388,Z3388⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4825,(R Z7685 u88 88),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5359 u20 20) u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),Z6020,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,Z6853,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,Z6866,(R u1 Z9 1)⟩,⟨(R u16 (R u15 Z782 15) 16),(R Z4831 u106 106),Z7691,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5366 u20 20) u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6030,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4023 u106 106),Z7118,(R Z164 u20 20)⟩,⟨Z1127,(R (R Z4951 u20 20) u84 84),Z7821,Z1127⟩,⟨(R u103 Z2023 103),Z5499,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u40 Z2852 40),Z6270,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u40 Z360 40),Z4328,(R Z7333 u88 88),(R u40 Z360 40)⟩,⟨Z1329,(R Z5045 u126 126),Z1329,Z1329⟩,⟨(R u60 Z2248 60),Z5638,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6496,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z548,Z4707,Z7550,Z548⟩,⟨(R u93 Z1484 93),(R Z5151 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R (R Z5781 u100 100) u126 126),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3452,(R Z6700 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z6931 u64 64),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4857 u126 126),(R Z7717 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5386 u20 20) u84 84) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2682 49),Z6076,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4096 u106 106),Z7152,(R u65 Z226 65)⟩,⟨Z1161,(R Z4972 u106 106),Z7846,Z1161⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z5535 u106 106),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u113 Z2927 113),Z6366,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4487 u106 106),Z7363,(R (R Z401 u80 80) u104 104)⟩,⟨Z1359,(R (R Z5083 u20 20) u84 84),Z1359,Z1359⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R Z5673 u102 102) u106 106),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨(R Z3235 u64 64),Z6544,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z575,(R Z4749 u126 126),(R Z7596 u64 64),Z575⟩,⟨Z1500,Z5178,Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R Z5813 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z6754,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z6998,(R u65 Z66 65)⟩,⟨(R Z958 u20 20),(R Z4888 u106 106),(R Z7740 u64 64),(R Z958 u20 20)⟩,⟨(R u40 Z1825 40),Z5420,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2782 u126 126),Z6146,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z273,(R Z4164 u106 106),(R Z7247 u64 64),Z273⟩,⟨Z1203,Z4996,Z1203,Z1203⟩,⟨Z2162,(R Z5579 u126 126),Z2162,Z2162⟩,⟨(R u60 Z3002 60),Z6412,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z469,Z4552,Z7393,Z469⟩,⟨Z1401,(R Z5105 u100 100),Z1401,Z1401⟩,⟨(R u109 Z2322 109),(R Z5719 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z6580,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z600,(R (R Z4786 u20 20) u84 84),(R Z7646 u88 88),Z600⟩,⟨Z1553,(R (R (R Z5320 u20 20) u84 84) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2526 49),Z5935,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3564,Z6808,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,Z7039,(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z4916,(R Z7767 u64 64),(R u93 Z1077 93)⟩,⟨(R u45 Z1880 45),(R Z5455 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2821 103),Z6206,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4274 u20 20) u84 84) u100 100),Z7285,(R Z323 u39 39)⟩,⟨(R u93 Z1281 93),(R Z5016 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,(R (R Z5608 u100 100) u102 102),Z2224,Z2224⟩,⟨(R Z3048 u124 124),(R Z6458 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4603 u102 102),Z7513,(R Z507 u106 106)⟩,⟨(R u60 Z1432 60),(R Z5128 u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2339 45),(R Z5752 u126 126),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3353,Z6654,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z682 16),(R Z4806 u106 106),(R (R Z7672 u64 64) u88 88),(R u16 Z682 16)⟩,⟨(R Z1604 u79 79),(R (R (R Z5345 u20 20) u84 84) u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2574,Z5994,Z2574,Z2574⟩,⟨Z3620,(R Z6838 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z6871,(R u65 Z20 65)⟩,⟨(R u16 (R u15 Z786 15) 16),Z4838,Z7695,(R u16 (R u15 Z786 15) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5371 u20 20) u84 84) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z6048,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z172,(R (R Z4058 u20 20) u84 84),Z7126,Z172⟩,⟨Z1140,Z4955,Z7828,Z1140⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5508 u126 126),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2862 u64 64),Z6278,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z364 16),Z4354,(R Z7341 u88 88),(R u16 Z364 16)⟩,⟨Z1341,(R Z5052 u126 126),Z1341,Z1341⟩,⟨(R u60 Z2254 60),(R Z5653 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6510,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4731 u126 126),Z7558,(R Z560 u79 79)⟩,⟨(R u93 Z1488 93),(R Z5156 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5797 u102 102) u106 106),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3460,Z6713,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z6956,(R u1 Z38 1)⟩,⟨(R Z906 u20 20),(R Z4862 u100 100),Z7724,(R Z906 u20 20)⟩,⟨(R Z1788 u39 39),(R (R (R Z5398 u20 20) u84 84) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),Z6084,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,Z4120,Z7161,Z244⟩,⟨Z1186,Z4979,Z1186,Z1186⟩,⟨(R u45 Z2084 45),(R (R Z5544 u100 100) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6380,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4519 u102 102),Z7377,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1370,Z5088,Z1370,Z1370⟩,⟨(R u45 Z2298 45),(R Z5679 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3244,Z6552,Z3244,Z3244⟩⟩,⟨⟨Z579,Z4754,Z7612,Z579⟩,⟨(R u29 Z1505 29),Z5183,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R (R Z5845 u106 106) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z6759,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z7004,(R u65 Z70 65)⟩,⟨Z979,Z4900,Z7752,Z979⟩,⟨(R u40 Z1829 40),Z5432,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6154,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z284,Z4176,Z7254,Z284⟩,⟨Z1210,Z5001,Z1210,Z1210⟩,⟨Z2199,(R Z5589 u102 102),Z2199,Z2199⟩,⟨(R u60 Z3007 60),Z6424,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z477,(R (R Z4556 u100 100) u102 102),Z7490,Z477⟩,⟨Z1407,Z5111,Z1407,Z1407⟩,⟨(R u109 Z2326 109),(R Z5732 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z6594,Z3317,Z3317⟩⟩,⟨⟨Z607,(R (R (R Z4790 u20 20) u84 84) u102 102),(R Z7650 u88 88),Z607⟩,⟨(R u29 Z1564 29),(R (R Z5326 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),Z5962,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3579,(R Z6818 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,Z7084,(R u65 Z117 65)⟩,⟨Z1095,(R (R Z4937 u20 20) u84 84),Z7782,Z1095⟩,⟨(R u40 Z1927 40),Z5463,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u103 Z2829 103),Z6218,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4290 u20 20) u84 84),Z7309,(R u103 Z333 103)⟩,⟨(R u93 Z1293 93),(R (R Z5022 u102 102) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,(R Z5613 u100 100),Z2235,Z2235⟩,⟨(R u60 Z3054 60),(R Z6470 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4616 u102 102) u126 126),Z7519,(R Z511 u106 106)⟩,⟨Z1445,(R Z5136 u126 126),Z1445,Z1445⟩,⟨(R u45 Z2385 45),(R (R Z5757 u100 100) u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3372,Z6664,Z3372,Z3372⟩⟩,⟨⟨(R Z718 u80 80),Z4813,(R Z7676 u88 88),(R Z718 u80 80)⟩,⟨(R Z1628 u64 64),(R (R Z5351 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2578 49),Z6006,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3641,Z6843,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z6877 u64 64),(R u65 Z24 65)⟩,⟨(R u16 Z790 16),Z4844,Z7700,(R u16 Z790 16)⟩,⟨Z1729,(R (R (R Z5376 u20 20) u84 84) u100 100),Z1729,Z1729⟩,⟨(R u60 Z2645 60),(R Z6056 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4079,Z7132,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1144 u88 88),Z4960,Z7833,(R Z1144 u88 88)⟩,⟨(R u40 Z2042 40),Z5516,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2877,Z6350,Z2877,Z2877⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z4386 u102 102),Z7350,(R u40 (R u16 Z368 16) 40)⟩,⟨Z1349,(R (R Z5074 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u60 Z2258 60),Z5658,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3179 u64 64),Z6518,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z565,Z4738,(R Z7571 u88 88),Z565⟩,⟨(R u93 Z1492 93),(R Z5161 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z5802 u102 102),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3465,Z6725,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R Z6975 u88 88),(R u1 Z42 1)⟩,⟨Z929,(R Z4867 u100 100),Z7730,Z929⟩,⟨(R u103 Z1809 103),(R (R Z5403 u20 20) u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2748,Z6114,Z2748,Z2748⟩⟩,⟨⟨Z261,Z4147,Z7174,Z261⟩,⟨Z1193,Z4985,Z1193,Z1193⟩,⟨(R Z2133 u106 106),(R (R Z5552 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z2962 60),Z6388,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4531,Z7381,(R u65 Z440 65)⟩,⟨Z1386,(R Z5093 u102 102),Z1386,Z1386⟩,⟨(R u109 Z2314 109),(R Z5700 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,Z6560,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z583 16),(R Z4758 u100 100),(R Z7636 u88 88),(R u16 Z583 16)⟩,⟨(R u29 Z1509 29),Z5189,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),(R (R Z5852 u106 106) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,Z6769,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,Z7019,(R u1 Z89 1)⟩,⟨(R Z984 u84 84),Z4907,Z7756,(R Z984 u84 84)⟩,⟨Z1833,Z5437,Z1833,Z1833⟩,⟨Z2805,Z6178,Z2805,Z2805⟩⟩,⟨⟨Z294,Z4188,Z7272,Z294⟩,⟨Z1217,Z5006,Z1217,Z1217⟩,⟨Z2210,Z5597,Z2210,Z2210⟩,⟨Z3038,Z6432,Z3038,Z3038⟩⟩,⟨⟨Z486,(R Z4568 u100 100),(R Z7501 u88 88),Z486⟩,⟨Z1411,(R Z5118 u102 102),Z1411,Z1411⟩,⟨(R u45 Z2331 45),(R Z5737 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z6632,Z3325,Z3325⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4795 u20 20) u84 84),(R Z7655 u88 88),(R Z614 u80 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z5333 u20 20) u84 84) u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),Z5978,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3593,(R Z6823 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3979,Z7089,(R u65 Z127 65)⟩,⟨Z1107,(R (R Z4941 u20 20) u84 84),Z7789,Z1107⟩,⟨(R u40 Z1940 40),(R (R Z5474 u102 102) u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2835,Z6240,Z2835,Z2835⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4298 u20 20) u84 84),Z7314,(R Z347 u79 79)⟩,⟨Z1309,(R Z5028 u102 102),Z1309,Z1309⟩,⟨Z2239,(R Z5619 u102 102),Z2239,Z2239⟩,⟨(R u60 Z3061 60),(R Z6480 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4659 u106 106),Z7525,(R u15 Z524 15)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5141 u106 106),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z5769 u100 100) u106 106),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3382,Z6674,Z3382,Z3382⟩⟩,⟨⟨Z722,(R Z4819 u106 106),(R Z7680 u88 88),Z722⟩,⟨(R Z1654 u88 88),(R (R (R Z5356 u20 20) u84 84) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2588 49),Z6014,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3647,Z6849,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z6887,(R u65 Z28 65)⟩,⟨(R u16 Z803 16),(R Z4850 u102 102),Z7712,(R u16 Z803 16)⟩,⟨Z1736,(R (R (R Z5381 u20 20) u84 84) u100 100),Z1736,Z1736⟩,⟨(R (R Z2677 u84 84) u100 100),Z6064,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z194,(R Z4084 u100 100),Z7139,Z194⟩,⟨Z1148,Z4966,Z7840,Z1148⟩,⟨(R u40 Z2046 40),(R Z5522 u100 100),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6358,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4436 u102 102),Z7356,(R u40 Z372 40)⟩,⟨Z1355,(R (R (R Z5078 u20 20) u84 84) u100 100),Z1355,Z1355⟩,⟨Z2264,(R Z5667 u100 100),Z2264,Z2264⟩,⟨Z3183,(R Z6532 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z571 16),(R Z4742 u102 102),Z7588,(R u16 Z571 16)⟩,⟨(R u93 Z1496 93),(R Z5173 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),(R Z5807 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,Z6745,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,Z6989,(R u65 Z62 65)⟩,⟨(R Z933 u84 84),(R Z4875 u102 102),Z7735,(R Z933 u84 84)⟩,⟨Z1821,(R (R Z5411 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2757,Z6130,Z2757,Z2757⟩⟩,⟨⟨Z267,(R Z4152 u100 100),Z7208,Z267⟩,⟨(R Z1197 u88 88),Z4991,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,(R (R Z5570 u106 106) u126 126),Z2157,Z2157⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6402 u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4540,(R Z7387 u64 64),(R u65 Z452 65)⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨(R u109 Z2318 109),(R Z5711 u100 100),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3299,(R Z6568 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z593,(R Z4766 u126 126),(R Z7641 u88 88),Z593⟩,⟨(R u93 Z1529 93),(R (R Z5315 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,(R Z5864 u126 126),Z2522,Z2522⟩,⟨Z3546,Z6776,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,Z7029,(R u1 Z99 1)⟩,⟨Z1042,(R Z4911 u100 100),Z7761,Z1042⟩,⟨(R u40 Z1837 40),Z5442,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u103 Z2816 103),Z6192,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4262 u20 20) u84 84),Z7278,(R Z298 u102 102)⟩,⟨(R Z1226 u20 20),Z5011,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2219,Z5603,Z2219,Z2219⟩,⟨Z3044,(R Z6450 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z497,(R Z4588 u100 100),(R Z7506 u88 88),Z497⟩,⟨(R u60 Z1420 60),Z5123,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2335 45),(R Z5745 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3337,Z6644,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4800,(R Z7667 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5340 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),Z5986,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3614,Z6830,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u100 100),(R Z7108 u88 88),Z141⟩,⟨Z1116,(R (R Z4946 u20 20) u84 84),(R Z7795 u64 64),Z1116⟩,⟨(R u103 Z2016 103),(R Z5480 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2844,Z6256,Z2844,Z2844⟩⟩,⟨⟨Z356,(R (R Z4312 u20 20) u84 84),Z7323,Z356⟩,⟨Z1321,(R (R Z5040 u106 106) u126 126),Z1321,Z1321⟩,⟨Z2243,(R Z5624 u102 102),Z2243,Z2243⟩,⟨(R u60 Z3068 60),(R Z6488 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z541,(R Z4687 u126 126),Z7534,Z541⟩,⟨(R u29 Z1469 29),(R Z5146 u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5774 u100 100),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3413,Z6683,Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4826,(R (R Z7686 u64 64) u88 88),(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5361 u20 20) u84 84) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z6022,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3689,Z6854,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34544 ok34544)
