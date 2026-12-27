import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s26660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087408144) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 7822203200455068467230) (lf 1368227) (lf 1368227)) (node (lf 15638143113) (lf 1269840) (lf 15638143113) (lf 15638143113)) (node (lf 7315497005) (lf 8560262117887677497380) (lf 7315497005) (lf 7315497005))) (node (node (lf 1188963496369373188) (lf 11678277678) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1433647) (lf 8265006130714777223212) (lf 1433647) (lf 1433647)) (node (lf 8117540287063797563540) (lf 1130538759554515012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986667575)) (node (node (lf 96217938927759) (lf 1135024762163740739) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796967) (lf 8265096207105371308084) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 8560262102494514708488) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 30238650343447) (lf 774702702415675416) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 140747891343368) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 17181098006) (lf 1892547) (lf 1892547)) (lf 3342663))) (node (node (node (lf 1597587) (lf 864774695835664408) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 963857187447685150) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928551661581) (lf 891802896575283236) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 1153052358839484472) (lf 909359) (lf 909359))) (node (node (lf 10268844169) (lf 442403) (lf 10268844169) (lf 10268844169)) (node (lf 3154485265) (lf 9297969756748374245422) (lf 3154485265) (lf 3154485265)) (node (lf 122610110881943) (lf 135250333057104) (lf 122610110881943) (lf 122610110881943)) (lf 7047159865)) (node (node (lf 1140957193) (lf 7822131135164449013776) (lf 1140957193) (lf 1140957193)) (node (lf 3825655861) (lf 15033172022) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 1071933684510752780) (lf 8389369941) (lf 8389369941)) (lf 3440925)) (node (node (lf 963853893275631750) (lf 9297942723055982067736) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819226783) (lf 1062934733606715404) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 17181229094) (lf 6778560549) (lf 6778560549)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 918823944785068062) (lf 13221568645) (lf 13221568645)) (node (lf 15637880969) (lf 7896161313535881281566) (lf 15637880969) (lf 15637880969)) (node (lf 1062970472097415308) (lf 1062940781927301158) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 860241) (lf 140753058463824) (lf 860241) (lf 860241))) (node (node (lf 3020038157) (lf 963875879145463872) (lf 3020038157) (lf 3020038157)) (node (lf 1089970077883973778) (lf 8265060175009817395246) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53332287348821) (lf 1130538762373087342) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513900345131196)) (node (node (lf 14161191059) (lf 7527082309176361648144) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 9298113881832055013440) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 8707538824106122330132) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 101715094462613) (lf 7896071238244798824472) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 1071941932995690510) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 13288210502) (lf 7449927719) (lf 7449927719)) (lf 3424633))) (node (node (node (lf 4764917767) (lf 918841537910636588) (lf 4764917767) (lf 4764917767)) (node (lf 3020251173) (lf 98967589650476) (lf 3020251173) (lf 3020251173)) (node (lf 64327403610181) (lf 1130538758749208632) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 1153052362060709992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7527046280383705464964) (lf 14227767363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573461) (lf 963869282075590708) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 1153003977105915912) (lf 15101272277) (lf 15101272277)) (lf 3162371)) (node (node (lf 99516071190675) (lf 123154966773776) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056347) (lf 9298167937122211463254) (lf 2056347) (lf 2056347)) (node (lf 123709958095064) (lf 1153022669609173012) (lf 123709958095064) (lf 123709958095064)) (lf 3506491)) (node (node (lf 1279072875734794252) (lf 9298167903037351002136) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1630279) (lf 1130538756333289492) (lf 1630279) (lf 1630279)) (node (lf 860261) (lf 17181638744) (lf 860261) (lf 860261)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 1008913528579162128) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 810734797969588254) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1044953874094915720) (lf 15838961772) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 130307900154029) (lf 8707836071577133973542) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731907719) (lf 1008901984982138926) (lf 9731907719) (lf 9731907719)) (node (lf 7449468943) (lf 7896125292435443646508) (lf 7449468943) (lf 7449468943)) (node (lf 9003002018649834291348) (lf 1044943975603830854) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577872086)) (node (node (lf 711647915559436422) (lf 6346364587667236257808) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508519) (lf 9298167918430513791028) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 78074720927756) (lf 1826971) (lf 1826971)) (lf 3244301)) (node (node (lf 47832447049751) (lf 7822194189957278826520) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 698140415009931276) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 140747555340310) (lf 1925283) (lf 1925283)) (lf 3244369))) (node (node (node (lf 1409359877) (lf 954852741401444376) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 7822284265248361283614) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114897932) (lf 1062939682415673380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040935598) (lf 1098986069003206724) (lf 16040935598) (lf 16040935598))) (node (node (lf 1006739467) (lf 116559171977270) (lf 1006739467) (lf 1006739467)) (node (lf 385041) (lf 963865983540707374) (lf 385041) (lf 385041)) (node (lf 118211661586583) (lf 1130531064315183192) (lf 118211661586583) (lf 118211661586583)) (lf 1693418338057388088)) (node (node (lf 79724190736521) (lf 7527046280379342618640) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542169) (lf 1135023662652096566) (lf 35737953542169) (lf 35737953542169)) (node (lf 1024093) (lf 91268994875406) (lf 1024093) (lf 1024093)) (lf 3359007)) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197744825) (lf 1130537656284774412) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 963859941058854942) (lf 11074183301) (lf 11074183301)) (node (lf 127555698213000) (lf 9298167906335885885470) (lf 127555698213000) (lf 127555698213000)) (node (lf 6510223377) (lf 140748629696550) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 1108016358136594512) (lf 16443662547) (lf 16443662547))) (node (node (lf 5167489029) (lf 1135012667535679552) (lf 5167489029) (lf 5167489029)) (node (lf 64324987412501) (lf 123156980039726) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348761) (lf 140753998405750) (lf 53332287348761) (lf 53332287348761)) (lf 210014640652382)) (node (node (lf 7748434236364146507923) (lf 864770297587744784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 117661435084876) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 101165002326036) (lf 14967038111) (lf 14967038111)) (lf 3244331)) (node (node (lf 972861642219094152) (lf 7896125281440327368728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11953868503918561476612) (lf 16845537300) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 14496235600) (lf 16040927463) (lf 16040927463)) (lf 3375485))) (node (node (node (lf 13355786375) (lf 954857689941966892) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 9297969755648862617644) (lf 7315234829) (lf 7315234829)) (node (lf 102762974726248130400632900) (lf 107762542051396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 1153056760509939822) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905638552) (lf 118756383326216) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227907)) (node (node (lf 117108257235077) (lf 6420178589958019465240) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575917) (lf 828747552714588168) (lf 4362575917) (lf 4362575917)) (node (lf 140752589652184) (lf 8560262109091584475156) (lf 140752589652184) (lf 140752589652184)) (lf 3408193)) (node (node (lf 105014031999119) (lf 7084324430306089467934) (lf 105014031999119) (lf 105014031999119)) (node (lf 12027736550504384708614) (lf 1130511268676403222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960491) (lf 135255500439656) (lf 7449960491) (lf 7449960491)) (lf 774708755769425936)))) (node (node (node (node (lf 1138823) (lf 774708756306296856) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 7822230222052832739358) (lf 12148121765) (lf 12148121765)) (node (lf 15772262603) (lf 16846323828) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 1062950674377605176) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1122439) (lf 918841538447507508) (lf 1122439) (lf 1122439)) (node (lf 105015105872015) (lf 123156845821996) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106488855) (lf 1130538759688732742) (lf 48934106488855) (lf 48934106488855)) (lf 7986913369)) (node (node (lf 783713206178758790) (lf 7084234350616960499728) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 1008911876090232886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 9395896332) (lf 2056395) (lf 2056395)) (lf 3195157)) (node (node (lf 87421443301511) (lf 6641611576436974796824) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228309039) (lf 747682759690207244) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 1134996726496591896) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 112160789856286) (lf 11208532105) (lf 11208532105)) (node (lf 130306960629957) (lf 140748495478820) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976913) (lf 1044953867785797712) (lf 7449976913) (lf 7449976913))) (node (node (lf 13624254603) (lf 123158389325878) (lf 13624254603) (lf 13624254603)) (node (lf 532497) (lf 105564793733166) (lf 532497) (lf 532497)) (node (lf 135804116066455) (lf 1130533264412213352) (lf 135804116066455) (lf 135804116066455)) (lf 2056427)) (node (node (lf 9731948680) (lf 783705503623921680) (lf 9731948680) (lf 9731948680)) (node (lf 12953526453) (lf 112163071557696) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 130851414065166) (lf 14832804045) (lf 14832804045)) (lf 3522847)) (node (node (lf 48929945346057) (lf 918817891968008216) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441922748) (lf 10403037198) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 135252279214136) (lf 16443547845) (lf 16443547845)) (lf 3457387))) (node (node (node (lf 1006706695) (lf 783720904101576748) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 7527055302971760164908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 101165472284728) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 8707908156658962727000) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787531) (lf 954875276826345539) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 9298113871936450363438) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 81372987424776) (lf 5973385241) (lf 5973385241)) (lf 1720439936224313406)) (node (node (lf 5704425491) (lf 1134986279256506384) (lf 5704425491) (lf 5704425491)) (node (lf 1564843) (lf 8265105227498765598796) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 127553281785876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391797)) (node (node (lf 972878684850651272) (lf 117657945423896) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 14295867589) (lf 882790749048438804) (lf 14295867589) (lf 14295867589)) (node (lf 16577847527) (lf 16375513168) (lf 16577847527) (lf 16577847527)) (lf 3473789))) (node (node (node (lf 11208417415) (lf 810743601377476654) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 954857684640120876) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311307530437) (lf 1044942876092203076) (lf 119311307530437) (lf 119311307530437)) (lf 1135041812513849524)) (node (node (lf 25840603750411) (lf 16912769148) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460757) (lf 112162266251316) (lf 134702859460757) (lf 134702859460757)) (node (lf 778323) (lf 135249057988616) (lf 778323) (lf 778323)) (lf 3416479)) (node (node (lf 954846693886673028) (lf 7526983234382605828120) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 499765) (lf 972862740790706184) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 1153055654958497812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 999903581552459926) (lf 7895981169550786134046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15637995717) (lf 1130531059885998102) (lf 15637995717) (lf 15637995717)) (node (lf 15906726059) (lf 135255768875116) (lf 15906726059) (lf 15906726059)) (lf 810737552788455440)))) (node (node (node (node (lf 1204363) (lf 878297595049787416) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 864777994169139230) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 2097403) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 9002983986652628320312) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268778629) (lf 1008913530995081268) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176664260774) (lf 9298167914032467279916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103366625961301253300994070) (lf 138004547862608) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986683961)) (node (node (lf 44531361898509) (lf 9297843639466133225488) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 1008918473160097846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 17181016076) (lf 6510321749) (lf 6510321749)) (lf 3408153)) (node (node (lf 118208171532423) (lf 95667712540696) (lf 118208171532423) (lf 118208171532423)) (node (lf 516143) (lf 891797947766325260) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 129753513033766) (lf 7315693637) (lf 7315693637)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 810737553727979550) (lf 4630814725) (lf 4630814725)) (node (lf 15637733513) (lf 116558836432926) (lf 15637733513) (lf 15637733513)) (node (lf 990904631520952460) (lf 1130512369261789222) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 909393) (lf 1108004263508508752) (lf 909393) (lf 909393))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 9298023799943902789678) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076770979996205891734) (lf 1130538761970434152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088509751603462204)) (node (node (lf 3422740499) (lf 7822203192758487072784) (lf 3422740499) (lf 3422740499)) (node (lf 105565532881048) (lf 123158187999296) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510338135) (lf 140747018469390) (lf 6510338135) (lf 6510338135)) (lf 3260709)) (node (node (lf 48932092846089) (lf 1134990677303017496) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 882790748645785614) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 130855037943876) (lf 7047274567) (lf 7047274567)) (lf 3391859))) (node (node (node (lf 1543626759) (lf 94561624227875) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 9297942734051098345516) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 1130531062167699512) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 9076897081329353392216) (lf 8389566549) (lf 8389566549))) (node (node (lf 112711552868493) (lf 1135019267223158860) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 864790088797044788) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441764505) (lf 82472499068936) (lf 119311441764505) (lf 119311441764505)) (lf 141304157438144)) (node (node (lf 3556941829) (lf 112159850332176) (lf 3556941829) (lf 3556941829)) (node (lf 1466523) (lf 123159664394326) (lf 1466523) (lf 1466523)) (node (lf 1585320401323098192) (lf 135249863294996) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408183)) (node (node (lf 156134677839884) (lf 8265096191712208519192) (lf 156134677839884) (lf 156134677839884)) (node (lf 14295801989) (lf 1130522263658627092) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 129756868477016) (lf 16577781927) (lf 16577781927)) (lf 3383707))) (node (node (node (lf 1122313) (lf 864786796906020910) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 7527136367765052981292) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771093) (lf 1071964473856475204) (lf 134704738771093) (lf 134704738771093)) (lf 974963)) (node (node (lf 87420906365067) (lf 1008922877850550356) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759956) (lf 116560312827956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 1153022668803866632) (lf 1827037) (lf 1827037)) (lf 3383707)) (node (node (lf 954862087250813060) (lf 8264852997332330070040) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1024061) (lf 1130534357481406472) (lf 1024061) (lf 1024061)) (node (lf 1876163) (lf 118757322850326) (lf 1876163) (lf 1876163)) (lf 3162439)) (node (node (lf 319523) (lf 783713200205316126) (lf 319523) (lf 319523)) (node (lf 15637995657) (lf 13154607172) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 135256305746036) (lf 1941613) (lf 1941613)) (lf 918813493921341456))))) (node (node (node (node (node (lf 90119) (lf 954852740864573456) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 7895990176750040891422) (lf 1400995) (lf 1400995)) (node (lf 127557845958852) (lf 2056272) (lf 127557845958852) (lf 127557845958852)) (node (lf 68726792233005) (lf 9076870031144286797860) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1188963496839159814) (lf 13087653934) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3154468903) (lf 9298023798844391161900) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 140750642962500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986667575)) (node (node (lf 96217938911371) (lf 1135030262339436640) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796951) (lf 9298113875234985246772) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827027) (lf 8781623031379431981064) (lf 1827027) (lf 1827027)) (lf 3326217)) (node (node (lf 47830836387863) (lf 7084324427007554584600) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 140754333794312) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 7305658333195195957270) (lf 1892515) (lf 1892515)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 918841536568459288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1008893184392478750) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114947140) (lf 1130512369127571492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040935654) (lf 9076897063737167347768) (lf 16040935654) (lf 16040935654))) (node (node (lf 1187977) (lf 1335350) (lf 1187977) (lf 1187977)) (node (lf 385069) (lf 864786790262161454) (lf 385069) (lf 385069)) (node (lf 119311441649815) (lf 138005219033168) (lf 119311441649815) (lf 119311441649815)) (lf 1693418338862825560)) (node (node (lf 44531361882121) (lf 6420241635954756255760) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 16912449590) (lf 35737953558553) (lf 35737953558553)) (node (lf 761941) (lf 140746884251660) (lf 761941) (lf 761941)) (lf 3473693)) (node (node (lf 963857191877664902) (lf 810731499434704920) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105565935485086) (lf 1130533258238197772) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906709733) (lf 108863999754296) (lf 15906709733) (lf 15906709733)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 10603749406) (lf 10000375941) (lf 10000375941)) (node (lf 101166211170440) (lf 8265096195010743402526) (lf 101166211170440) (lf 101166211170440)) (node (lf 6510223437) (lf 1071947981182058534) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 1071986461069115472) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5167521805) (lf 1008911880586788928) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 9298077843139431333934) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 140753461534830) (lf 5973401685) (lf 5973401685)) (lf 9445872513900345000124)) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371881738282) (lf 8265105220901695832128) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778271) (lf 1153003977911222292) (lf 778271) (lf 778271)) (lf 3309863)) (node (node (lf 101715094446217) (lf 8265006119719660945432) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663171) (lf 1130534357884059662) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 129755660517446) (lf 7986798663) (lf 7986798663)) (lf 3449251))) (node (node (node (lf 4765048839) (lf 11544059948) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 7822230229749414133804) (lf 3020251149) (lf 3020251149)) (node (lf 48933972254741) (lf 140754334187576) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 9076897090125446414440) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918828891648401546) (lf 14228676692) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103916265447589) (lf 1008905279020384308) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622493337) (lf 90169080578056) (lf 123709622493337) (lf 123709622493337)) (lf 3187075)) (node (node (lf 117108257235091) (lf 138548129792016) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150015983770) (lf 698134917183275016) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 972858889278717972) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522875)) (node (node (lf 1302559) (lf 6420241643651337650206) (lf 1302559) (lf 1302559)) (node (lf 1468220762288046086) (lf 10403102742) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1908967) (lf 129757942218856) (lf 1908967) (lf 1908967)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 1134996725959720976) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 7084360459103108497438) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127557845958792) (lf 16846258284) (lf 127557845958792) (lf 127557845958792)) (node (lf 139104127590605) (lf 1153056755678101542) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731907719) (lf 1135002774548742190) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810471) (lf 8265060173910305767468) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1071965573368102982) (lf 1761367) (lf 1761367)) (lf 135805928259798)) (node (node (lf 783705509597364358) (lf 6420151563962208682000) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508503) (lf 918839882200645686) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 8707529812508821061644) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 84023517546404981246148614) (lf 7895981166252251250712) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592303) (lf 10403020812) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 1153056754604359702) (lf 1990851) (lf 1990851)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 954846689523949592) (lf 2483101701) (lf 2483101701)) (node (lf 15503515783) (lf 7896071241543333707806) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871749) (lf 1130533259848810532) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902830) (lf 140750642348100) (lf 16040902830) (lf 16040902830))) (node (node (lf 2885787659) (lf 117658683621430) (lf 2885787659) (lf 2885787659)) (node (lf 4362444817) (lf 1008901980485500974) (lf 4362444817) (lf 4362444817)) (node (lf 135804116164759) (lf 1071975468972752984) (lf 135804116164759) (lf 135804116164759)) (lf 1693417238545760312)) (node (node (lf 79724123619464) (lf 94567664025616) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 1008923970718318646) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 9530114062) (lf 15101305045) (lf 15101305045)) (lf 3408159)) (node (node (lf 31337759301653) (lf 8264952076524132401176) (lf 31337759301653) (lf 31337759301653)) (node (lf 141300197728441) (lf 1130538755796418572) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 129754720993336) (lf 16443613413) (lf 16443613413)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 1134996726899245086) (lf 13221666949) (lf 13221666949)) (node (lf 127555698196616) (lf 6641611587432091074604) (lf 127555698196616) (lf 127555698196616)) (node (lf 1513262256791060496) (lf 140754334040102) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16443662515) (lf 140753461166160) (lf 16443662515) (lf 16443662515))) (node (node (lf 5167751181) (lf 13691543628) (lf 5167751181) (lf 5167751181)) (node (lf 31339638464533) (lf 138550143057966) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401625) (lf 76974940848136) (lf 5973401625) (lf 5973401625)) (lf 210014640652350)) (node (node (lf 1220629) (lf 918813493921497104) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 123158993305676) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 108861583835156) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 972878684850667668) (lf 8265060162915189489688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11953940561512599404548) (lf 738675560972320788) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 15570108496) (lf 16577798375) (lf 16577798375)) (lf 3391869))) (node (node (node (lf 10134610055) (lf 1008900885470511148) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 864785690750533676) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762089264516544363790356) (lf 138001863278660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134705544077493)) (node (node (lf 17043571204107) (lf 14362894422) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025317) (lf 7896071253637961613364) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 129751499767816) (lf 778333) (lf 778333)) (lf 3260675)) (node (node (lf 117110136316053) (lf 6641539518842936737816) (lf 117110136316053) (lf 117110136316053)) (node (lf 532541) (lf 882790748243132424) (lf 532541) (lf 532541)) (node (lf 843877) (lf 8781623037976501747732) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 122606218043535) (lf 7527046288075924013086) (lf 122606218043535) (lf 122606218043535)) (node (lf 15503909063) (lf 891797948437413910) (lf 15503909063) (lf 15503909063)) (node (lf 13355938164705535279146) (lf 17181769832) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 878296495001272336)))) (node (node (node (node (lf 1204359) (lf 878296495538143256) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 7896017198347805163550) (lf 11611185285) (lf 11611185285)) (node (lf 13758980235) (lf 16510050422) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 1098979471933440056) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84122371432581) (lf 954862087988478004) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384938639) (lf 138550008840236) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 118757658394704) (lf 65426915254295) (lf 65426915254295)) (lf 7986913337)) (node (node (lf 1187857) (lf 7526956208386795044880) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1135012667535654966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 118756651761676) (lf 1663131) (lf 1663131)) (lf 3277077)) (node (node (lf 118208171548823) (lf 783709901670432792) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 828747552983023628) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 135250937036836) (lf 7047258181) (lf 7047258181)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 774708756708950046) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 7896125284738862252062) (lf 15637733541) (lf 15637733541)) (node (lf 121509793800333) (lf 828753601303609382) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 1062968266563715152) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 138549404860470) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474180087824) (lf 7822284274044454305838) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 9076798002144061571270) (lf 1071984265065775208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701)) (node (node (lf 9731932296) (lf 7084333429808762830864) (lf 9731932296) (lf 9731932296)) (node (lf 106115288703129) (lf 8265060184905422045248) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353237) (lf 135249460641806) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 31337759285257) (lf 10200989720) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922744) (lf 738675560569667598) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 17181376568) (lf 16443547813) (lf 16443547813)) (lf 3285391))) (node (node (node (lf 1543577607) (lf 878297596391964716) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 95669054717996) (lf 11745468587) (lf 11745468587)) (node (lf 16309199059) (lf 138001057972280) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 9003056061838852423768) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552835723) (lf 954875284275494988) (lf 112711552835723) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 8265105211006091182126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510288921) (lf 8707529810309797806088) (lf 6510288921) (lf 6510288921)) (lf 141304224555201)) (node (node (lf 1677893637) (lf 105562780467216) (lf 1677893637) (lf 1677893637)) (node (lf 1564827) (lf 9298167931624653324364) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 129752305074196) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424565)) (node (node (lf 1302683) (lf 123155503644696) (lf 1302683) (lf 1302683)) (node (lf 15369609413) (lf 1130511268542185492) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 16509747280) (lf 16040911047) (lf 16040911047)) (lf 3506557))) (node (node (node (lf 13355901063) (lf 878300895061114926) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 963864884029079596) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 1130531062973005892) (lf 117112149942421) (lf 117112149942421)) (lf 1103514964915290292)) (node (node (lf 25840603750407) (lf 16912449603) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 7822338320538517733428) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 17180983304) (lf 778315) (lf 778315)) (lf 3449251)) (node (node (lf 954862087250813074) (lf 86871619387416) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8389107765) (lf 1044920334828765192) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 101165136543766) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 999903581552459918) (lf 8264916051025648255006) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13356277897) (lf 11007123492) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 17181802604) (lf 16040943819) (lf 16040943819)) (lf 89619861782544)))) (node (node (node (node (lf 1335435) (lf 810737553325326360) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 918821190502891550) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162629) (lf 747687708499165220) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 9076770962947600744504) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268778629) (lf 1135006073083625524) (lf 10268778629) (lf 10268778629)) (node (lf 1071952929991475342) (lf 98967723868206) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151126) (lf 130852286480464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852597337)) (node (node (lf 1140973577) (lf 6420178585559972954128) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 1135019264605519926) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 8707691942095406694412) (lf 6510321741) (lf 6510321741)) (lf 3424537)) (node (node (lf 711652314142883974) (lf 7822203197156533583896) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 516127) (lf 85221547048972) (lf 516127) (lf 516127)) (node (lf 7315693605) (lf 130853024677926) (lf 7315693605) (lf 7315693605)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 89620801306654) (lf 9463472261) (lf 9463472261)) (node (lf 12416491657) (lf 117658348077086) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 91269867634726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315726417) (lf 1062977062656868432) (lf 7315726417) (lf 7315726417))) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 112161863598126) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 1071986464089030764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224719085)) (node (node (lf 10109185075051545919507) (lf 9297942718657935556624) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 516157) (lf 138551351017536) (lf 516157) (lf 516157)) (node (lf 794719) (lf 8560262105793049591822) (lf 794719) (lf 794719)) (lf 3309861)) (node (node (lf 10330573028832560988180) (lf 7527136356769936703512) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 614467) (lf 891797947900542990) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 134153572876356) (lf 7047274535) (lf 7047274535)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 94568939175980) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 810742494550982700) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 1071957876786708536) (lf 16309182611) (lf 16309182611)) (node (lf 8389566517) (lf 8781713156148537688168) (lf 8389566517) (lf 8389566517))) (node (node (lf 112711552835717) (lf 1135019264605519939) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740181) (lf 918833285130797108) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272279) (lf 6124994647185017716744) (lf 15101272279) (lf 15101272279)) (lf 141304157438144)) (node (node (lf 5704425477) (lf 9298077826646756917264) (lf 5704425477) (lf 5704425477)) (node (lf 2056371) (lf 138552827412566) (lf 2056371) (lf 2056371)) (node (lf 141302345490649) (lf 17181081620) (lf 141302345490649) (lf 141302345490649)) (lf 3424567)) (node (node (lf 156136825323532) (lf 9298113859841822457880) (lf 156136825323532) (lf 156136825323532)) (node (lf 15369543813) (lf 1130531059751780372) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 130856380121176) (lf 15503777959) (lf 15503777959)) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 864786790463569966) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062944631225090188) (lf 105564659515436) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 1098986071620747332) (lf 121510330671253) (lf 121510330671253)) (lf 974951)) (node (node (lf 96216999387275) (lf 1135023665269669972) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 972852292208951304) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 1237015) (lf 9297870665461944008728) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 1098963530357309448) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 129752439291926) (lf 1876131) (lf 1876131)) (lf 3211591)) (node (node (lf 352291) (lf 7084333437505344225310) (lf 352291) (lf 352291)) (node (lf 15638143173) (lf 16845930564) (lf 15638143173) (lf 15638143173)) (node (lf 8389501035) (lf 17181868148) (lf 8389501035) (lf 8389501035)) (lf 918823943845543952))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870333050617872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 8264925058224903012382) (lf 1466531) (lf 1466531)) (node (lf 118760544960648) (lf 15570526312) (lf 118760544960648) (lf 118760544960648)) (node (lf 139104127639757) (lf 1153055656032239652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1188963496839159812) (lf 954858789453594670) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 3154436111) (lf 112161729380396) (lf 3154436111) (lf 3154436111)) (node (lf 9002984002601856041108) (lf 108862053679174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 135805928259798)) (node (node (lf 96217938911367) (lf 1135030264486920288) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638441930791) (lf 8265105214304626065460) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827019) (lf 9076870015751124008968) (lf 1827019) (lf 1827019)) (lf 3178765)) (node (node (lf 47832447000599) (lf 7527046284777389129752) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091053) (lf 698136016963354636) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 8707691947592964833302) (lf 1990891) (lf 1990891)) (lf 3457357))) (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 1134993975837900830) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827885064449117683724) (lf 972867689868099620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877742) (lf 1153056756886061112) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1253513) (lf 548918) (lf 1253513) (lf 1253513)) (node (lf 4362461201) (lf 11677384750) (lf 4362461201) (lf 4362461201)) (node (lf 135804250415255) (lf 17181139024) (lf 135804250415255) (lf 135804250415255)) (lf 1693418338862825528)) (node (node (lf 5435957261) (lf 6641602564839673528336) (lf 5435957261) (lf 5435957261)) (node (lf 4362543159) (lf 963886874261880886) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 8707836057283482812428) (lf 8389369933) (lf 8389369933)) (lf 3490077)) (node (node (lf 963857191810515078) (lf 7084360455804573614104) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 1071941932861472780) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 12348686392) (lf 16443580645) (lf 16443580645)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (node (lf 127555698213028) (lf 9298113863140357341214) (lf 127555698213028) (lf 127555698213028)) (node (lf 53331750395921) (lf 1098969578946330662) (lf 53331750395921) (lf 53331750395921)) (node (lf 13651122103080490516530) (lf 140753326932048) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 42334217707533) (lf 1008913531800387648) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579221) (lf 116559910174766) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603545) (lf 1130538762775740532) (lf 48934106603545) (lf 48934106603545)) (lf 9445872513899808129212)) (node (node (lf 14161207443) (lf 7822230214356251344912) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 9298122889031309770816) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 90169885884436) (lf 15101321431) (lf 15101321431)) (lf 3326247)) (node (node (lf 119309428007049) (lf 9298023787849274884120) (lf 119309428007049) (lf 119309428007049)) (node (lf 1728707) (lf 1130485979774369812) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 135253218738246) (lf 7986798631) (lf 7986798631)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 11543273516) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 7896017206044386557996) (lf 3020201997) (lf 3020201997)) (node (lf 64327403610133) (lf 891820488761327684) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 1153052362329145452) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 918828891447050372) (lf 14362001443) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447573) (lf 1135006070465806388) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564368537) (lf 101164197019656) (lf 14564368537) (lf 14564368537)) (lf 3195139)) (node (node (lf 117110136283283) (lf 9298113855443775946768) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 10402988040) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 1107966880113098772) (lf 140752589668572) (lf 140752589668572)) (lf 3350935)) (node (node (lf 1288081174635470870) (lf 6641602572536254922782) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1468229558381068294) (lf 747682760361295894) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1908965) (lf 130857453863016) (lf 1908965) (lf 1908965)) (lf 734170311808974864)))) (node (node (node (node (lf 1335429) (lf 734173610880778264) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 7527082316872943042590) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127557845942408) (lf 15973179502) (lf 127557845942408) (lf 127557845942408)) (node (lf 139104127590573) (lf 972878680488017976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268778631) (lf 98966985687092) (lf 10268778631) (lf 10268778631)) (node (lf 61026049777679) (lf 116559775957036) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106587207) (lf 1098987171132375110) (lf 48934106587207) (lf 48934106587207)) (lf 16577773782)) (node (node (lf 783713206245908618) (lf 6641512492847125954576) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633258007) (lf 12885426230) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 82472767504396) (lf 2056403) (lf 2056403)) (lf 3244303)) (node (node (lf 87421443301523) (lf 8264916047727113371672) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592287) (lf 738675560435449868) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 91270471270436) (lf 1990819) (lf 1990819)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 963853888912908312) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 8265006123018195828766) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1071946881670430756) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 1153051260133146692) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9597722763) (lf 117660831105078) (lf 9597722763) (lf 9597722763)) (node (lf 532525) (lf 1135002771930923054) (lf 532525) (lf 532525)) (node (lf 135804653068487) (lf 1130538760896692312) (lf 135804653068487) (lf 135804653068487)) (lf 2072827)) (node (node (lf 79724123619464) (lf 7822194185559232315408) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639449) (lf 1135024762163740726) (lf 3825639449) (lf 3825639449)) (node (lf 15101305037) (lf 118756785979406) (lf 15101305037) (lf 15101305037)) (lf 3440927)) (node (node (lf 48929945346069) (lf 9297969744653746339864) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115624304824) (lf 698139315632504846) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 130854232637496) (lf 15906676933) (lf 15906676933)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 1134993975838007326) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 783720896786710572) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 882806692436803640) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1108019656671526992) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017446539126980612) (lf 13690830915) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 7896161322331974303790) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288981) (lf 9076428662987640897544) (lf 6510288981) (lf 6510288981)) (lf 210014640521278)) (node (node (lf 1677893651) (lf 9664118800) (lf 1677893651) (lf 1677893651)) (node (lf 2056381) (lf 138552156323916) (lf 2056381) (lf 2056381)) (node (lf 53332690018385) (lf 9932767252) (lf 53332690018385) (lf 53332690018385)) (lf 3195187)) (node (node (lf 7969822186296669536392) (lf 9298077831044803428376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953940565910645915652) (lf 747682760227078164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 15838576720) (lf 15638257863) (lf 15638257863)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 1135001675037114412) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 918828887084285996) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632852) (lf 972885282054144068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513980628)) (node (node (lf 17043571204103) (lf 15033172035) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025301) (lf 8265006135112823734324) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 130851011411976) (lf 761939) (lf 761939)) (lf 3293443)) (node (node (lf 117110136283269) (lf 711652307632373784) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 1130512367248523272) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 9002983966861419020308) (lf 827427) (lf 827427)) (lf 3522881)) (node (node (lf 855771350710796430) (lf 94568603549726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14430036103) (lf 85222218137622) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 130857722298476) (lf 16040960235) (lf 16040960235)) (lf 783715955024183312)))) (node (node (node (node (lf 1335431) (lf 783709901133471768) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 8264952079822667284510) (lf 15369347237) (lf 15369347237)) (node (lf 15772246155) (lf 16846340214) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 140749837041720) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731907717) (lf 1008905279020367907) (lf 9731907717) (lf 9731907717)) (node (lf 131404458745999) (lf 9298113870836938735660) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426780905495) (lf 127553751547984) (lf 65426780905495) (lf 65426780905495)) (lf 7986815065)) (node (node (lf 9346855575561) (lf 83572547584016) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 13690830902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 129751768203276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211543)) (node (node (lf 118207768879239) (lf 7084333434206809341976) (lf 118207768879239) (lf 118207768879239)) (node (lf 516151) (lf 882790748511567884) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 17181212708) (lf 7047258149) (lf 7047258149)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 783715955963707422) (lf 2483200005) (lf 2483200005)) (node (lf 12416508041) (lf 8265060166213724373022) (lf 12416508041) (lf 12416508041)) (node (lf 130305886822541) (lf 882796796832153638) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 1071975465952673872) (lf 7449944145) (lf 7449944145))) (node (node (lf 13624270987) (lf 12885426211) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 7896071250339426730030) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1130537662458789992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711436585662906428)) (node (node (lf 1204243) (lf 7527055287578597376016) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 116561118134336) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 17181032462) (lf 16980353229) (lf 16980353229)) (lf 3195173)) (node (node (lf 48929945329673) (lf 963853888912801816) (lf 48929945329673) (lf 48929945329673)) (node (lf 140750441906360) (lf 747682759824424974) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 13153992772) (lf 15369543845) (lf 15369543845)) (lf 3408241))) (node (node (node (lf 2617319431) (lf 810742494416699427) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 7822203208151649861676) (lf 11611234443) (lf 11611234443)) (node (lf 14295916691) (lf 972878684984377400) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 9076843038133824847960) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743109) (lf 1008918477656555596) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 9298122879135705120814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509781) (lf 8781316786604770230280) (lf 123709622509781) (lf 123709622509781)) (lf 17249042656)) (node (node (lf 3556974613) (lf 7822284257551779889168) (lf 3556974613) (lf 3556974613)) (node (lf 2056383) (lf 117661971955796) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 130851816718356) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506485)) (node (node (lf 1269907) (lf 138548666662936) (lf 1269907) (lf 1269907)) (node (lf 13758931077) (lf 891797948303196180) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 2097232) (lf 16040911015) (lf 16040911015)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 95668450803758) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 1008900880973873196) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771141) (lf 1062957274601717828) (lf 134704738771141) (lf 134704738771141)) (lf 1135041811574325428)) (node (node (lf 81604190059559036492267526) (lf 16913031292) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 7896125296833490157620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 7305658325498614562824) (lf 680011) (lf 680011)) (lf 3514795)) (node (node (lf 7822230218758660702340) (lf 7822131139562495524888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499757) (lf 1130531058946473992) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 108861718052886) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 8191210140077751713934) (lf 9297933719155262193694) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15638143175) (lf 11141341222) (lf 15638143175) (lf 15638143175)) (node (lf 15772246187) (lf 135255903092846) (lf 15772246187) (lf 15772246187)) (lf 864780748316999696)))) (node (node (node (node (lf 1597579) (lf 89620398653464) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 10603642910) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 828752501791981604) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 9003056044246666379320) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1122437) (lf 105564055535670) (lf 1122437) (lf 1122437)) (node (lf 1071961176664260750) (lf 7896017207143898185774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 138004682096720) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7852597305)) (node (node (lf 44531361898505) (lf 7526983229984559317008) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 14227767350) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 972854491232206860) (lf 8389402717) (lf 8389402717)) (lf 3375389)) (node (node (lf 7895918115861830975622) (lf 7895990173451506008088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575599) (lf 972862741059141644) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 134151559610406) (lf 7852564549) (lf 7852564549)) (lf 3440987))) (node (node (node (lf 10000343173) (lf 864780749256523806) (lf 10000343173) (lf 10000343173)) (node (lf 15637880997) (lf 123155906297886) (lf 15637880997) (lf 15637880997)) (node (lf 1062970472097464460) (lf 972868789379727398) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 893033) (lf 1071984262045827152) (lf 893033) (lf 893033))) (node (node (lf 3020005387) (lf 954868685058244672) (lf 3020005387) (lf 3020005387)) (node (lf 16308936883) (lf 7822338317239982850094) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 1130537662727225452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224653533)) (node (node (lf 10134659219) (lf 810727101388193808) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 7896161332227578953792) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 1153056754067488782) (lf 6510338079) (lf 6510338079)) (lf 3326245)) (node (node (lf 10330573028832560971784) (lf 105563317338136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 680003) (lf 85221681266702) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 135253084520516) (lf 7986864231) (lf 7986864231)) (lf 3375481))) (node (node (node (lf 4764852231) (lf 864785697394393132) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 7084360466799689891884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929188018558074372242) (lf 1130534360702631992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 1153051262549065832) (lf 7852433461) (lf 7852433461))) (node (node (lf 774698310208405636) (lf 1135019269370642508) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025331) (lf 12080037940) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622509721) (lf 7305586267904576503816) (lf 123709622509721) (lf 123709622509721)) (lf 17248813248)) (node (node (lf 5704687637) (lf 116557896908816) (lf 5704687637) (lf 5704687637)) (node (lf 1400987) (lf 138553498501216) (lf 1400987) (lf 1400987)) (node (lf 141302345474265) (lf 8707691946493453205524) (lf 141302345474265) (lf 141302345474265)) (lf 3359035)) (node (node (lf 156136825651220) (lf 8265105198911463276568) (lf 156136825651220) (lf 156136825651220)) (node (lf 117111747289221) (lf 1071941933398343700) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 134154915053656) (lf 1908841) (lf 1908841)) (lf 3441023))) (node (node (node (lf 9739988966106397196292) (lf 918829992434565166) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062952877763674252) (lf 7822284272944942678060) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470204565) (lf 1130537660042870852) (lf 134704470204565) (lf 134704470204565)) (lf 974935)) (node (node (lf 87420906365063) (lf 1135023662652096579) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 123157382692916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 1107960283043332104) (lf 1810635) (lf 1810635)) (lf 3211529)) (node (node (lf 17044108140563) (lf 6420241640352802766872) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953559213) (lf 1130537656016338952) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 130851950936086) (lf 1925351) (lf 1925351)) (lf 3227975)) (node (node (lf 417827) (lf 7527055295275178770462) (lf 417827) (lf 417827)) (node (lf 14564237449) (lf 13288824902) (lf 14564237449) (lf 14564237449)) (node (lf 8389501005) (lf 17181884534) (lf 8389501005) (lf 8389501005)) (lf 918841536031588368))))) (node (node (node (node (node (lf 1106053) (lf 1008895936393117712) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 9297942726354516951070) (lf 1351717) (lf 1351717)) (node (lf 127556637982856) (lf 16846225512) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104127639725) (lf 140748629082150) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84122371432583) (lf 1008901980485435427) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449468967) (lf 7822338316140471222316) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 138001997496390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577872102)) (node (node (lf 6420178585566483398790) (lf 5829855753602429288464) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 9298122882434240004148) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 1153056753664835592) (lf 2056415) (lf 2056415)) (lf 3195149)) (node (node (lf 30238650327059) (lf 94568200896536) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564735) (lf 698139315498287116) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1153022669743390742) (lf 1925315) (lf 1925315)) (lf 3490125))) (node (node (node (lf 872488965) (lf 13087473688) (lf 872488965) (lf 872488965)) (node (lf 11745419399) (lf 105563719991326) (lf 11745419399) (lf 11745419399)) (node (lf 100344827939109294114947084) (lf 1044925283906158628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 1071964470836330564) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1138699) (lf 1597494) (lf 1138699) (lf 1138699)) (node (lf 532527) (lf 954858784151748654) (lf 532527) (lf 532527)) (node (lf 135804116164807) (lf 17181925456) (lf 135804116164807) (lf 135804116164807)) (lf 1693418338862694456)) (node (node (lf 5435957257) (lf 7084324422609508073488) (lf 5435957257) (lf 5435957257)) (node (lf 3825655833) (lf 1008922871206674486) (lf 3825655833) (lf 3825655833)) (node (lf 761933) (lf 1153051256375050252) (lf 761933) (lf 761933)) (lf 3522845)) (node (node (lf 1253401) (lf 7527082313574408159256) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702584) (lf 1098963530625744908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 118759604551736) (lf 15638241477) (lf 15638241477)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 954852741804097566) (lf 13221601413) (lf 13221601413)) (node (lf 127554490237064) (lf 9298122870339612098590) (lf 127554490237064) (lf 127554490237064)) (node (lf 5436448785) (lf 1130538757541249062) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 1099009158747635792) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020005381) (lf 1135012670153392192) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864371) (lf 117659421818926) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288983) (lf 140754334679156) (lf 6510288983) (lf 6510288983)) (lf 9335178535360133824700)) (node (node (lf 14161436819) (lf 9297969740255699828752) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 116561923440716) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 91269397528596) (lf 15101321375) (lf 15101321375)) (lf 3162411)) (node (node (lf 828746454143238280) (lf 112160387203096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042086981) (lf 10403086356) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 17181491270) (lf 6912794663) (lf 6912794663)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 13087637548) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 8264952087519248678956) (lf 7315234853) (lf 7315234853)) (node (lf 64327135043605) (lf 1130512371275055172) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1153055660864077932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918828891648401540) (lf 14362632278) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859493557) (lf 105565196386356) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101272217) (lf 9127460872) (lf 15101272217) (lf 15101272217)) (lf 3219847)) (node (node (lf 99516071190661) (lf 6346391613663047041048) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575925) (lf 1130494775062216712) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668568) (lf 140747421122580) (lf 140752589668568) (lf 140752589668568)) (lf 3375425)) (node (node (lf 1288081174635470862) (lf 774706000950558750) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12027736550504384708614) (lf 882790749182656534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 134155988795496) (lf 7449976939) (lf 7449976939)) (lf 734173610343907344)))) (node (node (node (node (lf 1597573) (lf 774702701744513048) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 98966650126366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7181279307) (lf 16846274670) (lf 7181279307) (lf 7181279307)) (node (lf 130307497500845) (lf 1044936275599687736) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268778631) (lf 864790095440904244) (lf 10268778631) (lf 10268778631)) (node (lf 96218744414351) (lf 117659287601196) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254343) (lf 1107994370387132486) (lf 65426915254343) (lf 65426915254343)) (lf 7986913385)) (node (node (lf 783713206245908614) (lf 684626311821590544) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633159703) (lf 963875879145439286) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 107761535320076) (lf 1728667) (lf 1728667)) (lf 3490067)) (node (node (lf 118207768879251) (lf 9297933715856727310360) (lf 118207768879251) (lf 118207768879251)) (node (lf 532543) (lf 1130493675819008012) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 11006509092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 1008913529116033048) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 9298023791147809767454) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 1098968479434702884) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976937) (lf 9076870049835984470086) (lf 7449976937) (lf 7449976937))) (node (node (lf 11476770955) (lf 123156241842230) (lf 11476770955) (lf 11476770955)) (node (lf 368657) (lf 7527136368864564609070) (lf 368657) (lf 368657)) (node (lf 122609976533143) (lf 1062977065811017832) (lf 122609976533143) (lf 122609976533143)) (lf 2056435)) (node (node (lf 9731948684) (lf 9297933711458680799248) (lf 9731948684) (lf 9731948684)) (node (lf 4362543129) (lf 1135030259721961526) (lf 4362543129) (lf 4362543129)) (node (lf 16980386013) (lf 129751902421006) (lf 16980386013) (lf 16980386013)) (lf 3490079)) (node (node (lf 31337759301641) (lf 864774695634255896) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231151800) (lf 698140415144149006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 134152767569976) (lf 15906676901) (lf 15906676901)) (lf 3342691))) (node (node (node (lf 1105927) (lf 783720896249823267) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 7084333445201925619756) (lf 3154485291) (lf 3154485291)) (node (lf 7718232147) (lf 891813891691561016) (lf 7718232147) (lf 7718232147)) (node (lf 16577880243) (lf 140753863868496) (lf 16577880243) (lf 16577880243))) (node (node (lf 95117487743115) (lf 13691805772) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 8265096203806836424750) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287332377) (lf 78074452492296) (lf 53332287332377) (lf 53332287332377)) (lf 210014103650366)) (node (node (lf 3556941843) (lf 954842291477331984) (lf 3556941843) (lf 3556941843)) (node (lf 1564851) (lf 9298113888429124780108) (lf 1564851) (lf 1564851)) (node (lf 53332555800657) (lf 118757188632596) (lf 53332555800657) (lf 53332555800657)) (lf 3375413)) (node (node (lf 972878684850667656) (lf 116558433779736) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97926681115943859833552900) (lf 828747553519894548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 15972810832) (lf 15638257831) (lf 15638257831)) (lf 3441021))) (node (node (node (lf 13355835527) (lf 1135014320024813612) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 11543167020) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726246480931749908) (lf 1130522266879852612) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1135041812513980596)) (node (node (lf 25840603766799) (lf 15033983072) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996881045) (lf 9298023803242437673012) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 134149546344456) (lf 761931) (lf 761931)) (lf 3350935)) (node (node (lf 810731505810817156) (lf 7084261376612771282968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094074925) (lf 85221278613512) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 9003074038853966594068) (lf 843843) (lf 843843)) (lf 3547567)) (node (node (lf 999886538786652302) (lf 7822194193255813709854) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035945575395639430) (lf 1044920335768289302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 134156257230956) (lf 15906726091) (lf 15906726091)) (lf 878297594512916496)))) (node (node (node (node (lf 1597575) (lf 783715955561054232) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 9297969747952281223198) (lf 12148056197) (lf 12148056197)) (node (lf 1053954476615417994) (lf 2097307) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 8560262128882793775160) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731907717) (lf 1008905283517022260) (lf 9731907717) (lf 9731907717)) (node (lf 855780147877691534) (lf 9298122878036193493036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 129752774836304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986815033)) (node (node (lf 1140973581) (lf 7822104113566684741648) (lf 1140973581) (lf 1140973581)) (node (lf 93696104703966975552176150) (lf 963882476215304246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 135249326424076) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 118208171532435) (lf 7527055291976643887128) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 1130511268005314572) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 11140726822) (lf 7852630117) (lf 7852630117)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 878297595452440606) (lf 4630683653) (lf 4630683653)) (node (lf 15637880999) (lf 9298077834343338311710) (lf 15637880999) (lf 15637880999)) (node (lf 1062970472097464516) (lf 891803996086911014) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909417) (lf 1098997064119550032) (lf 909417) (lf 909417))) (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (node (lf 3691421747) (lf 8265006131814288850990) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1108013062084804712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1711436585126035516)) (node (node (lf 1543675923) (lf 95667175669776) (lf 1543675923) (lf 1543675923)) (node (lf 12953526425) (lf 117660629778496) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 972855590743834638) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 48932092846101) (lf 1008889885857595416) (lf 48932092846101) (lf 48932092846101)) (node (lf 565315) (lf 828747553117241358) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 129755526299716) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 810742501865848876) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 8264925065921484406828) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 1130522266074546232) (lf 16309215443) (lf 16309215443)) (node (lf 8389566579) (lf 1153052360986968152) (lf 8389566579) (lf 8389566579))) (node (node (lf 112709673787525) (lf 1008918479804039244) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 9298167915131978907694) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384981) (lf 1153002877594271752) (lf 14564384981) (lf 14564384981)) (lf 17249042624)) (node (node (lf 5704458261) (lf 8265006115321614434320) (lf 5704458261) (lf 5704458261)) (node (lf 1466539) (lf 138552693194836) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 134150351650836) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031)) (node (node (lf 1269899) (lf 7896161310237346398232) (lf 1269899) (lf 1269899)) (node (lf 15369674949) (lf 85222083919892) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 127557845188696) (lf 16577781959) (lf 16577781959)) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 107214061092910) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 1135001672419295276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307415701) (lf 1130533261996294212) (lf 119311307415701) (lf 119311307415701)) (lf 2023543)) (node (node (lf 9961448974183116652550) (lf 963886874261880899) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 9298077846437966217268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558297154291384394) (lf 8707691939896383438856) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3547567)) (node (node (lf 954862087049461892) (lf 7895918115857467949080) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107757) (lf 1071941932593037320) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 10066984982) (lf 1990885) (lf 1990885)) (lf 3342661)) (node (node (lf 303139) (lf 6641611579735509680158) (lf 303139) (lf 303139)) (node (lf 14564253833) (lf 16845684774) (lf 14564253833) (lf 14564253833)) (node (lf 9224444023324234301610) (lf 17181818990) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 864770297789153296)))) (node (node (node (node (lf 1335443) (lf 864780748853870616) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 954849988058726430) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 882795697320525860) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 9076843020541638803512) (lf 1957999) (lf 1957999))) (node (node (lf 10268844169) (lf 112161125400630) (lf 10268844169) (lf 10268844169)) (node (lf 1071961176664227982) (lf 8264952088618760306734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 138005084799056) (lf 119311441748119) (lf 119311441748119)) (lf 7852466233)) (node (node (lf 5435957263) (lf 86871082516496) (lf 5435957263) (lf 5435957263)) (node (lf 31339772813337) (lf 14362001462) (lf 31339772813337) (lf 31339772813337)) (node (lf 794717) (lf 1062926485121794060) (lf 794717) (lf 794717)) (lf 3391773)) (node (node (lf 963857191877664914) (lf 8264925054926368129048) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953575583) (lf 1044920335097200652) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 135251071254566) (lf 7852564517) (lf 7852564517)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 864777994370547742) (lf 11074084997) (lf 11074084997)) (node (lf 15637717129) (lf 138549069316126) (lf 15637717129) (lf 15637717129)) (node (lf 8707854107422429315212) (lf 1044926383417786406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893009) (lf 1099005860212703312) (lf 893009) (lf 893009))) (node (node (lf 5167489035) (lf 954868679756505152) (lf 5167489035) (lf 5167489035)) (node (lf 16308920467) (lf 7896125293534955274286) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 1099009161364930670) (lf 1777753) (lf 1777753)) (lf 139104664527069)) (node (node (lf 12013707411) (lf 7084360451406527102992) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 8265096213702441074752) (lf 516147) (lf 516147)) (node (lf 778327) (lf 82473304375316) (lf 778327) (lf 778327)) (lf 3162407)) (node (node (lf 84122774184073) (lf 7822284261949826400280) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 1044920335231418382) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 17181474884) (lf 7449927751) (lf 7449927751)) (lf 3408249))) (node (node (node (lf 2617434119) (lf 918828892922937388) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1130537659237564472) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 9076870068527682142312) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918813498284261508) (lf 14228414548) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 954862082686631988) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 8707538817509052563464) (lf 14564384921) (lf 14564384921)) (lf 141304157438144)) (node (node (lf 83418980840614172431630340) (lf 117657408552976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056363) (lf 8265105231896812109908) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 9002839851673342902292) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391803)) (node (node (lf 156136825651212) (lf 9298122867041077215256) (lf 156136825651212) (lf 156136825651212)) (node (lf 8412670172895966150788) (lf 1130537656821645332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 860263) (lf 135254426697816) (lf 860263) (lf 860263)) (lf 3473791))) (node (node (node (lf 1188959098322862084) (lf 918841538044854318) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062952877763625100) (lf 7896071249239915102252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002018649834406084) (lf 1107993270875504708) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 974903)) (node (node (lf 96216999387271) (lf 1008923977362178134) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 138550545711156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 140746615816200) (lf 2056413) (lf 2056413)) (lf 3227913)) (node (node (lf 17044108140551) (lf 6641602569237720039448) (lf 17044108140551) (lf 17044108140551)) (node (lf 16980123837) (lf 1130538755527983112) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 135249997512726) (lf 1990887) (lf 1990887)) (lf 3293511)) (node (node (lf 1351843) (lf 95668115193886) (lf 1351843) (lf 1351843)) (node (lf 15637979273) (lf 16845946950) (lf 15637979273) (lf 15637979273)) (node (lf 8389500973) (lf 9076626836764408348708) (lf 8389500973) (lf 8389500973)) (lf 9664225296))))))
set_option maxRecDepth 524288 in
private def p26660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192c1b147cb8d761f2c3364f7383f20154042c5c51ee5020e2f686168003020c00080849f8b0edc01683cc9f8717243134fab9f56184a7e0c6470d7619b27dfc71f0e553d7612d83628ee73d743b94fbd805a12ea7ddc1f90b8e08927b4c1f9035e0c1c7b480829f730a141114fb78772170c24783e68ef31de40d787c50df602027dac47702e13ece77c877a9f631e843a144a18942127c28a4faf850e088a7d6c6151f57161433644bb876e167423083cc897312e428184ba9f53136422884b69f4f118c1e64717861e1c5a7d2c5c3092a0f9a7d1c0810e031e84380471783f21c5a386c7bb0e193e86005800703351ece0fc82231ece020238bc5bb00be089217fc7b30e2d0bee17f834705f53e7e29d839b0d9a3e7673c81e49f3714ac7ccc5450ac137ee0c98549096d29766fd8aef06ee29726fdc36d06ce0da453441a3834635240da8da6834706cc0dc8d4e833f068c009819e99df37ec6ca82d11ab5338e6688cef05a2338a7cbc13d02dd19d6295867189c2158230ec6750aee19c230cc61d0aea18625a0c65b0cba2d027cac6d70acd3e4e2da821c88e711cc28a4f918bda18927c7c0ad01b93e36323866e9c6f14bc36b4e1392de25ac18e896c9c1f04f40ce4e0d8892111c5a5469b8d3638fc718869f1c1d1a6e34d8e370d3a383234dc6a10d36384a346c0ad01c11a26344857f0d193e2e30886d49d4b074c75285149f130e747844f8786a209e22b4c3bf0a5614b41ef45678ad213e42b347638fc60d0c3b787629f0b0c543ee875b8f861d6a7c1c39d0c493e062a385609eff02b406f4f7d83ae037a7bdc0ad02110b6e16d816e9ef3080c12a80229eef015c7ad4f759cea0cdc0b74f738612089272cc39d0759388e2e383e587720f9270dce230d3a1a6c70d4e239c461a8472c4f718ba6188a7b7c3b900c60f9a70bc6930d22385a7b6c34b06ba09da7b5c2010baa163a7b4c2251ecf18a437d4f65847609da7b1c281021d3336092812719993d867b089470cb225127b0c65b0cba25927afc07f0e6b1cd47aec7c70df91d2e3dd874a9eb70ee41f28f5980fe3d5e3bc87c50df53d56009801902113d4e3478ca29ea3094c14b4f4f88d23d363e7878d8f861e327a5c58f0d5e193428a420f83ee3bc410747cb89c21b7a378c7cb0de23d263d285528f831f3c35386f38de61f021e5c3b707953d1e3e287789e8b14042898438841707dc1054f43852e189a7a0c2270c4d192635786489e7f0edc2c983ca8c93192428a4f3d9e7a049408b8d2a9e7b342408f8d109e7719a43614f39827a05c2073c1930a9207d2071c0e30012039a79bc53107a210e279ac39303020792799c6650cc2163a277c3770c061ada214c7a70f521daa0f8c1d303e1109621284ef08513cc624d8ef30e591b162a9846503b90ed629a86c482f31ab436186c50c8e16ac2c7417382e6002c0bc43b3876a0d141d946e78dfa1b9600286e70dc93cbe2aa8f2d8d9e3cae73b87a28e371f0c38d4f298b2a082a793c01903393c961df81ff009a008a791c4510a293c862d6843107bd3c7e12982768e231f1c3884bc397862f0428a47758f421dd278ec7c70e691a2e323868a9e3704fc1b14f19827a1cf602482f302e91bbe377873c8173075c05c4f0f8ba6176c14c47318426008a37bc7310aaa1bdc3d547299e1e1ca278bc61f05393c562f68622845b08041164f138286066a788c13d03353c3e3ec87a29e1b058c0b480229e1716143374f0984a60a72783c53109010fbe1e083ee9e0b3bd42aa4f038782176c1f74f018402176c11647098f761c2277fc37f07611c4e3d987129dfb191c3364efb8d5a1b1277cc7c70ee51e463ec87909def1c7c3d24ef59d061e923cbc7a90f2d3bce37987949de31dd43d0873a9ddf14d421f4eed86fa3ad2775c7530f861c82774c193039d3b9e1298ea89dcb074c0eb81089dc7196c1b986b49dc317b430a4edf86360eb276ec5d10c451f5e3eb87d90e9d3b6e12982989db3094c307821504f13b5e33f8df49dab15cc3434de79bce1a6c34e8da69bcf36a434f8dd69b5f36bc6ee86a11bcd3b4e2bf85850c453b462b985750c453b3e15a82d49d9b1bd43e94ecb83be1adc05d85f91d693b262e886869d330dd474c4ec78d9a3b1673b87c89d871f6c760ce831d593afe1be83ac9d5b0dc47564ebd86fa3aee19b83ac9d730ccc7394eb7840608141b14eb39d660e9a75ac25304f93ace39286ce9d63104c28a4eaf8d5a0e1430886c68df31be43ab83149d5b14a432d86b49d573a4c1d347478ed21c7e3e6871e8dc71b8c3a382509d530844753c38104ed3a960a281f08ea31f343a84ea387860f1428a4ea1856e0b5a74fc44d09353a7616c8e969d37077435a814b0caa120a74cc5290bfe1ada74bc25307020d8a74ac52903b93a4e74187689d2314a435a473f82d60742315c7330c531f1439f410f8c5215f4315410d821a0044087476d8dee1db2747c6210cfe1b2a746c6211d17150c3674e89873a1b5a743c13d004507ce0e981f29d0b11442414e838f9a1f2a740c065021139fe3b38e7d8fb21ca273dc1e71cf31f84397c7a90e5d39de3ec87d69ceb0cc4739c37b075939c61c082788e4b1f5c3ec87668deb1bd43924d1f9a3e18cc6904e6f8a3e0dac0ee4e6d8a7a0e340f24e6b814a07422acc411086d155e2ac84eb0aad) (q (ReplayFast.packedGroup 6 0x114425a50b38caa0be2858c54509ba158a857cde7087942b629285fd21570de435b50a984de0d8c160857700c1429e1418312a14b019408850a381b209f2850c5211dc5427e33f8314a10b1a0c15b9084a13b0dfc841507b874241ea84dc4c70aad39ee1cd8e7b0d9942660aa81dca12f1f6c7418ee2a12b052c0ee4f879f0e0eb2849c5210cb21ad2848c6591d21423e76286b4a11b1a9c845c6f30fb942263a487e0a10f1e3423450858ec61b42841c39d0761420634186cca0ff0e5433f86cca0fb140c23f507b82021ee283cc337076541de080829ca0eb1bcc3e75073813e04aa3cbc7970fc11d963b287d28d571f3c37986aa9b070dcc77181550fa61bd40ee4cf5882e14523e8c7d10f0a109a38cc71f0e31337613b82570c25336e2d5866f00c31614309405f9b06017c031806119b5017e6c18cf500be33726c1c05300aa015c6c1507180aa171c0408f5707d141be2d08030a0db014408d807aa0d706cc815873500013a1e0358e86a0d3049c00050678b8e088a832c03102423d7a831c70100014186036900a8e7b11e439e4fd580d63f540d2505f82420002804d0090df9417617481729f9b119c7e6505b830e1b9282cc02920250b2e1658208a0af1d0c380807ea0ab167c168807b20a71cd410650518a9207ca827c25f0262038a826c64b0581412e0218176a093004c0b750478b6a01341ef50458ed20e9a821c02d010141062c285750ce53f9601380511fc91106220820ca07f1684809468d8b420f2c105841904be1a327d7c5c11f5d40f613280cca07717043ce5035859a40d281cc419206f16841e550358b3e08323e6c5a10f9940ce2df802702463dda2fbc4110bed1106220815ea06301fc7b38222a05f01447e88f5700f940b6370870501993f260328129015a3f22018c03104ca082a815c03720530b2c10650278f1a13da812c4f9096d408e06c843aa04305ac742501f831e052280ec39d1ce9406e24090198a06158280bc0390b42404c16590158eee1bbc106501388c60f32808c5a104163bc41e6473986fa0eb41a8827c88831c4c39c443b887613f4220500f9f92403600c81a08f67171c03182870f653ff601b8ffc9f93171c03186291f92088a805c2930baa08b21f3c06107cd02be13785f1015d3f2e02e8fd105123f2a804cef90795401e12d858ea00b19f44e8500388fa0f7a800c289126d09762be8612815f02bc12e4fff873e0ec27fec46307913fee2d683de9ff30bb423f4ff78ba60fba7fac52b09011f0e02d87c29fe719046c74fe18a5a10da7e7c16502913f362ce83cc9f6706141f4470d8e1a03da7d8c5050ac93e9e1cf81ec9f4b2b1c0c48aa49e77250c19589528e1b1c343744f299f660fa270bc4810a1610e26f3c5050ac136be05486e49847104c05c47d99842308c28a47cd883a0f2a3e5c05b1fc11f1e2dd82228f8b3ec47dd42c584c60b1437547b38f66388a3e1ce230b8e0a143d947bb9da63e9a3dcc54703e51ede2e48f148f671e043a282228f631c4c00246c58a3e1b123d7c5ab0f951eb62ec86868f5301543d947a780c63f323d0cde71b5d1e7e0288fe08f3b01547dc479b80c63e923ccc0631f9d0b6e09f82da8f131a3c70b41f783ee3ca23b7c6ad1e7508260fb8208841b07dc10643c9876e0f221e7c3b7079d08860fc8220844707e411143e387720f8a1f4c3b907d11c9e3b787268e931ea43a4413b8f5204ea3c3c7a90f4d1d963d487868e071d9438146ed8f421bb23bfc7a10efd17ae3db85ea8f0b1edc3c247538f861d4a322c7cd0c891c3e3e6870e8dd71f3437547838f9a1e0a3a6c7d90e991d5e3ec875684a31eec12847618f761e2215cc7c705711c1e3e387068dc31f1437046458f7219122f5c7b10bd515c63d785708ebf1eb42b844f78f3a13da3a6c79909ed1d263cf84f68e1f1e6c27b43438ec20d0a375c75f06850ae63a682b884a31d24128413b8e1e04ea002c6eb00091ba637480048dc31b8400246ed8dda00127d6c6bb0b563eb27f8c5850c293f4602e8fd09fdf13547cd4fbb80c63eea7c9c1ff1f25388e0318e2281cf074c07343b58d5a0ed275fc39d1d7d3c861df8f20829307540a446538d5e194a12ec20304b9105e1e18416843b07fc10e43df877e0f7a2fbc6b10bed1b0e35686c28d831ab436042c1840a0b0222ec3c508b907be0e981ee83eb074c0fa41ed83a607b2363c6ad0d8d3a461bc8e909e0301d47804eaf8a6a3aba13fc18d004509ee13d834904fd3fb60a581ca9fd709d41b14f03806e3c0a7f4c5ed0c251d163b287449fcf104c21e4fa78ba21a12797c53b1e5d1e2e3e6878a9e070edc2c98fa687cf0ee41f3447b80ea3c0a239c47b08e50f361db83cc844b07e41124fe5822a01fa7e0c5ab1f813f8e01481b501010f9e24883e69f5f07e47d7479589ee1e543e1879c9fc316ec7dc4fdf80de0fba7eec12100fd3f6e3238fd98bb21a12256cf6700f5129e25684a69faf14c4241470b8f8a1c2a7eac01902211d763ec875d06853f4e1c082fc9f7307e47dc4fcd89223f32041c5a301053f462df83e49f9b0ee42e38fcd1f9f0c1c7dd44898c8e1a1a242c48509f61222345c5cb0d153f367d883e69f9703dc386877c810b07e40424fc98502042a7d2c3b9061e3e947dd8fb19f621dfa219c433085a1452253c4a70a293ede02b8fb69f8f) (ReplayFast.packedGroup 6 0x84c30b516f8006452461e85ed0b46144c1ae834b0a0209dc1f8916d8872185a61ecc3d16de2dde31c8b76987b450c8a480030b460f04289835d03aa0d2c28081d7187a2e4402a916d087245a403f86fb0c523ebc8b78ba4a2e3012c5eb44ad80aa12b47d74c3da286452400185a30782144c1ae81d5069614040eb916d087230f48b7c5ed0c2e09dc0ff8730987b009c1e081d503ae45bc0ff8023009230f402a807f0dfa1bec77c86291f5e326c63c8bdd083a3ff41fa8caa987b45bc0eb81d5078207fc0118049187630d45e6841d22e21bf477c8ffd187945c600081b5187b0fd461e516f804e45bc61d8c3518363bc68378ef10f9945be013805500fe1bf437d8f1d0c523ebc616906f18f145b61f89149a2a207540eb8b9f16e6325461f914918e23c94123514980aa0484013841d00fe1bf437d8ef90c520f2c2b5879d044645245df516b9722310c61b8fcb1769455e14c9156a2d3009c0168b94a2cf459c15382a3124d3c2e7858614a2cf248c1568932a2cb16fc7bb51638b4241928b0c73b0eea0f2a8afc02b004e2e32888c0492221457631b8c0ca2b7044409551558c6e322a7acc0571eb240228a8c641180145261409156985330a45f35143824e04845cd4fcb8152045c7e551418ba23c5289fc3d5004544f62e98f149f2f012c7cb500980ae0fa27fcc02d0372417c89e4cbb8bda3daa63ac1d50a02143c0b88ff902dd30a60ea81d3094606725e7c6bb06ba0d2c7d6861d1743086c13b487f80ae214e0dc808080f71cd403d40038006302239bc34b06b22a1c0ae8ba114be0cd417a40418152045c066400386960d7413e885300062d9439b804117f214042898041087e09a421080951252049460047378a2614045b18041007e00f421f8c290c7a2e7c8a48401170e2e54280850f173a12042318a868007000c5c547098b8e454a001c003006318f4602400390a6009443f859b228600942cd80310e6e1c24090826920ca000c066841f22920fc4642487f824209a4429802506960d7413e851303aa14040eb887f18ea3c940248217047a10fc8a48a5f19762f345e88bcf00aa1664196900900f532ee280850f02ba0554543898509ca1202657c3cb0ee71dcc03f4c758c7e363a43fc87f046631d464bc1d703a60a4c0884c75824209a403c834b06ba09f42898501087a04b46c7841f1251310629e911c978704445e14ba182ae261243fc6331819214e0ea81d722a231d40ff8f250046214c43f826922b521fe2808513087e0d741a98ba11976325c14c8c41050e032c43f4c97846618dc657485398120d2c1ae827d0a02144c0eb81d518ea3c9421f81ff0046081c8a8835322820a644294c75a2a20d2c1ae827d03aa0d4c0eb91551852452c89f82990402008c63a8c9722b718cc5d24c97877e10845fc4c75877e2e8463a841d192d44fe614885390a6075c0e9811103aa075c8ac820110ce008a614cc29227e2e828aad15106960d7413e851303aa0d4c28081d7087e0efc01182010532455c8ac8853185245545d04c2984ca09a46145159a2b20a241428c42a2b3144c28485010a1e2ed41438bc2a2af075c0e98110a2ab2e445c28b8d050a099c429515383ae074c0888ee50502044c818515183aa075c8a78023228b16048a2514f8b061624311514d871a0e9a8a5c1d503ae217c4308022a293452420f841b172945265cd842118d1451e1f983f1048d45162c38622a287015c8325141877e450413488610842307c119863d18e145065c682330c7a2e7a429c1d503ae214c4288022a27f099c5c6513d83ae074c000906d022604245c2476f8a660e0c3b7513b8196077a89cc16b066a073289bc51f213106660cb8199004544d629d851f0e1d44ce22884d7090144461799110a263096414e512f877e0f0c21b512d8cc6199c2c7512b8a76436c7958552a25315fc2b98672a24f103420285cd07dd07be2a4819303dd44962a4819303e1448e28f91191dee154a890c51f2232447e77b8554a23b079c88dc7290aa544661ba80c103bd445e2f78416a22b1134262846ca1870d241a282272185444e04f8132a22316cc10e429f844e090a14dc29f06a20a6a86ac54121a9443e0ca81cea21b19f424d510b8f263a0c84851098a8a13742b050f98a5e43e2883c51d1dc5441622c8148a2070e7475d510186fe1b4c1d843af86f60ccc1d74e8b87363a2a87fc6d5076543f673b8e8d872e3a32859c14b216543ee1ce8eb8a1f31b4c77d50f78a4a1ada3b1c67f056e1d8c366464d8c9a117287ac37b21051a9e353908b0d993c5e0748f1686231bac3ac8310a1e70adc19082d4a1e3174431250ef821e3982277c52509dd126e22684c3093543b62a28564a1d70e3c860c53f218143a633e90e7871e1b32872c5ab0c25438e3ea9090a1c31e5c24d50df84220aec17a50dd9cee436e29d907ea1b319fc35350d78a8239dc86ac39b21813b1e2a0839b0cfa3b1c84850d38a5a1582867c0d5219d434631086cea19f033c01150cd8422090a857c0d90c2242ba865c50508790dce32f8372a193150c83f50758a421a9c83a86b48ecb14bc36144238eca108a863c0d9026542fe10f831286e70dcc85f50c588aa0522861c0ff052d1e3e393878ea18319f436650bf85ae1d4c3e786b4a17b084485c90bb8d7609e285cc21105ed42de1be9082a16b))) (q (q (ReplayFast.packedGroup 6 0x1de5e7807719122eec5cc8c091fca1bec31487cb186e2ec48aa40778006013c37f80770b722efc0138f76977f16e45c28bcd0df63d1c1f240778006013c37f8b9f177e009c03f86fb0c5201dc5f78071187e17562e3879c80ef2efc5cf8003179e01e40bd85d500ed32561408f908bab3f2c65985d5187b3c546044c3397663f446164bcf86a6000c037835d00ea0a5c6048709179e2f0431b8bbe979f2f3437d8629179e1e7c81d8cb2979f30fc31b8c4281eb2ef45f68b9b18762f3401380a9050a03d25e6cfe517152f0e78286b69763175478a4b958252000a146c28d1f4a27fa5c6c0070076000a5c0c1d503ae161c2c480228883167c168844096f703a409540f581ea1bea110c285035e0c1c8368f670441250649280cb12812dde1ae834b03ae037c071804504f12dce0ea81d7040201d40114b718b4200e42b7cf5f0415061e289850103ae038c06e8047086d03d60fc870b0c52088c11080f50ade061c3704b6f850a24d25b5c54303cd2da6003811096c701b40884af199363ebc61d4a878a5242aa3ecce7f074d1ec6099810c8efb14a435b476183aa3ed23a5c543219239e479a47378f62057a384c5d31f211bfe0018b8b022e04845d8806516c91b9620e8033806609942d0856da2c2082a159cc1b050a2eca01fc5ed1f85000e001834b06ba00fc13b8c0105662e2c04e812503aa075c0118bf304ca028c3f444bb86ba0d4c8ab400386960d7401f82770006144c28083bf0af2161c8b6403f9802075c0ea8f250a26140421c82b31716075c0ea81ff007e008c7928bf9024a107405187fc85670d741a981d703a60acc5b791430dca326c25d829918760444143812d126d12ee1598b6f0976321402b856d22862e6c8a88b7103aa075c10086ff1b1e08dc628870900460efc8b18c688e13015c132807f20ca1bf42d08f1d18d20b2c8b846ffa2a212ec1198b708dcb000c2f6915109762dc42e4862705662dbc64280570ada0d741a986e5052e1c2461d46e58006454425d8b7106ba0d2c372823304ed1b9604186e51e89112e2e38f768567112c159856d83aa075c8af8f2522d10ace22584bb05662e648a180031eee16dc2df8f1517490ace8a884bb16e20acc20e856d000618e43db8c788adb112c0139143056610648a884bb16e2000c1ae81d50696075c7928277010618e46168c8b00ae2da2225c2b30832454425d8b7100060d740ea834b03ae2d8c20e8b6b1e4a09dc0418b768567000c8a884bb16e20acc3db8b768567450c8a884bb16e20acc5cc805703aa075c2258b8d1e4a45a45ca807f0dfa3be43e683ca8897015c001835d0696081c015827700fe1bf437d8ef91e8e40dc5ca8639174a020c3728e2317210ace8a884bb16e2000c289835d0696140401382b3040e3bc413b844b08723194041903318f1112e2b682b306960d741038277228612ec37f8929229604b402583d9150e1cdc2258bd48dff0efc1a5835d040e09dc8a181d503ae0f5401181330fd1112e01380572066419403f856b0dfa3c74104915302ba2f348058bdc8567454425d8b710006144c1ae834b0a12140428782b304ee1f6402b8027228640cc03f8c2d0df6020c7a38bce856715b401391430006454425d8b710a26075428081d71e4a10e42258233047a30dc627805500fe1bf437d86ff0e0e18a43a580411f5e0aca225c5130a02075c0ea8f25087215b401391430976015c5b9877b0efa1e0438387610e06010403e81d703aa3c940ff81d30896147c5428a31119e101429e8023097e154c10d911d0f4a2bc419d871f21312dce02b85130a02075c0ea8f25087215b4013914322a212ec5b8800316e601fc81986fd0dfe1c1c3a58041056708cc0ff81d503ae2dec2f685c90106189c10982110502008c448832b05652dee289835d0a120d4c280850f03ae074c14c8bc296e708cc11e8e23186515b65b986fb1e8e1bf4132825f004e000c8a884bb16e22dec5c090330ada30b40418bcf9e8a1b947118c1a8dcb0efc0ea81d7040244fa2b6d03307723be412f80270a26075428081d71e4a10e40418c79079615b42ce8cbf22221b945ee4b819df2099412f81d503ae30847928c65076e0f2c2b6859d191a44445ea86e5817a1b925bdd15109762dec5b84b7384ca454425d8b7116e62dee02b8055186e08cc6104b73804e450c03f4b7183aa075c5cf8b7104ca2dea372cef90dca05441e44b71973e2dcc64a8c89228607540eb8b7116f7309c792840696e32dc402b802703ae074c819807f20ca32cc37e856b0e0e01045df915302220a4c61f4b7180ae009c0ea81d7083a31c47928c2716d341943e6c56b1eed12ee8a88c05187a000c1ae834b0b4612ec2f6823304ee185c1f88f44897730f411b84bb194a18e466144bb96d20fd4289850107e210e40eb81d5078230f41008023004a000c28787cd17262e545ce8ff90dfa3be425d8ba70d762f3c66d816d09011f365b483f507e230f43e68c6918a2324c7fc86fd1e3a41bc1198d8e8f9b2da41fa83f103ae07541e08c3d0402008c3e6863918f11f363e6863919551f3620e80250c72316c7fc86fd1df21f347fe8c2d00922f725b4c3f50a2614041f88439000630f41ae834b16d22dc45c0869f16f608cc35d82770c3130f68a480030b460f0428981d50a02075c61e85ed22de07fc79280230872) (ReplayFast.packedGroup 6 0x16741118c448b7717347c844bb8f3612ec31c8c6915e200b482b44bb83ae30b463c802b16e201fc12f86fd01ca3be481c4221983630d40158773206d03d623e8001181201d403c835d06a6000c37f801701ea12ec2dd8b7300de088414b812d1eda020c8ac89368b7711f400186ff009e302403a80791732009c03f86fb0c5216ec0368c371f5e1edc64545bb8dfe0d741a98bbb025a1c5c645829d20010886000847d00061bfc07a84bb009e005c03a807906ba0d4c5b9807300de0fc414b812d22d201fc37e823d0b762e445c48b8504422e4a2ddc1d30b7630d45f28bb5076e107405487f9123a416c4a545bb8b8a16ec5f385bf175d17166268bb70b7f10745b745bb860e08845dc841d129503d60278017190a2dcc039806f01e912ee7a2847d00ea30241f887b70c72322a23ec00100ea075425d8027005216ec8b4915f170e0fec11e8b9d172611f40bb82f30b7d11f603a85bb0976009c0148b8722d20fec5ce915f047a2e4c23e85bf8d3e2e9a2ddc4bb00562fcc6048001097600b40eb82730ef6039225dc7610b76015c0008075097608cc2e2879b00fe1bec7a38c3300ae01fc37e8ef91812075c7bb879d0b7e097c0728419086a40dc63c45c583a601b47bd81130b8912ee02b835d06a6074c14c86ef021a044c03f86fb0c5212ea377c6ef1eee1e6e093879a8ec301d42e48c3c8b77302403a87b70b751c5e2e485ed06ba0d4c7a185c90bda3d0400145bb80ae1bfc03f86fb1e8e18a403a87170b763ddc2b585bf174a41941198c328ddf16fc2e38c428b770f848b5915920cd12ee6068faf17e90f9e20c87b08003001c00180450086011c012807500020f9c25d8761046e2e7c02b85bb0dde06cc5d680810f961bec7a38c32975b31e45dc811b205d1bbe0038003008600945ee86ef22c916ee62d8bb70b7e16ea3e5c7cb03663e8c39d4b9f98ca2f546108bbb189e168408d906a8f3b1bf437d8f1d1e8e0f942b585bf041630b23b0c0010976001c0128ee502262ff42e2d165181912ee03a83e70b9e30f21f3c3e70002302403a87b7000e30dc0128c43097616fc5da85bb82363dda1f3c001181201d43db821f004a001c25d83e717761ecc5e043e780aa046c03f86fb0c523d1c7d78e2319150006003800300ea00041fa80550b9a01140218047004a0034003800f1812168c1f385bb17962f5c093807f16e21bf437d825f1df218a481b8faf0832020c5ee45bb80aa01140128c090b761bf437d8ef90c523ebc2e281270ec241641e58c25195610645b8825f01051d860228c090ad616841118c95185917166c7903f192516ee03f8fe3024e324a1f3c05518122f4460f8c6918da0f9c0938fe3095a415437d8c7918f618a42f6858f0c8e31fc2e2879d22a62ee2000cbf500ea001c00180450086011c1fa8001024e08dc2dd400180ea001c001804517ea0fd402380250ec208dc5cf81b500021bf477c8f1d175a313481f8c1c975b001c0018047008601141a5835905ea143c2808481004a30245d68c1f1f9a3ff4617841918621aec66d4bad98121f2c165903504be31ec7d68c82973f31b46128c551737168483547cb8b4240aa3cfc15d02ae24323b0c0070006010c5e345bb98d22f5c6c78c51202e324a1f3c1b518da069c0d48c2880ef07fc022802280eb301403b8c0903ae190403a8025005a00ac3b040758c820f9c03a85bb009e01bc3cf8c3a8b7701d432083e722ba30ec02a85bb0f951e7e5de811b20ae1e7a3e5cc0906ba0d4c3849153052d07de08d807e80eb19041f381f7173601d464b879b82362ef2377c11b175907de1f383c116e601dc02280750c8201e460486ef0dfa3be478e8b9f1736325c6c7904f03ed1bbe03a807f0dde325c5cd46ef80a22ef223bc05517e90f9e03b807918120f9c3778025005a00ac01484770ef710d45fc447783ae03941398c1f179616b41ef847708151d863b0879a8ddf30240eb877b0c821f2c08980df01ba2e7c12f82730eee1bbc6c747cb8c821f2c6424b9f88323cfc3b0477b981217b4003804317622e7c20c80d70ef63be479f86410ec12ec60228043000e097c06a877b1e3a07dc5f9477b976207540e986fd0ef601fc040811b034e2ff42dc83e909163b940ce8bad03522eba5d8c1d703a6015c02a8051186e2eec1498106973f0114021804703a6038c0898b9f0dfa01fc000805700a6069c7d08bea973f302478e8b9f17a2307c2ca820d0c2e0b442d58c7a973f3be460487cb17aa3f3464685ab0c2d1bbe37781f687cf0f9c0938b9b8c6e326a5c5c0071dc90f9e03b83e722aa1f2e2dc8f768f63097c072479b81ca09cc6c74761886a31a21f3cc09004a00b4015863703ae31e4616843504e6039203bc07707ce1c5e001835d06a601b414c807903a61ec21f3cc090bda000c03b806b00da2f3c3e583e7191230fc5f7879b21e232da1f3cbcf00ee000c035804f000e1bfc38b87430e021dfc03f800122d2009c01481a717322e245c387610b720f9c5ce4717979e01dc3e58c090bda000c035806d21e22e2c61b8beb0e2e323a5c5c00300ee01ac036864118762fb43cd8ca08f97000c036804f05021f2c6448c3717161f1a3e5c003009e1bfc3e58b9f187e009c2e390308f97000c02786ff0c821f2a5c5c003009e1bfc3a1870100fe009c5c547cb973630ec01390570f8d)) (q (ReplayFast.packedGroup 6 0xe9a7e1c6dd1df51c6638c81bc9f6b148c7da4fb98a460dac7dac15703b91ba61c086e906620eb41988381069e0d4485e83b29f571ab41c08be704f2140417586c69d1f0e447474fa582ae44527d1c3df208e011c13b4e1b8702086c70d46678702199c30686c09ebf030c0ed46e985623d7c374839d16713c5e1bc85be8dd30ac43748f168f3b0de474a46e9866243fa128c2510dd11136226879c9ebf0ac47af8b389f3b0e6c2a18f9d1d153e4e33e8b2a9a0f34f408d8d069f231d2c5884c7986f231e263dc0bb18f51ae63ea86b89edb07c403581f29ed31f2473b87f89ebf0e047a2c6d507613d0e1438df49e8319b417b4f3180ce066a794c67f17653c961ab82769e2f0aa455b4f05814a090a778c3791d2a1c9c8714ee582d613640e54e9f88ba145274ec54107361fe40c48f9c9baf37646ed862f1bad3a5e33f8dfc9cf70e5c70c4e79864e270a18bc75b062d386e01d82769c3318846028e791d15385629f8bb49c0f0e8474b4d89898a3a7a66dc1810629330e2a18f34997f149420f86b6996f0e2419183a6994b052c6524cb384ae09e2655c36d0d69329605d81d885170a2c3654c899912077a650c21104f5326e2238b50992f0e0c85e4c939d4605e2647c6dd1b6532363348bea9917011c240406580ca01ac0e44c8989d61b32642cbd70fc5320e1028c2c98d30e3c6344c7f9d163c5c5b54c798a5231e263dc6f50b8131e635b8ecd0b8131c627c90ca98db1ac412b8362980b150c6024c698f921f541858bd684ff064413f4c65831a4312145c34105160c4a62dc1d505763a5a62ac52906f231340ee4c5189be073a618c10518610c1e7038d89060e3852627c65909a241d2626cecd1d2131262df8b18988b07cc0568bfc988719b417c4c3f8cda0bea61ec32f064a26da5f6c53117d930ee1c6832f0fb21dea61bc19903e130d62f68278984b0d5c1a4835d184930ce1ab834905ed30c60818022985f07c475281a0951717fc5454c2d8576008a5e6c53107a22f3423f4c298e3a39f40f3443d82d62faa0c3c5010a26061c21e4c27808e1032612ceb7200e0d8a610c38d0712288a60fc0451f1d306e1c58c1a983b08441234c1b87122aaa604c2bd06c5301607781e697cf0e045f34bfd83e207cc035810a97eb011c1ef4bef84a60e040008e9d04ed2fb61e8843697d70f44272848497cf09e416cc2d906c52f96229847e97bb095c2fb4bd78eda0e9a5eace91029619542424bd1871a079a5e7c1890a8207925e6c50b086d2f2e2fe90f6978314a488c4bbf9d3214a47669118977b094c13c4bbb806a4152429c05510a52ee629790ae976f00e48084bb5873243425d9c5431cf52ec61b89098975f0e0485c42cb806a0b2a5d6c0372025016e02d8fb8857307f415c46e383f61b8a128c1fb04a12e361ba8b8c9703150c5c047f9872a1fe22e0c3790b812e9e01c9036974b018c8334b9f894a3f6a5cec39f0f7111f670d868f0d2e1a5470c44318b5e10c2170c2e108f90f9e2d883e696e70f045b94b9986fe43e2026c04d1f252e4e1cd8e7d1cee2e4a5cac39f22492e4e2a18b8103ca19dc0bd84b69723146c2218554971b149c89d4b898a8e138c2b14b878a4e0e9c3a3913a970b147c1b884d30aa63bdc89b4b8187361b325b7c3790a521c7c74181dd21663a42578c52102ae0de40ee491d870605ac33482f88ff314fc84047ef8a464462185c5431cfa39dc0f2830b0d9916fe29385be8f9714ec2a947c78a721ec628f85528f3b3cc40f2479b86a20d1413c4737815200bc39b477b8a82060c0f247738a7a155479787a30c3e39f47c4876181d2079a38bc5530ddf3cac36645c586da424a2e0c52903bd0ed630883b48b7f030c0ef44bb8422092a218c04504e60872215c42b0862145218cc02d0b2616e418c80810dfa1bec77c8f47079a130c80443198b7200b42c984d109963ca41e6431786320cfc18b447d827e413223bc0550f8d0f9e025900286a700e42d083cc80ef07540eb8076856716ac7d5407580d60442000c00100ea2d92110c337048503d60328b9480eb028c5c68c090122000c7be843500ea08e423b40758122000c0e98f7b0122000c5c68c0909763df421a81d701ba097c20c835d03aa0d4c14b807501ea0acc3f687ef004503d66048b8d0122000c7be8419086a075c06e825f08fa08841fc83e718e101d607a822100e911f60eb80dd04be3df420c822108f911de7be8c0903ae037412f8419097611dc6138c710443168411045bb81b2184a2b6c18117c512ee0eb827301b911f66328c350f862ee223bc1d701be106406e825f07ce164c1108ff287cf19046344221807215b207acc69023e2ee203acd8f023e2eca027c0390b42082a000c47d17fa03d4000807507822dcc1f8804f07ce3b94089847717f20f045b981d703aa008c0ff8221005a01fc37e8ef922a615ac1e5841901ca097c5b88bf28443088461a43e7878200045b983e700aa01445da43e786a60f040008b7306ba0a5c0eb81d5009e008c0ff8b8101ea01d41f885cd0c4e12ea110c1d7183608841f38b70809f03d403a8c0907e20f040008b7306ba0d4c0eb804f00e601bc3cd82970b76456425d8273047a039420c85c1005a01fc37e86fb1df218a41e483cb0b7e117c2b58fad044631222e0cbe7186a31e462685c11ed116fe01683cb0ad6) (ReplayFast.packedGroup 6 0xdc47fe90b2918b0064009810a862b0c7c18a48c38aea19ba458c5f904f5192e325866e8faf3bac5d8478586f242623aac0db04ed0ad632884590581085637482b5042a1c8c59c8785142a2b8c1b5875521551e161c78367074e1d9c73b906716411d5639290c88e471c8c89d8aec8e470cac1908b108d830e6c73f4653871e3aca183c45b0ca50b560618b50842b0ad48b0914b042a0e1436d8c4907421ba416a830706710b568b082b5229608541c286db18920e8416a83079d2e449434442d5987a36ca10ad14b22c2094c3608eb50742074c15a86dd0eaa1ab4308860706c6231437482d504a609dc10981ff0742074c6188c491c1a1c8c0a18d23042a0484183823b19fd1d568a5916104a61b0475a83a1120a1ba48a59161056a1b7412986c104ee084c0ff88b10742074c6188723042a31fc76d4215842a07fc11887551c1a348c0908cfe8d83074c8b083a12296094c3c286ad06c60ad437486dd076a1b04303860d086223140e983a10d5a0d8c0898f7f1c1a3dac02380431b1e359c71586c31c9e119c2998b008f0b0ad48b083a12296094c4618bbd120a2ef437488b103a60e8436c87d704a61e146248ed901b6182461887230eaa163c76d85d11d2d230e8a59161056a1b641d0825311863c2414b82311da63b24624867f1a0d230e8a582130dd2458415a811303a60e843eb88b104a6230c6188edb0e4631fe76482b50db23a5c624c2b11621231678488c5052d2c061688b00920b3c2414b85ed118b08a431148b19132231448288b106e20e3c765831d2089230e08281030742074c12982150426037c01187230ea91f5e15888c28f0b0e840e981131efe38340058213194e42a45de475584a608a4149858f0c1217da391c6af057e0d8a16ac58b00420b02169c01901bd0ad68b0914b056a0df4841839d0dd21b5457e825306e20b4c16a87210e3a42fc62447219cfa39dc63f42d586e2288c51a8395056e0c8433f85bf0e3a39dc3ab86cb0626187c10f8eda85a70dc43088eaf1d6a2ef432a80bb040e0b4c85f8b2085a70dc45118395056e0c8433f82d50e9e1d5473b86f519110ad63748afd0dd2452c8b08d8306fa074c1ce82530d5a0d8c76f82b522060dc487887210b7e450c62489cb0cfe02ec1ca8155176209dc27582070d9a1f5c16947218dd2452c8b08d8306fa074c1ce82530d5a0d8c76f82b50e421d4c39187850e3a39dc1be910321e20dc45908e0d1696274c0618155209a0b4c2fc8207177941361ca8b4b0a4e19fc21384f30d993dae325904d1ed6002c7bf46c1977a1b0477d82150c96446276fc37d03a60e7412986ad06c60ad43088eaf1d6a2ef432a80bb040e2bf41be910306e23b7c3aa86f503b205544e94edf86e20e7476f82d49b071ba457e837d2206360c5ae516d8daa42da8b5c36722a91b4629f86d0a2d30adc14550f986d643e2850d0b31d9a42828b1c3290e8e2ec2167c2cf17ad09160ff8201048945861548ac89ffb05747fe515f8c422b228aec03b01bd3aee1cf8ebaa1ef061487b4d838a52360c4e95159873e0df41d8428b8cfe0a2a8abc5291b0545561c79084a2a71d9c8a8ce77218142fe33f90bea2970abc54847a98b8e1ea28a4c339191d42fe1ca8321056e150c5c08bb30ec61f74074824d0eb642fc14b51438b7e07640aa89ca8c8b19e432287db170144fe2e6858ea2770c9457151198a6619ca88ac399072a2aaa0ddc1bb0e4143e61c78ec19d821da4842c32b074d0b3e1bc82ce87230e44310853f210943de1ca86831f0a1fe2878c32d064226da785c5ab1e15438e2ee80790626087c12350d184a63b2c3ed872b18fd432e39387d51dc542f676290c0a17318c435b4e95a072142c79b42cf8e3e3a0c74a82cf1d2142ce1b8852302ba07721b9c52902ba0dca857c76921570e241d34ecb86f214a438f8e831d9531fe1cd8c7ea1333c5c7668bca979f0e4c5e74bc18cb62f02840c5730cdd41d62949097219141be7bf8276a0db050c160506b8e3e0772827c5a50cdd3ff677582d68d7314a41bc86b90b813e4e33f8f928dd31ba47fe904e9ff33fe43b34ffd86623ff2833d0c914793dae14b829d228a3daa036c29d053201b47bd4e258d123892832c01d001e0372185c39506161c7282dc5430736079282cc3830cd214cc3634b6b87362daa73cc3d10a6210fc2858486987b2c8461e8e789cff0e9c73f8cc29ffb3ff472cc37b1cb1415e30c8df2a0ab0fac205504f85620abc540503f8c3e03a414d503b89ae114481cc3d11e0d40de2d58614a06726344f9874b14e940c62d786148da31a0c3684f5d8d623d72817c45109ae14c41e8847ea05715f430a430d9cee0c3430f8e8a861b0e4c73e8e7716d60c34074875d049a0a72186c3950a862e0418681e498131abc6044f238a623c8a80bc00702152d7e2688b5ea0271c7c88c50118cfe36c2805c797092d06ee38d81ba91ab235446b8022a00f1f24849500385ea16cc17c444d8a821314226403d807a05c27fec2a90dd20abc52b477b8fc21cbc3bd4ff99cee2e027f9c06b03350a2e1c88e770eae0a2c3ae4fe58b9e08b2749ce931d213f8e29884369fb7055c7784e73873e39ca76bc6211dad313637a87e08dcf1b9c0404bc1989a2f027e8c39f1d711ae639386b89f9b13c43c5846c8dd30ac43748b389f971b743b747478e8e)))) (q (q (q (ReplayFast.packedGroup 6 0x14441b0850709fe321c64f8cc31ea5172e1f487430e021d0477c83090b96190463545cb80aa00b479f807f088e321c31b863d193a44f464c42eb8d5e1ab417543e980aa0c247d7862b07d20c222d4cc4522750bae1758ec087d33d8c23b4309810a08f4603408598a6178c0ff85a9227e021463186b10d5e1eec2c7830918ce00b43578687187201546488f730e861c0403f8127190d0c2676e85cb0612315c6254309861219f41f445cb988e45143d98cc087d31f147b740858ba6318c62e81ff16ea16a489f8b6d10ee2d9c2e3806306be0d542e585c916fe0a645bc808506120a1c3a18ca30efe122c1f448778d621abc2c7887716fe3b76357868690ef2d9c35888771db944fe35886af078244fa62fc5b50d5e1ab47b846958d5a1a3c34a8c5f08ea4462631cc5718c521de1af83550c3e0a1c14c867f10ed478e3498699196a32a47b8c4750cd93b763118b78994719f455448ad8cfa22b262bc34d06aa1ab41d686d68d2b1a5c34a8c5698bb08fc118823b18a7174c60347bb8d621abc0ff83bf0b6a163a2e9c7bb0d62174c31b8f7118b9174e1e086b10a221abc1b0850709fe07fc6298cc30b1e174c6514c818d2e3202651c6370d2e3302629c5af0b6618f434e8cbc8f771ac48f1810f0502314c3dd8edd23c91eee3dd8641190d1eee5d287430efe3dbc24586410d2e1eec6514c538c82314a8f2c697188d478e31b862b8c82327202dc5c700b618ac02751bf86fe46fa8f0c2670415477e22185fd1785256e30085ff12b506ee0ab81bb1f6946ee1c7851d2375477626685190f95476e3108f2ea3b30ddc2ff8bc2a3af0df476546c58e3e3a0c3c386c51d21475619290aaa3a7151c1cf81f0879b00b42cc83cc841f16841074eb384ce3aca7eec0271fb94746015807e9edf171c7b751cf8fb63a0c543511da23a439a8e6c52b08fd472e29e85551e562e028e4c50b09fa11fa8e3c54521691bbe29d86ee879f14c423f420f841e0f3a8e2c0d904f5470e2698556986f0e7c61b51c183020e4c4eb51bf8da61b0a742c52b09aa3a127dfcfbf03c946f615b90f6a3770db43e587170f4a1eac741876d19561a4c1d346658a961b722fbc6050bed182e30586650d8d42161b39084a373152c8dbc6dd076946d626386a8a36714e42638552a3630dc40ee449d8cfa12728d7c3990e2d3d7e2938f5e991b05ac646431980ae0c6243fc02b10fd31960b18c64971314ac5c4513786e244da183c2bf060d46b61ae80010bf20d2c13e51ab8056363a3b9c39b0ee5403e035900e8d1b00e43464763872a1d8a5e1c51d178546a61ec8fcf0045469e1ca8aa2a3330dac8cc4837873220da796c53b1e5a154a8d1d1a301c94136269904ca34b134c4b351a3803205c28d0c37503bd467e1c38362a33b004400380e494d744ac535519b971a29aa8ccc74703bd407e0b0901ea32f16c41ef508b81de422a8cacecd09dd464e38f85c101760e0413e835716dd4646008800701b91ca639485548bb7176c2c751718a7a1c7438f8e7d0f4a079c08f855497eb10d45fa4ccfa2e2333c0938d2aa31f0e0c363511da23a1f82377c6ef0aa9463629d90e6a3170d3c1a282f6a313006400580e0a30f10846885185828205c28bec1ff22f9460e1c78f2e816702cc1b151819e0209227e7c4551f9d2e1e1ba8b86a2ff0dac0ef517d840609e255ec51b0a322af28bdc5f90001407e22c901e929744ac4a54b3da2f626fc2648b3ca2f7133c26089c0a2f3131c2668a408e2f14ec38b44378a6a10da74fc2bb06b60af474f517786d645328bac17b13ad312619a816b1891450e0ff914293d32e344f4517381ae008a7e7c2bb1f9d407e15d901ea2e3046c08f8ce6a2df2abc2df8932a2c31c7c0ef514b814604c28a1c2010485446e07281329a131c7c5c64bf58b5a2fd2665c34f068a0bf208cc2bb05f904566848119022a3442171c4d305c5045608a8ce68233046408e8cca8e531ca40f24d099a5634240918cce93af14f488d81e485c7131c26689d685b30b8c16c513ba27634440908ce6a27704940938cca9b37064c26f84b4985b3adc616836285130a241428d9aa23b1e1c2aa51198afe15cc3364f4183fe08147a0497589a613344ba4f418b1a15ec7a050f18b8a0db475550d18a7a079a85fc53d071a42a62aa872903cd419e2699066a1331f640f3508b872e3102833c4cd137d4136263898aa00714f41c6911c9887400c62150178f0e155a806c01120193ff604f8130916314cc79986c28efb0de438f8e830b821df405d88b0920b19744824f6b99120adc67f87589e972ed47628bca9dd7149c5d84edf9d8a1ada76cc71d17613b062d9866e9d67020439a820a9d2f0cc4160419d80d6067273fc5af0439041e0838ff29c9f002480b4e2b8012001c08441078032004c0834e0d8286193e32782c09b07422c3544391849e0e426b3cf691d3130de2a48c369a470df41ce90d08da30e543684c0587323012683ca9f063a2aaa66dc36d0d6d330e2eb8f4a8e5b330c396875b19b533fe127836f0dd5336e33f8c88994f1d2c5714c89856e0c7c66d4b5386de42fa3bdc39b0ef6430254cced11fd12a2e5458b530c022a62545c5fd15150ed61c283b498ff08bc13b475584261d52624c4e51cd52d461c2836296030dc4760443f8a620f4421f4aed84ee17b42d78612920b) (ReplayFast.packedGroup 6 0x18542968e4510132024437860111b900c6018800097e336d48c38dcc97d345843d248ad8cfe22b25f0c39b1e592f6e05d81da97b31d0411a8ebe97ab447c5c64bd3810a0d7c1a6827897530f041df8ba8978b161c2bc83c3077e419421c843b175714d430a4ba9814a10125cfc36d179506ee1b581ba8e333ed40ab8718885310a41d34b979a121e925c1c3851df521ce89b887296ff14f44224b7d8a62121a5bcc1dd0e3e2dd63b4862a8f1f19746ab446da1661e3c2364b6d86620eca5b3c38f06ce454c8aa48ff8cfa3b0c5c048f987860efc30880d91ddd235e2a48d9a919f02840e848918a661202417c82f119e2242469c36d196d233e299846091333bdc2ab48918042003c0b88d5b104e055c471487787323cb2417cc19182e3a8a411c4450aa92016366869d9e561542084c69d02111ca629786ad07860f1439441098b0e160423086230a5e20141e08017077e00742b386d3080a08e47c08109053622ec422880111060e3c70c44b38a8a12ca394c1d30e5120262fe85ff10c120161e083bf08051f162a284b48f770e4c39647ad873e41423bcc6ad0dad1d061ce8f508e53151c28a46b987424492107c039041d1a8e29e83930e51118623088f48bb30e840f945c38a5a44ba2dcc55b0aba14522dac5d90f3912168ca8b8c88cf07ec0fe86ea884714a42118a8688c3170c2dc846111f216d424286b31de223e42bc858b08ce19b46e84461890a11846008c030d723752230c4610d3b0f041df85d381461012230c4610e82170c2e988d288c3162c35985c30af219b42da84610cb237722e9c7851009170e2e185b90d39170e2dc85c311dd16e624285290b72174c46783bf0f4a1c7c74185c1150e02ec2fc843a8ba716d42e987a50e3e3a0c2e08421150d174e24285290b73155c2aa85370a7a14e41e083c5108a23ac2698d9b104d16d624283bf1b6912162dc85b5090a0efc2e986a311f22fec6df8bf90d7315742ad8ea28d4712142da869d89c223ba2e9c6b30af2162c22f866d077e19646dd45b5890a12fc29485b50d2e1e9434e84df09ae238c7ed88268b6b121429485d30f4a1efc2da86b88bb70dec1d845d38e3e3a0c1df87788b73121429483bf0bb6174c35185b90d721e9438f8e830ef3170454380bb0bf210ec34946b9897e1a7426b88e28d471214270874111a516e647c88d70a6216e22e9c5db0ba61e943df85b58d7212147ed85b509be209a2dac659090a12fc29483c1077e1a742da88ff080e177433e86a28d3b1a742a946b9890a139c3a08fdb104518ae1c783a68b6b42847ed86b9014220ba242c5b5077e0f0420184050d6615e4010800f0b16029412080a3047e18ac40486e90d7219bc0b790a1090a23e2315c6b30b0e15e4010800f0b1600742e181710cda0bec3a0861301be18ac46990a111211d0629685b88c57176c31546b990121ba444c462b877e18ac20fc41f1b6d18ae1df8d0e8b6b0efc29d85b50f4a1c7c741862b0d2e17047488a87017617e421d86a18cb2234a34ec53911d516d629485530b6a1334471469786f21a5638f8e83197e17022dac5b507820efc20288cf088a200426980a1104d1a4e22188ce8c571c7c7418bd50f39176e20e841b18f117667668a868ba71c7c741879d08ce3a422e1c3bf078a14ac2e184810b9719540a58c548b870efc1e291cc8b730f0c1df912f087217e4231c0bb18f11186230846318a916d61e183bf078a14c423f8fe3087219542fc80bb0d71166e01d8c268b27166c759456f8bda17c414e44918ae615f430b405380a61242112cfb30449124e02b802b0add124601581af0101123e1bb85ff0a3a1ada23cc4791aea124c6e244798922123c6bf43e98b3647821f1c52b0ac10f361d983ad06fe1b521b0c52f237d0c661bc8eab150d0c2602b802903660202042c319010a08bc11981ff06c216cc603830918210c6618c8bfe86c31ac435783c10bb50c6618c8c5d010a08bc62b8b828633021411983190d5e0d842db85c30d0e32e21e4cf5707c50d860428233045e0c6462c8057079216cc2da8cb518e61a4c34f802d197232a41b0848b094a40243bc8bf087930214119822f0632316402b86af07d231cc1e48cb50d261eb465c43c9805a0214119822f18b21ac435786ad1d8219b410882f308be2f6c0d980810dfa3be41e683c91962106430d43e9810a08cc1178c590d5e1ab43dd85d923c632e218cc08506321eec2ec83e90d3a1a8434b8cad18be33121f4c08506321eec2ec822f0d2a318218cc085045e318c1f48085045e11e418c8c57198d0c6602b80850d5e1ab42d985b905e60c6482186fd1df219b422f859286330c640d981af17b22f145cf869717c116e635786ad1d8111e61f48c7d0b72069c0dc81b3035e31bc5e98be908f23c622dcc3e918fa16e402b85d30b9640222e9c7810e06020482f863d00522e5c63b8bd308630bcc21845cb891602141b08c8087d30214117830886c31abc7ec43098d3a318a042c08517ed0bae2188132810b31741b08309010a2df43478b7f0d5e18dc7648b78810b0bac0424361810a0bac18483e90c7a1d0c38080551fba1ac435683610d1e2ea42e58cbc86c30c241f4836100aa18f43a187011fba1dfc7b7848b0d121ac43568df11756172e13990308b27164c7e24361861202140ff82eb0b960efc2da86410d62)) (q (ReplayFast.packedGroup 6 0xdec134858904020034101858d03fe006c1228cb5209e21bc06e81291b5636446cc8def052e34bc166828510e109a61bd800d003e0eac7ba8cb91136215c1348c78997315ec2c6866f03fe33ba65bc37b0402003400f81ff1972215c12182211eea32dc4084cb986f60804006801f03fe090c1108f7504d231e44188cb7113509a62c4857b03fe09a265bc5890af6055430a8d5284d318541344221840207fc1104cb58b1221bc2c681ff1a2a36ac6c88269209e215c1668dee9963003400a801b01ba000a657c203040a0df48be917b06c532b6308838522f932a61cf837f1d6d32760ae881a99330c746434c91813e450a643c77d215d320e29f90e70efa1f6a640c37122c531f62ff889a98ef215c32d886c98e7206c32d883098df215c0aa881098d717fc418426984d209946c843299062226c19488c698cf226c32e88fa98c719644494315856e0c5204cc0990426090a4adc669204117362e68fde9253256c49485fd125d2fa619d8be898c3112448a4c5f8886271a14ec29d11f20a5a62ed1d70f493166008800701bd315e1cf91008fb31f640f24c538a4e030c8cc47b98a8e301a2fbc3a10f71096e12d85f69897060c26489d6988f0e8408081ec9873169477e4c3788b2065c25b4c31871e0cbc860872509f130b68e982b91739108612982971d6a108413b4b7986d62de2615c4831f2e11fa613c38f06ce14a48b145d18e3e3a0c74d446d86d60cbc226c7471f6909c6291815d08d909b60c1844c813709b41388362811f026c0478022860700b402a8cae857302b4021800e83ef174477d85ed02f1014602881f6823b374c699811d19e104e609c830305721c540c54c258a32154a39bc79d0e6e1702603c52d0ac92fee0238bf507be16c43634bc58bde02c420b400f801e3a1a5d4c00f186d2e8e00791a8971f003c6414b7f801e30b2458c00f116109fe007827e9687003c6184b3d801e309247cc00f19750666007819891eb003c78648ef801e44b246ec00f219d22ee0078f78915b003c7994179801e05e22c7c00f0b1d008e0078022914f04747bb4883910617fc2fe8a5e91072bdc3008a688f5306e43d446c186461b02437c5a30c29219e02a91d090c31abc35685b11ee10a361468c98908b02144308845185521861338265174521161348b8e906f1884563482f871a0dac28f917103bd209e0ab81da8e63003c13e8279015a1cc2411c35706920bd23b9c00f01a245ca262cd7319ca06a46a441c5967a0712210c00f0b5e32ea03bc00f00ee000a0e2cb3f168613144e14109867a0e9a065c32b0ee5003e00781090841003e0e2838f021223bc0078ba9097e137c06547cb8a3e1ca63e587a31cee43a2350c76d08c30dac8ea4109801e139c08441bb81863442007c6a111de042425f800f09c2136c23087290375206628f87ca9027134c19787738a3e1dca404c10107423c22400c3a120ed1ff62a485d88ee71f2c349c7ab0eda13e61b5862a838b003c45d40219b4a06cc6a640178c6e37aa007c021108a005c27c81c511de00845bf85550f461a4c00b84f9038a23bc3b9800e8d2739dc6038836802f005c00781c50d2623ba010c017001e071447780210d271a4c47c846080430714477853b073e003c1be83ad0ffa1ab428f85550f461e9473b871f176a0cdc198802110311ff60e2800f0daa456200bc01710011fae19d81de802f005c0e288ef0d43209c269851f2256229a30dc7a31cee174e29d8bb48b17134c44c4021873a003c1be83ad228a161c12980210b163a5c11b803106c5005e00791450ba6005c2c345d3838a23bc28f8883038a23bc2e1c4490b030e648ed4017801e0df48818581002e08b22c3c39d1db515e61be910289f30714210c51f11dd0f0e29d882287831a7486d43bf86ea3ed2070d0130f49032e4568716801f219c00780cb178a02ec1e083bf0ba612fc0e288ef0a3e0dd40ef871f0f4a1f2a065c3c3077e10e446e843a803b134c2a9400f8b0e15e41e0800f077e007427c86170196101c05180e10b8618cc8a28d2104d245141df8e27001e007443084210146038469045c39c7645141e2c6371c85032e27c81c511de032c1df83c1080a08fc6c785870af2185c8a2800f003a029405180e10c36347c13285c281970f1420084f9001e007407085870af2185c8a2913b0ffa1fac0658d1e8c37451471986331c69170e269881289f3071434988ee878b10045fd8132851b02141338d8e838b07143698460838b04242c083c10042005c2c583c5003a309c27c85c30c3642dc8ac8111076604c434381c5033612f4146461b984e14bc29585790b1619b42968587001e0efc00e861b01ca20244378d271c5a399c20e86a111e9170e613852d003a003c06f852f09f230e42e1882e9873005c00e90b702163cf44004c278aca15142c0858b0d0a22b46fe428d8b02162c34290b70519305e06c84388b8716042c5810909ba1a142c385790c2a170c40488ad1be1301e3108882851b22b400b8581045a007408891451cd2362c69e828d1c152ffe76284ee906f3a2c41b86ce97f7003c00e80e490e7147c796481990e620625fcc53b1709226644c913697ef0df475d45d9820217625d5cedf1d1523ae05d812e91c7107420d8d14837723ac4718827108a22ec1978183037523762c385791756185a437c5870af2) (ReplayFast.packedGroup 6 0x98246cc39d195d22ae69482871a6121e615882a910f121261b885be903b21243bd874b11552036406881d170121b6176833884c3003400d88d910da098244dc7251d1d2236446889a91b3080c0ff889b04c20e1413b489b840607fc1bf82770441225e0e986ad19512236089800d00360374436ccad01bd21a61b5852703b9211e1328902906319b444748119852077a336c265112e2234178c46105cf43743b342d78ece39dc8c64265801a007c132883905e213540b882e705ae1354631857b0b1a19b46ab42e7902220e413282f109aa226c2bd858d0cda007c0068171040a07fc17382fc902320e413282f109aa226c18d8831071e211a178c81105e221a443683a511ce0d14637489b8af6003400f858d03fe05c461f486d85e220e4132857b001a007c2c6886c90d30bc441c82650af6003400f858d10d221b6337816f1d0a318c639486985e2204463b42f1902220e41328831065e21a41788f410a5611441c7854506d60e9c5c9876685e3099441c881110620cbc434838105e221b2434c8310af6003400f858d0cde05bc44d8e8502aa318c6af42f1869a0d2c41c8831065e09941c78545170e113446c88fb0a5a11441788514908f113447d481184ca23c41c7831b06d60e9c44987690caa1c7c741879d02963a1484888de8e9f19543a742e787020b941738e85055a20447ed8868907309941508335063631f4631836b107223ec4498387071a4494423483986d620e444d90b3120a1c7c19f904490730dac44990a1070e0e34892883898fb13747cd4c0f86560c944464b939f022e4c4254c0d840608146068c0f06c531de1c088e68fcb0ac43f24c7385ae3152637c201040609148a7829891cf08140ff82f70b960bd2342c54703e109962c685830d0a0e3c13284f90ece39dc4734265871e07fc19288b3115619f48608c830fb6216c38f8d9304ca1702473d0c111cd21268608848903b19fc40e4c6b8a5a3e02178c00d003e0f4481c91c905e205ba633c7671cfa39dc4354bf39dea46ca5bdc4db0acd22a61f1852b20f91fc61c4838b0fe20a1443a48a38a3a32aa449ce93074d2226269912a910b0dac414444d86d61132438c7f104020e8c1b583a70ece1da473e8e770e3e21ac4068fb9108d21ae5b5903f1d15218e408885b0e9620ca42fc4cd184920a629e851f074e46643b380bb1cfa2dec0f3481b9d06441a3f8c38d071220ea3acc51d0aa51d3e0a58e84850b080410183a105091cb61b3836910ad19c629d86ce8a0303040ec4437899e309216bc2d7193a20a216bc15702aa224a146c2ab10c5098613082b1055a1fa2130c7f5055e2172122c24510a20ab443c424585460a9c42e4221844209141ce843704c2214415787ec84c30a8c15487e884430984122839d073e0e1c1108833107220ec41a824f056e0dbc146880d063e1d743a782d6854308040ff8f0484430984122839d051a0884338885084430a341108245070e1cb43ac82a10a02215a3acc7f10fd21f9433f8f6a8e5b216c15087f2851b08040ff83371e0908861308245073a0a3442882210ce30e7443a8871056e0e1c40b8181063e19c43ac909e8ce30e7443a831f056e0dbc3a882d782aa0b5a146c245051a0884451801f002a0e7c0cd858d0b061a1c1c38671103619fc0c08d7e8ce30adc67f85018e5a2042110c09f04410a3612283870a861cac0f3839d0b12160c100862d0511099e0c08d8084c31954122839f070e0d1410081ff051a0d8413088571066216c435865d0cfe436c43487dd0a661d6c3618c8907523c144084261851a163412285830d0e19541b0839d070e0d1428082610d86145c299853b04ce2234449867f099a1c5a133c36f0cba221413388a884c30e7432a83610a020ea413082a310e9098629d81ff04c20a8c43842618cfe0dbc190876304c237fa280c2a311110a36122839d18ee0a3428085f9073e19c442f8543239e41fa280c58d0b061a1c1ce828d0bfe140242fc65b111919c632d88388adb0dbc13345019be2196c33f888c851b0a8c4454267849e1d8a122c2450d5a0d347a282671cea15ec12286ad0b121854280863f051914062bd858d0d5a19bc28384ff197a19c463142679cea15ec2c682450d5a19bc2c48c770c2a32f431f8c9e848b080c102824506fe0d8c6588267086f0cc4134c0a32285099e122800d00360054101820506fe0d8c00180e50a0200042fc86c70a2615ec2c6867307a210da122c57b0b1a09a463782450ada099c1bd83ab17e619bc42f8c6718d635c40aa8c7c98cf217c63985ff19712fce19b824484cf15b41348203040a0d8c0ff826717e515b61228203002a007c1028c6706660dec408885b06c6074c419819b0ad9319e1228c6f0af616343378c7710be0cdc633485f801a007c0e1816e848b31bc13485f9001a006c65b886d048a17f465a885e997307fc65c889a996f31bc13485ff048a17e4006801b0c02236465ac0a307fe037421d4c6f84d232d465b83b306f631ba65cc155197131be2bd800d003e16340ff82211eea19bc6378c7704ce3652637c1ff1c0a31bc6b84cb984ce351265bccb5076131be1338c6e996b09a41018205196a0d8c65a83ad03fe15ec006801f0b1a2fcc1338e7504423dd463b866f18cf31bc6ab4c6398ce196c6314cb58756450a142c101052d09a60008eb7196e))) (q (q (ReplayFast.packedGroup 6 0x2fd421a88ad0c25020e0418cf10c8637146e9864107f237a2041c4771bd21b7c6de85a100aa374c093862d06062dc46fa84190836097c0418df088ef190c6e2863d08ee18dc6f882810e1237d236fc6d90c8619b61f88dc488ef015423b86290cd9190e36f864319e11b7e6e9802b0db2171c03187b3024e37d443385c90dfa1bec78e862907d2088c64a8df08db337a4346c6411ba5190e3218dd28cdb00ac2ca86fb0e6601fc157820a8c87190c3208de88c871f0c699866d1a2e00ec7e481290e661dc434686428cdb1b94321c3ff1b7918b609388671ece0b62312c51d0cb61f04771460b8016001c0d045bb83aa23748d645898886460a2bdc0a1039d144e195801a885f147c1c6853d09a6154c4eb87a50e3e10bc24ec36b003510be0d58e6e885314fc24e409b810a026a1c8c4d912b50d96291882686b314ec874432983a6381a187c31f23790b6602a8fae858f152461b42a58a6a182a150c5a51f1908161a88204851b10bc5e2428b8c122f72142cf6d185d0a0e3568c9284d30dbc1c8426586b23a7a122c08505b108161af8b3c8407112484d801fa1ae1e8a00dc4290aa500561c28611214500361458203040a003400a837d22fa17e4000801b048a098200dc01b111609a4154880a8037080c0ff837d04ee02ec8be85f918f10056006828b040607fc00d917d04f639c41b28385017620c400a82a1118d005641880bb04ca007c152838b050a036400a831b050632441944283817608040ff85c10e3a1c9c3ea8e91058e0b343ae82831b190a1640585290656466200fc2a11115006e006828b00360a14122801e850b17e40008203040a098400fc01f054e21e43f642618d5a2d4200fc513070220c415381ff1116189443a401b8bf20a2c00d80bb003e09d42fc800104060814356828c803f31e4463401b8516080c0ff8277051617e41c288c70702223c85088bd150e1f4c37a879d029614a45d8881f003616242bd8612803715ec2c6866f17d50036145800d0036007c130820303fe1fd444688c7050a09ec73880bb111e0a8629490cb0b810a163fa85f9111a231c100820303fe118c13b83450532187c3be8a870f6a1f4c37a85c1024a190c2ee80a5048d007e00f828a84d30df4289401b801a0a2c00d826111b20df4356851284c30a1441e826904c2231a134c203040a0a82130c20103fe1df43ed872b10d5006e006828b040607fc00d801f118e207c13087270faa2a1c2fc8e7122ae223a130c529040607fc2e08bb101763a9c447401f8402453c2c3401b8d5a2364130400d8516006c13483a504c209a41d2820303fe16ec294800d0bf22a1c3e986f50b8202ec13b838110622ec43f2400d84060e94132800d003e07fc13d8e71017605bc41885c10e4e1f5474886550dbe33ba150c6ad070a45f42fc8001051b09141b1426984020dac134828d050a080c10281ff05421ab41c28cad22fa09dc42085f90176149c000919f23310a861b581ff050a212c3be8b7480370a2c1508285061e18b419287f106d6027c00d8cad108e20a4425401b8b1215ec10181ff003602ec13d8277070a184a00dc7f106d60e9c3b4871f2332005428b8832802b003400a801f00364664256851f11a918b63f8820303fe22cc1c28cad19220cd413b889f181e201a187c1ff04060a8414282010d661df428988390e560d141c082970cda03a431287f1061d0a861d281ff04c20dac2dd82a10636321c15887f28c4b0dac64c45bb8562202a146cc6722990a2e2dd862510b60a2c1108339051a21442c4858304021634343867f1b3e0a1c3168df4851b088442e85830406163410288630d0e19fc0e983a1182a37f41b1838304ca1b62145c22110ba0cd442d872d10ae0a34110885d23aa1d9c73b8e7d056e16ec3f4828b10a11fa610082850ff50a36110885d051a1fa2312c5830b1a1a1c808885a8b77088442e832510b5144e2c4857b040607fc13b85bb22f90c3e41d90d1115d099e2a384e70ac109161338513061e0a144018269070e0d1410181ff048a32b413b80bb054e1892187c51304ce0c3c4018269070e205c29a836b0dba0e9c3b387691cee1c7c419880d10e23fbc40e4833802a007c04f910909ce04cc0d28ca50391205e2898803102e09a44658387068a080410181ff06d612b45c383a701761d9c13b8e7d1cee1fea40bc5890b06188c1008015003604444408289851222aa403c0bb0959200e13388b684d30c6c13447fb90d620ca312c4ad10f90c3e1008da10a2616242c1830f050a18946fb8287110112b62939198861f144c1338269063608046d084ad0b06005400f858d0d0e0ce40cd8dfd0ede36041878871113912b6289888d09591f9e2738566895b069c2c48583040207fc6d08d95013e33cc01584ad1bee04c414a862684cf1ab43f382670a260ea413447e7995e0882133c897213a16242c186251bee188400a801f106a21d483c819b04ce205a289c261111a1ab42c48583001a006c1bf88970fce237c403851f0736239c75b851311e2187c3128f2d1e5e2364266844301ba200c79b87fa91e30dfc44682010406303431082990fd9239e2c485830b1a0e747c187ed0fe61a1c76b48df8da622341bf86ad0b06080c2c682050fe61a1c33f8cc906c60e743f682810b12160c31086251bed1bde29e8c0508921bda446c113111a) (ReplayFast.packedGroup 6 0x98c42691d30a8e05ec33a88fd0a46108c23c884d0a8e0ef41dc83bb0a5a434c08384bf120214fc3ca84288847166445c826311b6111c2c642638b26151c13185c521a6108c46645c5897e16ee29483b7077a424432c8f4e84c7164c2a3867523a605ec294826308462342131c675077214b48698107097e23dc214853f04c61e4a211c3b70776111c21145998b3222e22cec6691d09166662b859388f2210a2c6c3b7077623cc21188cc891b064c4604479891a163436988b90b2612342cc8479119a1ffc5dc82ad10c916662cc8545091a14bc23c85608b33150c47490d50fb6149c1314593891a11e415888b90b1f1b4c2b3458d88f2159a2c1ce7d0e5e1d9c3f0914d0d32439a2b5c52d0abd126641684c31055123624688f30a860ef41dd85290e9a1c3c3e487db09323a42290c8d106f20ef41dd85210e9a401a27bc0a1039112663488b80892f03a4098448d891a23ca0e6c0a10399123624b848d1fde23a2246c499077a0eec24681070a2e14b42a1874911a21f4c856449991ee12362a1848c884717f42114479897e136c2738479092e20b2246c5210919125e2a083bd077219f42b5849688f3136c27084f70f16126425f854108f215ae77987dd21a9126647b8523093113de27084db097e1e4c27b84eb08f2148c47b44f789c2136c27b854111d113de3c984bf077a0eec23c88f7204e126625f83b7077a055c235448d876e0ef41dd8659210e13da23cc3bd0772060c24c447784d60912239c4d31379112e1f08ef7109110c629283c284c70eec1de870e84a307ec131825083b31d1c0ec441f86f22f0a20ec53118aa3a440a587d318f6385a20dc325064e0c844d2420b8a5e1b1a100c20104150ffe02182d302e1088e28e909721b500e601c822287e30e3c1b691bb0a3a0e9c34c869f211e46321f2c53b0aa90f8628d83c287970364638400d801a16ea15cc00d0571023e006808e83ef00340fb43c9801a30b21a9c00d0e610d0e0068772801f00340074309801a2ea2182c00d17450c0e00688b084ff003413f4301801a2d0a141c00d05050666006819885df003447a42df801a23ba166c00d11b90b2e00688ac82f300340bc4239801a163a011c00d0045088e1a985a12029086e7e386c2801b086c00641f98a5e099a006c00d03f10886340802683f3160c2c681f91139086e10d8220801b0ab4006421b84be0032105c8e31a1d08065f888e3083d07fe22491d883f31a1c0bac67f004d04f633e8026827717143e48e7721d5049e22884d5096d048e1d08260823b14d4363410789b63e6207bc67d2182132c6c140a784362e3a041c13700b21b82040c05901521c3202ec0451efd015616e864a804f009c36c40538d760aca024c5850c2d009e0138cf100a601746cf402780a6367c1818027047a36c2013c0531b3e009c6de802d00921d0c380877f10a6377c1fa8e231b8901260298d9f00aa009c6de802d00921dc43bb8f470e06214c040807f1bbe069c0d78113020e35fc1fa8dc51ede122c80740498106364c0298d9f00aa009c6de802d009237141fa8ddf1f7a374c6fc80f70ad6166411180a71be103de0138dbd07962eb420d841d1ab237c42188d168093020c6c980531b3e01540138dbd005a304c60a8799174a35fc14080f70f021c0c4298309010201fc6ef8d59034e044c024813d0e7a37e42ce8fc508be05d416f82ef0166041e08d8d32816701ac059810681ef014c7118d9e814f0a040298d9f007e3d0a041c2cb00a7009c6de823919e200b411b8db10466364c02986fd1df23c741a983e9009e40d422f8df104be020c6fc4053814e35640138dbd047233c401682371b6208cc6c9820100a2014c6998d7f0572374c3728d16814f009c6de823919e208dc6d882331b262e6c6e9812719e1020e7d68dfc804f1a346f4802707fe33c202ec23f0605009e3468de90cda01743468de90106364c11e8db11826012c07b8d7f0466367c02a81f9027a0fec6ef81b903fe052c60a83b9023a34cc03582b9001e345c05380b5004e417c37387a920e21bf437d848b091a1c1c3148fbb060a0c040d2813b03d611cc82384191ba6048c0668375049e0d0a08ec0831b261a346f482331b3e0fec6ef823d1b6206e42ea811b20c61d0a07bc68d1bd20fec6ef80831b2608f46d880f71b8a1e9c1198d9e81ef1a341f88de881071a346f4866d0d1a37a41fd8ddf00ae0f8401580831afe11e40d883c90101020e0418d9f040201743468de907f6377c02b82cd083200ac03c804b027a08dc0388db1004621fc05386fd0df61c1c78e870b1ba60f94699811d114e03dc2b582a304150f9610082b91a2e333481e42cd859601743468de907f6377c1f88dc507ce37e416682371b610b362cf802b10fe0b3482943038106364a165c0831b3d02ce08581e90165017636c866d1ba60b2c699805d1ab2047c1ff83fb19e2377c014844b036a367c03e86fd0df63c747a383e50ad608dc1198db12052364a165c30307e237141658d9307fe33c41198d9f1ab206d4014805501021bec7a38e228597374c165830387f6377a165c0831b3e12fc6ac8303006a0ffc1f88cf11b8a049c0da906922ca1bf46fa8f1d052608dc7358db112160a8c16543038b9e080401a85a702260fec6ef83ff07e233c40998dc5036a015c8b28593177637d46f88df90bda)) (q (ReplayFast.packedGroup 6 0x42a2417c41b067236922f9c5f3105b02d420b441b905e106c4164831899a2aca417c41b065e0cac4d1482d935e0cb456c482b96822bbc32c8ae8904f134c4894825899a2572410c4cd129d207e8b58942903b234c18e890c902f13ec812480d8c1e14ec2a987ab0eda44ac4a483f112a1202e26689208c1f133426989168c13183c30482389007200c011440387d6178c2014807871e0e648d348039176308a3ffc4490aa90a7e00c845919e9023619a8211011a0a7a384c38f210a436c56e4195832a1c223fdc4cd16691fde30686728feb134c26689ce8fe70d447b688ba8fdb15241d081f303e2065c18047b5888a2cc238ac4cd14511c260c780228e0f19741f0d0db0cfe0c84846408f89be008c047910e878701bc01143af8cfe3e1486d42d585fe1e4c85b82d50a960bfc4af8263076a1c1c38442d585fe1e4c85b8793073e257c2a582ff04c60ed4383851f0fda0b541d787f307c90b564af82ff04c60ed438a876f0a961c1c28f82d50fda0f0c2c087a5133a2b3438f836485ff1e4c13186d30e1a0bfc4af8689004e1d3c22487b485ff1e4c13186d30e1a1e4c1f0826305fe1f061bf910285ff0f843c982630da60dfc4af901d05fd0f863c982630da6257c1f082a915a51c56224871487c31a2428f80270b861d3217fc2ff0c223ad405d87c10a3e0f943d187a51cee1c7c3c083e085ff1c1c17f87a30fe639dc86d8b168e2b147c38a858113391fce3d187a51cee1c7c42483e08fe3208c85d82fa85ab0b54383851f01861fb62c08abe8fd30844754827b0d7630ca024c57700911c264af8709021a34e23f2c1a91ac11f0e2e4829a822f347408b8d3685c70b8c5af89dc8f8311245ac433f867e241236fc6df052d1b9e17186e687c3436c57042ff87c2155c26989c88317062c17f80048f6b14ec89047b38dba37523d4c0710e791e9e30686070471098e131870a8e5b3fe4230426392be098c39647998cfe2c3a131c2630f260df4881895f0d12009c154874c8f271e4c4af4795a1922c3a3c9c2b10c591e3615b832112090f0629d83c0862f0c5c3ee478186e2077a3bfc5771fe11dde27390d28ee7038c3a4c7491a311dc627183e28c5b18b4587475f8dda1d1a3acc51d0aaa3bd4277474f8cfe29ca384c70914751d3633f8ca2886319fc58b44238862108c3d247498186030454447078892326a131c70b0e0e0ac44af425184c60942041c2630105020613180808e6f098c39b400584c600123a3c2630ebd15c613185708ddb098c37647438cfe2c7a383c70713a11c96154895e8e0f2cdc38387250e86257c3968d2314751d0e2a386751fb62d52392c74712be1c1c3a6810d021e20dc3a187251fb62902100c20117e11d1e4af87470f0a455c80e8af48e8f257c38387491cf61d1c3a6c547073e474c8068bfc8e931e1455f47478f0a28ca3a1c4e1076d1c96698870981de2b1a383c7070e111c3e30f86528e0f1c1c4af870f05622702387c7070e4a1c3c4af473d98b60682387c449166e1c3c3d5876d11a62c7a398c8371bed1c96383895f05622d12386c62d16551c1e383870996c2257c4ee86e922ae2c12383c9d10e4a1c344af851d0e0e14ec269837d0e111c1e547853b0e0d1cb65df8a8e8e4b1c344af89d108921474269912b0b022aa238ac53b0aaa1e9438f8581226e2a72387c51d07c91c364ef851f09a644ac596470b8c5a2cb236cc51d0db104964178117024a42fa384cecb1e911c1e26991228e073b2c3d247018cfe2882355c4d10cb21aac84846e789d23782372d0170fa51b7e0a186de8dc3424c77a885e8dbf01c40d046d9883e18cc8c1468d8e3e3a0c34646a18ece1e8c3e483a70eb21a7c4514691821a34d2346c26306f214a43ce81df179604dc017902c8cdb0db483f872523a9171682d85c516d5190e36990b68c5b1a240ba45d5972e2e42185c527073612b4185917e8b8b098c32d805922ae3ab462a87d3026e056437a818b0b8236bc38a45bb8a620d0c1ee8e16877b1a843d541cd89ca07321ddc4211f11098e1de83bb04c644d43ed90db114916760808ffc83130dac0c485410fb116662f78efa8b271a4435a458d82aa0cb475041f58a9206640fa456386ce4752290c3d1239210e2261c0ad0392019401d802284c7098c476449981fa03e4011448d8a3a2fcc77144798da60ed2237c52f0da6158a235ce830e3e1e743a78e90824f151409344698cd23aba20ec689004d0ee60a5859c84c7098c1d2846311d2098c1d2841d0dae159c25f83b8883b164c2a3867504c60e94231852f04ce10741dc446389b6041c71b856687730e3c1dc42218d1208821dcc3bd077219f4860853f201510762658498876f0f4420e8655179a47242fc84631e6d098e2c9854704c619d423483b70a7e238447484d1172a20921dbc2630b26315c2a38469097e434c4798379076d11a62c9826318ae23cc2c985470cea11a21dbc675076e0ef41dd874d0a421f245e544698b7623821dbc5290a4623f2131c2630fee11e441f85470cea22fc83d887b077a0eec29183b7119214bc08388c10a7e422470a43b784c61fdc23c883f0a8e19d445f8523076e0ef4235882109ce028432c90910f9e1e34237814b08d20724261848c88d711e441f85470cea22fc0ab8523076e0ef426890911e9a11aa211c71f1e2d098e23c85991172) (ReplayFast.packedGroup 6 0x16044cc853b0aaa0cbc34946e58716134c19785570f560dac5eb46bd86d642aa15acb310a360ad2313c15715d114361668ea88973134c1e0449fa1b626021ddc621126d0afe15482af149d0ad658684732255083e4ac8603125501861b88a5c80b7083c03090b7041e018480e820f00c2152c15a805b093e3afa02dc2b5041e01841ce825300b60df42a5883f0daa1ab475f8c0106c6219400c800b057e3d5406f83ba8753000442991ac856b074c107806106fa1d5415a435fa256243a1a9c47d1ca50a2e1cc862109a621ca144c51b0dc902ce310887680c3083c1be80610fca083c030805b04be0ecc1448f01046a08bc11b8cf31b2a37ac6e3859509250186145820f00c20df41a9406180c2083c14583a9021a083c19883370a9207c40cb8e4f09721bb4308861d01650d4e1d6839f02190a2e030820f06fa152c1458353046a08c41d683511f1609e2145c061041e016c1be854b06a6147c29d810f05163e2c36a8eaf06be20942a987a50e3e14341d68739069e0d4405d8c9703b6052c3cf84df03a1143619b8331045e1e7c5ed827a86bf0f44204435380b60a260878289126d02ce02d902f0f3e05cc05940eb81d6189a08dc2390f4e20e2030c061021a016c41f8d2b021e40046e740b39ec2355a030c20f073e0df41d6881f041e0e7c2a481d300b60df419881f11eda065c059850d06a6046c0cc883f188a02d4601827d0a2a0d8c35e80608237393c40f406180c23a5a059c549041e0e7c0f88b95103e0d5c1be81d306be02ca02dc20f00b642dc08d47e59ffe0432376d02f20760bb40b746918fca361a08dc10f00b637dc107837d07620e7c1d98691023633cc1208016897b22ec13b42458b560bf2076d0db136503ae12b8c3481b703b407586ec80b70914107805b0a963e2c77680db1d7e1fb424fcf8b1dda094c1ce806d06fa09e436a8ed31da23abc7d58ec90ce608bc22887411eaa3dec432806f00d6098428484bc848b083c02d854b093e3afc42b839d04a60df436a826110b638ac7aa8865048a41ba432c39d04a60df41608ed30b0e01b463f449f80b6215c15ac20f0f5a040c3f68549073a07c4129837d0a961b54356826100ba218c306845109520ad424f8fa31c36101202ec25306fa0172431c6bd0c0e33d23aac2530eaa1fb242ec06b1e25216e5ec8cce90af000437f88538bf22dda428c65d148921361228276908f114444845778aee3b52327c6371b9d100e8958aa480b7083c1be805b075a0e7c1a8834f0a961b5464b84028813135c2044403821e043466780a50806184413c823f0c9d100e08784031b9e18844cc8a9b13fe1eec552483b90463aa2244c5d70911208612a80b888130b2c1f585e308111ffe503910713ed1fce10887f08b530fd41fb91808a1f10142058047107512e61be85490f5a3db40f881971c9e22ec1a94403888a271c51880d38e962c5202dc20f07520df402d8e4f021a23142a48f6d188a22ec7b2913a80b7034c12f8ccf046a08ec1fb83fd089234ac6cb8d8f1b82016c6da42d38bc60b2a08fcfa118b20b4a069c11f08a2117c10783a906620cdc1be85a9021a3cf46678091046a0274120823b097240bc1e8903901a60b842018c7518da189c28787ff04de193e22483c489730274107837d04be11248ae8f7d1806363c00c8255176e3cc41b18db50c9e451c25c411f841e0ea42d4810d041e0cdc3fa8dc9023e34b22d4c37d0a921eb40f881970b52027411d87f3033202b413b405d9dda017413c460986c6143432784b685a70b4c0cd450f8d5e18245e944578a1e115a0d1c1a319a233940db8ce8903f1eb4107425d8ae609721e2c80d078a38ea406c6330c7a38f23ffc1d51e351ece66e827a8ccb08446198ea88b5f147428d89cc81df03bc4b9427d84fa16bc13b450d8a1a0ad41b1445788ae0ad46368238879f0f3c1798f06841f083c4a9866508923752362c3790d891b9622185808d8b1f6c36287e0886f10dc77b8af0872314cc1c84271908e289a107c6650dca0ed413882b1041e137c6f0853b099a183c410866d12c9083e33286e5076a09c4158851f101a135c107460f82d640ea107c4190586097c6f0860f099a40bc1e8820f20751dae7d08f388dcb0ac42a586dd107e37522c5c1652071083e1798dbf041e3652278d0db16390b5e2a587b284e309c416b8952867f13c485942d7867e09c428f894306ce3cec16b853b123e45343b4876b0e3e1e1c7378555029640ec41f42d784e2250c19f84d708a214ec5c289151bf619dc16b881e867f09c44ae894321661c7c3b48f3b067e4212138c6e5109a09c42c58a270a7a147c428871f0f4a1ffa428c84923622cc4384c14b2075162e22481d30dca2134138870916761ab422885490a6614541c284d70a96162c4de88d71bf6175c36e82828e133ab442587d30e122cc2278c71f0f4a217a138c84d0dca2cd428c90b30e3e1e943fd85530cba13c4138484d95ce1b9622486e48e131bd442446e58a3e14ec2aa87a30f5639dc3b687088b33424426686e485071664141484ba05e172c81d41258a3e0492423c0ef1561210e29d911c8247094c09148418672106c6d9462f9c8218bc72248038672106c64740d39006034c011479f8f3e245c0aa8944907f110c4ac483d8816101441dc5a707bd20e612b827c906b0e3484248338a7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a042fe8c79017612141538827131a3b9c4cf4827a0f62662340c9bd0ac60a9c4d5907b132119b6340866c904b271415889188fff1e1448846818d0225bc4bd85fd071e121463c831912ce0a9c05d8e131dce25a2340c9b313aa26f4292836d18d21d62336c9cd137626c44b885430cd9189634086248f53112449a44ed899214ec1ca8683067613b438b4795802e076c3018b488efb19f415a47738a761c7438f87271cee1e943ea8e8b2172155219dc7f9030a0cea3a0c04323451bb60c286831b110afe15f91668dcf0ab44f146e58a961b9a350c35706920be234ece8306da1adc00d85f90636464a0edc81303b516062468ab886771a0c87041db83b6110c2c0833b0a76132428d85510f4639dc2c9c7f912990cee29d84c90a3615443d18e770f4a1c7c19d4581802e160219dc5bf067643022c0c95f05fe0b543b941db8b02076c2c984c90a72146c2a987a31cee1fe458645938992005c34e8101188e164c095c60b201a0394051812a8d3b146c29c85530f4639dc2e986958ff22a922c0c1db0a36005c29d8695088617542aa858114fe1e9455a871f074204042ec8c4704a62ec428382970f522baa34ac1db002e14ec28d8443172216043d2871f158e164c5c68a8e8b2704041be8ebf1f121d047698ed111f208bc5de41db802e14ec28d81db0fa215543d18e770d2a164c3fc8a188d2b1e5451541db8d2a14ec264851b0b26110c2a887a31cee1fe43d2871f0b021a744fc8b8d0dda076a34ec4c90a3615443d18e770ff21e947418593215a289234ac0170a36134c51d91c1163d12e63fc84b88c071a2409e45938736312a25cce1513f10fc633e91ae85cf0db41c7853b23760fc435087691cee3a0c2c9918c81a70b9c8ea40c58892448200bc0c5002e271a062c0c501a6005c301851f0a7611243fe805b224212e2301c017018a034c3fe88270a3e252a069c01701a6147c30145c59d5a1f2473e85c48c07222450d40e181c2155a279c39b106512e625c8a6c89473c2416683851da610820ddc4611301005e00b883f0946005c0dd44a3802e128c28d86e48947016c4954017802e15242ec80c487cb028c09943658a9645b200bc01706ca25ca13ecebf06fa094c13e8eed0f66184c11785ed0b0d0d9622180170a3614f42aa84a30f450c2e18589b2802f13cc1b28445002e06ee02d80e303750d963d2871f002e016c43341dba34a0f9200ec0fb01fe008a00bc695002e00740ed87a50f561c7c3b689e9055a11844f341db8886470a00bc695018a005c129854b0dba200c1c086030e3e076c333876f1f4636fc161825304223aa46ca80bb06ca00e2301c7a509e714ec5c841db8a96200c30184f2802f152c28d86dd0d3a005c6d987a31cfa2dac0ed80e911d5005e3d18e7d1cee21ac7458237002d007629e851b003a1e9438f84d30e96466c197877c83b71e8c3d28e7d0e3e416c0d581da8efb14f428d91c10aa61e943d5871f0eda13e48cd46c9a256287a34ac695018a1b2428d853b09e61bb4269912b0baa279a376c6ad0a760e7428d837d04a6134c8958b850dda2822279c51b09e62892364c6c901891bb672c829d98b63eac2fc860d00022fbc60482cd01fe0a72364c53d073a1a743d187a51cfa1c8438f8f3504a62e34537469d8a7a146c00e46958d6603142a586d5216e420c1bd86b30c3237cc8ab88828d2704bc098803b01c913ce22184b8856b14ec34e86c8818b031455d851f0732271c100c6211049031606282010a360ad44ea888916450ad615a84d30d2e1f6c07642b58a76146c34a8552818b08044388693056a0314565851b09e50ad63498871056a0804242893a8d2721c415a805b0402248c3c28a588c03134c266898887cb0f044f342b58d2621c44ff82b510e21a4c100854b0daa0f947ff837b09a61802349c8710a3614f42aa87a51d06080437684d30d251bb6438851b08050a1e1438da08c03155c3d28e830ffe0e7c2a487ad03e2065c24c85570f4a1bb430082130ef91bb64d08899154118062ab87a50e3e2e343768899149516f62de84168beb17f430089f48403110c10085f490cf2e3449545f580b6146c29d85f50aaa134c43345f580b6155c3d2871f0bea21c628d858090cf1e9438f851b0b021bb22facb8d14a516f62fa836287cb146c25187a307c9128e73b80ec84030804269851b0945080610085570f4639f42de80e90a3616045b589fe8b7b37240878dcf026218dc2008dca894716044cc4201856a043c08986ad03a60e7c2a48dcf0f5a07c407c8199004a025c67384a31b921fd4299845107b2145489984170bde010c10044a38916129425180271b8216f47ac43af872a0eba0c4c393031114862988520857f0ac415f480d8c7e20322c6c3710b1920fe224883e90cb0e0486f485b8b2a0832110c48b04410b5602d82d4909b3afc129839d235a0df4426485786d6224a3ecc38d0fb1214e5e98be6888300d42204839871a275a3f2c0d50265127628f849c856b0ad440987e48d7b0c8c35e42b598be0ad234ac3790d2a1e92412c4d31e59207e1c182df0d851f9615a87d188862cc23acc5fd19b51d565c68a7a8e2704dc040425584aa095c20b40058e260012301c2110ef913ce3ac84ef0c0613cc3e846e58a762f52349d0ad13410ad615a869315761b944e346ed971a25f2349c51b056a) (ReplayFast.packedGroup 6 0x7c410f825303a620040918c471da641b210fc0c9061a087c571430d8192200c0f8839d0212094c18687bb14790c3658c8a230a4e1c8476c41f183e22bf210fc74b142907c6084880301920e14356830d102a1f4c0e9839f22b215243d681f11eda03e40bd819703320b34109809504f609dc3068863049a115c2f18247043e0dc488a8b21056e0c423e9c30d0fc61f4c50247e38fc60dc48b487bb0e3a3bac51a47e396321f8c511481581922d641878b20900703240d388028fc73a343ed871f1dd512b60e782ed03910c7e2568b188193032418f81090f87184406c827b0e72199611d8132863f032404d90790212032404d831f0cca3ae218fc109070a032404d87c3220602ec084833717ee3af41c3915f0fc628f48af810f102a0c7c6d648158a86457c33f86cb0fba1d6c14d8afc8fc7288c74587db0e3e2b8c58c83710a4e077a3e1d1130135032608491b701911f060f7901f0931035e06b81328eb30e3c23646ed8a7e1bb23a9c09f038d09b61cd867d04d91c368ce80e505de322a302cff909f10c7e54f832115550c3618f875882132a4408488150ffa19e2084ca910c0a1c341868109145a43ec1518a048c0b1c34186881d066a027c0d390fb019214d408486dd07061814588881f0cfe08a45d9824901d21f0a386c30d0e1a1f040848b388e5b13945e6470d861a1cb419b870d021e1f8c190915f1b590c368198a3d0ea6209c1ce882f107621044db83751d3a0c344ee871d0e1e19fc5d980e913b2148c47591a09077210404d4827904e1d2c3f1482f8ea620ec41748418e962c8241dc83b194e1eec590483b873a26ac5a989b6905f209c15187d2904f0a8c4cf47d395561eec54f4759865a2b8a3a9c10913863e44516472d82120a8c55b46f9867a1be2387c669205d0e0e1c18fc2831705440c5470d85462a7a37ac52719011ae60508c508cf31a247c9802683f70cac1c78b8682c30bbc0e441399cee1d745c08679027103265a58b39013603244178109104a28f2084c2ad15210326084809b019205840fd808d866a02320fdc1fb0bfa0e3c391831883f70a040898b2f03f63a74584882716c1032608480c882c31b6c30c8a8b1be50236046816110c903262938543071e044c1538ad7110e17f43ac8c790f921f4c0648e7d0dea416c3a981e68947033c1668195010e073a084cb39013620bc35c8109094628f235cc83b0e1e1ae438682210e5920ee0898281055a1bac1928a74905f0a9c56446eb86d60e3c27c876908ce20ba0fdc36b071e158c18e82b70ed220bc0fd86ea905f150c1b58527071e13e48cc87d916f21d9c06481371cfa02040f34827a03e0232084c36b0a860424590470f855a27ca084c109064a1c3a412cc47020206340c882cd20e5208e04380228947311c1d08101031a0644251408d84a60232286c16102ce008a046c08d0a192076548881585462b22407c211066a20ea3f1c2a315551cb61568a748ccb0d441a78335192d062619281888ba307ec0fe875c81df03bc4cc449b8a7e19f4885849a862719fc4da429b8cfe0c8418582b7214d04262a1838d0cfe0c945d990e701d21f743f1829b0eb61db410f81090625172e1bc85d0892b084475486650b96208a079ce1501e50fbe64290e686170dc43b141bb8dbe098204dc9d3013606ec13e86d3102909f6369909c83770c2c0dd827d13060a8c4ca427d83760ab4153897c837726f434083ef055a06ec1b587670ed239f438f8527171a21a40ef802f04f90fbe15682b1121103ce82d8b6b170204dc079867f03150c2e18589bd054e26621d4c67f0e590c2e4e3809b101e0c2c4128253070a1ab42f183a907de151c41343ef8616118c41285e304a620740cf8689105e009c754849518b20fba412c385103a20946e586bb0c6e37446e7868f2282009a413c5f70742040c130882710c619443d34825977a0844412430ba0f60c2a24acd771b8212544e8430b814604cc05d830a906718e46f2482784a62ef475a804504663dfc14b430b92e60c2c4de45a5870a18342d286c6904b0ce420d8dab0c7a36a240ac10f0ffe37da407c09b0a5e2054407481d888e245240acdd50c7219046fb85c91bd5203e1c28efb0c0e1b0c16f88408f6726fc0ae89a48a4b2654158890a8137149404d86d48a4b026c4e589e10bfa415c04d82150a4a45644bc89e11396348c3d9409b8a4a275404d8619101e261440a82af122520562ff8a870f9220541518996902b39dc83d881512e1203e29289d50136203a40ace8b0c723732407c485130d09f64078113050241ec4b3905b0e262daa04dc9c713aa026c13e88150f0a42b43e48e771d1e243a40ac78512151ffe310899884fb27542fe8c79017609f204dc9c713aa026c85687c91cee266474789b28f67150c2fe8379215a31e47a587c90fa6032440a8e7d0dea416c5b587538e261e7204dc5fd00020df41ce825320f63afc18d8d2306f242b463c87cf01761d4c776884d04ee25ac103809b0cb63b3a122c7b306ae091239bc1370e6d1a0615689848cdb05ec09345258cda14944e589bb0d020ac44894681a0f60a9c4cb45258d0220943ff85fd0a4a0e3c1588759055a243c3ea8909054e31e418c876d121602ec773881c8d0319b434089c513c241ec15389a08d0319b434089af136e0a9c83d89928d0326f485687d50eda)) (q (ReplayFast.packedGroup 6 0xde45b786e10fb64324553422b81ae02fc4ff851d04560b5400fc01f236508ae06b8665017e27fc29e851d034e08ac22f8251109e248c1bc84490aaa1e8c3d28e7d0e3e29341c986a30312079a1bbc4c704c509460ff8936845708ac52a8599124508ae1bb86e103fe24e2104c4df119d062602c873703b904e606b8665017e04e40c4853d0a3a0824173883104560de442591df155d0826089853d0a3a154c3d28e83041209441c6869c84a342b48488a871d222abc55985f90caa1cb2104c53d0a3a154c3d28e83091e1c7c35986f1109e0db4801883903be0164054868c8273062409c84c703170b5415f41398a7a14742a987a31cfa0afc16a8bcf00b604e455141898a3a0b9c4fd40bf8cca035c05f8333031214f40c58aad0622436c33f87e11f3e1e1c0bd885f1dca2b420c5c403062213341c88ac48313281c0c4818b1406147c8d987a31cee12e20c5c391140214642dd4189940e131c2668a030722280209cc1890f2502f61ba91a1017a0774017818a817f199406b80bf0272082412884c715a9094629e84c7045613345668c8d157e2aa41de8b908457131c55a420981ae02fc09c853d04120e3428f85530f561db435f84611551082655a801f0f8d06260928189126104e64fd8a03098e1ca43e340bf8cca035c24586e70a7a02fc55c8139097e1334568860f15862e443d18e7d1cda1d140bd82d5014244e209ccab9071a14f424e8325155902fe33280bf07221d3205fc665041214f41c88abd0aa61e9438f848b017e2ac4737917f029602ec40740bf8a7a2af42a987a50e3e1e8c73e8665034e08ac1c690031cda0ab402c836b093a39bc8bf8a5114aa04e409b815b017e2f842f4825084572abc2ea8a4e8413152c1158ab10a7a1ec43d5876d04111d363ba874c8efb03640964775899a2acc553838d064a0284442474d80b60afa104c46104111b9e4fd8a070722280426686e713fa110c2ab87298f561db423089f88dcf27ec2a5822b0dcd1bc655c851d0de21ca23a2cab9055a2962394c48f149d08261048aa28ccb266426984038a3e100a2ddd12b13f108261568a4c81af035c1048a9b0b762ac215ac0170f2a265c4ce851b0886131c33e87ff056915fe2bf908081af1d1433280d717ee1d32332c0d70cca1e544d446658e8a035c394874d06fa0e7c1d691590a9603647c5866523891dae269897e8e9b0a8c530474581ae082457347298e52016c06b820915ce456439dc60305fd1ca606b87288583194416047338186030452f45718e8a15c2394c2a905462492348c691036606bc6a1472199c233e40d58cd68ddb0e0419a87f285f30cc417c459988921662306d1231519035e104860d0dda3f442a586dd021e035c34483c18e36188473440d782ce1f0425f80930a3e0f0406b87d08e3719f43cc43c187822c32376c60d04123f4437647198a3e0e0a376c6a912a51b4616a86bf8a3e087a354c51f0b8519e633e880489df271c27789868ccf0c9c86c460d84120a2c4de85bb873e39d2290c7f9135d145e4448a6e89430e6410044578732147c3108f2c84130a9c1048a9a87e3131c3be4383898e0fc218fc0bb0a410c3607e80f918ca0bbc2dd849884130824153851f061a0c440b384bf08050c46344874d004d0c361d2854b0dba0c443b78ac5099a0c32188c51f10260b9c4d0430d90321eac3b689990d7a2a9216cc0950265090629c89d082cf1f040b387c10326024c0e44209854e2a6c153824104120b64409890a85b30e9428f830d05b21e4a186c51f072224e4266912b126108261538241041224ea120c2a704820aac52942dd898e0b7216cc2d923650b7629c87ca84830e9402d87930a72147c120872885b31e8c73b835884830e942638792845714d43088382844f00ec7c7421fa36645443d142098a3a0b9a0dec3d11e6e104421d90370a4106066ec8ceb036a354a084c06b1e4e01d2064cd4f1a7e06c4668409780122da2045c0970116008a044c10901121f0c0644123824606dc0dc8cd4824735ac0d98d02819304248db808982120e1435681230302074c0448253100204041d08c0908420a5c62d8227059902260c081230192069c08481bd011245620f8c6ed0f2e1b420dec1230dba1dbc08482110192069c61e81f104120e6410f8b33167e149c0ab81bc843f226c35e41bd96f22cfc33f8e8f09a21f6c3ee871f0e361d6c3798fb5037a1aa419e90e284132adc5678c1b089907c65888c1b04110606091818116da04240c081230192069c044c38504220cc43f487f101aa07c415d808883e30cc464b83511ce9060606481a7187a042409181810dba03243b7825303e23aa2044c08902e107c605d821f03e108262268b268303048c06481a7187a1b743b781f1019204240918181194202ec0d38c3d043d060606481a70212048c36e867907461dbc3338c3d04220b0c12f86ad0bf200046d98d9504561afc16e886d04c2356c01a82090e661cec3148775030236047d083df1b7e0c346f58241046e00fc6798da105b237da186cf031bc209542504181830206a40d68b11164e0dac38c422b834e1dbc61e8211070a1b0c28b822b05fa0d5c75480bb043f1d2c10f422b834e052c3b58d8103022de45884089a0b219a43f48baf059a0af404487a70456433210fcb1118420c7a0f8ca2d14860e3c22641238212) (ReplayFast.packedGroup 6 0x2a5a18bc3170ff10d5e05c835687071b5483c40bf97fe41fa01cc51f058600e40788383017d121e28f8397043d10f673e81e70ba206221dec5d5166100e601c8c4900650a7654189271e2e29e205ec1d1038e12fc8ba4039807202f414e851f0b76121a14ec0bd077a12841d480bd077a0a7401943bd817a10f429e851f0aa61e9438f8e6f22fe00bc3d18e7d1cda04dc0928281077a216425c443d817a147c21e8a6a817b0ab401c80bd0066125405e80390a3e00cc89590fb143102f615680bd006643ec59a40bd899a147c01981a7073644ac10f853d0a3e154c3d2871f06ea31044eb805908ce02f214ed0fb0539135e05281ce8973416c0408b6a894313345384495a1f61c52243d12b13cd10f687d8032879f030c06089ea807300cc2ce8039074200cc89283658c061e4a14ec4cd14f900e61d08eb9006700e429d81db006500e601c82c3063e0f3c2344033802e0a7421e80330972272420189b5064a2e443d5876d22ed0a7601c846905860c7c1b28e59073a0e0412986ad053911a62348038887b00e421e846983b60b5221ec2c3063e00e43ca83cf84a6036475443698a3a0de430d42d78e561c7c082403980721e5400b80ed83b61a240ba89b4807303b401c8dd505860c7c05c803321ea0d5c16b84bf072225d4300906706d20e34051854f0a9a04c409980e9017620421c8c4550b150b5e161831f007202e41ab80ed1bc200cc2a582d709d2067c7e742d79bc2135c21e40ed81da0b0c18f8039017200cc16b819f1f9e0d5a05cc25901f6104c06880b886af022c098813301fe0d0a076c7f5006603b429e839081db14ec1ab80ed18490d5e28f86c886531564311403988d2117c16183290ede0d5c25f84c704c611441e88dbf079e00e46ca435786520d5c6f0419d9eaa06721abc4690652135c3b781db04c50ca639d82d788d2152c38786d4842f41ac3d241f3855a262a0f6cf0f1fbd07ae348872083b7122c301410586ea147c0ee4033892a0b0c18f80330202041441f8dd4820b1254019810505ae122c161831f0dca0f4422f8fcf1b7e0c0401c82171b290416161831f092a43d401981050206040416b848b074207ac0ed86e518320f4422f85310e7a36fc01c8d95183e085c180800f028a3a942438411206e10ea019c2c3063e125487a82d70916076c372914b05860c7c1d081f30a0a30640f685390916182c80683570652128406e841907a210fc68c8dbf0ade40c40198d9489bf178c2f2823889431e542d78c5f0aaa1e9474184ef0f2a275224ac54b092a1b72124c4430892244a114c2290bc609221abc3570dbd0b5e16b84958586407418f44698fea10f629d83918a3e154c076c7a50e3e1e8c73b80ed09e214641df851685af0b5c21e8390884304041d081d304a60e0440480d91812108221ec2c30ffa0c7a218c25307022e821c8cb3710262742199c25918450b5e1998c6105ad0cce2a586dd1baa1124409895281df03bc48a42e385c6291218fc0f10e3208aa171c48f13dd076e2a586dd092903c611580d703160e442a5831f01e20ccc1d986d505aa3ae41a880150d12009c144843081e310f429e846901e210640ed89df088617f420f40f188d210f42f482d502260b8c5ad88e501e111a6234841903b62742234c5e908d220dc28f8876863f08ac14480d70456062c1c8843d063e2a3c199851f0dee257c1ba851f0c42174c7ce87db02f61c7c84a8752863f035c115818b072210f42f4831f151e1284171c54b097e0b8c1db84d313bd128628f853d0aa61e94741848f16b50c7e547851f0a96174c05987db097e0b8c38f8669063e468224ac76f0dc910f621e8a330a36199422183331d720d3c29d85d30fb61f847418787215a1544523891d22f110f6392843d148e0a8c4f880d9092910f628f80b322f2134c334843d12ed0e461c882890455115e3d291dc8723062c22b84df04560e44199851f016612fc3108f9d02f615ea1c8c4df04560e4428f86f712b111860c481e4872308ac26f84570722183c28f84a10a7a1bdc23089628723137c22b822b0722147c34684cd09431bdc4ae445789be08ac00b84570a3a128425f87f508a214c42e985cb0fb5186e3b981dc8943147429e861b0aa5115e00b84a108ae1a8c234c4690fe9128622b86a3097e005c2e987f50fb61144334851f0e3e3f5c0a581dd06ea12844c346a389a62752346d08b07762f8226fc18b0456035c26f868c8b87024c41144df8d46170a104c4df04111a8e1998457097e082610480a1222604c434ec2b9039d170e518860f0a3e02cc2e1880a8d1b08ac06b828b12e5125619884948ccb076c4bb45e98f2a27222ddc4cd13dd166609790a5026512e63ca897688e7110c51844618d8a3a320c5c22b03160a9c59b40f18a3e0e5c29e89d71882154c02c80f10f4a3a0c23944038f2a27020c5c22b0806062c23082a70a7a12e459d8379099a477c59a884b166112e611583970a7a044c28f89d71882154c02c80f10f4a3a0c59d88b508e73a64346446188c20a9c11544618456115c23983910ff5100e06b822b054e289a128c449123d04e629e813910bd08ae05f8a9a82b7110c3d441398a3e0e3429e87a30f4a39f438f8e6d03ce39bc8bf815b02a2020205fc665027202fc06b89ff04560944199831109b2027c39f42518a7a0ccc1bd8eb9069e))) (q (q (ReplayFast.packedGroup 6 0x27e04f824b0486173c1168013000e01c40634175a22239fc363410b813e0dfc152821d0012001c022915a8197032c54680cb0216115c29e803910be1e8c73b90db14b504de76285d282170184065803908ae2792070c1ff1605032e03080e11472042c06580e112b9049631089fe81c304942248519099a0382092c125099a02e2092c0cb00c2247a085c53d0189041634e81d08207028434e88ce8197001419b8103019612fc050839b017b147c29e80bd039e052c0bd8fbf0209040e0858103000a01840928137066e1ae209bc17b0506287a092c4cd0195042e06584c7099a1a240ba8b248207032c01c84cd15f1039e29e82170aa5032e065803900c2147c50786c90e0e2872065c1130171020e2d5866e80b314e42638512800b147c041800501d2016406587d109e5032e02c851f01060014074803915ce29ec5b5872b05ae1c7c0a5815d2342064459a405981060162063c1cf038e13940bb4083800a042c29e80e9071a079c28f900306d614f42c14005800a020c29d8a7b018a254a041c00501060494156892a8107147c030803904a2039c29d85550f4a1eac38f876d1cde45fc127810280830dac1c78040800b001453d8083000a0a8c55840b98a7a147c2a980b3018d020e0418005017229ec29e83bc8173077400280cb017204dc25f801a826f131c31640c78f4639f482d87a50e3e147c1ba81052342031c09b41dd800a07740414137826e07320eec51f0a7a154c3d2871f0f460a04089803915ce0dc43c091b1005e053c0e6ce7d0736174425c4083800a01660308a26800b001415682a714a501061958828800b042c0658005055a0dac29e80410f461e943d58e7d0e3e1db47368e6f229a05ec041404197222a12002c005019602e425f82ad098e2a3c00dc0a107a240ec20283ed05dd001602080cb0a3e016429e85530f4a1c7c1c689d702f6400c22f81a7055a00141b3801b1cde020e18d814b0399016601c806101ce0ab44f584430aae1eac3b6856313cd0106065810b0a3e106422f853d0aa61eac3b687a50e3e0e344eb9003034e0ab400285631cde45fc0ac80a900821c1442c8082800b016401c88551cde45fc017813702be02a400241918176139474a410b855a040e03089ec8197032c0308b35099a147c5138b350a7a154c3d2871f007242cc57340cb8206032c08582ad08ae2a32085c10b00720ab42668a6282170dac28f838d0a7a12744eb8553063605ec3d2871f1fda0772081c0610216018422b8a38819712fc065851f0a76154c3d2871f020642cc59a410380722b9a065c4bf019612fc030810b0a7a147c2a987a50e3e040a085c03901cd040e475917e81cf0ab44f240bf8eaa2cc2030c0bf03b6039c0308b9501c6257c17f874880c30cfc0ed80bf0f2615240c98fa901ce040c030810b088a1ed41558a848217147c33b853b0aaa210c3d2871f22420a72030c0e7067e076c05f87930206147c01c80610a92064c7d486770a7644941c389630d9a1f6c741820f0d6d040e19f81db017e1e4c16280e781ce02fc1cf81db172a0bfc77f826281cf0cfc05f81db00721e4c0f780e705ba13642288549032612d4037810b205e104c0568f0b087d039e26c84510a92064c25a83a101ce01bc081819085bb13642288549032612d47d485d703a61ab47918411059640ba162c54903263ea40e984d908a212d429986ad094e175c3438585082e02d40f7424f86de0e3c162862a83f711244a1419185de40e205fc24f017e07ec0c8833f061a2c5c2428a72849f167406b848d03f502fe0fd80bf0446035a05fc24f03f6064419f830d00721764623853702f602fc1418a64817f0a0c05f8af4849f07ec2ce84a101ad07ee19f830d049e0b740fd8b2d0a9a2c3a0fdc191067e0c3416e824f00722c5c57081fb14e50b7612782dd161a1534591424f867e0c3401c82210a760bc419080d706162a3c1278ac68643311c0bd8283160e1534575430d83de03f407c82ef0326136427b428386420adc1d74191867e064406b828309120c341118b1e861b0cfc24482830322035c18884e91c290a0e19f819101ae0a0c18683c1091214ec24a44898a92064c26c8451096a37ec244902e87830cfc0c88283061a122c2a586d5054e043c83c83c0861b035c55683210cfe436c3ee86f301420f44272840d061a17748da8ad485070a0c28b45318e36009a141c33f0322152c08785310a9a1b7414183c18d121b741e04531867e064408780d70a960e9436e8b670e620a0e356853103a60a0a28bc33f0322145c558854d86fe3aea28bc6ad0a62074c2a583a50dba145c56382838a9244940c984d908a212d46fd8f23068a175c141451789160c420c8cc47020206440c6834320e50c3689281ef069e0c32274c81b0fb50cfe28b8b95067e13a459a82ab151913a628b8b9509d20cfc49682ad12a9145e19f85170a762d54263860c8a2f13a4277c60312bd0cfe27484ef0a760cfc28b8039172a2b9a28bc03912862bec29d8039098213c68918a6089df13a428c84ef02ba0cac5bc44ef86d600e427782ab01a6296a277c36b0072034c49e44e989de13a2049c53b224a0e1c1a7819303de147c5bc849d029612fc8828093039113be2ce80d708af42cc38f84568127024c24c44a1898e1282274c59d151a0a8c56244a18642189224acb2d0ada) (ReplayFast.packedGroup 6 0x15543d2871f056206ea069c0d30a76072e0598b8501ad034e35480d282d302cc5ca860281a705a406989150a76174c3ed87e10e3e1e1c28f80b3003e035c2a984bf0f0246c405d814b1d29034e05980d702d2043c16181730c42034c6aa41698732001400a86d0816705a400a80b3039608ac5fc896883970a2c0598169037b00544b940b3816608ac29e8b85016605a400a8998816705a405981bd0a3e0e5c10041bd890e147c00a821d003e27442e989a90fb61c7c0de40b3802a087428f81cb03be02cc57c41dfa26e43f438e41cb8ba626a44e78c4d216502ce26780b282d314ec0f082d503be072c354816913c507860ef81cb0892147c09283f083bf14ec0e5891b176a1f843c381df05aa001448382512385077e0e587191235072e28f81e105aa072c22481df0a7a15543d2871f000a08ac89b80c512f9078610181ca83bf39ec0e5c937090e0b54151892a810302042aa41bb86e245ba0c5c8491615005e00b805b000905760029123130504e600289d4826f212458d412b8cba2ca2085c45713b503c6234890c81d31c7c3c040d382aa05744e740bd8f660554313409f8c22408a02cc01500b2035c4d4801f084200e202cc48d00b1024e06c8611070a3ad202cc4c7002a275400f801513660a0c1f0817b0caa311c757899904d2261a00fc059002a005c10b801f058a146c1cd844306261bba00fc01f00b3005410b8973013e024c02c409f802a085c4b980150a3e00cc10b80d3013e26944d38443055a25fc404861f2305027e00a8217013e26ec16e853917221e8c73b8520813f005400b8217013e07cc00a809f042e1a0400a851f002e085c8d987a50e3e2e3405e409f9012187c00a851f013e1624162409f802a00cc00b854b013d034e10b801501a626ec144899481a7005428f8217053e1ffc8c140bd96ce262a049c015002e152c05e8c470202074c1ce8015002e024c09540bd988e040436a90b70255016600a8217053e005c15a89d10a3e016204fc6dd0672106c33e8e248127094c0dd408781fa3e9c033813080b3131c1cc8017042e09042a887a31cee401436640418396073c04382ee802b001402c85790126147c00a8041161a0e4c00280a10cfe2ecc37780e90efa1f42020c093000a0164050851f071a01044428325011a0b9c5724015800a01641298015012614f428f809f0fa215543d18e7721b62c3204fc0a1012601641c68885064a027c1408113114204e458e409f813e00141c2809300b202842a585331f961b7477d860706062b9c1c68885063608a204fc0930142115c0208b350142001402c80930082094c00a83850a9614cc36e86c30caa0dc429e851f0fa215543d2871f0ea2077c05d8277040e43cc5864093800a01642bc800500b22094513800500b220941b580d3143902061b887a5059e1eaa02cc08100b208ac1cb80a10a3e087c0788add0cfe125c5d940598102016411583990a76001405e80a10a3e188433887e10f0e042c2a884c701e2062c509408181020e6c29e80a101263a343f0872f0ec204c2049c53d06e2147c0028aa504461d8c33f8acb049a472c00a84431575020629d808100b2024c1cc809f0c4219c43ee875b026e062e19b8208826f0e6414d8a208217431c239409f97ee0012049c00506fa3aec4ff4081800a016404083871d790206002805906e2028428f90c10fb61c7c09881330176035406781e102960c2c19b81c680b30164040822b003e03c41538ae6810301641cd80930102152c36e80050736147c04f83b50fa23cbc079c621156102061b8853d034e044c41a832b01e61d9c3b487d90e3e0202049c01f00b3001402c822b01261c640c54093817a0a9c5054059900e042c02c8093026e152c36e810f1bee115c59a830d106d04de4fd8a2f026e3ab2049c10b0126016602c90bd1d5a2cea02cc3710a3e0162085c31f070e042c1c78399158e44944fd410b863e00142a586dd076a131c22b854b0dba0c5c1c5810b15890c7e2a586dd000a0ed418f84570a3e024c29d87d10aaa1e8c73b86cf166a188441b830d13f5024e19590850ece39dc29d86cf106e024c092431f86e2147c02c831e862f131c29c848b0a3e1f442a887a31cee0c5a18fc4c70a72147c3e88678813f22d404f8b3a861709fc03a40f38a7a0e3418540819cee39f428f83710f0246c42e880a9005e053c0798080862f2ac470a8b3686170cac84c416189ca0582178c683062d0b7600b840285af14fc19d42498492026a162c0170bd10b062918fa4854b14fc886429f98be026a14ec0d50861093e1158a9e843b0b0c18f40f1858603c210dc1470581085e0d38794841f1ab443141ff87021fca065c1d5053d031e357821a817b209406b4005818e02f4002851f150a110c8e5867f14dd007e28f801e818f018405e89ec800b00140658061017a00e40638a6103bb27b429e851f125611242aa87a50e3e2a3c0dec7092361031e05e80610a3e46cc3d18e7721aa27b204fd0750b89001601c8061000a027c06540bd818e0e6c05280c70196139400283370179027e04f81908037028427283d1003610142e6840c832313940de833702eb040c8a5410b89ca378204fc37f066e440c085809e818f031c030853b018a247a0b4c0c51235031e00280cb0072152c83c833709ca39ac0b486d5079a0dfc299839d02ea)) (q (ReplayFast.packedGroup 6 0x42e6f586411ba903c66a686411aa103a6270904681cf356c070cd81035233ca06bc0ad02524572004c25315da3ad2003c009000e0a7408840d389b6151486940cd8b463fa2062c6af0d6208e205cc0050dd102ae294836d09f2466442b83190ece1da42fd85fd0e3e1e740ac82c90eba02ac0668705054e1b8a059cabb20f628c2049ce150d29016e156805a810301bc7fb40618a5a305a02dc05b010200145b390f916c2018483d82a715a901861c78a4707520182040c00500b60e3c0d38081160a22545848a670cfa14fc860813b0fb61f8438f872f0166285441282a7049d020602d80b90126284c83d808081731b5c57f836b071e43043ed84670fc21cbc741871f0a7e19f40d3813b215a2a1c05985f901721ee45c48af2817328344f283cb180d02ce1bc8529071e11845d9406196022cb202dc05b00c20014044852f04ce180c509809387522b82040c2a7153901860308005011202cc2718bb906ce0cac5b38a3b0a86024c1408113010102ce0028367070a0224297832b16ce139c0508bb90ac214dc0498131026603fc5fd9126812720dc329408187521bac58b4061800a07e4044405b94c22d9c547405980b2284432c8a1680b3196c428404980920d4c23e8e1d0d32398a024c6550f1211f472a869f1c3d00e6002896080673da435a401f8092117200bc0050429005659c8005800a00e4019801500b5001602c8005003e1ff4030801715f613b456e401f803e005c507401f80c2020402c80931a4614ec21b83790a3e001400f8113002e016414083690ee6052c0a9814d0b82073405d87a30f92154c24784bf1d2a298a049c06109a6024c0028113002e02e45304093800a007c00b805901262bfa040c01700c2283c00b842f15cd018600b8005002a26a2002c0c501020184211853b0a3a001400b8449177e155420f80b314bd031604080610846035c074801705aa056c06280e7134d031616a84c902b502ce3d285f90e3e3a0c3ce85c11d22052c05d86551cf1020600b80d70a7602044a389ad018a29a416a84ed15c9020629d80d7002e018404080b3018a1daa059c0d700c2020429d851f002e448c4bf888914b5020603080e906fe14ec06b851f00b20b540408611098e19f475a85530e2e02ec5f440818a3e005c10b91b3134e1e94061871f0fd6087a030c0171285001600b80590a760204359851d000a01844a280b301c211240698a62800b020428e853b002e154c3d2871f0f3a03c40ad80050f3e448c531843712fd03c6040851d0a76154c3d28e831d22005c0fd80f10d660ac441540f1810214ec00b86d9127d020629d8017010201844a280c514c6131c16a4061802e133c260806105aa03c4062897e816725141588ae88103147c29d80170aa61e943c58081042e2bfc08582d509da02ca085c51f0a76154c3d2871f002e13c449283bf128902ce757865505822b7a040c0810a3e14ec2a987a31cee005c07880c512fe0b543fc89a28103147c29d85530f4639dc03087f915ba005e0858017003e02cc25f83b7021604e40598017214244dc0a78c270e4e1f5454385f902aa007c0408059166a1ff409b836905c5053e26490a116a904e60858017003e02cc25f83b70216428400b8015139d042e00b80810166134c00a89d481cf12fc1db848b0a3e14ec02c854b056211240e280d398ba155200bc0810166039c00b84d308ae131c16a826301a6212c09c40d38216245c5e08988802f005c1bb40818166134c05980d3003e053c02c815d0a6a0f4481780a30812020412d415d81a60054076414f802a1fd2069c0e701a601641ce80b3098e1fd4269853b05aa0574228814f0a6a147c35684bf00b205a40e985490a2a318420884130aaa1e9438f91b10296211c24183dd059607d41808199058e175c85a41698a76245416a814f18c244840ee415d92be0314826414f842e005c124895f2242262a069c0e9002a034a074c0d701a7106c06940e78166131c03040b38a3e14ec2a987a50e3e44dc3d1837101ce02cc00a805901d20e5415b8f2d0eba187c1268801037903a64b687fd01d9039e05981130a7a0164140851f06e2039c2a98159029e1e8c3d281cd01d104de06c8eec816702cc09b853b0a3e154c3d2871f1d0644dc771853b0a3e154c3d18e77123226e489187f905aa263a09bc0590a960014030851f0f8e1e8c3d28e770e3e1e0405d87f902d2056c776895102ba04da0b4c061091a01843e387a31cee1fe43d5876d22d62c4a0aecf8b216d056e02c82d506fa1c0c3e340b38a7602cc06b851f0aa61e8c3d28e770e3e44dc3c080bb06be448c225849f00b20b5477687f90c2226c206bc00500b7016c344813d00c102ce29d80b30a3e154c3d187a50f5639dc38f876d226e035c891844b02b605742b1898082b70b543fc91b91361035e4888563121d034e2a591488167001403080b30f8e1e8c3d28e770e3e1fe48dc82b1031502ce030853b0a3e154c3d18e770ff20d644a440818bda156202cc53b0396034c02c899900c3001400a82d480b3034c4cc8169016601640698525016601640ad853901a6035c00291b900c20e3c0dd84490a3e020456541bb81a624da030c0b300b2034c030893282b7034c0ad893680c3056c05980d300c246e42c080d680c301844be82ab1329056e28f81130a76034c05980d702b6) (ReplayFast.packedGroup 6 0x35402a901d02e6094c1be802520f60e7413c8bd3047608bc14c82970be6000c07f801d06c63c4c0a380948323026c83d85f90c260004358856f0bde3d7442e8129043602562dc80c880ab02541ce8ebd012a3afc129837d073a440429584e10cea099c283850906c6015424082e1115101561eb83d905b60154241409589c2025412c80a3026204cc07f8fef224e0f641e880e4812b09242958025073a44040c88245012a43ec271877104ce120c24085070b62192c1b183ab119d02560c880950032002c07283e4812b3fbc83d819f0322026c124839d22024074151829d003a025410f42a3a0f6067c04d861901460854262832d1105087e27080c883233fbc83d819121f6067c7e783568323087c1ce91010321087e1ab8fef20f6067c0128249073a44040ea90c508aa0d6c10f8f0b1fae2df42ad842a84930e74880814b04923fbc344821f0bf2009c2da867d0e150a7e33e8700853737c40c6c633031909261f2804301ca006407d901d1ffa05ba012c7e7073a0ec41a3907b0536430c15180250a5a301c87682490a06067c21c814906850096151839d05360ec41a485db076642dc880907b0502044c04d80a316f6159c0988133033e138407d81ed0c3a03942038025008a08dc30c805f04b6220c671829f00fe1bec3148ba51b3a351c1688d8c85470e741d890c305360d1c85b907b01462dec0988133033e03ec023802301ca05242818c06853f35d40d48d4a853b0a5c11a81308537159c1ce85db09c205ca0bac4e702ea444a081c10302610a2e0aa8157160509362978088848b075c001869283e7048c0a641e786620bd20efc24d0c5e18c431a8e5c818f1b0c77d80c70fed05760f9812382ba02240808005024506ee1c0827b048a09da080c1012295057604481bb0d661b548ac81c50316077c151815c83bf1ff46b381de83730de40dc81e685130a9c37541e78a86079a091c10f02450a0e6ed8ced036235f2134c4831ff6082a133c4fb2031096e6bd8ceb0352354a128cd7d035235520dcc5431e9506b60dc8d78819303240d681a9036a35e20d6cce9035a3362127c00521dd09367328e610c76392a124c4fd1f61090627e8de68457205c884416789a2059a111c759013507ee3cb842883e30e3c1f7403386f214a432d8032837b151426e846e82b7056c0fd82a70379056e15182ad02b5048e36d8df68167159c71b85608127028c83d810f02460e7c73a8c57012607c434481f90c3a1884111868f0165088e3208e4683e3048c2ee8b9d01f20c2426d859b0265063631f8e4882472e7407c80fd23a606340cb830902460b3416c4123831a2e541cf8e7503f205cc5ce80f90612025483d810f01260e643108c5723a607c433b84a50d9631ac3ee809b0de6048c35282a304462a4a0f8c0270cfe0a8c4c08a7114b629dc19686aa831b1a2483d810f012618841cf8e75173a03e407e8c5723a6074c0fc80a3031a04cc30e860b03420c1c0a181f106fa31b426f8de483e31a24310854701ca14b40f88cc11cbe0a1420884de83e319f40f842298cfa1d0a0f8c2a30e9d06365ce80f901fa474c0c6827f0b86139c8938047026502ce3208e48812707e404981f1013602cc83d8ac509a208a20f8c22b0a5a41ec0f88107159908ae63584bf0166024c83d89990453424432c87cf0de6199c55240b38166315c83d8aca83e307c40598c5723a605ec83d824083e341ec56240b3812641ec0f880b303f2266c5598c31159907e62a38674816707c483d80b31fde2aca059c09303e202cc83d8fef133502ce26d907b01663fbc55340b398d60e3c83d81e30d7a1da438f8ac5016611ac37a886915960ee454d41f1812607e411481f101a6026a0f8c1f120f60e3c5528323089908a683d8ac683f307c4049907b186226620f8c09320f6265455180f303e2118c55a4167864e08a2049c5470eee024c0f180b2812741ec552907b045609245588093158e13740b38a9b063a0adc1b981f8812741ec11582491562024c3ed8e83173e07e60fc8aca8493474c5ca8c5702f62b1c120c49b159508ae83d85470cea2b120f3c5fd03cd08a633f83950cb2199c62786f90f79088e32d865914c506de6858d1b036e349210fcbed0a0a19d20d9c573205506ae0d58d411b0a06cc66f41ab835635740d48cf6835706bc0d58cd2843b3c5419440f58bea27ac2ff8a36806300042fc800300621bfc8d680f5030f24a45cc803881eb46b400085f9030d00c60018b8b03aa075c0119191000217e41ae834b04f23afc11e8030800708740ea81d3003a03fc07a800300860d0c04d8ff3178e2d940d48be2843b0d2c88142159b5633ac0d98d5283e7005c0f940a787020d8c5bf80a701aa08520f3c379215a16d463c87c9005e39f42e881e50e26079a10bc80d078a18e43208e5a82d317f40b44215868e3c92104c4650881081e1b58c3a800b00148af4089800a022204dc0050135080e00287228403001468341fb800a295a0fac005140907ce002895683c3001459741df800a2d620eec005145907360028b08839700144f041c5800a2a420dec005150106ee0028b5c831700145904169800a2b020aec0051591056e0028ab682b300144e94153800a28f20a7c00515f905360028a4882770dd428041398736150c23587db0e562e040f286770cd904de20580e9080d)))) (q (q (q (ReplayFast.packedGroup 6 0x1ab42a2910907da157c007800d0196161430381ed041607fc820400d801a0b340cd812d02c2007445d83a31d521822007c007011209342a2855f00b6103400483ed22123e0404f838502e6003c166817102c204b2007c0890a8a093435680cb027e161412b81ed192d002602d8405000f04c404487e509ce001c03b80890006040402d809f001e0ce4004818c801f01dc07f80fb0046031c006838504a6016c04f824d0d5a2dfc148800f082e145422d84df1839003e03b8253070a181c1088278800f031c067807701fe003407d82530202016c04f8089049a0e14356810502e6001c5c78023001e461428a84170bde082c0b58278820b139c04440c7819e01dc07f800d01120e1400182530202093428185450ab63bec3618133059a09cc0638261052204140a484e710da090a082c4e7033d031e1c2834f0576031a067c4e1011101de04484e100b6027c044824d070a1ab403b8013020a033c0c886c70d8617e4303855b0002105c099851504de0984328810708b9064602d8077020a033c088806f0112440420384db0d16009c38d817f854e0c42067c0cf0265041603b8089049a0e8c36990ed0d12043c013867d0e61004e00c8013022101de02d809f011209341c286ad03a6315c2a380f901fa04cc2b282cd00ee04141a781e902fe1b1c139820f02820bf40c684e7067106360e3809b083613120bfc24d070a1aec13c85b302d61924108867282d7142c20b814905e64102082c1d3011209840a1868480ef0d4412a8ea480b7016c03b84750209016e02d813082c7137c125405b80b60416099824d070a03645fd405b80b6041482c86690c0e2ebc25d82bd09bd019606a8064820b022402d8105049a3e041c2816301aa0582082c1050265058e044824d1f02016c1c28133019e036404d8561034614241f3816f0d8e004c09f827304de044413082910485016e02d813282c3084c032cf1f012d016e12680651d5e0e145fd80d500ee02241b0813104ce09a402d801d02c6059419c405b826201941c280771d5e0354126808904ce09a4363810704de09cc5fd80cf1f0217e400083610226097c087811100de05840b5805b01e61a2438d8e031c5e05fc682416185b60e8c1304077849a0e1436385f900021b0c75780890ab604cc0678bfb08e2083a032c24d070a019423a90c717f604ca032c089049a0e1409980cf01b203545fd83e70cd2198410d821f2212016c0e485670262064418586bb00ca1a2438d81611be201dc14a818c843f0ce410dc58f011101de0f6840b048e01cc135807704c107b61c2823d09be181c65941df8c82193a0ddcdcd0c82378a0ccc63f1b95065e4198dca82ff124c01587cc8173093429780b882fb05540ab8a62824f02d41e14115872a0c9c33f86670d4e1efc2758fcc8153150c1cd8e7d1cee416c36690d502f619dc0938792805f0db41c783a70ece39dc74585431cfa2f443ec87691d061c7c878879d0a522a1c7488b010b82165c32b802f0c0a10f40bf817d015219ec2f3875e81e31ccc4a040518192026a01ac071046e064411a8035031e01440998131015a166c0114051832200d40c78235046e01c4078802300a208ec01c40f1846a03c401c913b015a07b2078c035032201462a28337016500d611a8191046e01c410d822d045e103401a835b0d5a0d3406285ad07a60f5c1ed85b117a601443f68f1103363d5417e9189022a21143cf892d125e249432f8bde80a308d411b840d043600d406283db032201c411687ed046a08dc206821b006a03141e983db0b5a01c40cd801917a6446a01ac197032208dc11a840b095e00d403880f1033600647d0821f081a086c116810721a604cc7f781311e420394148828f10a6000c19c403580e203c40cd8f111f42065c0c88237046a102c257840d045e3d5408390d31fde14bc7909197023e09ec08a80350662061c3cf8f611add00d611a823708160644078807103363d540cb84af21a6041c08f8115081a3e842b48591045e3fbc04d8f1106720b0c028803481e308dc0c8821b00e208b4078859b0fd903c60c88235046e103420584af0952087c0cb819900e2086c116822f03be41ec20681070fda3fbc297804b227618640dd879f01e1077e11b819700e2086c11685f720c2085a0ccc3d50a5a10cc2158fe70331065e11b82350816087c0c884a9095e1034038821b045a077c1ea8433048a065c0cc830106650916038819b07ca3d5408a8038843f074c7d08b7283bf08d403881df048a3e840cd8019043d091601c8235046e064410d8071045a1fb411dc59b2275077e11a8133032208dc11a840b095e086c038822d0b361764044823700e23c4c0cd801901ca094c098906105220d8c1be82750db6077a10fc03901be44ea10dc235032208dc82a405189a2257201ac0510c8235a469d8d01006a3802028ce311b1e358c69b8cfb0b2a00d601a905300a107b60988ccf0071064623d8237046a102a05cc0b90071051e0c881468207040c099419181120e0a0b0c0cf059a050c0b04147802e00e2053c00d014d02de05b8362812b1f5c2c64025874a016a004c4db033d000e1ce910106fa094c75f800304ee08ec11790c700120a62001c0551d7e0cdc80e817304a60df4012839d220203640018bf50322168c051840d080e136c0f6829c80073afc19b80d90136) (ReplayFast.packedGroup 6 0x4260e580ea817b02f4156817c81a310040dd407d833e096a027cdc30296013c20c807d01a2057c0ca810901d506560e581c882bf370c02780d1029608f40d5817501d503460a580d102be08f410a415f81d608f40e581d081a301f437d8f470c5210640a5810902a604cc09880d301a203ac0e581d103e208dc03a8689050237c47db8ba51c11042637e8ef902be0fec6db8ba71b2101f602b802900fd013e6e18057005201f403f809b02be0fec0ea814b0dfa1bec78e8629026604c46db825b042a373460582370c7236646f68ba50be60a0408481c703d20a140ad818704be45640278339042236420afc14b030101f66e180570052052c0d381cb222606e40e4807d080a04c403586fd0b4e011c011871107be065413f813508be1a247ea815f1be2015416180250e3505e60ac817880cb07740e04009851a002488b400d80ca0032028c4f700a1049e320863f1ca102c606e80e301620952082c1d904d1037e2d38072818f054c0eb8eb081332cc42238952811f16ac77e405384ba07640e0820302b2054c08280a503ea099c130840500a6186406681ed039e031c0478ebf0165023e09981d9080a073c0c7812704823c0408688210132023a063c18f03b20ae40638043209609cc06f8f05231644c47804105840607d4133826103b2070420681c3037e04147e081d90f41099e052826684d307b4059426783b209740e8426180963c8212ec337045106e688980ad026100160dc8004831b06340024259a38e00120b1c1630009049e093800484af11e400240d381a60012054c0a9000909567f0800484a31d94002424f8ad60012001c0030009015602a800482eb05d4002424d98ae0012082c105000903a60748004837b06f4002407380e60012124cb7b0009091613380048483090400241f983f20012059c0b3000908ee8588004846b1a1400241398272001209bc137000901860308004845f190c002422b8eee0012114c4630009089e8698004820f041c002421f8792001210ec3e30009086e74280048427474c002420f86c20012105cb9d0009080e884800484032e6400241ff9f2a00120facfef000907ce2b4800483e33e0400241ef8cea00120f6c5450009079e2ad800483c3135400241df89c600120eec4e10009076626e800483ab136c00241cd8a5600120e5c4e70009071e2a38004838b1b4c00241c18ace00120d6c565000905a62af800482b7157400241598a5e00120a9c52d0009053e248800704b905361fb8147810204c2097c005026604c420590d3081a01bc2a284351fee085a091c0050a5a172410e40eb800a026c296810701d902de259800480d30cc436b401780d23fda002c017000902ae23d8406811b1a646f840898b9203aa01cc5f10531005e01c8331002e02248ab814e8113051c0ac40178246005c044814d06620cdc0e681e10f76072a01cc005002e022487f401585d6091a002c12f002a0db409180170072022436d808d02b6043c00282a703ea14a45d585f90c7a05a48e2824f042208f41008e20811b00541568153016e04bc00b8039038a023410180ab029d054e00a8159025e0db40918152825f005c0448039025e2cec1d481e0816f02dc091c017024600e209fc079027e06bc0d641b988b21f120b6c1d703aa008a0b3c95906f22f2c3e487571cee07041dd81670372247a0b3c1670b26257a0b3c03923a605ec5ca87ed0136253433f839502ce0c5426d895d128611440b683d91fe907064a6867f072a1b2a0dcc39b0371062e06180c11509054e00a818b0d82054a05bc39b071e077203bc0b700ed065e1bd83311cea08448c582b31f0d01ee015807b07d1064e3198dce83230cd4012418d89ce173420241898d1208a401340b7816e14520c3d00d0c160392044c08900710456268811482e305cc6b6416b9a4626620b1c19f201a0e7c049854717f903be07790b7122a0ac44de40ef821a03bc69a4145828a3cc2017c32f005d0576326813c824f1374774403382ba058c0898033057e049c0b58792824333a40908d12824f151c0e984dd224a064c0f78e4f118a0d141a8835502e20cd409381770392130c7b241278a56114485a81270a2905c60c984dd09ad05ae019848b02d500ce0ae816302262e547e88c5704c62fdc15482af14b229340198a4a82bb0ac40a3815c82c70e848928689004e19f40b1416b82260d920b1c1130f260bfc83c41619b5a33b40d78d7c82930dac0ec413f99ca369c0d88d72825f02240f9412d8ef6257a08dc53f0cfa07c2032c0651c55041626e822a820717e40c340fb86f6079a06ac129044d024e0498122819f09f404440b98172463a065c3790311031e06a84a2816b025c0098170813f094c1be839d06c501de2de851480e715a4083405b83a2068c04d401d84a233b2003c0a3000d003e0ef8196801b0b3425e4009816a04ba003c089049a016c00380092036016c003824d081a003400481ed0cc22f92006c05b000e00340e7800f0012093420685a5070a007403985850afa046c89380d5209101ce206807305a611fa039c45309bd007612690590cd208445d7860708fe19440b1400d800e003c00681c10205003e0048fef01110036044824d000e3e0402d8e0f00e61012004c05b000e1034004800d0b9a04c2006c007049a016c20680890012086c7c0809f070a)) (q (ReplayFast.packedGroup 6 0xa62008131026602b4004805307ea008431f8401026604c41fd83f50212044c6db8d991b86013c01680631aa601fc15c86fb019635ea005c6390c7e37b2004c00901a604040bf800901a61a2404985308013024c004800b02b60234098813300520ae40f480fd01f207540ac84ff003604040fc81d3030e06840a1804d00560e04053826b021e046488c8046809b02bc7f54029846a006c014833900160754004815b011a04c407e8133013604040fc810f01ce1d04174879b029e011e1168311050e37da014c0090016056c046813101fa04cc00d809b020207e42d480b1080e07ac7f28173219a1d02005c1c701650026004801b03f205cc026809b0016001c0e28339083602f46a4400b81261b5a004c04d038e074c004801900160aec051813301ca001c1c080290dae0e7c739821f1d4a31b423b8fd321ca2f4a014c00900160064051813301ca0e0400382bb009a071c0e9850b0a2201dc1cf86d68013041c014804d0dae041c0148009008e006c04d81f9000e452c07c8499105a022c2be81331fbe182c3a080210c7e096a023c107005201340fc81c703a61b5c35680b90a2a198c22e4009809a002400386d68053006c109808703410026004810703f2071c0e9801f8c321ab400f8514804300840518ce68043370400d8079004203640ee81330052015c2038071008d015e11b823d1b2e171c02b811323563d6a014c0291aed03660148d7700f203640e681530a1e04ca06cc01b03e2041c0cf4021803603ac0148d7700f204c409982b9004100a601480d1035e3692058c3fb01d2092a014c079016246ac01480d9047a102a06cc1dd003641746a640b18162034600d80ea816306c40588dc881973d1c31485c7044902c60d48dc11a9a077402b811300fe1bf478e801b02e60b0c17682e91b1e216c10685a10b3e38fc1fd8e28814301c420540998c7236e2046c1c10802042a044c793010b00c4076407b82ce2542035c1ed03aa093a02fc63d0331014e1498b6280973a2476d40458876011405840438cb600c40b9865d02aa010c5948a3903a6084c0498bc91ec20abc1548a9515a219fc04f8e0d004d010e3dd812a804b044c19881a700862bdc58d830f0e9619fc3c68263146e009c5a781e108a2084c2bb81cd0049010e0d391571fb62b6c579874b0cfe08840e68a0d004e098c109857709561294012cf8d1855006e0e5803103fe072c05091130036166c0dc8007025e039200dc1cb014206e41228131222600c401281cd003607fc003870c804b072c05081b9026205d48898031009613dc0218025095a1434172806f080a20f45fa811d03fd0096889806b014204c4029804b014201ac0128175047a00c40988113034e1734344871b046e37c402f863f1b1e01ec67e406b806208a2025c031020a012a029cbf50319012e0e58175047a179419a80a1026201ac88982b9006202cc34481c7031a06940c88bf5026a1c6c6f8829b1da619cc31f81cb034e363c6b28e3904123932018c1cb006101062c288c2806301040e083370062012a020c689006307d4018833702e900c619b80d303b202940e88011039e063c0de8053008212c40428031011238440468e32811344ec0814085832e412c39c402f810a27444728b3716b600bc51d4085811202144b9806d13a902264de877b144d0216197877b02360db451f404b82ea012a038c1dd17e9011e0ea802b00e2011c1ef81f3085a3ce40cf81c704ca04c40f48285069a021443082fc80e315cc10c824700e2067c080822c80db14a41bc85410cfa0e6c47f8ec721aa2ecc3ed87e10e3e119c39780cb03c9012e09e82fe8083102c202804b01bd00c6071804303720392008c089008200c4223806d01360044096809782b2041a044c031088e01b404d8011049a02640448943071e0cbc618846d0a4e257c4ae8b790cd2052c10d4089871e1bd2018c011011228c412680310131022603680110136056404480810ef62d22044c09b038a1dec11482fe80db00440e58013013205640f880410062111c14483251299010648f84471461004e0e281c08023004404c80130136010422389630d2e1da435e894c802300440204013808200440094041806202645a68041038e084c1cf81ef02f62d1c1bc90931fb61f2404d8791224a0a94131404192b22d345188bbf150a39ec6918aba80630ac44ac40138132072c22389630bfa0e3c2da831902960c6c7354011888e059c4b1400d801a02b4008810d012e004c03a8b6301b204a4018806d048609cc044817702de077c020408980560142036c011021a00340568b63025200c406c80750026025c1be823d066e02240b7805103aa026c00e8621062100c619890cc802300c4001839d001a094c03685c90bca031404f8f551d7e3b4c74b400d86fa0034776825304ee08cc3db8586801b0df408680130b3204cc008823f001902060f681d502d101f60ab8964809b071c0d6402b814601f4015863f19cd00ae0e580eb00fa07740158173009a08f431f8020809b00ac0988081009a101a040c1d50102085a015c13100fa0754089863f1b1e064c015808100ae3702015c02b07d21cd48e8404d826e431c026404f82260fd4027407d82be042403e817d0dae37ca03ec0d103aa072c049807c82fb04240af82010396077400380bd1aa5057e0e581dd02e5) (ReplayFast.packedGroup 6 0x39f479a826d163d002e0268001001600b405f871f00e9002e0068001001602ec0088d108017003406980730142003400081e301660134028800b13790036000805502a600e43bc81e301a60284015808b00c201fc01d80530032057400640018002007404d801f074a0e341b5832f011a11b41d38b4701521d9a00fc01f0002007404d81e30e9600dc0878029038a37dc3108aa4805303cc01440378002007404d874b003e08bc586401f8002007404d806d166201ec59d401d8002013400f80570a4e00c445a806b002201ec59d801d070a09442fc86070caa01d438f878300d2024c03b8427084a0cf457384f5081e00dc322876f05be2cd42db8b0d02a20f1c79480a70e8d01d601887db170219fc586406b809a00c458680310002007c03d8b3b00ae149c33f8b810fb61c7c3c0807715ce052c3764001807e01ac0e58001009a26f2000c00103aa028c0ee806b04da081c59a406b84ae01ac036c0c7011101ae01889d500ea05aa017c21101f500061da80c10002013459d4001876a03040a981e3005e01b4000823b016900be0f181a700d600ba060c3b503c600c405a80c1018f348c061c74b164503060f18031016a0ed4044c07515961dec7ed8ac702722b12028c05b14f5011620a80508003000404440258002011200bc025002d003600680c6817b000474040118002004205dc18b002d02e60908016806700cc00b40b5800203ba059c001033902c609d80168153000405440af800203c2056c3cf002d0176000805c8157045c00b40a781b6005a052c001023d028e00082fe814300043c940998002098a04ac00107fd024e4248016811b314c00b408b80024642043d13b002d01fe667801680fb00048ae407b8f0a005a03cc00d1ed901de7af801680eb39ec00b40739e7a005a038c001001a3112037c7ef002d01a62df801680c72efc00b406180023dea02fc00d096d016e060801680af030c00b40558002038a029c00101b901460068514809f0abc00b404d8562005a023c2a9002d00e600681ac8053000400b810d021e09c469840178002005c01c8167000200e400b8031013600a4268804d038a00ac4b24029801a07bc00080170072059c0008017009a07144b280390062026c0238029009e195408a807a809f005c02681c5007200c404d8047009e000400b804d038a00c47b08170809f000400b804d038a00e4018809b00f60c9c6d38017009a0714034404d838200a60ea8028802f000400b8952809700340254047800201f200bc001129a003400083a5002e1e4c02381e10439011e000804712b9005e01c804d002e026a023c04d008d005e0c284cb07120cbc16b90f701ee430400b82f109ea113c1a081fd0bbe17843ef82a70c6e18f45d285eb0ae1013600683a50097072c05940478072088a01fc00d044d00f60ee83b68073000406984ee805b0034115402b801a07ba014c00109dd009e052803c804707741c8402182b207da00fc031166100760ac8b828037078412c401783f643aa00ac0150586455c145861d006205cc3c74015a2ae2d3c2938015012a2ca200ac2c3008500360f68015001a02140e38a3b0e962c7a00ac1ed0c05003600081ed06c9002e0c18d0c801307143b7400786f60be2001c09d0122008a000c0030002028c00340038006002c00480a30f6e04cc05084068013005c0a3400799ce18e4676400383aa07d4069800b0012006c00180a3026200a405a805080070754005810702b2034c30c800304d100060058009003601e409881330056011c00a85a3000207540698107049207d402881590e8202d47f4804a8003005403c81310b9a003400a80790262002c00080ff007e001c0ee801b01d600ac00480b50039003631c8020800f006c075800b002a01e4098800101fe00fc01585cd004218e41414001801601e4099802b009a04240388001001601e409880150b9a00ac08980070bda00b2003c01500f204c42e680210016168c0158133051a00340038617024618e40b0400d8c26018430a40018016005403c8131008e002409980ad022200343448000801b168c00480cf001a0e74770803910dd000618d8027001600ac00a804d021201e40988009026602b40888047051a02ec00d8339047a000438d838f01c20522000c5a30bc603140ee85f90002079c0ad8515009e0d0c166801e809f178c2d1814108b6137c10287af0bda332c14c404d80f204c40048133015a044400d912717ea03ac02a8305067204fa00ac047005601e40998131015a002c026840b081a01bc5fa83050029013603c8133001601c40ea8407029a003a023c0790266002c023804d03aa01c4055404d8266102c206859b08f616b403940478056006c0758047046e04fa023c01b01d6002c03c8133026202b400480530056044c03883f5046e00b60238161005a45946ba81af1b4500ae03c800b0012006c01481d5033d00a60988133015a002403a82b9038200a4069810703ea016c0ac8bf5006a1034066804b0c3100a6004801b033d002e015800b005218fc6ec402b809a034401581b1005218fc6bd402b814600ac014404d81460344005813302620ae40c0863f0053028c09981310016372467380d1036206d46bb82b91a99002e005805f0375002e1fa80210052002a023c099004100a620083f5004200a4015c63f19d5))) (q (q (ReplayFast.packedGroup 4 0x3bf4006801f011e30e42ba91190c4628e426881d51bad0026000800b002a0dec00f81d5003a003400481c5004228e487a84d1024a395a00ac01f003a002c00a81cd0102071400e857f0c8e0a8402086230106085a014c0ad01ea06da00fc689003900568948014803b0034007802b012e075430e801d102e041a00ec00100160dec0068a3909a207540d38fa11e62019c0a28f131e22006405b8331005e02f402983f9188602ac3bf8126802b1874820837f038a05e2007c41d00020a7a006c00d00160e7c03c8213049a074c0d380150056034c0d08143001e007404f8162803b0b0c30e800b00863042007c00f002b002c006824d00560052006c00b001a034c00bc24d03b60262007c00b049a00fc1fe84010416035421d81b31e2a003a006c00b073e39d4005820b01ae0e7c1268aff001a0df41d6807b002d0036005824d0c32220c0578d148017002c30180a08017025c0268b3b00f62cc47ed803d1669000600e8001001600c406189d480030004006806300f600f4542401d801a002c0e28064801b003400580310002007400f806f00b61c9c3ea909113aa09b4268809901a6075402a8d12803f261c7ed8a92803b2a340318b56801b002c0008097010a00741368157001a02c4547401d801602143bd8b54801b150c00580850e3a) (ReplayFast.packedGroup 3 0x1c0ea80d303ea28e404a84d10171001e00780058016087c04380038006001c01581a702e5000e005833106f6001c00a81d500560274001820f034e009c79c91850576001402f8baf05ee0fac1f983f90d360044343877f0049001e000801503aa0034015800b00060024003833105f61a841a782bd042208fc1188049009e011c764829913c50056006800e80130004005800d14721344001820f00b2055c6b640038002005400f81d5003a191c006800b034e0cc400480210cd6000c00c81650576008c03e802f0c3200a2001c451039a024404e816d0006006c11c80c50089006e1f5819b00350086000801d0012)) (q (ReplayFast.packedGroup 2 0xcc0004003800a000c04d4005807e07540c4400180060004002804d009625ba002c003010a07540018031007e026a001c00303aa002c00b800303aa003a001c005034e001c00180c9007e02940434007807e002c1cf820b0026000c00280c90346021c01a805500e23b6c54c805c800b00040028003034e) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26660 : (runProg 6 (evenMask 217) (s26660,get4 s26660 0) p26660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h39 h56 h60 h63 h64 h78 h80 h84 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4020 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5228,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1864 100),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u56 Z2750 56),Z7546,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4390 u39 39) u103 103),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1148,Z5459,Z1148,Z1148⟩,⟨Z2184,Z6564,Z2184,Z2184⟩,(R u60 Z3009 60)⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨Z1362,Z5633,Z1362,Z1362⟩,⟨(R u109 Z2317 109),Z6863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨Z518,(R Z4954 u91 91),Z518,Z518⟩,⟨(R u93 Z1531 93),(R Z6026 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),(R Z5252 u91 91),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1943,Z6366,Z1943,Z1943⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7729 u64 64),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R Z4481 u39 39) u91 91) u103 103),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1204 24),Z5519,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2222,(R Z6622 u104 104),Z2222,Z2222⟩,(R u60 Z3072 60)⟩,⟨⟨(R u24 Z365 24),Z4777,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 Z1417 60),(R (R (R Z5682 u39 39) u91 91) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2335 45),(R Z7012 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3454⟩,⟨⟨(R Z562 u91 91),Z4977,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1593 93),Z6082,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4218,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1035 84),Z5292,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1976 u104 104),Z6430,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7807 u64 64) u104 104),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u14 Z261 14),Z4531,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1304 u91 91),Z5554,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2243,Z6696,Z2243,Z2243⟩,Z3206⟩,⟨⟨(R u65 Z441 65),Z4829,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),Z5736,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z7183,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3500⟩,⟨⟨Z594,Z5006,Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6154,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4336,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1096 24),(R (R Z5435 u39 39) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2150,Z6528,Z2150,Z2150⟩,⟨Z2978,(R Z7839 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z296,(R (R Z4623 u39 39) u103 103),Z296,Z296⟩,⟨Z1343,(R Z5592 u91 91),Z1343,Z1343⟩,⟨(R u100 Z2279 100),(R Z6778 u64 64),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3317⟩,⟨⟨Z488,(R (R Z4878 u39 39) u103 103),Z488,Z488⟩,⟨(R u93 Z1498 93),Z5855,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7247 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3595⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5049,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4032,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),(R Z5235 u91 91),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u100 Z1868 100),(R (R Z6330 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2770,Z7613,Z2770,Z2770⟩⟩,⟨⟨(R u84 Z173 84),Z4402,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u24 Z1158 24),Z5475,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2188,Z6578,Z2188,Z2188⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨(R Z348 u103 103),Z4736,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1369,Z5645,Z1369,Z1369⟩,⟨(R u109 Z2321 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375⟩,⟨⟨Z531,Z4959,Z531,Z531⟩,⟨(R u29 Z1554 29),Z6038,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z969 84),Z5261,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1950,Z6382,Z1950,Z1950⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7745 u104 104),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4486 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5526 u91 91),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2230,Z6632,Z2230,Z2230⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z380,Z4804,Z380,Z380⟩,⟨Z1425,(R Z5691 u91 91),Z1425,Z1425⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7069 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3460⟩,⟨⟨Z567,(R (R Z4983 u39 39) u103 103),Z567,Z567⟩,⟨Z1639,Z6092,Z1639,Z1639⟩,⟨(R u113 Z2552 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4230,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5305,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u56 Z2050 56),(R Z6446 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2927 113),(R Z7813 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4547,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1317,(R (R Z5561 u39 39) u103 103),Z1317,Z1317⟩,⟨Z2249,(R Z6710 u64 64),Z2249,Z2249⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z455,(R Z4838 u91 91),Z455,Z455⟩,⟨(R u93 Z1486 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3521⟩,⟨⟨(R Z613 u80 80),Z5023,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1734 u36 36),(R (R Z6176 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2602 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4342,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1111 24),Z5441,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2157,(R Z6538 u104 104),Z2157,Z2157⟩,⟨Z2991,(R Z7851 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z300,(R (R Z4627 u39 39) u103 103),Z300,Z300⟩,⟨Z1347,Z5601,Z1347,Z1347⟩,⟨(R Z2291 u124 124),(R (R Z6786 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3321⟩,⟨⟨Z500,Z4923,Z500,Z500⟩,⟨(R u29 Z1502 29),Z5986,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7272,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3615⟩,⟨⟨Z767,Z5211,Z767,Z767⟩,⟨(R Z1791 u39 39),Z6256,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2694 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z920 84),Z5240,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 Z1905 109),(R (R Z6340 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R Z7707 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4436,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1191,(R (R Z5483 u39 39) u103 103),Z1191,Z1191⟩,⟨Z2198,Z6596,Z2198,Z2198⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z352 u103 103),Z4740,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1381,(R Z5658 u91 91),Z1381,Z1381⟩,⟨(R u109 Z2325 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3413⟩,⟨⟨Z543,Z4966,Z543,Z543⟩,⟨(R u29 Z1564 29),Z6050,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R (R Z7406 u16 16) u80 80),Z2522,Z2522⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1018 84),(R (R Z5277 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1967,(R Z6398 u64 64),Z1967,Z1967⟩,⟨(R u56 Z2843 56),(R Z7797 u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4496 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5534 u39 39) u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2235,Z6656,Z2235,Z2235⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4814 u91 91),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1450 84),(R (R Z5717 u39 39) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2360 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3467⟩,⟨⟨Z574,(R Z4993 u91 91),Z574,Z574⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6110 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4314,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,Z5422,Z1065,Z1065⟩,⟨(R u109 Z2110 109),(R Z6502 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),Z7818,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z277,Z4595,Z277,Z277⟩,⟨Z1327,Z5570,Z1327,Z1327⟩,⟨(R u60 Z2258 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u14 Z466 14),(R Z4847 u91 91),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1490 93),Z5802,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u64 64),(R (R Z7196 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3564⟩,⟨⟨(R Z617 u80 80),(R (R Z5030 u39 39) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u100 Z1749 100),Z6194,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2612 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4370,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R Z5447 u91 91),Z1139,Z1139⟩,⟨Z2164,Z6546,Z2164,Z2164⟩,(R Z2995 u124 124)⟩,⟨⟨Z314,(R (R Z4642 u39 39) u103 103),Z314,Z314⟩,⟨Z1352,(R (R Z5617 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u45 Z2302 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3331⟩,⟨⟨(R Z507 u78 78),Z4928,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6002,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2505 49),(R Z7291 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩,⟨⟨(R Z773 u80 80),Z5216,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1847 100),Z6272,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2714 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4068,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z924 84),(R Z5247 u91 91),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1924,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1924,Z1924⟩,⟨(R Z2784 u120 120),Z7715,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u84 Z181 84),Z4452,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1196 u88 88),Z5501,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2211,(R Z6612 u104 104),Z2211,Z2211⟩,(R u60 Z3062 60)⟩,⟨⟨Z357,Z4749,Z357,Z357⟩,⟨Z1385,(R Z5675 u91 91),Z1385,Z1385⟩,⟨(R u45 Z2330 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3433⟩,⟨⟨Z556,(R (R Z4971 u39 39) u103 103),Z556,Z556⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6066,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2528 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4202,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1025 84),(R (R Z5285 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1972 u104 104),Z6416,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7801 u104 104),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z244,(R (R Z4523 u39 39) u103 103),Z244,Z244⟩,⟨Z1278,Z5540,Z1278,Z1278⟩,⟨Z2239,Z6668,Z2239,Z2239⟩,(R Z3183 u61 61)⟩,⟨⟨(R u1 Z420 1),Z4819,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5727 u39 39) u103 103),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2383 45),(R (R Z7151 u64 64) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3493⟩,⟨⟨Z585,(R Z5000 u91 91),Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6130,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4321 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5429,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),Z6512,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2958 60),Z7830,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z289,Z4614,Z289,Z289⟩,⟨Z1335,(R Z5587 u91 91),Z1335,Z1335⟩,⟨Z2272,(R (R Z6764 u16 16) u80 80),Z2272,Z2272⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u14 Z476 14),(R (R Z4868 u39 39) u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1494 93),(R (R Z5823 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7200 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3574⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5037,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u100 Z1753 100),Z6208,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2616 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4378,Z141,Z141⟩,⟨(R Z1143 u88 88),Z5455,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2178,Z6554,Z2178,Z2178⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z328,Z4656,Z328,Z328⟩,⟨Z1356,(R (R Z5625 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2313 109),(R Z6838 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3341⟩,⟨⟨(R Z511 u78 78),Z4932,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6016,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2509 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5223 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1854 100),(R (R Z6310 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,(R (R Z7486 u16 16) u80 80),Z2734,Z2734⟩,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4022,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5229,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2754,Z7562,Z2754,Z2754⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4392 u39 39) u103 103),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u24 Z1149 24),Z5462,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2185,(R Z6566 u64 64),Z2185,Z2185⟩,(R u63 Z3018 63)⟩,⟨⟨Z340,Z4702,Z340,Z340⟩,⟨Z1363,Z5636,Z1363,Z1363⟩,⟨(R u109 Z2318 109),Z6865,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3359⟩,⟨⟨Z519,Z4955,Z519,Z519⟩,⟨(R u93 Z1533 93),(R Z6028 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z7323,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4088,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),(R Z5253 u91 91),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1945,Z6368,Z1945,Z1945⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7730,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R (R Z4482 u39 39) u91 91) u103 103),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5521 u91 91),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2224,(R Z6624 u104 104),Z2224,Z2224⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z366,Z4799,Z366,Z366⟩,⟨Z1419,(R (R (R Z5685 u39 39) u91 91) u103 103),Z1419,Z1419⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7015 u64 64) u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3455⟩,⟨⟨(R Z563 u91 91),(R Z4979 u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6084,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2549 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4223 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5293,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u56 Z2044 56),Z6434,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7808 u104 104),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),Z4534,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1307,Z5557,Z1307,Z1307⟩,⟨(R u60 Z2245 60),(R Z6698 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3207⟩,⟨⟨(R u65 Z446 65),(R (R Z4830 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5738,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7187 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3505⟩,⟨⟨Z605,Z5007,Z605,Z605⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6156,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4338 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1098 24),Z5436,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2151,(R Z6532 u64 64),Z2151,Z2151⟩,⟨Z2979,Z7840,Z2979,Z2979⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4624 u39 39) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1344,(R Z5593 u91 91),Z1344,Z1344⟩,⟨Z2281,(R (R Z6779 u16 16) u80 80),Z2281,Z2281⟩,Z3318⟩,⟨⟨Z489,(R (R Z4881 u39 39) u103 103),Z489,Z489⟩,⟨(R u93 Z1499 93),Z5954,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2484 u80 80),(R Z7265 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3596⟩,⟨⟨Z724,Z5208,Z724,Z724⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z6234 u16 16) u80 80),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u100 (R u84 Z2664 84) 100),(R (R Z7474 u16 16) u80 80),(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),Z5236,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z6332 u16 16) u80 80),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2777,(R Z7632 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u100 Z174 100),Z4414,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1161,Z5476,Z1161,Z1161⟩,⟨Z2189,Z6586,Z2189,Z2189⟩,(R (R Z3049 u91 91) u124 124)⟩,⟨⟨(R Z349 u103 103),Z4737,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1370,(R Z5654 u91 91),Z1370,Z1370⟩,⟨(R u109 Z2322 109),Z6912,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨Z536,Z4960,Z536,Z536⟩,⟨(R u29 Z1555 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R Z7397 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4095,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z972 84),Z5262,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1956,Z6384,Z1956,Z1956⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7747 u64 64) u104 104),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4490 u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1215 24),(R Z5527 u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2231,Z6638,Z2231,Z2231⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4805 u39 39) u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1426 60),(R Z5693 u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2356 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3462⟩,⟨⟨Z568,Z4986,Z568,Z568⟩,⟨Z1645,Z6096,Z1645,Z1645⟩,⟨(R u113 Z2553 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5418,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R (R Z2052 u36 36) u39 39),(R Z6448 u64 64),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u113 Z2928 113),(R (R Z7814 u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4590 u39 39) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1321,(R (R Z5564 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u60 Z2252 60),(R (R Z6716 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z459,(R Z4840 u91 91),Z459,Z459⟩,⟨(R u93 Z1487 93),(R (R Z5791 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R Z7193 u16 16) u80 80),Z2435,Z2435⟩,Z3547⟩,⟨⟨(R Z614 u80 80),Z5024,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1735 u36 36),Z6178,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2603 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4350,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,(R Z5443 u91 91),Z1127,Z1127⟩,⟨Z2158,(R Z6540 u104 104),Z2158,Z2158⟩,Z2992⟩,⟨⟨Z302,(R (R Z4628 u39 39) u103 103),Z302,Z302⟩,⟨Z1348,Z5602,Z1348,Z1348⟩,⟨(R u45 Z2297 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3323⟩,⟨⟨Z501,Z4924,Z501,Z501⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5990,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2490 49),Z7274,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨Z768,Z5213,Z768,Z768⟩,⟨(R u100 Z1799 100),Z6258,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2705 u61 61),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),Z5241,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u109 Z1906 109),(R (R Z6342 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),(R Z7709 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z178,Z4442,Z178,Z178⟩,⟨Z1193,(R (R Z5486 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2199,(R Z6602 u104 104),Z2199,Z2199⟩,(R u60 Z3056 60)⟩,⟨⟨Z353,Z4742,Z353,Z353⟩,⟨Z1382,(R Z5661 u91 91),Z1382,Z1382⟩,⟨(R u109 Z2326 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3417⟩,⟨⟨Z545,(R Z4967 u91 91),Z545,Z545⟩,⟨(R u29 Z1565 29),Z6058,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4194,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1019 84),Z5279,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1968,Z6406,Z1968,Z1968⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7798 u104 104),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4506 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5535,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2236,Z6658,Z2236,Z2236⟩,Z3158⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4815,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1451,Z5720,Z1451,Z1451⟩,⟨(R u109 Z2361 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3488⟩,⟨⟨Z579,(R (R (R Z4994 u39 39) u91 91) u103 103),Z579,Z579⟩,⟨(R (R Z1657 u80 80) u88 88),Z6114,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4316,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2115 109),(R Z6504 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,Z7820,Z2942,Z2942⟩⟩,⟨⟨Z283,Z4596,Z283,Z283⟩,⟨Z1328,Z5572,Z1328,Z1328⟩,⟨(R u60 Z2261 60),Z6759,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3306⟩,⟨⟨(R u14 Z470 14),(R (R Z4851 u39 39) u103 103),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u93 Z1491 93),Z5809,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7197 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5031 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u100 Z1750 100),Z6196,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2613 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4372,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R Z5448 u91 91),Z1140,Z1140⟩,⟨Z2171,Z6548,Z2171,Z2171⟩,(R Z2996 u124 124)⟩,⟨⟨Z317,(R (R Z4643 u39 39) u103 103),Z317,Z317⟩,⟨Z1353,Z5618,Z1353,Z1353⟩,⟨(R u45 Z2303 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3333⟩,⟨⟨(R Z508 u78 78),(R (R Z4929 u39 39) u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1507 29),Z6006,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨(R Z774 u80 80),Z5217,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1848 100),(R (R Z6294 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2719 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4002 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4070,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z5249 u91 91),Z926,Z926⟩,⟨Z1936,Z6350,Z1936,Z1936⟩,⟨Z2785,Z7716,Z2785,Z2785⟩⟩,⟨⟨(R u100 Z182 100),Z4462,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1197 u88 88),(R (R Z5513 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2212,(R Z6614 u104 104),Z2212,Z2212⟩,(R u60 Z3066 60)⟩,⟨⟨(R u24 Z359 24),Z4770,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1413,(R Z5678 u91 91),Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z6987,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3434⟩,⟨⟨(R Z559 u91 91),Z4972,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6070 u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2529 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4206 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1029 84),(R (R Z5286 u39 39) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1973 u104 104),(R Z6418 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2852 56),(R Z7803 u104 104),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z247,(R (R Z4524 u39 39) u103 103),Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,Z6674,Z2240,Z2240⟩,Z3195⟩,⟨⟨(R Z429 u13 13),Z4824,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1468 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7152,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3495⟩,⟨⟨(R Z588 u16 16),Z5003,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6134,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4322 u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R Z5431 u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),Z6518,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2959 60),Z7833,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z292,Z4615,Z292,Z292⟩,⟨Z1336,(R Z5589 u91 91),Z1336,Z1336⟩,⟨(R u100 Z2273 100),Z6766,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u14 Z477 14),Z4874,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1495 93),(R (R Z5826 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2467,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2467,Z2467⟩,Z3575⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5040,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u100 Z1754 100),Z6212,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2617 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3882⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4379,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1144 u88 88),(R (R Z5456 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2180,Z6558,Z2180,Z2180⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z329,Z4666,Z329,Z329⟩,⟨Z1357,(R (R Z5626 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R Z6856 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨Z512,Z4935,Z512,Z512⟩,⟨(R u93 Z1527 93),Z6018,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5224,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1858 100),(R (R Z6312 u16 16) u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 Z2736 56),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4024,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5230,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z6326 u16 16) u80 80),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2768,(R Z7565 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4394,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u24 Z1154 24),(R (R Z5473 u39 39) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2186,(R Z6570 u104 104),Z2186,Z2186⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z343,Z4704,Z343,Z343⟩,⟨Z1365,Z5638,Z1365,Z1365⟩,⟨(R u109 Z2319 109),Z6879,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3372⟩,⟨⟨Z522,Z4957,Z522,Z522⟩,⟨(R u93 Z1535 93),Z6030,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z7348,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R (R Z4091 u39 39) u103 103),Z35,Z35⟩,⟨(R Z960 u20 20),(R Z5256 u91 91),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1947,Z6374,Z1947,Z1947⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7732 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R (R (R Z4483 u39 39) u91 91) u103 103),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u24 Z1209 24),(R (R (R Z5524 u39 39) u91 91) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2225,(R (R Z6626 u64 64) u104 104),Z2225,Z2225⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u24 Z369 24),Z4800,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u60 Z1420 60),(R Z5687 u91 91),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2337 45),Z7017,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3456⟩,⟨⟨(R Z564 u91 91),Z4980,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1606,Z6086,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4224 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5296,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2045,Z6438,Z2045,Z2045⟩,⟨(R Z2916 u61 61),(R (R Z7811 u64 64) u104 104),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z263,Z4536,Z263,Z263⟩,⟨Z1310,(R (R Z5559 u39 39) u103 103),Z1310,Z1310⟩,⟨Z2246,Z6704,Z2246,Z2246⟩,Z3208⟩,⟨⟨(R u65 Z447 65),Z4831,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z5741,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3506⟩,⟨⟨Z611,Z5010,Z611,Z611⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6172,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4339 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1107 24),Z5437,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2152,Z6534,Z2152,Z2152⟩,⟨Z2989,(R Z7845 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4625 u39 39) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1345,(R Z5596 u91 91),Z1345,Z1345⟩,⟨(R u100 Z2283 100),(R (R Z6782 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3319⟩,⟨⟨Z495,Z4887,Z495,Z495⟩,⟨Z1500,(R (R Z5970 u16 16) u80 80),Z1500,Z1500⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7270 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3613⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5209,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6242,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u100 (R u84 Z2670 84) 100),(R (R Z7475 u16 16) u80 80),(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z5238,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z6334 u16 16) u80 80),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2778,(R Z7705 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u84 Z175 84),(R Z4422 u91 91),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1167,(R (R Z5481 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2191,Z6590,Z2191,Z2191⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨(R Z350 u103 103),Z4738,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1376,(R (R (R Z5655 u39 39) u91 91) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2323 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3385⟩,⟨⟨Z539,Z4961,Z539,Z539⟩,⟨(R u29 Z1556 29),Z6046,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z988 u91 91),Z5263,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1957,Z6386,Z1957,Z1957⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7762 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4492 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5530 u91 91),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2232,Z6648,Z2232,Z2232⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4806,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 Z1429 60),(R Z5696 u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2357 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3463⟩,⟨⟨Z569,Z4989,Z569,Z569⟩,⟨(R (R Z1653 u80 80) u88 88),Z6102,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R Z5419 u91 91),Z1042,Z1042⟩,⟨(R u45 Z2084 45),Z6494,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R Z7815 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z270,(R (R Z4591 u39 39) u103 103),Z270,Z270⟩,⟨Z1322,Z5566,Z1322,Z1322⟩,⟨(R u60 Z2254 60),Z6729,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u14 Z460 14),(R (R (R Z4841 u39 39) u91 91) u103 103),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1488 93),(R (R Z5794 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2440,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2440,Z2440⟩,Z3555⟩,⟨⟨Z615,Z5027,Z615,Z615⟩,⟨(R Z1736 u36 36),Z6182,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2604 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4362,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z5445 u91 91),Z1128,Z1128⟩,⟨Z2159,Z6542,Z2159,Z2159⟩,(R Z2993 u124 124)⟩,⟨⟨Z305,(R (R Z4631 u39 39) u103 103),Z305,Z305⟩,⟨Z1349,Z5603,Z1349,Z1349⟩,⟨(R u45 Z2298 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3325⟩,⟨⟨Z505,(R Z4925 u91 91),Z505,Z505⟩,⟨(R u29 Z1504 29),Z5996,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),Z7275,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3619⟩,⟨⟨(R Z771 u80 80),(R (R Z5214 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1800 100),(R Z6262 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2708 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z922 84),Z5242,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1917 109),(R (R Z6344 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2782 u120 120),(R (R Z7711 u64 64) u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u84 Z179 84),Z4449,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1194,Z5492,Z1194,Z1194⟩,⟨Z2209,(R Z6606 u104 104),Z2209,Z2209⟩,(R u60 Z3060 60)⟩,⟨⟨Z354,(R (R Z4743 u39 39) u103 103),Z354,Z354⟩,⟨Z1383,(R (R (R Z5672 u39 39) u91 91) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2328 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3424⟩,⟨⟨Z547,Z4968,Z547,Z547⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6062,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2526 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4198,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1023 84),Z5280,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1969,Z6410,Z1969,Z1969⟩,⟨(R u56 Z2846 56),(R Z7799 u104 104),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4521 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5536,Z1254,Z1254⟩,⟨Z2237,Z6664,Z2237,Z2237⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z406,Z4817,Z406,Z406⟩,⟨(R u84 Z1453 84),(R (R Z5725 u39 39) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2363 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3489⟩,⟨⟨Z580,(R Z4996 u91 91),Z580,Z580⟩,⟨(R (R Z1658 u80 80) u88 88),Z6118,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4317,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5424,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2116 109),Z6506,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z7821,Z2946,Z2946⟩⟩,⟨⟨Z285,Z4602,Z285,Z285⟩,⟨Z1329,Z5575,Z1329,Z1329⟩,⟨Z2269,Z6760,Z2269,Z2269⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u14 Z471 14),Z4852,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1492 93),(R (R Z5817 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7198 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3569⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5034 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u100 Z1751 100),Z6198,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4374 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R Z5449 u91 91),Z1141,Z1141⟩,⟨Z2176,Z6550,Z2176,Z2176⟩,(R Z2998 u124 124)⟩,⟨⟨Z321,(R (R Z4644 u39 39) u103 103),Z321,Z321⟩,⟨Z1354,Z5619,Z1354,Z1354⟩,⟨(R u45 Z2306 45),Z6809,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3337⟩,⟨⟨Z509,Z4930,Z509,Z509⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6008,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2507 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩,⟨⟨Z776,Z5220,Z776,Z776⟩,⟨(R u100 Z1852 100),(R (R Z6298 u16 16) u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2726 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4074 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R (R (R Z5250 u39 39) u91 91) u103 103),Z934,Z934⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,⟨(R Z2786 u120 120),Z7720,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4470 u91 91),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1198 u88 88),Z5515,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2214,(R Z6616 u104 104),Z2214,Z2214⟩,(R u60 Z3067 60)⟩,⟨⟨Z360,Z4775,Z360,Z360⟩,⟨Z1414,(R (R (R Z5680 u39 39) u91 91) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2332 45),(R Z7009 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3451⟩,⟨⟨Z560,Z4973,Z560,Z560⟩,⟨(R u93 Z1581 93),Z6074,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4210,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1030 84),(R (R Z5287 u39 39) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1974 u104 104),Z6422,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7804 u104 104),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u14 Z255 14),Z4526,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1287 93),Z5552,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,Z3198⟩,⟨⟨(R u65 Z434 65),(R Z4826 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),Z5732,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R Z7172 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3496⟩,⟨⟨(R Z591 u16 16),(R (R Z5004 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6138 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4326,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,Z5432,Z1091,Z1091⟩,⟨Z2133,Z6520,Z2133,Z2133⟩,⟨(R u60 Z2962 60),(R Z7836 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z294 u78 78),Z4616,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1337,(R (R (R Z5590 u39 39) u91 91) u103 103),Z1337,Z1337⟩,⟨Z2275,Z6770,Z2275,Z2275⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u14 Z478 14),(R (R Z4876 u39 39) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1496 93),(R (R Z5830 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2473,Z7243,Z2473,Z2473⟩,Z3589⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5042,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1756,Z6218,Z1756,Z1756⟩,⟨Z2628,(R (R Z7471 u16 16) u80 80),Z2628,Z2628⟩,Z3883⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4386,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1145 u88 88),Z5457,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2182,Z6560,Z2182,Z2182⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z331,Z4667,Z331,Z331⟩,⟨Z1358,(R (R Z5627 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2315 109),(R Z6861 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩,⟨⟨Z513,Z4952,Z513,Z513⟩,⟨(R u93 Z1528 93),Z6020,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5226,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1859 100),(R (R Z6314 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u56 Z2748 56),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z5233,Z883,Z883⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6328 u16 16) u80 80),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2769,(R (R Z7611 u64 64) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z172,Z4401,Z172,Z172⟩,⟨(R u24 Z1155 24),Z5474,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2187,(R Z6572 u104 104),Z2187,Z2187⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨Z347,Z4734,Z347,Z347⟩,⟨Z1368,Z5641,Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R Z6883 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3373⟩,⟨⟨Z524,(R (R Z4958 u39 39) u103 103),Z524,Z524⟩,⟨Z1553,Z6034,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R Z7352 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4092 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z968 84),(R (R Z5260 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1948,Z6378,Z1948,Z1948⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7744 u104 104),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z194,(R (R (R Z4484 u39 39) u91 91) u103 103),Z194,Z194⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5525 u91 91),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2229,(R (R Z6628 u64 64) u104 104),Z2229,Z2229⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u24 Z372 24),Z4802,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u60 Z1423 60),(R Z5688 u91 91),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7030 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3458⟩,⟨⟨Z565,Z4982,Z565,Z565⟩,⟨(R (R Z1629 u16 16) u64 64),Z6090,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4226,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5301,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u56 Z2046 56),Z6444,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2921 113),(R Z7812 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4546,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1311,(R (R Z5560 u39 39) u103 103),Z1311,Z1311⟩,⟨(R u60 Z2248 60),(R Z6708 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3209⟩,⟨⟨(R u65 Z452 65),Z4836,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3517⟩,⟨⟨(R Z612 u80 80),(R (R Z5021 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1729,(R (R Z6174 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u49 Z2591 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4340 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1108 24),Z5438,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2156,Z6536,Z2156,Z2156⟩,⟨Z2990,(R Z7847 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4626 u39 39) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1346,(R (R Z5600 u39 39) u103 103),Z1346,Z1346⟩,⟨(R u100 Z2286 100),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3320⟩,⟨⟨Z499,Z4922,Z499,Z499⟩,⟨(R u29 Z1501 29),Z5980,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7271 u64 64) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3614⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5210 u91 91),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1789 u36 36),Z6254,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2682 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4061,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R Z5239 u39 39) u103 103),Z908,Z908⟩,⟨(R u45 Z1879 45),(R (R Z6336 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2779,(R Z7706 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u100 Z176 100),Z4426,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1186,(R (R Z5482 u39 39) u103 103),Z1186,Z1186⟩,⟨Z2197,Z6594,Z2197,Z2197⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z351 u103 103),(R Z4739 u91 91),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1380,(R Z5657 u91 91),Z1380,Z1380⟩,⟨(R u109 Z2324 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3408⟩,⟨⟨Z542,Z4964,Z542,Z542⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6048,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2521 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4104,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),Z5266,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,Z6390,Z1960,Z1960⟩,⟨(R u56 Z2841 56),Z7792,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4494 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5533,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2233,Z6654,Z2233,Z2233⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4811,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1432 60),(R Z5700 u91 91),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2358 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3465⟩,⟨⟨Z573,(R Z4991 u91 91),Z573,Z573⟩,⟨(R Z1655 u80 80),Z6106,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3774⟩⟩,⟨⟨⟨Z88,Z4313,Z88,Z88⟩,⟨(R u29 Z1044 29),Z5420,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2095 45),Z6498,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2934 113),(R (R Z7816 u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z276,(R (R Z4592 u39 39) u103 103),Z276,Z276⟩,⟨Z1323,Z5567,Z1323,Z1323⟩,⟨Z2255,(R (R Z6733 u16 16) u80 80),Z2255,Z2255⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u14 Z465 14),(R Z4842 u91 91),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1489 93),Z5800,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2446,(R (R Z7195 u16 16) u80 80),Z2446,Z2446⟩,Z3563⟩,⟨⟨(R Z616 u80 80),(R (R Z5029 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1737,Z6190,Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4364,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R (R (R Z5446 u39 39) u91 91) u103 103),Z1131,Z1131⟩,⟨Z2161,Z6544,Z2161,Z2161⟩,(R Z2994 u124 124)⟩,⟨⟨Z308,(R (R Z4632 u39 39) u103 103),Z308,Z308⟩,⟨Z1350,Z5606,Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3328⟩,⟨⟨(R Z506 u78 78),Z4926,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1505 29),(R Z5998 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),Z7284,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3620⟩,⟨⟨(R Z772 u80 80),Z5215,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1817 u103 103),Z6270,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z923 84),Z5245,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1920 u103 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),Z7712,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u100 Z180 100),Z4450,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1195 u88 88),Z5497,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2210,(R Z6610 u104 104),Z2210,Z2210⟩,(R u60 Z3061 60)⟩,⟨⟨(R u24 Z356 24),Z4744,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1384,(R Z5674 u91 91),Z1384,Z1384⟩,⟨Z2329,(R (R Z6944 u16 16) u80 80),Z2329,Z2329⟩,Z3427⟩,⟨⟨Z551,Z4970,Z551,Z551⟩,⟨(R u29 Z1567 29),Z6064,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4200,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1024 84),Z5283,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1971 u104 104),Z6414,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7800 u104 104),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4522 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),Z5537,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,Z6666,Z2238,Z2238⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R Z4818 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1456 84),(R (R Z5726 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2382,(R Z7145 u104 104),Z2382,Z2382⟩,Z3491⟩,⟨⟨Z581,(R Z4997 u91 91),Z581,Z581⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6126,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R (R Z7448 u16 16) u80 80),Z2575,Z2575⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4318,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5426,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),Z6508,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2947 60),(R Z7829 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z286,Z4604,Z286,Z286⟩,⟨Z1330,Z5579,Z1330,Z1330⟩,⟨(R u100 Z2270 100),(R Z6763 u64 64),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u14 Z472 14),Z4854,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1493 93),(R (R Z5821 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7199 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5036,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u100 Z1752 100),(R Z6202 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2615 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3880⟩⟩,⟨⟨⟨Z139,(R Z4376 u91 91),Z139,Z139⟩,⟨(R Z1142 u88 88),(R Z5452 u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2177,Z6552,Z2177,Z2177⟩,Z2999⟩,⟨⟨(R Z323 u39 39),Z4651,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1355,Z5623,Z1355,Z1355⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6834,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3339⟩,⟨⟨(R Z510 u78 78),Z4931,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1509 29),Z6014,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5222,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1853 100),(R (R Z6300 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2731,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2731,Z2731⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,(R Z5251 u91 91),Z936,Z936⟩,⟨Z1940,Z6362,Z1940,Z1940⟩,⟨Z2787,Z7721,Z2787,Z2787⟩⟩,⟨⟨(R u84 Z184 84),(R Z4478 u91 91),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1199 u88 88),Z5516,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2219,(R Z6620 u104 104),Z2219,Z2219⟩,(R u60 Z3068 60)⟩,⟨⟨(R u24 Z363 24),(R (R Z4776 u39 39) u103 103),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1416,(R (R (R Z5681 u39 39) u91 91) u103 103),Z1416,Z1416⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7011 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3452⟩,⟨⟨(R Z561 u91 91),Z4974,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1582 93),Z6078,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4211,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1031 84),(R (R Z5290 u39 39) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1975,Z6426,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7805 u104 104),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u14 Z256 14),Z4527,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1299 93),Z5553,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,Z6690,Z2242,Z2242⟩,Z3201⟩,⟨⟨(R u65 Z440 65),Z4827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),Z5733,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7173 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3498⟩,⟨⟨Z593,Z5005,Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4334,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5434,Z1095,Z1095⟩,⟨Z2136,Z6524,Z2136,Z2136⟩,⟨Z2965,Z7838,Z2965,Z2965⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4622 u39 39) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,(R Z5591 u91 91),Z1341,Z1341⟩,⟨(R u100 Z2277 100),Z6774,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z483,(R (R Z4877 u39 39) u103 103),Z483,Z483⟩,⟨(R u93 Z1497 93),Z5838,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2482 u104 104),Z7245,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3591⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5045,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1763,Z6224,Z1763,Z1763⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7472 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4388,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1147 u88 88),Z5458,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2183,Z6562,Z2183,Z2183⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z332,Z4676,Z332,Z332⟩,⟨Z1359,(R (R Z5630 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2316 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3353⟩,⟨⟨Z517,Z4953,Z517,Z517⟩,⟨(R u93 Z1530 93),Z6024,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5227 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1860 100),(R (R Z6316 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2749 56),Z7520,(R u56 Z2749 56),(R u56 Z2749 56)⟩,(R (R Z4019 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26660 ok26660)
