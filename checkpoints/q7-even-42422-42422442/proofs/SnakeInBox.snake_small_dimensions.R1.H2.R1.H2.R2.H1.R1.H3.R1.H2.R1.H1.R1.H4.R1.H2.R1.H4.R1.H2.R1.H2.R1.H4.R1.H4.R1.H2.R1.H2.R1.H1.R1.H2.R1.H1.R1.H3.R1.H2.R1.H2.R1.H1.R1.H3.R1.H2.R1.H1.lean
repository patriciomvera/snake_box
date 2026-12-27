import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 78074720927756) (lf 57349)) (node (lf 1035923583015338118) (lf 123158389325902) (lf 1153022670682914852) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 109956934729772) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 891797948303196180) (lf 1876069) (lf 1876069))) (node (node (lf 2751537157) (lf 3162479) (lf 17181032462) (lf 2751537157)) (node (lf 1071961176664260774) (lf 9297969740255699828752) (lf 9002902921859335503928) (lf 1071961176664260774)) (node (lf 13758980235) (lf 900818886755680308) (lf 13758980235) (lf 13758980235)) (node (lf 16980484331) (lf 1130522264732368932) (lf 16980484331) (lf 16980484331))) (node (node (lf 1187857) (lf 86867190505502) (lf 9003083046053221351444) (lf 1187857)) (node (lf 30239992635415) (lf 810734799580200990) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 109956934778952) (lf 119311307530437) (lf 119311307530437)) (node (lf 974903) (lf 1098979474550980664) (lf 974903) (lf 974903))) (node (node (lf 3825393673) (lf 98966985949236) (lf 107764488110136) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 1135006070465789992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1130494775330652172) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 6051198663690790535176) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3293511) (lf 135249326424076) (lf 1335435)) (node (lf 31338833158153) (lf 1135030264486920288) (lf 1044926379994775590) (lf 31338833158153)) (node (lf 98530627489893313900199942) (lf 7084360467899201519662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 828747553654112278) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 3391869) (lf 140747018207246) (lf 5033287691)) (node (lf 11215841098488869093392) (lf 900799096083251216) (lf 8560262135479863541828) (lf 11215841098488869093392)) (node (lf 1062970472097464516) (lf 1008905279020646452) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 1130504672680280102) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731948680) (lf 10939449384) (lf 738672805482364950) (lf 9731948680)) (node (lf 9076653869361651925158) (lf 864777995645616158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 1135023662652096590) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986683961) (lf 1130538759554515012) (lf 7986683961) (lf 7986683961))) (node (node (lf 156136825651220) (lf 900825483422752832) (lf 118760544075846) (lf 156136825651220)) (node (lf 4362592311) (lf 109956934729768) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 1130534357749841932) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 129751499767816) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 140746883989516) (lf 9463472261)) (node (lf 59926672416811) (lf 819734300642836496) (lf 1044936275599491120) (lf 59926672416811)) (node (lf 4899528713) (lf 8265006131814288850990) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 1269808) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 89619861667856) (lf 90169885884436) (lf 112709673787531)) (node (lf 64325255864341) (lf 86864371712030) (lf 8781713147352444665944) (lf 64325255864341)) (node (lf 5302231057) (lf 1135007169977630774) (lf 5302231057) (lf 5302231057)) (node (lf 16577896691) (lf 1130538757541249062) (lf 16577896691) (lf 16577896691))) (node (node (lf 434197) (lf 5771722787) (lf 91270471270436) (lf 434197)) (node (lf 4362543145) (lf 1008893184392675358) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 738675560167014408) (lf 6510288981) (lf 6510288981)) (node (lf 1711436585126035516) (lf 1130531064315183192) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 303139) (lf 918844280247222307) (lf 135255500439656) (lf 303139)) (node (lf 1581121) (lf 1135030259721961512) (lf 1581121) (lf 1581121)) (node (lf 15034212510) (lf 85221681004558) (lf 15034212510) (lf 15034212510)) (node (lf 3309861) (lf 7305658325498614562824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 675618012652552206) (lf 2617368583)) (node (lf 61026184060967) (lf 954842291477250064) (lf 1062977062656868400) (lf 61026184060967)) (node (lf 128107668906183) (lf 8265096203806836424750) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 16846323828) (lf 15638241481) (lf 15638241481))) (node (node (lf 43433863667727) (lf 1135014318145765392) (lf 7231871355800711905300) (lf 43433863667727)) (node (lf 134702591025301) (lf 86866653446174) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 9298077853035035983936) (lf 16309199059) (lf 16309199059)) (node (lf 112434676543674628493180980) (lf 138004682096688) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2080563207) (lf 918841538044854318) (lf 127554489745446) (lf 2080563207)) (node (lf 1414164371881738282) (lf 138546786959400) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778323) (lf 1071941932593037320) (lf 778323) (lf 778323)) (node (lf 141304224555201) (lf 1130537662861443182) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125355399856260) (lf 954875284275494988) (lf 8781397866791225835556) (lf 125355399856260)) (node (lf 565315) (lf 864791188308672556) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1130537656418992142) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 1153022668803866632) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3440961) (lf 9076464693983683182604) (lf 548871)) (node (lf 31338833174565) (lf 116554004594723) (lf 7969885242734605287460) (lf 31338833174565)) (node (lf 125908377247941) (lf 954875276826345516) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1071941933398343700) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 8560027918612425900046) (lf 79791760605864921497911300)) (node (lf 8781505959233624260750) (lf 819734302790434832) (lf 9002983986652628320312) (lf 8781505959233624260750)) (node (lf 59928551710733) (lf 9298059832039456702516) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 1130533259848810532) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973577) (lf 10939105320) (lf 91269531746326) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 9297969747952281223198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 1135017065582346312) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 891820488761327684) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972860937) (lf 1008913530995081268) (lf 129754720993336) (lf 5972860937)) (node (lf 532541) (lf 100061329932328) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 1130504670935449612) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 1153002877594271752) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7305649320498383061004) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 6641539514444890226704) (lf 8560118003799113007142) (lf 57728186064937)) (node (lf 126457260597442) (lf 810743596210094126) (lf 126457260597442) (lf 126457260597442)) (node (lf 15369543845) (lf 1130512368188047382) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3506557) (lf 7969885230639977381902) (lf 11476787339)) (node (lf 3691421747) (lf 7822338300747308433424) (lf 8560262136579375169606) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 7822284278442500816950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936169) (lf 1130512369261789222) (lf 17248936169) (lf 17248936169))) (node (node (lf 3422740499) (lf 138551552344104) (lf 8781388851895389683734) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 900806792127774750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 1008922871206690900) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7047159865) (lf 1130522267014070342) (lf 7047159865) (lf 7047159865))) (node (node (lf 1288063580368977934) (lf 105558351282211) (lf 134153707094086) (lf 1288063580368977934)) (node (lf 4228309039) (lf 954875276826345512) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1130538755796418572) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 738665108900970504) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 7969876222341210996748) (lf 10000375941)) (node (lf 59926672416805) (lf 79170072018960) (lf 1107986671322202160) (lf 59926672416805)) (node (lf 7047028805) (lf 7822320302841473335342) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 13154607172) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 864780748316999696) (lf 107762072190996) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 900806791724859422) (lf 9003074085033454960744) (lf 93091568025198314593337364)) (node (lf 5167980561) (lf 1135007169977696310) (lf 5167980561) (lf 5167980561)) (node (lf 9224480056519836713138) (lf 138001057775664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3556941829) (lf 123156241842220) (lf 108862657576996) (lf 3556941829)) (node (lf 106115288719541) (lf 9298113863140357341214) (lf 106115288719541) (lf 106115288719541)) (node (lf 729173) (lf 85221278351368) (lf 729173) (lf 729173)) (node (lf 9445872513900345131228) (lf 1130538760896692312) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351843) (lf 109962102161480) (lf 17181802604) (lf 1351843)) (node (lf 1441187619047702576) (lf 95662746484780) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345474265) (lf 882790748645785614) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227943) (lf 8781397851398063046664) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 9076473702282449567758) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 7084333429808762830864) (lf 140753326932016) (lf 91276186993368266130636814)) (node (lf 119310502109321) (lf 7527091336166825705524) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 2097403) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387275) (lf 783715955963707422) (lf 1044916484390125588) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 1134993975837818910) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 1135012667535769664) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 17181138992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838921751) (lf 95663283355683) (lf 135251071254566) (lf 5838921751)) (node (lf 1548443) (lf 918829986595848232) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1107970729612066824) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 1130538762775740532) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 1008918473160097859) (lf 828752495148138532) (lf 30239724216359)) (node (lf 1614019) (lf 1008906378532012076) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 698140415546802196) (lf 1876131) (lf 1876131)) (node (lf 3309875) (lf 8707745983091911983112) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 91268860657676) (lf 1204357)) (node (lf 26940786663433) (lf 1135023662652096579) (lf 8781623046772594769956) (lf 26940786663433)) (node (lf 7822338331541218279556) (lf 116553870327852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 10403102742) (lf 7852564549) (lf 7852564549))) (node (node (lf 900799099506311300) (lf 3252619) (lf 828740400520232974) (lf 900799099506311300)) (node (lf 35737416622121) (lf 864770298527350800) (lf 9076843020541638803512) (lf 35737416622121)) (node (lf 59928551661581) (lf 9298077846437966217268) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1130537657895387172) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 100066497314856) (lf 108861718052886) (lf 3288473613)) (node (lf 101717107957911) (lf 7822239229252087496734) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 1008918473160114252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577872054) (lf 1130531062973005892) (lf 16577872054) (lf 16577872054))) (node (node (lf 10330573028832359645192) (lf 100066497577014) (lf 108864805060676) (lf 10330573028832359645192)) (node (lf 8389107765) (lf 105558351282216) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 1130512367516958732) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 90169080578056) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 747674507178983436) (lf 2483101701)) (node (lf 3154485291) (lf 711647911196475408) (lf 1153030367398641702) (lf 3154485291)) (node (lf 126457193447558) (lf 819750795464851502) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986815079) (lf 1130534358420930582) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3408255) (lf 1153040261392826382) (lf 1155085)) (node (lf 12148170899) (lf 79170609201168) (lf 1153040265150922822) (lf 12148170899)) (node (lf 7449731143) (lf 900819986267308086) (lf 7449731143) (lf 7449731143)) (node (lf 17181819116) (lf 1130531060959739942) (lf 17181819116) (lf 17181819116))) (node (node (lf 12013723795) (lf 105564055535660) (lf 1107967979624464406) (lf 12013723795)) (node (lf 4362543159) (lf 9298059819944828796958) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038389123694614) (lf 698134917183275016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 1130533262130511942) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777367054) (lf 954870336271843392) (lf 129756868477016) (lf 10551960982613777367054)) (node (lf 516143) (lf 5772001320) (lf 516143) (lf 516143)) (node (lf 6510338079) (lf 698140415144149006) (lf 6510338079) (lf 6510338079)) (node (lf 3359007) (lf 8560027915313891016712) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 8707836057283482812428) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 1134986279256391696) (lf 1062957271447273520) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 918829987267182638) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 14496784472) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 107212048023568) (lf 130851816718356) (lf 1171471)) (node (lf 134702591025331) (lf 1008893184392364062) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644405983100600336) (lf 7822320312737077985344) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 68727329415221) (lf 138001997414448) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 98966046916740) (lf 138551552344108) (lf 130852890460196) (lf 98966046916740)) (node (lf 12886417590) (lf 98959536521256) (lf 12886417590) (lf 12886417590)) (node (lf 123709622493385) (lf 882790748243132424) (lf 123709622493385) (lf 123709622493385)) (node (lf 9335178535360133824700) (lf 1099005862830047336) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 109956934729795) (lf 17181868148) (lf 1351717)) (node (lf 141300197728441) (lf 864790088797028396) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589668572) (lf 972862741193359374) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375405) (lf 882780298319101960) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 101164599672846) (lf 13355786375)) (node (lf 96218744414351) (lf 9297942718657935556624) (lf 7305793459875714990136) (lf 96218744414351)) (node (lf 972888033719779464) (lf 7379562419573154644020) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9224444023324234301610) (lf 137999715532836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 900806791725080606) (lf 9002839851673342902292) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 783713201815928862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 1008911876090413120) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 891813891691561016) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 819742003734659206) (lf 1135002774548742190) (lf 13288128560) (lf 819742003734659206)) (node (lf 1564827) (lf 1008901980485435432) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 698139315498287116) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 76974940848136) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120685952419553314) (lf 1135019269370642508) (lf 1044925280483147812) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 105558351282220) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1130493676355878932) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 1153030365385375752) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 108861046964236) (lf 1204359)) (node (lf 57727112241161) (lf 138546787303491) (lf 1153055656032239652) (lf 57727112241161)) (node (lf 1630279) (lf 1135023662652096556) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 747682760361295894) (lf 16443580645) (lf 16443580645))) (node (node (lf 109960827576452) (lf 3449251) (lf 1062927584633159694) (lf 109960827576452)) (node (lf 26941055115281) (lf 9298023783451228373008) (lf 8560181070686570725444) (lf 26941055115281)) (node (lf 130305886871693) (lf 1135006070466002996) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927727) (lf 140754334023716) (lf 7449927727) (lf 7449927727))) (node (node (lf 79724123619464) (lf 112163272884264) (lf 130851950936086) (lf 79724123619464)) (node (lf 135802102669463) (lf 7379562407478526738462) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 1135019264605601868) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913369) (lf 1130534361507938372) (lf 7986913369) (lf 7986913369))) (node (node (lf 1269907) (lf 1008906378532118582) (lf 130855037943876) (lf 1269907)) (node (lf 12953559221) (lf 1135012667535654952) (lf 12953559221) (lf 12953559221)) (node (lf 1024093) (lf 1130531059214909452) (lf 1024093) (lf 1024093)) (node (lf 3326223) (lf 107761266884616) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 1062926485121531916) (lf 4630618117)) (node (lf 15772016811) (lf 9297870661063897497616) (lf 1153052357631524902) (lf 15772016811)) (node (lf 57729259987013) (lf 7527136368864564609070) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 11007123492) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167521805) (lf 3539327) (lf 6124994653782087483412) (lf 5167521805)) (node (lf 1482805) (lf 9298113855443775946768) (lf 1153052359779008582) (lf 1482805)) (node (lf 61028197523471) (lf 9298077847537477845046) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986913395) (lf 1130534359494672422) (lf 7986913395) (lf 7986913395))) (node (node (lf 172051) (lf 112161125400620) (lf 8560117995003019984918) (lf 172051)) (node (lf 4362543157) (lf 8265060166213724373022) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1130484879457419272) (lf 6510288983) (lf 6510288983)) (node (lf 68727329366077) (lf 1107994370387132486) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 999886538786652302) (lf 1008911876090257472) (lf 17181638744) (lf 999886538786652302)) (node (lf 12953575583) (lf 1008922871206674472) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 738675560569667598) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 9076536749378697986056) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 81373390077966) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 864770297587662864) (lf 140750776483888) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 95663283617838) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 15838961772) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750411) (lf 79170609111056) (lf 738671705970737172) (lf 25840603750411)) (node (lf 103916265447573) (lf 819741997224263710) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513262256455483408) (lf 918839882334961728) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 8389566517) (lf 138004279394352) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087049461892) (lf 864786796906020910) (lf 11140464678) (lf 954862087049461892)) (node (lf 499755) (lf 112155286667304) (lf 499755) (lf 499755)) (node (lf 123159866671304) (lf 1130522262853320712) (lf 123159866671304) (lf 123159866671304)) (node (lf 210014103650366) (lf 140754334580840) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88255274414891845003001860) (lf 1135017070347386952) (lf 7305658340891777351716) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 954862082686615596) (lf 140750441922748) (lf 140750441922748)) (node (lf 876645) (lf 1130533258372415502) (lf 876645) (lf 876645)) (node (lf 3457327) (lf 140746615554056) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 127552879132686) (lf 11208417415)) (node (lf 131404458746023) (lf 810727102998806544) (lf 1153029269094957112) (lf 131404458746023)) (node (lf 1663051) (lf 864790090273521716) (lf 1663051) (lf 1663051)) (node (lf 68726792429613) (lf 1130511269615927332) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783705509597364358) (lf 86866653634590) (lf 9003056024455457079316) (lf 783705509597364358)) (node (lf 31339772796951) (lf 9297942726354516951070) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762089264516544363790356) (lf 7822338331533634011208) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 1130531062167699512) (lf 2023543) (lf 2023543))) (node (node (lf 100066162565254) (lf 918833290969448500) (lf 15972810800) (lf 100066162565254)) (node (lf 2056371) (lf 900818886352863272) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 16845471756) (lf 1728715) (lf 1728715)) (node (lf 3416479) (lf 78074452492296) (lf 3416479) (lf 3416479))) (node (node (lf 100617059360903) (lf 5772001347) (lf 140748494602276) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 1135012667535654956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 137998641790996) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 8707908112678497615880) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1152999579327774732) (lf 90117)) (node (lf 1035927981061849222) (lf 138549404860494) (lf 8560172045895129923620) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 1008916274136809516) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437))) (node (node (lf 2751602697) (lf 3211631) (lf 6125057700878335901710) (lf 2751602697)) (node (lf 1071952929991475342) (lf 7084369458605781860368) (lf 9076689898154307928120) (lf 1071952929991475342)) (node (lf 1053954476615417994) (lf 7822320306140008218676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726093) (lf 1044925283906158628) (lf 15906726093) (lf 15906726093))) (node (node (lf 26939175854093) (lf 1008913529518686238) (lf 1153055654958497812) (lf 26939175854093)) (node (lf 65424633258007) (lf 7822230222052832739358) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530389) (lf 1135017065582280776) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 1130537659237564472) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972877321) (lf 98961818411060) (lf 108863999754296) (lf 5972877321)) (node (lf 1548349) (lf 864791188308672552) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 85221546786828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 666607514862911496) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3342663) (lf 17181016076) (lf 1597579)) (node (lf 57728185999397) (lf 711647908646338576) (lf 1098969576328527910) (lf 57728185999397)) (node (lf 98531217785703672605851654) (lf 7379508373079091216430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 1130504671606538262) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3416479) (lf 8707691943194918322190) (lf 9597722763)) (node (lf 11215908654132681342992) (lf 8265042144118633463824) (lf 8707836088069808390212) (lf 11215908654132681342992)) (node (lf 990904631520952460) (lf 1135006070466068532) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407344877742) (lf 882796796832153638) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9731932296) (lf 123156241842216) (lf 7231862349700968775702) (lf 9731932296)) (node (lf 9076653869361651925142) (lf 8265006123018195828766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 123151745466446) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852597337) (lf 140750642962500) (lf 7852597337) (lf 7852597337))) (node (node (lf 156136825651212) (lf 900827140743299136) (lf 127556637229126) (lf 156136825651212)) (node (lf 4362592303) (lf 1008916274136809512) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 1098963530625744908) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 130851011411976) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 7231952416195958210572) (lf 10000343173)) (node (lf 24741897609229) (lf 864770297587630096) (lf 1062950674377408560) (lf 24741897609229)) (node (lf 48933166964745) (lf 9298023799943902789678) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 2056240) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 89619861700624) (lf 91269397528596) (lf 112709673787525)) (node (lf 64324987297813) (lf 783713199668396062) (lf 1153052360986968152) (lf 64324987297813)) (node (lf 6510207049) (lf 954863182332723254) (lf 6510207049) (lf 6510207049)) (node (lf 16443662547) (lf 140748629696550) (lf 16443662547) (lf 16443662547))) (node (node (lf 696341) (lf 5771911212) (lf 11006246948) (lf 696341)) (node (lf 4362543145) (lf 1134993975838097438) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 1130493675550572552) (lf 6510288981) (lf 6510288981)) (node (lf 14020088509751603462204) (lf 1130533263338471512) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 319523) (lf 918844286085726280) (lf 17181769832) (lf 319523)) (node (lf 11806208975238779568176) (lf 810743593928343596) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 137998239137806) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 7969741112153366380552) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 6789077437138304417806) (lf 4764852231)) (node (lf 61026184060943) (lf 79170608922640) (lf 140753058463792) (lf 61026184060943)) (node (lf 119310502125705) (lf 1008901980485763118) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108541542600) (lf 16510050422) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723237347941498886) (lf 89620801191966) (lf 828743699055116308) (lf 81605370723237347941498886)) (node (lf 103915996881045) (lf 954849988058644510) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 954868679756595264) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 138005084799024) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691241495) (lf 95668451000366) (lf 129753513033766) (lf 3691241495)) (node (lf 1564861) (lf 819750793317302312) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 1130534357481406472) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 1108016360619688046) (lf 17248821441) (lf 17248821441))) (node (node (lf 1026919682161262724) (lf 112155958018115) (lf 9002758795676143108132) (lf 1026919682161262724)) (node (lf 581699) (lf 918834384642424876) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1107970730014720014) (lf 1925349) (lf 1925349)) (node (lf 3309873) (lf 7305793433487435923464) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 82472767504396) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 116554004594755) (lf 8707755005684329529380) (lf 22542605918217)) (node (lf 117111747289221) (lf 112155958018092) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 1130534358286712852) (lf 7852630117) (lf 7852630117))) (node (node (lf 110510650499207) (lf 3342703) (lf 8781388847497343172622) (lf 110510650499207)) (node (lf 26941189365801) (lf 8264961079325340647440) (lf 9076770962947600744504) (lf 26941189365801)) (node (lf 7315497029) (lf 7822338320538517733428) (lf 7315497029) (lf 7315497029)) (node (lf 16980484301) (lf 1071946881670430756) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473615) (lf 13086588968) (lf 10066722838) (lf 3288473615)) (node (lf 93696104703966975552176150) (lf 7379517371482252951582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771093) (lf 9298167929425630068808) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 1130512371275055172) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155861) (lf 1135006073083625524) (lf 130854232637496) (lf 5973155861)) (node (lf 8389140541) (lf 1008906378532012072) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 882790748511567884) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 82472499068936) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7969732107153134878732) (lf 1089541)) (node (lf 57727649128457) (lf 6715326490739862650896) (lf 8707691956389057855526) (lf 57727649128457)) (node (lf 109964519030918) (lf 8264952088618760306734) (lf 109964519030918) (lf 109964519030918)) (node (lf 9003074085041038983332) (lf 1044920335768289302) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3539325) (lf 9076689875064563744782) (lf 13624270987)) (node (lf 7717969971) (lf 918813494592765968) (lf 8707836089169320017990) (lf 7717969971)) (node (lf 1062970472097415308) (lf 864791189785149494) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17248919785) (lf 972868789379727398) (lf 17248919785) (lf 17248919785))) (node (node (lf 10134659219) (lf 95668450738220) (lf 9076536757075279380502) (lf 10134659219)) (node (lf 1515577) (lf 7822320294045380313118) (lf 1515577) (lf 1515577)) (node (lf 103366625961301253300994070) (lf 1135023662652112980) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862694456) (lf 1044943975603830854) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1288081172555022350) (lf 105558351306816) (lf 135253218738246) (lf 1288081172555022350)) (node (lf 4228309023) (lf 112155958018088) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 140747891376140) (lf 6510338135) (lf 6510338135)) (node (lf 3473693) (lf 6789140484234552836104) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 1153029266142167052) (lf 11074117765)) (node (lf 59926672416781) (lf 954842291477217296) (lf 140749836845104) (lf 59926672416781)) (node (lf 4899512329) (lf 900815588757667886) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 16845930564) (lf 16577847527) (lf 16577847527))) (node (node (lf 112159850864778) (lf 878307490117713936) (lf 108861583835156) (lf 112159850864778)) (node (lf 93091568025198314593222676) (lf 86866653413406) (lf 9076897090125446414440) (lf 93091568025198314593222676)) (node (lf 6510190609) (lf 9298167919530025418806) (lf 6510190609) (lf 6510190609)) (node (lf 2007157) (lf 107762541953072) (lf 2007157) (lf 2007157))) (node (node (lf 5704687637) (lf 123151745310764) (lf 118758262374436) (lf 5704687637)) (node (lf 105565532897460) (lf 1134993975838162974) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288969) (lf 137997836484616) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131196) (lf 1130533264412213352) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368227) (lf 109964249645128) (lf 135255903092846) (lf 1368227)) (node (lf 1441187619047669808) (lf 95663283355692) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214564942040) (lf 1130511268139532302) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 9002758780282980319240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 90169483231246) (lf 9597689991)) (node (lf 91277957880799342247591950) (lf 783705505234534416) (lf 140753461166128) (lf 91277957880799342247591950)) (node (lf 128106595131529) (lf 819754093999734836) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 747687708499165220) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 864780749256523806) (lf 1062930883168043028) (lf 87420906365063)) (node (lf 9002857885867424759972) (lf 6641611579735509680158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 954868679890862144) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 17181925424) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 95663283527726) (lf 17181229094) (lf 47832447049751)) (node (lf 2056381) (lf 95662746484776) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1130538755527983112) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 140753864188020) (lf 3195139) (lf 3195139))) (node (node (lf 56628003282983) (lf 1008918479804039244) (lf 882795691481890852) (lf 56628003282983)) (node (lf 1630403) (lf 1135007169977434156) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 10403086356) (lf 1925351) (lf 1925351)) (node (lf 3326259) (lf 9002893888271801679880) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 9395634188) (lf 1335429)) (node (lf 57727649128487) (lf 1135023667417153620) (lf 8707908128071660404772) (lf 57727649128487)) (node (lf 8412634141899923931268) (lf 5772001324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 16845553686) (lf 7852564517) (lf 7852564517))) (node (node (lf 900799099506311300) (lf 3375481) (lf 882783596853985294) (lf 900799099506311300)) (node (lf 26941189333009) (lf 7822284257551779889168) (lf 1153049060304551992) (lf 26941189333009)) (node (lf 100344827939107644646129676) (lf 954862082686828596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960527) (lf 1107975678689460260) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288473609) (lf 105564055535656) (lf 118757322850326) (lf 3288473609)) (node (lf 105015777091751) (lf 819741999371829278) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 1135019264605536332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259766) (lf 1062957274601717828) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1261056277933637640) (lf 100061330038838) (lf 118760409858116) (lf 1261056277933637640)) (node (lf 499757) (lf 954868679756480552) (lf 499757) (lf 499757)) (node (lf 761941) (lf 972862741059141644) (lf 761941) (lf 761941)) (node (lf 3293453) (lf 91268592222216) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 828739301008605196) (lf 4630585349)) (node (lf 7181033515) (lf 7822131135164449013776) (lf 8560262118987189125158) (lf 7181033515)) (node (lf 1646665) (lf 8264961095818015064110) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1098963531296833558) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020005387) (lf 3441023) (lf 8707908115977032499214) (lf 3020005387)) (node (lf 16308936883) (lf 1008885487811280912) (lf 8707908146763358076998) (lf 16308936883)) (node (lf 5302181903) (lf 900819986804178998) (lf 5302181903) (lf 5302181903)) (node (lf 17181819112) (lf 1062940781927301158) (lf 17181819112) (lf 17181819112))) (node (node (lf 14161207443) (lf 107215269134380) (lf 140747555078166) (lf 14161207443)) (node (lf 3825655849) (lf 918821190637289502) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 1130480481410842632) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 1071965573368102982) (lf 2056435) (lf 2056435))) (node (node (lf 105014031999119) (lf 105564055715904) (lf 130856380121176) (lf 105014031999119)) (node (lf 516127) (lf 123151745400872) (lf 516127) (lf 516127)) (node (lf 6376054863) (lf 1130485979371716622) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 8707601867903835865096) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 8781713105571002810380) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 783705503087034384) (lf 140750642249776) (lf 90673421238059478307651620)) (node (lf 7047159881) (lf 8265060175009817395246) (lf 7047159881) (lf 7047159881)) (node (lf 16577781927) (lf 16846094424) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 954842291477438480) (lf 134150351650836) (lf 25840603766799)) (node (lf 99517816152213) (lf 1134993975837786142) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513252360850833424) (lf 900825484362317888) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 64329148440629) (lf 118757658394672) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 116558232961156) (lf 810743601377476654) (lf 134151425392676) (lf 116558232961156)) (node (lf 12886417588) (lf 100059182366760) (lf 12886417588) (lf 12886417588)) (node (lf 15034163412) (lf 1130511267736879112) (lf 15034163412) (lf 15034163412)) (node (lf 210014640652382) (lf 1130537662458789992) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 29140078370853) (lf 109964249710664) (lf 17181884534) (lf 29140078370853)) (node (lf 106115624304824) (lf 900818886352863276) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589668568) (lf 1044920335231418382) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391789) (lf 972852292208689160) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 107761669537806) (lf 10134610055)) (node (lf 131403384971431) (lf 7084360451406527102992) (lf 8560172056890246201400) (lf 131403384971431)) (node (lf 1044945627757707400) (lf 7527136372163099492404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 828752501791981604) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 900827138461597726) (lf 9002893894868871446548) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 7822203200455068467230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 1135012667535835200) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513849524) (lf 1130512370469748792) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 86871553228934) (lf 1135002771931029550) (lf 14496235568) (lf 86871553228934)) (node (lf 2056383) (lf 1135002771930857512) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1130484879725854732) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 7305541231908302716936) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 116553870327875) (lf 1062939679261065252) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 954868679756480556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 747682760227078164) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 8560262102494514708488) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 127552744914956) (lf 1335431)) (node (lf 31339370061861) (lf 138551552344150) (lf 828753594659766310) (lf 31339370061861)) (node (lf 47834058006599) (lf 123151745466412) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 1130494776001740822) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3187075) (lf 1071934784022118414) (lf 1138699)) (node (lf 35737416605713) (lf 7527172381168909221904) (lf 8781541999571487998020) (lf 35737416605713)) (node (lf 130306960629957) (lf 954862082821095476) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 91269867372582) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724123619464) (lf 10939383848) (lf 135249997512726) (lf 79724123619464)) (node (lf 100617327796375) (lf 7527136360068471586846) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 9298167931624653324364) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913337) (lf 1098986071620747332) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269899) (lf 1008913531129298998) (lf 134153572876356) (lf 1269899)) (node (lf 16980123837) (lf 918844280247222312) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 1062934733606715404) (lf 15101305045) (lf 15101305045)) (node (lf 3375377) (lf 108860778528776) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 1071933684510490636) (lf 2483200005)) (node (lf 1053937981793255562) (lf 79167790317584) (lf 1153055656166457382) (lf 1053937981793255562)) (node (lf 40136939708425) (lf 864786791201767470) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 16845668388) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 112163272884259) (lf 675621311187435540) (lf 42334217707533)) (node (lf 64324987412517) (lf 1008885487811346448) (lf 8707908156658962727000) (lf 64324987412517)) (node (lf 100949364644899552838074382) (lf 954863182198456374) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 1098969578946330662) (lf 7852679219) (lf 7852679219))) (node (node (lf 3556941843) (lf 112163272884268) (lf 9076626829067826954262) (lf 3556941843)) (node (lf 3825639465) (lf 9298077834343338311710) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 698140414741495816) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585663037532) (lf 1130538759688732742) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 999903581552459926) (lf 1008913531800387648) (lf 129757942218856) (lf 999903581552459926)) (node (lf 12819292335) (lf 1135023662652096552) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 1130493675953225742) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 1153011673687425032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 666610813397794830) (lf 2617319431)) (node (lf 90673421238059478307602444) (lf 900799095143497744) (lf 1062968266563715120) (lf 90673421238059478307602444)) (node (lf 119310502125765) (lf 1008901980485697582) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047028777) (lf 16846258284) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789794827) (lf 107212048089104) (lf 6789140490831622602772) (lf 43432789794827)) (node (lf 134702859493557) (lf 864777994169057310) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 7822338327135587500096) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 129752774836272) (lf 7852433461) (lf 7852433461))) (node (node (lf 116560313360516) (lf 900815593925050414) (lf 101166210285606) (lf 116560313360516)) (node (lf 516147) (lf 5234851880) (lf 516147) (lf 516147)) (node (lf 778333) (lf 1044920334828765192) (lf 778333) (lf 778333)) (node (lf 1720439936224313406) (lf 1130534364192292972) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 88255274414894044026257412) (lf 112161125417036) (lf 7969741127546529169444) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 98961818288172) (lf 140750441922744) (lf 140750441922744)) (node (lf 827427) (lf 1071941932995690510) (lf 827427) (lf 827427)) (node (lf 3506479) (lf 7231952413996934955016) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 129751902421006) (lf 13355901063)) (node (lf 131403384938639) (lf 7822230214356251344912) (lf 7969885253729721565240) (lf 131403384938639)) (node (lf 5302231115) (lf 8265006135112823734324) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 891802896575283236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908618) (lf 107212987547678) (lf 1153049057888632852) (lf 783713206245908618)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 918844280918343752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974963) (lf 1130533261190987832) (lf 974963) (lf 974963))) (node (node (lf 1543675913) (lf 107214463942708) (lf 16375513136) (lf 1543675913)) (node (lf 1400987) (lf 918833285130780712) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 738675560435449868) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 7969633025762309292040) (lf 3449251) (lf 3449251))) (node (node (lf 127005875364007) (lf 13086933070) (lf 8560118002699601379364) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 918844280247222316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 828747553519894548) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 1153049057083326472) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 81373255860236) (lf 286725)) (node (lf 8486322024707295297670) (lf 138546787237955) (lf 9002893903664964468772) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 1135017065582231596) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 1130531059751780372) (lf 7852597349) (lf 7852597349))) (node (node (lf 4899086345) (lf 3244399) (lf 7231862345302922264590) (lf 4899086345)) (node (lf 1071961176664260750) (lf 7527091316375616405520) (lf 1153030368606601272) (lf 1071961176664260750)) (node (lf 1679437) (lf 900818887292551220) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1130531060825522212) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973581) (lf 1134993975838007326) (lf 1153056754470141972) (lf 1140973581)) (node (lf 65424633159703) (lf 810734800117071902) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 9298113886230101524552) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 1130538758749208632) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155863) (lf 1008905283517022260) (lf 118759604551736) (lf 5973155863)) (node (lf 4362575925) (lf 900819985864507432) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 137998104920076) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 8707529810309797806088) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3244363) (lf 738667307924226060) (lf 1335443)) (node (lf 57727112224777) (lf 711647908914774032) (lf 1107976775717486630) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 7527082325669036064814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 882790749182656534) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3441021) (lf 9002839848374808018958) (lf 11476770955)) (node (lf 11215908654132681310224) (lf 9298059812248247402512) (lf 8707908145663846449220) (lf 11215908654132681310224)) (node (lf 1062962225558880396) (lf 9298167918430513791028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960233) (lf 1130511269750145062) (lf 16040960233) (lf 16040960233))) (node (node (lf 1543675923) (lf 123158389325864) (lf 7305649325995941199894) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 9298023791147809767454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 138546787303502) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852597305) (lf 140754334285892) (lf 7852597305) (lf 7852597305))) (node (node (lf 1279072875734794252) (lf 918839882200670272) (lf 129755660517446) (lf 1279072875734794252)) (node (lf 4362592287) (lf 1135017065582231592) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 1130537656284774412) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 135249057988616) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 8707691942095406694412) (lf 11074084997)) (node (lf 59926403964941) (lf 900799095143464976) (lf 1071957873766367280) (lf 59926403964941)) (node (lf 57729259986953) (lf 7527172397661583638574) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 12349300792) (lf 16577798375) (lf 16577798375))) (node (node (lf 79174300680324) (lf 107212047745040) (lf 9932505108) (lf 79174300680324)) (node (lf 93089501971846011145191444) (lf 810734797835272222) (lf 9076897081329353392216) (lf 93089501971846011145191444)) (node (lf 5302198289) (lf 8265096208204882935862) (lf 5302198289) (lf 5302198289)) (node (lf 16577880275) (lf 140754334040102) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704425477) (lf 13086933036) (lf 101166076067876) (lf 5704425477)) (node (lf 532537) (lf 954849988193189918) (lf 532537) (lf 532537)) (node (lf 5973385289) (lf 747682759421771784) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719085) (lf 1130534362850115672) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 352291) (lf 918844280247222339) (lf 130857722298476) (lf 352291)) (node (lf 11806208975238779568176) (lf 864786790262095916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348696) (lf 828747553117241358) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162407) (lf 8560036922513145774088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 7305586271203111387150) (lf 2617434119)) (node (lf 61026049810471) (lf 1008885487811002384) (lf 1071986461069115440) (lf 61026049810471)) (node (lf 128106595147913) (lf 1135002771931185198) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 16846340214) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723245044590043142) (lf 89620801224734) (lf 882786895388868628) (lf 81605370723245044590043142)) (node (lf 134702859460757) (lf 86867190317086) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309182611) (lf 105558888267840) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 135250333057072) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838725143) (lf 107214061289518) (lf 130853024677926) (lf 5838725143)) (node (lf 1548467) (lf 864786790262095912) (lf 1548467) (lf 1548467)) (node (lf 1558297154291384394) (lf 1098963530357309448) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304157438144) (lf 1130538762373087342) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1026919682161262724) (lf 112163272966220) (lf 9076545771971115532324) (lf 1026919682161262724)) (node (lf 614467) (lf 100060793061420) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1130538755930636302) (lf 1990885) (lf 1990885)) (node (lf 3326257) (lf 7969876220142187741192) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 675616913140924428) (lf 1106053)) (node (lf 57727112241189) (lf 1008922877850550356) (lf 8560262117887677497380) (lf 57727112241189)) (node (lf 125908377182341) (lf 1008918473160097836) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 1130537656821645332) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499205) (lf 3482023) (lf 9002749776382260445198) (lf 110510650499205)) (node (lf 35737416622125) (lf 7379562399781945344016) (lf 8707908139066776682552) (lf 35737416622125)) (node (lf 5167947789) (lf 918833285802065972) (lf 5167947789) (lf 5167947789)) (node (lf 139104127590605) (lf 1130534359360454692) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175837705) (lf 95668450738216) (lf 101165136543766) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 7527091324072197799966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 954875276826361932) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577872102) (lf 1130522266879852612) (lf 16577872102) (lf 16577872102))) (node (node (lf 5973155849) (lf 864791194952532022) (lf 135252279214136) (lf 5973155849)) (node (lf 4094074925) (lf 900825483422728232) (lf 4094074925) (lf 4094074925)) (node (lf 794717) (lf 1130511268005314572) (lf 794717) (lf 794717)) (node (lf 3326217) (lf 6124994647185017716744) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3211601) (lf 8781388846397831544844) (lf 872488965)) (node (lf 57728185999369) (lf 7084261372214724771856) (lf 1153022670817132582) (lf 57728185999369)) (node (lf 1035937878814244998) (lf 9297969756748374245422) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1130533258909286422) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3359103) (lf 8781623034677966864398) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 8265060158517142978576) (lf 8781623065464292442182) (lf 92487031301390908245950482)) (node (lf 5302214727) (lf 8265006136212335362102) (lf 5302214727) (lf 5302214727)) (node (lf 140753462198504) (lf 1130522264866586662) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12013707411) (lf 98966985670700) (lf 7305658333195195957270) (lf 12013707411)) (node (lf 3825655861) (lf 900806792664645662) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 9298167936022699835476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338057388088) (lf 1130531063107223622) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1288081174635470870) (lf 107215269249088) (lf 17181491270) (lf 1288081174635470870)) (node (lf 516151) (lf 1008918473160097832) (lf 516151) (lf 516151)) (node (lf 6510338127) (lf 140754333827084) (lf 6510338127) (lf 6510338127)) (node (lf 3490077) (lf 7305649318299359805448) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 7969885229540465754124) (lf 13221601413)) (node (lf 59927477723173) (lf 79170608889872) (lf 891820483057057840) (lf 59927477723173)) (node (lf 57730333745221) (lf 9298059828740921819182) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 13288824902) (lf 16040911047) (lf 16040911047))) (node (node (lf 112159649513604) (lf 900827137522073616) (lf 118757188632596) (lf 112159649513604)) (node (lf 101716973740197) (lf 954849988058611742) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510157841) (lf 7527172407557188288576) (lf 6510157841) (lf 6510157841)) (node (lf 8389566579) (lf 138001863180336) (lf 8389566579) (lf 8389566579))) (node (node (lf 117110136283283) (lf 123158389325868) (lf 127554355527716) (lf 117110136283283)) (node (lf 105565532897460) (lf 9298167906335885885470) (lf 105565532897460) (lf 105565532897460)) (node (lf 794713) (lf 828747552714588168) (lf 794713) (lf 794713)) (node (lf 9445872513900345000124) (lf 1071984265065775208) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400995) (lf 954873085252239432) (lf 17181818990) (lf 1400995)) (node (lf 1441187618913452080) (lf 1008901980485435436) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 123709958095064) (lf 891797947900542990) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326247) (lf 1153012773199069192) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 91268994875406) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 7822203192758487072784) (lf 140753863868464) (lf 91277957943850287122169870)) (node (lf 128107668906121) (lf 8264961099116549947444) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 1130494776941264932) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387271) (lf 864777994370547742) (lf 1098959680723877908) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 6715398556030482104350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 8265096213702441074752) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 882806692436803640) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488019) (lf 107214061355054) (lf 12348489776) (lf 100615985488019)) (node (lf 1564851) (lf 954858784151683112) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 140747891343368) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 140754334679156) (lf 3219847) (lf 3219847))) (node (node (lf 56628540203047) (lf 1135019267223158860) (lf 891802890870849572) (lf 56628540203047)) (node (lf 1663171) (lf 900825483422728236) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 16845537300) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 7969885227341442498568) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 101164465455116) (lf 1597573)) (node (lf 31338833174537) (lf 123151745466435) (lf 1153049058962374692) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 123151745400876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 738675561106538518) (lf 6778560549) (lf 6778560549))) (node (node (lf 109960357789828) (lf 3408249) (lf 891790796242944014) (lf 109960357789828)) (node (lf 35737416622097) (lf 864770299064221712) (lf 9076897063737167347768) (lf 35737416622097)) (node (lf 130305886871749) (lf 98961818501172) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 1130538757407031332) (lf 7449960495) (lf 7449960495))) (node (node (lf 10035244958226898321416) (lf 109962102112296) (lf 127553416003606) (lf 10035244958226898321416)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 8265096220299510841420) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577773750) (lf 1130533261996294212) (lf 16577773750) (lf 16577773750))) (node (node (lf 1261056277933621256) (lf 107214598225974) (lf 127556503011396) (lf 1261056277933621256)) (node (lf 8389107757) (lf 105558888153128) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1130522263121756172) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 9127198728) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 891789696731316236) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 711647911733346320) (lf 8707836071577133973542) (lf 90068884478223274941366282)) (node (lf 4899528773) (lf 9297978763947629002798) (lf 4899528773) (lf 4899528773)) (node (lf 7047274535) (lf 1130538756467507222) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167489035) (lf 3473791) (lf 9003074035555431710734) (lf 5167489035)) (node (lf 12282388627) (lf 1134986279256702992) (lf 1153049061244076102) (lf 12282388627)) (node (lf 7449731087) (lf 918834385313693750) (lf 7449731087) (lf 7449731087)) (node (lf 17181802728) (lf 1130533259983028262) (lf 17181802728) (lf 17181802728))) (node (node (lf 7748434236364146507923) (lf 109955995164716) (lf 7305739397988488773654) (lf 7748434236364146507923)) (node (lf 466999) (lf 7822338308443889827870) (lf 466999) (lf 466999)) (node (lf 5973401685) (lf 698136016694919176) (lf 5973401685) (lf 5973401685)) (node (lf 2056427) (lf 1130534361642156102) (lf 2056427) (lf 2056427))) (node (node (lf 122606218043535) (lf 105558888177728) (lf 134154915053656) (lf 122606218043535)) (node (lf 12953575607) (lf 138546787237928) (lf 12953575607) (lf 12953575607)) (node (lf 778327) (lf 10403037198) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 8781388844198808289288) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3375457) (lf 9003074034455920082956) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 810727101253910544) (lf 972886377069330480) (lf 90673421184014633310388236)) (node (lf 5973286921) (lf 9298077843139431333934) (lf 5973286921) (lf 5973286921)) (node (lf 15503777959) (lf 15570526312) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 954870333050617872) (lf 135249863294996) (lf 43432789811215)) (node (lf 134702322573461) (lf 783713199668428830) (lf 134702322573461) (lf 134702322573461)) (node (lf 1513262256589733904) (lf 8265042170506912530496) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 8389566565) (lf 138003205521456) (lf 8389566565) (lf 8389566565))) (node (node (lf 116560313360530) (lf 819750793317302307) (lf 135250937036836) (lf 116560313360530)) (node (lf 516157) (lf 105557411594280) (lf 516157) (lf 516157)) (node (lf 14564360392) (lf 891797947497889800) (lf 14564360392) (lf 14564360392)) (node (lf 210014640652350) (lf 1108013062084804712) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88253503491431971867082756) (lf 1008916280780783688) (lf 747687701318516772) (lf 88253503491431971867082756)) (node (lf 1153027620231151800) (lf 918833285130780716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652184) (lf 1130531059349127182) (lf 140752589652184) (lf 140752589652184)) (node (lf 3457325) (lf 1044909887320358920) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 108861181181966) (lf 11208351879)) (node (lf 131403384971407) (lf 7379508356586416799760) (lf 8707746009480191049784) (lf 131403384971407)) (node (lf 1044953874296258696) (lf 864790089736650804) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478797) (lf 1130504672546062372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6420178585566483398790) (lf 918821190502998046) (lf 9002902902068126203924) (lf 6420178585566483398790)) (node (lf 1499191) (lf 783713202352799774) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9298167925027583557696) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 1130522266074546232) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100066162565266) (lf 1135014320159031342) (lf 15570108464) (lf 100066162565266)) (node (lf 1466539) (lf 819754091852234792) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 698140415009931276) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 7969624018563054534664) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120682653817520134) (lf 116561319460942) (lf 1098968476816900132) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904130) (lf 105558888153132) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 1130494775867523092) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 8707836055084459556872) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 129751768203276) (lf 1597575)) (node (lf 26940786647049) (lf 1135030262339436640) (lf 882796790993518630) (lf 26940786647049)) (node (lf 47834057990151) (lf 138546787303468) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241445) (lf 85222217875478) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3219847) (lf 1098956382188994574) (lf 1006739467)) (node (lf 35737416572945) (lf 900799095546380304) (lf 9076689904751377694788) (lf 35737416572945)) (node (lf 121509793800333) (lf 8265096207105371308084) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 137999849750566) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 79724123619464) (lf 13086867496) (lf 17181098006) (lf 79724123619464)) (node (lf 135801968320663) (lf 864777995108745246) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 116554004594766) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 1130537660042870852) (lf 7986815065) (lf 7986815065))) (node (node (lf 156134677839884) (lf 1135007169977434147) (lf 135253084520516) (lf 156134677839884)) (node (lf 16980091061) (lf 109956397858856) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1130533258238197772) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 118756383326216) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 1098955282677366796) (lf 4630683653)) (node (lf 26941055131685) (lf 783705503087001616) (lf 882806686598234160) (lf 26941055131685)) (node (lf 5973286983) (lf 7822284274044454305838) (lf 5973286983) (lf 5973286983)) (node (lf 7986798663) (lf 11141341222) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167751181) (lf 711647910458277904) (lf 7969669061156398088212) (lf 5167751181)) (node (lf 31339638464533) (lf 1134986279256768528) (lf 9003056061838852423768) (lf 31339638464533)) (node (lf 5302231113) (lf 100061330128950) (lf 5302231113) (lf 5302231113)) (node (lf 7986896979) (lf 1130537658029604902) (lf 7986896979) (lf 7986896979))) (node (node (lf 5704425491) (lf 10939383852) (lf 8707908120375079010326) (lf 5704425491)) (node (lf 3825639465) (lf 954849988058923038) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 10402988040) (lf 5973401673) (lf 5973401673)) (node (lf 1711436585663037500) (lf 140750777180230) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 999903581552459918) (lf 1135012667535679552) (lf 130857453863016) (lf 999903581552459918)) (node (lf 12819292319) (lf 123151745466408) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 747682759824424974) (lf 778271) (lf 778271)) (node (lf 3195173) (lf 747672308155727880) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 9002677718788222386190) (lf 4764803079)) (node (lf 1433647) (lf 918813493921415184) (lf 1071975465952673840) (lf 1433647)) (node (lf 128106595147973) (lf 1135002771931119662) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 15973179502) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603750407) (lf 1008913528579162128) (lf 8707601874500905631764) (lf 25840603750407)) (node (lf 101716973625493) (lf 900806791724892190) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 918839882871832640) (lf 5839167571) (lf 5839167571)) (node (lf 68727329300533) (lf 138004547862576) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1237015) (lf 900827139535339566) (lf 107763280150566) (lf 1237015)) (node (lf 516139) (lf 5771722792) (lf 516139) (lf 516139)) (node (lf 761939) (lf 1130531058946473992) (lf 761939) (lf 761939)) (node (lf 17249050849) (lf 1130537662727225452) (lf 17249050849) (lf 17249050849))) (node (node (lf 98967120789636) (lf 112163272900684) (lf 8560036937906308562980) (lf 98967120789636)) (node (lf 140750441906360) (lf 1008905279020367916) (lf 140750441906360) (lf 140750441906360)) (node (lf 876647) (lf 1130534357884059662) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 8560117987306438590472) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 130851414065166) (lf 13356032135)) (node (lf 131404458745999) (lf 810727103535677456) (lf 8560181064089500958776) (lf 131404458745999)) (node (lf 99740291179273090748661770) (lf 9298023803242437673012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788191944845590604) (lf 1130512369127571492) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 783713206245908614) (lf 954849988058570782) (lf 9003074038853966594068) (lf 783713206245908614)) (node (lf 65424767508519) (lf 7379508364282998194206) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974708232082422267924) (lf 8265060189303468556360) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974951) (lf 1071957876786708536) (lf 974951) (lf 974951))) (node (node (lf 3825393685) (lf 954862087988478004) (lf 16509747248) (lf 3825393685)) (node (lf 2056363) (lf 954862082686615592) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 1130493675819008012) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 5534689829625983565832) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 123151745400867) (lf 8707691955289546227748) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 109956397858860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 1130504671472320532) (lf 1597603) (lf 1597603)) (node (lf 3391803) (lf 9003074032256896827400) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 666609713886167052) (lf 90119)) (node (lf 26940786663461) (lf 138551552344142) (lf 9076680879959936892964) (lf 26940786663461)) (node (lf 117111478853765) (lf 112155421147180) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1130533258775068692) (lf 7047258181) (lf 7047258181))) (node (node (lf 4899282953) (lf 3285391) (lf 7305649321597894688782) (lf 4899282953)) (node (lf 1071961176664227982) (lf 819734302253563920) (lf 8560262128882793775160) (lf 1071961176664227982)) (node (lf 5167996997) (lf 8265042163909842763828) (lf 5167996997) (lf 5167996997)) (node (lf 16980484325) (lf 1062939682415673380) (lf 16980484325) (lf 16980484325))) (node (node (lf 26939175854089) (lf 1135014319085289502) (lf 90170020102166) (lf 26939175854089)) (node (lf 93696104730989123407855654) (lf 8264952079822667284510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 1008916274136924232) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896983) (lf 140749837656120) (lf 7986896983) (lf 7986896983))) (node (node (lf 3825377289) (lf 1008905279020490804) (lf 127555697705016) (lf 3825377289)) (node (lf 4362575917) (lf 918834384642424872) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 828747552983023628) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 9002677715489687502856) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3457357) (lf 6789140486433576091660) (lf 1597587)) (node (lf 31339370061833) (lf 6420178585559972954128) (lf 140748628820006) (lf 31339370061833)) (node (lf 98531217821735768159698950) (lf 7822230230848925761582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 891797948437413910) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3473789) (lf 1153022669206519822) (lf 13624254603)) (node (lf 1466419) (lf 918813494055895056) (lf 9003074065242245660740) (lf 1466419)) (node (lf 1062970472097464460) (lf 7527136373262611120182) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248936173) (lf 891803996086911014) (lf 17248936173) (lf 17248936173))) (node (node (lf 3422724115) (lf 138549404860456) (lf 8560027923010472411158) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 7527172388865490616350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1135030259721961550) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852466233) (lf 972886381565771846) (lf 7852466233) (lf 7852466233))) (node (node (lf 1302559) (lf 918841539252813888) (lf 130855172161606) (lf 1302559)) (node (lf 532543) (lf 112155421147176) (lf 532543) (lf 532543)) (node (lf 1135030266232471756) (lf 1107970729880502284) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3391773) (lf 17180983304) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 9002839847275296391180) (lf 13221568645)) (node (lf 26941055082509) (lf 918813493921382416) (lf 1098979471933243440) (lf 26941055082509)) (node (lf 5973286981) (lf 900815588220796974) (lf 5973286981) (lf 5973286981)) (node (lf 15638257863) (lf 16845832248) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 878300893047848976) (lf 101165002326036) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 864777994169024542) (lf 1153056759033544792) (lf 93091568025198314593337380)) (node (lf 6510206993) (lf 1008906378532274230) (lf 6510206993) (lf 6510206993)) (node (lf 16577880243) (lf 101165472088112) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704687637) (lf 123151745122339) (lf 107763145932836) (lf 5704687637)) (node (lf 466985) (lf 8265096195010743402526) (lf 466985) (lf 466985)) (node (lf 5973385289) (lf 1130494775062216712) (lf 5973385289) (lf 5973385289)) (node (lf 141304224653533) (lf 1130537661385048152) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 417827) (lf 918844288233209928) (lf 135255768875116) (lf 417827)) (node (lf 1441187619047702584) (lf 918829986595848236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490649) (lf 1130504671069667342) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211559) (lf 8707610875103090622472) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 7969669057857863204878) (lf 4764917767)) (node (lf 61026049777679) (lf 1134986279256424464) (lf 1099008059235991600) (lf 61026049777679)) (node (lf 128107668906181) (lf 9298167915131978907694) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 2097307) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 107212987269150) (lf 891794094777827348) (lf 87420906365067)) (node (lf 134702322458773) (lf 1008893184392396830) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089987672217763986) (lf 1008911876090347584) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 134706483601589) (lf 138005219033136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5838659591) (lf 954858784151855150) (lf 134151559610406) (lf 5838659591)) (node (lf 1548459) (lf 900815587817930792) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1130537656016338952) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 140753461534830) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1008918477656555596) (lf 1153012775078117412) (lf 1368103)) (node (lf 680003) (lf 100061329932332) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 140754333843470) (lf 1876163) (lf 1876163)) (node (lf 3277107) (lf 8560172030501967134728) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 90169349013516) (lf 1138821)) (node (lf 31339370061863) (lf 1135023665269669972) (lf 8707836070477622345764) (lf 31339370061863)) (node (lf 8412670172896167502018) (lf 1135019264605519916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 1130538756333289492) (lf 7315693605) (lf 7315693605))) (node (node (lf 79174032212100) (lf 3178869) (lf 9076536752677232869390) (lf 79174032212100)) (node (lf 26941189365777) (lf 7527136352371890192400) (lf 9003056044246666379320) (lf 26941189365777)) (node (lf 7315496973) (lf 8265060178308352278580) (lf 7315496973) (lf 7315496973)) (node (lf 1135037413930598604) (lf 1098968479434702884) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1140957193) (lf 98966985670696) (lf 107762206408726) (lf 1140957193)) (node (lf 101717107957927) (lf 819741998834958366) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 112155958034508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928259766) (lf 1044942876092203076) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1261056277933637652) (lf 100060793061411) (lf 17181376568) (lf 1261056277933637652)) (node (lf 499765) (lf 918839882200645672) (lf 499765) (lf 499765)) (node (lf 6241820749) (lf 891797947766325260) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 7305586267904576503816) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 9002749775282748817420) (lf 1409359877)) (node (lf 1400875) (lf 7526983229984559317008) (lf 8560172046994641551398) (lf 1400875)) (node (lf 1035937878814244998) (lf 819750794927980590) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 1071941933532561430) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 9076770939857856561166) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 9298077826646756917264) (lf 9076770970644182138950) (lf 12282405043)) (node (lf 6375989319) (lf 9298023804341949300790) (lf 6375989319) (lf 6375989319)) (node (lf 15973843176) (lf 1044926383417786406) (lf 15973843176) (lf 15973843176))) (node (node (lf 14161191059) (lf 100066497314860) (lf 9076545764274534137878) (lf 14161191059)) (node (lf 4362543159) (lf 8265042151815214858270) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215052822) (lf 1135030259721961558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693417238545760312) (lf 1062958374113345606) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1288081174635470862) (lf 954868679756505152) (lf 127557845188696) (lf 1288081174635470862)) (node (lf 4228243487) (lf 1135019264605519912) (lf 4228243487) (lf 4228243487)) (node (lf 794719) (lf 698139315632504846) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 7969732104954111623176) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 8707754992490189996044) (lf 11074183301)) (node (lf 59926403915789) (lf 1008885487810969616) (lf 1044942872669356080) (lf 59926403915789)) (node (lf 48933166948361) (lf 7822338317239982850094) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 16845946950) (lf 16040911015) (lf 16040911015))) (node (node (lf 112159850864772) (lf 918841536031588368) (lf 129752305074196) (lf 112159850864772)) (node (lf 101716973740181) (lf 86867190284318) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256589733960) (lf 900825483825446976) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 68727329415253) (lf 108862053597232) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283269) (lf 138549404860460) (lf 129753378816036) (lf 117110136283269)) (node (lf 12416630964) (lf 95660598984744) (lf 12416630964) (lf 12416630964)) (node (lf 729161) (lf 1130504670667014152) (lf 729161) (lf 729161)) (node (lf 9445872513899808129212) (lf 1130534363923857512) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1466531) (lf 109956934729763) (lf 135256305746036) (lf 1466531)) (node (lf 141300197744825) (lf 1135002771930857516) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 1130512367651176462) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244331) (lf 828737101985349640) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 9529851918) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 783705505771405328) (lf 140753998102576) (lf 91277957943850287122137102)) (node (lf 1044953874296258756) (lf 9297978767246163886132) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15772246187) (lf 90170355744804) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938927759) (lf 878307491057238046) (lf 140747420860436) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 7084333437505344225310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 9298113881832055013440) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 1130511270958104632) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488007) (lf 1008913530592428078) (lf 13153894448) (lf 100615985488007)) (node (lf 1564843) (lf 95663283355688) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 140753998405750) (lf 3227907) (lf 3227907))) (node (node (lf 88858040197222780681601030) (lf 1135019264605519939) (lf 972867685371478052) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 918839882200645676) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 738675560972320788) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 8560181037701221892104) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 107761535320076) (lf 1138823)) (node (lf 57728185999399) (lf 123158389325910) (lf 8781713118765142343716) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 1008922871206674476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1130493676490096662) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960827576454) (lf 3424633) (lf 1044913185855242254) (lf 109960827576454)) (node (lf 35737416605737) (lf 8265006115321614434320) (lf 1153056756886061112) (lf 35737416605737)) (node (lf 112713566560397) (lf 1008905279020580916) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 140748495478820) (lf 7449927759) (lf 7449927759))) (node (node (lf 79724190736521) (lf 109964249595944) (lf 129752439291926) (lf 79724190736521)) (node (lf 135802102669479) (lf 9297978755151535980574) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1008918473160179788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913385) (lf 1071964473856475204) (lf 7986913385) (lf 7986913385))) (node (node (lf 1302683) (lf 1008906378532012067) (lf 129755526299716) (lf 1302683)) (node (lf 1024061) (lf 1008911876090232872) (lf 1024061) (lf 1024061)) (node (lf 761933) (lf 1044920335097200652) (lf 761933) (lf 761933)) (node (lf 3244303) (lf 101164197019656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3342675) (lf 972854491231944716) (lf 2483134469)) (node (lf 11745452171) (lf 8264852992934283558928) (lf 1153049059096592422) (lf 11745452171)) (node (lf 48933166964805) (lf 7379562416274619760686) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 140747891458070) (lf 7986864231) (lf 7986864231))) (node (node (lf 3020038157) (lf 3506559) (lf 82473304375316) (lf 3020038157)) (node (lf 16308953267) (lf 954842291611795472) (lf 9003074066341757288518) (lf 16308953267)) (node (lf 61028197556239) (lf 8265060179407863906358) (lf 61028197556239) (lf 61028197556239)) (node (lf 1990771) (lf 1071947981182058534) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 112155286667299) (lf 7969822184643240591382) (lf 1220629)) (node (lf 4362543157) (lf 918821191174160414) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 1130481580922486792) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1098987171132375110) (lf 2072701) (lf 2072701))) (node (node (lf 855771350710796430) (lf 107215269314624) (lf 135254426697816) (lf 855771350710796430)) (node (lf 12953575599) (lf 116554004594728) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 16845488142) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 9002749773083725561864) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1153056753933271052) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 819734300642869264) (lf 1062958370958917680) (lf 90673421238059478307651596)) (node (lf 7047028745) (lf 954858784151945262) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266164902) (lf 16846225512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863553039) (lf 79170608848912) (lf 17181081620) (lf 43433863553039)) (node (lf 103916265447589) (lf 810734797835304990) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513262256589701136) (lf 9298059838636526469184) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 8389566549) (lf 127553751547952) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087049461892) (lf 819750800632234030) (lf 17181212708) (lf 954862087049461892)) (node (lf 499763) (lf 109955994976296) (lf 499763) (lf 499763)) (node (lf 15034163400) (lf 1130512367248523272) (lf 15034163400) (lf 15034163400)) (node (lf 210014640521278) (lf 1130538761970434152) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 6789149506826970382372) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 98961281417260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1062934733740933134) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 1098953083654111240) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 118756785979406) (lf 13355835527)) (node (lf 105015105872015) (lf 7527082309176361648144) (lf 9002893914660080746552) (lf 105015105872015)) (node (lf 1044953874296242312) (lf 7822284277342989189172) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792478765) (lf 882795697320525860) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 711647915559436422) (lf 918841536971112478) (lf 8707908119275567382548) (lf 711647915559436422)) (node (lf 31339772796967) (lf 8264925058224903012382) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 918844280381472840) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041811574325428) (lf 1044936279022436408) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100065692762246) (lf 878307492533633076) (lf 15838576688) (lf 100065692762246)) (node (lf 1466523) (lf 864790088797028392) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 10403020812) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 1152998479547695112) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952352403462) (lf 5772001315) (lf 1107975676205858852) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 1008911876090232876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 85222083657748) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 8781623031379431981064) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 130851279847436) (lf 1204363)) (node (lf 57727649128485) (lf 1135030259721961539) (lf 891803990382477350) (lf 57727649128485)) (node (lf 98531217821735768226848834) (lf 1135030259721961516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 137998776008726) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033271307) (lf 3375485) (lf 1107963581577953294) (lf 5033271307)) (node (lf 11215908654132681343016) (lf 7822320286348798918672) (lf 1153030369411907652) (lf 11215908654132681343016)) (node (lf 130305886822541) (lf 9298113875234985246772) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 828753601303609382) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731948684) (lf 116561319460904) (lf 6125057705276382412822) (lf 9731948684)) (node (lf 7010591510958326464662) (lf 7822284265248361283614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 1008922871206674510) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815033) (lf 1107993270875504708) (lf 7986815033) (lf 7986815033))) (node (node (lf 156136825323532) (lf 1135007169977540662) (lf 17181474884) (lf 156136825323532)) (node (lf 1564735) (lf 954873077803057192) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1071941932861472780) (lf 16980386013) (lf 16980386013)) (node (lf 3375385) (lf 127552476479496) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 1107962482066325516) (lf 4630814725)) (node (lf 26941055131661) (lf 810727101253877776) (lf 891813885987192880) (lf 26941055131661)) (node (lf 7047028807) (lf 864786791738638382) (lf 7047028807) (lf 7047028807)) (node (lf 7986798631) (lf 16845684774) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 878288798419763216) (lf 8559964871516177481748) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 9298167898639304491024) (lf 9076843038133824847960) (lf 64325255864357)) (node (lf 6510207053) (lf 1008906378532208694) (lf 6510207053) (lf 6510207053)) (node (lf 7986896947) (lf 1107976778201088038) (lf 7986896947) (lf 7986896947))) (node (node (lf 172037) (lf 13086867500) (lf 1153056754604359702) (lf 172037)) (node (lf 466997) (lf 86867190595614) (lf 466997) (lf 466997)) (node (lf 729175) (lf 16845438984) (lf 729175) (lf 729175)) (node (lf 1711436585662906428) (lf 1044953871208480856) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 134155988795496) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 138546787303464) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 1130494775464869902) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 6789149491433807593480) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 6051207674188580175886) (lf 1543626759)) (node (lf 26941189316623) (lf 79170072051728) (lf 140751984590896) (lf 26941189316623)) (node (lf 110514274869385) (lf 954858784286212142) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 16846274670) (lf 15638257865) (lf 15638257865))) (node (node (lf 43432789794823) (lf 1134986279256612880) (lf 6789149498030877360148) (lf 43432789794823)) (node (lf 134702591025317) (lf 918821190502809630) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 8265060184905422045248) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329169461) (lf 130852286480432) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080563219) (lf 918829992434565166) (lf 118758396592166) (lf 2080563219)) (node (lf 417835) (lf 123151745122344) (lf 417835) (lf 417835)) (node (lf 761931) (lf 1130533257969762312) (lf 761931) (lf 761931)) (node (lf 17249050817) (lf 1099009161364930670) (lf 17249050817) (lf 17249050817))) (node (node (lf 125356406513826) (lf 954875276826345539) (lf 8707610890496253411364) (lf 125356406513826)) (node (lf 1597507) (lf 1135006070465789996) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1098963530759962638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 9076626821371245559816) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3342701) (lf 135249460641806) (lf 1122313)) (node (lf 855780147877691534) (lf 8264952072126085890064) (lf 8707755016679445807160) (lf 855780147877691534)) (node (lf 15772262603) (lf 7527172400960118521908) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 972867689868099620) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206178758790) (lf 954849988058832926) (lf 1153051256911921172) (lf 783713206178758790)) (node (lf 65424767508503) (lf 7527082316872943042590) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400518164) (lf 954873077803106376) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974935) (lf 1130534360702631992) (lf 974935) (lf 974935))) (node (node (lf 5972877333) (lf 98961818288163) (lf 2097200) (lf 5972877333)) (node (lf 2056347) (lf 1008905279020367912) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 747682759690207244) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 81372987424776) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652258) (lf 123151745400899) (lf 9002839860469435924516) (lf 1035927981531652258)) (node (lf 117111747322053) (lf 954873077803057196) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 882790749048438804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 1153052355618258952) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p36392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144a1f5443838619040fa54418c924dd2a1fc467082950f628480cea877097c0f9543984ba03faa1bc821285a07caa1ac049019d50ce1f1863d0a361092a18c00d003a18942838414a85f4cdc40e542d90a61f2aa15c573094150a62f986a2a84f4e94436542584c207caa11c5f30ddd50861f0861109de0feaa0fc07d26a5507627883faa837189428388a0a5f30fa497c54198c7a149c212541790a61e2aa0ac06d0129504e328832780e210ba192c32506da0c9a064c041022e0322a08c6190cc54e4e0e09392a813070ca04540f8f921e5e4488796a81b00440068170a81700340b954098c6a01940fa442987d610a2a03c46d012d0bce03b842c85df0bcc1b282eea80b1d5ca01d2df03594cd603e9334a8034ffc63e839517a14ffe1c58385070e2f7a0bcc179218e06248c24179830e0634866417582f200640ba53fda7fa4ffc8a68221230d4ffe112822d22894ff67cf8f9704463e429fdc1c9009607729fcc12b02a11bde2cd85510b991bce37b85e50de54fde2cf875d0ba14fd645387d5911a1f529f9c6d90db633ba0f2c62903c94fc605180c4a7df1b0431286f0a7db1a8c3574205877a0efc10253eb87760c7a9f4c12b02e521d6401887483af070401b824f03ad4f9e05180f48193028c06447158e621d92388c7110bda1c52986c197261a160a9f2c1cb0bab194c10245d38baa159c2e953e3917220061b0880f10014f8618488b30ff322643fc53df8b7e17329eec4e10d914f6e05180f6a77301749dc53d9876e0f4a9ebc01b0bfd4b16320842387c6108a94ad2950e4a1c8c9455295a52a1ca496253d587c601a421253d3855e0e02943c71b0e324a1a9e8c05102a54f3e0e5864f0bfd4f3607e8784a79704cc27353c9823e025a9e3c64f00de08029e2d3c515021b5c53d53c58db21b6c55c53c381121ef63de93c1913a1e1a3f0c8910fc14efe32e81f3277b03f4436483190a620c23eec89b0fb94eee9d2882aa7730f8c21188ad8112206e40d889b0f0920e645688af10714ede00c801f01ed4ed677187171dcd4ece22b843f1aad4ec678182bd1c194ebe0a593ad8dae38329d5c6d90dae2df29d4c4f7274f229441ec899107922861f48469008e1052362c5ff0e661b142c1477991421de442b85c4912f2294395877b8ef6225a1fcc3e107f1107e1f1841ea74b226c40d53a3a7464e948b0820722994e9610f821322814e8e8a19175041a45629d0c56f0b02128a9cfc2fd17094e760e081d6a73701b40485399868a290a39ec3910e791b0e39986c2a72f0f84303844907f14e563c887be8d871b0c2c15393857a182401d81d8a72304440859000a71f1bb43a640cf8256054a065c0cb001e033a9c2d3850b894e362d083ff09454e2e1d5816303594e261d780e1035d1ba637486e30bfd1d4e37f8752a70f0e5433d8740a70b0f249c1c85b10ba202a0ddc19703754e0629693310f691d3e2e284f303410f762d2874e82b71cc43a6874f0d82187c2ff415582aa00440ad43db8392011431382df03c502661ee836307b5025e04c800d012d1db602884108ed7002c3b6876aa6ff19b4241537d80f64d1a9bdc75926f34b7442a47a391321e8a9bbc61b081d4dd60e5831504054dce30481d6a6e3194436083190e254dbe15b8380a6db007c0b9536b825605da9b4c3e90392014c014536788ba4d726eec6210936105a440c89b1101376e6ee8ddb0b054d9631480530825205e4298816a6c722743de53618d821c4a9afc2b906994d76323935a8f87013c17381568eef1ddc3e140af833602ba215c3eb08554d6e1f5842ca6b3193432a8280a6a70fac9a95357a65237029a5c5bb18291ec69a587b0a6ab1a4414253538caa10b29a8c65304054d3e0e58204a69b04ac0b8534b915e21529a4c5a10a214d1e328843187d610c29a2c3eb0caa10c29a1c1cb0caa08129a0c8150f2322443c8533f87360f6243dc89110f54cf62ce84a2a677167c1ce93398e621d3a99bc89d10254cd632a820280130024000860d0cfe0fe443d889110292106457884090531e9c42b477d8efa20a23e9c8a30fa54cce9758856908f217442353318ef62112997c81710a61f02996c7f111321ea2995c813113a21ba994c197033603da61bc3a7076230da96cc5df25b221da993c6d907221cfa992c3cd11514c8e96e889ea6434bac98ac38f26294c7e1ba8288a63b07340e78380a6370f1c96a8758a63312042c153178e321c5c8d747838f061fd418453158b321b6439f5313a5fe0f1a988c8070f4f228c3d3530f87160e1c60241bd81e606f2986c13303754c2e40387ef91461fba984c3ed07de160a983c2a905914c1629a84dd09f54c0e0d0873f026e1b2c28953018b32068297fd2eb100d4bf63c188410a594bee2cc873ea5f3189420a48618f7603f644d87c481f703ec00b80fc901b22e41e287818f0220323b4c76910c2177a97bc75925eb09b4979c8b50fb322343ec52f18b7a1d623ebc8af0fad4bbe0958028a5db065c0de52eb91462282974c06b01ed4b9e0d792e5900a4b8e45787b0a5c306bc96fc8b70f6f21743db52dd915e22b296dc39907a54b6644d8860a5af0f2496ac8ad115e20123d6c3a307120a341e480b710161dfe0d183cd8efe1eb21e5c3cd06aa0f2a969c58d07120682968c5b1074a06b2967c47f09414b36338837b0b05) (ReplayFast.packedGroup 6 0x16fc0dc54f5a296147488352f98a1a4be2a79c071085550ee52484c3149d4efea1d8071277d53c673d8e7d0b0553bea0a93c980824f22a76c48d07f153ae1fc85d7084542168438435210953a699594dca77b4ef4a6e537f814e125c9bf54e7a9ba181c01e886f266e0feaa72c2f526d5538e3198422a9c3018412f863503e5537e4188872a9bb181c32e54dba11210fc84354cfa112112484254c18c66108ca4ed3bb09ad5226a169442a8df12349cb543b88564efaa1bc2e50a1d5076320825f1147228c96254198c42104aa07c3bb06414efe8a6843f22914e3e8a5843d22914dcea6c864104be228a966c76301314a1e1de91dd8b7e4bb2845c4b30962422a457c0e3281e07ca451c8230f9a07ca44ec89d23e2083c8ee489d842e08a48ea489b8c9e080244cc2f502e91d3e2c6874e912301e4a67488d80d64d6a3ccc0610f31221e31a93be90d7180ca6048698c7250da433c6392939219639a92cc90bb015ca1d485b80ca51ba429c3e3283121460349488909f1c5c943484d83824dca425c731271d1d4e2da875283b707040ed41d5838207520ecc1c103b10fd61f083f487ef0f841fb43fd87c20ff20fbc1c303ed07be0e181ee884b0f8c21241f3838607ca0f8c1c303e106f61df81bc88430f8c210442787c6109a407c44d28391ee640787b88f5f203c3d747ff90ba1ffa401c85d10b51f3e40187ce8eeb200c3ba47e590061f923c6c8030f191fa642987e88ee7214c3b9482190a620823c9c8530f25209e44688268f3b22343ce47f191321fc23fec8a30ff91f9e45187e6904b22bc41247f5915e1fd23b8c8870ee111f6448847c846b224411a482f912220ba3c7c89d0f1d1d9e44d87668bbf21ac2ef484990d2177a41bc8670bbd20d643285de8acb21442b24833909a1592412c8490ac91ffe42785648ffb212c2b244df906e137a3f5c83309bd1fa641a84de88fb209423e43618ffe0d823f3c7fd06c10ab63f482ac8f9f1fac15647718fce0ab211ac7cf0469002e3b8800a8edf1dbc00547678ece002a3b9c77300151dd63ba800aa9b3190403484b30845535e3268428a917018ca45544380d2510aa09c3eb28250bce1f582f2840b072c10241e5839207929e3c1cb278d4f7639993dc83af183c0eb53cb87de4f2a962c06925894dfe1f6937e87bb1cc41ee53898b764e229c9c22327251db61f4876c9bbb0fa46ee537787d24dda09ac19902691b2639986c88477073411d4201839608020ffc1cb03fd120e1f6848283c707240f141df8392077a0f0c1c903c107f60e581fc88230fa4208441787d2105a338c7350ce11d36398874c8e971cc43a547498e621d22273c3ef09cd07760e481dc8373065c0dc41bf832e06fa0dbc197036d1d463988750a5f70e5c97d441387d2104a207c3e9081d4d4603c9350a9ab1944217544180f251029a1c07d26854d961f49364a9a7018c0349082a9a30dd41b78320a99f072c0ba80ef03f95336073802885ab0b541c054cb88be4d6aa64c0710861507601e941ca98f054400f80c4a77f084c9df545f8c9a4d6a13cc62128bd080e03781cb278e193c139827904050b661e882d8a98b0ae40ab54c380de51423e6c8030f995306114865ca97f12042534203840652f61878380a977192c38653bf838609849df54b9a77a1972a5bc04708d25052a5ac177003e03e2a59c08f001e03e29a8c1cb063a4d42a58d4270cb952be18b8350a95b072c18b865303fd51460e594509077228c41d541d87c2181ca0e54aba6220f0aa51c3e3294552a6329831726c1529e03d9344a94b01f49a243fb87c20fea0fac1c303e950de0e1948b04ce50da2eac07903960c742ea544d8c3e513299ac1cb2669528e28e8424a84b070ca1248458aca211444c884ca66b0c5499a543b8c6a50eaa50c0770861527e303862f0cb9502608680888f8b226c3e29408a8a3194ca2854478d82222e329870c90eb1e3443a865c8fc721d43c6478b8f160a8442987e2910701eca2345038a06160a217c3eb00f610ba431c5df1106227443148858b42144a193c64707d60c9a3ccc25f0c82070c1f184b9293a221444588911006207c3e48799084e07dc0b580e4a93b12e4a4dc6650d3921e644e88788f2b226c3ca549991222212a4bc24b0c1a1244a3354958fba0a82a49c0ff04ba0a82a3dc1c328f552460218094a91f1a743e68803111550fe30d943ea91b08dc13f543f8a1250fa3fdc8af0ff60d82a1dc1c3042250eaa45c6390972108aa44c2fb288510b61f5864708ca10b2a43c1cb26691466021808e8a2b14542b48518a90b19149b0441587d21052a41c4232903038c3cb881ea8ff0dd413f547d8bfe08e434f8284a8f707cc15287dd8fba1f12a3cc36704fd51de33185e50e1951d6324947388d6515aa38c31902ed51be2ed85d705f607d2a2fc3e9009a517a16cc2d906a551b618c8174a8d70b841a9546985b20b3c1c054678cca19faa32c2e102a9518e2f785f10051518612e80f8a85b50b4410545f893e104a24ec49d092e160aa2ec89d10c6177aa2dc1cb04055166323845d28af186c3315455803e0332a29c2610d39514618b8202a89f0f8401983faa87f0fa4a1f544d8d821d14377544b8f4e1eca9e0c2390701204e9e08812a89300cca10463f838618fc18281f4a88f191c1f5846108595116360870ca87f)) (q (ReplayFast.packedGroup 6 0xc8aac7c61d03bd56360ef81dd0bc244b600682009f1f01ec2154f8da25a3e3c03480671f193e3e8968fc100ca3e3a896c05900b60174896558b8c2a54b2ac4c04503c1561e2328094a5df01cc97755858c8207caac1d52d021a4f0aac0c0a3019955fe03a94e88f87142c3e1557d806204349e19564aaf718d4abcc6090cb955de03b945eaaeb0b740aa55738246291a892c4f52249539603a94e4aae3012c0f0542fa85e4b12aadc6292ab555463e58433282e0222a62c04f2aa1515630a94c482b351540ac556f8242032aab6c62900a607829bac07926e955ae00c8150aad3013cab3c62705ce078a208c04d0821421e22d9086aacb1824a9655638c52014c20b55618c661114018955f8c1221d2aaec6090c5e547ca96535388b64d4aaadc05308295566016862f021e21d643a8088aaaf12141fc54b18c5e12c4a58555580a6545297cc05125f1554e12382a0a84b18eca1255518c3a553e16e81e2aa9b18541fc54ed8c2a53b2aa5c639005a043c25893b8aa9311fc3385547855e0c8aaa2c2fb1709550e323845d28215506044953fa79a07caa9ec64708c2198aa9dc6490cc554e632a8200aa6f0b5c0ee553580de0252a99c43f0cb954c62468b9aa96352c4211552f87f24cac32e546180d6045c0519460aa5b00dc123939caa5711b40229414aa53019417d81f4aa4f20f441955258c4e078aa91c2af07760c8aa90c0452a29547e9b1886f0cb9547632a94caa98312cca60551b8ae2173215ec03f0c2a546415e88190eee0762a8cc4f107f5545e10f844d0c2a4e7499783faaa2b18740f0551380da023aa85c04503b9540e038842ca9eb0cac19282fb171153be01f86090cba21bc99b83f9090a0322a62c03f07f6076427494c4a24718d489144ab8c6a08640f944a5894a15ac25551fb81fa5184a21801f23f553ae320806904c212c445154618c8201a407e946103e54226319843f0846207c9d2882f10da4222a74c27b0c9e4d3aa66c12b299a4fa2a72c27b1135536ea748b28a99f0ef419145058c6621bc4369337274a4e5c26084228a07141428154a380ce528a072c0e520d519ae335941ca9170ed41ea547d8072123443353738b8a1ff442b486789a620b44159337274a53aa3e2c0632916098ca4044278ca6080215bc2b727b90b6611c85fe81cb0394037842708664dcc259806328fa530c71c8e3b22aa18f4211881f29321f1423686492882452c100910704ba05fc8ab90c105b2080c355915110ce453a3e2c4b300c610cca6191550c7a108c40e9337229a1f1438b914b22a611a48a386072a2653042e1855309d2142c1fd803d218151f69b984b30832039403781cb084e4514a67846d0c92452c100945b0e4e1c841dd915322aa1864360935128fa53d44fd54cfa28a453438f872522aa511c8a95485a85e522aa37c50d082d5076052823aa6e74dcc8a447c58f8a45329b9c0e526e301bc9a247c5a6e61c74a619154834f083c42840e5a0d64504a8987c5084e10cc0d3846d08d6450c8a3914b00c6536441187cd0c82097c0fb82f50966207c3cb80e501c6000c40e93372842441c182941c834f109c21987c5228647ac109914c81cb069c0725341a9ee2ca2890c60d013a00e412580bf26820fe23e2d141084e1f1423291488f8b109c3e2914b08c645223e2c427086614cc9b9937108de01c49d1914d0c6a1c7439191210f8a538407e886d29ba451a0d3c1a7113207daa0ed155290a454aa09c4e9007a0fea9e4c48b272d4ef6a7b84d2a6e745343949144a6e3109c22f9148a6c30b842875207904a1e921ebc3b707ad48163268430a3ef0c1428f8b88a3d701849b947c58c6a47ac8fb91f529ba19449b0886d05ea1f12891d3bd29c1448631a80610e3a1c8c89186070cba21bc436933701fa203ca7081f521b253948905123a246481c9b89204a77f167425051fb85ea05da213d3bf084d449e04a8041023d420e0a68134965300e4a374427a0d6420ca778427220e12cc59451258c220fea841d083064e4522658cb0b165a058c6594b0b82d205945854b299a0205a40b28cb12a162ca2841d08320d5423e99583f4a11b05a421250878a121052841d4ef084e53cc84393a32106542c842508989a61974242941ca10f44942599126a10b2e840b28ac8a1072e840b48b848f33097c0f944278f32109c841806f26a6421482fc0470129109ea77879920be47ec0329089064e421c84286410c36540424280970202543c2ab9473211e170c32185272116109c9dd84d4a113536c84494cf2826506c847871721191e663cc93bf80de4f2404a511f86c60ca23b7c76f01c51e6604b8101277e53cc8fd94ef0aae170ca8a911f2282025c08f81012a06450ca3982790c86453c3cc9150aa03011c894c61b0825447e03184b32a02447c023861b28e61904209950f0c861214895912909aa099c41580fd274a07dc3858426aa2b53cc8a455138216450aa88c5730ba1543e3228662aa1b0ee40db541d8c02104a893d11f00c24494893912104265072a85c3bd036d53d6a7a9148a8ef1914a3b550998b205ac617538f8c8a51128fdd4f3271d227644e91fb23ae084c8f4550789ea33e2a82c5d707f1540e8a48435228d5406892843522451dbe3cb876ea9ff1684a7ec51129f715e425154f98ae61732a7bc82f10291ee63dc85648373) (q (ReplayFast.packedGroup 6 0x5a7ab4ec19b03324da4b4e8088ad37367c78b824b2d2500260cd819926d25a6c004569d8f0e1e2499b87e10542092c6c5860d2cf60fe2004c059033606649b481972d3a05cc00456a19c02061c77840098cca35d4712824b09220022b4ec05900ba38247998e2f030e4cd477e569b80ba10ccb4f969d2d363ccab4fc4332d36363ab4ec24b05421f7c43c94971e125a6e32a82f2ad33366c6bd8e8b021a0a843ef8879292e39dcb4bc0511bde55660cc8197030e05ec7398e15062a05c25e3d559178e38e23d8c5b10f613a1e0288dee978f2f1caac8e872cfa087410f82010c92356a743ce872ab239746cd81d70f7e1f84b4a819b032e03fc6da4e87978e556472e8d9b1af634c410e8e86ad2335c40bd8d749d0f066c0cb8e87169d2f1e6bb856f0b02375c02384a92ab239743328d9b178e5a4430781d70f7e21ecb3d867ead2b098c08182a0ad23011cb498e76978f011c5e396911ced2f1e023821f040e2f1c2488f0f2ce63a8ab49c49116b15a3e07f8ddaaab3556472e56738c920802aacc56f0b02066c0cc93690952375c02286652ab234c4b478d7f040218b43248d97045659cab47c2112d1d556612595592d2312445e3cbc70d36301aaacc24b1aa25a4475182010caa19247848f0f00ba1114301822b2ab15a461308211169d1f76130863b00b60a843ee81f2ad1f066c0cb82610c76016c0f987c929321a7407f84b51add59de3f194dc9d0f098c07f8d6e9b373a1cb3b8d9a9d0f091c1258e86ad1b5a34131825f1d6d5a362c085770ade15f46de82611bb53b6e0cd819701fd375e2c0856f1bae3b6c6c19689094e39bc127848f2d095a2e751825f1b915a260cc819b2d113ace6bf8207042635eca8a8d969baf375c0cc819b1d66092412596891af555060cd819701fe4ca412e81012a813ace6eb85810ade3acc254967b2d095a260f081c90bce00a2b43c3a5078d5a160cc819b127224ec01456798332066c484890b00513aceb3c819903360fa49b480291d662424b41cf1308d659f6b3e8207043a3512b3ece6b04223502789cf13043e084c7354f139d06081c7574eb3833606641f480290bd216042b78f129baf59e40cc819b1b363acc6eb802903923a1c1238f2f840e2422789c4a70825375eb3c8eb31b36066c0cb83e907d63c4c79780390c8201a4b3e8e87048e1854103939d1bae1eeab3ec5e703c1375e07e879903e650e46eb56798b0206642b7819b039600a41f485e7095259e46cd967d03c23a1ab40c60710e959f61f48f13048e123449d56798ade16041f484a92cfa59e2b3fc21f2a3e2132b3ec56f0b020fa42548249127659ee247848b1b1559e62f396790496123c49d567983c235eab3bc2491af559d60809328ace7066c0cc93691b1601140278d311ae21144a7384f51b46189c0c3966f1b0d59c60b281aa9097168c1ce884aacdf0b7c0ef566d817a068ab35c6a126b51a0e34186890bfd59a6310861f0a1d599e0e681cb04fd59962c695caacc708dc142566187d20fb4250565f8d0e1a042ff565d8dca1bac2ff565b8b5e580c9bc85c4acb311dc23886470861595e2c6964eacab0ef40b781b6aca71a2c25456518b1a593c41485c48f6306bc12dc7b10b89095612d835904a9593e1c980b7034559362f085eb0d1e1abab25c0b101a2047a243c66909050a1e2b1848709f10a0e143836f0505592634584a0abfb16dcafe56478df20c82a68d4d10501591637f9614ac87210c97595c2ac831a6c136563fa5aa1d5ab1ec6d90db6341299cc59f26714bd634d92f50eb507fe32981feac770e6cb1cc76107b158de03a81fca5e30ecc9785635871a074c19e82caabbf04dcaef53398ec24ce2b19c2e10de158c60fc834e847b08f4162534d862a01e49a6562f873256cab16c6d92c571bfcb14c89725f5589e37f96258e5656ec3ab56238eb64b7c0d8535581a24d52b10c62303bd1f6e3db87daac37586c99281a4ac3f1b6416542c786be0b1a39ec6d90e7958760ef86270c461d42b0dc67b0b2a1d0a9c3c595270d58661af823d058d585e1ad82c8ac2b137429a852cac271a443ac561183f24faab07c3a72bcf16d4af3560d8d964beab05c6ff2c130e9c3ab56079156570ab02c8470a59580e2d795aaac031c0439555ff89ba14d437f84fb10721d5aafec3b32bcd57ee2ce85ccabf315cc25355f78c421052afac5bd2b55567e2c8872b2b3e1cfaaf9d2ff0e8157c603a8284abdf138c09a55ed84164882af5c7af107d57a63ae85d2abcf1bfc3ab55e5913e4c9aaf1c62303c557861cb85990ce61d02aefc6cb05d932ce37f870119655776a7c84a6abb70e5c3a055d980ea00a2aebc6d70db2320aaeac06b01fd4f8e38582a927c5574e1cd95b2ab4f0efcad355d187664b843ab55cf8ca210a2ae6c69b0eb1572e0a081a0ab934bac99355c781620692ae2c5910dae1cfaae1c6d725f557061f881370a2156fe423875aab7b1cacaddc77b116556e626e875b2b6f1ffc45b55b5907a13da9f1d3e30eb556ce1db83d8ab630edc14255af8e161d5aad6c5b92b570eb43808756ab53052c0d255a781de4772ad2c59b0b9d568e0778284ab4319240ff559f8ef62292423c847116d567631381deab372294accc77b0e5d565e1c89327028222a41e681a0ab2b1e9c3d052db876a0d2496d5593809e0772ac8c15d0df2) (ReplayFast.packedGroup 6 0x372415188649ad30024720880f1a7a056c0898d691c7200247208d3d101e056c1f58199033607249b48029009e35d46ff91211c6705ec7124da38be61a3a6bac22b1aea21bc99b8b289aeb537431684309ad308ac12395652afa1efc02b80590fc20a8412e91211db636c20adc1130456364c71983eb1d1e35ec30480311aea1e1ca0b933726c621cc0ec957b1afe072c0ad865d1b1618bc22d945f1b3d056e11582b91af600c430483690ade0feca4f94dd09d21b6c6cf862d0c62368c33386a71ad2056c3794d75811201646ba4e8f845638cc1f5819903360724014804f1ae205ec6bad1211ae938ce0cc819b1b1e38cc319805d26d2362c01996809c6735ec6c78ddf80ba55826d5c08900ba39323e2c4b90f89369e03194829acb087cab24d4d880600a2407ce41001206640cd880f1a9a34c46a893691a82087caae8d610d4e35b26a6ce41045614cc004819903361ca4391871d1a9a4da46b48d651b463c04747957d2aba016c02b8f5f1d76377c18b94e89ad308ac6d38e932afa557402d80571ec63afc2768de29acb066c0cc936907d208ac6b2944d1b563a5cabe955d00b63b0a6b2c50d1ad235947834d698a1a1b040cd819926d218841b483770e8a1bc41748d658332065c0c181891bd20c640b84d4d8ade15f47768f1b1e4638cc78f480f8a66390400483f10e521c8c38e8d4d0456203a6a6c56f0afa35346b28d6d1ad238ce30f944d0d821d14b198510901f002472087291ed6203c99b886f29ba390400487291ed6203c99b886f293e1c7439183f10a6619642b7857d0c6618d479e850f2cd2144479c8e331ec63d9c77e86c10e8a58ca79ccf39288e3a9a79ec009266a3cf4719c5330d4e11dc7b794d51c653dae019871d0e46181c3c39417266e21cc1fd949f09d24cd4b3b86330c6a3cf41f586a71ede3b0c7b553359ec63d9ca268f5e9c6f01742124e33830638da407c22b0066181c40783fb284213a47229335021a0224719805b1d7651946f94e339c664cd66b894651b4538ce0cb810d0112060c02e9335269a05541708e32a66b380499a8de8ad2f066402781529d87187c360944d1ece3b0cb49c667279d3cf679c8f3d289a3cdab3ac20d1cdd550e299936102fe37da9b0c1990ade15f40a9936102a1518e18b870ea24306640cb81729dd3181c3048ecb00a639ba6f7c22d044a3b1caa78e6e9baf06640cd94629a7717ac3474bc78d563ba2004c0091c8124de088848d14b91f9652d80b917f500260048e5883af027408180be8013375c00487e51a7a075c0238e490ade160402384a900860114125860d0922076c6f7811114ba02345ac8bfb040e10d46f98e010c9e59ac10041db83b602340888a5c83b724dc5fd804500562d640a0814307fa20643bb865b03b63a0a49bc047008a010c49b8643282124de1b4856f06ee15f4178851717aa052c60441d7805616042b78d31008e011402184a91b16366c6bd89371b2e190c0eb967b178e11b4a084bc79ae2362c2b7857d1b2614442788c0883af35c46bd8d8b06d215bc1bb857d1b460bc428b81d6926f087c42687c1102e4f223f2c7e51aed21fe02e819b032e03fc13d8d7f04221904aa0487d80ba180c11584450c6621d2432cf0f1d4608ac43247e5891e16042b784a7021a092c03f87e490cb016c31a95408fcb048c52e47938882115479346c987f21ade409808889db066c0cb82a384f603fa04fc491224100266eb8013002a0dec2c0857706e215bc1bb857d10ca2f1c14080090546087411582270d6e027c7458f4d09da3bf235bc3770afa35ec6cb8d8709db187432494510d91027e2b785811bae15dc2be886506f60dc45e3828100120a8c10e822b044e13b425482850056004c00a810d0d6e59ec1258a5d013e4d14784409f8496065c56f860d292e21f443f8793102e1f9404f83fc8d6f1adc787860d292e124421d887790fa205c1fc46b78c720f8c12586650c9234ec7398eed0c3a1834a4b84910bfe21dc49b86b70ed134ee32483770afa5104a288d3b0c3a1b262ff966f0d9134ee73b8e151d2612442938c0a89db014cb4b42a380120dec1b88bc7050215bc2bb85810afa21946eb8013002a0ddc72e96751a62092c15183f12d26087c10d8d5b1a9a192430d944128a217fc69d8d690d92550c6aa85270962304a151d6751a62092c1bd8dd706e22f1c1428e5d005616042b7819b032e12a46a8860d292e124443e887f15be1e4c40b87e507fa03dc04fc59301a2097408080bf0546301c04f83a5071216ec0d787b30f4e1ff427681a0aceb375c72e85810ade011c02284a91b3659d4046967b180e1abc9ae84b11c9959d60cd819706f60dc45e380f70509075e27a82c317b100261bd8371178e0a1412e8dd70336065c004969b005659d40eb8d31008e01146c58d9b1af61834150939d2d334d8c3ef41d784960a843ef887926c6525c0eb9693ad26014c0238d40ad2735440228e76aceb16042b78d9f1ac2092c02384a92d263c5a004c37b06e22f1c140825d1bae00ac0048d9b2d32183c9ce87bf0fc20a841bd83712cea0a12004c37b06e22f1c14082851bae16040cc856f0336065c9b484a900125a6e08080f68013013c0cd819926d20974015819700125a6cb4e969f04960a843ef8879292e37fc0bd81872d4b389477696a3862a5032b4fcd8b0876)))) (q (q (ReplayFast.packedGroup 6 0x12f4720811302b63dbc3b580090b020dec0cc857706e215bc2be819b032e0fa49b486a5127a1e2ca788f33043a091c4e084b50fbe37349b180ff03aa0a040e5802902820144700478b8b0215dc2b7857d0336065c02e84b109663a2c6ed821d048e03fc044825d0f1524f64a28d8e915b06640cd88ad26d235a23c9c5db1ede1e4c6c784411c82044c004815b0ed624f431c8f66927b4ee4108821d044e35fc6bd8d87298a5104b4847938bb604f4720815b1ede1dac004848d0f263c2422086a51e2e552c108821d044e3a8c73b8eed298a51046e247938bb639040ad8f6f0ed600240cd819926d216042bb856f0afa1e4ca78821d048e2d6a3c9c6ab033606649b484410f26091c74b4793833606649b483e90aee15bc49e8bfd0052119c2038b5b0b96304410e8c150a8239fa3c7c4350072134ca3e882d000e02fe3c780be827b04f42edce411ede056c7b5876a827b0024720815b1ede1dac2c081990aee15bc2be819b022604f4220844b0f26363c784943f26d23804a78821d048e176c4e086a51e6527060cd81972d2a0a84a1c8dcc8bb700b43ef93630282075209ece41022600240ad8f6f0ed606640cd813d1b1e01742ed821d1af64da46b48d8b0d4a219c4a2c4b11b3d176e02e8e410332066c2ed8d7b26d235a46c580890f0e1e2499b882f07f238842eb8d9f277221fe259887f1add176e02e8009006202243c4882f1c423d9a09ec13d1c82176c10e8199033624245ac890b16ae35349d045db827a39040ad8f6f0ed600242c081990aee15bc2be819b0bb653c44e0967d1aa2072ca2094511c2a3a4c2938945181655640148e8727412706aa58ef68bb704f4720815b1ede1dac2c081990ade066c9b484a30bb62d6410882271d1e3a9a2edc5810ade066c0cc9369094604f40168e410226056c7b7876b00ba176c40e8823266e1e3c3c681d7011208441138c070962214c1fb84e902865a5c4e048539e2e214c6e449c19c5e37cca728dae8bb701742c0856f033606649b484a3027a00b4720811302b63dbc3b580090bb6089c04487890fc216042b784a31c82066c0cb8a4729260472429d4e51d45176e02e819b03324da401685db10a6270471292c5084654147514e25896212cc352858106f615dc1b8856f0afa066c0cb82812d1d2706a62805d033606649b494410d4a3714a3e84b1138137167198dfe90a7531402e819b03324da440c878d0112084474f944128a2371471288531e3d3a7e0cc81971be605ec0b98e189b8b0174a20886709621a944e0cf391c5d176e02e819b03324da40168eed16b2084474f85db105a270440a879103ae3714a728efd1c4312c426949c1833606649b48eed032e0fdc27496971bf605cc0bd8e208bb74cdc3c783f903ae175c6e2842329ca12c477e413d805a3904089800902b63dbc3b58617048e27043c387850f124cdc9d2882f027a176c352819b03324da4b44804f266a134c2588ef11e123804b3791251e6d4cd678b8e2f1dfa4494b378f5e8bb716042bb856f0afa53c4739805d0bb65104a288e1510a63a4a2edc05d2cfa176a09ec9c10f0e3904123802d0012056c7b7876b044e4cd49b3954b027a3bda2edce6b29b21904aa08db8827b552c1f19337005a06640cd93690d4a3c5c1fc85db0c223d7cab4813d1c114d9e99b82470332066c73d93691e120f841fc85db0c223cdcab48e01027b02cc09e53359c82089c0898f6f0b0206642b7819b00ba39ec9b484a32ae52706720824702b63dbc3b589c100ba016c02c8ea71cf6389cb449441009e5a824e0ce41048e00b4089815b1ede1dac0448211044e27047538e7b1d1f3bc4a2094c51c4e05ec70049c19c82089c0898e8f09a620ac9d284230c72270277bc6a51d153a3e720822709622706720824702b63dbc3b580090d4a2704717ce8b1dfa531470449c182f606640cb86a502e638ba3b5c581033215bc0cd81971b2e356c795802d022611041f1805d266a4d9c1238e8303924da425184731e1e27044e380b30052013c701813d0f0e0224108822702f63abc7478ef6827b4cdc3b5813d07ed4d9e6cb8d5b1e56044c99a84410b0206642b7819b26ce3a0c9b484a308e62fea9b3d33500ba1104016819b032e0874aa580892b063d343c385d70f1e075c6e9954101fe09ec757533580ba110401681990336065c2468f0f26d23a0c10e82470112560c3c485d70fc24ee425994931ba53dbe0ad8e550012185c9b3953d2cb24d727b5c0091adb1aac6b64f678d4a367a79ec6a500113ce60bd8e2e9e47554c73b4f079d4639ac246824717f53b0e1138ef69d1f5a8c7154d7585023b6a6b4c02d0066362a6b0c36906e20f4a6aac6392771354610e82271ce534d69ca80be915b00c40168d7a82b722b40ad84331a6a10fca2f8d549a6b115c0ad48ad82b606640cd88ad26d234c622b84491aa122b60ad8e410336065c22b8d311ac23504123821f2aca04443df87e12d2a0a8469a825d024603d2407c8ad1c6d0a8eabb811c82b7390469e822b101e00240cd81970226056c0168d69054635d4319805d1bbe4ee425884b31d1636e4aa080ff04f639aa6bac22b0b0215dc2b7857d29e255f4aae805b00ae3ccc75394e51b9921967848ddf1ced0a8e0168113045619642c081990ade066c0cb9369094611cca988f090c664ee4aa584b31e2e) (q (ReplayFast.packedGroup 6 0x367e97283c69b2f065c09180fa9b173b5c2228ece9b0f2e745b380e1159135fe25a84b31e6535ee03e95389aef10fca604d759aea3a6c1158eae9aeb084410c8ed68afb1a9c7334577832e288c2c0837b0aee0dc42b7857d050a292451e80e11b82376cb4684b100fa37326b8c5bd2bea4b7c9c54d699aca291eb4c82a09383097c5a7495f8882552a49ec261292a509249bc0091c8235dc081810d1b6a01ac69e41d5807e18540ea958a90a7179c2f480288f274b6ca2d41db8c6653720ead32f07f104f66b286092a3d002609e81d5039635440ed89370012176e21f84491e11002649b81db03aa176c327820104ba39046bb81110d2204f40e58d5103ce002478488530c66018c04e84b3290500260cd819903aa072c00480291c82176ca728d77022216042b7813d1aa2128c246811f119d002649b8e4103b600240ea85810ade04f40e58d510946176c35294e51aee04440228793091a2ca440a8819105e1ddc2698d651b7212cc73d49379c82076c00481d50b0215bc09e81cb1aa2128c2ed864f0d4a08046bb81110332066c1f58029008a24dc3c98b2910321ddc6b28e388f2701143c98d71148e2d5a49bc4332cd5076e00481d50b0215bc09e81cb1aa2128c2ed86a529ca39046bb81110332066c787848d126e0fac014804500863a0c70182470c2a076a49bcdd31aa23c3c0cc819b1e5610d425989dd19ee2a9c04680288ed70f041a945db9c8204f40ea85db0ed6072c6a8837b03320dc40cd8197126e01146eb802904020a1407b810107d6257a49bce41027a07542ed876b0b0215bc0e58d51094600246b4802b008624f432a953904ba27040888d75126e02349ad4d759e1e39dc6b88f232d3235924e0cd971b1611244e0493d8b0215bc251893d180e2d6c6b8848d1af6087c6cb4d719e1e087c73b493d927a35bc2468937011a2fec21a84491e5535be78484b11e2d35a60cc819b00525a142f385f50d1e24fc35984bf0eba25323b5c76b13b70114b44476b839635443c9876b0892365c1238e828ed7072c3b5934512b527066bd8d971b3e35c430a821f0c5e539ca4f886f26c6258e0a581d88ed735443c98199033610643b58d7b1b2e367c49e8615043e24745ce94b10052018c04693291add1dae0888247091a3a0c74593411c41176e09e8e410bb654843b547938f26362a2edc37b06e20754324813d04020a140e58d510336065c2ed80f70202257e6bb8e4d1cba3924456c4b10f1f12343c7478b9c72086c72245db88ca22320eac1d50bb61e2a3b5c8ad1aed176e0ea876b027a176c726894588be55da2edce41027a176c79e85810ade128c6bb8e491caa11244a2495b8b0215dc2b7857d1b1e091ca7841d58bb604f4720800912c60754b4686a51e26256c123895f1aca1f0440b89c116525a2a4e0c0472cf1257e6e9825f1d5d256e735825f1b710756720896306e20dec13f876b0bb604f40ea85f11256091c05e8e7b12be532c9d041d59c82258c088837106f609fc3b585db027a06640cd8d5113820754219802912b63c4c5a782471cee1124741495b8b0215dc2b7857d12b64d744ed4d518332066c1f4804700512706720896302220dc41bd827f0ed6176c09e8581033215dc2b7857d0336128c0ea802913823c4c6a8846513b7276c7534d519e2616042bb856f0afa4d7478389db840e53c24e0ca4716cd258e1b8837b04fe1dac2ed813d1c82363c6bf8d6f1af6081c085825f07d606640cd895b121a00a24adc5810ade011c2518a3d011a2dac5b384bd16d11dae2ed8e4106f60dc44e0827f0ed635fc6b78d7b040e2136259825f16d51dae1b8837b138209fc2c0876b0bb604f472080090ade21344ad84a31aa212344b189db048e2fec046893693b7044473594d31b721904259809d04be520a4b1c199033600a4b42896313b5256e1b8837b04fe21340cc819b008e375c01485f712b61a8cb464963848e12cc6dc495b92b65a0c486484d8332066c21a8d51008e00a442686a52d1a24ac4b182472115354673b8dc91d46091c259825f179127062ed813d1c8216042b78d770f163cf44e084a3128a10fc21a8f0e928b3c4c0888945148e54c47244d4d953602f452d4a47811a291c05e8a3a928b3c4c4a249c19e26011c4a2ce39048e59e2456c2471c7121361b48377086610fc21e95f71d063cfc2838509048e3d4470182f1058624b23c5c37b06e235d23b5c3690bb63904004857706e215bc1f480150ed6362c6bf8d7b1d6610d40348641007e53ac6cf86a50d4e365ca6e886f10da4cdc9b180fd274a4e5c42681f3258a0a3425f83d90ba226ea3b5c76b06f6176c00485810ade0fa425180151c820dc476d82810d4a3c4cb3c878b0f27091c73b478b891a24623b5c37b0bb600242c0856f07d2128c720837104fe1dac3c5968d0d4a3c4c3c98eaf1d4621fe319843f29b51e4e320825f1b9210d46e9821329b51e2e4b08965091a12cc6e4476b9afe35bc259825f12c9176e0cd819926d216042b784a3039204f4022802903aa39046bb819b03320724022802926d239242b7857d091a10d44e389191c7a084c1078e551c8a11b4a6285111ca237ac27889e083ab0fac726415b857e2d4209ec5db115a04f4720815b1ede1dac0048793097a07543c5848d1b1e21fc49e478b9e1212c43528f1683ab04f42ed88ad0f26) (ReplayFast.packedGroup 6 0x340268d45009601241f5878b1cb235b473b8dff1b92182402b80890f0e505c9b1887303b2197416186310c5e3c6c78f8d511e2d35b60068d4500fe1e2c6b69397090a55ba6b6c19710324cdc3c6886f0112537402b80590c6236c46f1831d2819354633386c10c3e4f3a6a2c1970202044c08493db1b8121a642e800d10d20404089810926ad21a642e800d0f8a1e2c434808900b601648908e1890d315f442e804b0092013400987c50a0a1e2ca0b887310d2351402d8e8e9a8b505c4398787266e0fac3c58e591d4635446f986670c9a4494a6e8ebb0c62187c75f86c10bfd21a673b8e6b10cb181c31a865c90bb1f1428283eb0afa1e2c72c819903363c3c6b78485093e21a44328d7501121e1c3c2933701fa35b49cb8e771d46072442e802900ee35126bac1990336015402d8029039239aa432c57d0f8a35bc434850507d63c3c3c58d7510c921a60cd88689aeb396424f84850f161e1ca0b933710e64e5cabd8ea29adf365c2be48658112016c71e47c58afa35bc72c45058afa39643e2850510ca35be01580331b2e127c724486982020312432c8650f16044c43487871b5521a60cd933710d239249cb8485019921a672c819b1b1521963c5800d009a01240258865090a030c43493371ab63c2473b81131bbd21a64348199032e1e1c0448107265205cc6d7817b1b6121a60cd819700ba016c02b8ea71b9a09ec07a486580960124026878b032e032c08088650f0e022402e805b00b238047538e27030e5a8c77848658f1621949b193370f16181c1fd88691c02258c73d48698f160174044941710e63712282c78b1cb2066c767805d0c66141443480890f0e505c99b88731ada0334774865c9adb121424f93971d9521a60cd8d6c8a0b017472c819b020214140158033018e127c76545058202066c062804d1d9618cc3c5850529b91f162be87c50202044c7678edf00ba21a45e3c19b018921a63c58ee929611f162be878b0332065c4348bc70f8a35bc7998d75293e181c4378873266e505c1fd808909d2015402c8e2702e20c547788187286a38026bace591e1201346ba4d6f8f16396402e863327720224a0b88730962374c6b78dc58c6637126e9c6330f16013478b8dc58c0e54ca6cbc19b01991f160e5878b1cb206640cd80010056000c019802f1ade35d43e28d4500ea00a41f488651bfe559c78d8605296135d60cd8d8b1e1135be0cd8d8b1e2d35160cd8d8b1b912f1e434857d0f1639640cd8ecf1dbe18cc5e38d451adb00ac6cb4bc79d9e072c03a8d750332066c015803300520fa476548698afa1e2c72c819b178e016c31a8d6d1d9e3b7c4348dc11ade37149dc8d9780663b2c6c5c49f019935be02d800d005655026b6cbc70afa397431a805b0f1639640cd8261284a221c3e487cb0bb2181ca4c94170d3a022401580cd093e35ba5e3c57d0f1639647538ddf1a9239aa2bec57d178e35b26bacdc5277135b6004837b06e201d4140807f1b2d356e30383f88afb01fc2be4d459b163b3c6e08ed71dbe18bc25c93b88afb24dc6a280088aef15f42bb4d519d5e3adca4f8ea29a8b1e2c08e8577178f15f472c478b9cb22f1c3c58d751bde3524004807d178e1e2c6f78d49001235446ba807500f20dec1b88d5b04563cac7158dd31bee35b46a282851e9a3d541318f389bef12cc7954d5b978e1e2c6ba8def1a92002403c8d5a9bdf37bc76b82251cdd37be115821d1d051e2e3c58d3c9adb2f1c6ba864f1aa24dd46ad822b043a38ac74186231a92002400681e305ba05ec7014d5b978e387476b82251cde188c6a48009001a37bc0bd8df69aa33544116822b1d8d35467618ed6978f2f1c6a48009001a54526a4c04b1d3d2f1e3c58d6d178e1aac74b4bc7843a2f1a6a2c37b06e252b4af894509a8359f474d8e6f041635224edcd4113b6356a08dc049023535066a08eaf04163a0a6a0c219044a39aa4edcd45041a35023c5cf131c7a01bc6a88e4113b61e2a789cd511c8a083c7204ee58c8a51ca70ad3291b7b045c0044d83833603140044af184ce12e4a848af09aa335446c1806f00da386470e8213040e38aca908e149b0735440cc819702e638426a8cd511aff0034020800890a706640cd88529aa33a7c0ae836906e20ddc6a88d7f00d601bc78986171b0636f4236950f06521aac1ec83509b7b4d8479b820701c9360e352861700e201bc035819b1b063b94a87808b018935fe6a88e9f012a023c00481171afe3c4c23693611e6e039410395431da535fe6eb837b06e2080414280e51c82087c3528e549aa33a7c6bf80951aa2072c79e4d7f8c420dec1b8806b00de01c413f8f3d1e261a94a8780e51dca081cb468dbd1d4e3afc6bf8f389dcb0dc41bd827f1b823b3c74d8edf1dca35fc1338f398a4e3162789cf131e713cf623596831e733b5cb3a8e9a9d3f188c0f04d838b0215bc251800900d601c449b8dc11b063b2c76784b31d3d3cde755817f1be53c8e02480c49e1f06640cd81cb00fa00a2783c04101993bde30a803f1ddb4f0c9ce4edb8b0215bc0cd80cb018a01342504eb38416022274fc48d086a2a9c0458cf69d2701e418a81fc915f099c31d84b5115d3a3e10584570c6a557a743cdd726b539fe2de81ae9c67003407f4e2fa9ee0fe2712c60304321972710c07501fd376e2cc95da9b8b12c47674db9a712))) (q (ReplayFast.packedGroup 6 0x16641cb93e903414d860799360a86b1b5c2a4959e9da71a24769540da0e258dc8ad53e9a64a4bea9f2c7d50f554f5e6f187b2a7870c8c9dcc07904014e8637782eca72f0d0c1988b8aa72b4c441e453918b423c7a9c0c3a5068a367c6da537987fe12929bac34520294da6317936789ea539a1bdc0b11b050b661ba836706f60b629b0c0f100514c360dd930d02ed4d7e1a0916ca6af0bac176804f03c14d4e1588028860316841ff8edf0a1d06a6134830103514d061ca85991dae4cfe9928740a673201c3d38ed6a66b3ccc0068047086211d2997c29d05362d7a890c28122420a122b7c56f0b023b6c253506ba0da41ac1069078a52b013423b42d9a63a0b641c0528980965452892c04b27e13dbe1d18f6ea247201c9758d86a24301d4a2d5087a6220f2a842c1e905264562833d391202604148374f6f874230ca7b5c10f20253d9e15983809ec70fa41f5846e9ebf034c0d74f559aea34527a8cf5118b6035457b4f5181a6035c5a04f4d83764bb403980f89e7f013420b4f3d803e05da79cc29d052a2dc2430c86103b13cde0f48f951e564562799c477299211ba795c06f03f93c9e08290409e3f0ffc2504f1b815208ea78bc0d50b7606ba789c2cd07013c3e1a2918e9e131e041e34efda5f604dc36585149de30e940d74ee9877a0e0276fc57909413b5e2cc964e9da7100431546cf8d9e5172767c2af299d3b2e34f86a10bfd3b0e10e95829c4b10d4a3e4d77821635da2afc6351c490a1e2af82869d7f0e34b0c4ebb843e55f275bc03f2a2d3abe21f94b09d5718cca994ea78892536a4e4c4492245184e30989c89d4716dcb38409f8206027a74dc5a52ca53a5e2de95d09d1f0e3cae54e8b843e55726efc2251bbd3a1e01b94ec9d0700f4a8c479980c21e623f4c3e70fd11fae1f387ea89bf0f9c26f42ad838e0ab23e7c1c70f9d1dc60e38770846b071411a447d87ca11f26ffc3931bfd37a62de8de89ba70eb46e94d83872e360a73dc03f2a9939de03495849cdf113ca244e6b807a449272ec06d27d1395602890869c57012ca9b4e2780f64d4a70ec21329c138661dc91dc9c2b12e431c82632935382694a87170e3e1c7494441bd832e06f224dc623093535463128d509c070e6c99c4e0188d654020f2c05303c90b1e16382509bff165cb364df78b2e52acb364df38b2e0f1c988966c9bdf16341c7854d0b8a20a4b324de987661d5a6f1c3970b321e9c97581a12bbe4bea6ebc59102860e5c0d04dd38b6a56ba6e8c4a1094a15e40588517026e06726cac5b5074e1bfcb1f8d949b9b16742e54dc98b26593a6bac5971ae937162d785c49b8316ac2c685c49b2b0d141e54d939b2a364c2c14dbda70206b26dac5b702ca06b26d8c75f267d36be2df87630ba136ae2e293790ead365e23d858f0ac9363e2ae855b074e1bfcb0287569b170a0414280a32bb1361e1c595c49b0716640d14d7f8a36419a6bac0b9034535be33986b086c30e84146823107860d8417b82688937012c0f14495892a126c2c1430d8c3e5a4a185c30d06b60c2a6b6c2050375056602481588957016c2554d55a66e4d8ca2a4d5180a251ba6a2c46b064d34c601f861507f52f1e036936a93930b0c0ec495b85721bca457d3371ab52136a5c81f28aef01cc07f444d8c0e113444344ed89da34f44e485770f1701ac6de457786e20dec72c857712b634c4037827f00e21e2c4578f271da637444268eaa915f39642bb89c912b634c40378071020215dc2198e59178e09e402a878b1cb210f42298dcd1b1e3a9c795809d0d4a22bc7994d31886635fc0048dd704f24d6c5e3ce491ca210dc726495b93921e2c4ad8d7f0332066c5e3802907d635525e3c3710396599c4868e3d1b6a097c720495b86f60dc40cb808b00de01b413f8b67210a256a4e4cd7f1b0635fc3c5806f00d601b44e48bc7126d27261b8837b04fe065c51e8a23149a05944adce1d1c32097c6d848698c2a21a22bbcd450aee01c42318d7f1d0d176e0b18e108aef13b469e8d310aee39646bf895b001209e42ed8e4d139212cc70a8db4939306640cd89c9139600a24adcd7f1a6215dc3c58e5906f60dc40cb806f00d609fc6b68d511d4e3734a70825f02161f246c387e10bb60a84310827903c2256a6a8c06b1b6a1e2c2bb8d3106e201bc1bd806b04fe065c6a84d6d86e201bc1bd806b04fe065c7678dc11aa310fc6c34d319a6239522bec0690af921a601f88688aef13b469e8d6d086634c43c584690aee01046a88bc71e563b3c7538f09022e448c6e645778f1639640048937011601ac2bb4d518f1606640cd8041178e045c0458d51123624740144d6d8f1606640cd81cb1a8a01bc0048041178e00a46de8d55923a39346a8c4b31b69351669e84ed89da34c672c86ab1ccd228e00e93d690d30fe4997939c90bb12c46aa457d8c82228a276c07f1cb215f4276843304f234c472a44ed89da39523e2c4b327711dde99b955701991416083808889db14142be878b0f8a2174006804d0092012c4348d451c8235442768d6d0c0e35bca4f94dd1d16382431881871ec63bf418b93e504ba35d440a88190fc21ddc15281d907824d7a6bad49f224a52a47af4d6f801a21bc439933726c6505c1fd808900b235bc8908de89adf258caac4d6d832e39dc6ff86091e2e18bc32e886f26c64e4c0bd96a49aa3) (q (ReplayFast.packedGroup 6 0x8c42ea87f5a7ca095a3ebc1ed073a1d7c1ee8c0d098230523e8c1ed073a1d7c1ee8c530982316a0f6c1a90fea5a340f68f390fa2307c11882510fae40fc69347f58b3207b43e887ad03da1f4479c82f987460e241d482f910091f4679c838918ce511c3d3880707530e9c1e441ed857207b467a8c4117ee0e5c05b94491dad09b6039817083db09b41cc81a903da307cb468393051e08c418382a704a2332c60f823107521fea128c3930f4a1f440ce92ff04a10c1e1c982eb05da074409b937483db09b41cc81a9072e07b405b828f04623b5c3d287ab0faa09440e882eb04cb0a9c1d887fa83db09b41cc81a903da0abc13282ec85ef0d1c041819484cb0e5c09b93010f4a4b741d882f683db09b41cc81a917d20cd41d48947129616641cb870127ce4c04b1f813705da0a9c132889f25f61d0436a86cd05ee22c445987e70ff208cc183867f03da4b62132c3a925ba1fd413287faa7cf0ea417c87a4a6eb5a540ce52ff826e52a21b0c06b011d09b61cc81a918ce2f34a238395016e1e943d592dd0faa530461982af05d60744b40825106ba579c63142698202032c5fb8c0d01724dd20d4c26d0dda0e7439881a90572040497f93e7016e0a3ca808269074653a4157951729aa391480a907106c2201c9f883bd0fa60124a765517868a09a605b839319da09a48f85501a5fe0a3c06b8ce71b2a348aa74c0b7068a1d52a24d61904d14f9e97f8bf7182e0e2479c83a307924c448f852ff98822f3463083891e720e9ca7443d5a5fe0f221b0d01520e24f9c155c00d27e109b60d486cb28925a3c1ea80b707260ae41348ed719ea1d947874269876208c414787a50f561e9c1e687d70ff61e743ea880704da09a40e3811504ae094434c869500b6082c307803103b21eec07e81f505560d844dc876887ab1b2c0d4968f2892035c1ea544997ee307c5e683891e720e8c1e49405a5fe4bea81fc3b101ae5902806c593201940c62458e7aa01b050c2a484fe9eab020c5b84f518b421282665c2af19951f6e0a1956e87ab4f5c69342f9a5ba0bdea658c1483530e64aab81a90fb63d4437683990ebe0f741ea83b50202032c1d88231051e0e4c05b901505f217543d287d704d25a1458a82f70ff517561c98dc91ea90be61d880d3162a540438087a50ff60bdc17c9031207e17548064f518fb61bb46308dc90f4a4b8c57b83b32d051f6e1cc875f179a2b9c1d783d5076a51ba0d4c3992aae06a21afc3cd116d06a61cc86cb2d220ec47a881a9055e0ed41af828f04624f5c5a694051ebe079c3ed53d7a7d23b5a1afcc1f27ae545a0d4d6910d960ec41af8f5128de5614a24839504620a3c0d4889f2c195616ac28b4cad2b4f94128546faa2e1edc45b946ead231b2cb47522184464882aedc7af2bb55a3e63393e9288d51269f494488fb71f6c134568d816e307ab45c0b715cd5a262bd856d0a210d7e665835f162a1e941d89685a5c63d7aab0d5611f2e456c10c9186ad073d4473f5681ad020a3c1498b5ead032dc414c8bccacfb05740c7567998c215240ca475587120f1c402880725ba1e9c3aa5675a6220f1aaf6d595032947c62c99674a3ab0b8437690c5028633b27d4cfa923e257b47ea4fa99f52086411291d4acdb197c3575397a72e59b2b3bc593071259d60a181a0ace345b4b37c3452cdb0d1c5cb4fbd9fb2489c10591f89f533ea41068fbcacd7050c9825667802a009c0a954058b7a0ecc15783212bbe1be40ae9404aca702e40cf563f872e35d2b1bc22704560844914563383261ed2b0cc0d719cd581e1cb9300abf330cc6b88af69b7b13746de5403876616f4a0192f0abeb1bfc66355f19f9a3f641098ffaabbf0abc18f41938f46064aa49c397292552560589494abb722ac3a155d9840e3e42ae8c1bb00e64bb2ae6cf95218a06248b955cb913e4b746e94267a2b241bc1339178ab5f09848e5559f8082023aac8d58b1a9e08a46ae558b9a963b241168ed8a9732e2ca5c8ad12b0b1c0474b55838d36472aabed55d2af7544c036801102ed559e0359567011d55ce322870eaadf0e5c98087af2c0d559e00780f4aacb55941108215228155967c982091f215586ab08217042a3e7aab0d161045a3e4aaafc3b12bcd55760db94b380d652caaacc06d02ed555e1dc83d2aaa701bc213554d80de516aaa5c1fd2c6e01e40db554380860bbaaa0c34522d954e60b18308a71716f49c555378b2a123c3a0553387420cbc1e3553182d21c2c185551f87120f22a67d4cf199554661c5873eaa2f2b9c7af8bcca9db0e1ca7655098df23a5aa82c6f91bd154065738dc9168d1d560d1855b0b261d5c3808cc484cb09943aa54ed85d20e040e8822f04a106a606981a8a9d34e546e454e1a72a35d2a6dd44b1ae9536605b9012a9ab0e241e143dd8d160f72a69c3891ae9533e5e081e918cd532e2dc95cca9931d948bf54c1ab5a316a5d9cb8b2b5a2ecaa5ccb7101a62b42a58c3a51e2d3c2678488b8a8df51bc5f454ab9bd256440d6545d8f4e0a6ca2e54a983a20bbaa4dc1cf26a54d5697893551cfd524e2cc9492a92b0f346c154938e82520e9928d82a8fb159cafc41a9a5c61f5c0d487faa8df57d45734f5f8b7a3d7aa2fc6910d5d448e1c591230791517640383c8a89b3b5c60d54499dae2b9aa23ced717990d7e76b8be884cb0d7c1328306a873) (ReplayFast.packedGroup 6 0x1b64b5656b980e605ca07ac0f504d95ade19f834518f50b4603582d101ed5ad6007800d01ed5ace022808e81eb007c00c80f4ab530e3cad455bb83a62e5aad4c5932b514bceadd872c84d74bcc13556b18432489a6cbc5b509ba365c6734f55875a3d527afc3b11ebd09be1dd826ead5f5674b1093fb03ca564c25456ad8dae3272b55c14321ad5aa60e99156ad4f5674b10874aaa73074c8a146c58ca21b12a14c6f323a11f5e9c587b50ff21c04154832d2a711f4e2f6942885770ecc3eb95e684a71f4c3f382bb04a5536ea6d8f16a6434c844038339079553b61c794ed2add5a961968308ad4716842c184970a2d5a8636d8d2cad3f01240a8531b874e4c6ab4ed015022245b2b4dd69b1fb2043c820569b8222044c7bb5699803e00440635355a5c64b749aa56978b6a16e46915695870a5a327aac5b51ea91d0e33986cb0e8553861c494e0abf30e24afc5691866e59d474754ed829653b2b47c1550286431a0a4c1690291565e2cc9596ab9b5734402568d874e57d2b3ec5332cf95a2e3458748ad0b2014b41d2dd2bcd0a2697192dd0eaa4bc406882889d370fa41f6935f1d350a263488288ad0305040ce5679851e404ab38c6470bfd590626e84f8ac330ee46d853e5a7ca1ea2afcc3a72642201cafac339078d531e02494c6a7c30d9c1e94149875a1c2c9f08dd2827704ec0a48774ab2b188caca55db809618740f155cda5c61d52acac04503c509be97192dd25ea0dd49aa426b84de0d7413555858ce61292abec7af11564c52ab7c38f0b26052c0d0535587664d52ab3c04302a1557636c93d6aaaf1784378554b8c321bc2a76d32d059153560088019011d511e2cc83972bb6360a842c04b2a490c1e2b984a2835306a4183839d2992552c19594472aae404c84294d504ca0e241e586ed100e1e9c05b94ecaaaf06a418394c92a96511c1ce810101960b3c13286ed05c2154cae6554b860e06a4a6494472ce155061a289baaa2f032c81155018e0257d2a76d1f1182d512e9c5944b1bfd535605b8bf6a99f04247ca47d18fa22012a64c3b71b61530696e9608a95700340a953c1819e3dba9b4c711252d4d7e0118015018939fe2de83b303592ece1ce86ed0b461d42155c2ab27b51d561d98e7e860f2ecc9e083070eaa3e525d9d4c926d252ac9af834902022ecc04194c0a6d352ac9af834926d152ae9af834917d21c04a55871122f952ae9af8c1506922fa4ad688b10f4e04446c144a98b4212a42bc8516a6bf52ac9af94d52956533c9afd4ab17ee511c9af8b5ea99f533c5cb54c9a88e5322a74c4331cf5535614d94c8a99f020ca2394cea98353047ca54cf9f2a0404a60c2cf29b152e60419013059e3e52a55c1a929530e649ec544d8aba14b2a23d32f25c22fda9fac69101a20a0a9a4c3ff26914f0660f829917814da614c8bb282df05bcb0852e185322e5a96cc1cd03960a02819d24323d2093c81951d5a5e20ecc2de92e09edf0ba479c81e09ecf4fd412c4f558e161d6a79bc7352781318696e8c610d224bc2630c3ab25c64b7473f830301a21fec1178284977305bc0b6802886070eb42de8de9060606b25d9cbb306be3b5a3d6c7331ecd0be6024804b05dd0b36142827f049b193ca2d41a998c20e740d4824d06925a0417c81a9049a0d240808c61073a5a0406582cf04ca3e5437691d5059a3d543d6859301062ee2630c1a92d0209341a494c88eab0404167968d202509a67cf8f93041a3e42126c1a904d209341ce96810eaa0be6809908504ca1a2c16f91d522ee450c12782f917991d560d49681016209a4126839d0656040406582650dda47547b7875484d309343af81a9049a0e74b40884b04d23184a6c82cc98c30cac63082691e6d421605b80b918193cde08083d91f2a404c1dc968b01a6559c83742d1801e023a134c10107ba032a126d681049a0e64a64424dad025324126968104d2404c16880b705990b461dc81012afa3e52134c269016e4b62126d681049a5322167d59f0082005c06242cd81062d7a126c101016209a41dc94472d023e541268083171509360d49681020202c413483b9288e3e5479b908504620f640cb80cb076252a416782d1059a43148bd9143049a1a9c355849f22f245d48b7844b044a4da2126c1a92d020b348a182a722ee093438887fb22fa1e94382944d1a5d52a6b408e4302020e0405280c5001a012402581fd05e2456436594a8a88f5574036959ea10b0ee45f48b5f2a96421279bcc671866511c3d292dd298109a6b4095f92972020c1348f37162937262a48d2898c32f345b88c610106050c6e495952cf14b6696c8bcca9534f5ca67546f908e14a2a24c38707914f9e3da93e58f46063a9bac5e30ddd279e4f389eb00514c062da870b1ba614dc26e81692c094bfe97595c4a5eb16f41d992e325ba52aa96cc3b128dd3ce6174862705d93ba63fd8dbd8f9e177a665c2af1dd1252e2db85371b79251e2dc92f48f3702ec33d82548bab22dc3ad430781062f02134c0d307625a14a5c879b01060452128c3b31e2d07b60218152835317540d481ed060e251c1ce826504a209a2132c5a504c9251e14a828f17ed0c1e2ea8c411e725502132c68b0ea109461c980b70462094413283068faf22dc3db8db48fa34b746f445d583da0e740d4875f10961d2c1ee86730fa21f5c1c980b7051e))))) (q (q (q (ReplayFast.packedGroup 6 0x724bcc8d530c5215d41f5856d0e6a15fc1bf86c51ad65e5c6ae84332ab6114c6ac85070e2e359abccc4492f311f360e186b9060a177c3e681f6af33395cbcbc1c90c3a59c2389c7330ca21c4abbed77d1e061c8c77a579580664f22b72c7350e660facb725793aece3beabc8ceef1e221c9478e46cf90f21b3c33e578f8c9e1cd425986a304f634da40dc81b0841126e173849aaf1b1ccc445578bad5a3af4bc387171d815e1e3999786af13114c6ac57878ca21c32bc2c60708a2513abc1c717238d5e0639a976cad5b1ccc39896ac8fc719743f19496ad5b0b7cb56577f8c9a3cb2b38c7350e660facb38577d8e521c947a3410f805a043c044577b89220fe2bbcc5070ddd5dde37f8c30932b1bfc4ca444388863564794843b1e19110ebbb8d5308863c2abbbc437089e355aab9c7332ae55d8e28586ee9e0b5d8c78287251ed15d8e38f9762aeeb114c72957658e3e3bbabb0d7652ec15dce21f84491e155d86bb08ef4aee3189c3774c2f896a30babb7c5cd0e295db632686a2aed71784386576984ba1a8a432d7691d422194777576987d61cd42bf873306fe15d42b681c92ed21b142ff864d2ed61c7c790576ba93e1c7c7b257698c46189cbb486350e4a3af2bb4c86b2ecf1c947ae57658e521c7478257638e2e3c0abb0c71f1e9115f6130857c9c5f122c3068e2f09b15cfe1cd973eaebf09249ce406180c2084c12f884ca05709248154d6d862a35b2baec43509161834211800107f15d6e3238662a9f71684a7d8516909b18d4426573b84d2089410c91408237010c08d45d58f6e1752405c14327ca47c2401c3a70b165cea3a7c80710161e9c97588030e9e4beabacc5bf077206eababc0330c1a0fea842c2df21095d560369490aea70bd4a2157518412489aa04c02d04225022759c0311d65525e02d821101114f5632093d490ef124401c8877292d5d3e223843d253d5d368a2915b04163e5aba5d39525a55d262cd850eae8f15e42b5850eae8b205c1fe574380de0802a55c01929551d2e1cd874aae83058c1d5825aae7f1d843a6573d90ae1e9c9758d831bb656160589584ab9b57341e5573b871637146d5885710be4bac3c095190e360f1ab9cc8972a315cde1cd875f07b9552632384288d0b1a14aa455f5870a57d2b9ac5ab0a721712b99c0752ce506c61d981b0ae631bfc297572f876236aab29c5972ca535de0318d769393084c4e4570987125c22b4bc5af2d2d532e1d894ca8c2700ec3095665871e5992b96c07b240947ee03991fa9b174b646c542c7871a0b1aaffc5b52bfd4f8e1d693e290cf10d443354f582ba53d2a66c073299937de1c98df6880f101c8418028ae370e24b8d56d9adb21ecab95c3a707622d929bdc5af26f61712b94c3730b055c9eb9180ccadff0fac0e596fe9fcb3f942248ff2ae4b0e5439f5723803e054ab90c39303453ec6114822704363ec2b84c3932e115c7e00b800d01995c766ff8be0ae3759d40d157198a123d42b8bd325270d5c561d28db4ae27005c00680c4adcb19542ff51db809a104a79fc49f1e7d3de68ed96e502263de2b88c10b02263deab87c5790ad6144ab86c12f02a55646148880cab175644ac5570b81520e02b84c39717f15c1e22b8e8aa107138c84157059f2a45d410c9158adc30accb704ccb832e332a6f9c3931be55646ac8822704563be2b7ccde310ad5b8e13096f8ad8f0e240d14ac1ad8e2b0414e96e287530e2c1d44ac19582288ab81c6230d1d5c0633984ecadff195434156fd8dde4d5aa11c61f28461a3ab7dc6190c3a0baab7cc63b28f55bde30d8414adeb150c29d8ceaade70e9c1ea56f18a8614ec69556ef8a7215045a256ed92120a6c48956d3873a59743a84dab8b5e36aa7b5d6d31ed5368e2f28da2add737fc56d56e9818600a2841c2b1210517de2f485f70d1d5b9e31195889a77178469d4b6196e60a345b056e58216476ab71ca25052e5b1ab70c6e727b95b7e0a7808eadbb55b428882e70a1d59a6b34868eadb745cc8af91af20ee27248c956d98f4e068ab6bc0cd023d5b363d38dfe881f18842074f3f8c423cfaa67c36d06c60bc29d0c2b105e14b9e02182f0a4674e84b66520d86c60ba2800d001020a04247b8409380e201140495001a002043c7bc51dba99e41ba12dc5b104b606b2789c3a525cd0b5e16b8f129f5f48347d7820d044a3f0a7d7cfaf0432476a906d20d1fe6082c91956d58c4a1bbab69c11102263dc2b68c37506ce0bc27b5cf6b1f292b0614d8ac0ad7f08248a14a3d947a5afa9a9d31d26a60e02b62c07102415b06131825f22c95afeb6296bf2d822d52b62cbc516ca0a645344a3dad8a28f2b67c5ed0bc21bba1eac38b07aa546214ad6d12d9e0a5414e8ac2ada3289c516829114455b3e5778293158d5b365638aef05162b6ab65cd8707164c4ab64d2eb270d47be81b824f23dd5b1e5638adb053228b2b60c28b051e290a9d0d3a115860a3456053a185220a5c56a4a539e724e8251ed6c114a60a5c51e56c585360a5414e8b4ead8715343964f3d802e3cf2b60c28d052228eab5fc29305162962988cdff26225122406c3a7101a579a37ac5f90bce1bd2a26d44d264d2cbe0438b2eac4355b4b1093fb094953b636d94ecad7b14fc0b293e71b695aee9918740ac673a8c29f81652c655ab631386f0ad435ab4b508ca4ad5b) (ReplayFast.packedGroup 6 0x3ae4a6294411c1605ec71848899ac63d3c319822d043238dc77f8eb90dfe518c7b2487f8ce6548435745d99b661cd439897030bb11ade6d287171b5117666d984ad0d5e12c431c8af10e6a0df439983730392187435b85ff11462774245848d1b1221fc100825d050a176420f86ff2f1a471a2ecc48b002a078c57887330e62207440f933729321a742ec88891eba55a437794131ae52226245848d1b3a1cc45038af11cd61b5c6b9944f13ea357c08b96de90ff3b741be83731d6a0a0413089648d6f12c4324861d15e21cd41be873306e6072432f886b091612346c48eb51dba0a041308c46895b12b478886b71e2a1aac79246b796163c642588b0b1e3218e435b84ad1e2218746d98af10e6a1ccc0e4886b10fe123c4448d8d1042108c02a805d1aa62dee08b96b2961712b4788861d0e6a1ccc0e489178c8617fc00a81e090ff12b4788861d1b662bc439a8733039221ac766887f0c5a190c3248f191d4a1994a29487f8e6a1ccc39885ff1146281c33a8f250d523c6431c869d04ba0984b398ea490d733dc4ee8d388d6f12b47888af11b9612cc435881f0d6e3b32435c0630e66108c316863d0e1a3c8235bd4991c2a3c643548f24895b076c76682290456084c7778d531d4a01bca2882fc87ef018c25994e283b7076c72542fdaf3e3c820edcdb315e21cd439981c907ee076c30e8e0683b70fdc17e803d026e36cc578856d0af612b431385170d6e4f2499581da8d6f3d4c24584f5175112b61fb8db308322bc42458b9b2b1211ca1fbc3f71c360bf409b83f72d12106457884ad0cb211bc5cf84f109ea3d1a256c2fd026e0fdcb448db308322bc443f8e0d09ea2e7c48f847108de2c2c48b43f785fa36cc57883f7095a21ac43f8e0d0c2213d45cf891f16163d2c48b86b696171cd439981c91a92188c69c8d9890ff12345d484f51eba2dec3528f5290d718cc75382fd07ee12b43198af126ce3832256c7330e625dc21fbc2fd026e36cc578856d0af6145c1fb8af1095a21ac37f8ba10aa22ef425f8bb090d71bfc5d544ad8c4e1cd4398868f1e964e3c8e343f789d218cca7342fd9b662bc417e84e9095a00e42468b9b12320fdc4088bab01fa1bfc585887f10d52c2e39a87330392187469c486b9eae5e3438897531d6112b643595690af615b417e850f09d236cc578873316162e9c256867309160fd499b8bab10de1bfc0ed8f5729761aba256c4ad05ba564a256d5691c1a2c2c7078d490959383e77d87251e9538367ae8d491b492e9e30386111ea52c2e27495691c1a2c2c5d386b71a9218447ae4b0ba98a1874578857506e60de4236952b2922543c0358323174206fc5c28b0b0e1638d235bcaf1174e35246af8edd00ba00cca2781130d6d383630e8af10e6a1ccc0e48e0789162e6c48c8d398cbe17fa257c0392ef50bf6435956905fa122c24684af1a72245c6c4cd490d5636b248bc61d15e21cd439981c91eba3b7448b85ff0c92190c75a94eb1eb5245e48b891f08da13bc7a14d398c3a55a457887350e661cc40e48ba71a923d746af8edd0c220174019811301121e1c99b83fb10ba3d6c32185ff0dae24a25d3caf11a6636740198d850d4a044c42e8da0895f123424595692aea12b4ab48d491df65d9c7a544ad9b1236943928d9885fb21ac6d98ba92aea36cc3988baf0dae21ac6d98731175e1644578956905fa3d4c31984ad1eba35247538da4895b181c319865d10de21b499b93a527925d7400084af095a10945c3c4dd2a4e4c125bdcf6109622e9a17ecf0312321cd4399837306f2072430e85ff0c9219141908ebd1ed20bf45c3486b9b6635cc4358b7b17521cc45d796ad275921ae6b98db30ada15ec27485171a725ab4702886b1bf935ce245848d1c0e35246b94d3997564e3c37f8e0e90d718cc4358ea71ae521ae3038af11a92381c6fc848b211e21aa5bdcdb316f61ccc39886ef08322bc439a873306d61cc41bc81c91c1a0bb4bd481e3002a011402585ff1a7211cc6b9895f0c86382a5bdc36b0ada1cc41bc857b0c46189c79c8e071c1a145c2458ba9175e1b7c5bd57af9abe08ac76e57abaf563c42a31c7330ca6518abd5ce6b102203f49d297af0c5a194c3258eb11e9e01a496297ab0e215ebe399870caf5b084476c57ab85ea1a6c0fb57a9974a2e7c36f8b789c37189c70d554f864208549cf4f6d809e553a7accf590e2e3db2bd2cdf92ad23b8abcccf5d1e861c648e34e1b8e661cc4ab48e1aa9eb09845b34e238e3235aa70dd6890ddd2bc62198af11c364d947118e29888210d46a94e2395e210cc70d93652f32355c2258f0a9c3755b46d9c57f0ada128c6a484a0985f30bc6ab84551e5130be220843d1ab12bc6bd4806b2f3201b4037801d08661cd41be873306e60de40e4827f2ada5dcc5788dcf1d5238a47688f2d04be1874a8785ff06523cec3218305185e3cd2578d7992ada5dcca9097a485ff0dcc1bc83290aea06fc17f8e1b1c62388c6d9825f0972083c5b542ff85fe36fc6e394f51bc90bfe5788ea11d823ae429382ff04c630c2578caf11dfe3d94a7ac20f0a4e53d2bd4c04508660252bd3cf2d2f4b10d478857a388a610f4796579baf36111c21a8f28af373c2c21e8f0caf3310ccbcc979b2f4301140388094af335e64bcb84572ada3c42bcfc71f0e2e3bbcb568f1caf3b3d9438b8f60af37)) (q (ReplayFast.packedGroup 6 0x15342e249cd872e1e9c97595371b0523363d392eb1dfa581a2d3c9d313aa23342d389cd1b42271c25f89ca9b671234245949297574c946ed45a793a6275446685990e6e0fa42748bab2326394c7288db310ae17142d48dbf0b4e4c226d9c7a725d6581c27a92fa9757274c2a089d493a723344ae89cd0dae23344ae89cd0e6e179c2fc83e925f622a41e696070dde2eac8da495d87d20fbc2cd895d0a221b2c09b943892bb0fa41f79748919b0e5c00a83e9004614cc6d989c713a6257446680c7017235d43d387af10ae22ac6e08ddb13aa370c2e485c72cf635e49844dc387d2122c825495d93a625744e687370bde179c2fc86ef0e1a1b5c37f91ce92bb155c4e9859b1b8622c415d955f11e6569c4ae4dc387d20fbc3d392eb2c0e4bec09b86cb0a2d36ce6d98dbf9b5a16744ea85ad139536ce2cc83e91b5a16744ea973d0b8936b61f683e92cc2128c3398da98162524a6d0c3ed07d20fbc2d0850f1ea2128c36586730162511a585c4b116150ff627a83fc9b13010494a4313862652f26b9c14316f935ae03794909a73015c08484570111344e07e93a5211a07d2627c05d00623bb2623d14b22e608747ce4c45ae2245ca0eac48d03a912be30684ae97532ea48d7843f23412ebe5d791110a3e46aa5d7c51d0a36446a5d5c4f309e2466a5d4c453087a468a5d3c59b0b992dee5bd9175044645b25bdc21f0436461a585c435285e40c2578c609043e3aaa48bc03f07f522262cf973e800755b400148879e6212c47ad48799e861ca477d4865872e4c4c6ed45dd8bba3a7410b8ec88fc7117ca7947899da23b9c28d8ed48bbb084c1148ea08bb315d42b6976e8abf0d7ca65437f80b6044c108893c85fb1d8c2ab41058b165cba001c5dd2f2e395c0e485dd06fe5b943138d7b04ba04140018db315e21cc417e855f1dc61c5cbc38ee68abf5e5440a87e1091600cc1158113054a2ebc717854d10050bf60e485dd06fe5b9431397972f2217741bf9487062e0bf21bfc1050bba5e5c0018af106fe180c2af8ecd1d4a016c43c888704ba5e0478c455f820a2bc400185dd2f2e0dfcbca933710de157c74e822b2f1621921bfcf111db23ac4019860d0916044c2ec83f8820b1774bcb800315e2041478a8f4b0066181c1bf8eb51dba086610c863502261f8a1bfc10503921ccc39a85dd07d622247ad864d0bfe189c7ae80031e2a00ccbcb8f4b15e235eca72825d06fe3b746ec811300ae02243c487e1054a1c5c1e091c7295e5e4a444c1050bba2224a528eb49113041478a85dd2f2e3d2c303800315e2016c4438edc820b36cc082484da83e3ad21bfc37f0bba5e5c00181c91db23b7410c86232dca3a721bfc5dd2f2e000c6d9822b020a3d2a001c00306fe5e5ca908d5686ff17740e4884d11120dfc6af8d531a92188c48b8d332dca352c31786c51a8d245e1f587350e6607246a486232dca17fc316864d1b423b8475c86c584263a9a1bfc9171b66386c1bf8723020a3d721bfc3eb0e6a15fc1bf85750ada07247a18f470c461c5c3628f48922f011448b4965860a3992444c84d07d636cc578873506fa1ccc1b9856d0af607247a58f111aba35243118d992dca17fc76c848d1d6219347a7828104c231145b48463041e3d046288ef90a6e5ab42878c4e909b222472b884d1c95245e0388916909b4dc424580450ce60fac6d98af10e6a1ccc0e486af0c9a17fc313884d1d7a25943918eac92cb3af4038856d0af6118ca488df50a2e541a426c071109a084c77187231daa245e2318094909b18d432686030e6a1974437933727920004bb4884c911322241f587350e6607246ae8d630c9a17fc3138d670e2e5e1c6b548898ce6517a43fcef306e60de432286491e76553c75448798432016c426479584c212aa2eec0031c9d17664099496895b0844086805b2a7e525a0edc2131c7d041639a87312e05000e39a873303921764001861d122d000e2568003091612340828f4b1a923662082c5d9095a000c24681051a921a9c6d64105895a000c24581db1dba5ebc11482131df63ad4a6183db238e1c5c7ae40038bb2000c3538e68800704142ec84ad03b62bc443f8f4b1db236640018dd529ca3ac410889651ab9000e30680630966042c2698867105a20ac0018879266e4e943ca975d01c61774145867e90ff176408284ad03b636cc57887310c0e21fc44484b307ee344c40e881f266e20bc6ad83f509a600f408586d72f4922264448dc3045608a469b8dc729860f6c6f287171bc121fe0ed94e510fe2c2c74e822b12ca351a585c1db0432084c6a5896580d62dea43fcd8504263602082c5d9095a076c43f81049147193c3514105820a1ccc76c8dc329ca3a7410c82171a963b241ed94bb276921fe43f84ad020a17640ed8af102221ad4451822b165208a41098815105e134c26c85c30e2a38fca72864f2f1e371caa6804506920772451c7331e96375430684af29ca204475893a527aa1bfca5d8f5690ff17643538db30c4617640ed887f1d8a228c10c97ac91473b140ed8eeb042635740ed8af10426083c77c83db1eda3d4c7ac8e052f563d5a082c0630966041471248899baa370c1098dbe90ff1ccca72969313ba12cc6f345d99b661cd439885d910fe5c0c7ad487f8bb212b40ed8af10c1a122c43f8d6300660fe440893a511123b8411382111dfe) (q (ReplayFast.packedGroup 6 0x78c6df88bf8712059c4708df5117e4e0446d4dbf9b7e4232847c0b921190a1e26e8143050e2092846c3a7068a5c6a6dfc0b9016e24ea5d4c01500460332483c9071b7e42342f785f50d4603bc5d4508d920e1a442a6908d076616349bd508d91f612fc47b4dbf920e36fc46784bf11a136fe48384cb1b7d412ebb182e8a06b0e6477e50258b5e37ba7f1d5b30d453ede8fc92150426479a7bec299200d3da614c81d3204921a6124886893cf181c01f821f2a5d241e1f683e91206241c25089e709493d9606891d493cf279c05885850ace1a442fa85ef1ec21a8c6d0c0ef1b41279e0b389e692eb5aec97849078d4a240c48381670d2225441c985af0b1a0fac1f48f6313b211bc29985c52ca24dec42b88e107621e9c4ba81a301de02c408f4f63898636b2483c58d0d4a1a9c481869107d60fa40b3890707664dec299974f1ec627627b0c99b25e2059c45889510f4e5c827acc48d0916407279dc9fb13ea23ec4d6834502ca3cea7abc9331bfe269a4cac70113293d261c9824b03453d1e1c593849e835c5497296869437059450d4f3b8712202a79cd1f1028657b2792c16513f53be69c183c69c1702f48114ba9802a008cb6b4a21ab92215a506d21924da081c91d49e7940e131c47049bb863202624cdc167120d26262c986db2609078e4c481e32a81262677c81e313760e2400a802700460074705890313ce165c4b7c1a10f4e201c6e5494d83a60a5c8f449258cb21cba481c5a51751237619e914483c7240c46e85e7002a078c4a6896f13123be4013892503a60a2c0a890d89207240c46e89891df2179c01380150bf2266c51086f10db20544881499baba6240e46e892513123be43af8a210db24c5445287f12c6a253246ec9251e4a009c00a88dd02a63ce41a4899b120625bc0f485ef003a516c77c90c29207009c00e83b7120603bc0bb81b6920717bc00e945b133628342a48ef9004e240c0b88163217242ec85e82130422156485f846d1ef93ce61a383991df217bc00e8f391336516c86f81e927b225ba79cc399002a0abc7b74f2582ce2884788c75f109523760d488dc9ddb0e9c7764efd8692522a77ccef90282262277cc1371df23bf470542ed87320bb277ec3e907de1bb42d185169df710ec7cf4ef39f2e460421d91829ddb0e14b42968c9ca347d48f182111f6d0bb6157834905d913d627a8027002a054c86b8e510b3e3be42d28eed1de53be60a18a0c9ddb12fc7764ef382862782776c14313e913d61f4919f004e00540a98167142613d486b4ea387624dea4b0c9610aa23852733c167142539467348e67261106ae97181aa9c9b5594ba64ba987da0fa4b24496dabce1d644b6869b13f526fe5d485d30ec61aac3ae8a1702ce24a44df89f1074e0d0c6f989509c930d0cac84e3782ce281c4838a1b0dfe472c25a8e969beb167c39883ed07de37d271ac59f1c2937d60cb8df49753174c3ae8f631751386ea6593231b0d2ea65d48e1582ce2762707cbaf22251f5e1d587d69c1b495c8f6824f2069382e0b38a209c0f183cbaf49eb896219944f54e05848e511a6fac5bf0b0527ae31c89ea9bcf091c8284de5a326468421d8f9c9bc316942d08a130b3a28846ec87a710ae36ca6ecd1f1072625426d9c5a50a6616142e285ad1b5b059c5034da1877e4bb2479c5bf139623cc2598bab8962475250bc59d2cc128061f58a1714022eac21a8e4c94030fac72784391402395a5d5c96107da0fbc5d485c70b92160a5d4c3eb14022ea250bc3eb07d2392c8cf91911c9210f445d9192940310cc2f785e70cc5059e0b389cd886617bc2f38663139927ae0348261291e50924e6c3eb07d227348c8843f2329273621a8449234525861f583e9233e10d48d6495d888e10f47f1491f9756581a466d7171bfd1c0e0e281c70fcd169e96e94ca895f0efc0dd441d87320abc1a48de282cf169c0b38703083a1f6c4f5441d883a1c0c257895c8e07107446683e9095e1c0c5068e4b233e392445dc5c90b8e4c22381c8cd083a15444e688b11402285c2f783eb0bf20fa438686ff0ea612c494e44af8e6e179c2fc84e90dde12ba269c7a9107a13e2257c3e90dae466a20ec8cd0a66166420e89cd10ae247a20ec8cd0b32107442b8dac883b23342cc83e90f4e4bac6c18ddb016219cc2528dad10aa4b74971841d1b7e233a20ec3e90f4e360c05892eb1bb619cc25289e525f60fac2fc89dd083a12d4259929b253e1aa4a5d92990e2e4a7220ec3e91d4623dcaaf896101de424c125893a87bf0e641ec41678b4e23342998db30fb627ac4ae85991b5a215442b92eb1bb64bec30883e90f4e360c0588673094a12bc40a8da113ca36fc3669607027222ec4178811007a21041ef84d31bb202cc33b87670ed2059c20e87030a5d37661f487a71b0602c49758ddb0ce6129449d4dbf898e27726d6c533123d27ae46685511b8e27824aeca0d13d616846d6491f9b421712466cdbf0ba636fc4ae88cd100e0e5c3b187db123e26c46e5c3a7078d36fe1f483eb08de36fc46688950f421964238807f124a1f6c50683471bb204dc6e581949bb30fa428a86cb0e5e372e29f8a169b8f16746d64dc3891e465a466c3e9119936fe1f485af13aa215c466c7a725d623344e68d8325f6376c0588673094a1b5c4f0491f868e247a6d0c5ad0b5627ea4eac59913a7) (ReplayFast.packedGroup 6 0x276448189c70b1213d66e2885f0f020fae1c48dca86ef009c85d802711e5031e4778f3a804f0ddc01389bf08da031c35989bf0eba221c45d80c707d6059c7278e5f0962281a013c37703c617d40138765120613d423685330e2a240c2c685f5018e005401186af0ce61d1c2769309019a16a408f85c501a2215442b92e325ba1e9c7ab83a70eaa1e4c077896c89eb0fac1f4846f0d56031c1f583e90a9a46cc8c991a1236212c424589dc804f078c2fa80c707d6009c00a91cd235a12c44d6854d1e1e200c1a98a071096054cb5589f487df0334091437787de0fac1f485e706ee467c8d68fa70066017406391cd08660404258885d1c4a219c11090230916455c6a491c886ef0fbc1bb85e709ea17d41f583e90eca11cc23886ab1766154a2f3c101018e0fac1f4918123063e5c8c7918b0066017423986ab09624624245886689eb17d41a2833f12ed0dde1f785ef004e007400a85f9137e154427a87311bea05cc38685e711760ddc1b8815311a1179e27a83ef0b3e17bc2fc89bf0e1a009c00e8df502e60fac1f484730aa200540a988fb0e9a1bd42f38995055e545417448fb8bde17e4386836506c6234619189950bcf3e948c6818721a913d61f583e908e626fc2a885e70bf21bbc47d84f50b7e2342485c56d0aea174247dc01500461aac0918a170199221e013801d032e05cc0b3899b143638421f7c5f50bce0fac2fc83e906a60d44157847308e214cc47d86ab024624742a8875d0b8e285c3778887032e0ef40dd88bb02ba0dac00182f1026e0fbc4d689fb13ea281c1d38d8f0dae57fa443c5ef0bf21c340638e3687df031c1f5888707de242c49484b11da208746ab49299dc208746b1491d8bea005401187651206033247dc5f506a60fa41f58471123a2346013801d02e644744688f2511f524762f385f9123a078c2a885bf1bea1bbc27a491d818e0fac2e18553239a46b442584b11b5923de1cb81a484cf034413348e78a9a5cba46dc3b511b5099eb60826691b70d24aa3489d876636d22fec89d0bfa086c10f8207245117f64948209244117d62fa85fd2e6e059c4a845fd8bfa17d446d81e307da0fa447384a3094a4e342c285a50ce616bc73385410b8a215c3d392eb1bb63762473d35f0bea17f41f583e92e6e36b44738471022e23ba473c8db03c617d4b9b85fd1b5a239c477c0c711de2582473c3eb07da0fa408b847311a21aacb308f511bc236cc7338857072a4bfa468c0c707d646b425891cc8bfb17f446d81e30bea5cdc7b148cf872647c22fec5f52e6e38522fac5fd0bde179c33185f490ef16bcb28486b8c1a21da3c9c8f71bfe239a2fec8db03c617f446788d1099627722fec5fd0bea11b45d481228beb031c2fa85e70d661abc3af868e8bfb10cc46d81e307d600541f4802308de1e4c1cd85fd0ebe033408f801d004656cc1ec83b901fd1e4e2fa85e70d1e0fa41f5847108de548446d81e3018e15343c989a7097e24ec43584b124aa0924904486ba4ba09249084793818e17bc1f5801d2582496c955920f096224fc48e81d3040e25ec3c992348bfb17f42fa85e70bf2233c43584cb11a126de0018e811cf213bc74847798ef21d02467c4bf098e233a1f7c0030aea15b406383eb07da0fbc74684b129e1269e50389dd0cf624fa46dc76311b6167c2f380c70b3a17d434786b091b7236c4d389b1876a58ea4d3c5ef0bf21c344ca91d292c3031c1f59075120f12d48d348ef896612c483e48e188da025246dc0c70bde17e42e885bf0e1a38da463d323270d23162df86c5877a06ea063c0c7120e078c50b890307d20fb42ce84a326be280405886a70d221b146e38a130b263d82362c961137d031e36288c511de241c0f180150046031c463859b13c2033448381e30ec6026419589f1072e26fc29990bd0245031e36288c5119e008c00a80c711de27c41cb890703c61d8c4df8533118e02647b5859b065601fc79c89e091ab0874103821f1f89231648381e3118e166c47786c50bea179c00a8023019a1a3c46d890703c61d8c4df85e70bf21ad4a0386ef1ed6238446288d5017a19ec36b905491b7241c0f18763137e17bc2f3812311b61ad2463c8ef120e078c3628763137e14cc2fa85ef0bce00540118daf0d4656cc04c8399019a1a3c19586b5118e048c46dc46d0cc5231e00e802301ee419c46d88e12c5a231a477c90703c61b143b185f50bde0e6c7f146c5920e078c4df83eb004e007436288ef0b32164c4f889e11bea15440b988f713ca271c0b289dd08364442477c5970d8b241c0f189bf0bde00542fc80230d8a269c47780c7119602e426489a30aa226c4b3389b70e1a050c37f90089b7f2114b0a48ef8d8a280447789a71eae0ecc2de86910f4a1ebc97192dd035a1d6c4d6847b0aca14944db4a01920e078c2fa85ef2b4e1a8a362cdbf120e078c85f86c511e7280471a88f28d8b241c0f190bf137e17bc2fc85512cce1c34219890702020fac1f4919f235a474c86b863d007a38bc8e486a522fe470c2398d772102045ca7290230d8a45aa85fc90703c626fc29983eb07d21d743548a0102ce27641c4855108e60d1473390bd80fe3ce285dc75d14023852479c5d107d6280447991ac89eb13d48e850b982ce27c27d5d1d723d208447d54929a4360834920491988da1552485c919125219ec4854dbf920e)))) (q (q (ReplayFast.packedGroup 6 0x112430387350e62087c4f39579090a21bc436868f0c3e398401f936303b24cdc48b81c107c21cc436f86d31a061a4c3b4472f800638ea318c4570c0300c410c43059c9615b42bf84a105fa000c18286010c5618c400a872f00061cd4399848b08920ff44e186af1d2217fc32587171d291cbe00a80030e6a1ccc742824909162fec49c84350d5e5dfc2ff4631802a15b42bf84a100061cd4399862d0bfe18c47428249091624e2318c4490916270a300c2fd060a15b42bf84a100061cbc30086310c6a11242458bfb04923a54a318e6c8e5f1b2c00182fd065615d41b98e850492122c5fd8435088e1abc3978f2d0d2255dc44992ed25ba4bc456f46018ada15fc25084490c1a000c1fe848b17f6092c6be86010456084c6a18e6d00de010404a460180061cc432e952f10de00f499b8df107ea0b8427486f287fb183401f82492cfd0c1600187311d123d2c01f8615043e112418283fd29ba21bc99b9363122e0764274895a87fb18c431a91c728c63ad2182c0151e96000c39a87330c563d74182862d0c6a17fc0e58eb4860b000c7448615007e5374437933726c6245c36d81d885fb005473487350afe1ccc2b6830503961924a3185ff0d565044300861b0d52128417e83fd0f9a392c72d80031c7609242458bfa8f9b01d42b6857f0942223478a892901921f342478d8c925338a4a0f8f0a911b15b42bf84a1086a112c4948d5f111a3cc2494c07509161f34a0f8d568f9b000c2b6857b2922032428b87cd0492205e1258d7c8f9b000c1bc836b05e21cc46048c0f275e2f521fec0031ce23b8476e8ecd1dc63b9c0e0803f0cca122c1f086370d72212440b903107fa112c6fc8d6b1a950bf600a8e69060a1924355856d0afe1ccc39a81cb0bfe186c25086a9283e0bf47708ed112763b7476684b1091633da17ec015060a1924734837d0d520dcc142967300de507ca208575037e1aac3998735039617fc30d941128c61f3409082fd14791f361be8373050a5e6c3e68929127e259410e8e231acd2596bcd857b0ada143c001857f0aea53c44db908b19fd24fe5648b6707d22e72494d79b00063ca47408d591e1a5c4401f821d10b90c16734893f0d52191c2bf856d0af60c14a2c86ab2822143c25089291daa3b747668ee30916111c2778cf892535164193837f86fa0dcc140837f0f9a24a4223844b1ab124a649489650492269ca7a8eb492cb15ec2b6850f000639b44db8261189124a62bd856d0a1e2d5c5ff89a7136d1f360018e8d1252358c7a2899508aa2d5a182d78706f20dcc44183290c8e000c1be94590d56504433191210c020c144a88e8d1cda3a2474a8e171cf23a44130863b0cca01941f087cc92a315b42bf84a106f20dcc19489511d823ad4752824909161c045f14951840e25ec4b282071c622544716497b96c62d4c1308994860b15b42bf84a106f20dcc19480030e623a7476e8e711dc23b9c7668e1f1dc6070c31d8665091600fc1f083050d7232e442486d72e890dfe0018ea51e2a354c73c8f1904920dfa49fce6906fa0dcc4818e4f12f61aa435582811336218c4df89c7135a272c7528f19127e09845b549cb939a272c75a8435096209245fe49cd932a10d45ab49cb84c210d45b349c79d3a3b747708b0b1d9926fe001836b06e60de4a1f941b296e0bc4194834e935b0dcc1bc82071d823ae475a84b104922ff421a87011d4a2f94a5b832890c7000c1be837305020f8c3988e711d1a39b47448e950c7212c40e182610cca2f2462e869d0df619e4431499b8006266c4d189a71cda08446a149a7840e08746a349a380063a74738820b1a95266e1be83730502266c2208b67173a2d5c34d89951dc1266e6a38d4b1ac627ac6af497b9cd2240c727897786fa0dcc35486ab05021e244bb8ead1d823ae421e84b10a3634023c4ced50f123b8421e84b11a0125de4bb897b132a09845b38b6b08362dba4cac0031d1a09247ad497b8006081c1458e811d2a146c21e8c4a92ef000c4b682071d023a3474a851b04c22f2a4b6cb5b16ae106c5ae49619d52000c73e837d06e63b4435486ab040e0a0479a8f3112a309841248b4e927f12c478c493b886a3b32481c73312051b7e01f933726c6245c36f81d89267040c45f491d8e660dcc1bc832112071914386461980061ccc1b5873106f21864825954a91f72dd41988b7691e70dcc1bc86f906424e7a477d63d2bae32220cfc143033d23461cb80bd2c35232e1ba836705d122fe10f82471ad109560e982549177005406096e8910f44347cb817b218d219e08d81508f270cfc1a28b768e8f05046b945f5adea17d237ac011281517e62fc848f091641222fcd051091a4a8a2facced0a6e33c227ad70507da3e7c108916087db08ac1098f9287d3532c96f9388879714e46d541e386860a741e541678a4e4682063c29b2891009e2c68dc510aa4b74b054023871254ca00ec2af25e900562fc84f503c626fc29980270bea007401181670aa200546fa80f7018d005600a83ed07d2008c6d684c12172031499e45f989ea078c01385f5117e232a0b3c027139a272c0b384c113b23a6c4e345ef874e16bc2c58f4689eb16342f7854d0bf2215c3d3964f0bea13d449945f98b1a37122f7c5f5004e232c2f3c54d09eb0d142c684f486ef0efcad14027804e17d41bb81e3139a268c2a683451006) (q (ReplayFast.packedGroup 6 0x170c12e80030202390c7278e3b117e35dc6bc81171b6d0c16a0f843f1c9d0bfe2598da685d7109c19181fc817f02fc0ad80070e66222cbb042bf8256010c6aa40e38216038a05fc15b057e02fc0ad800700060afc3988e6906d60de4bb0977d05d64be417493ee85d7000c17587291ab23b547408ead0c121802175c0031dea39d47648d4f1d423bbc31a805b089a0ff477f86a710f10afe0ad977506e6001c0ad85dd06f20afcbaa831f170a384c71f82fb1c8d0afe003800306d60de41748b7905821ccc2b687310af61bc437986250a21056e72b80071cd215fc399856d0e620bfc175954b06fe1aac182844302b613bc160943f0942143c2ec844b1dde0afc78e45d98e622e945ab86d904923d72287c0031cf23a24225848b173513be0018b7916a2112c22084ef049239e4a2c8e7c89df3c54a2c8f30860b000c7648e710f7e352c1108b790896110476694591da1056e22180031a9e350c182815b1acd110e00184431a9e086c6a14443800608741138e7486ff39a4003857b0e621ccc175954b0ada176430d850f0c2e1aa41bf8ed51dc61efc7668d4b09de1154641437f8886507c1bf44438e66110c30c888b0f1215ec2b6850f00065e643ef8e751a86063474047df8e6209245e98b572c7a086c781461980060dfc3698e708bb3005439a87330bb10bae00a80030e6a1ccc1b5837905d65bec30c85d98bb259c42ff86490c8a30bc4bb887f1aad17662f8866285ff395c0038e6900060dac1b9837907a60bfc17586190bb10bfe73480071cae205c399856d0e6215ecaa582ff00da1f7c35594b72922505428b8041095a2f7c3ed8bd885ff39a4003837306d60f4c2ec83731cd2001c40b836b07a6213402394750d52540c481837d06e60a0448e809512c201ac17f8ec9068e23ea426ce69064e218c32286491099218e7348007102e0dcc1b583d30d5615b42bf84a10d520c9c43187310e66552c2bd851706fa50041bc887d063e0c8c03796730df20a1406484ad17be2f645e88345286921f6ab9954d1099218ea1f8d6b123a55cc193884d86fa0dcc35482810d56258443189510da5205e39987310572552c16080432ad652441604813804a05423efc37306d60f4c2ec47bf80063b2473882bf1dc51e263c48ed08583000c3df8e751d220b046f847bfa7620afc1618dfc895b000c2568e711b0a093c76e46d3938e3b4235bc6492a990bf618f9544821f3a1c409810e853f016c75941f18006087c1158d4283831ccc39886252ef102fe22b9788800f001c7214061ad92201a016d7732f4d001e17e8e69038200b402386d30ce609e4a0c84850d4e205ca9a857f0aea15b42bd80071b3221342298d932f0e506c35b400786fa0dcc14080030afe15d42b6857b10fa001c7428453087e3a0403094f0800f1b7c01b824703e23ac40888261127a0a8400380bf0fbd07c619587311c7e35943df87e10f7603f4317824704c22f3c0f8829f0742219243ecf4f08a610fc7a28f352f0e506cbce484d9b3210fc6c8481785fa070436982791cd21a9c39747dd8b325c6a397c72f1cbe395c7458d788da707040168047012a1b4c17e802d0e5e0df42ba837300de01b403581bf04fe24fc36fc21f040e3ac2369c2fd038200b43ee872f00e201bc36f820706fa0dcc035827f102e1b4c5a7896d04be373a40bc37d00de0dcc035827f00da011c001873506d60de4a1886af0d461784325841506521424178834e8fbb070482f802c8dbf3ac421f8ea88da70924bd18f428c63238c474828b11c90186bc3941b1d2a1c5c748402d83820bf47348003005a018431886d31d0a350c22b822b16ad1b4e36986de8f9b18ccabc46df9e96357479681130c1e08742208c4e8c63018413c86a70c621b7c6ae8d991e5a3d3c10e895e8dbf18c4369d3b3043e2d5a318c0030da50186001806104f21a9c31886d39d0a350c73e8d7d1d1a08ac4af4631848e36646998d910547044c6ef406180060c1408980611d123d2c6ef8f3080c300541828113095a013400182491d0a39f422b822b0c063aac319805d10fa21b47579089005e26542598df11b76028c0308e6d122a344c9778e1680c31cd4327827b0d4500b60e082fd1cd2000c01682a3060a018474282491e950c160018d430492357a030ce6905fa070401682a30006115c0308e890c1200c410c884c80c3115c00186030492507c73680610d5e55dc6dd42a3805a0a8cabb86ae85470a8c001802d060a350c10f941f1a6e0df41b9827f1382351a182c4570226296c357957702410a8e151802d00061cd47428f4b1aba183c089821d00624e743df887b0fc20a8412e8305090a519cbb68f4e860b013418295811ba90c1612f941f1d610a8e016857f0ada129c25683051e9635746cc848f0226297415186ae860b00b4256856d0afe129c318821f060a357c699848f16b10c1622b8113060918c60018e891a8635f4247845717f512b600184ad102e3a22256c249048e3672182c6af0546296a016c7350e661cc431082790d1e1a9cb7f830506fa0dcc14084ad042600b2256c0031a8e39b475c97071b0100b600186350da618c46a18e8d1afa115c130802d095918c630482470c6234ca369cb57169e115c1308d62860b000c7428d5d1b323d3c75888d50226091c3ee41c185fa395c1828e691c961a9c72f872f0c5e) (ReplayFast.packedGroup 6 0x1cc437881c9130a286c74881d312451b7e010836b0ec60f62369c1c903b617a42fd80210e621bc44fa8e911dc6072c7978ebc83b700841b583d30dbe00841a481db004217ec2f8870f03960724369877f1d8a081c74c477f839607340e486a90d560a043bf8e8d1cda3a54130870112ad1dfe0e582071d823ad43808249125d1b4e2f885e90cc6072c0e48e7113463baca3984650d521aac36941db8692076a36fc021039e4b6c0edc9110bf617c438787011cc9073e0e581c9039e3b64738820d1d39073e0e581c903b61b7c74240218026073400d81cf00421dfc1cd838100125cdc066477f8bd217ec4b889270efe24b44a4839907a21bc44098b4f16d5204e409867312fa1ad42f885e90cc651cc2368514929324b44b881cd039e0e040e48e3904923902496c1cd003600940e7892d25b60e644978381032e23940b885da925b17a42fd86f113ea2774409c0131025243e0e581c914191dfe1e9877f073224b44a7890f039607244d6490f839607340e78099259a1aa44a493150502227c2d7892b25ba0ec4b0187572c8e24ba3bfc3d3073225c40e581cd03921dfc2fe80990d520a0450b89530516271a3bfc9710bd217ec0e483830732262c48785990de227c498a877f13c1285e009802502a2072452e498b93164b348128a1c93c32784127824b23e9278681782492079249e4b8892713c20e645b38a1696d7009400981510392243c52ec14114b9285e2f481cb0bf607243788a17121249b4124921896cf072c0e489f513e23ef41248fbb0422479a52ed0c5049243024f0c3d9124f25c40e681cf124e0e040e481cb1a8238e47208249121127764ee90d2924f29741e889270392072c726497d93c21b644be492787320e0c48789271182166409193150eff02c43bf88a8942f394450b922304163f5a5b1c0ef04fd25c6276897126392d6e0e581c91f6d2c2e8fe9243048e41124b8c39912e22c2a5a9cfcf0416486a4b8c1cb039a07249d18971125a2d4c8a791430d4a0a2c140895296a724b40e481cb2746004c0e6802516a6081c123828b22c640444a986a50bb92d4e0e481cb274645dc355917e92e307240e593a30bd207342fd86f1169e1b644fa81d3229e450c352828b050225c25a7c1cb0392459c8bd820722a52c2e1cc85e90bf60724487892712121bc436c917b1c0a454a52ec013004204040628f6a9437261436c8a1c942f08741038fca805b00b46f24a138b3a5772134d73b04d24584105914c941f072c0e7940e93871c2c4e14a07871e5a42500c249202527ee39491b293eb24b436c894e93bb050449649cd8202004c01080c513b9271e4e389cc93e3243c36c892693d727948a7824722ed2796127824b228527864c586db141d25f636b897c93bb0404009801b011e3daa4ecc1cb22b207248a180130036082c0478f94939b072c0e489cba28a456c103916c938f072c0e496bf22b1270e15496a49383191ca5049bf850a176413f49b783522a8a4d6c5fd1211269e9f2960693370ee4b1d49959b3e06b24bdc2af2c2125de2cb80b92e3525be8c691850e3a461a397c5bf0e5d1a161df91dc847308e4342496d82ca14ec12d4965877e03bc0db49638cf6252a4b0c53b1b8125761d383452bce256e96a83ea92a35d644318e1892970e2caf983c8927f0e2405b945d2e4124f61c4896e927704dc3d3960692730354ae641bd8b7e06f2494d3e7035924761a2838b1e81245e3d392eb260524561ce874c92070e241a288fbacea47c2479c1651295228e225810e911b0c54795480f8062044c220880e90ff0844a12487d887e133c9dd94e290f300cc225805b0d91218e051804900292136ab696e709491b8e0a08337210e0672186c30d0cce1b8c347481780764cdc9b18963122d1f7e30a84f1122d141602b85048f8b01dc21547bf8cce19342214789a0fe04247d247798b0e1712397c59d0ba11c563348713814e120a00ac01525dd101e00a84068dd30054b694683802a526a312c01526a5186600a8bb88bff00549b042d9802a0b622eec0151b15176600a9692861b0054186457b802a3b2a2bac0152cbd143e00a86828a170054b2e44ef802a5332256c015279d113600a86e8888700542ff4029802a00a21fec44b20610dfe31a805b04420dfc19a81f486ff182411080310f8e4d8c19f81d8860b10fca4e83f685fb0bf485684b325590bf625884b521510b068d087292345056e08487c4817f013ca8a402d88aa2572003c00702b602fc18282c1005a3e3c016837306f20c7c38982fd03820dfc2248f2086ff11240e0976485fb00b41b98379063e1c4c782402d86f24ecc32c802d28360dcca5b831f0e223c12160c2c1000e056c18285dd0aea0dcc1bc8e3f1c8e4bb41bf8ac9116e0ecc2de87b7035a057417e437f800e056c18285dd058215d41b98e3f1c8e4bb44798de915910b06003815b058202fc69f8e470e4a061c2aa8e610a1637b2174c58b0b5e1de2160c00702b60c142ee80bf000615fc399836b0ada1cc41bc806b29220ba45bc82c128361bc430f8b57095a12840644305860a0ff4037830506fe001c0ad837306f20bac2138659282a01043978e42860b0c140ad44278e6a228a1bfc15b283e0dfc9d9837f07fb056c32c80072b160dac1b983d3171a0d14723437f9cd2001c0ad941f06d60dcc1e98715012e))) (q (ReplayFast.packedGroup 6 0x1b3e8e5862f2af1040eab69155012245a430091c121aa00ec367825d04c6472c08191c7278e3e9408384598c024704ab69155043e435401d8e070f82505c04891690a0a05ec6ef8459223646ac71391b6820755b48aa809122d218048e090d500761b3c13191cb0c9e097410f86090c4209e48108103013a091c4bc8485225a104a43cc21f1c0e092452346cf812245a449990210d9e1eeea0f91aa8d9f087c13c91c71c0e1b3c3dd47c996ce46da367d3a507ed180686a860108d6119c7d28189236d1806300861b2a7518068be9169085f0244ab6915482b711040ad432783124352150c09122f90a7e39291ce81230a7c8d5842f1f4a0c9c8ce8d4523820a8483f8945239609840488101022e22fc8104091864e46742178fa5053e46ac0238090854310bc7d2829f23560c9c8ce8d452382117c103825f1c3a24cc08587c920421f8413c82a10492471a193c60120fe10bc7d2829f2356081c19391cb2aee10cc23281d52382408431a94ee864f180483f842f1f4a0a7c8d582070c761b3c0ea90210082045ca7791c108ca0c9a367c29f235610bc7d28071086611249ae91c08c0310bc7d2829f235601c44e4842d238110be217919d089618048e0842f233a185410381130d9e21e4417d1cb091620ba300c42f233a18540188451043110be018805b053e46ac103842f2382182431a8601284a38748e5907f2aee10cc10c460180621f1c07e9363177235947038433204209e48e3442f8062016c14f91ab040e1174217860120fe097c28287870f0a4d8c07e8e0703e6471c2eb82792a5a4082300c29f235655dc36791ca885f10bc22a91b6885f0a7c8d5845d0c36191c72a842f21aa05ec88d429f853e18042208fa48c030a7c3008799886a4672300c29f086618043208207008e10f48db941b287e473c86a86130f7603f43cc907f16eb01ac04a429f853e2dd47d248758d4a472a14fc0310c02081ca75811323960a7c3c3936310e918068e0860917922f8c3008fa497c72dd45e4c43f23812ee6304886d0cb92ea607e94611c3a41fa5bac641040e47ac83f8b7523821824755813d10da51848104b75840e53ac8e586a923a521d6703882f8d4a471a193c3272736081ca0391b7175e2e82048c07108be0242367c113053e4f3443f467d8c5e044c22b885d10ea46ac02c841fa94e446a1e5c7252319001624586650c5e112430383e109620f2cbae93c91cf60fd440e8005007a455436790d52ad2473a1e5c4b10cca204440a93a5110221ec417841f0d3a19f426783b10b160f2a5b5c729236d2d9e394918c821f043c0c3902110c64352364c46708da46747d2848b0c1a00cc02e81130d912d6e2c9814b09f52d3e16f952494bb00440068176943b0114a9a4a1b862a0c3c09a413d843e04f250bd66510522582498c389270905f62c683a50b6215342e2825b10ae1e9c0be8389126105f60be92d2941b0e24402880725c61e9c968817f0341280e2da9730833f164c0cf48d18b2e23424c4c14b1311280602d940890ff016c43f49f58086544a4f8c46d1ad50fde21f83f6836316f40d842d986de0b6238ac4990e2927b60018e8484a70e3412949e7aba24c324f2c5a11ba127862da93e2928f0ec44a34037806e3b0a16bc00305ad0b661be82d893bb0ed46d840c7874a031a4eac4c7176924c677c85c49257166474748e5874e2192461c021126224244ab8291118624ac0108931121218c41c488e503960d0c497c92f2d0d07360e581cd13a91bc647281cb039a1bc41dd89d5850209fc3488f64935b1d5413192f092f300dc69a939c84cf099c4bc49a38c2a21e24c8c5972e35262e0e58b5b130b2614913820d24c52616103821f246d26060e581c91f56081c10e8fbe92fb163449f4979a0da41f4130906e92e30e24ba54957adda0a7414c893092a71bfc82b491186622442371c3bb06511b761c486e28da3167c9ef45df8dba1b442ef430589660c1249dc5992de60ea4365880712760bba4a7c5bf037525262ce93de925f201497192dd0efd24b69999734924f27ac80e89e51402403a491c2471d6d23eea0283c691d31534b2d4813871223ea3bfc75527ea4bc2378c92f1ae2239236fc5b113a91b4e2a4880a8c63072c0e683bf16c517de05b819c8a87156ca6041db8a861de20b8d0d9200e093c87540218bf600841da85f10e1e076c1db83b9073e072c00d802502e217dc31885bd0da624343808163225e097c13096228da7072c0e4870102c644ac103912e8bef17dc38081cb244a44c40f4816311d117de471870102c644c20edc021076a24bc0ed8910879f072c0e491f92ea2492a0edc3b50bf617c438783b712ae0a2c0ed926f0dfe26420edc3cf138d073e280849c804317a42fd80210e6215b41b5857f03b61bc436986df07b2001c3bf85f712fa204c0e78f1f13da12fc50141cf83b6008439885e90bf61bc4369836b07b217dc35581cf13e1204e01081db0bd217ec39886f10da60dac1ec86df0bee1b643bf858b072a25f4003857f0ada07244098923124e3a22491c6d90e6225f4003857f0ada248c493c67b1e3e25e2491c73103963b7475a820713e1204e0e581cd0ce61a9c3a08281113e254c96e955f130117de00384330e62072c0e48e911d7a3b8c12382491b4a3d742fb86ab090a127c7a98f1d0c6a279a3bfc5e90bf6) (q (ReplayFast.packedGroup 6 0x14b205fc03722d21a94ad7917c80a3180401bc0511f4a00dc86a818702f64634a20911a80a300ec8ce803721aa00f4a90915500a202fc8be907f204200ec8ce848d048e075c08f8791102a3a1ca038447236d02fe02890212a42455403794e522fa472c123803b233a0444456810880a3010402880be821310b48d540bfa23601bc01b90d502fe23848db4051808200ec8ce952122aa01bc01b90d528824634ac391ab086a010401d919d012a11b48be91b704360af201bc649039600ec7318e65006e01447d289f100de55340219503236e59cc1dd8baf025627d472e831b005213bc97682370ae2159c1c08867286e033a028c051223602fc8aa94c50302463205fc15b00a2446c02c803b233a112c01980bf20fe53948be91cb02262174a5291aa817f00ec8ce844b0066042409e808880a3192403c8051086246aa028c0bf22aa51048c682a3025600ec8ce844b006601fc0e5805d1146043c8108789009202246aa8786806f00ec8ce8051298a455430a803f2882446c01b8fa513e201bc0218d6b236e10cc232808f2356019c0ea907f0966108440e933707f650842749465239d0756080803b233a539408b91cb204212c471240378076467402894c522aa185401f94412236016422581d520fe45f410e8037022602248108787014601243bb41d58076467422594412236016403f80d1021245f4090821d1dee09248e38a49096a21d2071c48b277a40c2028c03b233a46340288fa501c607543c4844b0546048452241d581c601447d2918d22fa0a8ca7291cb00764674019844b022621743dd40e380a23e948c680e323561184102413d8f0e4cdc1fe91c70d56474a071c0511f4a01748c682a301c6539405f917d2396455431c880e81c746340288fa5054610cc83f8fa500ba00ec8ce80330f1212cc40d808880a3072c03780432ce609740289755025627d421984650052040407491ab013641fc03184b329021082028c06f2ce60974324954d077654848aa8043231a072c01d919d2236548c19182b50052026c028843308ca46ac03380e320fe028c8be902104360752071c4b30842207c3cb80e322f90146a90915513e246dc01d919d0f7610dc5d08c8503a6300201dc0511f4a00ec8e0813d28ea45a209ec42f22f900ee1bf915500a23e9410b8469236e10cc14f91ab0c6600ec286886d274a528c1fb911b20fe0a848b481cb10c645f409e90208a1b0dfc8aa829f23562bc48be437f80760dfc8e7850d05ce05521bfc21700a23e942348612853f01447d28d4508be085c8e04205831a46da028c03b00a24704a1f91b7040a4554a62829e8547089c8be429f831a4632102c601007601448e0943f236e06348c694410ab1056e10e917c80a301440ad9169040a085c32c807f007611d414f85092ac64552028c15b22d2085c01d8401053e45540288f6d00f21db48c6429f82b645a410291ab054645f20adc15b045b0a848aa415b82b6085c01d82dd045a0ffc0aa422d80763544ab18609239d056e8be803b045a056c102c07d040908b68c6916906fe4554ab4829e82b746340ad805100f21db20add1ab231a19f48e58633045a455401894e502b641fa028c205007618a47b6918d00a21db60c0911a80a300ec028876d287a46da3b6c07f042e196429984748cfb08ac5b5805d00761424757895f0c06408479f91c6840b085c33e845b236e19540e5803b00a206340c1918d223604ac9a68315005208149a785ff2cc51b3e115917c8cfb085c22d91b7061a45f410b84330076354433e91c7093e4084b96911b00b23aecab491548cfb044cab48d7b22aa09740188878842f00ec97c91cf042e4554aad86098a12184a2acc1832235085e3048fa5054245a410b84450f75085e15091690396085c01d92f9239e014433e85090eda1054afb8b9f0bc2178c2ac859d0dae1b6c5d286e916f119f601d92f9239e184e39191b68c1300ec6b58601854245a210bc03b042e463422c9155044a08347d28d6b22d111663148f6c842f08b411182171f4a4554081ca1d22d100ee01d917c80af507c8b4403b80764554081845908d2015c83f806b00a6025207cc0f903665c2a22cc6012382040c8db803b22aa11641ed830c88b31f248e0430d8e46473a081c601238243547d2802f02060c348d584571f4a45a402d91c10456086408986030112471c3c280fd0f2a12ac8e5825d0c9a2512186cfa5020645a430091c104564354017844529d608648e58603061a471a081c6012382116408191ca88b3015ca72907e883f472c186c6a723a5040e86a822b005e115c089885d02f6107c8d5403b80ae41fc30091c121aa00ec0488609043e45a40818fa51266471c310845910de4d8c6b286132042473c24f8f3f061a19f48e544599f4a470410f86cf08b246aa367c09122d2470410f86550f821b3c32a827b128b199c35149339f4a02448b491c1043e00ec703936310de11648d586550f8255e431787cda9ca472a3e0c43305e5116622287cc820702448b491c102064d8c437845915e246aa22cc0752a39040e10f8d651c0e40848e3849f0191015e30091c12ada4554304821f0206015c7d2845f23560fdca138eaa80af040c219956d22aa02448b486012382087c86a803b00ae041c2828ebb08b21e1ca0b9021238e4d8c4398621093e3cfc30991cf061a) (ReplayFast.packedGroup 6 0xa2c46489590c6223ac1a883bb03990826092834106662632012c025024a17c42f481cb0bf60724104835305c2262c7de890f0e1a198c937846d0e32497a104c3cf0249081609281cb039247b490f8209247d00968778125039607247de83cf1316489c8fc85f10bd2006c012866328e610cc236846524a6497c92c87df00d2190440893a5294650cc899947124dd07ce1d892f683b300ec4d941d78d5645d20eac389078e201c3d39680827b1c140024125824a273446041258042244c09e8631121a0e8c48481252892201496e95e71241056e0a090e282af16fc9fb413d827a238c0e5838902ae230c146890d125e07341dd891082af238c1c483a503960f2440292e325ba1dfc48683e9123504f60108912825b0e942d883c9141a4e12092c9091226255c14688c10c622432087cf59202d04267ac8dc28207049401a803681f326148ab40f58b3615442e540c98e02001205fc6ff0009027e6c3889f25ba583a049d3cb0b0502462c5894a80fb072c0e48fab13022d4a027d56d009e145202bc5a50ea1014635986670d6900ee37f95e70a7e4bca01bc05f013a1dba002c037238200ec8ce844922fa02448b48057000a3e9401d919d006601f443994170a0a41fc03a8051006e4d14239407d812245a402b8037238200ec8ce949f2396193c303865d0c6646ac03e8430812300147d2803b233a00cc01b91c10c0e0862002d17d000a45a40489155008a00dc8e0863500ae00ec8ce8ea71392408483f811727e100168be805700a200dc8e0803b233a001431991ab08c646dc049809f238e122c434915503c2189c186409f806e4704002862f083d0016002805700a200ec8ce80372382181c32e952f10da12149d28ea72042027c23191ab07ee032483f409f8076467402b803723820014303865d1d4e4084437933710e21f849b1917d00a246dc23787231d06473c86a810922aa076415f94ef057241fc085804128aa04b4a438d7b07760974191876b0549001601b91c10076467401c803d007e408486a91552ad235248e791c7000a0f2a02bc09f00ae3e9204fc0370d9e470202bc037238203d402b96e7238d015e01b91c1007646748be822b0426087c1148fa522d245548c680052042027c43587cd20fd00161ed91cf00a200dc8e08e631cca38ac10191cb000a46ac2318612800b00dc8e0803b000a4672028d1d300a23e9401d919d006e47040198057266e356c24690212792471c05f84852f0a181c08191cb0c5e197443994171a7241fc05180f922aa041e02580cc81f34d8c01d919d006e470430381d90db6473c3a280f8817f00dc05f91c0820700ec8ce80511f4a00cc02b9337006e47049e486a7238d02fe1128d4922a9015e8be886f0f0e00ec8ce80511f4a00cc01b91c10c0e08aca4f8505239641fcabb8eab2355014601d919d006e47043038057235602fc028886f1d55014601d919d00a245a4037949121aa02fc01b91c10c0e4cdc9b18e6b239e040c8c683db102e4552081c03723824e4c8aa80450c4e078207cd3371cf634c424284e9284502fe01b91c1017e03d68aa821f22f902fe0288102812700dc8e0803b233a01040218045204243548aa84f11245015e02b8051806e4704028821322f901468be8051235600dc8e08635007646743038eab10da3a9c5d4902080a30a848aa8037238218d401d919d00a23a9c8104051806e470401d919d0126045c8be89c920fd00de01b9169045a014405f8fa50076467430e80452a0646ac07c91b708da041c86a80f507b6025433191cf00d6190c735907f290a472a07ac0bf1f4a03e48db952b223611b4028803701ea45a2083c0bf1f4a03e48db952b223611b4028803722d2531407ad18d064a0bec07a8b8481f302fc7d295032356014401b91690076467407c94c507b643548e78e6b10224e9429f93d481f3463405f8fa52a0646ac028803722d2474c35491cb22fa12c4107857c80a310cc02891550c3a03e4bad91aa81f300ec3cc40f5841e45f205fc03722d200ec8ce80bf0876113c8d591b722fa02448aa861d2a7902fe07a80bf231a01448aa94c5064d03d601b9169045a03d488d80bf231a53140bd90d481eb46dc01b9169110646ac07a805122aa18748be821110fe472c32186a50cc61b248e340f5806e45a411687cb282e1f1c99b803722d202fc8c6803b233a531486a8e6b239e42148108a0122f902fe01b916900764674019805122aa03d405f87c70f964cdc410818d236e061c0c090d5223604ac44187c32356473c9ea92c50c2216cc1fc944f08f6163c2758dbe81eb00ec225919c817f00dc8b4821500b600ec8ce8033017e204440c878d031a02248db8181020203e488d888323f646aa05fc05122aa00dc8b4821500b600ec8ce803301ea46ac083911b110646dc73791cf0212175c30681f3017e471a084c03b233a0fe4741848b091a43548e3849b2041041e01b9169042a00ec8ce80332a52216c31d882f07f103d60289155006e45a410a805b007646740198e631cca214473b94432236097417a810910461e340c68187011246dc86a8101009e04ac3e191cf0c22513c274815705a60b8c07a80f9a0fe041c8be40f580e603e407a4109806e45a410a8e7710a24f549628109238e1a94ac141098b6600ec8ce80330c1a5d5c1fc84dd0b1e11ec4199331031a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240427e8a190d161d743a491ad233e50c49ae86b4864f10b41d384f9071211342ce83e707ca4f7c2e9850f0aea24043ae8a190b3220941938805113e110c3ab444d885a11341d384f913c5101e36d84068aeb27e426288d8885b0c0422689c5085a23c42df95fb0a6615d44e8442d860210b44e845d78eba212a27ec5bd0b3213f22ddc75d1b9915f6214842b0bc20034209452d93a212f44fc44f98a7a13e2287c5bd0a59134e2cf849b8eba173a226c30907ce0f9427888050b2e10de41283db8b7227e209ec2f502790f16388800486630f9c1f285b52b6e374a185c8052d290c2629f8574860310dc18088f906020f6c2df81570dee28144f9854908990c06269850f060216fc6d083db07c60f941d385b9093625cca65869b116622d445c87f90efa1e0425d80d123ba06e41de815d133e1c04198830906160d5c12f83c489370c042df86f71b4216e41ed83a707ce0f942be849b2bcd15f64b58e1b1415143e2698437120a16e41ed83a7086e0f9c1f285990ffa22c4af3890089a7055c1ed83a7086e57a4480853309f10c062698301086e143caf489048a1f134c18084370a1e134c36883db09a60c042bd894913dd15ee05c8597211915d61d384f88a1f22f436888de89a70f6c2998551074e13e450583e107ce164c0a184d32ced04f6388813c89f30f9c1f186ff2bce16d4a37437b8f4e0dea180c50f09f1043e1ff810f0d960c04ba386731b524e3227fc7fd09fd143e28783db0a570e9c1c583452d0a0f1a287c3db074e0d144bb96cb10ca166484689e3141619cc058937889f310dc27c88bc87b7143c295899b07b615d446f84f98b7e1bdc27c88d28aeb143c2ba8533089d15d629585bf0a1e1bdc6d0975902ba266c2ba83e707ca15ec298896713e6532c2dc95b68af70f9c1f183e50af515d62cc8593142114ae21b8575120a143c29584f911fd15d621b850f07c20f9c1f1859f0ec222242e885d30d9624042d486ff0a66154429488ff108620ec806450f886e23b428781571379143e21b88ed0b7e1bdc4d784f98286164c1f083e70a92570c9d384f889ef1b2c3a08673060110be2cc83e107ce1b5c27b43db886e143c21783db120a5d642df815d0dee28442c98575086e24142df83e707c60f94afd85330af728642da8845140515d6287842f07b604042ac89ee87b70f6c22785330a6316641f083e72b861b5c9d443db8a6216fc37b975902ba166408083db13be156605c87632a2d0f6e37b83e32bf614cc5058a030b6a0f6c42145318b3210dc1f383e50a5623fcae1889f104a14b62dc88f88a571544227442f8a1e26f44d585b9085e13044d2442f8b3210dc47685bf0b3a173437b8533085e26ba287c50f086e14560ab88ec8a1f10dc4cd88f92e6e130447a450da59e00a2285c3e707c61bfc2984505a40e37fa278c34507d510de27884372bd106b61f383e5035913c62788505143110b62db97150a7e1ed4998842c89e316f4278450587c614fc277c3cf09dd13f61f383e5104a201427e44ff9162579a27ec34507165a1a278c43707ce0f942cc88250ffa1e943d996071cfe0f841f1817f02f6464c8d0845f1f3913be1f383e50b6e14fc3fe8843085913ae1a296ca89371664adb41ad8f7206b2227c7630ba511361f083e70dae16449d48d8688870e2ca8c871b2d0d0f3e22183ce887716dc1f383e307ca0f2e3fe83ca886f154421d883b086e14cc2db842d08874cc445995fc886f282c2c984368877154429988430876156c2168593141510ee2a8843b0b7616dc4fc443b908614cc1f383e5085a282ca9384378a660f841f3814309f110be1f083e707ca1b5cada8832885b0f9c1f181650a550f2e42183ca832b020c19d8194883f0e649e9440789fa157427f41bf839206fa1fec2af2ae20bc21fdc3470f250fde97192dd13590f6e1f283e70ff90f3e2ae855b07971bfc294410f8b4250e497d813711525254a7e41098212043a1bfc5bf0667072c0dd424186ba0914120939503450c9e45888b70f4e1edc0d1964b0ea908567ec8215244d0c6e108821d23c90c3652e941485f7147c28d913485c726dc64342e186da4c7a169d1a70a3646ca15fc0ef05050af689a913b0a3644da151c1410286320a150c1172b3d004e0098862853f004c3df420980262542102c01311750056009801483b3004c20341cd80261ba20e5c0130c31072600985fe824b004c2bd40e3802615d203ec0130a1d0196009850a80a7004c22640298026110a012c01300510086032863e8037014c5a74013824a004c4ec82a1004a004c2f886ab039217a433184330d5204048a182a322ee45e4235846522de038c8b84013802600840e6401380fa072c09281c90bfa1964012801b0d52283c96c839f076e0efc10486f100260a5c0ec407d839604940e485fd004a17c42fd86a900364b641dd870e803704944e38021053d004e009801b024a01f40478101039607242fe85f10bd2198c232846b0866009435486ab23d2490c922923d040a038e25880e2853f0a7c4ac81250516230a152d3910af24d22151c125039607248a1915904163e52150c1c9024a072c9d1429f824a0a5c461422d8b4a5a2a10cc21d1f99085e1088fba804b008409281cb0392009410b8219041e086c8f34219824a072c0e49201040e48b210bc025039b049446182970532) (ReplayFast.packedGroup 6 0x1f6c6758ce5098a1854669461980a633742608ce48c2b154408746138222400a308c46f0ca23cca2fdc4c71825177e2fd85df1a5d182637991b48bbf177c02945fb8bf6014a2b2c5af0ac918061ff85572e1d17fe9938c948bf7131c2d78565182517c65d881d3192903260648cc88bdf16b459f44f789ee1cfa2f4c80525c63c5c69245df983606a4aae8ca08b0b0a64a9c45758a9a154c8b945658a9a59422a5cf5f271630c22a2cd7117cd14c62c58a210dbd14b69938c288a2b152436b959b2b8513f61de837f01464772120c1412c6902462a991b880a7014c2dc8ab080a709040488abb14c61d740298a3513362a541c483a70b3e16fc2788345101237cc98d877b15561a443458dcd0e921ab429986cb1249090655e84fd152a298c0d68ab10b320e9c1cb88d72bf20c0c2788345100a23ec432893d26361b543668677048204e434b8ee889fb2af45318053146a024455d88cd155604ee2ce8dae826304c409d44f38d364c6a1f2c35306490c2e1d3838729960a3496b4289ab8a4ccc0ed413b80f205da048c13b012216343af8a9513a6217c3c084f08277298c5588abd119a2aac04885c30eca13f442a885725ba1e9c97595ad2c0e4bec98a8a89026e1b2c1f2409182762a54531858d074e02445558df31bfe1e943d392dd10ae582439085c4812304ec54a83a714c6024455e83dd0d160e7453e830b25ba1d6434886b08277298c09d80912e6e2af209dc28914c504b615783492df1024655888cd155604b454a84c3154204ec1d3858d2de625c404885ef09e604dc3398533054a2ada096c4fd10aa215c96e92eb2b5a4c54544903514f9014e0298a6f07d22ac2027c1dd2b3a013a029c12d00a50c0e1c595ab25aa54ca096c12d152a04ec53142899556032c705413b852e2932096c3030a2a565c53e41038b321e9444f8f491bb5014e0968a7d0b7a0ecc46b838f02062aec2968a950792201440392e325ba1e9c73f87550eae1d64ab7805f0c6e2adc09d8abd0b7a0ecc96e87590d221d74531931115561a2c1ee82390d5a0d8c1b380530c920a2209dc1ad071e0f2440387a70b320f544a58d832c0e199404e813b0bbd14b6081826f1575143eb5396a884df1d8c8bf4103825a29f41c7825d0b7a0ecc46b858d04de2a541e48805100e4b8c96e87a71cfe1d543ac81032d8d09be0968a7d04de0c0ea648abc81931c44064426f94c623345559315266613f2096c12d157609bc55e839d14c60ecc181875d07ba14b2137ca630572235c1378a9506070e643b1850f07ad09be0d68599072616f41d9944912960f5440286790cee090497192dd0ff639fc3ab875902520c0c35d86371b7904b62c68a6307260ecc137812d073a0f74a64852d95564c4454a426fa2fe298c55e88cd15560e4c2de83b30a62151454a83b709fa2154137852c8a8b298c4668aab0b1a0e4ca24894b07aa24ec403874f0ce61b2cab687a713ca2ada298ca63157a233455585c307261d9427e83b7069214c2096c75f025a2a52298c8550a5b31845444103835a4b4c25a81028a2b52a4287c3491ae22a22285c7b3116237a473f85058df2057446d44fd8b3216bc0ed85c5156e14cc2a5810f15410f9e3af9034803b0ed41a4801c87cb0bb453e41ad835a16bc2c683e707ca15349b943318cc21ad2184c6870e95014e2d180530e9106b60d6833113720c2450a44f98d162eca216c95b2c110cc60d6833114290f2e1a494a8866306b419889e90b2e14fc1e54331835a285427c8599085a227c0d68331262a261a198c1ad25b60cc227cd737143d0cc61988998885b06b41f383e5085913be20392ec889f034425d444d874a5c6a21dc141067e4c1a217ca210b8910b641285b913fd101e07580e700490f8e1df81c9036d0f6e0759654879f162c4969326864f1bfc1ed4301828e101a0d6c1ad0b260f3c1938761035a0c0428783e313a10f3e18085d30a660f3c4e8842d0ba216fc21d88f0885b0c042e98533035a167c29889d6879f0f3c2e885a90ba614cc1e58327035a0f9c1f289f9097a278c4199737107a10bc50c43cf835a167c1e783e3885a28621e7c5d30a660f2a193c327079e26d21f0c69b0eb50f6e19f872a835b0c9c0d683db079f14142cc89bd0a2a0f8c1938301134214f41e743db87b606b422683e309de14f41e583e1079e23d21f0c301035a0f6c227973707c113be18081ad07b6113c22689c52e6e275a227c5b507ce0f942cc83cb0ffa14f4458850a87c306b418083e313ae241429e84ee87b706b4bac815d09f216146d741ad94160c9c4da81ad1202266c50c959713060f6c2cc83e707ca1ff43ff8565116222a43d795ab25f6581c4c986cb026e0bb20d6c327136a113c19389b507c206b42cc8a190ec22224283919e835b0ecc2de83e707ca1ff42b281ad11621ebc0ae81631d1e264c4c1950511b511362cb844d09f9143e282830107ce0f942da83cb09f21ff429e815d11625d64285d5fd11e113f6180894309fa24d2282c327060226844da84fd8a7a0f2a27cc3e707ca16d4422850a889b165c1f383e5089a16d4282444d860214b21e5c3e707c60f942da83ca88871b5c4684437a5e212d43aa442d8a8a14c2193c44d0b3a10b41f383e5074e13e419385bf0ba213c43ae88051432166421b4327864e113421683a709f2167418083e107c6)) (q (ReplayFast.packedGroup 6 0xfdcb7540b5816a258442b87a71bfe215496e858907ee374c56c8235055e0e641a490351bc61d7c57440b5a99202d220ec5891d1e37fc2a68bdb2cb60d245f340b58b5e09742c4854d0b8a215c3d38dff15ca02d460e43f7876625b21f3c41d0b120f9c2d7854d0b8a215442b92dd0f4e37fcb0c83f72abe2f121fbd6190dd230fa1f3c5890b5e0f9c2a68def0b8a215496e854d2cb617c42e18cab18622c4c1fb8c6a87cf16bc2c4854d0b8a215c3d38dff0b5e15342e2885525ba37bc3b382bb0dfe557c40f83e715d51d9e2e18ae517b62f2c5fa83f79e220fdc3af8766883b107438885890a9a16bcb2d85c510aa4b7405f8c31299632f22f8c2bb2abe2bb220ec54d0b1216bc6f785c510aa215c96e87a71bfe17c4aaf8bcf178610745e248a38dfe5cba441c8050206512243dce8f18e521e65f78cdb0b5e076a43ac8e9194d21c62f38b1a90df23a4586486b9d1e29da434cdef15fd136e26d882490cf0a6412a486382aa401242ec3bb27a51eee0fd834e899702f451244bf90ae1e9c25f84cb10691a8635087ba8c6b18d43c2485b81d203b401247eb86a60fec8c747cfacb62c4233ac5b11bdd08d67478dff15ad02d6acb87db072e23342a685890b621b7cba0885510ae1e9c9758d8303424bec6ed80b5091204e4366867526e61fac26f82350f9e0ecc3fd4851a6aa5792424d663108b047c78381208feb37fc05e87f490871e9c46748299d1e2f520edc1db1052233a2a3c547090520de7ca90c502f6442a41acdff14bd19be06590668a8f19bc1c043018a8e0c02313c6db0c4d20ce10589a288770e3c21d40a98e6e02a2417c3c107f5107e1da841e86ff0ef41bf4821875a2082184c75f06110a8603582a08f931f24b6d4823874a2652410c1691385207e4738aee87e716b42a685a686030fcc180481d9bfe2fc240dd6032e3920666ff8e8f17a1205e1d1828d289104360868f9690235c240d147c39c124af2113c6f31021085610a924b245a08447f04215842a089c3e14815808e105a408c79502aa4f14869480f8456084491b41f183e2352a3bbc40308e5184e3bb86132141202636d8b48841f457c8b9820f23091ffe2b3942a8fc301bc04747df898e13345ce47cd8b1a1f2e2a6937a8a23011c02185108f8f034c3e347c9a35e457c109917282f305e47bf8f9703163e723e3c0d518b9014635980510d4507c60f88d5c8f87083c7e645a78b8a169c42a47c183b620a46eb47bf81c22a42228c7bf08a22c723dfc0d501ae2bba3ddc65f0d651ee62b48ede8f6b580c65d479b8b4a07323ccc7a710ae076a3cbd6650f4e201cb4a445181a630ea222c047283110e6222845108723bea228d1a308a23e6a222d191232a11147cc47958286050453d47938cda1e4605584828f1b4fcc63e86d718ed1e2619a8b828eff0abc194477782163c9a27dc6d709f506fe1df81be84d71a6c13594ca843308648f347758ab21d7c25047498a9a37222fdc1250d6112862ac85fb0eea1ddc2cf868b0eba1d2402985d30ba215cca3e84a12e26506c9ed8f788eef15640ab85fa8eeb17ec02985590bbe032c3ae90228ee70abc371c1fb0dc51dbe1a290872ced1d2e1ff855108e104c6098827e8bf717ec67880530352328460d83a7016e075619c81d48bf71d2c1d380530b1a24fc2fd476d8a9a02423a5c74b00a51dae15a83288ed30e9c4be47678a9a154c92f40238fa2008a3a8c70119551d3e3808b88835b182c0d6474b898e339238dc6970d2606b2387c0530de3032c2ef90228dd3532c67246d1880612920d6c1ad28cd17be2d885ee8d9f151430c467f8e022f9a2f4c7012eed177e05c80b718151566029867f0ab2307414c8bbe8ab3014c33f855919e6177c5a583a70bd2547a2efc67f00a634942ef84c51a11177e33f855919e6177c1d38345102634ac2bdc5bf0ded156602985df0cfe15643b1813b1696349406a82510f6e22dc85092f109621a4492c89c10d65156633f80530ab233cc2bd8d188ab319fc68c85df0ab2014a33fc67f0152014c1d4848512820e9c2788805100e4b749758ddb25f6304c30585b90eb25824349869728ce1ae40d6467f8152014c1d38599127e19fc60546c98b724c6a356c73326dd19fe2cc908e87530a6c99c83a88cfb19fc0d6c87b0c6100de0d68036801706b4005463f835a1dd231ac1ad0ecd18c60d688348c3306b44244615835a20da2ffc1ad0ed115160d687728a5b1c0465e40a98bbe014c30c80a90ec604ec2ff85450c2a14b22ffc5df015204ec3b180530c7e15162cc85450f4a1ebc97188ab0c6a40d412885fe8a8b3b5c31890350a8918fe59684c5167d18c62cc8e8f1dae2f6a2f8cbcb2996304a2a5c7db1a3914b63ed8b448153177c3b180a90a5a565cb178c8c8a5b177c054876300a658fc3d287ab0f5e4b8c96e87d5115614b42a58635206a17c22a5cb3f262a56b458283cb162514b602980b90ec616fcbac815d2b664b340658399065618fc0a09005134e055429995a4815302a462880530196302c05b967881531d8c029963f0f4a1ebc97188ab015218c42a58599206a3d7c29640a980a602e40cb85bf07723864bac80cb1af23d3400780a91e7a107c9fc9005028218fe2608c948be3094460985f117620a643cd4635a716094465e463189822cfa313c54916b518662ef80530c32) (q (ReplayFast.packedGroup 6 0x1ebc6cb8cf081c70c0401f82a9195a1c041d693970e2233c42da853f029205a46e9803b083a0a9c45986590dda2ecc9ee87f926621a9c07195310a5e079c20c865685530c04154803f0e620e746658cdf19e2339c1968c4101de206a196c5b5007e09741d888d319da2ecc340866b1e36047a180c3a7070e0d141e38805100e4b743d395e71bfe345a154c2a919be2c8c6ff87a525c6227467842c987661bfc47942a9855200fc1d38387073a1cc4164966f078e23c440387a70e920a5c8b68e41105208dc13888448593239c62942a9807e0e9c1c382b90e6e08c414682a909d2212c5d986730d4e1aac40b83c322f245d440288070d321a5430287fb0e061aec2ff888f0dc10aa640b88070f4e1e0a11fc5bd1bfe1e9497192dd0eaa12d43ad423d87261fd20ffd22703fe49ba0adc7d107d500fe11e9619007e2b9c0ad8be90fae2f7201fc03f047a5cdc1cd875f2c3208fc2d1874d0d960aa4583944b191d0aa621d87ed0fe64b8c1e6938b1bfe2ce211fd7372c3208fc5838c9d07260cba11fc7830f4a1ea497187f1271610ec36d8b46807f08f40ad803e835f4e2465f403f98da5cdc65b9619162a0e6c3af81411bfe1ea43f8803f0b461d343659635171500fe6ff87a9107a1fc43d292e311d631b41c689970202331436994ed0296189c0b0815f06b6158401f81af01b632fa11ec15b047a2fdc5f483a117ba5a5438088050a86281a11ec15b047a31ec63684f10e02201496e96090b72325a11ec23f0282056c1a68cad0e020eb4154832d0e2233c49248821047a1fda11fc15b047e3bb4663423d871a1fbc11e87e682b727740ad403f82821b6c2a4900d06020b2c79c803f0c69056e16484dd02b62574650415b86a659bc47d8297129a564c0ad48fb92ba2ef2164cbf718f62e5c19d8353059123e634584a503ca249a478c3a7071224bc5738df316711bc610282528beb0ef41ed81b711e2047a282c1c70b2e069226ecbdd1dda306a0c7c141031e14143784119a7f6542c08c441d99da33c42fa84dd083923d629f88de8a0b14143cf48f182da08120a5c6db029655bc996963491db4904ac791e891d70cfc6364783919e37fc68a47499bfe2eb21e1d17b0e8a45da1abc3570f050cbe0b183350da5090e29f8748847f0cbc1548243074e0e1c27881d5100a08fc3fd424387420e1c1e1880702820aa412142c98282074c47590c6858b074c5684253894a129c20584810049090e3f787a7033a0b14164824f0486094a475d59322891c6638c96348d1b1a343cd48e7868a37ca471d47f065123862cb8a0691bf1bfcade955e85670db41ba82b3137d236e388950100092366ad495eb1311071e05e8bf6838b07140e387fa91a711ec34d88d291af16d437f96432c29234e2c786ff2b71232605180fe90d711ec2dc83b3119113ee26e84fa8ac7231caf345298ee2002a227c41b0d36280c294815d0ac6113c0dc4839abce20e443548c98b1e13fa461c1372b8d23062cd8512917b0e5c48b48ad8dca038a400c801085113fe26e84fe8e131654384487b874e25da43ccdff06be579a43acf092c1121c637f85b52abe211cb0a486fa6160b2a435c5352c81008e380802290d3001498b91b50e3a46fa179d35b05e65b12414c35310ba0d42400c7c50c9a507c1414709851a0e8c4b146f1915a3a3a2aec8691d1d14162ae92fc897f05040a18c8a885f16341fb441d9ba605a425f43e78a9a10ba176c5e70b1a0bb21e5c3b12e5e200438387090ecd0bb605a850510de0f9c176839d2e6a215442b92dd0f4e0f2c43a95e72abe0abc1aa8c390342068c5f78879026e02c4b278bb30dda0bc454780ef08390f2e2e1853b0de10bb61f385c32e6a215442b92dd25d60bb43b28ce10ea6376c3488d6e85db5cd442b885525ba4bac3d38dd30dfe579caaf8355034204dc1768cb907963152176d2fb0d960bb41e243e787ce5cd442b87a72c3221ea1f3d73510aa215c96e87a71d1e374caaf87530d2231cc7478c9118d230944148ed707ce21aa437c505016a337405a85af0a9a596c6f785c5196a323442b82af06920e646f196191a3121a60a0833f27c914162c6886f0a0a14ec2d780b50b8621a443886f18ebe1bc2437c505016a163443888bd07ee21ba45ec0b50b5e16344348399117a3bf2438c3f710e122f6157973510ae170c3b283990692378c1fb8b3a90d35cd442a92e3113a21a2282c5af016a163466e80b5166e0ecc2a6965b1bde36ac12d8cb50a0a323245dc0492e4d0a1e3d282870f5122b60a093e4903f05a43859614850f20f4143481b846e21120dfc1cb037d20660b4816514551db62e1876c8c6b18d404447678ee2185205ac5e701691bc642580908b1306ec1de8a82897f1c2cb0240b5816a1bc429d85af0b1212fc2e246f180a61dd437846e9863202fa1f3c96506ee0afc1b3831527b108d663294cb1a4902d61f380b5046a16242d7854d0b8a215c3d38dff10b21dec42a92dd01de2fd440c881b0dfe579c3a982af06aa1a440d081a306ee04dc058836716aa0d1cb61872b0cb21b2c17886af083b5b9c08e4235816a0f9c4b280ef046a10742f8c711017d10764b0885525ba1bfc3a980050d220c7414142359b4216a42c4854d1bde171442b87a71bfe1074a548bda816b0f9c2c485af016a15342e288570f4e37fc3d3858917ea) (ReplayFast.packedGroup 6 0x18962e1854d0aa64b6c3af957b188a15342c685c510ae4bac3d385870162129c3398ddb0a5f14bc53341a1872616340d045ef8aae53fa094c3510251107e6e98a4082630e64312841f14b904a652e93c106ea04c2064c2b9003a04a41cc95b302520ae400e875f0eea03bc6d092db0b521634064854d06f7171408f837b10ad16b626684c710ee2ff22a1c5c30fbe150a2c3cd832e42299a2a1d43b1489137642b87a710aa4b743da8587119e150a094c2ed0572007425080ef0b861a542c6876509ba16b42a697090b8a215c3d381a1034604dc058811d0d3242c42f7807102511a662a9855708d21a849bc94fb0dce01f234ac39d0d16099437586e5024a08e414186af0c920192094c4dd025210c22f7d0b109664ac226ec5e719c904a625a84b325861934958401d803a137405a40d995b6233c58f401d80ae02d406c85af0d0204a400e82ec82531a042c68b4b02520bb200ec485003904a63e08b450b861b8200ec54d075e16c42f7858b0f621714ba080e110aa215c975801d131e04a497d8ea32e5e1ae434a8699035917be2c683af0b621ec42e2974101c2215400e8cc082530e54094412d825a28e22d3d2db162d150651284c715c104b62638b4281b30364176412984620ebc2d885c504b6596c6d5937b05d2215437e86fb0d2a19e43fd861502521dc206cc0d902fa04b2261c0e101a62ad206ec0a30049036609680b5098602d42a6858d075e16c43d885c504b6036406e80e110aa215c0af8ce913522fc496e87a725d6360cb038ddb1bd25c9401a860b0cee1bf437d86ce89870ebc2d884f90986161c2a087790f62215c07087a7119e2fc2261c3e919c504b605a8057164217bc1d185a70b1a0e244b883c9026e201c3d392eb2d8e02c427c8b4b025a2cb42618b3e8b4f2d14b7785a68bdf0a4456745a78b0e2cfc2f785a68e57048c5ba811e8e17047caea812283b72fe40ed8cee870b0e1454846d19116577a340d73705d902d605a805715d60aec614412d87fe4de43a194fa816b015c05a854d05da5cdc2c6812d0b625d042e2885510ae4b8c96e87a725d6007461a89550eaa39fc9788de91b06581c97d8ddb013a05840af86650df61bf401a86d50d9d04b62c6854d07322be42d788e90b8a04b457640b580ae179c2e18aef016a1b4462186df10ae4bacae186808da302d43458bb315de30f436885b10f311b465e288cf187914361ce83dc824f01f428640b5816a30e202bc1270b86015cb0c86d1185a0bb42d7858b0f82309c370c54d0da7171430088568da34b6c21d4057824e179c61082ed187e16342d7973510ae20ec3688c43073a1a2c02b84f90d9659ac61e46d18b1a30fcb9a88570b861f04340c601187919f681a8711258d15962b28bce87e717b4aab4127824e13742c683f3192919ae2638c748a7359445ef41058a721bfc08246358c6a33a232bcbe1119e32a2300c5a10f4e4bacb038d8325f6376c09b80b10d9619cc25385798af2180231ac7db19c518062d086010a2d189e53087db14cd18161e285ff8dfe1d422b0c205024513762c684dc87970cd4b0041278796049a2a2c5a127220ffc9bc85791186145a093c5e7024e16bc176858d2c3213e42a685c510aa215c96e87a719c6557c4678c12824f179c2a28ce90a9a2fc40938ce48a8b4b6c2c685430b1a23a4660858d0a9a23a40938cbc8a8723a45f243cb8d360ec43e641ad8b5e16342e2885725d64dec1cb82e90e7e1c0c0d64127876208c41c9858d1b824decb9782e910aa215c42f86950e1619e43fd87a70e060f2c09381a08a5f15642d596f11b82594442b884315711416305867c89bb14e4451443b8e2217a4002441da5ba220a1f0c0eb080e081436843d782da420a1e1c1270ff5009e29c85ab004d0eaeb9a968310a90e862e1854d0aae46e21c2c58d1261046e08d93f886b71b643958893112a2104975944c869b19ec05e8f67270d0cce47691e90cb2542cac69560865f0ef4199432d85d63f92180c365223d0bae223845308aa3f9a166d1b11f42062486742c580e64db42bb42ada19a42dc0c18f7e85532b9c1628b06854f003c7194257811a022c012423f8ae606ea040c081108e3d520f3c2eb063d06be1d3881280bf0e1443795f4807f00fc02f97370d162ecc0d78bf701c6305a0d7c03f073a017c13286cb0d162ecc2d29737035e33b467883930286164c2da9305170e20fc23c87af2b8e129a0d7c03f00be1a2c5d983a7068a25744098d288293030c091405f807e017c0a48f112c321d7c60b8ae7206a2fa40a181630756152419a934b1251052602f8bf712ba306a071c3a7120502062da881e80bf00fc071875f206a5864788839300be34546628b470b2e02f4b6c938a80bf00fc071875f0a920e4c7889619206a1e0c3d287ab25c64b743ea805f066a0eb4380938b1e722ce405e8081076e2b445a08b2f0b721a843ad86910d624484339822f04ae087412c4081875a4b74071961915ee079c5a0405f807e038c788875f0f061e9497185490726586481a839d0572265c58a8cb707661d5473f80d100be057c0a486fb035e30cc1db83d706563ce45c58cbf00fe020406d8545055a04743fd971f045e0b320d7d2e3035d052601f875f206a586458a83b3047e32fa071c30119be038c0a441e78b720f820a4c03f109633b41c981430a0a)))) (q (q (ReplayFast.packedGroup 6 0x98e17282630ebe5cdc387426380ca0ebc1f482631ebe1ecc97187a7100a0e1440b8566870b595c294426387d20ebc2d8858d0a9a1ec49bd82630709034e51c80d315f110be3e3842e857f114415f40d381ae034c5a1434f869e026226fc07d094d130e05c8bee885f130c53841958f521e8c0ca43cf80da05ca1bdca2503a6288a15fca690f7e28b20c7c33f031d06de10891d8827b10ac7c78077036d028607785f4804f04f429d85ab004e162c2e2885725d6019417684850b8618043e0839725f6376c1e786d50141009e50b813d00ca009c340842f1611009e50b813d00ca009c2178afa827b285c02b80ef0a7616ac09e858b06f504f61768a1700ae019407782bf0d0217d409e8c6e857f009c1768a1700ae01940778c7d17a21a2c4b0858d0726215442b92dd0f4e1d4c0d186910162148415f40df81d6543406dc06d024100de01b84b701be036c412863f0a4a1af426f41ef806207ba129c5a104a5189e2d086f0869b0e541a646258776534227dc59109f517eeb6e804e8be3164cb3545ad8b6a59122d3c0b51855007615c801c8b4b106c706435f86be37a22bac57523de092c8154575a41e379c92d41ffa28208448a141e98e0207a414581fe858f0cf40e98299058d159eafa8bd6879f0f3c5814543817a295a297c0650cd5136e26d88bc8a532f141f48bf08a431abc2529475023913e63d28437a5c64b7421b44e1903a336226ec651294111f62ff8004883f17c402943c385b219c21d5c0af083d0e8644b97248663231cad542e58b1a0ebc1d542d58b1a2154b9a423f817202dc56f42398712208a0fcd2850a4e4a5a0d6c507047d03a617282d481b317c4250406580ca0bb2050c5c510aa4b8c42b83b326f636ac3aa8e7f0e06199431b87070a4a18c49b984b7014211f2032c54d00ca036436f88550766162c6d586fb0dfa1be412d815f02ba215c9bd87b101d2170c39b8765100635c424282b9003a07e4b70823907761dfc0fd807d239219940d682b90662007211cd2eb0f4e2f841e18d83048a376a0fcc4b50c6903660328d7101b205f403241db877607e43bf40d980ca0ecc07480d909f216343d8937b096a33a206cc065076616c407482b9003a076c2c6868b0b8a096c9bd8dab10ae057434886f90f4e08e432b87730f35019606c80e90b1616bc2e288570f4e1cdc03285c310061d9456d839505d23d248bf40d981d2019406c84f90bce2c9206cc5af0b1a171442b87a70bce0362198c58b0b62171442a92dd1bd21bec42b92eb2e820e54b9282e90daa19dc1d040e98a9a0ae400e83b701d2137419843c38c6e0f0a26ec5b10b16171442a92dd1bd24bc431b92e31cfe057c9aa822f0766215cba083c38df64bac1cb8ddb25f61c0c3fd860b0cca1d9a1d0d2dd25c60ecc9aa8e7f25e237a4117815f0c6e1c0c3b387fa8663153407483310b16170c2d786d286630cc415783490b160e642d796f90b890cc603287db066103a696d80e92e6e16341e1854d07410f0e15c801d2e6e16341db854d0b625d042e28cc1133a215442b839326aa0ecc3d3822f04b61ec46d581a107861fec0b080db0df604fc29440e9ae6e01942c6854d2cb6169a057c23701d2120406080ae883f095c090812301da08121f1c5f10e9d0e86ba08bea83df016c105886103dd0cc62c687ce85bf17842f1868c84cb4edcb5c423faada1424177420fa6b252820e6c49f023d072622092a8836b01149734193abe2203cb589262829f5bec9ab40c9811e5accaa1406581920ae400e806507421db417685f107ae0ffc2d083bf02521b9c27096e10a2e053c1f181c903960c74a464131a1ae061c7d341298d4201f419885fa80cb0bb403285c302524b6c098412980ca170c094813189f21d92094c0650b420ae400e80c90b560efc1cc83d306561c44002819301de03cc09481310a9a001c40091a10a4e148488981b513ce11e42c6937282630ffcb2c82cf2dbe53fa094c2b9003a01941df839907a60cac0c980ef0b86155c09482cf2af608fc9c641298192170c2ab85330572007403283bf07320f4c195819301e603c407785ab032e04a49f881c91ed64de49c690830b1a1aac2bf81310b8a09c442a84f525ba107a094c0650192170c2ab83ff0a660ae400e875f077e0e641e9832b032603bc2d08a5d029e06ec2b887ff0a2e19cc35586cb08e6529427a81288327032415c801d077e4bb40db85710ae6057452e81cd024201fc0368bc7012a4d242998dc1032621620e6cf3d14ba16842d585c32af60314800854d0b1a171442a92dd083e07349c68556839b5b7462341298b5616342e2885510ae4b74975841f0e762752032c20f25b6170c2ba81290a9a154c3b282af1ca60ae400e80ef077e065c1ce868b04ca073442e8f372362019416f827504e2452c357915f0492197c10385ad1475083e26e82b9003a04a4077854d0b86154c1a88765039b0e7434582650b4a1bac37281250d5e08e40e686490cbe083c2a144dd8b8603242ba82b9003a04a4077854d0b561d7c2c685c510ae13743d392eb098e14bc6ed8f490c4d04a6064854d0b86154c15c801d0b560efc09486950b1a1d942e292db09ba06dc0909077096a12cc03691b3240a4682094c2b9003a03242d583bf0b864bb40db85670ae618943b2839d04ca1bac3728125050a0a0c16c81fb0251) (q (ReplayFast.packedGroup 6 0x1efe20381b88ad715aca8847b58ad653e2183c59d060e57ea19ac54906691ec619f96bc89b7166440284db100d16b62d695e68f370e9c43a47998a7e58aa3cbc33f06b51e0e2cf89148a5b1bfc296434f87be0d3a3bcd6590887013409143578286110a19ac33506ad1c060d485918c7e007432b43cb913a30020cac141032a581a1adc5b50dfe14fc1ad43ad8dae1644b9c43578e020eb436b83cb286a0d5c44945ad908e16b22edc6d90dae2f622d7d0c71f2e0d26a6a956684db4e442b986f682a306640cb815110b603b43c58009009205cc0b8cdeb1a7a05ec708415186d20edc1e984ed0ce606641369329001a01d4035971303ba05446a08937147628fc0a08d9b02e109b60cd8197069203dc0cb819904da0da403a806b1a7a1dcc2d78e41042238f22d7c1970b62176c2d747738ec656ca3b6c0090ed313b43398eda85270a4c2e14609a3123e840c390ce8aa7154c121874d0c111d9eaae86008eb7186c31086b48e9f11ac0238414807f112c3a7401d803a00fa0e3c01d038d0b8e00e82e28ea3007443e4305803a0c123a7c01d1c5d1d3600e96a08e930074b374743803a35da39fc01d15151cee00e8bcc8e6b007463344d1803a1342399c01d1a351c9e00e8a968e1f00746884707803a2ab226cc01d09b1135e00e84d68e0700745a346fb803a34b2378c01d1a451bae00e8d068dcf007467846e5803a34ba370c01d160d1b7e00e8b228da7007451b46bd803a33d235cc01d19bd1a6600e8cd48d2b00745ee4693803a323a346c01d14fd1a0600e8c9c8cf300746504675803a31ea335c01d1949195e00e8a648c7f007460f4637803a2b9a318c01d1829186600e8c0c8c0300745fb45f7803a2ef22f3c01d16fd171600e8b708b8700745af45b1803a2b422d7c01d171516ae00e8bc08b4b00745d6458d803a293a2c5c01d1745135600e84d4899f00742674587803a349a2b3c01d13f9159600e8d1e8abf0074559454d803a2afa2a0c01d18c514ee00e8c5a8a7300746204535803a2d02298c01d192d14be00e8b4c8a5300746854525803a33f2290c01d154513f600e8c8689f7007460144f9872617da279c07b00da11ca112c4f3043e08946a544f39aba087476c41318262463a266d3c50f2a440a23cc5512ac5113e86b911d02f63e9a1f8c3a70fb90206679801d19ea11e459295a718860fc4299808119ae16d437f955f116622d467493310efa113a1f8c3f1164a33cc23ccce90102335c20d83b30a7a579c459933109f10fc600e8ce919e633d42df95fb19c213ec00e8cf50b7e2e9a040c01d19d233d42798b250b7e569c37b8c4319de164c0a18cf30d3616d41d884ff099a20e4040847919c20fc4657933d018613f216cc125050b0b6414244fb899a33ba27cc165140513ce15d8cf2899b00742da8cf510d62c942df95a718860ec434d8081195e0ef40dd815d0dfe56fcb0a44c78e661cd401444b7906a2a9a086d16d021a40520d4c01d0351124e07d906688a3007446d43f796160924125902687cf0a448b643a18b3202f49c3867b08f6229c4548827079a124cae081a4870b01dc9024167975e059c00240c7874a36e205ac0b5018d0cb62de8ef0864f0c9c58186d716110c9e36c880885db0bb43e18e09251e1c8496542ed8d96213c70492bf0e4e4a42175c59107410ba600e932e85cb0cb4175845708964a8216ac01d17ee56ec63d42a9803a0aa2144c01d17ee4b8454b4263803a5ada12dc25b17761b645be425b8dae1b6c5c041a18b7213ca0bec6ff07665892096c535274e13ea082d5cb0e7d02d640292e3296102a600e9500814314d427d40658462251a02bc01d19cd009e1938893112a4b743f796170ead0076032801d204a015c176858d004e02a405088e918d502a605a8057004e16348128b0512fe2f6c0548c94816b015c17680b52e6e009c8128ca2816b015c81280270bce31e2054c395076616bc2a686df0f960a246d5825b0f620ba442a86970d261bec0af84b70cf218643f4882480af02d402b83c1015216bc05a87c105da04141cb90250a762584b2882e910ae2f6433987a71b0602c49bc84cd17a5041605a8057078202a481285af016a1f0453d82ed14aa0e5c39b858d003a14ec4b082e910ae19cc3d392eb14f2161c0d08f4925f602c409b86cb26f212a453a880103ca169205ac5af00ae409405a86810a9a14e205ac057204a1a0454040578bce015c812852e80af40942f38a72806f4b7497183b30eaa39fc9788de9038a00da00ec5af003a37bc02b401d803a409405a401d825a041400e817d004e2c120bec2d5025a00740be8b090d02179c57d417d825a05f43cb826282fb04b4176973702fa2d0a131cb1d02fb157cb32412d825a19d405a412d803a04b42c583e907ee19d464a412d8b62007417683e9025a37bc64c412d82fa16c4b9b8def18e904160828263025a2be416a80b4825b098c0828a2715aa1a043b48aee820b04b417283c10152041409642e5825a007413183b1070a28a4afc8a2c825b098c17282ed2e6e04b2172c263003a0ec41728385898e163458e893f0a810b962c68a3914521a045038a2c85ab162c2d783e684c7098c17282d50aca15642c583f685ab098c2ac82e51ebe4b8c16a42e585ca02d4b3284f914d50b9600e826307d22ad42988a7884c716c41318def0169) (ReplayFast.packedGroup 6 0x52c1db963b2b4e00dc37c92db03ba04ac0a841dd8db21d8c2e985332c5104ae96d80db03ba00dc18b8763025608642e9891901f1052e96d82a901b6569c0a5832b076e58ec5848397006e1be4a1a8b03158a04ae01b831701b64b6c3b1812b03ba08642e9864b01f21c3423685e52a1d0aa601b86f901b60edc0a583171d2e034413f83670ee5052e96680db854a036c01b86f925b60aa43708de911624bac0d880db25b600dc37c82a50dc237a445892eb1bb619cc97d86cb2b861a04459877b0f4e16641cb85e70296151427e865b0a9e1cb2154c2a50296036c96d8391056e0aa436c9315114a1fc40a082ca856f00dc37c8de911624bac98a80da854b00dc1db87b727c2080e4b2935116c506c634a93870d2506ae5bd914482974b6c09ac33f068e179a06dc01d0b564b6c00e866b006e1be41db80db06ce18fc0e981350b0e16e446e8317103a09fc140852f01a21a441d985d50ea904d600e92db0cd600dcac795932a1613d418e83170676221a06dc01d25b619ac01b83b707a60c5c18c814112ca14bc06d958f2a1613d206dc3b707b219ac1c786f927461aac31f89eb06be067201bc0db0362007401b92db0cd60cac3db852f02820eccb5e86e481b74b6c0d8832b2b4e0edcb1d813502a2036c0028203076e58ec3b181dd0ba606ac37f8551183a052c69542038dfe328a0d5c1410dfe307468481d3010e4304a488f9082a32b4c5c083b302825af45df4135a5b606c43a681350b320e5cacb8763025607748ab917f0d220aec4ba824917b504d63a6813501b6047c09080410ec602542a885d2826b04d413d92db03621d3407695a706561dcc3b181dd0602174c0ae86f50aa2025410b8acf06b62b1209ad2db03621d34095c3b70255036e07680db064504ae3b987630d620d9c2e986b30c2e0a042a887bb0cc500de1dd81350256080c1ec836501a206c43a687b709d24b6c12e810102a20ca413d8d6f006d05463db859925b60eec0ae8315035658848bf85b122d6081c8ab412b81da054406881b10e9a1edc27492db07760974080837506fa09c413a832902ba06ac0958673006d04ae2d0873706561abc32c86270256138c2e085830af21b2c1f9941125f60a9445285332b3106ae39b8803125620843d285bd0355080e0d883d1026a05443a692db07761ab415b831506220a041c086a70d5204942bf8003000e4e442028202856f06c41e8813502a20eec3568599072e4b6c15b828103f60c4c00384c70cc21abc33986890cf21d0215bc74d026a03b496d83bb04f61a9c35481250652077415a885b0c4e1034101c6792c1a18aa09ac1b10e6e1d343f78801061e0c8c2cc839725b60eec10183d906ce56c434f84ad023e048405880c3040a02542718129026a0adc09b86cb27d20692256c6791bb64bec33986cb056e12b409086b50cc2449a101d2db0362046439b874d0fde200418781fb06460eec1e8880f0406212233cc5990e6e22a41e68e8f1005080e1e881190d4e1aa408f81210cf202c40208203012a131c202862b0d96520c97d480f900216641cb83bb023e048405880c3040a02540cc84e307fe3cdc09a8137034a1ebc4558ddb25f613dc33986cb13e20adc31584ad0d5d1fbe96d83bb062a09fc1418367023256cc35493a3101d1ede077881d0bea206a01bc599072e1d04a49891f113e050409f8139006e1b8210cc1932b1e085e10c8fbd040e085a2d8c5e710a216c23a6c73725b6055437987b70fde1d3441388250d01209e96d87370e9a1bcc0aa8143220520761dd80ef2a1a0c545b147ef8f6e4b6c3f7881c904b0504881481d8e6e50a23f7c3bb0f6e0f641b395a703624b6c0aa83970e6e0cac19393ab0ba6077429986d90fde050c79c90c5043a43023f7cbd922fe4d5408147b78ec64b6c38cc7370aa519e60cd8151108907760ee93fb008a048a31bc6f501290c8e0d892db2c6203b440041b1903a4f641b395b101a20eec1b2832302ba0ddc1cd80990cf218dc3b185ab0a5e18fc2de83b303621ecc3db87ef116e0cf46f481410e3224a231bc0990ec620749ec836706ee0eec1b283232b62034433c815d0db24c5444f88a525c61fc40d885b1048218da33cc0990ec620749ec83672b6203441dd8365064605741bb92db0dc206c43db88b72bfa19e2410d5970a5d207640e8098903f0fdc819481d87764b6c9ec836507360c8413d8763101e04643548121102f2dec072480f8b56565c2f3421b901e086c8f982292425086e111821b24c1203e921928d043e47f2404c5ab0b8623342d248038cd61a54466869290030eec4714707816e02f438346a3816e3532246c48d165253dc26c46678cce34ec35147f98c8e59323fbc0b709851336379815509991fd69e291028a730e9c1d885388f8713f436c85288527050c340428f851e0a4a10cc219244d01861c38061078d0e8e1d187c2806f16f401b44a78cda129a3f9c7ed087e3fca3f6c1c908a610f47f741c988ae11540e447e988c653ca3f3d1b31f46060c88c45698ad2546a3efcac716ca0fa45c84789868a1e221f2c77f07c91f7617882af06a10bee17d92828fa3445c7d0817b219d1f3e88c817b21a11f3638887cb87c600123e3d275091a411223cc47926c91f0e1d28ac2831b063488942ad855a1f0c0bd818922251f0e7ce817f1f151f066bd973308e9))) (q (ReplayFast.packedGroup 6 0x4b742df95e7186e07341eb82c70b0612041d484a50a1206fa1d4cf232d450b1e28087b8837f12a4a5f840b037d08f604e80bb0d3208f42998cd30b6a1bfc0c7815d02ca07344628b18847b02ec04e86990752335c11e85bf013a02ec34c82e30b36126a11ec0bb013a333c05d809d049a2a341d48cd7004e1b2c1718b19058e33345f680b7071e1a6411e87b30f4e067409b88850ae216ea1d4c6d9004d0a8e04e80bb049a2a342608ccc804f02ec04e8cd30a7e1bfc2da82a318e20e3c0a0833f004d0a8e05d809d0752335c17186ed236a02ec04e83a919ae334c34c875d013a02ec34c82e30a660ea466b86ff0b6a0a8c2df884b18e2063c0ae86c503990a8e04e80bb05450ea605d809d049a2a349eb8bec85c702ec04e8bed01760274668824d19a614dc0a18593151a593c3d487a305ee2e32126c24d03990b2e25991a6849b02ec04e824d05472c6415d8cd2849b027405d86990b7e569c1de83db037630dc9fb8cd302ba05b405d809d19ae579c46b88b119a24bac6ed86730c4e2fb42b18ccc82c30e641dc85bf2ba23864bac87630ee640d4a5a40bb849a02ec2cd8daf02c102ee12681610b7e02ec1518dd70aaa57ec67c8dff17fd0a8e1268161133602ec1514161849a132c0b0425182821ec20b0c0bb04a224ac0a0816109f230120b0c0bb04a224ac19f814102c2093404e840d075e5af4684425184a2058412682e314ea0adc6118c8101c20b2a171c25102c2320406a82cb9d2e1bfc64242a39a0a233c602416181760584598892b15fa094612687630545058605d824d0ec2058457e884b1656233c56e416181763a3c2cb9737164d02ee126876304a202ec0b08afd054740d4281416181761e9497187a7113a05846424251849a16fc12885d10ba6166c2aa42518ec6093205dd57d039a0ae405d82a302aa277437988ef21a502ee126838f0f521fc43d292e304a22224b9b86cb067e0504165899b0176074c1e58adc81772d5c5cd80bb15910946126859b0ec61ea43d187a525c6050419f82510b7e5d64b3e85ce84a32cc444e8d08849b0934128824d09fa565c27e81410a520074b9b85210a4a162c04b80b901063ddc7c496992d3d094681a81cc849b1d7c294959709fa4b6c0e6423d813a094458c41618a16073205acdf706ba08f204ec161013a0e9c1d480b514b62a742dc841d0ead02d605a82e317f902d61d480b5261e16e412643a9813a0f041c042e38752058605a84fa82bf4b740b0415b861a128205ac38905c61d74216815b013a0e9c1e0815f10960fcc2dc80b515362a7c23d858f09fe128205ac0b509822c9a05ac09d074e52c405a92e3100a10145ab43f3813a0e9c54e8bfd19ee0a6c988415f885a056c04e83a707e6057c2978c8082bf02741d383392d2a2644b8d815f100914be57e8c7f29b629d2216c15b05c61d74286809d078212842168eed15fa320405a8a7482bf057c54d450f92ba12820adc15705c502761c4850f0b7a0274171875d074e0aec1a2815b263637cc3488cfb0d161ac2287c09d05c6055c56e8387061a2cb204ec09d0a1e0aec5d0450f85c613ec1c5895d165a569c1a28c4b0342340227dc95d1a110b8e287852109f60a6c05b86dd05c5143e00e852907160c343754503996605d43888cb1227d12b688191050e2e43ea216cbed17a63bb460042c781760e443d28a5b29a62fb205dd6cd100e10b428182e32d2a1a6405d85a307360b8c15c85210b1658742c240bb8a4202ec17182b9095a1f0c45288a70fe21f54163858a8a0710b400e88cd0a5110b6b6687b31162165c05e85032bfa10b48468cd2885b10b49c48d008a0737fc3d587d5017a5b3445895fd039a156425080530a16380c642867310ce2e82265c9b1039912b629482e30cf61cf2216c2b7189510366268cd7056e2a92202c3c9053a0a5c52d4161abce12820afc10125ba0f042ad83812c11056e15d8c00813b0d0c1e083a7080a128468489cf07160f1c40292dd081a2cb401ac38b074e0f1c40292dd25e216f49718ef11046201c97587a72c0e376c97d8d830c161b3401a815b02c2057c04e86fd0cca1b3a206c6eb2b4e312ca658d00880b1bfc2da8343085908fe11f84cb145d0a4e0a0829287e71a8c3f243c5a0c644d43a19138861b16d437f824d868a1e6a030c3a700c101e6a52944100f211d41f98315039b32cc1e24079a8820c5403c95592a9a22340ba94d5049a0c3444895a708de007435781cd1a750fcea20831508660c340e443d183520ba21afc8210dc10d6e2d395970e690ba61ad86d305d235c439f42e985d20d7c1e8868d2b2e153432b839b0d1a143c2c643d185d240d41afc35f05d10e564028391a5ba57f4250435f87220d7c346439187224b6c39f435f8ebe0d7a1c8c35b1ae21b4a1adc35b05d31c9c1c4874905d21e6c1c0c6ff09410d6e1ad868d077236c41afc54d0b324c9c36c88a50fe2195c120858c86b74b6c22841c7838e1ae21a4c38b072a180219dc38f071219d218ec10106390c8e08080cb063a4052174c5b90abd02b6056838085130ba4144431d81721c1c30c43139f2a0d248624311828202dc86294c720250c3eb678868856f1d8c0a841c98fda07243f98fec855344440bd90ca83bb05940b48b0e82a300dc0a5c3b7069d04ae0aa85032b49036e2f2976a806f036c966832b01b6) (q (ReplayFast.packedGroup 6 0x4d042cc959710224f5c46681030ce62ddc3d486cb08e64b7415783d70ef61d4c34886af0cb21cb4195816f029e094c1b382f90bb9164e0808a3c8b1f164c2c7851f0a4e42a22c7cd7f20c9162e08d83510b16163a2c9d0ab215e1474834458f8226163608d8f968b17042cb4e82a120e116163ad91da8af32e4c36b8b988ae313045f8455f87e22b4a2adc00512de1c8438f91ae851f0a3c2e282990e75153e051933c893722b424d454d96ee0a6c5a84237846e03122a3c6c70e19133e1c88f9a884752242124421899e108a20ac06309661054210454581fa21b426c44cfa776133a268c4b106ed10569dd84d0801b003420a453da32a111c8d74537a9e61f14090452fa33e112421a852f23850d0e1a18034871b040499083d10d250d5e4ae8c0a867316644a542fba3163e8c0c09118825b050c09642bd857a0bec93d852725150bee28e82fa86073e5c8c2818322190a8e2d98b8684df075451c8a2f06ae2892127c2bb0ab10916ab693bf1a924cf2116c6cb04b60e6481a817726d64e82050c143014107a604e8fd283ab075458f8acd00be28cc571834305462d120eacacd00be28cc571829904de1c0a02fcae30e060754966805f163d07560ea824500be2c7c0a8903515e62b340f48b1080bf017c11642458e061d8c3ae8b1f045b091414b8acc83ab1c0c58181d50ec61d7458f95f91691075619581d5163e017c1d38b3d0b720c9c38185d30a66589c5a241d586561c0c0a88af30462174c2998b03071a07545a48db1167a0ed45a2869b13c22c420eac6d911be2d1202fc3a700be2cd443c8b4480bf1c0c3ae83a70a1a1a2c1168b0302aa1b2c19c814103aa43fc127805e848b2d24571859907160e9c47e95f928920f544a58883100e182c33b92dd0f4e581c6c18b3d027209142dc87fb06061d5c3ac86bf0ee21a5c30a412d825a5712297d549235914a617485bf145a149615d805287030e04002452188920e1c8c9450b87224682281d265049e40ea27fc5b50dfe1e6a219d22f249e081c90140898866022226cc4330cb9134621984d089af10cc26c44cf8866135a1fac43307e90fe621983f8884b10cc21244238866108a210c4330841132621984ce804f132401344c5898a009a25ec4bd004d112e225802688931124013445588aa009a22bc53d004d11062208026887f10fc013443d887a009a21ac435004d114e22b8026870f114c013427fa6b209fa1bbc43f06ed0a8e1c382a2891b1124246428982020a2201fc033007d13f61d385ac89f74fdc00e44cbabd200721d7c0811531046608c83ae8973175c1d744a98c361d3a24dc783075d055e0ab801c850f163c143442fa9e6552417240d3885e034a223c447004d059e0b38e0e8923151c2c14085810a009a23bc01302f111d61a28a8e88e711cc5ac829b171d11ce14c829d17dd01b6036863688e301b4aac928702e510e642d8282885b1f3c7d1441d8022006404a441b8156047a016c471005a009a206c6550c920732202cef3004d0b961728477004d0fceaef811a87bb461c1e5d18320e21d0c8b643af803a0f421d4c621114109fea5294a104fd0e4620d802686ef133c3a8882d000222ba0cec37705fe0e3c0a0831d033a1ebc45587a90fe204040659635262a0d261a4863e86ef0404065831d05fe05042e185a511a20d242d5435d85fe0d2436c85aa869b0bfc0a0831d0202032c0d4886286931d7c8114323853218fa17fc1a90d2a02dc08085e7053252e20cac5c30d2a065431f42e38282050c5ec42a5854a10aa16ac6a9240a02a2163c6ff00a50a96902966d086108be79e8a5d0189080e7068203205209248274203848e092c90541d19d1e0504af641c9ab2e14c20e3ca4b14a2027c521411b868e1e2208cc39d01df1d741ee4087810e009a054c4750392009a04dd5a701360a94228409b81de25940548a5d013502a6ad381190152007407783bf25da16a42fa811b03a255b40e380810d7218049c3834d113e08bc1ae92dd2c260dda0e3c809068245b48c082970e0218641f883a70922219208dd5a701de17d405483bf25da16a400e811b071220241a089cb22da41c4a528297230618c425c931a8237569c07785f5023202a400e80810d7218040e3811b2b4e007404080ef0bea1ae4300867b069216640e38137267e069208dc67b05de1b2ca23411981522594ad380ef0236098c10186750282046416a90da8407569c10180ef0bea007440183a72b4e03bc10185f5003a57e447087328407569c228409b81360482054c35101de25941df85f5062a206c5b1409b92ca01b4ad3801d012a10cc3b287490d4210c404d81cb06a202a49b4409b92ca03bc08083bf04ba026c79e823704fe080c18a9297214e4a1431e82fe85470a6c406424d8f8e122c821423d87a2128411e88f90e920ba41a98322847b1a547768600839b11cc0dfc439004d05f62db817c8177074c2d5409d8a9e009e04e80bb004e0a8c6674027813a02ec34c82e3047a31c42eb8cd7004e166c12681bf0162360c3d2839127be2c620dfc09d0176009c0df8a130d3106fe05d809d0d320b8c11e8c710bae335c1268a8d0ce64d045f64027813a02ec11e8c7105c61a6401385d719ad009e05d809d17da1a641718cd3049a08f463880270d96166c54688cd26823b5c00382bb199a19cc3d28b190ade) (ReplayFast.packedGroup 6 0xc3436f400b801611420b0c07f060606040c640ab8156153a0a6c621102904162ba85f906ad024604882e90ec601941638711020a032c2a19056820b014c2da8331009d0246082852501210416174876300ca04f402780cb017a254c029409185d21d8c81a8a29262a229445387f10faa0194048867b009d02461748763206a28a4511833d0db20e5c027823f06f6095475f825880cb041451780651ae22a12032c06514ee024496d8a8e81230f0423a8105145e0e241e083952d0d01960828a2f00ca02445474065820a28bc3eb8a85076a565c0328aae820b014c0828a7705d20504547975902ba266c3cb8aae820b050454782e925b62a141cc899b155e16641cb8e192eb201cc0ae83351552014c2cd810502ee1b2c271814d2742144c23c851682830f04287413d93765d6209ac62f09ae537c26c40bb87124c6a048c3952d29013e027805280cb0e6cb1c82e8809f0ba44ae8a59009e29543b1903514ae1c14388816114ae0ba43b18a2502d605d489f404f867e14fc02782e900ca299c4cd817d14490196027833f0f31013e17486cb0db22224533403b817202dc603401d955e02f4533400b80160f44027801d026a0ba417f852b071e0194b9b803b22860c8c49587a90fe2587a032c00b07a2007417482ff009e067418e80cb06ba3da4acb8348809f007400582e901224fec0ef95932b3a013cb5783090a66067418e81950a563df41ae403b85fe565c05d863e803b002c1748091077a0bfc25085b512ba14fc37f818f02ba06ec2b98057003a08f49c8868b0ece1af200ec13d0aae142a005c09b00ca14e400e87650e92007404d803b0dce15040058389034100ee3a4801d12ba579c01d86bd11621964975850480cb026c00e92db06b6074c19580650362007437285870cd61cccb4b82430d3614fc1c781410b2e11ec45888b3116a1ff43d387a30efa0694058811f0246034403f84bb0a460642032c01d25b6026c1ad81d306560ccc1ed80910bea034407381e7080e0cbc0e582b50ae657bc09b834d024602c4149801d02021b942c885870dfe0a2c03242938b3223dc14987a48667179c2d583330bed0d36a4881172719079e008834c83a7026c00e92db06b60f6c04883bd07a60d940e981b10bea039c0f3816d03960d36102856104ae102c02185ee85274b7412141b18b32090c45892eb0361090e1d8969729961d5c37f86f083634c9c0d841d38136007496d835b02021644335833f03a616aa071c5b5074e4b5cb04409181221c64071409181c64b6c39b876504860242071c29305d2055c1a686bd01c61bea1a6c29305d2055c96d85528527175431f810105265cdc1a645d5816e040414992db077a36c437286fb11b219aa2e2c75d0b8a132a2e7c3bd07b617d44a780e702da095c2b045c58d1615ac9df84670d690a4e17481a90e920a4c0aa8353218d17061c287f9294116f603b81cc8b77048479f85708b6f135c248d4f707f102b6056849083fb3a4c36281fc8b63377c94745af8422016caa8887e8b5b00c410e808884c31994130863b0d39169e7cc8441232116962258fa08b470ecc01d435786ae2fba2d0c117214915c63598385039915be25a84b120e90f861f083ae8acf0ebc3ed8cda8acb1f741a9453d919a0eba29ac5351fc21104229928528b24a4a29dc53b089611247ee453b9fb6114c93945359fc2112c93c453187fe15441834321a6fa529419045218e2214b4002448f83aa2b1c567809f15a50f8633d8b54815b02b42c142a388f6165c0a186d711a20a8c5fa43d587aa0f8223bcbcf2bf22f0a1f0c5bf2bf60ef41ed81bb0aaa05b431343d79e7a29740664235901a08d2126c7c7091e09321eac5bf077a47740dd816d07c10f265f9812d17e90bce04e8f9c8463191c179413f822e11da09cc5210a7902ce0599195086a468a059c449087e4642005c38905ea159c2c386310b320e9c49f82e90a620ae429a809b0a760a3411883c907aa252c4668883100e19cc38787fb0f4e1aec46796071b06159409f813901660f5c313877100aa002a29ac3a70b3224fc174853511064b8c19680d1023e02c48464531abf214c21f5cf1307d5153600e82e88a57050417f448189021c2a199c6d911e9074e0e9828b066507260e485868a0b578435a44cf858a04821c6d7010add0cde97d8ddb1dae141214dc36328f108f611e82e90982015c17f83370a5508f617486b9047a0a6c267423d85d21ae41c68733019608f2295c4c110f6015a27cd1730a3645c2191c3230b55133e1ab86b888e71b2429a429d822600fa144c63904c712c4210416f8be650743d6415b829e040456082bb094100d61a28034829f053c0b7815b053a0a6404187db17f2050c1a3854905ee3ce43d083830f4e03bcb29847282b7056c0a7810116aa02dc1318b9905122ddc46c84a0851304645c784c11721098e3ed814e82df04041e8814f09d2098c1a9968e829f04040a7829d05120f441318675010605ba144c289029e0a6414e858b17e6020c2678551021e15c423944cf820212841de8097027a133c5f84289829e0a6414e810117e62fe425c808317a20fec0b7c353028216ba0a7c14f051216fc0ad8b9317322d5425c875d07f6153407a8141010a0274af684f882b70e24080815a829f0404250852b1726162c2c98b550dfe1cdc29f83bd016e))))) (q (q (q (ReplayFast.packedGroup 6 0x77e1988101063a1ac435a81210fa20e1437a802f03bd04de198815481b70d741a983fb2311018e080846308da11a4031835d06a60feca85927f24ea490c94691fd0e8614ac85181170499018e198846d08d2084c1c384630de604dc0468411256642cc03184b304b6040421086b50c7a0c748e3835301b6078410d44118de604dc12d82290d6a0c741a9927f0e86428a1c3c46d08c604049309257060a4262109c117042604049289261091a40e2109c6f3070e46ec12d822904261abc35a94e5063a0d4c915438782024b24953848d20a904de93392b725921d0c85a410380ba0a22017cfa1001b46942088103005e12143c39337001a0e1c233919729d2453a017c05d005e04dc214800c8823469402e802f026e00342088429811245dc3e88609042251048b14411826e1e1407e812322ee1f44304944122c60844a2182f507ad0e1e09b82cc801b00342208fa0801b00348d242038406013a0bdc091147100362d28387082210a4aa4842b1f1e44f4006850902f643da215c455257510a61c39549254910461c38fe928b23fe21c3c4531fd210441c38ff4882300342838ffd2b9e5e0a006c42b08521784006429f866601b20c6d2b508a63fc209cc18d29e604e414f818d29e604e48d0843f235d0ff61a9877f06a104e618984110a5e063409c8e01097a138c26a84472a060cb41fe452f863a0c4a271c18d0272011ca9a826689ab04e40c68e01008e54d414184bd822e0c4c35583e888231aa4189418d831a04821fec3fd12d230fc57a803518c90ff625e895d187509860cc84e30939063609c83130302048c0518279031a0d2429b80a92252121435483fd04c211048d0426182023f4c7fa8ff71fda199431c84b109aa20ac44082610d3a3f0c12e8e2087fb14dc22a843d1f35063619782bd082104e609c823103190c06b8f885284bf444421a910e80db0c4c198806d0a6e0cbc188852f235a110421f8fa7238651d48b580690c8251d48b58e0122fe097c103952122ad097e8bf81012dc651ec8e6825f0d4a420408b947c80db0c4c2988537078214bc8d685090a0e0604220843f1f4e470ca3a861b068a463c04a8ee500da1fac1a8806b06020ff408f45398eb6104a298c32306260c44197855489df160c099848788e2101c1e7442f877a05b4277440f8d5610bc20780b2885f3e3c217444592ba290a217c6ab081e10bc29b80b2885f103c353832d0d560c740598445090e1dd4a0f8267050653cc7bc842e874b289c5348a7114da0e9427544878d56103c3e280b2888b1114059442f944e29a448e8a70881f19cc276832d085e0ccc17f8007081e188428085830cd21a3a20dc7150836121a222c7c5037110be21786ab027110be22286ab085e02a218dc6ff1f520c6c46a8fb8898b1f6c1d744bd88ae0bf2251c4c5097a0192181c2bd094a128c3558573060510be2be842e878700a409283c284173e648ae820b228d14ae26b94f729d1010e021821d040e3f1a292c109124e0d5a15ac2bd03364c620d2ca3d0349063615a818d23250f861ce8f6e81570f845c7400b8156002a09ec13d00150f561ea800a8a474cec00545178a62002a289c5cf0015142e2e2800a848b0914005447188e2002a077c0ef001514169df800a89a72304005412b8256002a15bc2b7001509b6136800a89771efc00544a78ee6002a183c307001511ee2b5800a88f315a400544758f6a002a239c57b001511464a7800a888f2524005413b8276002a221c4d300150dfe1bf800a886f57ec00540f581ea002a1f4ca1300150826104800a837b06f400543d38e5e002a1e8c68500150e66485800a872b2e9c005438faeb2002a1bdc88900150d9670c800a86bf36bc005435d9c06002a1add1dd001506e60dc800a869b4b340054349a7be002a19ed3f700150cee37b800a866b4cf400543338b8e002a198c55100150cbe2cd800a865b1d7400543238b7e002a18ec76300150c4e2e9800a8623174400543098b9a002a181c5cb00150bfe2e4800a85d3167c00542bd8b3a002a15ac43d088e464214fc43d070e468a149c3890d91064e07c96e703250a3e3f48259870a048212ac00b0c9e16742ec84a70051038e37f80e284875284a528282847b04048a1916f1f2a20cc8ac422d830207320f3c15b00ca02f402741df80160ee42df95d12eb2380c86e90fd1f0a087411641d380e248120e5c4a102ea1c4415e41c98dfe206489d41b18e96002a0d4d4a503990646a16842482074a2409140578bfa5654ab040439f6608448ef400b88a206a40c88601008615343b2800b0dbe0ebc8bf8103086e015a0d4d2db0016010c2a681a906be0ba401b835b07d207220d4c191008615341d795970ce906461e0874903220e2c021854d0eca0e9c00581a9078e034440292e3065a11cc34886b10ce621920d4c19100860ba408f80b10e920fc20d2c2e52ada3ea20d0cfd908a61104931954924b1067635a84f5032b5b9c9d1419180861644021854d05d202043b285ab052e45fa0bed5a102f905ae0918f3f02d5063e0c096f6831b10d48d04181808e110a0bed3431e5602a20b5c6b3053e0732021c16b00860a3ca6483232b2e0bfa0b5c52b03520bfc08083110626020c2e1404383520d4c2958749218e05ac0248043021905ae0d4810100161d2429590c706764fe488684a102ca) (ReplayFast.packedGroup 6 0xccc26783ab033204cc24e41c186d60702130c6f503c107060e082f084bf0c7435a85bb0245053680a9187091a460208ec14d1bba3cfc153811c84a7096c3a390f921da41743a190f4849b0d143fb40d381a60afc48e83ad03a9090699a8ddd1e6501eea52843100f60ca2118d46902a9084e03e83c2804733ac0118cc2803b0194027867b003a28e41d78597089907460e88455087a3dca0e8d04d08823dd20dfc31d0d65050609181211e7e02e603b82a481231c44325870d0d8e0c7a01dc32309f6026c4ae8c591a4a0a3401d87091a1d00ee19184fb1a4a0e9c29083d50ce60ce2013c1410076024401380b9163a0c8c27487db037e33a205cc1d1166602e40cf87db0f522d0c41e837b0d9617c459f41d1871e0ee404c831302ba0f6419585330706202a013c03b028202440138cd916663434197835e812328c454896190121009e2cb81410076009c05c81d1163a338c19180f483a300ec0e88323071e0ee407a831307be0574299855d192507460ea8331167e14fc1098b43097202cc5809037067e044c0e84213967e1bfc29f95970cfa2c020dfc443094214cc2da895d19b2338c14384e0807706fc01d95168417126c29141cf81660e6c2538492837f06fc0b1c09106f61b2c02784b70f4a1ea497187f11cfe073c0b18a86839f40d4524824114f102460488ab4837f2a440d6c95d00a505660ac844108a6468a0d0c14303a906361de842f037503de18e86b080eb01d407b417b948613f45254171800e155207cc0f90e8d02ceb9b80ca802f0d1c9cc4007800e0cc40598017000a02fe04282c6802f005c1988007012e51dcae781be81670cc40038097002e3e641988147089255247cf4017800e005c3ba80bf0662005c00380970eea0c7404394772b9e0562043c087010a111200bc0070a0e005c1bd85590a120cc404b832f06220c8c05985850a7215f47b586f502f605947c5808705520e4452440b3802e0cc40038507065e0c44191834d06560dec2ac8097081202cc32c86630c86192435882792ada3dac10b85a3144502ce1988007012e1acca6b80b282b33e7c21f8f9a802f001c198801706a60fec04b8534802f0cc40038097002e0d4408d8534802f005c2848507055e0564ab682f082b3001c198809706c60564059c18d016611047fd41598662507cae78f8f0efd02ce21f818c808b0c8c18840178662001c04b8017035a0fec29a40178662186c33186432ada001c28386490a12025c1a994cf2da20a0451e81a0800f0cc40228171002e0a7c08f800702b2073c105811f0242010420e847109760254037806d01661aa4141825f04ce084c9198165179630fc14b8b6e842745c421a916e82b3005c03683690b0213b412286731ea25c642838159063a15920b8c017042606642c084ed0f1619ccb8c862700e605c2109c231002e0cc4022806d0426045c035872b04a6060435580b284270cc40038017053e048c0e78212846301141988007002e0a7c008841d0e5609840a3421b96ba25745aa4045866214da00bc331000e0a7c1978045002e14040c084130bc60c04389858284170c740364017866201141058213012a005c0664213866214dc1988146841701141988041041608c40a3c5a7086a051a105c3310a6e08b2022c33100da1cac18e818102460114036840f030d0796126835683bf2ed45c88acb123a2ec20c7cb6105220a5c5e74159853e063c20585090a02141c19880070e5655b424e82ef09da0fec6fd8ec71e0239cc0ac82c304922f420c7c40b053e14041988d61056e001c24e82b50e16048c06f809482b30f041a98331031e077c0c0853702b210d4224927c83bf0cc40ef80950a6e01ac1ee41df80da0ccc19880070a76048c2808e450939063e00383c106a620bc0ef818f030244a430d850100da198c19986ab0d520cb4324916d03ca20bc1e0835304160fdc24e8e59049239ca105d3ff105e0f041a9820b1c9a0a4420e843908ed082e27f8b5c83bf0f041a9882f03be540c8c084352305077e1188404830f12942924159a4e610fc938414788963e6a031c03d08d211b4231806306621ad4196831d0de60d4c1fd814702b21e3412d8187193e326c39c891d1c92017c04d8c26830f1b5c4ae8ca282b304049239277251e4a0424687430b42411a0a3c3fb06a61bcc0ac81470db6055487841598de605643c686d912ba34aa0acc10124ee183424584d729ee0fd206dc21d006100f61988101007a036c090815908b6119c35a86af065a0c740c340318062381c3de85ac830f1bcc0f294e506a60fecb1b825b250216c48ff415981b600f40318331020200fc0ac834d07f646020acc12102460d4c1ae831d0d621ad423d94e52bb614140ac818704161d1a0c3c6f321e64384108825a81b7018c19881010246048406d82b706ba0c7437986b508f6576cb9984670a0a05640ef81871fd5077e10b825a830f122c29584bf1f0104de245852a81b70d4c1fd8f96807b0cc40aa8063020200f47c1803f21ca116c23390e721d2377c0f29142807b018c08080db0d6a119c01e803f22dd00f60808fd10916183401e85b681b73e5418e818706a645b2031c06322ed003608084610019018e09b80630246036c03181df063a11ec35a812108ce028c28280cc83bf018c10940db8662036c37980630096077c109c3530c11)) (q (ReplayFast.packedGroup 6 0x5b9c37793a32aa621a202bc09d0016142c03780270012014408f8095008e11bc0d6849f0d5e4f1c9d14047815e001c0748341074e011c02f8f411b72317a023c341035d002e004809d00de52cc03a94d5079e009c0288057008e11a43f08071297655b400540578012027403794b3011e0cb404a807529aa0f3c028848508de14cc00380d3023242548308527212e427ca5d805682330aec14a40d38dfe0d1c069408f811e1aca04ac1bf063a023e9e3819c80eb1284b9b855880e3163c25986ff0a7e4aba037c0930045015e84d909309a2425201bc4810669008e32f8661024d002e83584b3120d0026004800b0046015c0378469006d01be02b8009004655b400580710272100409283510d5e01f40fd93a280af0024ab6804700e217f4037809508d20ffc2008129024a0cb435786ef00fa194c1764037808e107409c80952a6a216c0039431053607b4aad85648047002402380970fc20d8420081250505002e15b800b012d002604e800900170c740944009801202740288071090a002c25280410542567c1e887e1050613cc01194bb1001008e1a8811b0046490491e923f212212cc1bb40238942162c40c83c48017002404e802300ea002c1df803706ce0a043538128806f0144038809d08de008c004807500d65acc2fe80570a32001c01b856480eb0144038809d08de008c02b8009000e0a6c03a8351055e046404781b50c3e1bbc3a2819282330274038802300ea0d44141805709e652ec0ed4075804601c4b7385fc80af0d4c02b40238012008c03a8071001201bc1a996b3102d01d603785192d6601d417788cb0c3e26fc159920c80eb0d440fd807c80470024037959f066a15cc3f0800f0a325acc04e805100e211bc0038075004604641a881fb1ad9046617780378c3e0464377402386a60fec0d54009856e0024302800900a201c404e846f0236026c0038389035e017c7a080228013027404d808d00a201c42378007006e002474f80632b120b7c01386af0d2202bc07483410d9103a604087db00be0aec67540af872e0e24040400980e24e8c1dd809d01160024057825700a201c4237800703f6050415080e505b23b4c03e850b0de61ee428286af0afe09cc0748a1b16f505060fd807d094902760cc809680e301c4049c46b0952025c003813880e301c4092809305061adc32483bb0509024e15e82a1094a0cd42b986ab062101c615e86170ffe1294150807100de0a0c354831080e3010404a846d086d002e00592e880a3014404e807108ba1184181407180a2027403884010182195404940c1857a00a423f84de812701c43f181f104d101c604e805103e21294b7f8269066a118c23a405183e20274242820100a201c422f959f0542040407294a50a5610cc106821f243901460498051040207c49fe815706a604640608533000e52942508fa902b6013c14b80c395260ebc36b86ff05d503060498051040202741728401093e1abc0928d7b0349024e100809d01260b941ff814081270274028820103e24ff41a88353055e001c22d816d294a276c06180c1057a0484147837f00ee528426e857101fe1abc37183330932024a028c201013a06fc18e864d02520142093c2bd024d080604e845d0c8e0af4093846108ba185c3ff843683e355b404e81f104021784102958905c9081632a846309e9080604e82bd03ba00a431184a50ffe0c24a50843108c60484b8941dd857a07720f8c2bd0c8e117430e802903bb11fc9678d490669073e37f8fde835b11d4122409da83e552404e97a109e90276aa4817129e6507c04e8fae833305c409c400983320024102876c82db08940f89143045627b20b1c45f20bd055e7d891430442088c7ea41518b8202a2095c0cb019a0544026840d040102ee885818322e5018627c8004807733a467084c1075d00d60c08406804f018401d8323006a0c4415e8026807700d401d8b3f0dfe257458e80bb1686565c580903502ea1c440ee40bb80762cfc4ae8b1d00c200d4b9b80268077018401a803b035a2a440b19737049d00ee030824f0766018405d84a112ba094401d82a68177073c030c035053e01841e980bb02da152c692406181760a7c01a80610256338c6908d0d02a2315c1d88d1d0ac63042095c14300c202ec3ed803519d2349437f82c9260211ec1cc8b431982065c191813d206a04ac8824061874e240c1a280bb053e34846868061182102ee1748035062216a4143853301760d346d8837b06560e7c1da86cb0a5a589205dc2e9006a0a7c0ab83110b520a9c1a2838909fe06bc05d42a7963a338c1648ce4853f00d403641dd83ba44fa143c035062505b60b682bb03a905b63ed82c9168500ee25c8c74806b0cb4143803512ba349201ac32d063a00d4143816d000a1bfc3ba803b182505b6143838b061a14841de835b09ba0c8c0dd831902da0a1c3ba83450202101c01d918303020fc43c7918085230e9c2754287863a0cb431a832f006a001c1a44035850e27dc6728d25006a2cfa143c28705762c72143c345057613fc1c58b428177017c68e8ceb07d612d405d41e5903e07920e0c2790382119c0b842799e7e0cc413c41c1800e07040268555050e1004146c0cd2e3e4db20e0c04d032e0c8c09080a300e6004c2038683038204cc24e80cc850f05d415786f50662105c06781c10d6a) (q (ReplayFast.packedGroup 6 0x3e62007c3450576015c01b400b9f4e45fc8cf829d2391000e001800b01d21c4400286ff0006009c007800b01d21c4404d80050bd20c2c33f400f8006002c074871108fa04ec001400b833202340a4400380060ba404d800f0772002c0cc852f063a199c1ef80628017003c1dc800305d20664239800b003e02f40918209063a03dc1ef942304b61d1c880401f801e02f4005800f024614bc007820907720d9400182e9033211cc17f83df0de6009c00f825b0e8e12c487a400b801e0d9407380df000600bc01a81230056010417f812b004e007c258800a808314bc0074035817a003a017c00f017a037c1c7809b22f200ac0228e932ce64ff2015c12306ca039c083400f80060ba404d800f05fe02540908123006a010417a80e90056012c0178d3b004e007c33393b90086002c2589179008b0114108821d23c101167da82071f91002e0059170808702540cc8101008612c49188ff10b5e4962021c095257248e40538ffe805f000c00782ff012a048c02080e900960604090803500260664174810100c6010c17c832b062a009c00f85710d621a44022802f21fd011605780950202085c36480aa8087003c0cc80630082000c2b6819708e6026c17482ff012a048c09080e7006a06cc00980e90096010c66582db0261010e1b3823b2da205bc9ba40418006003c17f809502460f5c01ac451077a0d44001800f05fe025422883bd0e220484068809b02361634a06800522da08441f1401f812a066422d84610ae1003e007819907b603a404687788023048409f8122801f026c3888351000a10ec08d85ff07ce0f8a001c3490332000c03180410006004400c80450692066403186ab065a03a404d8d3b2bc64d3c0504003801e004400f83ef001e007c1a4819908da000c20d84830cda1aba001c003002203a4158819908e60c8c0cb8451071e0d8c1b983510b065c3427283e114a5000e1a48199002203a404d8f2b08da0c8c0cb84ef00060282007c199001e0234038400f801e0114196802703320464020809b08e60c8c0cb81010242048c0758035080e22ec02582a5045a59cc32c86a90cbe198409384c70b06139c36182f90656010a007c045065a066408c8473001e11440dc836d06c60ef43c885f30bc60d44b7e400f801e2974aac84070241003e022832d004e066408c8041013611cc08083db01d20ef4152800f011a06041ad8483024608b43c985f30bc617ac45d804b0cb24ee437782ef0656049c021c125010200bc021857921f9020604080af020202ac0608515051630f2093c199020245dc8bc9143026e12c49264125824602c404d83f1031d04661c792db01be05da020c349008a066419686ab0d4e34ec02080e72942101c12b822c8223548403e40c187922fe205fc641084500de01b8bb6817b0c7404a40a780ba066408080a6807b06641988f3f007a07043148260814f5544a214075a74a03f43208074814b09e40544047a9262dca020c121012a0c740cc83310242211400f811f014e066c04a833305fe11b4020858309ce1abc27d8da2808306641988121108a007c0f6811f008201c4052846308da0de4398837306d6000c2ee86af004e508c02382f104a5028638893a30f950256189819908d211b404a81170142408a03ac07503e902868e1919f0202123204ac095210202762598026812b066423191ac80fb55b4016407582d21092037c0492e460312035c06b0b79017e088848c80a70ef43688ece805302740cc805f0832051c03a806f0c36476c0cc841903a200a42ef805280eb01bc9bb81990a0e00a4250837b0ab101be20c815880bf00a403a405184f63882014c391004d008e265852f00460204014835500a22c6c2ca8adb270e02f403788a900be0f340a188f680df0cbc23c83a1004d01462978023027200a41aa8081164204b40878b1e805314bc0118b21027214bc01195e711624bac41d80810b3202841cb8b1f09ee2c6c2b18ada8047008c1c4830d1695008e011829100bd008e1c583a702720cbc1a2830d078e1664087971b11ca2cdc24484db0b72009a005c06f043a06da004c0510012002c01180a900520c4c3228139004e1dd41c88005017e3e6a014c0a928ae00b2011c00900160144054865f005a186c0608497042600a403e84030362008c189870d0d520cb433881e12daa0dd41b78367012a159408c80cf07f9046605494ab2ce5025672693c302f9008e297800b8012014401181cd0232002c04a84010046002403a81bf063a52ec35a956d0bb20c6a08cc023001255b4134956d0016008c0038009024a046435986af27fa0ccc1c6807d06a20c5424a81fb09ce04bc51e8836824b002c04a84010046001c09285d904aa226c213801909ce1ad43b4833309390466001816c8017025401180070012097c08c851306a2002a08cc009012a008c003825f004e10042858123093e1abc092804681d30c8c0c640958046002402881588047008c0b8408fa78a0354193406f9f5a081c7e0402388ce008a005c00900a20734ab693fc8013002c03794d5001252cc23881b880e3121c25d406f857a002c1a4800902e204ec15e83490a2611b42348f2b06a217f40ee95892dce17849f64057820206bc262403780be33ac6958a090685002e04e800b011601bc00482bd0a16015c15080ff006e145ca5f84690802) (ReplayFast.packedGroup 6 0x2e545d88acf0712031a00dc003024223240914019802600040cc8055011604847ce800d0f8201dc7c58f931f36147405f400f802a000c0cc8331091e003c3ef40158002005400c96e70332006400d846d00024e8cba185ed0bc217ac004868e8033004c00080030242048c7ca80a31a92388400c401b865a025200ac313065a00540098001033204840918f950f82352400cd5d91f25005600a8479062600043558019003617b42f580092cd1006e23c81992e863ccc9d184590036134a00cc00106261aac00c9743032900660cc85ed0bc25b3c00488150c2221a200ac3130002000c0cc832f057a047435582410c220c3a009c02500fe04844e0807f0242048c05180010032009400981990202009c35586a51a920c4c13c8015003e012401980cd090a14ac11e91510b5e4502012c019002601fc0918121014600040018199005e02a41728d8900ee3cfc01280ff056e07649a3802b06960582017c019002601fc091812101460004001827900d6073407f9347005e0eec1948375041d00be03f81210246000413c806b039a4d1c002801909ea0f8a015c3bb0ed5006603f8123000200640158279035100aea5280a8803319240008617098e01fc0918d490242028c0018e2104ee09c402880130ce613b40cc8101004e1aac189806d04f2118400f801500920334118848505f614ac2589148802b01fc21684b10551004e03f8123024200040018013001a09e40ba8015062a52940e686ab0261005603f812100e6000c000800d02e604cc09180a30aee05d41dd87150ce613b400882bd002a0a041be858306661acc000807f001a004415e81230e2a04840398003033205cc099867309da028c2bb817507760054140837d0b060ccc13c848505ea1bd408084610c2e007c01980270a56010c0f081fe802b048c13c8014802300440914015851e1a940e6401180061bd4146400d88f20c4c090812300e6004c0cc9659093e3cfc26987450d560542000c001001a048409180111f3a005402c805b2226457c009807902f100560088001002a00347ce91b10332040406d914b0002003409080b900f900460068015000206640808011055a00640c18161222e00ac0549111298a017406d91068057004400680190306005488b829d221e048c09080a30006066403b845d01fe445412e860304565294a5091090c5a15142554019801a048405c800d000200447c58313033204040548f9b00ce0a2435487e680230034091812100020c4c009801100e60b3400c8189005e00ac0138f9b09620b547d1402f801a000409080732cb20662015c00d00020044091812100260b3400c8189000651b4002819908ba1c747cf4019801a0484091800100f2004c00a819902023dfc861829d0422016c86480312ada4302006c19901160a940068027096a12cc0008313234e1aa48d191a10006008c00c9403063a05fc0c290cb079651ac39191a8801b00640008003001a41d200cc0190002034400186af00461a448ea401983321194235811700020c4c18e8111030d00560008199020245dc00a9175003211ac232916f09161834015906f022e404c01c85b6805745c48b98199020214fc20a4019800245cc09081231f2a02ec0c480132189005600091730332196400c812102463e540518d890176062400a90c4803345dc301800122e60664080808b003245c40b1916f0916135c41693370a920fd200cc00100060404182800d804e2eac011400183320404000802f001a3e548ba846908c645bc8b8848d060a404c08b906e801b00bc0008199020200d40068f9f08d2118c8ca91a30916183426b882d266e0fe401c901b022e027483c400d806a180c000802f0332000c01b812102460034015801908b600f4abf8f9b1f163e347c984f51d5601d44364037806a180c0cc8063020211a42318037232204dc246848b2292406426b8117105a4cdc1fc83f5028a432c17382dd23521c941e540378332018c04a846308d200d41988101006e045c2528109004e0cb418e84b10ace0d1414940378c661d0c3018199020241cc09b848b01ca135c4168831266e21cc1fc83f509b20514114905905ba0f2a01ac001005e06640808fa1237611a42319197234a12343a1901d022e41ea017c07f0032000403f81210246028c001802b00a213d43e640198002048409180a3000600ac02884f5001a4dfc0cc803d00c60cc435a8333065a0bfc017801901da1f4ca5d84e70efe0dc4b94402f855e4b6c001805101a203fc13e848f2a120ca2015c0010d5d00360908001039a01ac152400183320404236846108ce0034000801f005e471408191a4803f0664080919102064662000c19902023e847cd8f99003e3e8c144860d096213240008490801b066423681210246028c230846700060404028802b001a3e847cd8f991f263e5430684d70a5620b44158f91266e03f41fc83f5028a3dfc00994c51f16069c7cb400d833211b409081230146000c028802b08c2119c080800d005e46448b7915d00ba084426b882b01fa01d4a218899221d00be080803e801b066423681230242119c2308101001900ae0cc846108da048c09084670202007c015800da32e45dc8b191a5001a00cc1088069219e0224009878500ea445a015c1990202122c8c8916f22ba017410880312512451a00fcfa10916)))) (q (q (ReplayFast.packedGroup 6 0x1944ae83af05462a4a01bc32b07e60fea01ac3d1000900ce00080050776529401982652e5a0b841904033a94a00141dd83e527d619442a34031a94a4d1c9028624805f0004250910d1f2e05940068083091d007e000801e80570004027853f1b2a030a007c02b0576003a015c0011582056c521891d14a100a693584b124b10096000815b009e14a414b81c68023000425080110f99008e0009406803f0d4408d81ca800b00040028323003e04ec1af9619063a02641dc80cb065e57440fe8313069e0f7c09e81550de605c40108f6b0432013c03293c50f2a2344528402188da542c07c84ac803f0014191801f088600842c98023004a5cac0158021000a164c00f83230886008c0128029004d00ae5b28b730ede53845b6810f16d100a62dc84c12996035c34d88b1117207cc3d3878106b247c42788b991726043c5c74025803e00840008085012e0bca011c001003e00842c980830046025c0f440238042008c0f1880525ba0e240028593068e0c8c00f8443046a008401181e3100e1e9ca6992eb100a0e2476b92fb1bb61b54366802725ba0e9c2dc8759038a1c6a011c021004a152401140258042020c0028323003e110c2c98029116222d43ce87d9004e009406b84c1022a02dc135903f038607ac119802f19de00ac01d402fa5d61e9c97d86cd066d00ae0878bf8805300840028323003e110c01394cb004b310c61e810f098230e200fc001004a001c0108593003e2e4c0a187db17320cb45aa90ef016e01bc820401f8002009400385330042020c0118c3d076200a400f8cef005600bc66d8d7502be1e92017c009004e1f4c34d8fa2805700042cc8007012e11a425095e711621e9c9758d750346376cac28cda803f00842c9801e80530e4c5f9402381060d1c0a187db1e720bdc1c183930f3e1e8496e87a7033e00a40118c42805303bc26140258002143a010c001000a009401084a102ba05a44ae800106461622012c001000a0c8c2218029000a0c8c1ca800107120e9c00b83c7100a4b74409802480530ebc1cb8029152604b4250402986460e52012ca6d0047532c01340178002005a010c0010942001c4ae800114d221c4549401980021284003832d003205744ae83af11ae2a4a00cc001064606ec1de841e802b05c40008097002a12840148457010e55247f640158002025c05484a108ae021c01394d70f8a3fdc25a8f7a800b000407d8005002a36c41da841f0166419a00ac001000a005407d8001063a001c00c8f7900370b3c83340198002107c81a8226800b000400c801f002a001c29980fb004e41bc00d800501a6128200fc32d22fd00660008a3c802b0054189832d063a006200dc00101c203541d240198002093c14a401586260c7400091730a7e1282009d06f096a45e2008c00106a2046c3888175039e020c0e4400f9b2a2b1a006c00103aa28e404f8a2c800b07545698ac70746448a001c04d01b900060018005000246f400680252345003600680050021000600680950d560002006c0050006004c0908fa31f3e27040128f9a800b000c00980010d4a00647cf400380021964002800d0032000a006c123014a0732001c003000a003c12e80010202003408b8015004a406445f96e722910056006800f022e000c12e80010202407c45f96e722a100360018005004e15bc8d3874320f90016006800480231f8c00a400d83a60962002d4a50006003c009800103320a0c26e80050022060422d845f08723e7400683ed1f263e2c01591f680235294007828309ba0014121862d0006004c0cc8101002a0fb47c98fa31f32181c26c813510da121407e801100423e2a00ac00f294a0a0c0cc809508c6045c183832d0b81000e0078013033204047ca808b00061f8ca528465240a45bc8ba80150505000e0098f95012a00040eb80131f2a025400086a722e218cc001910b00ce0664080826322f1005608b802e800706640098f95011a025472180010ce613b40808e9f2286000c198833305fe0ea4277916f083612142954003800605d417a9171001e09740cc9173002a45b418a831922b201840348641032207da00ac0131f2a000404a872903ad003e0008015012a1aac0cc8015001e000c080801b0046117c00f82c50062460c8868067051100c60cc80150036008c234845f004e12c41604023802a040400f8023022e45bc8ba802f891a404a011c0150332003c04580950006040400f8117058a053401194a5268e0c9418e811a8047005400f81170036008c012c4b1004d008e80c91a300be464200fc01b003e15bc013401f83320054007808b08c64d1c2ad401b8002005400c810122f246f400d9199091a407c08b907d0e8627248d394a522c9006e0cc8015001e000400c918b08d227ea00cc6a7012900560098001033204040908123003601dc02a8f9b05123e8c35280a500d5003e007831d002602547d3400f8002003c1a980150d4a1f4c1968687097202540b54015801e004c0cc8101065a0254090801b1f4601dc02a82891f35003e007831300021a9c0008673002a003c1a88023023e02c4023832b003252b41334019823e02c40018313003e077c2d982f50032006c00080050fbe157c355802505fa0b4c28d84b520e900963f194a50f92147c11c402380060cac00a800f003e077c2d980d10fbe0fac011401f96de) (q (ReplayFast.packedGroup 5 0x3e540078009009e0a5c299800701850066000800b09420cb4007815b010600647ca401ba94a00a200cc00105a2006a004c0010026002c00a84a1065a003c00485ed06a60d4415780050776000c23a9335048a006403d81672a2602a200cc00306a20c5c9d1401380020cac005832d0006009c0658013065e001c1ca8479094217ec007801902b6020c00e823f12721fda00ec001000e0cbc80d900f1ee2083428887e120210066000804f0a520e2414b80e280270004195800b065a004c00c8065009e007401180b50a79008e000826f0196079c805816509410066000800b0196006400fc2d11ed50066000866e802700041a883190701002e000832d002a0c8c19d800b002e013c250853f0045002e00580010196053c00281bd00063dac00c96b32286007c5bd400b800a0f44078801506460cec25781bd077e0cb4001800b00262134018802d029e450c5bd8018805b0004196801509420c8c21b85330676005c016403180020cb400283bf037a0c8c25783d1002a0cec078800b0026213425084370a660cac00f802d809e008e4ae80c2803f0d440028323095e0c54001814f27460066a6c821a80270cb400283bf037a0c8c25783d1002a0cec078800b002610da005c001000a08bc892806f001609fc218803106ce5b3c2b240139ed60062005c0010006005406282cf0eed000e00189c100020054001846508ba118418984750d5614147bc806501960422001c015004e004c0118467000600a435286a90015000e00080150006004c0118467000e1984b5a93b704ca054c0f093f1089e1aac0c340138002000c013800506261aa400980292d6a4edc11b85dd0776007a014c56f059641f2009c00100060c4c35586a9004e0fa4014856f0026079c80f402980020c4c35586a9004e0b440168f6b2ada00040278203096200a401a9053049240b201ac24b048e485a014c5032285000e000800306a20c8c00284a10dd212ba001c0290d52009c0018019029e45c425891788007000401486ab000a00d40798447000600ec04996b30a32041401c818b002e09340a79006807700d400280f3088e000c014802d2aaa00e47b58016800700041509699000600b201cc0010d56032c40f804f0d56043404981e48053000400a800500521a9401a827504f60efc0cb865f00760d441a982d705ea0ae410584a106260004191801501ea001412e8023042e071c0a78f9524d2489c01c9142807700040028035005209ec191801501ea0efc18980230942085401d815d02f6053c8bf403b8002128488e8037012207e201cc60f03dd00a6000801509420c8c07a8027067a0c4415e8029029e) (ReplayFast.packedGroup 4 0x42518026800f000c18e8006800700240018007800e0c4a001c00300120c4415e917f0002032c0f390228007000400184a1004a00248bf4003800a0054001835300121a841054003801200540028003032e0c8c1df80f50016003408d82af001e1cc4174820b0a1a0e742f680ad2796014a007c00d002a0024001832301ea003c1a28b930fb62e62007c347001b00248c7400b80121faa001c0090fd60024189800700061bd40678131000253541e7400380020024189802700060b443f4800d0236460c25990708007003c00180050022221c1dd80332a4600dc0e68653288a002a007c00100120c4c0038003000a52ac28c8011077600cca9195df039a194c9e8820b276e00bc0379001002d002eab682ee8013000400c80130006002c0048033039a1284196956d27fa003a00cc01300160042009c0010012002c00194d505a20f3c0098033001a0fec1ee401380020362006c001000a0eeca91897b2bbe222c36080c8801300040058027000a0024168800d00360a0a006c001004e002c00a8013001253541e7801909420cb434886a703a609b4006801d0966475200ec16522210026000801909420cac196801d0012001c015401d8002007400584a106a20cb4001800f158213d41158165062a445200ec0010032002c250832b065a))) (q (ReplayFast.packedGroup 3 0x1c00497370276009c193825b011e15641a380832c6500360008003063a40d4005800700125cdc37981550276009c006832704b6023c00785590bb60b2460c400f800202dc14c90070556416a006c0010006002409d90ed0216044c82e82d11f0d002e000800700060024b9b831d09990026000800d0012000c18e8007001e40d40aa879500161bcc3fa400f800a000c18e814a801b0004065400b800a53240014009800a000c18e80070012002cb0c962f0de50026001831d2d3600040048003063a0b44309400b8002007c833400980060024002831d000e0edc1c780992c5e0c4c1a78f6b062a0c640aa80208013) (q (ReplayFast.packedGroup 1 0x34007800101aa0682007c0070e8d00060008003063a40d4005800f001a001c00497370de604ec04182e3053242741688fd6801f0004001831d206a) (ReplayFast.packedGroup 0 0x3063a00040a580048003000c18e9035001204ec00380270016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36392 : (runProg 6 (evenMask 217) (s36392,get4 s36392 0) p36392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h16 h40 h60 h63 h64 h76 h78 h80 h84 h86 h88 h103 h104 h107 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R (R Z6886 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z985 u84 84),(R Z4632 u103 103),(R Z7521 u64 64),(R Z985 u84 84)⟩,⟨Z1750,(R (R Z5467 u86 86) u107 107),Z1750,Z1750⟩,⟨Z2522,Z6198,Z2522,Z2522⟩⟩,⟨⟨(R u12 Z155 12),Z3818,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u12 Z155 12)⟩,⟨(R Z1196 u88 88),Z4836,Z7702,(R Z1196 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5609 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2762 120),Z6376,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z353,(R Z4231 u107 107),Z7287,Z353⟩,⟨Z1374,(R Z5239 u103 103),Z1374,Z1374⟩,⟨Z2164,(R (R Z5762 u103 103) u107 107),Z2164,Z2164⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6522,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4446 u107 107),(R (R Z7434 u16 16) u80 80),(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),(R Z5350 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6052,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,Z6750,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R (R Z6944 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1003,Z4704,(R Z7572 u88 88),Z1003⟩,⟨Z1787,Z5510,Z1787,Z1787⟩,⟨(R u113 Z2554 113),Z6250,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3874,(R (R Z7117 u64 64) u88 88),(R u1 Z207 1)⟩,⟨(R Z1224 u56 56),(R Z4862 u107 107),Z7748,(R Z1224 u56 56)⟩,⟨(R Z1971 u104 104),(R Z5638 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2820 120),Z6408,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4290 u84 84) u107 107),(R Z7308 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1408,(R Z5262 u107 107),Z1408,Z1408⟩,⟨Z2203,(R Z5821 u103 103),Z2203,Z2203⟩,⟨(R u60 Z3062 60),Z6564,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4515,(R (R Z7454 u16 16) u80 80),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5376 u84 84) u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6088,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3433,(R (R Z6788 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R (R Z6981 u64 64) u88 88),(R u65 Z62 65)⟩,⟨Z1099,(R Z4787 u84 84),(R Z7637 u88 88),Z1099⟩,⟨(R u40 Z1825 40),Z5537,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2591 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,(R Z3986 u84 84),(R (R Z7188 u16 16) u80 80),Z277⟩,⟨Z1323,(R (R Z5193 u84 84) u86 86),Z7823,Z1323⟩,⟨(R u40 Z2034 40),(R Z5685 u103 103),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2921 113),Z6444,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4345 u86 86) u107 107),(R (R Z7398 u16 16) u80 80),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u12 Z1430 12),(R Z5287 u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u60 Z2254 60),Z5974,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6632,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4553,(R (R Z7477 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z5410 u84 84),Z1606,Z1606⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),(R Z6122 u88 88),(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3495,Z6809,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7056 u88 88),(R u1 Z100 1)⟩,⟨Z1155,(R Z4806 u86 86),(R Z7673 u88 88),Z1155⟩,⟨Z1852,Z5567,Z1852,Z1852⟩,⟨(R u120 Z2666 120),(R (R Z6340 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z320,Z4044,Z7217,Z320⟩,⟨Z1349,(R (R Z5214 u86 86) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z5723,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2971,(R Z6480 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u12 Z517 12),Z4388,(R (R Z7417 u16 16) u80 80),(R u12 Z517 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5325 u84 84) u86 86),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2302 45),Z6014,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3306,Z6692,Z3306,Z3306⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4596,Z7497,(R (R Z932 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5443 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6160,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,(R Z6838 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3616,Z6915,(R u1 Z11 1)⟩,⟨Z991,(R Z4649 u107 107),Z7532,Z991⟩,⟨Z1755,(R Z5474 u86 86),Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6218,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z164,Z3824,Z7089,Z164⟩,⟨Z1200,(R Z4843 u107 107),Z7715,Z1200⟩,⟨Z1934,Z5615,Z1934,Z1934⟩,⟨(R u120 Z2772 120),Z6384,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4254 u84 84) u86 86),(R (R Z7294 u16 16) u80 80),(R u40 Z360 40)⟩,⟨Z1383,Z5245,Z1383,Z1383⟩,⟨Z2177,(R Z5777 u107 107),Z2177,Z2177⟩,⟨(R u63 Z3016 63),Z6534,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u12 Z580 12),Z4452,(R (R Z7439 u16 16) u80 80),(R u12 Z580 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5357 u84 84) u107 107),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2331 45),Z6060,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3353,(R Z6763 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z6950,(R u65 Z34 65)⟩,⟨Z1007,Z4771,Z7582,Z1007⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5515 u107 107),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2558 113),Z6260,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,Z7138,(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z4869,Z7776,(R u29 Z1255 29)⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨(R u120 Z2871 120),Z6416,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4308 u84 84),Z7316,(R u1 Z420 1)⟩,⟨Z1412,(R Z5269 u103 103),Z1412,Z1412⟩,⟨Z2210,(R Z5838 u107 107),Z2210,Z2210⟩,⟨(R u60 Z3072 60),Z6576,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4521 u103 103),(R (R Z7458 u16 16) u80 80),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R Z5383 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6096,Z2382,Z2382⟩,⟨Z3454,(R Z6794 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z6994,(R u65 Z66 65)⟩,⟨Z1108,(R (R Z4791 u84 84) u103 103),(R Z7641 u88 88),Z1108⟩,⟨(R u40 Z1830 40),Z5544,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2605 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4006,(R (R Z7192 u16 16) u80 80),(R Z296 u86 86)⟩,⟨Z1330,(R Z5198 u84 84),Z7834,Z1330⟩,⟨(R u40 Z2043 40),(R Z5696 u107 107),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2942,(R Z6452 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z476 14),(R Z4350 u86 86),(R (R Z7402 u16 16) u80 80),(R u14 Z476 14)⟩,⟨Z1440,Z5296,Z1440,Z1440⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5982 u88 88),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3205,Z6648,Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4558 u103 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5423 u86 86) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2473,Z6130,Z2473,Z2473⟩,⟨Z3501,Z6814,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7066,(R u1 Z104 1)⟩,⟨Z1169,Z4815,(R (R Z7681 u64 64) u88 88),Z1169⟩,⟨Z1859,Z5589,Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z329,Z4198,(R Z7232 u88 88),Z329⟩,⟨Z1354,(R Z5220 u86 86),Z1354,Z1354⟩,⟨Z2136,(R Z5730 u103 103),Z2136,Z2136⟩,⟨Z2989,(R (R Z6490 u64 64) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z522 12),(R Z4397 u107 107),(R (R Z7421 u16 16) u80 80),(R u12 Z522 12)⟩,⟨(R u93 Z1487 93),(R Z5331 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6022,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,Z6704,Z3318,Z3318⟩⟩,⟨⟨Z941,Z4603,(R Z7501 u88 88),Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5449 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6170,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3560,Z6843,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z6933 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z995,Z4667,Z7548,Z995⟩,⟨Z1760,(R (R Z5481 u86 86) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3854,(R Z7107 u88 88),(R Z189 u76 76)⟩,⟨Z1206,(R Z4851 u103 103),Z7721,Z1206⟩,⟨Z1943,Z5623,Z1943,Z1943⟩,⟨Z2787,Z6392,Z2787,Z2787⟩⟩,⟨⟨(R u40 Z369 40),(R Z4266 u84 84),(R (R Z7298 u16 16) u80 80),(R u40 Z369 40)⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨Z2184,(R Z5791 u103 103),Z2184,Z2184⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z6548,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4490 u107 107),(R (R Z7444 u16 16) u80 80),(R u12 Z589 12)⟩,⟨(R u29 Z1507 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6068,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,(R (R Z6779 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R Z6959 u88 88),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R Z4776 u103 103),(R Z7604 u64 64),(R u29 Z1044 29)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5526 u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u49 Z2577 49),Z6280,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3882,(R Z7157 u64 64),Z247⟩,⟨(R u93 Z1286 93),(R (R Z4877 u103 103) u107 107),(R Z7781 u64 64),(R u93 Z1286 93)⟩,⟨(R u40 Z1983 40),(R Z5664 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6428,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4326 u86 86),(R Z7341 u88 88),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),Z5275,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2215,Z5954,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6584,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z750 u13 13),Z4528,(R (R Z7469 u16 16) u80 80),(R Z750 u13 13)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5391 u84 84) u103 103) u107 107),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2386 45),Z6106,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3460,Z6800,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,Z7017,(R u65 Z70 65)⟩,⟨Z1116,(R Z4797 u84 84),(R Z7647 u88 88),Z1116⟩,⟨Z1834,(R Z5553 u107 107),Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,(R Z4020 u103 103),(R (R Z7198 u16 16) u80 80),Z300⟩,⟨Z1337,(R Z5203 u84 84),Z1337,Z1337⟩,⟨(R u40 Z2052 40),Z5710,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2953,(R Z6460 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4364 u86 86),(R (R Z7407 u16 16) u80 80),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5314 u84 84) u86 86),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2279,Z5990,Z2279,Z2279⟩,⟨Z3209,Z6662,Z3209,Z3209⟩⟩,⟨⟨Z883,(R Z4567 u107 107),(R (R (R Z7487 u16 16) u64 64) u80 80),Z883⟩,⟨Z1645,(R Z5432 u86 86),Z1645,Z1645⟩,⟨(R (R Z2485 u80 80) u104 104),Z6142,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3527,(R Z6819 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R (R Z7071 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1186,Z4824,Z7688,Z1186⟩,⟨(R Z1866 u104 104),Z5598,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2731,(R Z6356 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z340,Z4215,Z7245,Z340⟩,⟨Z1358,(R Z5227 u103 103),Z1358,Z1358⟩,⟨Z2151,(R Z5738 u107 107),Z2151,Z2151⟩,⟨(R Z2994 u124 124),Z6498,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4414,(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5335 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6034,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,(R (R Z6716 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z958,Z4616,(R Z7506 u88 88),Z958⟩,⟨Z1712,(R (R Z5456 u86 86) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6180,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R Z6855 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R (R Z6937 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z999,(R Z4687 u107 107),(R Z7565 u64 64),Z999⟩,⟨Z1765,(R Z5492 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6242,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3861,(R Z7113 u88 88),(R (R Z193 u76 76) u84 84)⟩,⟨Z1213,Z4857,Z7735,Z1213⟩,⟨Z1960,(R Z5630 u103 103),Z1960,Z1960⟩,⟨(R u63 Z2805 63),(R Z6400 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4280 u84 84),(R (R Z7303 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1396,Z5258,Z1396,Z1396⟩,⟨Z2188,(R Z5805 u107 107),Z2188,Z2188⟩,⟨(R u60 Z3055 60),Z6556,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4495,(R (R Z7449 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5371 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6080,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3390,(R (R Z6783 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z6977 u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z4782,(R Z7629 u64 64),(R u93 Z1083 93)⟩,⟨Z1821,Z5533,Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3886,Z7175,(R u14 Z262 14)⟩,⟨Z1307,Z4887,(R Z7793 u64 64),Z1307⟩,⟨Z1996,Z5678,Z1996,Z1996⟩,⟨(R u49 Z2895 49),Z6436,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4334 u86 86),Z7347,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u60 Z1426 60),Z5280,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),Z5964,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3176,Z6594,Z3176,Z3176⟩⟩,⟨⟨(R Z772 u80 80),Z4535,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5398 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6114,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3467,Z6804,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R (R Z7038 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1120,(R Z4802 u86 86),(R (R Z7659 u64 64) u88 88),Z1120⟩,⟨Z1838,(R (R Z5560 u103 103) u107 107),Z1838,Z1838⟩,⟨Z2628,(R (R Z6330 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z314,(R Z4027 u107 107),(R Z7203 u88 88),Z314⟩,⟨Z1345,(R Z5210 u86 86),Z1345,Z1345⟩,⟨(R (R u40 Z2056 40) u56 56),(R Z5717 u103 103),(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u60 Z2959 60),(R Z6472 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4378,(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z510 u78 78)⟩,⟨(R u29 Z1470 29),(R (R Z5318 u84 84) u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6004,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6672 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z907,Z4584,Z7492,Z907⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5436 u86 86),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6152,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3540,(R (R Z6828 u64 64) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R (R Z7076 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1192,(R Z4830 u103 103),(R Z7696 u64 64),Z1192⟩,⟨Z1871,(R Z5602 u107 107),Z1871,Z1871⟩,⟨Z2752,Z6364,Z2752,Z2752⟩⟩,⟨⟨(R Z349 u103 103),(R Z4223 u103 103),Z7280,(R Z349 u103 103)⟩,⟨Z1363,Z5233,Z1363,Z1363⟩,⟨Z2158,Z5754,Z2158,Z2158⟩,⟨Z2999,Z6512,Z2999,Z2999⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z4434,(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z563 u76 76) u107 107)⟩,⟨(R u93 Z1495 93),(R Z5342 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3331,(R (R Z6733 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z979,(R (R Z4627 u103 103) u107 107),(R (R Z7511 u64 64) u88 88),Z979⟩,⟨Z1735,(R Z5462 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z6188 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z6869,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z6900 u64 64),(R u1 Z4 1)⟩,⟨(R Z986 u84 84),(R Z4642 u103 103),Z7525,(R Z986 u84 84)⟩,⟨Z1751,(R Z5468 u86 86),Z1751,Z1751⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3820,Z7082,(R u12 Z158 12)⟩,⟨(R Z1197 u88 88),Z4838,Z7703,(R Z1197 u88 88)⟩,⟨(R Z1920 u103 103),Z5610,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2763 120),Z6378,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z356,Z4236,(R Z7291 u64 64),Z356⟩,⟨Z1376,Z5240,Z1376,Z1376⟩,⟨Z2166,(R Z5766 u103 103),Z2166,Z2166⟩,⟨(R u60 Z3007 60),Z6524,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4447 u107 107),(R (R Z7435 u16 16) u80 80),(R u12 Z574 12)⟩,⟨Z1500,(R Z5352 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R Z6054 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,(R Z6752 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z1004,(R Z4768 u84 84),(R Z7575 u88 88),Z1004⟩,⟨Z1788,Z5511,Z1788,Z1788⟩,⟨(R u113 Z2555 113),Z6252,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,Z7123,(R u65 Z221 65)⟩,⟨(R Z1225 u56 56),Z4863,Z7749,(R Z1225 u56 56)⟩,⟨(R Z1972 u104 104),(R Z5641 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6410,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4294 u84 84),Z7310,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1409,Z5263,Z1409,Z1409⟩,⟨Z2204,(R (R Z5823 u103 103) u107 107),Z2204,Z2204⟩,⟨(R u60 Z3066 60),(R Z6566 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4516,(R (R Z7455 u16 16) u80 80),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5377 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6090,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3434,(R (R Z6789 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z6982,(R u65 Z63 65)⟩,⟨Z1101,(R Z4788 u84 84),(R Z7638 u88 88),Z1101⟩,⟨Z1827,Z5540,Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,(R Z3990 u86 86),(R (R Z7189 u16 16) u80 80),Z286⟩,⟨Z1327,(R Z5194 u84 84),(R Z7829 u64 64),Z1327⟩,⟨(R u40 Z2035 40),(R Z5687 u107 107),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2927 113),(R Z6446 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z4347 u86 86) u107 107),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u60 Z1431 60),(R Z5290 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u12 Z2255 12),Z5976,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3183 u61 61),Z6636,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4554,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5418 u86 86),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,(R Z6124 u88 88),Z2435,Z2435⟩,⟨Z3496,Z6811,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,Z7057,(R u1 Z101 1)⟩,⟨Z1158,(R (R Z4807 u86 86) u107 107),(R (R Z7677 u64 64) u88 88),Z1158⟩,⟨Z1853,(R Z5572 u107 107),Z1853,Z1853⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6342 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z323,(R Z4190 u84 84),(R Z7227 u88 88),Z323⟩,⟨Z1350,(R Z5215 u86 86),Z1350,Z1350⟩,⟨(R u109 Z2116 109),(R Z5725 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R Z6484 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z518 12),(R Z4390 u103 103),(R (R Z7418 u16 16) u80 80),(R u12 Z518 12)⟩,⟨(R u93 Z1484 93),(R Z5328 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6016,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3310 120),Z6694,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4599 u107 107),Z7498,(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5445 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6162,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3550,Z6839,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z6917 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z992,(R Z4651 u107 107),Z7534,Z992⟩,⟨Z1756,(R (R Z5475 u86 86) u107 107),Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z6220,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z174,Z3825,Z7091,Z174⟩,⟨Z1202,Z4844,Z7716,Z1202⟩,⟨(R u40 Z1936 40),Z5618,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u120 Z2774 120),Z6386,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4256 u84 84) u86 86),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u40 Z363 40)⟩,⟨Z1384,Z5248,Z1384,Z1384⟩,⟨Z2178,Z5781,Z2178,Z2178⟩,⟨(R u63 Z3018 63),Z6536,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z581 12),Z4462,(R (R Z7440 u16 16) u80 80),(R u12 Z581 12)⟩,⟨(R u29 Z1504 29),(R Z5358 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z6062,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,(R (R Z6764 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z6952,Z35⟩,⟨Z1008,Z4772,Z7583,Z1008⟩,⟨(R (R Z1813 u103 103) u107 107),Z5516,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2574,Z6270,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3879,Z7143,(R u65 Z233 65)⟩,⟨(R u29 Z1267 29),(R Z4870 u107 107),Z7777,(R u29 Z1267 29)⟩,⟨(R Z1976 u104 104),(R Z5657 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2877 120),Z6422,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4314 u86 86),Z7318,(R u65 Z434 65)⟩,⟨Z1413,Z5270,Z1413,Z1413⟩,⟨Z2211,(R Z5841 u107 107),Z2211,Z2211⟩,⟨(R (R u60 Z3075 60) u64 64),Z6578,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4523 u103 103),(R (R Z7459 u16 16) u80 80),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5384 u84 84) u107 107),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R Z6098 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3455,Z6795,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R Z7000 u64 64),(R u65 Z67 65)⟩,⟨Z1111,(R Z4792 u84 84),(R (R Z7642 u64 64) u88 88),Z1111⟩,⟨(R u40 Z1831 40),(R Z5545 u107 107),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2612 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4008,(R (R Z7193 u16 16) u80 80),(R (R Z297 u78 78) u86 86)⟩,⟨Z1333,(R (R Z5200 u84 84) u103 103),Z7840,Z1333⟩,⟨(R u40 Z2045 40),Z5700,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2946,(R Z6454 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z478 14),(R Z4351 u86 86),(R (R Z7404 u16 16) u80 80),(R u14 Z478 14)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5301 u107 107),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u60 Z2259 60),(R Z5984 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3206,Z6656,Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4560 u103 103),(R (R Z7484 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5425 u86 86) u107 107),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2482 u104 104),Z6132,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3505,Z6815,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R (R Z7068 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1171,(R Z4818 u103 103),(R (R Z7684 u64 64) u88 88),Z1171⟩,⟨Z1860,(R Z5592 u107 107),Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z6350,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,Z4210,(R Z7233 u88 88),Z331⟩,⟨Z1355,Z5222,Z1355,Z1355⟩,⟨Z2144,(R Z5732 u107 107),Z2144,Z2144⟩,⟨Z2990,(R (R Z6492 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z531,(R Z4399 u107 107),(R (R (R Z7422 u16 16) u64 64) u80 80),Z531⟩,⟨(R u93 Z1488 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,(R Z6706 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z943,Z4604,(R Z7502 u88 88),Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5452 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3561,Z6845,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z996,Z4668,Z7552,Z996⟩,⟨Z1761,(R (R (R Z5482 u86 86) u103 103) u107 107),Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3858,(R Z7108 u88 88),(R Z190 u84 84)⟩,⟨Z1207,Z4852,(R Z7722 u64 64),Z1207⟩,⟨Z1949,(R Z5625 u103 103),Z1949,Z1949⟩,⟨(R u63 Z2801 63),Z6394,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4270 u84 84),(R (R Z7300 u16 16) u80 80),(R u40 Z372 40)⟩,⟨Z1391,(R Z5252 u107 107),Z1391,Z1391⟩,⟨Z2185,(R Z5794 u103 103),Z2185,Z2185⟩,⟨(R (R Z3049 u107 107) u124 124),Z6550,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4491 u107 107),(R (R Z7446 u16 16) u80 80),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5366 u84 84),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6074,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3378,(R (R Z6780 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R Z6971 u88 88),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z4777,Z7612,(R u29 Z1057 29)⟩,⟨Z1818,Z5527,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6282,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3883,Z7158,(R u14 Z255 14)⟩,⟨(R u93 Z1287 93),(R Z4878 u103 103),Z7782,(R u93 Z1287 93)⟩,⟨(R u40 Z1984 40),(R Z5666 u107 107),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6430,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4328 u86 86),(R (R Z7342 u64 64) u88 88),(R u65 Z447 65)⟩,⟨(R u12 Z1421 12),(R Z5277 u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2242,Z5956,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6586,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z767,(R Z4530 u107 107),(R (R Z7470 u16 16) u80 80),Z767⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5392 u84 84) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2393 45),Z6108,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3462,Z6801,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z7027,(R u65 Z71 65)⟩,⟨Z1117,(R Z4799 u86 86),(R (R Z7651 u64 64) u88 88),Z1117⟩,⟨(R u40 Z1835 40),Z5554,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2616 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,Z4023,(R (R Z7199 u16 16) u80 80),Z308⟩,⟨Z1341,(R Z5206 u84 84),Z1341,Z1341⟩,⟨(R (R u40 Z2053 40) u56 56),(R Z5711 u107 107),(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨Z2956,(R Z6466 u88 88),Z2956,Z2956⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4370,(R (R Z7408 u16 16) u80 80),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5315 u84 84) u86 86),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z5992,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6664,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z894,(R Z4568 u107 107),(R (R (R Z7488 u16 16) u64 64) u80 80),Z894⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5433 u86 86),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6146,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3528,(R Z6822 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R (R Z7072 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1187,Z4827,Z7691,Z1187⟩,⟨(R Z1867 u104 104),Z5599,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2734,Z6358,Z2734,Z2734⟩⟩,⟨⟨Z343,Z4216,Z7254,Z343⟩,⟨Z1359,Z5228,Z1359,Z1359⟩,⟨Z2152,(R Z5741 u107 107),Z2152,Z2152⟩,⟨(R Z2995 u124 124),Z6500,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4415,(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R Z560 u76 76) u107 107)⟩,⟨(R u93 Z1492 93),(R Z5338 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6036,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z6722,Z3325,Z3325⟩⟩,⟨⟨Z959,(R Z4623 u103 103),(R Z7507 u88 88),Z959⟩,⟨Z1723,(R Z5457 u86 86),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z6182,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3569,Z6863,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R (R Z6940 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1000,(R Z4688 u107 107),(R Z7567 u88 88),Z1000⟩,⟨Z1770,(R (R Z5494 u86 86) u107 107),Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z6244,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3866,(R Z7114 u88 88),Z194⟩,⟨Z1215,Z4859,Z7737,Z1215⟩,⟨Z1967,(R Z5632 u107 107),Z1967,Z1967⟩,⟨(R u63 Z2807 63),(R Z6402 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4282 u84 84) u103 103),(R (R Z7305 u16 16) u80 80),(R (R Z401 u80 80) u104 104)⟩,⟨Z1400,Z5259,Z1400,Z1400⟩,⟨Z2197,Z5809,Z2197,Z2197⟩,⟨(R u60 Z3056 60),Z6558,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4496,(R (R Z7450 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5373 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z6082,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3392,(R (R Z6784 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R Z6978 u88 88),(R u1 Z43 1)⟩,⟨(R Z1091 u86 86),(R (R Z4784 u84 84) u86 86),(R Z7631 u64 64),(R Z1091 u86 86)⟩,⟨Z1822,(R Z5534 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z3938,(R Z7176 u88 88),Z263⟩,⟨Z1316,(R Z4889 u107 107),Z7818,Z1316⟩,⟨Z2003,(R Z5680 u103 103),Z2003,Z2003⟩,⟨(R u49 Z2902 49),Z6438,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4336 u86 86),Z7351,(R u14 Z465 14)⟩,⟨(R u12 Z1427 12),Z5283,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u12 Z2249 12),Z5966,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6596,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4536,(R (R Z7474 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5401 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),Z6116,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3488,(R Z6805 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R Z7041 u88 88),(R u1 Z91 1)⟩,⟨Z1121,(R Z4803 u86 86),(R Z7668 u88 88),Z1121⟩,⟨Z1846,(R Z5561 u103 103),Z1846,Z1846⟩,⟨(R u60 Z2648 60),(R (R Z6332 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z315,(R Z4028 u107 107),Z7204,Z315⟩,⟨Z1346,(R Z5211 u86 86),Z1346,Z1346⟩,⟨Z2083,Z5718,Z2083,Z2083⟩,⟨(R u60 Z2962 60),(R Z6474 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4382,(R (R Z7412 u16 16) u80 80),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1473 29),(R (R (R Z5319 u84 84) u86 86) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6006,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6676,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z908,(R Z4590 u103 103),Z7494,Z908⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5437 u86 86) u107 107),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2494 49),Z6154,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3542,Z6829,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R (R Z7077 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1193,Z4831,Z7698,Z1193⟩,⟨(R u45 Z1873 45),Z5603,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,Z6366,Z2754,Z2754⟩⟩,⟨⟨(R Z350 u103 103),(R Z4224 u103 103),(R Z7282 u64 64),(R Z350 u103 103)⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨Z2159,(R Z5755 u107 107),Z2159,Z2159⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6516,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4440 u103 103),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),(R Z5343 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6046,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z6741,Z3333,Z3333⟩⟩,⟨⟨Z980,(R (R Z4628 u103 103) u107 107),Z7516,Z980⟩,⟨Z1736,(R Z5464 u86 86),Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6190,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,(R Z6873 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R (R Z6902 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z988,(R Z4643 u103 103),Z7528,Z988⟩,⟨Z1752,(R Z5471 u86 86),Z1752,Z1752⟩,⟨(R u49 Z2524 49),Z6212,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3821,Z7085,(R u12 Z159 12)⟩,⟨(R Z1198 u88 88),Z4840,(R Z7704 u64 64),(R Z1198 u88 88)⟩,⟨Z1924,(R Z5611 u107 107),Z1924,Z1924⟩,⟨Z2768,Z6380,Z2768,Z2768⟩⟩,⟨⟨(R u40 Z357 40),Z4247,(R Z7292 u64 64),(R u40 Z357 40)⟩,⟨Z1380,(R Z5241 u107 107),Z1380,Z1380⟩,⟨Z2175,Z5772,Z2175,Z2175⟩,⟨(R u60 Z3009 60),Z6528,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z575 12),Z4450,(R (R Z7437 u16 16) u80 80),(R u12 Z575 12)⟩,⟨(R u29 Z1501 29),(R Z5353 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R Z6056 u88 88),Z2329,Z2329⟩,⟨Z3351,Z6759,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z6947 u88 88),(R u65 Z31 65)⟩,⟨Z1005,(R Z4769 u86 86),(R Z7576 u88 88),Z1005⟩,⟨Z1789,Z5512,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6254,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,Z7125,(R u65 Z226 65)⟩,⟨(R Z1226 u56 56),Z4866,Z7754,(R Z1226 u56 56)⟩,⟨(R Z1973 u104 104),Z5645,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2867 120),Z6412,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4296 u84 84),Z7311,(R u1 Z408 1)⟩,⟨Z1410,Z5266,Z1410,Z1410⟩,⟨Z2205,(R (R Z5826 u103 103) u107 107),Z2205,Z2205⟩,⟨(R u60 Z3067 60),(R Z6568 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4519,(R (R Z7456 u16 16) u80 80),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1556 29),(R Z5380 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),Z6092,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3451,(R (R Z6791 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z6987,(R u65 Z64 65)⟩,⟨Z1105,(R Z4789 u84 84),(R Z7639 u88 88),Z1105⟩,⟨Z1828,Z5542,Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z3992 u86 86),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z294 u78 78) u86 86)⟩,⟨Z1328,(R Z5195 u84 84),Z7830,Z1328⟩,⟨(R u40 Z2037 40),Z5688,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2933 113),(R Z6448 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4348 u86 86) u107 107),(R (R Z7400 u16 16) u80 80),(R u12 Z474 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5292 u107 107),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u60 Z2256 60),Z5978,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3195,Z6640,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4555,(R (R Z7479 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1628 u64 64),(R Z5420 u86 86),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6126,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3498,Z6812,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,Z7059,(R u1 Z102 1)⟩,⟨Z1161,(R Z4808 u86 86),(R Z7678 u88 88),Z1161⟩,⟨Z1854,(R Z5575 u107 107),Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z325,(R Z4194 u86 86),(R Z7228 u88 88),Z325⟩,⟨Z1352,(R (R Z5216 u86 86) u107 107),Z1352,Z1352⟩,⟨(R u109 Z2128 109),(R (R Z5726 u103 103) u107 107),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,(R Z6486 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z519 12),(R Z4392 u103 103),(R (R Z7419 u16 16) u80 80),(R u12 Z519 12)⟩,⟨(R u93 Z1485 93),(R Z5329 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6018,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6696,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z934 u86 86),(R Z4600 u107 107),Z7499,(R Z934 u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5446 u86 86) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6164,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3551,Z6841,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z6920 u88 88),(R u65 Z19 65)⟩,⟨Z993,Z4656,Z7546,Z993⟩,⟨Z1758,(R Z5476 u86 86),Z1758,Z1758⟩,⟨(R u49 Z2528 49),Z6224,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z180,Z3830,Z7092,Z180⟩,⟨Z1203,Z4849,Z7718,Z1203⟩,⟨(R u40 Z1937 40),(R Z5619 u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2777,Z6388,Z2777,Z2777⟩⟩,⟨⟨Z365,(R Z4258 u84 84),(R (R Z7296 u16 16) u80 80),Z365⟩,⟨Z1385,Z5249,Z1385,Z1385⟩,⟨Z2182,(R Z5789 u103 103),Z2182,Z2182⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z6544,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z585 12),Z4470,(R (R Z7442 u16 16) u80 80),(R u12 Z585 12)⟩,⟨(R u29 Z1505 29),(R Z5363 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6064,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3359,Z6766,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z6955,(R u1 Z36 1)⟩,⟨Z1009,Z4773,(R Z7587 u64 64),Z1009⟩,⟨(R Z1814 u103 103),Z5519,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z6276,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7154,(R u65 Z239 65)⟩,⟨Z1278,Z4871,Z7778,Z1278⟩,⟨(R u40 Z1978 40),Z5658,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6424,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4318 u86 86),Z7323,(R u65 Z440 65)⟩,⟨(R u12 Z1416 12),(R Z5271 u107 107),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2212,Z5845,Z2212,Z2212⟩,⟨(R (R u60 Z3077 60) u64 64),Z6580,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4524 u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z747 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5385 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2384 45),(R Z6100 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3456,Z6797,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z7002,(R u65 Z68 65)⟩,⟨Z1113,(R (R Z4793 u84 84) u107 107),(R Z7643 u88 88),Z1113⟩,⟨Z1832,Z5549,Z1832,Z1832⟩,⟨(R u113 Z2613 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4012,(R (R Z7195 u16 16) u80 80),(R (R Z298 u78 78) u86 86)⟩,⟨Z1335,(R Z5201 u84 84),Z1335,Z1335⟩,⟨(R u40 Z2048 40),Z5708,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u60 Z2947 60),(R Z6456 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z495,(R Z4352 u86 86),(R (R Z7405 u16 16) u80 80),Z495⟩,⟨(R (R Z1462 u76 76) u124 124),Z5305,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5986,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3207,Z6658,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4564,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5426 u86 86),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6134,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3506,(R Z6817 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R (R Z7069 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1172,Z4819,(R (R Z7686 u64 64) u88 88),Z1172⟩,⟨Z1864,Z5593,Z1864,Z1864⟩,⟨(R u113 Z2719 113),Z6352,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z332,Z4211,(R Z7235 u88 88),Z332⟩,⟨Z1356,Z5223,Z1356,Z1356⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨Z2991,Z6494,Z2991,Z2991⟩⟩,⟨⟨Z550,(R Z4400 u107 107),(R (R (R Z7423 u16 16) u80 80) u88 88),Z550⟩,⟨(R u93 Z1489 93),(R Z5333 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z6026 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,(R Z6708 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z954,Z4614,(R Z7503 u88 88),Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5454 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,Z6849,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R (R Z6935 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z997,(R Z4675 u107 107),(R Z7556 u64 64),Z997⟩,⟨Z1762,(R (R Z5483 u86 86) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6238,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3859,(R Z7109 u88 88),(R (R Z191 u76 76) u84 84)⟩,⟨Z1209,(R Z4853 u107 107),Z7730,Z1209⟩,⟨Z1956,(R (R Z5626 u103 103) u107 107),Z1956,Z1956⟩,⟨(R u63 Z2802 63),Z6396,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4274 u84 84),(R (R Z7301 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨Z2186,Z5797,Z2186,Z2186⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z6552,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4492 u107 107),(R (R Z7447 u16 16) u80 80),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5367 u84 84) u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6076,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3382,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,(R Z6973 u88 88),(R u1 Z40 1)⟩,⟨Z1065,(R Z4778 u107 107),Z7613,Z1065⟩,⟨(R u40 Z1819 40),Z5530,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2579 49),Z6288,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3884,Z7164,(R u14 Z256 14)⟩,⟨(R u93 Z1292 93),(R Z4881 u103 103),(R Z7786 u64 64),(R u93 Z1292 93)⟩,⟨(R u40 Z1987 40),(R Z5674 u107 107),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6432,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z455,(R Z4331 u86 86),Z7344,Z455⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5278,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u60 Z2245 60),Z5958,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6588,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z768,(R Z4531 u107 107),(R (R Z7471 u16 16) u80 80),Z768⟩,⟨(R u93 Z1580 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6110 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3463,Z6802,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7028,Z88⟩,⟨Z1118,(R Z4800 u86 86),(R Z7653 u88 88),Z1118⟩,⟨(R u40 Z1836 40),Z5557,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2617 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,Z4024,(R (R Z7200 u16 16) u80 80),Z309⟩,⟨Z1343,(R Z5208 u86 86),Z1343,Z1343⟩,⟨(R (R u40 Z2054 40) u56 56),Z5712,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u60 Z2957 60),(R Z6468 u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4373,(R (R Z7409 u16 16) u80 80),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),(R (R Z5316 u84 84) u86 86),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z5994,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6666,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z904,Z4572,(R Z7489 u88 88),Z904⟩,⟨(R Z1654 u88 88),(R Z5434 u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6148,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3531,(R Z6823 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R (R Z7073 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1190,Z4828,Z7692,Z1190⟩,⟨(R Z1869 u104 104),(R Z5600 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2742,Z6360,Z2742,Z2742⟩⟩,⟨⟨Z347,Z4219,Z7262,Z347⟩,⟨Z1360,(R Z5229 u107 107),Z1360,Z1360⟩,⟨Z2156,Z5745,Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z6508,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z4416,(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z561 u76 76) u107 107)⟩,⟨(R u93 Z1493 93),(R Z5340 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6038,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,Z6724,Z3327,Z3327⟩⟩,⟨⟨Z960,(R Z4624 u103 103),(R Z7509 u88 88),Z960⟩,⟨Z1733,(R (R Z5458 u86 86) u107 107),Z1733,Z1733⟩,⟨(R u113 Z2516 113),Z6184,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,Z6864,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R (R Z6941 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1001,Z4702,(R Z7568 u88 88),Z1001⟩,⟨Z1783,(R (R Z5497 u86 86) u107 107),Z1783,Z1783⟩,⟨(R u113 Z2552 113),(R Z6246 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R Z7115 u88 88),(R u1 Z195 1)⟩,⟨Z1218,(R Z4860 u103 103),Z7739,Z1218⟩,⟨Z1968,Z5633,Z1968,Z1968⟩,⟨(R Z2810 u56 56),(R Z6404 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4284 u84 84) u103 103),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z402 u88 88) u104 104)⟩,⟨Z1406,(R Z5260 u103 103),Z1406,Z1406⟩,⟨Z2198,(R (R Z5817 u103 103) u107 107),Z2198,Z2198⟩,⟨(R u60 Z3060 60),Z6560,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4505,(R (R Z7451 u16 16) u80 80),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6084,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,(R (R Z6786 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z6979 u88 88),(R u1 Z44 1)⟩,⟨Z1096,(R Z4785 u84 84),(R Z7633 u88 88),Z1096⟩,⟨(R u40 Z1823 40),Z5535,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2589 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3983,Z7181,(R u14 Z267 14)⟩,⟨Z1321,(R Z4892 u107 107),Z7820,Z1321⟩,⟨(R u40 Z2031 40),(R (R Z5681 u103 103) u107 107),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u49 Z2907 49),Z6440,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4338 u86 86) u103 103),Z7383,(R u14 Z466 14)⟩,⟨(R u60 Z1428 60),(R Z5285 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2250 60),(R (R Z5970 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6598 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4547,(R (R Z7475 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5403 u84 84) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6118,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3489,(R Z6806 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,Z7050,(R u1 Z92 1)⟩,⟨Z1148,(R Z4804 u86 86),(R Z7669 u88 88),Z1148⟩,⟨Z1847,(R Z5564 u103 103),Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R (R Z6334 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z317,Z4032,Z7210,Z317⟩,⟨Z1347,(R Z5212 u86 86),Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R Z5719 u107 107),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2964,(R Z6476 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z512,Z4384,(R (R Z7413 u16 16) u80 80),Z512⟩,⟨(R u29 Z1474 29),(R (R (R Z5321 u84 84) u86 86) u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),Z6008,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u120 Z3304 120),Z6680,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z4592 u103 103),Z7495,(R (R Z930 u84 84) u86 86)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5438 u86 86),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z6156,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3545,Z6833,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R (R Z7078 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1194,(R Z4832 u107 107),Z7699,Z1194⟩,⟨Z1894,Z5606,Z1894,Z1894⟩,⟨(R Z2755 u56 56),Z6368,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z351 u103 103),Z4225,Z7284,(R Z351 u103 103)⟩,⟨Z1369,Z5237,Z1369,Z1369⟩,⟨Z2160,Z5756,Z2160,Z2160⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6518,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u12 Z568 12),Z4442,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u12 Z568 12)⟩,⟨(R u93 Z1497 93),(R Z5345 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6048,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z6748,Z3335,Z3335⟩⟩,⟨⟨(R Z983 u84 84),(R Z4629 u103 103),Z7517,(R Z983 u84 84)⟩,⟨Z1737,(R (R Z5465 u86 86) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2520 113),Z6192,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3591,Z6875,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R Z6905 u88 88),(R u1 Z8 1)⟩,⟨Z990,(R Z4644 u103 103),Z7529,Z990⟩,⟨Z1753,(R (R Z5473 u86 86) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z6216,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3823,Z7086,(R u12 Z161 12)⟩,⟨(R Z1199 u88 88),(R Z4841 u103 103),Z7712,(R Z1199 u88 88)⟩,⟨(R u40 Z1925 40),Z5612,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u120 Z2771 120),Z6382,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z359,Z4248,(R (R Z7293 u16 16) u80 80),Z359⟩,⟨Z1382,Z5242,Z1382,Z1382⟩,⟨Z2176,(R Z5774 u107 107),Z2176,Z2176⟩,⟨(R u63 Z3011 63),(R Z6530 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u12 Z579 12),Z4451,(R (R Z7438 u16 16) u80 80),(R u12 Z579 12)⟩,⟨(R u29 Z1502 29),(R Z5354 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6058,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,Z6761,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z6948,(R u65 Z32 65)⟩,⟨Z1006,Z4770,(R (R Z7577 u64 64) u88 88),Z1006⟩,⟨Z1791,Z5514,Z1791,Z1791⟩,⟨(R u113 Z2557 113),Z6258,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R Z7127 u64 64),(R u65 Z227 65)⟩,⟨Z1254,(R Z4868 u103 103),Z7760,Z1254⟩,⟨(R Z1974 u104 104),Z5654,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2868 120),Z6414,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4306 u84 84),Z7314,(R u1 Z414 1)⟩,⟨Z1411,Z5268,Z1411,Z1411⟩,⟨Z2209,(R Z5830 u103 103),Z2209,Z2209⟩,⟨(R u60 Z3068 60),Z6574,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z724,Z4520,(R (R Z7457 u16 16) u80 80),Z724⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5382 u84 84) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2381 u78 78),Z6094,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3452,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,Z6989,(R u65 Z65 65)⟩,⟨Z1107,(R Z4790 u84 84),(R Z7640 u88 88),Z1107⟩,⟨(R u40 Z1829 40),(R Z5543 u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2604 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4000,(R (R Z7191 u16 16) u80 80),(R Z295 u78 78)⟩,⟨Z1329,(R Z5197 u84 84),(R Z7832 u64 64),Z1329⟩,⟨(R u40 Z2039 40),(R Z5693 u107 107),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2934 113),(R Z6450 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4349 u86 86),(R (R Z7401 u16 16) u80 80),(R u12 Z475 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5293,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u12 Z2257 12),Z5980,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3198,Z6644,Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4556,(R (R Z7481 u16 16) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5422 u86 86),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2467,Z6128,Z2467,Z2467⟩,⟨Z3500,Z6813,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,Z7061,(R u1 Z103 1)⟩,⟨Z1167,(R Z4811 u86 86),(R Z7679 u88 88),Z1167⟩,⟨Z1858,Z5579,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,(R Z4196 u86 86),(R Z7229 u88 88),Z328⟩,⟨Z1353,(R Z5217 u86 86),Z1353,Z1353⟩,⟨(R Z2133 u107 107),(R Z5727 u103 103),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2982,(R Z6488 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z521 12),Z4395,(R (R Z7420 u16 16) u80 80),(R u12 Z521 12)⟩,⟨(R u93 Z1486 93),(R Z5330 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6020,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R Z6698 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z936,Z4602,(R Z7500 u64 64),Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5448 u86 86) u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6168 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3559,Z6842,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R Z6932 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z994,Z4666,Z7547,Z994⟩,⟨Z1759,(R Z5479 u86 86),Z1759,Z1759⟩,⟨(R u49 Z2529 49),Z6228,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3842,Z7093,(R (R Z188 u76 76) u84 84)⟩,⟨Z1204,Z4850,Z7720,Z1204⟩,⟨(R u40 Z1940 40),Z5620,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2785 u86 86),Z6390,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4262 u84 84),(R (R Z7297 u16 16) u80 80),(R u40 Z366 40)⟩,⟨Z1388,(R Z5250 u103 103),Z1388,Z1388⟩,⟨Z2183,(R (R Z5790 u103 103) u107 107),Z2183,Z2183⟩,⟨(R (R Z3047 u124 124) u127 127),Z6546,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4481 u103 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5364 u84 84),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2334 45),Z6066,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z6770,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,Z6956,(R u1 Z37 1)⟩,⟨Z1042,Z4775,Z7591,Z1042⟩,⟨(R Z1815 u107 107),(R Z5524 u103 103),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u49 Z2576 49),Z6278,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3881,Z7156,Z244⟩,⟨(R u93 Z1281 93),Z4874,Z7780,(R u93 Z1281 93)⟩,⟨(R u40 Z1982 40),Z5661,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6426,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4322 u86 86),Z7330,(R u65 Z441 65)⟩,⟨(R u12 Z1419 12),Z5272,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2214,(R Z5855 u107 107),Z2214,Z2214⟩,⟨(R (R u60 Z3078 60) u64 64),Z6582,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4527,(R (R Z7468 u16 16) u80 80),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R Z5388 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6102,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3458,Z6799,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,Z7004,(R u65 Z69 65)⟩,⟨Z1114,(R Z4794 u84 84),(R Z7646 u88 88),Z1114⟩,⟨Z1833,Z5552,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4016,(R (R Z7197 u16 16) u80 80),(R (R Z299 u78 78) u86 86)⟩,⟨Z1336,(R (R Z5202 u84 84) u107 107),Z1336,Z1336⟩,⟨(R (R u40 Z2051 40) u56 56),(R Z5709 u103 103),(R (R u40 Z2051 40) u56 56),(R (R u40 Z2051 40) u56 56)⟩,⟨Z2952,(R Z6458 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z505,(R Z4362 u86 86),(R (R Z7406 u16 16) u80 80),Z505⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5313 u84 84) u86 86),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5988,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3208,Z6660,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4565 u107 107),(R (R Z7486 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,(R Z5429 u86 86),Z1639,Z1639⟩,⟨(R Z2484 u80 80),Z6136,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3521,(R Z6818 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨Z1173,(R Z4820 u107 107),(R (R Z7687 u64 64) u88 88),Z1173⟩,⟨(R Z1865 u104 104),Z5596,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2726 113),(R Z6354 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z334,Z4212,(R (R Z7237 u64 64) u88 88),Z334⟩,⟨Z1357,Z5224,Z1357,Z1357⟩,⟨Z2150,Z5736,Z2150,Z2150⟩,⟨(R Z2993 u124 124),Z6496,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z555,Z4404,(R (R (R Z7424 u16 16) u80 80) u88 88),Z555⟩,⟨(R u93 Z1490 93),(R (R Z5334 u84 84) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,(R Z6710 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z957,Z4615,(R Z7505 u88 88),Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5455 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6178,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z6850,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R (R Z6936 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z998,(R Z4676 u107 107),Z7557,Z998⟩,⟨Z1763,(R Z5489 u86 86),Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z6240,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3860,(R Z7112 u88 88),(R (R Z192 u76 76) u84 84)⟩,⟨Z1212,Z4854,(R Z7732 u64 64),Z1212⟩,⟨Z1957,(R Z5627 u103 103),Z1957,Z1957⟩,⟨(R u63 Z2804 63),(R Z6398 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z380,(R Z4276 u84 84),(R (R Z7302 u16 16) u80 80),Z380⟩,⟨Z1395,Z5256,Z1395,Z1395⟩,⟨Z2187,(R Z5802 u107 107),Z2187,Z2187⟩,⟨(R u60 Z3054 60),Z6554,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4493,(R (R Z7448 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5368 u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6078,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3385,(R (R Z6782 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,(R Z6975 u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4779,(R Z7622 u64 64),(R u93 Z1082 93)⟩,⟨Z1820,Z5532,Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R Z6290 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3885,(R (R Z7173 u16 16) u80 80),(R u14 Z261 14)⟩,⟨(R u93 Z1293 93),(R Z4883 u107 107),Z7788,(R u93 Z1293 93)⟩,⟨Z1993,Z5675,Z1993,Z1993⟩,⟨Z2893,Z6434,Z2893,Z2893⟩⟩,⟨⟨Z459,(R Z4333 u86 86),Z7346,Z459⟩,⟨(R u12 Z1425 12),(R Z5279 u107 107),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2246 12),Z5960,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3158,Z6590,Z3158,Z3158⟩⟩,⟨⟨(R Z771 u80 80),(R Z4532 u107 107),(R (R Z7472 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5397 u84 84) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3465,Z6803,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R Z7036 u64 64),(R u1 Z89 1)⟩,⟨Z1119,(R Z4801 u86 86),(R Z7655 u88 88),Z1119⟩,⟨(R u40 Z1837 40),(R Z5559 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2626,(R (R Z6328 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z310,(R Z4025 u107 107),(R (R (R Z7201 u16 16) u64 64) u80 80),Z310⟩,⟨Z1344,(R Z5209 u86 86),Z1344,Z1344⟩,⟨(R (R u40 Z2055 40) u56 56),Z5715,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u60 Z2958 60),(R Z6470 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4374,(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z509 u76 76)⟩,⟨(R u29 Z1469 29),(R (R Z5317 u84 84) u86 86),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z5996,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6668,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z906,Z4583,Z7490,Z906⟩,⟨(R Z1655 u80 80),(R (R Z5435 u86 86) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z6150,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3536,(R Z6826 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R (R Z7075 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1191,Z4829,Z7694,Z1191⟩,⟨(R Z1870 u104 104),Z5601,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2743,Z6362,Z2743,Z2743⟩⟩,⟨⟨(R Z348 u103 103),Z4220,Z7278,(R Z348 u103 103)⟩,⟨Z1362,Z5230,Z1362,Z1362⟩,⟨Z2157,(R Z5753 u103 103),Z2157,Z2157⟩,⟨(R Z2998 u124 124),Z6510,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4428,(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z562 u76 76) u107 107)⟩,⟨(R u93 Z1494 93),(R Z5341 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z6730 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z962,(R (R Z4625 u103 103) u107 107),(R Z7510 u88 88),Z962⟩,⟨Z1734,(R Z5459 u86 86),Z1734,Z1734⟩,⟨(R u113 Z2517 113),(R Z6186 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,Z6865,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R (R Z6942 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1002,Z4703,(R Z7569 u88 88),Z1002⟩,⟨Z1786,(R Z5501 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2553 113),(R Z6248 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R Z7116 u88 88),(R u1 Z201 1)⟩,⟨(R Z1223 u56 56),Z4861,(R Z7740 u64 64),(R Z1223 u56 56)⟩,⟨Z1969,Z5636,Z1969,Z1969⟩,⟨(R u120 Z2817 120),Z6406,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4288 u84 84),Z7307,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1407,Z5261,Z1407,Z1407⟩,⟨Z2199,(R Z5818 u103 103),Z2199,Z2199⟩,⟨(R u60 Z3061 60),Z6562,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4507,(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1553,(R Z5375 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6086,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3432,(R (R Z6787 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R Z6980 u88 88),(R u1 Z45 1)⟩,⟨Z1098,(R Z4786 u84 84),(R Z7634 u88 88),Z1098⟩,⟨(R u40 Z1824 40),(R Z5536 u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2590 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z3984,Z7182,Z270⟩,⟨Z1322,Z4896,Z7821,Z1322⟩,⟨(R u40 Z2032 40),(R Z5682 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u49 Z2908 49),Z6442,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z4340 u86 86) u103 103),(R Z7397 u64 64),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5286 u103 103) u107 107),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z5972 u16 16) u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6630,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z776,Z4548,(R (R Z7476 u16 16) u80 80),Z776⟩,⟨(R u93 Z1593 93),(R (R Z5406 u84 84) u107 107),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z6120,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,Z6807,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,Z7054,(R u1 Z99 1)⟩,⟨Z1154,(R (R Z4805 u86 86) u103 103),(R (R Z7672 u64 64) u88 88),Z1154⟩,⟨Z1848,(R Z5566 u107 107),Z1848,Z1848⟩,⟨(R u120 Z2660 120),(R (R Z6336 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z318,Z4043,Z7216,Z318⟩,⟨Z1348,(R Z5213 u86 86),Z1348,Z1348⟩,⟨Z2107,Z5720,Z2107,Z2107⟩,⟨Z2965,(R Z6478 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z513 12),Z4386,(R (R Z7416 u16 16) u80 80),(R u12 Z513 12)⟩,⟨(R u29 Z1477 29),(R (R Z5322 u84 84) u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u120 Z3305 120),Z6690,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z4595,Z7496,(R (R Z931 u84 84) u86 86)⟩,⟨Z1659,(R Z5441 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2505 49),Z6158,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3546,Z6837,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R (R Z7080 u16 16) u80 80),Z141⟩,⟨(R Z1195 u88 88),Z4833,Z7700,(R Z1195 u88 88)⟩,⟨(R u109 Z1905 109),Z5608,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),Z6374,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4227,(R Z7286 u64 64),(R Z352 u103 103)⟩,⟨Z1370,Z5238,Z1370,Z1370⟩,⟨Z2162,(R Z5761 u103 103),Z2162,Z2162⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6520,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4445 u107 107),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u12 Z569 12)⟩,⟨(R u93 Z1498 93),(R Z5347 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6050,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R (R Z6749 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z984 u84 84),(R Z4631 u103 103),Z7519,(R Z984 u84 84)⟩,⟨Z1749,(R Z5466 u86 86),Z1749,Z1749⟩,⟨(R u113 Z2521 113),Z6194,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3595,(R Z6880 u64 64),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36392 ok36392)
