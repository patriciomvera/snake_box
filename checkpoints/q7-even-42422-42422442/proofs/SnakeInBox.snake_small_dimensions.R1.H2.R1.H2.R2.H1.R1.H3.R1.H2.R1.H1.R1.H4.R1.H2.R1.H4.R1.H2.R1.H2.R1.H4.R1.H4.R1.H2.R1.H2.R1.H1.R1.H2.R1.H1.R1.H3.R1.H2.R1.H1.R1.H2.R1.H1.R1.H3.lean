import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30508 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342701) (lf 7305793459875714990136) (lf 90117)) (node (lf 125906229502117) (lf 783713200205316126) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1130511268005314572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 127552744914956) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778629) (lf 918828892922937388) (lf 10268778629) (lf 10268778629)) (node (lf 8707709974640019669132) (lf 864785691690139692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556239) (lf 12349300792) (lf 61028197556239) (lf 61028197556239)) (node (lf 64328208916533) (lf 1098959680723877908) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 44531361882121) (lf 6346364587667236257808) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 12080037940) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 135250333057072) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162371) (lf 13959299120) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 6420178589958019465240) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 954875276826361932) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 76974940848136) (lf 778271) (lf 778271)) (node (lf 3424567) (lf 9076545771971115532324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3441021) (lf 891820484265033796) (lf 1597587)) (node (lf 1035923583015338118) (lf 918821190502891550) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077637) (lf 747682759824424974) (lf 15638077637) (lf 15638077637)) (node (lf 9224444023324234301610) (lf 8781478918390379118604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020005381) (lf 117653516083254) (lf 3020005381) (lf 3020005381)) (node (lf 105015105872015) (lf 117659287601196) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 747687708499165220) (lf 14027432081) (lf 14027432081)) (node (lf 974903) (lf 6125057705276382412822) (lf 974903) (lf 974903))) (node (node (lf 114358941237384) (lf 7526983229984559317008) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730988573316399126) (lf 117659824472116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438565912) (lf 891820488761327684) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211529) (lf 135252279214136) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846101) (lf 9297933715856727310360) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091053) (lf 123159530176596) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668572) (lf 107761266884616) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162439) (lf 1107975676206186532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 918841536031588368) (lf 1098992666073038928) (lf 13221601413)) (node (lf 7046733833) (lf 1008893184392675358) (lf 7046733833) (lf 7046733833)) (node (lf 1053954476615417994) (lf 738675560972320788) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930401964) (lf 9530179598) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1171471) (lf 112155421147203) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 1135002771930923054) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135158293) (lf 882796796832153638) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852597337) (lf 936831191771381782) (lf 7852597337) (lf 7852597337))) (node (node (lf 3556974613) (lf 7527055287578597376016) (lf 3556974613) (lf 3556974613)) (node (lf 3825639449) (lf 116553870327862) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 1130533262130511942) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 13959364688) (lf 3162391) (lf 3162391))) (node (node (lf 1269907) (lf 963853888912801816) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 85221278351368) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 7674593206973476683784) (lf 1990891) (lf 1990891)) (node (lf 3277139) (lf 936839987864404006) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208302727) (lf 878296495940796446) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 95669054717996) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 747682760361295894) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 1107963581578280974) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 639043) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412501) (lf 1135002771931119662) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 101165472088112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224653533) (lf 130852890460196) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 954862087049461892) (lf 7527136352371890192400) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 112163071557696) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 138005084799064) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 135255500439656) (lf 3490079) (lf 3490079))) (node (node (lf 999886538786652302) (lf 7896161310237346398232) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 680003) (lf 1098963530357309448) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 9003083039456151584776) (lf 15906676933) (lf 15906676933)) (node (lf 3490139) (lf 1098986069003108400) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 9002902921859335503928) (lf 1106053)) (node (lf 1026919682161262724) (lf 7822203200455068467230) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736546106338197510) (lf 137998105247756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 135249326424076) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 11543085091) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 105564659515436) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 16845946950) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664461493) (lf 90170020102166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10035389073414974177288) (lf 7084234350616960499728) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857884217955877012) (lf 9298023803242437673012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 1130511270958104632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227907) (lf 15972810800) (lf 3227907) (lf 3227907))) (node (node (lf 963853893275631750) (lf 7822131139562495524888) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389140541) (lf 123158993305676) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 6051171642093026263048) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 1098968476816900132) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1062957271447437380) (lf 1409359877)) (node (lf 7046750245) (lf 10603642910) (lf 7046750245) (lf 7046750245)) (node (lf 127557309087940) (lf 882790748645785614) (lf 127557309087940) (lf 127557309087940)) (node (lf 68726792233005) (lf 1153035863212032012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 138546787147830) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 138550008840236) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 891802896575283236) (lf 1728595) (lf 1728595)) (node (lf 135805928259798) (lf 9002749780780306956310) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3422740499) (lf 9297870661063897497616) (lf 3422740499) (lf 3422740499)) (node (lf 31339772813337) (lf 105558351282230) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 138001863344196) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 127556503011396) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028832560988168) (lf 8264925054926368129048) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592287) (lf 138552827412566) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 127552476479496) (lf 843877) (lf 843877)) (node (lf 3342663) (lf 828753594659766310) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 9664225296) (lf 1099005860212703320) (lf 1105927)) (node (lf 7046897673) (lf 9298113863140357341214) (lf 7046897673) (lf 7046897673)) (node (lf 59928820162629) (lf 137998641790996) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927759) (lf 134149948997646) (lf 7449927759) (lf 7449927759))) (node (node (lf 43432789794827) (lf 963882483530252364) (lf 43432789794827) (lf 43432789794827)) (node (lf 3691421747) (lf 7896071250339426730030) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 936839992360697894) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693418338862694456) (lf 1107967979624792086) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 83418980840614172431630340) (lf 9297942718657935556624) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288703129) (lf 963886874261880886) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 1130537660177088582) (lf 1663131) (lf 1663131)) (node (lf 3408153) (lf 134154378182736) (lf 3408153) (lf 3408153))) (node (node (lf 156136825651220) (lf 7527136356769936703512) (lf 156136825651220) (lf 156136825651220)) (node (lf 1441187619047702576) (lf 882790748243132424) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 936823494652854280) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391829) (lf 9003056034351061729318) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 918841536971112478) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 810742496161595436) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 1130512368188047382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056519836713138) (lf 91269397528596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783705509597364358) (lf 963886881576763476) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 9298113871936450363438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 108862053597232) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652382) (lf 11140464678) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 30238650343447) (lf 7822338300747308433424) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056381) (lf 1008911876090347584) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 1071984265065775208) (lf 16980353237) (lf 16980353237)) (node (lf 3391789) (lf 135255903092846) (lf 3391789) (lf 3391789))) (node (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 140747891343368) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 6051171644292049518604) (lf 15369543845) (lf 15369543845)) (node (lf 3408225) (lf 1044949469739221040) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1044936275599753272) (lf 1597573)) (node (lf 6912663591) (lf 7084360459103108497438) (lf 6912663591) (lf 6912663591)) (node (lf 15503777927) (lf 1130533258238197772) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 864786790463569966) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 7896125292435443646508) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523155985) (lf 2056280) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135041812513980596) (lf 108861718052886) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 79724190736521) (lf 7895891089861657165840) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 112162266251316) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 138001058037816) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 107764488110136) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 6420241640352802766872) (lf 13745439023113) (lf 13745439023113)) (node (lf 499757) (lf 1135023662652096590) (lf 499757) (lf 499757)) (node (lf 1585320401457348696) (lf 666607514862911496) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 7305793448880598712356) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 1044943972181147718) (lf 4630683653)) (node (lf 3825524745) (lf 7822284265248361283614) (lf 3825524745) (lf 3825524745)) (node (lf 127557309087880) (lf 936833944174329870) (lf 127557309087880) (lf 127557309087880)) (node (lf 130307900154029) (lf 675618015336906766) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787525) (lf 105558351306816) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719405) (lf 8264952088618760306734) (lf 3288719405) (lf 3288719405)) (node (lf 16309199059) (lf 1062939682415673380) (lf 16309199059) (lf 16309199059)) (node (lf 16577773782) (lf 1107967979624464406) (lf 16577773782) (lf 16577773782))) (node (node (lf 14161207443) (lf 7527046280379342618640) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 12885426230) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1071964473856475204) (lf 1810643) (lf 1810643)) (node (lf 3375377) (lf 135253084520516) (lf 3375377) (lf 3375377))) (node (node (lf 101715094462601) (lf 7084360455804573614104) (lf 101715094462601) (lf 101715094462601)) (node (lf 516151) (lf 698136016694919176) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 135249057988616) (lf 1925349) (lf 1925349)) (node (lf 3457357) (lf 1098969576328527910) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 864774695835664408) (lf 140753863868504) (lf 4764803079)) (node (lf 7181017131) (lf 138549069316126) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114947140) (lf 137998642118676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040935654) (lf 738668407435853838) (lf 16040935654) (lf 16040935654))) (node (node (lf 81604190059559036492267526) (lf 13690830915) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 92487031301390908245950482) (lf 918829986730311726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726246480931749908) (lf 1130531060959739942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056435) (lf 11006246948) (lf 2056435) (lf 2056435))) (node (node (lf 99516071190661) (lf 810727102998806544) (lf 99516071190661) (lf 99516071190661)) (node (lf 12886417560) (lf 1135024762163740726) (lf 12886417560) (lf 12886417560)) (node (lf 8389402717) (lf 1044949473161969744) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 15838576728) (lf 3440925) (lf 3440925))) (node (node (lf 1288063580368977934) (lf 105563317338136) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 141300197728441) (lf 936833943771676680) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 140746615554056) (lf 7315693637) (lf 7315693637)) (node (lf 3408215) (lf 882806686598234160) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 963857187447791646) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 9297969755648862617644) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1098963531296833558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415253) (lf 114359142055956) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1187857) (lf 1008923977362178134) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 9298167915131978907694) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 16845045808) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720439936224313406) (lf 11140792358) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 47832447049751) (lf 963849490866487312) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 8265096213702441074752) (lf 2056383) (lf 2056383)) (node (lf 6510338127) (lf 140754334580840) (lf 6510338127) (lf 6510338127)) (node (lf 3326257) (lf 747687701318516772) (lf 3326257) (lf 3326257))) (node (node (lf 1351843) (lf 7084324430306089467934) (lf 1351843) (lf 1351843)) (node (lf 11953940561512599404548) (lf 16845471756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 90169349013516) (lf 7449927751) (lf 7449927751)) (node (lf 3539297) (lf 17180590128) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 9076843020541638803512) (lf 1597575)) (node (lf 127005338427527) (lf 8264952079822667284510) (lf 127005338427527) (lf 127005338427527)) (node (lf 13356277897) (lf 1130538755796418572) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 828739301008605196) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 963877534721294388) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1008900880974069804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513254010252525584) (lf 16846258284) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1135041811574325428) (lf 129752439291926) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 79724123619464) (lf 6420178585559972954128) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 7896161325630509187124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 1130534360702631992) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 127555697705016) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 7822194189957278826520) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 1135030259721961550) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 90169080578056) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178821) (lf 8560181053094384680996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 878288798419763216) (lf 9076897071433748742214) (lf 11074084997)) (node (lf 3288637449) (lf 918821190637289502) (lf 3288637449) (lf 3288637449)) (node (lf 7181295691) (lf 1130534357884059662) (lf 7181295691) (lf 7181295691)) (node (lf 139104127393965) (lf 9529851918) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918813498284261508) (lf 12885450816) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719377) (lf 954858784151748654) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 91269867372582) (lf 1744981) (lf 1744981)) (node (lf 7986913337) (lf 9076680872263355498518) (lf 7986913337) (lf 7986913337))) (node (node (lf 1677893651) (lf 9297933711458680799248) (lf 1677893651) (lf 1677893651)) (node (lf 35737953542169) (lf 963882476215304246) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 1130517868967493702) (lf 1827027) (lf 1827027)) (node (lf 3522833) (lf 127556637229126) (lf 3522833) (lf 3522833))) (node (node (lf 101165338640532) (lf 9297969744653746339864) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575599) (lf 16845438984) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 8781388844198808289288) (lf 1925351) (lf 1925351)) (node (lf 3457359) (lf 7305793449980110340134) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764917767) (lf 954852741401444376) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 7527055302971760164908) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323595) (lf 1130537656821645332) (lf 130306155323595) (lf 130306155323595)) (node (lf 1990771) (lf 9076626824669780443150) (lf 1990771) (lf 1990771))) (node (node (lf 96216999387275) (lf 117653516173379) (lf 96216999387275) (lf 96216999387275)) (node (lf 1089970077883973778) (lf 954858784151945262) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1098999269653364932) (lf 1130534359494672422) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1711436585662906428) (lf 114360215797796) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 810731505810817156) (lf 864770297587744784) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516147) (lf 918839882334961728) (lf 516147) (lf 516147)) (node (lf 761941) (lf 127553751547992) (lf 761941) (lf 761941)) (node (lf 3359007) (lf 2097240) (lf 3359007) (lf 3359007))) (node (node (lf 10551960982613777367054) (lf 954846689524039704) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441906360) (lf 1130531058946473992) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443580645) (lf 1153035862943596552) (lf 16443580645) (lf 16443580645)) (node (lf 3359067) (lf 1071957873766367280) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9731907719) (lf 1134993975838007326) (lf 9731907719) (lf 9731907719)) (node (lf 846771849111306380) (lf 1008900880973873196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523106831) (lf 11141341222) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566517) (lf 135249863294996) (lf 8389566517) (lf 8389566517))) (node (node (lf 26939175854089) (lf 15033172035) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 98961281433652) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 138004547862576) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304157438144) (lf 135251071254566) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 87421443301511) (lf 9298113855443775946768) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 9298122889031309770816) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 1099009161364930670) (lf 778327) (lf 778327)) (node (lf 3424565) (lf 747687704002871332) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 7895981169550786134046) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 85221546786828) (lf 15369609413) (lf 15369609413)) (node (lf 16577798375) (lf 107761535320076) (lf 16577798375) (lf 16577798375)) (node (lf 3342691) (lf 1099009158747635760) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90119) (lf 3162479) (lf 8781532985775163473976) (lf 90119)) (node (lf 810742502000967812) (lf 7084333437505344225310) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 891797947766325260) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 129751768203276) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268844169) (lf 918841537910636588) (lf 10268844169) (lf 10268844169)) (node (lf 1062952877763625100) (lf 7822284272944942678060) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 13154607172) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 7305739396888977145876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398541) (lf 6420151563962208682000) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424759972) (lf 864790089736650804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 138005219033136) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 720944) (lf 3187075) (lf 3187075))) (node (node (lf 711652314142883974) (lf 711652307632373784) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575925) (lf 13690847308) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 630578717843881992) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 828752495148138532) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 9076689904751377694788) (lf 7158066364012550996100)) (node (lf 3288653861) (lf 954849988058726430) (lf 3288653861) (lf 3288653861)) (node (lf 14027366537) (lf 1130494775464869902) (lf 14027366537) (lf 14027366537)) (node (lf 1941613) (lf 9076626823570268815372) (lf 1941613) (lf 1941613))) (node (node (lf 5167489029) (lf 117660831105078) (lf 5167489029) (lf 5167489029)) (node (lf 131403384938639) (lf 9298122878036193493036) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556881) (lf 90170355744804) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 7231862349700968775702) (lf 7986667575) (lf 7986667575))) (node (node (lf 114358941221000) (lf 711647911196475408) (lf 114358941221000) (lf 114358941221000)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 17181376568) (lf 3227913) (lf 3227913))) (node (node (lf 48932092846089) (lf 7084333434206809341976) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 108860778528776) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211591) (lf 9003056033251550101540) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 79170072240144) (lf 1107999865461997648) (lf 11074183301)) (node (lf 3825606665) (lf 10603839518) (lf 3825606665) (lf 3825606665)) (node (lf 1679437) (lf 747682760227078164) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 127552879132686) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 25840603766799) (lf 112163272900684) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477585) (lf 7527136368864564609070) (lf 4362477585) (lf 4362477585)) (node (lf 64327403610181) (lf 1130511269750145062) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852597305) (lf 9076734915458884042774) (lf 7852597305) (lf 7852597305))) (node (node (lf 5704458261) (lf 783705505234534416) (lf 5704458261) (lf 5704458261)) (node (lf 532537) (lf 117653516173366) (lf 532537) (lf 532537)) (node (lf 2056403) (lf 1071965573368102982) (lf 2056403) (lf 2056403)) (node (lf 3211543) (lf 127557308317776) (lf 3211543) (lf 3211543))) (node (node (lf 1269899) (lf 1008889885857595416) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 137997836484616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 747672310840082440) (lf 1925315) (lf 1925315)) (node (lf 3293523) (lf 8560226090190170095654) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355786375) (lf 878297595452440606) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 810742494550982700) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 85222217875478) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 82473304375316) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 1597518) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 7896161322331974303790) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 138001057775664) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513900345000124) (lf 134151425392676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 954862087250813060) (lf 864770298527350800) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548467) (lf 9298077853035035983936) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 138005219033176) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 130857722298476) (lf 3309861) (lf 3309861))) (node (node (lf 999903581552459926) (lf 116558433779736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 1130537656016338952) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 9076870015751124008968) (lf 15906676901) (lf 15906676901)) (node (lf 3539291) (lf 108857557303344) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 936849883469054008) (lf 1138821)) (node (lf 1368103) (lf 8264925058224903012382) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 1044920335097200652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 17181016076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033287691) (lf 13087637548) (lf 5033287691) (lf 5033287691)) (node (lf 61026184060967) (lf 9298023798844391161900) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 13959913552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664330421) (lf 10066722838) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10035389090457605750796) (lf 7526956208386795044880) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002857885867424645268) (lf 918833285265195060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 891813891691561016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 16375513136) (lf 3260675) (lf 3260675))) (node (node (lf 963857191877664902) (lf 8264852997332330070040) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094074925) (lf 138552156323916) (lf 4094074925) (lf 4094074925)) (node (lf 53332555800657) (lf 6124958618387998687240) (lf 53332555800657) (lf 53332555800657)) (node (lf 3350935) (lf 140748494602276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 1107993268392230980) (lf 4630585349)) (node (lf 3825606695) (lf 1134993975837900830) (lf 3825606695) (lf 3825606695)) (node (lf 114362498449544) (lf 1130511268139532302) (lf 114362498449544) (lf 114362498449544)) (node (lf 13429720636300764741676) (lf 1062926485121859596) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112709673787531) (lf 138551552344118) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 810743594062610478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 1130512369127571492) (lf 5839167571) (lf 5839167571)) (node (lf 16577872102) (lf 9076536757075279380502) (lf 16577872102) (lf 16577872102))) (node (node (lf 10134659219) (lf 6641602564839673528336) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 954868679756480566) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 1044942876092203076) (lf 680011) (lf 680011)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453))) (node (node (lf 10330573028832560971784) (lf 95667712540696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 532543) (lf 138553498501216) (lf 532543) (lf 532543)) (node (lf 876645) (lf 129751499767816) (lf 876645) (lf 876645)) (node (lf 3293515) (lf 936839987327270950) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1006706695) (lf 13087408144) (lf 1108013059601662040) (lf 1006706695)) (node (lf 1400875) (lf 117658348077086) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 891797948303196180) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 135249460641806) (lf 7449927727) (lf 7449927727))) (node (node (lf 25840603750407) (lf 1008918477656555596) (lf 25840603750407) (lf 25840603750407)) (node (lf 7717953587) (lf 8265006131814288850990) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632900) (lf 91269867700262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693418338057388088) (lf 9076843001849941131286) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 99516071190675) (lf 810727101388193808) (lf 99516071190675) (lf 99516071190675)) (node (lf 12886417588) (lf 14227767350) (lf 12886417588) (lf 12886417588)) (node (lf 9224371956932425629850) (lf 1130538759688732742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424537) (lf 135253889826896) (lf 3424537) (lf 3424537))) (node (node (lf 156136825651212) (lf 864774696573861912) (lf 156136825651212) (lf 156136825651212)) (node (lf 1441187619047669808) (lf 1130511267736879112) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 74772696662024) (lf 7315726437) (lf 7315726437)) (node (lf 3424597) (lf 9003083055948826001446) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 86866653634590) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 7822230229749414133804) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 1044920335768289302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 9932505108) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908618) (lf 14227767331) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740197) (lf 117659421818926) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 138001997414448) (lf 65426915254295) (lf 65426915254295)) (node (lf 210014640652350) (lf 101166210285606) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 47830836387863) (lf 112159850332176) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564851) (lf 12885540928) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1130534363923857512) (lf 16980353229) (lf 16980353229)) (node (lf 3457325) (lf 17181818990) (lf 3457325) (lf 3457325))) (node (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 698136016963354636) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 639588116121894924) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 127550328864816) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1098979471933505592) (lf 1138823)) (node (lf 30239724199943) (lf 7527082316872943042590) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575395639430) (lf 1071941932861472780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 8560027917512914272268) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 11677319203) (lf 13624270987) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 112161729380396) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750412305) (lf 15570526312) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135041812513849524) (lf 114359276273686) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114908697059469) (lf 83572547584016) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 954862082686828596) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288983) (lf 1044936279022436408) (lf 6510288983) (lf 6510288983)) (node (lf 3416479) (lf 108863999754296) (lf 3416479) (lf 3416479))) (node (node (lf 31337759301653) (lf 6641602569237720039448) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 1008923970718318670) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 82472499068936) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506497) (lf 8560172045895129923620) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 1098987168514900038) (lf 4630814725)) (node (lf 7046897703) (lf 8265006123018195828766) (lf 7046897703) (lf 7046897703)) (node (lf 127557309071496) (lf 1044920335231418382) (lf 127557309071496) (lf 127557309071496)) (node (lf 139104127590605) (lf 9076473702282449567758) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552868493) (lf 963875879145439267) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 98967723868206) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1071946881670430756) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259798) (lf 7674674279463350894614) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14161436819) (lf 774698305979777040) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 1135012667535654966) (lf 3825655833) (lf 3825655833)) (node (lf 1810635) (lf 1130534361507938372) (lf 1810635) (lf 1810635)) (node (lf 3408145) (lf 17181474884) (lf 3408145) (lf 3408145))) (node (node (lf 101715094446217) (lf 7527082313574408159256) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 698139315229851656) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 17180983304) (lf 1990885) (lf 1990885)) (node (lf 3539277) (lf 140748628820006) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1543626759) (lf 918841536568459288) (lf 9076897090125446414440) (lf 1543626759)) (node (lf 11745468587) (lf 6641611587432091074604) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 1044920335634071572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 747675606690611214) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81605370723237347941498886) (lf 13691805772) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 7822338317239982850094) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1062940781927301158) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056427) (lf 101166076067876) (lf 2056427) (lf 2056427))) (node (node (lf 117108257235077) (lf 7822230214356251344912) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 15033172022) (lf 516157) (lf 516157)) (node (lf 794717) (lf 1130531063778312272) (lf 794717) (lf 794717)) (node (lf 3473693) (lf 15972810840) (lf 3473693) (lf 3473693))) (node (node (lf 1288081172555022350) (lf 918817892102406168) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115624304824) (lf 85221278679048) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 7674674271766769500168) (lf 7852564549) (lf 7852564549)) (node (lf 3424599) (lf 936849882931986480) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1677860873) (lf 10603487262) (lf 1677860873) (lf 1677860873)) (node (lf 130303739125925) (lf 864785690750533676) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 1130537656955863062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 64329148440629) (lf 9932832788) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9346855575561) (lf 14362001475) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 138550143057966) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 127553751547952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224555201) (lf 127554489745446) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 84023517546404981246148614) (lf 9664315408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466539) (lf 116561118134336) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 1071986464089030764) (lf 794719) (lf 794719)) (node (lf 3195187) (lf 6789149506826970382372) (lf 3195187) (lf 3195187))) (node (node (lf 1368227) (lf 7527046288075924013086) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 738675560435449868) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 91268860657676) (lf 7986798663) (lf 7986798663)) (node (lf 3162467) (lf 1099005860212703280) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 8781713129760258621496) (lf 1204363)) (node (lf 95668720124038) (lf 98966650126366) (lf 95668720124038) (lf 95668720124038)) (node (lf 15638077639) (lf 698140415144149006) (lf 15638077639) (lf 15638077639)) (node (lf 15906726059) (lf 76971719917580) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020005387) (lf 12080021539) (lf 3020005387) (lf 3020005387)) (node (lf 91277957943850287122137102) (lf 11543363628) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513262256791076880) (lf 15973179502) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023543) (lf 130851950936086) (lf 2023543) (lf 2023543))) (node (node (lf 936828446616682632) (lf 6641539514444890226704) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 1130537659237564472) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 129754720993336) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846103) (lf 7895981166252251250712) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980123837) (lf 16912449614) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474257) (lf 91268592222216) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195205) (lf 9076689887159191650340) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 878297594512916496) (lf 1044949469739286608) (lf 13221568645)) (node (lf 7046832165) (lf 8265060166213724373022) (lf 7046832165) (lf 7046832165)) (node (lf 99740291179273090748661770) (lf 698140415546802196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413930598604) (lf 101164599672846) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828891648401546) (lf 13087801408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416622097) (lf 963865983540707374) (lf 35737416622097) (lf 35737416622097)) (node (lf 48933972369477) (lf 137999849750566) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986815065) (lf 7674737329858134196246) (lf 7986815065) (lf 7986815065))) (node (node (lf 3556941843) (lf 6641611572038928285712) (lf 3556941843) (lf 3556941843)) (node (lf 4362543157) (lf 1008918473160097846) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 138001997561926) (lf 1827019) (lf 1827019)) (node (lf 3178773) (lf 129755660517446) (lf 3178773) (lf 3178773))) (node (node (lf 101165338640520) (lf 864774695634255896) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575583) (lf 738675560167014408) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887)) (node (lf 3178833) (lf 8560172046994641551398) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 954870333587488792) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 783720898397323308) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 10403102742) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986913395) (lf 891790797451083790) (lf 7986913395) (lf 7986913395))) (node (node (lf 87420906365063) (lf 117660831105102) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 963865983540903982) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 1130537658029604902) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1711436585126035516) (lf 11006574628) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 954846693886673028) (lf 954842291477331984) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516139) (lf 7822338327135587500096) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 138004279394392) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 129757942218856) (lf 3408159) (lf 3408159))) (node (node (lf 105014031999119) (lf 963853888912998424) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 1130533257969762312) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 140746615881736) (lf 15638241477) (lf 15638241477)) (node (lf 3391835) (lf 1107986671322202160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10268778631) (lf 783720904101576748) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877763674276) (lf 11543167020) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61029271347279) (lf 16845684774) (lf 61029271347279) (lf 61029271347279)) (node (lf 7852564533) (lf 9002758786880050085908) (lf 7852564533) (lf 7852564533))) (node (node (lf 44531361898505) (lf 15033983072) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 954862082686631988) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 130852286480432) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304157438144) (lf 12348489776) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118208171548823) (lf 117657408552976) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056363) (lf 123158187999296) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1130537662861443182) (lf 6376054815) (lf 6376054815)) (node (lf 3522869) (lf 8560036937906308562980) (lf 3522869) (lf 3522869))) (node (node (lf 3557138469) (lf 8264916051025648255006) (lf 3557138469) (lf 3557138469)) (node (lf 13758931077) (lf 137998104920076) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 108861046964236) (lf 15638257863) (lf 15638257863)) (node (lf 3178861) (lf 1108016358136594480) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155659) (lf 3244399) (lf 891813887195267128) (lf 155659)) (node (lf 1026919682631049378) (lf 7527055295275178770462) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736550504854511682) (lf 936833944040112140) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 130851279847436) (lf 16577781959) (lf 16577781959))) (node (node (lf 684626317392527492) (lf 107213927071788) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 7896071249239915102252) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 16845930564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576181) (lf 936830092259754004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44533509398537) (lf 6641512492847125954576) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759956) (lf 7896071253637961613364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 17181138992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 15570108464) (lf 3195139) (lf 3195139))) (node (node (lf 7895918115861830975622) (lf 7526983234382605828120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575917) (lf 116561923440716) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 1152998479547695112) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 90165859450916) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3539325) (lf 936856480538820676) (lf 1089541)) (node (lf 3825524773) (lf 963857187447685150) (lf 3825524773) (lf 3825524773)) (node (lf 15637979273) (lf 85221681004558) (lf 15637979273) (lf 15637979273)) (node (lf 68726792478765) (lf 882782498684698636) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5167751181) (lf 123158389325878) (lf 5167751181) (lf 5167751181)) (node (lf 131404458745999) (lf 123156845821996) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206673) (lf 828752501791981604) (lf 15101206673) (lf 15101206673)) (node (lf 7986798679) (lf 7305649325995941199894) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 7822131135164449013776) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 936856485035114564) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 114362363281476) (lf 3326217) (lf 3326217))) (node (node (lf 10330428896601853558792) (lf 7527055291976643887128) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592311) (lf 123159664394326) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668560) (lf 114358336749576) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227975) (lf 1153049058962374692) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 954842291477438480) (lf 140751447720016) (lf 13221666949)) (node (lf 7046897713) (lf 1134993975838097438) (lf 7046897713) (lf 7046897713)) (node (lf 44535388921925) (lf 1130494775867523092) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 129751902421006) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 954875284275494988) (lf 43432789811215) (lf 43432789811215)) (node (lf 11215908654132681342992) (lf 864786791201767470) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 891803996086911014) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852466233) (lf 1044917583902081046) (lf 7852466233) (lf 7852466233))) (node (node (lf 3556941829) (lf 7822203192758487072784) (lf 3556941829) (lf 3556941829)) (node (lf 4362543129) (lf 639030) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 1130534361642156102) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 129756331606096) (lf 3277079) (lf 3277079))) (node (node (lf 156134677839884) (lf 10200989720) (lf 156134677839884) (lf 156134677839884)) (node (lf 11806208975238779568176) (lf 828747552714588168) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 8781397851398063046664) (lf 1925283) (lf 1925283)) (node (lf 3342675) (lf 1044926379995103270) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10134610055) (lf 86865915330590) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 7084360466799689891884) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 882790749182656534) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 6051207677487115059220) (lf 16577880243) (lf 16577880243))) (node (node (lf 6420178585566483398790) (lf 138546787237955) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 8265096203806836424750) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 107762541953072) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 135250937036836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 954868679756595264) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 17181925464) (lf 16980386013) (lf 16980386013)) (node (lf 3326247) (lf 135255768875116) (lf 3326247) (lf 3326247))) (node (node (lf 999903581552459918) (lf 9298113859841822457880) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 1107970729612066824) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1153056753664835592) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 140750776483888) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8560226100085774745656) (lf 1204357)) (node (lf 3691372583) (lf 95668115193886) (lf 3691372583) (lf 3691372583)) (node (lf 15503909063) (lf 1130531059214909452) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 6125057699778824273932) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 95662008352814) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 918828887218683948) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 16846028880) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 101165136543766) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10035389090457605750792) (lf 684626313432203280) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339772796951) (lf 7822338320538517733428) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 1130512370469748792) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 16509747248) (lf 3293443) (lf 3293443))) (node (node (lf 963857191810515078) (lf 86871619387416) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499765) (lf 963886874261880910) (lf 499765) (lf 499765)) (node (lf 12986944728738600517712) (lf 639585917098639368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375425) (lf 7305739405685070168100) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 936857580050448454) (lf 1409392645)) (node (lf 3288653833) (lf 7527136360068471586846) (lf 3288653833) (lf 3288653833)) (node (lf 1044949476048404616) (lf 891797947900542990) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 139104127639757) (lf 675618012652552206) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 918839882200670272) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664260750) (lf 810743595673223214) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 90170356072484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577872086) (lf 9076545764274534137878) (lf 16577872086) (lf 16577872086))) (node (node (lf 12013707411) (lf 774698304369164304) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 963875879145439286) (lf 4362543159) (lf 4362543159)) (node (lf 1558297154291384394) (lf 1130531062973005892) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3162383) (lf 130855037943876) (lf 3162383) (lf 3162383))) (node (node (lf 84122774184073) (lf 9297942723055982067736) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309039) (lf 698134917183275016) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 130851011411976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375437) (lf 91265371078694) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543577607) (lf 1134986279256612880) (lf 1108016358136594520) (lf 1543577607)) (node (lf 3154485291) (lf 123155906297886) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1130512368053829652) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 17181032462) (lf 7449731119) (lf 7449731119))) (node (node (lf 43432789794823) (lf 1008918479804039244) (lf 43432789794823) (lf 43432789794823)) (node (lf 3691405331) (lf 105564793733166) (lf 3691405331) (lf 3691405331)) (node (lf 102762089264516544363790356) (lf 137999850078246) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693417238545760312) (lf 9076897045045469675542) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 117108257235091) (lf 7084360451406527102992) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532881048) (lf 1008923970718318646) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321749) (lf 140754334302278) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 17181573200) (lf 3375389) (lf 3375389))) (node (node (lf 1279072875734794252) (lf 7822284261949826400280) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1441187618913452080) (lf 891797947497889800) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258181) (lf 1044909887320358920) (lf 7047258181) (lf 7047258181)) (node (lf 3539285) (lf 9076870032243798425638) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355901063) (lf 107212987547678) (lf 13355901063) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 7896017206044386557996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 1071941933532561430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566579) (lf 101165002326036) (lf 8389566579) (lf 8389566579))) (node (node (lf 783713206245908614) (lf 14227767363) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740181) (lf 9298122879135705120814) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 114359611818032) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640521278) (lf 108862791794726) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 47832447000599) (lf 9298077826646756917264) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 1135012667535769664) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130537662458789992) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 135256305746036) (lf 3359023) (lf 3359023))) (node (node (lf 352291) (lf 6420241643651337650206) (lf 352291) (lf 352291)) (node (lf 11953940565911115702338) (lf 698139315498287116) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 7674485122781442850828) (lf 7047274567) (lf 7047274567)) (node (lf 3490145) (lf 134148203937840) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1107986671322464312) (lf 1204359)) (node (lf 56628540203047) (lf 810734799580200990) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027382981) (lf 1130534357749841932) (lf 14027382981) (lf 14027382981)) (node (lf 7449960523) (lf 747674507178983436) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 13087653934) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 954857684640317484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395921) (lf 16846225512) (lf 53331750395921) (lf 53331750395921)) (node (lf 1103514964915290292) (lf 10067050518) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114908697059465) (lf 9297843639466133225488) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258007) (lf 963869282075787316) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348761) (lf 1130531062167699512) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 114361557975096) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 774702702415675416) (lf 48929945346069) (lf 48929945346069)) (node (lf 1024061) (lf 14362001486) (lf 1024061) (lf 1024061)) (node (lf 1585320401457315920) (lf 675614714117668872) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 9002893903664964468772) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 684626312694005776) (lf 9003056051943247773766) (lf 9463472261)) (node (lf 7046750217) (lf 105563719991326) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 1130531059349127182) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 90169483231246) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 963875879145463872) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189365777) (lf 864786790262161454) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309215443) (lf 1098968479434702884) (lf 16309215443) (lf 16309215443)) (node (lf 7986913385) (lf 7305793441184017317910) (lf 7986913385) (lf 7986913385))) (node (node (lf 7748434236364146507923) (lf 7822194185559232315408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 112155421147190) (lf 466999) (lf 466999)) (node (lf 2056413) (lf 1130537660042870852) (lf 2056413) (lf 2056413)) (node (lf 3457297) (lf 114362497499206) (lf 3457297) (lf 3457297))) (node (node (lf 828746454143238280) (lf 7896017195049270280216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516143) (lf 698140414741495816) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 738665108900970504) (lf 1876163) (lf 1876163)) (node (lf 3359055) (lf 7674674288259443916838) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 83568118751256) (lf 1153056760509939822) (lf 4764852231)) (node (lf 11611234443) (lf 783720896786710572) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 1071941933398343700) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040935598) (lf 140747018207246) (lf 16040935598) (lf 16040935598))) (node (node (lf 81605370723245044590043142) (lf 1135019264605519939) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16308936883) (lf 7896125293534955274286) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319253) (lf 1130533259983028262) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072701) (lf 107763145932836) (lf 2072701) (lf 2072701))) (node (node (lf 117110136316053) (lf 98965710602256) (lf 117110136316053) (lf 117110136316053)) (node (lf 499763) (lf 1135030259721961526) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 1130537660848177232) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 16375513176) (lf 3490077) (lf 3490077))) (node (node (lf 1288081174635470870) (lf 112160387203096) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 140750441922748) (lf 137997836812296) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 1153030365385375752) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 101160975794224) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9739988966106397196292) (lf 10603749406) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 94563234922540) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523139655) (lf 11007123492) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389566565) (lf 129752305074196) (lf 8389566565) (lf 8389566565))) (node (node (lf 26939175854093) (lf 1135024766928781398) (lf 26939175854093) (lf 26939175854093)) (node (lf 103916265447589) (lf 864790088797044788) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 138004279394352) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249042656) (lf 129753513033766) (lf 17249042656) (lf 17249042656))) (node (node (lf 87421443301523) (lf 1134986279256702992) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466523) (lf 9298113881832055013440) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1130534364192292972) (lf 6510338079) (lf 6510338079)) (node (lf 3375413) (lf 7231871364596804927524) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 774706002561171486) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 747682759690207244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 9395634188) (lf 6912794663) (lf 6912794663)) (node (lf 3228003) (lf 1108013059601662000) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 9076870042139403075640) (lf 1335435)) (node (lf 126455515504802) (lf 9297969747952281223198) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027382921) (lf 10403037198) (lf 14027382921) (lf 14027382921)) (node (lf 16040943819) (lf 1044912086343614476) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020038157) (lf 105557411676195) (lf 3020038157) (lf 3020038157)) (node (lf 96218744414351) (lf 7896161321232462676012) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791060496) (lf 16375832692) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 974963) (lf 135249997512726) (lf 974963) (lf 974963))) (node (node (lf 936828446616682632) (lf 711647909585862672) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104703966975552176150) (lf 9298113875234985246772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 1130538758749208632) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 130854232637496) (lf 3383707) (lf 3383707))) (node (node (lf 31337759285257) (lf 8264916047727113371672) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 117661971955796) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 9127198728) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227973) (lf 1044925280483475492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 79169333936144) (lf 1062963868517204048) (lf 10000375941)) (node (lf 3825508361) (lf 112160789856286) (lf 3825508361) (lf 3825508361)) (node (lf 15772262603) (lf 10403086356) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 107761669537806) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828891447050372) (lf 1135012667535679552) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477613) (lf 1008901980485500974) (lf 4362477613) (lf 4362477613)) (node (lf 48933972369429) (lf 828753601303609382) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986815033) (lf 8560181045397803286550) (lf 7986815033) (lf 7986815033))) (node (node (lf 5704425491) (lf 783705503623921680) (lf 5704425491) (lf 5704425491)) (node (lf 3825639449) (lf 13690830902) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 1044943975603830854) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 135253218738246) (lf 3277077) (lf 3277077))) (node (node (lf 101165338624136) (lf 918817891968008216) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819226783) (lf 747682759421771784) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547)) (node (lf 3211601) (lf 8560181054193896308774) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9597689991) (lf 10201096216) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 7895990184446622285868) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 16845553686) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896979) (lf 9076689875064563744782) (lf 7986896979) (lf 7986896979))) (node (node (lf 96216999387271) (lf 123158389325902) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638579221) (lf 1008901980485697582) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364884) (lf 1130538757541249062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088509751603462204) (lf 127554355527716) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 954862087250813074) (lf 9664118800) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 417835) (lf 7896125303430559924288) (lf 417835) (lf 417835)) (node (lf 761933) (lf 138004547862616) (lf 761933) (lf 761933)) (node (lf 3440927) (lf 130857453863016) (lf 3440927) (lf 3440927))) (node (node (lf 122606218043535) (lf 10201186328) (lf 122606218043535) (lf 122606218043535)) (node (lf 581699) (lf 1071941932593037320) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 9003056017858387312648) (lf 15638241445) (lf 15638241445)) (node (lf 3440987) (lf 936856480001851440) (lf 3440987) (lf 3440987)))) (node (node (node (lf 84122371432581) (lf 878297596391964716) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062944631225090188) (lf 1135001672419295276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 1269808) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852433461) (lf 828743699055116308) (lf 7852433461) (lf 7852433461))) (node (node (lf 44533509398543) (lf 16912449603) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025301) (lf 963869282075590708) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 138004682096688) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248813248) (lf 13153894448) (lf 17248813248) (lf 17248813248))) (node (node (lf 118207768879239) (lf 123154966773776) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056347) (lf 9298167925027583557696) (lf 2056347) (lf 2056347)) (node (lf 778319) (lf 1130538762373087342) (lf 778319) (lf 778319)) (node (lf 3359031) (lf 8781397866791225835556) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414894044026257412) (lf 94568603549726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14295801989) (lf 828747552983023628) (lf 14295801989) (lf 14295801989)) (node (lf 15638257831) (lf 114358605185036) (lf 15638257831) (lf 15638257831)) (node (lf 3244397) (lf 140753461166128) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8560181064089500958776) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 783713201815928862) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027664488512300269574) (lf 85221547114508) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 134149814779916) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 963877534184423468) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 8265006130714777223212) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 13288824902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461525) (lf 9003056024455457079316) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035244958226898321416) (lf 684626311821590544) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002839869819446395028) (lf 105565196386356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 882806692436803640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3219847) (lf 15838576688) (lf 3219847) (lf 3219847))) (node (node (lf 963857191877664914) (lf 711652309242986520) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 532541) (lf 117661435084876) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 78074452492296) (lf 14967038111) (lf 14967038111)) (node (lf 3506491) (lf 1044925280483147812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3359103) (lf 9076734940747651481668) (lf 872488965)) (node (lf 2617548809) (lf 1008893184392478750) (lf 2617548809) (lf 2617548809)) (node (lf 15638077577) (lf 137998239137806) (lf 15638077577) (lf 15638077577)) (node (lf 68726792429613) (lf 936825694213242892) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81000834017446539126980612) (lf 1597494) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 9298167914032467279916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159329734800) (lf 882795697320525860) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986667575) (lf 738672808166719510) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 86871082516496) (lf 5570207763) (lf 5570207763)) (node (lf 3825655861) (lf 918839882200645686) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1130517868833275972) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 13154058308) (lf 3195149) (lf 3195149))) (node (node (lf 10330573028832560988180) (lf 783709903281045528) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592303) (lf 9298167937122211463254) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652176) (lf 9127526408) (lf 140752589652176) (lf 140752589652176)) (node (lf 3293511) (lf 9076870031144286797860) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 963849490866397200) (lf 9076870055333542608976) (lf 13221798021)) (node (lf 7046832137) (lf 116558836432926) (lf 7046832137) (lf 7046832137)) (node (lf 59928551710733) (lf 85222083657748) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960527) (lf 130851414065166) (lf 7449960527) (lf 7449960527))) (node (node (lf 43433863553039) (lf 963882476215304259) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 7822284274044454305838) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 1130512369261789222) (lf 64327403610133) (lf 64327403610133)) (node (lf 7047159865) (lf 1098960780235833366) (lf 7047159865) (lf 7047159865))) (node (node (lf 5704687637) (lf 95667175669776) (lf 5704687637) (lf 5704687637)) (node (lf 466969) (lf 138546787237942) (lf 466969) (lf 466969)) (node (lf 2056395) (lf 1098987171132375110) (lf 2056395) (lf 2056395)) (node (lf 3375385) (lf 130855843250256) (lf 3375385) (lf 3375385))) (node (node (lf 156136825323532) (lf 1134990677303017496) (lf 156136825323532) (lf 156136825323532)) (node (lf 1441187619047702584) (lf 1130504670667014152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 9002758780282980319240) (lf 1990851) (lf 1990851)) (node (lf 3375445) (lf 1098969576328855590) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208351879) (lf 864777994370547742) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 7527082324569524437036) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 891797948437413910) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 675621311187435540) (lf 16309182643) (lf 16309182643))) (node (node (lf 711647915559436422) (lf 963886874261880899) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 116559910174766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 138001863180336) (lf 65426915254343) (lf 65426915254343)) (node (lf 9335178535360133824700) (lf 17181212708) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 17044108140563) (lf 918813494055895056) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548443) (lf 963875879145553984) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 1130533264412213352) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 134156391448686) (lf 3375405) (lf 3375405))) (node (node (lf 8191210140077751713934) (lf 117657945423896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 1130538755527983112) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 78074720927756) (lf 16443547813) (lf 16443547813)) (node (lf 3375457) (lf 114355115524144) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 9076734934150581715000) (lf 1335429)) (node (lf 3691307015) (lf 9297942726354516951070) (lf 3691307015) (lf 3691307015)) (node (lf 14430036103) (lf 1062934733606715404) (lf 14430036103) (lf 14430036103)) (node (lf 15638249700) (lf 738667307924226060) (lf 15638249700) (lf 15638249700))) (node (node (lf 13624254603) (lf 864786790262095907) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 7822338316140471222316) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412365) (lf 1269848) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513980628) (lf 107762206408726) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035389090457605734408) (lf 7822104113566684741648) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772698647) (lf 7896125296833490157620) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 1130517868027969592) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 2097200) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 9297870665461944008728) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 14227767374) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 81372987424776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 8560118002699601379364) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 9076734941847163109446) (lf 4630618117)) (node (lf 7046832167) (lf 864777995108745246) (lf 7046832167) (lf 7046832167)) (node (lf 127556637982856) (lf 1130512367651176462) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104127639725) (lf 7305586271203111387150) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743109) (lf 105558351282211) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 7822230230848925761582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 1044925283906158628) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 82469278056470) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12013723795) (lf 7084324422609508073488) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 1008911876090232886) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 1130533261996294212) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 134153572876356) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 810731499434704920) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309023) (lf 1130480481410842632) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581)) (node (lf 3391821) (lf 1044926379994775590) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 83567380447256) (lf 1108019656671527000) (lf 2617319431)) (node (lf 3020251147) (lf 9298167906335885885470) (lf 3020251147) (lf 3020251147)) (node (lf 59928551661581) (lf 936833944576983060) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 6125057700878335901710) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 43433863667727) (lf 13690830883) (lf 43433863667727) (lf 43433863667727)) (node (lf 7717969971) (lf 9298023799943902789678) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 1044926383417786406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072827) (lf 91270471270436) (lf 2072827) (lf 2072827))) (node (node (lf 117110136283283) (lf 7527082309176361648144) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416614552) (lf 14362001462) (lf 12416614552) (lf 12416614552)) (node (lf 6510321741) (lf 138002668650576) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 15570108504) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 8265006119719660945432) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 1130512367248523272) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 1098953083654111240) (lf 7852630117) (lf 7852630117)) (node (lf 3359063) (lf 1153056755678101542) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 954849988058832926) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 98967589650476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 1130534358420930582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679221) (lf 107762072190996) (lf 7852679221) (lf 7852679221))) (node (node (lf 783713206178758790) (lf 14228676692) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 123156980039726) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003799) (lf 10402594864) (lf 65426781003799) (lf 65426781003799)) (node (lf 210014103650366) (lf 114360350015526) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 30238650327059) (lf 954842291477528592) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 7896161332227578953792) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1108013062084804712) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 17181868148) (lf 3457327) (lf 3457327))) (node (node (lf 417827) (lf 6641602572536254922782) (lf 417827) (lf 417827)) (node (lf 11953868503918561476612) (lf 10403020812) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 135247849783344) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 9003056044246666379320) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 7822230222052832739358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637995717) (lf 1130537656284774412) (lf 15637995717) (lf 15637995717)) (node (lf 16040960235) (lf 7674593209172499939340) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 1135002771931029550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 963864884029276204) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396644407632502292496) (lf 15838961772) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9298262528114529304756) (lf 127553416003606) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 114908697043081) (lf 6346391609265000529936) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 12080234548) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 1071957876786708536) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 12348751928) (lf 3482023) (lf 3482023))) (node (node (lf 31337759301641) (lf 7084324427007554584600) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 15033172046) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323098192) (lf 7674521149379438624776) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3547567) (lf 891802892078989348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 711647910458277904) (lf 9076843028238220197958) (lf 10000343173)) (node (lf 3825606693) (lf 9298023791147809767454) (lf 3825606693) (lf 3825606693)) (node (lf 5302231115) (lf 1071941932995690510) (lf 5302231115) (lf 5302231115)) (node (lf 130307497500845) (lf 91268994875406) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 774698310208405636) (lf 12885426211) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477615) (lf 918829986595913774) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 1107975678689460260) (lf 14430134419) (lf 14430134419)) (node (lf 7986913369) (lf 882787996242837526) (lf 7986913369) (lf 7986913369))) (node (node (lf 1220629) (lf 94567664025616) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 954875276826345526) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 1130538759554515012) (lf 1810587) (lf 1810587)) (node (lf 3490065) (lf 13288276038) (lf 3490065) (lf 3490065))) (node (node (lf 84122707067016) (lf 98966247473176) (lf 84122707067016) (lf 84122707067016)) (node (lf 516127) (lf 10402988040) (lf 516127) (lf 516127)) (node (lf 1876131) (lf 738665111585325064) (lf 1876131) (lf 1876131)) (node (lf 3408207) (lf 8560118003799113007142) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617434119) (lf 107212584894488) (lf 1153056760912593012) (lf 2617434119)) (node (lf 15772000427) (lf 7084333445201925619756) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 1130534358286712852) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902830) (lf 7674674275065304383502) (lf 16040902830) (lf 16040902830))) (node (node (lf 87420906365067) (lf 116553870327875) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308920467) (lf 112161863598126) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1071947981182058534) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436585663037532) (lf 108862657576996) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 117110136283269) (lf 9297969740255699828752) (lf 117110136283269) (lf 117110136283269)) (node (lf 499755) (lf 16912449590) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 1130538760359821392) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 16509747288) (lf 3522845) (lf 3522845))) (node (node (lf 1288081174635470862) (lf 9298077831044803428376) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 140750441922744) (lf 1044920334828765192) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 936823495189987336) (lf 15906709733) (lf 15906709733)) (node (lf 3211609) (lf 1044936275599491120) (lf 3211609) (lf 3211609)))) (node (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739076749) (lf 954857684640120876) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806791) (lf 16845668388) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566549) (lf 134150351650836) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361898509) (lf 15033172003) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 918833285130797108) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 129752774836272) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249042624) (lf 130853024677926) (lf 17249042624) (lf 17249042624))) (node (node (lf 118207768879251) (lf 116557896908816) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056371) (lf 117660629778496) (lf 2056371) (lf 2056371)) (node (lf 6376054863) (lf 1130537662727225452) (lf 6376054863) (lf 6376054863)) (node (lf 3391797) (lf 7305658340891777351716) (lf 3391797) (lf 3391797))) (node (node (lf 1466531) (lf 7822194193255813709854) (lf 1466531) (lf 1466531)) (node (lf 14295867589) (lf 1130494775330652172) (lf 14295867589) (lf 14295867589)) (node (lf 16040927463) (lf 101164465455116) (lf 16040927463) (lf 16040927463)) (node (lf 3309923) (lf 140753058463792) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 9076897063737167347768) (lf 1597579)) (node (lf 126455045701766) (lf 864777994169139230) (lf 126455045701766) (lf 126455045701766)) (node (lf 15637995657) (lf 738675560569667598) (lf 15637995657) (lf 15637995657)) (node (lf 15772246187) (lf 8560117989505461846028) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167521805) (lf 5235040310) (lf 5167521805) (lf 5167521805)) (node (lf 131403384971431) (lf 116559775957036) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206733) (lf 16510050422) (lf 15101206733) (lf 15101206733)) (node (lf 974935) (lf 17181098006) (lf 974935) (lf 974935))) (node (node (lf 114358941237388) (lf 7084261372214724771856) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104730989123407757334) (lf 8265105214304626065460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 140754334187576) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 134152767569976) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 94568200896536) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091061) (lf 9298122900026426048596) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 101164197019656) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293509) (lf 1098968476817227812) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 864770297789153296) (lf 1071971067906162768) (lf 11074117765)) (node (lf 7046897701) (lf 954849988058923038) (lf 7046897701) (lf 7046897701)) (node (lf 13758980235) (lf 16845537300) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 114358739402766) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828891648401540) (lf 112161125417036) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288702993) (lf 11677384750) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 1130504672680280102) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986683961) (lf 9002902903167637831702) (lf 7986683961) (lf 7986683961))) (node (node (lf 1677893637) (lf 7084333429808762830864) (lf 1677893637) (lf 1677893637)) (node (lf 466997) (lf 1135019264605519926) (lf 466997) (lf 466997)) (node (lf 1826971) (lf 1130531063107223622) (lf 1826971) (lf 1826971)) (node (lf 3326229) (lf 17181491270) (lf 3326229) (lf 3326229))) (node (node (lf 1302683) (lf 83568118644760) (lf 1302683) (lf 1302683)) (node (lf 105565935485086) (lf 1130494775062216712) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892515) (lf 747672308155727880) (lf 1892515) (lf 1892515)) (node (lf 3244369) (lf 9076689888258703278118) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131661) (lf 8264925065921484406828) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 738675561106538518) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 936826793724870670) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 639011) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412517) (lf 11677581358) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098995421161226388) (lf 140748629696550) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224719085) (lf 129753378816036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7822230218758660702340) (lf 1134986279256506384) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414164371881738282) (lf 8265060184905422045248) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1024093) (lf 138004682096728) (lf 1024093) (lf 1024093)) (node (lf 3473695) (lf 134155988795496) (lf 3473695) (lf 3473695))) (node (node (lf 855771350710796430) (lf 1134990677303214104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 614467) (lf 1130534357481406472) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1153049057083326472) (lf 16443613413) (lf 16443613413)) (node (lf 3473755) (lf 1044942872669356080) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9731907717) (lf 918828887084204067) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763674252) (lf 7527136367765052981292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197556295) (lf 2056240) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 81369766428692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175837705) (lf 16913031292) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 1008905279020384308) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 138005084799024) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 13288128560) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118208171532435) (lf 138548129792016) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 138551351017536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6375989279) (lf 140754334679156) (lf 6375989279) (lf 6375989279)) (node (lf 3408183) (lf 9002758795676143108132) (lf 3408183) (lf 3408183))) (node (node (lf 99517413499013) (lf 6641611579735509680158) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 882790748511567884) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 9395961868) (lf 16577847527) (lf 16577847527)) (node (lf 3309933) (lf 140753998102576) (lf 3309933) (lf 3309933)))))))
set_option maxRecDepth 524288 in
private def p30508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c2e984c307e5141e28385390a1146b62578504a35713141f951a98be613c4205472f901a1cba8d3c00d0012060a3a2c00903090c2e4038744860f0c2c1b18306a34b15cc1db86ed234741c40ea51a18ac2467e2c1859ea1d701bc875519d82f6161c2824b09893e1a4a538ca7116120e4c5324a7187120e0c1c28a708317062c736819f1e2d062e0ce81a31ce5061e0c58015030d466e1d48575227146661a383431361465e8cb8e731e2e064c74a5197a32e39b40cd8e62a32f06840ca8e8c8d3304ac0ac46938ac2167a321c6990b661a4a320c6430b6219023b5c80b0ed5465637b85a4a327023405b51918cbe1a428c7c65f0bca1a428c6c5650ded462e0958184a1af178486b46b1811a0392356c6ad0b761ac28c4c6390de9427e0df909f0a95461e32689aaa30b0ee488245a787c615842b184008b4b169c29785a48f1320cc1af87970f11460e18d882d0f0320543c051818b0a167a8bfc08d017145f60e180b8a2f702340734ff585da05627edcfdb1fe945e60fa8255004545de2fb8650a2eb0ee41e95173802e172280fc5f508130f742045015a03e1b0c3609014a03f407c363904ea2e30f7402d840aa0231ae435b9010a2df07cc30185c8a2db0d9c2a54957a2da255c33b8952a2db19e433e8978904f45743dd47a18f42205c38f47c7904e20a43e3516b802a006c073516999fe1ad4681516784a60a9a8b2c4cb10421f2e40a87ca8cc7172436886630a95458e2fb860ea2c30d1419b8b30a2bf07a43b181fc903b0e9c1e24713903a1c4c3f485909027208436487158e2a204a1f8c3db07e110161ee8404a2bb205c3d0515ba2b6457477982231db9457611d822f1d9d456e7688f0504523ba28acc5370a9211aa8abc1f30c06172400c821e993f327c64786bb192545561ed85cd07e1454e7a58f430d763d028a8c253012203928a7d14f020603d471f514f9bce03f46fe514d8d161b8a8a5c12b02b545260f183bd01d9451e21b854f08a502fe0bd858703cd02ee05d800b017d44e689c8590a28b159c1fb846aa2870ebc0b481d4a2830ecc06781d6a27f1a1c34185c8a27b0e4c31486daa277164c89cc3c9226f1fb43f7879283c706fc0f1513589ea44ce3e9875c8e0f164426381c88dcb15ac37241638d9e1b8c372865f0bbe17220aec15d001a058a1ecc1f10072179c17d820887af0f641b083d68e0b001c3838704882701b420951318b2644be377912da0de1f9a3a5c8150e95104e1f284ff0c0a104a7facfeb1fae1afc7fa4fdb9fb63f5435e8fee9fb71b1c35d8fdaa25707cc10f512981220a7407251278bb2183a892c60521c5448e00d8184a24304ac0c4511f87c607c40238022a23b12bc2a5511b8bc21194200511984a609e2401c817100530de61c8c370a951e7e3f2879ea1c7197c357473f825a0dfa388c7110e7d025e0e180968eb3024c0734697a1c61d62330c2f10bce198434b510ba2161d6288bc6450559421e3f385928f73421c3dc51158c2e1942889c607043d08860f98220a22304bc0c1510f8256060a886c49f0b3d442e41487e6a21305340a98022a20f1704348510584a60ab2881c56709b5440630290ff87ca104a87ec3e50c12104a87dc1f30c12088287cc563093e11aa87bc62304dd43d625784e08e531e7440687288f6b20a43da473d900e1cf23fec80d0ff943ce32f868ea1e32eac31c8aa4a1df158c235477b8fae148238dc71b0ef543b636786e48f3720643cd50eb8c12087a3e7c8290f9d43a63a787e88e2f1c5c3dc4769903e1da2873d07d0fd143963e790e39052206a3eac7ef0fa91f4e38a87d28ec71e7c3f28762a1c315ac23850df873242c23ebc79b10321f5a86ec779102a1d4286dc1bf0386039a86cc679071e1b6286bc6170c79435619183d2a1a717fc32850d1904e20a43ba50cf84a60aa2866c5af0d55432e86586c10d863c5a865cf190d8a3d3a864cf1f1eaa1b1c7af50c78b76170432850c58b5e16c432850c3a0be208a860c1cb0db6026431190b0a17f01cc6ce50bd8dda42ee837881aa17320ac85bd07d214942d61cc83d2a14b0e348525069869241a2859c1f503ee0dfa857d0af078d42c6129827ea15f418c37750ad8d721adc78b50ab8d9e0e8431c86e6a1531adc35a8f4ea14f0194073471d8e3a1df418d50a58abe19e436c50a3a11a0f1a850c78f0e9f207c3a74737a11a0f1238cc7190e6d427e09881e28eef207c3bb509d87ce0fa42a5509b85920ba284cc50f0956133a84bc4ab09e942561759090a127072436c81370cd61372848c253073a0dfa847c55f0391423683e878ea1171c743e784f4a113157c36c465782aa06f232ac6ed20c60f2a076c6550b72195a075c0eb002603b23f9c833078a1e5638d87948e071c0c3f985aca10f202c417476f90161dba842c5810ddd420e1dc86f68edb20a43b650818256008a0f2c1bf03c941fe25784dca0fb207c40e507b80ba039a83cc1d720ef1e3483ac8290eb141ce0eb907190621d863f78760a0df20a4413506d813209fa835c827105e1c7438b881b0f721b6c2938486a0d30e5c1e95067873a09ea832c3c920c7209c414878ca0c30e9c1c382b3079202743c981cb20bf1c643aa43cd8ae2164a1e5c3cd06a60f2a82ec553070e072282dc575075207522cbc43d08d116562cb85230b29416631083790a95) (ReplayFast.packedGroup 6 0x17748b1522780120822912c5d922c5488e035912aa443010c2f382ff0411487e4ee848f13d148762f480470801486e230917ea4331ec43e152178bba485617c8208a42717541f84621887a18823d0c5f100a2009c23b810108121e8403a52118bce0822907c52f0a0948361ce90b0a417055483f520182ee04d28f6c061237147a62ee8206a3b7158426d91d78a72167a3b1c76307e544962f482089feb0acc4804f8d87320f4c7c0c36d04fd3dee2f482069eeb0494043802d1ee93dde02f81b101093dd61ee91ed1d453b5601c820288e70c8c0dc446d88da14cc2394eab80360622753c031240116ae09585ab23151fd615187f49d4b3a9c2748eaa9d4701648f445a9805e112c2d44e658b221e143f445a989321ef43dd879b22ba16a271ac05523b60a348eb49718c0e088218bc25b0b91000600091f51dca0c5c2fe8edb0d6e25c218bc3171db525c68938ee289af135c20047658b7218ea284cf8d1d490c5e76e86bb23ea3b9210bc3bb07a9035628f851313cd000671a8ecf1db23fd475189711cca10947688ed51db6015490587a90eca17d4144821708f21e9439780d501a600043d1879b0a123a2418b92109ccb3b441178edc81ab399406a4f739956202a394c5d1010e00bc13480a70e520fc2751d15b083e3b5a750d0c522c539960e7818692e3020c76c8ff51cca3a8c20f8f791eee11e44b884e909ce3a847c081b11ee61b148718f7e9d47399476c8ff501063dec751847900aa17b420487a50f7e483476d4ea39cca3ddc7bc8419224a3dd2732ced91fea020c75181b10366483c20f8ed71db63b6490587a30f3611e4732520fa41e3b6a751ced104563b4a732c97109d23a9c73285f91d46183a908cee521c63b8a892c3eb08523b7436086bb1dca4494771520f9dba1aec3568ee4a41b3b6424d851312e1480626283eea353175c30751558bc210028a6c2fd09b1451e30090fea197158426d49118a3e144c48850c98ac611a282cc14f0269202e017880aa023174c1f947098e12034a7fac0fd1da13aa61dd81de9d47176c2ec8ea31d5200c42844eab89e23e82753cea709ce3aaa7c7c2451da13e0e4a8833b12c51fde3fb8f8f1ee608bc7c147098e5e1c227cdc4db0a8211aa7ccc53b0b3d3e3627484eb1f3532ae3df879c905316140f04705810e1c1240fcf991f2e1b1c7c64819887e025a40bcca91956152a2d4c3f10b52102240ac5ed08112036413849a85bb097c16e835e9017112c8aa48078b0a07923fcc5f722291fde3fb8f8704563dea3fbc233048a3dc23fac60304411cf639e80068e0f154c38347ef8c0e1aaa3f6c06b24011f9636990588fc7432c86447e187ba46a23efc12d1fe91f7635a90108f2f1b3c8a641fd891e451a0f4c1e903f90fb61ed83ec87df0f6c1f743f587b60fd210bc1eb042d102e1ee840a880f0f7420347578f2e1d5a39cc7970e711eae3f787aa8f171fbc3f6470f8f161c3a3b8c78b0ee11c963c587248ee71f943b9443b8fca10ea386c7e50e191e9e3f287a68e571f9439547b190161ec239ac80b0e691de640a87788f0b207c3c2435f903e0d7a3d7c81f0f5d1f0641487c08efb20a43be470b900e1c2a3dfc80d0f7d0b4640c82d08e4f20643934701902e1c022d6c7f90b591f6e3fb85ac8fb31fd42d6452d8fc614b23e2c7dd0a591f0e3ef852c8f831f6429647ab8fc214b23c2c7db0a5912b63e284ac8ee71f0c256470b8f8212b221dc7ab08750d7e3c2835e85a31dcc16840078e16001a384c709000d1c0638080068e1b1c34003470f8e1e001a905c5f500b611e420451db80aa476a80fc05b203d02fe0df80be8dcb1b3c37251418afe4502904c3b92169446e1f1911aa253019c8944135838204d2334c6d10cd108760f9821c88830f9c220420983e20822102c1f10409081e0f88206843707cc10d440187c61002310c6d30c411b8e36786e285b307dc16c420383e2080a0f0c1bf03c1079e0df81e683bf06fc0ef46e78d9e1b9a844c3952111481e0359112a40b01ac8dc50fb80de43ea855c56b2155480e02a805b1c9d48060f9818701be086a8ffc4af0a0147f60ba80228b57035c01142838b56193a13ec27d06ca0a0a8fdc137037147e603190fea35700c48d547878c2e18ea3aac75506be1fbc3c351f780c2087e0f98603043d47d603091128ecb1e2c3b251f3887e11ba8f8c5ff0d5144c62b99130a3df021400580e8a3db1c143d151eb83e6181c10e511383e6444a3e4c81f0f9146ae1ed85cd235547a61ee91e8a1fb01bc87e43f387b60fca8dfc5df237d47a6274840aa3cf01a487f51e58c32152a8f1c0452295478636f863a89fb04940ca817289ef13f427b51df8ace1372002c00501a51cb640b872c900b203440251dd84d2174422791ce8f0720a43c1835ea38b175c8e251db8be2120c20450eb8cbe1aaa271c1f321d5137e26f853109c5438e2fc90e2a3b310248ebc0d30e5e1e928eac5d923a717e430751d18a8214ec2804741902e1d028e7c6110c5547362ed842aa39716f42df802289ef13dc2a551c980a246da8e3c7a70c9e1f9440451c58c2e18fa8e1c28b0c9d44860d79120a38317dc32951afa35e18ea8dfc65f0dbe1a3a8dec74f0eb546ee12d837ea37317f489551b787ba17cc273840aa36b139435651b38f361e8a8d8c53b08d146be2e0868e8a13)) (q (ReplayFast.packedGroup 6 0x29c1628a8d01120ea41c3857f03ae1d6c3a78785097e072208ac36706f209fc430836f14b20ab42a48537007600e42388c0f269a04544428a92a69b070c0df837906de296407382aca6834d04023803b17754d065e48039194d32c60e081bf031e06440c18c5e94b332c452c8c749ae715d498c4d25808a3102669cbbb268a091c11085fd195d296652c8cb1268a08e411d82210bfa2f5a52ccbef0a6e1524430803b08e20d9c1bc827f1962326c607803b14b2334c6534a59807608ec1118a59089e34ac67b8cc0996332c464d4cf78bfa0882658c5370a92070c0e0911f08e2218401c836706f209fc6588bad045a2fd411085fd048e302a658c2691962334e2278a5994b219345464cb1979208b466082210bfa091c695488b889e174443dd1dd0ffe1e7c1f8486186ce0de413f93491a4a0d9c1bc827f03820dbc0e18cf7269a303c43082a903e6222c0114861981e07040e1887b10c235cc1458cd303e6008c2de822090c321ec0e181bf01de07040e1935303e6008c1f18860981f32c49a08c0ea69b33dc692836706f209fc2a481c106de14dc0e1847107c6008c0f982a926a24d4c43d8cb1269a303a658c26504d232c29a9d353051a0a2466b53538a9214fc29b854518420a2c61b5351838606fc0774cf79a4a0d9c1bc827f0a9207041b78537038606fc67b8bf919f6328c9a8826b08e20f8c01181f3055232e443d829101de30929a8cca304d607040e18881089a113c6768ce507c6008c0f98cb908464d3e1138bc0a69b2fd45f58bf30512099c43d53498382070c9a4534b84463b629a4c20703e216d40114d258382070c692802310fb16f443e4d258b7e1714328488387520f1a440c1c1038622044418022910b2214226844917fd2216602844f1a4921860df8885110621840678c29089e2faa9a3d343084a4d169a2822304722ef29a2cca1045a2eea9a1d343047608bc6505343995e088c667487d8b86194243dc1c1038621f443d8022a683099c5f941d382d6074a3cbc569073e1e5a99fc2fb04094cf605281caa67717842ef84d8a673154c93c418182fe060401153378ae6154c3c25335895e136a999c25905594cc634286890b914cbe2b992db225a1642996c5bb0b5e1a52995c433085617ec87f53298aa64c52993c58702f60782992c58702f6078a991c553262a43a42c85321892615c498fc553262a4c768748592a637031424981d72216165239cc7390fe14c660eb9317a216164298ac391013a072a989c3bb0df914ae30c8440888b12ac28884ce855f14ac22284cc85570abc1b682aa8237026408d52d58af64b5294fc6ed24d60cec94f47d18fa241f493842998c9a0a62988d0630dd94b0616492c0a6031594980501d8c9a4072987c55121b14c3625b8134a1ab0ee486a530b87361bcc1ea52f98b020edc35392f8a613019c10d5085876e4212983c6f507ad4c162f18206a53b04dc94e5303877241a2916c5df245a18fa980c6f321d94bfe17e86908f131a8416487890dd948be332922ea5fb0e5c93252fb8d9249ac37652f982e21bc483881d8a22f030488b52f780d6086a97ac56124ad4bce2a685190b194bc61a483d6a27b156c89e4455886e1152977c4ab0a1e13d2976c5830b451c3638687daa5d701f409152e987564ac62bc92b0a5cf19ac84452e58d3e4b8e1d586eca5c3209493852df8faa13d296ed06f25b715cc92e52d98d421b223e3c4ab0a1e1a7c26787c70dd94b5e2bd906f25ab0edc95850bd8af60edc34f90bd24e14b4e25185630b3d4b4605780a900454b3e25180b30c724a4a953c7370db11f3638d87cc8cff19fc95352cd8b024972924c5570d92492436c525b878a1e34837925aa5970f1484686da88a310dc22852c9826e4b1e0b281b6a58b0b2495352c384160c62953c38f254d4b061d7857b02e21a8c0ec831b0f021d7295fc60304394af603382aca57712cc09a52b9844e3eba95bc11704fd4ad63ab87cca56741f436c52b18d3e1bb2957c81b21b14ab62bf80cf03b14aae13c92a98bc60822953c2e90ef2208436c52a5872a157c31186daa5470e6493252a1895e140a94fc67d0d914a763358304a537083418c529985921a8410683190f0220b492e5297894a169294ac437090d4a4e7cc846ea5230e5436d528f80ce008a91ec5b324790a1e1438318a51b0174077528b816609fa944c55721b14a1e17e8642a4cf1a9c1649266a50b0e6c9325251877a4942941c5130b294a061db90730dd949fe2be84370f7149f604c862304fd49ee32686eea4f305040e45277905641f486c47b98dde1ee424352758c3e1102939c5570cee1b62938c677211149be85d86d8a4db1b24935c715105949a63d5883089971f2c26552678f121bc2932c3b907a9498e1dc82aca4c31a9c376525f8afa49761d8925b8d421bb292cc53909b1495e2c185a0a48f491c2295255871615540529253828e0732928c0df100d493e2b085a0a49b037c156524b8bfa0872924c7151041491e3d887528fab1f544185245871e43640a0882320be0722921c4410a9549063a78748a47f09e412b863aa47b170431d42038086080a91dc0a513f948e62ee8204a46f1cd43af5235835a462a919c5dd246300e4103508180ca4202917c12d05b1404626490108feb019c3fa522d8b821a5290bc043242d48ae2c381e4a453) (ReplayFast.packedGroup 6 0x1cac5e2854906f207041b3853f0a6e15140e18c4b04f2205c02893450fc207cc90291130f52317c2858cb70e4a13c403a8887152232c40118d2522b1312e012872b18952fa66988be91851312e0e181c1223e10aa5f4c7f519812f4e2eb8d06919f11dc24c404f804e31f40128c0f001e29643958bc50bae15240e0853703860974132804f0e421c7c391879b22ba1efc46787e1223e11ac8e281c30382447c9a4804317a6126423b8d0b1a42312c99f90111a8d2f4e6988bd31a2e404499f8d788fc3152429f85370a8a205c0289345240a444c62f87e1196d233e1218c7c809f31f40128a590e562f144678051009e0134662920518cd233e63e8265004e00946078a590e562f1403a822d0486233c6628ca91a16481490b8c670322312a467cc7d048609940128c0f14b21cac5e2800f0382070c1ee8be909321eec8ae84090be2233c88f87f919652fa61ee8c7d048608b413281c1038611dc23c88cf223e32846598cd30546307a467cc7d04ca097452c80250e562f1400785490a6e11ac8e28d31119e2f4e6598d17242e3152467c0270136050c09c83ef0f32233c3804bc597ae07040e18239194a32ba395ca590e56324a5d9d1a9001d1cae00785d70e561824307496988d618fa395c969177a00945e88bad0e56003c63e854906f207041b785370a8a070c1159345178a447c90b846b17922ecc26d8bd3089613143fc82a917ba0a2c56949698e56009463e8549038214dc2a281c3181e08b4121934517ea332465e911f242e11ac66084db1886332c22584c5024625a2395ca5918fa1cac5eb402594b2009464945c58486344a012c02518fa003c1bc83670bae171413c8be90c1e2f740e181c1223e0de41b785fd0bf617e43f28bbd0552010c1458bb317ca2f345e4853f0a6e15145e9850109b613142738ae297d331f45f48025239617f42fd8cb4a39731f45f48379004a0dbc156841b044232d61168bf519ae33145f68c20980f0aa49a84be9801e175c01281c306f20dbc0df80ef1a0e0aa22e2c025084217145f484a1196a301a8a6c94712ca441e1598936980f31f4603837906de0ab44a38cf726a538d6883863c97d3003c5f0c5d70c7e16e430745c5804a2eb400785d718fa07040e18be90c7a19042e185c50b72008c5f08e35177a08ac9a2933f178938d663e8025001e175c5f486410c7a16e41bc836f1c692f861bc836f17c238d665a82ad044132d625090da97c32f741bc836f177a0aa41459351176203d49a28be1179214dc2a280431766138426484a112892fa65e48bdd0bae0de41b785370a8a32d46838bbd05520a2c5f4933f242e2f845d984e109922b9a5f4cbe90dbe0d9c1ba92392692010c1824d078bfa183a65ac5d70c1e17f49a240259a0e003c65a8a5918fa2f5c30b822d0472090c6678caf1a2607cc30185e32692009400885c8996b296463e8cb51a0e08b410f8cce9a0f1fe40074cb594b2003c1b3837904f22f5c2fb85e30c1d296652c8c8e994b447c2164c0f820a03fc6024c0781f203fc5f54bed810e03d42418e3494b331f40e081c314b22fb45e4911f04762eea5fec0450d312fb61238c7c94b331f400783eb0d8e1b0435d82470a6e15145e28be117d22f942ef91bf0cbe1b7c97f84da91170704021815a910b185c8b7485b8452328a42cc1c10a6e15140e18ce510fe311c26d84c5032a216c42c802290ff070429b854502b645340ac486183fe09e2400c051009e33a42718cb88ff709241208ce1242a328a3f2c1c10386472a3b8c291197119661bc836f038606fc2fb85fd055203ba007c00f18f912fe1f584bf22be0fc208ac103089624c2007cc9706ce0de413f8861001e2edc08a803b190614dc2a4803b08e209a432c41158a9214dc5d6803b007200dc2388c0f17e608ec6058427110a2fb45ff85370a8a301c26d84c5151d003e0078bee8113070c0df80ef054608b45fa400f801e21840448115048e30cc9a882a30e5708b46674115848e045469580470e5308e4657411581fe045232cc44f1525022611c8088897f14dc2a2814709b62a3a044c08900e24d14914800e8113003c2fb8089058b17743074115889e1ca2044d113196e489465686b7196900961ba854522264d02007c861001e00441b3837904fe152429f836f0a6e0dd42a287e514b20aa408a8239048e090c1628025196635a40448d16858b0dd42a28bf318162ff4044c5dd0bfa444c9a640258a6e1524430853f0a8a1f941bc836f14b20aa408a8239048e090c1628471055a0094007801106ce09fc07f84bf19260224227888508363482044c269126202242718d20811309a40df89f30ba247743ff88010e561e7c3b8808907e912fe25f888b1a5512fe2f883dd04d218442fe84bf194a341c2ee85d123ba113c2e487fb10fe196438144bf8bfa0dd42a29205222612fc2ee934d8b924d0699f8668897f14fc20185450a16329c62f8cb7089e13c454842c5808e01145f98caf188232c420b842119521e8476c411586f20dbc52c82a90a7e1514430836704fe326c08a8bad04d20b141f5934104762f5c9029113176a2f9420b8421179a140c5e884f108ee2a5a162c115175a09a41b3837904fe21841b78a59055a326c01285490a6e070c0df8471179217448ee844f0ffe20044f9872b0f3e1dc41fa80e701131564060828501e2))) (q (q (ReplayFast.packedGroup 6 0x317c3fc921707b231b42128c3b18e213842418c6509922b6208bc003038206fc0c18c5a809309dc2d440038006002401a800e8007045c024873d0006017403080630e4e1f840b2853f0a8a140c43f8bb3044600023f0c7f90bae018c030805d23a61f82001c73d022e01240b2853f0a8a0214001811110b61c9c20f850310fe2ecc000822310b233ba42dc7e502ca0de40e0853f06de15140e181f32226088401182ad07ca142c0008c7d04761fe4649473d822e216c05381f30e79216e030873c8fc314fc0b285450a160dbc1bc82a719da30946748cb919f634043f082910f3b13c456d4727a6861c9a39ec425268e1c9e679885b1971045e02485e30412081c13b800f00c2045c212872a822f09dc007805d00c60dbc1bc8061054e009417c83d90a6e151427081170e7a1fe49a98079128a240c4a1879d0e4d1cf639e800e822f152429b846b001e0174031802519da30945fc8ce519d211e446740498092045c03c800e8bdf2ec464140498846059429f85370a8a0214213841d00920174030850310fe136c5d98bb50bc6081c13b85ef1a56314c69e8bb11ab117be0f585ef045e30945fc8cef19d23dd46234bb58a8a14dc26d853f02ca140c5da8bbb178a2ec465682291ab12f1669e822919512eee65382291a552ed6629822918812ece2a2853709b614fc0b28503199633146608c43176313a4262819513c12eb60d891a71eed296649580a5129d25a61bc8367038602e405d803f04f5233e225807912cd230e2c081d6917f0024077488b99560fc2443c06701dd22062af9290908334141168cde902f33ec1168cd6900741dc1e3479d8f3a1f8623e84791a851efe3c783c28f3b152429f85370a8a30c461b847718591cf6030872b98fa324c1178c78897f12fc65c8247199d12fe116823519e504562c092cd20e2450a044c2431979013e39e8148804b003c63e8bef01ea03fc60e805d176d003e012804f001e12fc63e404f801e31f411787e5225631e2007cc930006109c0124003801e000c044804f0ff23542027c025009e07cc05381c10386183408a803900460f9421447278972050c4458c4e822b022463e823b1db102263938089009e000c3018221050a31f45f781030c8a00940f980a7041604546908be90bda0154043847923b104560e181c1009e07cc08a802318fa000c3fa8bef0206152429b8025014e11ac225811f108104563938c7d0112003c027802503e6029c00187f90fea2fbc0818039022a112c405879d0f7e126411d8c1f08f232a2393cc7d0112013c01281f30382070c1f28023097f00e411d8c74822b00e43f04089801e013c2a48537004a07cc053846b00061fe43fa8c7d17de040c1bc81c106ce070c695844b005e02241f28023007200dc13c8caf18a609942ea84be811330cc0e081c31a7a11e4461896700fe008a001cc8b18fa00940278727011207cc053837903820dbc0e181bf022a00e43f2802304420ab407380f107ca000a08acc7d004a013c39380890a9214dc0f980a708d6003c1bc836704f21cac40181150fc334ac11d8ca68e5707040e180230b6a170c31f408984ba16a4044872a8b5300e49a4408983e6022427185a88113029c04487e110072fcc11d8c0a8fc3040c132844b195e32cc7b988ce8e5730141328ed8811302245ff4727809e17f45d9400399162fbc6438c9b190611dc22580028cb331d411b8c808b53152429f85370a8a300c13288168507185c8e040a78382070c1f1803b0045013e63e80a7009e00942a4853f0a6e15149a1841f198a088c40b40a7809e31f40538bf504462fca053c36f06f20a0c1538549014e0d9c02782791916009463e8537268e11ac2d4844b0cb21c9c132811580fe0452393c1031942480c60f85f508f2021c14491d88cb307040e18023110222fc1328479183d16a66538c291982099423c828914b50a0e0278c7d05064d0c007836706f2013c13c8025238a10948ac428386f20dbc60340a786ce0de40278279001e152429b83e30b6a170c4b4408984ca329a027cc8b0386070488f85490a6e11ac0128c7d17de070c0e081f10072008c88f8c830a6e15142258c79045e08ac6498c81242e136c6478c3d098a2312012c025009e2f440078c7d14b21cac5e285d7045a341c664404f814e013c63e8a59004a1cac5e2800f05061964393844b180602242d447279a4211dc23c8d311852185c2fb8653054608b46604659809e029c1418c7d004a110c52c872b178a003c2a4837903820d9c29f85370a8a070c88f8279238a196411c88168cb311dc11c8cb28b531f84601428398fa00940538c0f001e31f452c80250e562f142eb8973023a196430740a7809e110c63e8a59004a1cac5e2800f06f207041b381c3175a2f342258bc9223e09e45dd91c504ca2f7423b8a9a809f003c63e8a59004a1cac5e281c10386013c5d688871776447c5e487f90505000e01784990b521ef40018727014d0a0e5e6802f0206070c0df8bdd08ee17c45f688cf17621ef43dd80ef0f36200c142828307e1221e63e804f175a1cac5e68a59004a2f14007837906ce14fc2a281f904ca09e49a2920522262ed42858be509e21fe454b847717b9013e63e8025001e29643958bc50bae013c1168d0717e91f8623b8c12811311e40448bea809f31f411c804f004e31f40128c0f14b2) (ReplayFast.packedGroup 6 0x1a2c6295117870e1172883c6f905863c3a84bc57d24f5425602084daa02b017403281b6a0270ea462f4d79988620ca53ccd7914f1404627185069f6705f420785069ef714c42a084709eeb1d3c1608d46860f07e418341f783ee30ca6b4c3ab1ad13dce8429117118539462af8e509ca7417c3f04e518db6430c3f04e31a0fa1d3c2af87e10db602646c6c6232419362e83e874f073a157c5e287e10db60dcc93e4d898df63c3a0e8d0750eda07443c14d79a59a27ea64dc581193535be38c810c9ad3206c4128d598622310a6a8c17923f9351e3c783c89a8730c44fd4d3d9862297a698cc3114f134ae0ba92ba99e71df43b6820d065a33ca1aec2c70f050a3e1ae828f063134961d981d69a4341f436d4d1783820b4c8484d138abe0e5468081c886430a4c1ae83209997038c6654d0b8cee14749244d05818a2da2680d0c3211133ee3b5875299e74a6c1ae829299df07fc8bf4ced83ca02346474ce9868a0cc44e14ce5a1420f22670c3f708d9337e1838bf509bd335e30b827a99a705b40d34ccf86e60d941bc8316999703840114cc98296008a662c1e3213e0622660c25b196d19a616a866898670b4c01143138ace0fdc61984d883a30a4c18981d0997b0e4c2af8c3121861b6a65cc15518a51c6638c8792996f0aa465782ac996b01042194317a1660c5c1bf4cb385760b0452f4cb1807e47a2650c3a7194132be033912a995b42841e54ca995960ae471c8acb165e4c24653c20d05723ba2652c2b91c71328e8a78df51e0203dc71c4ca1874a2af2080c1011be9327e16a837e9937030c0eb4c979c86392c35d8e408d5f16cc2d786ae989f0e746274add9c7229065208add018a282a520c0c3018e2902647c1e303ca01940744c8780821002640c4a71e9931c61068fb298db0834635cd9d18ca3ba2633c43323f210a2632c0610435318e129839d0006425413c4c6186ba0a5262fc0c50afe075a62ac2c11549314e1fb84de989f09ec625c2eb06fd11562488454988f095c3104c438f2a0f1a620d089026e19ac26f4c3b8e9e117261bc1710af60752619c54108d130c62af9314985b094c8334c2997ea081c01c843297df15ac5f742af8a4e0aba612c571263530862b292ce902f15bc40b4c1f8576441a0e9c57b03a5306e2c0928098270e3493c477387c21dca385c3e10e1512b61f084ac85a307bc168443b87be10ea5f4c39117d12f262c08bc897670ec45d947e1872a1f82607c0332425302e0189010980f017c91a4c058bba0822601c3bb100d2ffe24185f1051a18443274bf9a02a1ad435e86bb2025135e2f284d697eb011c7bd4bf387364c025f7c6cf08be115c8b690ec97d70edc83a906f17d52fb61dd932497d716045e481d50d3605942824be98aba4cf25f2c5850b412f762ae83c721424cf25e6c553071a147c2c890e926712f261db86ec978b0e542af874f20fa072494e90889777155c0a1839503912ed61cf81550d160c125d9c57924c12ec62ac93148623160483a906f03aa0c44376445d8aba11724a1c5730b2124163f38590919f15bc2a9859090ff44d40ea404f810e00b4027485b8af605ac0ea48598b22210689686ec902f143484b4555886e1554296480185520ab4046928e8ff70e2493947e18abe072a372c4e71c61119631c86e488bb027c0e5431f88ba11942a5431d863e0d6418e44d7808a135a3cec0330baa0fca3b8c05f025606b40c4473d9b16088c6c447299ca2394c1138d8c811307040e180888e4f177c8d7472597de03cc60e45ef80ca03ba2d4c05d0b511716059863a86eb00648b940d3828e050c482408983e200fc01140278012436a001cc970112000c25f80d30092003c03780890006034c024800f097e019c03583790a7e0dbc2a285c5048e34f46358c3306ea009c39382ad1ad2142c6b7828d0f390dd669e848306ea35a22e2c089000612fc0698049001e019c0358ce9184a17bc2418cfb06eb180c88a40d381a633cc1208ca281a7091c394400380062eda013c61701120dd42a284bf0c06171491185ef048e08e469e8c3318d632bc02880f90bc601240078c0b00320024013808722de082417c82fb18a619a40c891eb050a034c397872300e917be0448c6319d233cc40082410bda328c20485e300921ea4007802517f21c94004802700ea1fec0c88c468b8b1714124824719c117162e28cf2811302242eb91d281130224001873d00922edc007806b00da01943fc88170ee217bc674822d19891dc6612822d184117be007806506de01ac1bc82a7004a120c2f793530ee117be08c89428113000c5db808918c608b45e98c60811346a42fe853f0e7a175c024800f001208240018bb701120bec90b85450bf6142c2dc91e90a6e13743f0885906922104855921d176608b46748c470bde33ba42cc1b706a1210629f85370dea443431d47e180062edc8d485fd108102263f0808919711f86116823119c1012601f80488e7b000c5e986588e4f0de41b791eb257a444a32cd34519724d3c6514005800a05ca08bc1ad010901262f18277040d000e08b8c7900c2000c63e800f0092196208bc003190208ac63e4003822e000c8898bd3193d16a6088800e8007045c001872b01021f948d4411780f6000e1bc836f0a6e1514001811700ba0184031805f054e31846318c1b18ce08bc111828918d6)) (q (ReplayFast.packedGroup 6 0x49ca3b6c3b513f51dae18085e706091c362bd85112699041e06183b526e61cc4039810684db270c4c586a10186306a10ac3b718bd07e601b815a83a308541cf81d104022bbc67d8d3107220274126826d0ed607e21aec8310ec2216a14cd06f179108560e882010e1a4de410a8cb306ba0804553824d04da1db414c8b988e1b157c10a835d20c208541ae820119660e9c1c3830715321e321aec20119660e1c5788d3d0e9e1e3c183c3ab079108561008b6903a208041cb8aef19f608545539379072209340fc826d058e0c1c5aa421595de0e5c0e8835d1a61084e10a82130e191d9e0328182860f0eb43c1426d87221d343b381c5060e09b20fcc39106060c140fc813714f11dae16383b50f0506ae1a3807303550a3e1d6906f0efa0a3c3c1435d849a02741c8820119f630c43a687530ed609b40fc8b5306060eb41ae4a7994f20712183c137060d2a1e02e808483a32df434581d1040245cc543809d07221a2c8e28b7117624d8c9bd4a878402471454351739596297c572838719660eac8b94b7d83a22df29bdc3b5049a0ad43a687530eda1cd43b58293020e089c136508da11a42225bec201238a2da65be8a8718621d343b68a8715960ad41268b6905330ed40638298a6e30eec0f252e78ace11a293cc14325c1350e30286aa953341bc84b8a9883a30e5c93c81d11a861a2c100914f876a29349b9874d229d350e698868b15ca2ec43a6907514160edc9b84d3184022a9227ac6a30956143c0b884f483a30e5c93c81d09a03417c4184cfb856a2a92520cd01186107469bd866b04020ed46988a4113f633ec6a18393049a0ad40e8881b25cd33ee99f8a4e94f333ec13649fb93f61d844188a78a6f719ac100937aa6fb0eec8344faf847e3eba9bdcaf11a0234f26a1cd011a854de604e8aa6a6ef150c29a84da9a632d546988a2726eb1d341da9373a0ea326a967d2cf1b3e3bac11a8f18a6e32904461536f85720afc52f536d93522b9428e81aaa6d7425c5cb53698a521f2426753678dfa1e5a9afd0a1078d4ae635184ab10ff15ec43f4f878dfa43b27b8d2410355377e2ac8dde9b9b0b0c5bd4ca995964d8c6544db59b6a3e1c95c8dcc9b6b36d411a82411ee149ee248927e8f7315f43dc51dd8ab20e1c6efc143039108061008a33a38a2dea178c22f1dd50bae1b982f104f508065198ddf05d60ee41298dbf0c5e18d431186cf0006424413982d50402458c8ab915a840328cc6ef82eb0772094c6df862300061b3c631834901e20aa48c2820100ce1b5c948935e9b7f1b3c1ce8c4f04f614dc17d86e685d7377c1a4935715ba377c1758c7d26ce0d2451986cf073a42fc93d8dbf0dbe09cc01b91dd220d4d5e56e820b18d64a4603989e8a4f7377c56e9367069242fc6df81ff006a09f285fcd9d217e01cc4d44dbf9bbe0d240788f7725224d5a175d36724f509ce1ce82eb04e536d66da82291b7d11160a18444a6cf377c1e78add1e1d4aee200921d008209e26efd2091bbd49f660d86a116a5080612985fd040232da883c39d03fe49f2100c39d22c61fe4100827a9bbf2d4c56e83351df534162fc92bb0d55071e04f81c695bb0ae45774a33a20e377c56e83b9077a28cc59786a11a0a306a9b2c39508b906a60d4875c95bb441c56e8b7aa6c7031c5b4535b8d3e306a653c395211d2b766ef83bb260e0d2472a82b9194e4c2456e4ca79bbe0eec98383491caa329c85f4e55a6c22af2653d3070692377c1dd83cf06da03c49ad805d1caa329c9b0ca0b022a26a272acabd144e0ae40618e54a69b12ac43f4ddfa20e4d345bd4dbd9bbe08ec6de535f9b3a2ee46d4909104760bac6cc535b873a1b5c9ad535da44632bc0ef4b4d8d3e2d32718c3951c614d6e430808483531d2c0d44e51872a39429acc0991ca509ce139837ea6af4d5c1a48aef057242fc02e8e390186329c5135357873a0d24078935926ae4d6c13c827d22a22bbc15c934f0ff2456a9adc0f10dae42fc55e89a9141601cc0b48d92a6af0d2407881ff26ad4d6607891a726af021485f8aeea6ab088c6cc50bf994e0ae485f89c2a6a7078c03281e4a6a3206c8378bb2a69f3ba471c82911e114d361ce93498dea0f5236bc03501091a5e34b86d6a68f4d145e3824517b14d165e18ce3049233d29a1c05f030508c66718cbb04622f0a9a0d1510d6209fa99fc6a118354cf61b98278991f4a447bb805f001600346478188a637017498d8084a5c30e54847875725c14c6e00580e4a60305540dc52ffa34e017c04251a38af60edc5d98171234508f697f823d04623b3a97fcd9b044a3662967d2cf046608c46d452cf9de609246cd52bd876a4ac295dc5b30c1d4a763268b96991f161c647529183be47be02e91eea51f017c0c44d8b872a362a4e7c337139d4a063c0831ca4fb00d413c527b873a0f5293cc3bb07a525c60308970a4c30ab48fb82a6a493018489551078782441a91ac3bd212148a60b4831aa44b16048a152138ab6113436d5203a3d643ec10d806b0a0d47f61d2832f078d47e60b686a706391bae09b86eaa3bb0dcc18451d987121b624fdc9fb1936297a8e5c69b1835471616191c18dfa3c3a375c09903890a3e14786eaa37b05ec0dc51af89222e5a1abc3570525074606181d0a2e733945d8516da37a11720b1d09d02c5456637e8f22a29f2a945d88ba0a26b) (ReplayFast.packedGroup 6 0x36024f0c51f13c103ee71c80fb1e014c5e2ba931703a9312e1d4907893c3144c28c89e085eb0bd46255417836e0be40dd5415a82a37f407f8da4a82b040c0828d80a8270dcc1b2830882033c040808d9ca16705ec2814c33a16630cc1bf5411851a0a2477b540f8f16164aa06c5bb0b5e1a3a4c4c51f0a322622a05c7fb0712428aa04c5750752501e2c9910b03ad500628f9400a80b0ecc6b95403866a287a94dc3ad2535500628c89cca63315d41d493189cff3abc6e581911cfd4ffe3c585949adf35bc1e54eab80263aaa9fec015001205829fdc57b02e207629fccbe92142270a3f9c3ab0fe64ac29fbc2b1049a0a5200ec67d00394fd62ae8c12a7e71d3460953df85924f7a0e9c1d30a2e05ac0d443758bce1a4200bc01706ea17229f0d3e10ecd03ce6fa8d9d01e638e20e8c00b03a14fc60d881e2a7df002c00480e6a7db471494753eb807202129f0c01b002a03921bac375003e03929b5c2d906fd199633282d886bb15f4063835ca4a70e342ac925298c3083419a8c6125354abe2b484d8a5334f84957526b878a4dac3c6514f8fe62eca6e6d26b0d952b760b89394864f0c9c1da92989353041c4d48b2285370e641dc829a935326a456e846501e2453a56ecadd1b9a2dec85b8baa95bb26a478792a315b94fa61c692c2a6d741bc9b54c9b876a326a9f3c1fb154926a64d48f0ea7cb0e0c17453e387121b6a9f0c38f051d198e3028662a45348943ae878124514f7e126838b06bd48a6350848785920ca4914435d8c9a121a16fc3b706ba4ac2137c76906be0b7c13753dda18a1e1a698cbab1a622a92232c3a108c9453e253914f1e9945b68b68c5ea7b70e841bf5399871a4e6285bd0b70f1e0cec1e553d98ace0fdc23852418bc618ea00ec38d24824dea00bc01d002e03929ebc01b002a03a29eac5b10d21334e28b8cd2a1bb437460953d3807a05629e8d0c10f1d4f3e33384b705b14f3685093aaa7970e8431c91bb21554f269bc93c7a0c64b32857c2c905cd38a61d590ae9bb337dc78a81031df536166ec8103020a36126ecce2901fe37629e2cf0f1c9a03e46d942d78da20b5c1bf53c38036003405c53c1803602e27b9d07520de3dca9dfd0d105c92e4e2bc857d17254ef637a92a2a7770e0c9d5428f85920a3a9dcc2bb1e1d4e6e1c3939aa76f4dec8619288a76b0ce49af8c12a7674e046214ffd81da3ff2243c4370922121a920c14724814ec694e8aee9cdb05740a18e6ca75f00d405c508f82da4e52170c81b0e9a0e3484782e121114eb61dd839907a90a3e350828ea48b157c92253ab87564e5a9d4c78d274f41bc95852c38d424b0a9d2c2630f0545661a69158a747129c6fe52c387620cac16485811792306c3c4882d0182092c3c092c3054d4e860608c1a88ab157422a466f8cde19ec2d6539f828e19f4174539d8bf61722466c8cd0ea14e6e1d59399a16e1e3c9cbc33b078d4e061ca9380a32700f48c9539587621a9c8c18bb2a72704ec0a2870e9c6b177c71a53918bc60d6a9c7c253216209ec9c6c03f18090d6e01c82088537094c860882b0eb63dca14bc29b06b60a5a9c5d0a5271342ec95853878bb2183c2dd8690a70b177413e5383993e15048a253818e9e41f484782e321114dfe2fe8caea6f70e342ac8147039119fe2af81470cfd4de61d283c6a1830e542af874f20fa43027b9c3b71ee54dce01b8158986f0ebc61b536f8cf229029b6c5af0d214d8e2af927725994d868bf8278a6af04bc16c534d8e9e0722948c047224949f62ec8690a483437417451c5801a005404251bb84fe09ec62ac03f2421297e20e8502840314ec2354107820e08044d48df5013a2a92083c107040231548e04107820e03c410089a914bd44761de83d2820f041c88e83bd264a0d2435691bb1e422d363508b4ca3770cd45a940fb81f636728d7c2990f19297e52f92911b3919561d286a10afa19528bac00902b5447688e8a4ca2e70ab4154806722f5453e8d78b88a23b2e5c062927c86230ec4188874ca17f16041db81d4a0e70e7c34585690dcd39561db831091870edc4614ce987fe055c8814b2f8ace11c42a084e0939f273c597476b8ed600e418049cf99d2273a6ccc5d90d1e36262dd860e965f33a45974d3d872e45d2698c629171133ee206843098ab31545bd4cb38c8a03041554ca9895e327e1fb910283eb07d40f982a8991f42141db858120e51dae180876b040d31b602e917a98d71b4c8dd4bb1895e2e662b383f709b12df62dc863c96d3267403582a695330ebc62f4315876216045e4831503a929e63688c9e93530afc552499d855a087c153476d8ace4472136cda91b3608a46cc41d1801203a2083c1070dfa08049b78f0e820f08040e8936f01e20d2408383cf04da01c46358c8f16a608349b0426da6ae42fa083c1d10692041c1cf82010f2e0c8c4d483d50776453a083c20126de041c1cb8d88820f08049b78d8904da08040e8936f0692041c6fa876d013a26723b6c3bb01e2323c6ce41078402041c04e876c84db08049b7826d1b11297e36b8035002602da4cec073133909b604c826d07764d22136c107238a32a2083c20103a24dbc1a48e5504da01cc0838c6d144d26a652f89a915ca01cc0a18bb124824db23b6c76d14bd27ee32f90cd0d1d270e1c283c8919b1d2c0d348cb91962334011498b9036)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c62c8d2d0bba17cc31d8d2e8be701446938bff1a6611dc2f98c591a5a201440487a7203e4dfc6614bff8be6188c62c8d2d0bba1b4c1bd86d106d207c42fb85c90022081c13f8c591a5a17740f886d10da617dc2e480110412081c3fa8cc300a211a41bd8ce7045a2f2c0888cee900b316469685dd03e2339c40285eb0bee17f46998cc30c22470a402c6d30da21e9647185c88be7316469680511a4e30ac23c85f30f4a201467345f380aa1b4420484070bd617cc27286a91a6d2016369880517fe45dc6994c5999ce091c1178bcb198601848898c58902b015423c881498b3342469b4c518da61b3c92043ef80a232320afc051080610a2028d1c918a252441f785430a6a13646288051080634a4217803902be1b042f686cf18b246ac3cc915d1afe1bd475184a51eee31ca694cd2918a1346e3608d1aa36b2f6c1238cf89a5334a41f78d1b8d8e346a0afd21505f2057c2f192b7040534a636083ee99bb139c66e43ef87de51ac62886c31a2111fe23f87c098a3014464a43ef87de1b446948d6306ea35848da8c51219a48528dac6d10fde333460591b50f31057e01c82f9036647140af546b9ac247262f394a887df0fbca3586b5239151aea3f83eea42b010c90a51c986ea358269ac6b5295235821f7cd5b00a352ac2ee94af29520fbc6948d6100a2314490b86b91a2101462f9805118161e648ae869f08150fbea5786b7295652bc34d85dd29521afc8e487a30f3634d468d83ef242e131462c43ef805651ac1f794ad0886529aa57c5dd23a61774a558d030c1e17f41168cdca95b35dc6ae86b71ec952ae21394aaa56f0dec1b492b6a9571774a558be30c1e17e45ea86b717cd52ae2ee94a98da21b3c91093770d1d529e36986cf0c75529636786f488d3151c29a846b009211a2a51c28b08ee2b7aa50d39d03e217a46c3949f99a208b467a4d098d7a1ad468483751a69527635a8be2a9372efc1178bc2a73b07c42ee939ca933346c3608d109b0f1b4c36883e51b0d525e6b686c51ab5525666683e50da6151c1be853d0a6a07c435d8cdd0cc6179c3608cda9a871b446a154938d822f52a47d48f19fd524669a86c11a510dd636886cf06e9523e3608cf0a36b45748da9170a91b33b4080437585f60dd29cec6d30da20f949ce548b8da6151c1be853d0a6a34dc69183e50cc5522634f8aba91471a7c451548786e21b3ca42c3d30ded520e28186aca903355c35e8d0ea8ff1af435d8d10a8fb1b4c36881f107c617a42e44d1d8d8e1aec68e547b9a221af46b15479893e4872445c4490ba2222c24e46e387361b8aa3bc97f0c5225aa767c26d048208d47675475828623346ef545787561544a2b54738a3215344a15471875215d489d47078e0e4222a37c33126f151b62c283bb03c551ae01585d107e5457e2ea915e98ab0bec62a51718bea45c243dc44f005e21ea775ced31dd6089c6cf41e9806607a2672cce520b94c4628688ce860f0eac2bc9311060d503ea0792e2a7cf4f9c59154698ac21362a33c5750b2644b45e454658a8214cc26c5463953e18a45c254618b064a82420c5731081517e2b384d8a2bf457c1fa545d80c208828bac01522e9516e059827ca67705a41d793168dc71bcc371507f8ac241fa8f2d33b0c761b4c8f2508f8592423aa2cc349260d515e1c4894310b21fa43f8907d0f2a476435c83c69027204c8ec47f38b121bf2316c33b0fe5188631686208d0f18cc34386e6a72f0e0c9cb54558b12514e37e84648d97144c36554518ade144c2c8544f871a072267bc06719ed51361db81d8a44f0ed442c421d843a086c2d7922689eb15ec27a41c78aba071a89ac15522694fee1d793fa972715cc5c94d2b829a34aa84bc3b5212d2f962b08be4a67317646834801871a4ce21bcc3790006188c1b3827e83eb07d440047c78af21f1a933c3b124cd1e261d887888b5701942d5529f87564a7a900c3b11569370e1c3920085af070416b4db79b6e370a897c573225e1642a25d447017951261c986d8a88f006c0ad54458722072a680cd0120b934861c48d20a887004c00480bca4034d7c0e54fab829648026e4cdc9044e3eaaa02c5e50801430e0619404a0db430c89e4de7978a1f841b9906c9a4b030c6924d878c1217226c0c5750e9a1d3c83a87e903ae03f42c940f381e636046c380ff1bcd321e2338c86a843481c28040fb81f650846c381051c7d51061cf86e6a81f503c41848419082164aa1fc57325c550f62b983ab227550ee2278dfc9b83088c11c8dc099df0e7413d8cef04fd36d66da82f519ea2f0c11a8cbaa68f0eac8985345a68e4d12a1cc09106fd50de1b98cb6923b4cbc48e505989664162a1acd9d1e0a08d47745347a68e090c1238d14a8670fa42e385bd0d561402a18c3e90b8e16f4355850aa85f0264a16c38703950c1e1c48306a40312dc900542b876e35ca83bd07713853b263518ec885d70e741754bdd87222f72a0ac39f26621b9a42cc57310b10406a0a81009b873e147d682271b9536dea158dc3044636daa15c239045a3de2a14c387110502c60588022a0b30b4c82c54278bc648c2900c2d3240150960c38134a8470ea41e4542181f603e407e8da4a83f2b0c22e893e81cb002c00480e4a83b1d3c0e54cc9807a3322a0dc74f17d1321e2f08c86a83300dc18454038686500a6c0c0f901ea) (ReplayFast.packedGroup 6 0x4d420c822f0a16331c6668cd907b2485423b8cdb0c223112118c15f046233c41178ccc846301442f4815f04620dd42349221242a346a118c53d00a217a409a84190a8651f42ff850102be1b44367868f04610dd602885e902be1b4436784c70d1e0dd2285c22f048a32fa234cc49045e31121baccff045e336a118c6c119fe2e741178cdd198d057e09a8051084a325209ac051026a057c11894a100a251f469f85fd19d608b4663423182be04d4118824719d508c6028929102be07c42f48d870c1a0dd20afc0512522057c17d8135179e2f8c9ce949317b1057e09a80510bd207c40af8bcf273a11a20afc13500a2309ca508ceb0486343209ac05128fa057c2fe934500a24a4417d815f28fa181c2fe8c9522d2091c24686d300a20f8c36885e902be45bc09a8bdb17862f7c0248477175e040c091897282bf04d4028947d0a16151c0af8cf919ea01242fb8bfb19fa1e8411892171892067c678415f80a251f428585470bd617dc0af45eb826a08b46688cd519b201241218bf7197e1e8490b8c45033e33322a3c37b06e22f0c5df8bd90bee0aa4a518bde8a17526c306805106ea4a42234cbc317b2361c2f5413588d2142c09a8bd91786151c2f5c22f177d151e2858469026a2f640288bf50c460dec1b4827f28fa181c5f3934518aa527209ac05117ea188c1bd836904fe151c09a87a48a8f01445fa862306f60da413f83710bd604d4156854715be18ec4b982b918fd18ee028848d25222fd41f1853d0a6a1b3c2a181f1016601e404192d1243a1a4c4ee814f09ba30fc37a8c9107b2068468f413580a24a4402383e306ee150c0f881348bd718ec2f58d448c77106402845eb8a16188c0288bf506f60da413f85e90a6a150c20c8d3f19d634ec2f582451a1a0f6490a8d49189a1374308c4c7171d17ae02884192522011c1f183770a8607c423e8c2f026b0174088808d22f6021488f8d51199204d2285c05108d251f42f5939d0bee17f4212850a8a8f11e423b8c388a172f3c5e18bdf177e184423b828b238e407a234c071091a0144a3e8469294210c429e85430bee17e42fe85010a16151c1168cf119d6340c23b85f389ce2e522a3c53d0a8614046638ccd08ee33745ca450b99fa08b466c44698c1a01c42468051252217a40f884311b0e0dd21f7d21509b90dd6038837b06fa0dc49a282471b6901465ff84e300a22ffc9ce949f046a52520afc22d19a101460af848d08d201441bd836903e20dd42ee939d1a462f3c919850b1a8209fc22485471a8a2e0c2f983ee8a8f1b4c36885f711a61722285c15f091a11a4628437586ea2ffa1f7c47d185d0dd61f7837502be123423491c90a161b046288d768a170f94369854706fa14f429a81f11aba35842f186b50cc6358a1bac3ef07ca057c24684690da60dec36883710a6a150c0f88d671a5a2f6402485e3181a361c2e48cf50896334430081031ad60aa41458941081a020c1158d5b15aa269468a851106ea136456943ef87de325427183e50da61b440f8850b0c0217242f3863b19b61b04666463b845e523a285ccd9045e33f21f7c3ef1786057c1f78bcb08922f64322848d08d20dec1b88c2315ae18ec154934500d2444c1ba949d17cd0fbe0af848d08d200e432d85cb0e061e64224887b0c76142c1f78c090bce1b0460b463b8c8a0dec1b882ad21f62b5c146863a8f3319141bd83710f32142c15690fb045e330a3ccc62306f60da413f8c01089a09a4549470382be123423487990bce14d42a18ce719fe11243818cf08f3300e40af8645091a11a41b881f11b0e081c67390cf08922b5c3268b8287df01440f883ef0072081c12e853d07ca07c429a86d30a8e0df433185cb02be11248e787ff0f3e202c60c86bb1a69196e0af8d2d089233d4696815f091a11a429a85431ab6196c2f38d6d0e0713642618b848cb7057c24684690c8a0dc40f88d8718523344867828b15ad057e028815f1856196c38188051a7d1c0e9ce8427179d196e615815f0f4e014461a8d231a7e0f6c2e885dd18b2485c1ba8c4d1a92302c3cc860f0bd617dc2fc85fd1a8a352c66386110cb607ac3814c5980a23434028824319d530d6615939d19ea08b42718cd0822f017c08b4c2b98fe057c5ff841d17fe091c11784e3177d309e306934498470a1414590fb177d2ffe0288c888f4f01443d38d410d9e314424f86f51a991e9e0f8939d0f4e359c2f18d8719ea33441168805883a2f623d3c1f10f4e361c2f1841d23691e9e63f822f18f50fbe684948a82bf014469c939d1aa6057c0288d39273a354c1f286d30a8e0df429e853503e2179c33183752901057e6aa86c11a9d01461f786d300a245dc0af47a58da60dec1b8865101da180c153463b986a309c1178c228be700e4285c11122fd014631d840300a217cc23486d30da214f42a181f118a235d4224850b1ad6177446985c90bf235f434f8501170d142e2f9863b00a211a46288d750892100c3068b8308f210b461c80390a1616bc103805d06f60da429e837119fa09fc122811122f634649f893ea8a171834028840308d210b429e854319fa08bc66c922323ea142c6378d7d09e22e1a31dc05108d217cc201842908ee1b4c36881f10bba1e942ee84770da61b3c2fe863b100a0dec1b882a90f4d20162248b828f4f335467c828b15bd17ce02884690da6)) (q (ReplayFast.packedGroup 6 0x16f400c8220802f005c2e1887d00220a442da88948b8716f42e38bed0d5116d643e8011052216d441c80c310d916d660d887685230ee48674017803e23ec43e85c30b7a16d42e38ce307720eec00b85531df23da47868e4b052203f4a33886299c7004443e90cf1e1a0ae444a4cdd8a324cba66dd411269d33662a988fa91ff15cc47f4cd590f64b6a668c137179d33361c88dde99930eec2344c6f876e216a3fbc7f718de08dc11d82231f6d31be63782251f5d1ffe28c87fe998f3dcc84348a391462162008c5bd003244ac2da860f0022081c8ad4cc3a5b6229a65fc4831c7d32ee28f8590996b0ed432680c70f711c4e38986da988b0dec6224c89818a4d6a41dc0b308d520e641c883b018a218a41cc0cf018e20e2642ced91b823722641d0bb227931ce028827898df3ea41148fd698d30eac1a28dc298b3154c8974c578ae62f325e1cbc31001215e06f885698ab112c2248e0298a30e9c1e44c4d9e4a50ec7a24c49a83a1fa2451c6a111453116028827a988347dc4654c398286071a61ad31d17d130be1c88269039530ae028837b06d209ea614c553070e51c2613c4a72089308e6ef81431ee1307689b83c69833506c3f44c17891e164a119c083024108c61198230981b15c42ba886c98130f942c3817b286130062ac867d21312ffe0e4874f0f1e26925fdc67d1ced2fde9bd92b5099d2f8e1d58be297cf19dc39b4be387064ea49d54bdf8d3e42e45e443e79f123dfc1168dba87c70f9c1f186390166438239bc389254d0e3e1c7873725112f6e2788ec697b3161c8594bd5810606f25e7c3e307d22f2e2b484da978f0e248fe48aba5b622aa5e1d0e90b2908f611e8eea91ff12542c948e38dda21ee896858c8aab1d5c2aa401f8b7a21ec00f47258e4a2eda464c5830a01007e00f8599804223fa00fc3e307ca10a45e183e707d21b3c2b2884b11c6007c43b81bf1191007e00c801f039e03140738c1d0b312f0e1f283e3094a10a233fc2c90cfd2efe2a38e9495bb0b2456e4b2f8476088c7e2463b8c763f8a478c5830a0523be1d7922891d30eec91548dd8d9e1bda46dc6510555232e1dc9166919316142a548c5877a4c92452c03322bd217e1f183e9255d215e1de81e48b33170c2de8651094a0f9400c83e707d2007c2cc854b1e7e3dac2c2848301ce39322ccc3e707d216642cd854a8f43050c73947038676220a371d06d17d1198e0f681ef06bd130e83790968043130c01088ee8987171c36a80210b6a1a3c33184c30cee3d52010c703004113261de81e2804313243d080210032004400f86e30ace232c33188c51056132442b46e389921e84371882b10af497445247a189921c0c3d088dd11e11e862b683e528651326474855f10ae217c3d0866307c61fa43a7907d0992329c3f09089110204dc04c866b0c462cbc477485f8cc6217c3f488c58e9e41f43f0844f1101217e474855f10af16542c9856d0aea15bc2b883e507d221b446d851f10ad214e28f885e8f4323a42af88530cc60f8c3f484c90f422312434c09f248d215e859885690a7164c2b688528cc723a45df86630daa1bd2429c3e507d216542c992830a3e15d44648853216621a25dfcbbf0cc60f8c2cc859b190a320c84e4bbf87c63c9246ec57711b92ebe1cb83d4934b0eac1e348e9891a234e1f183e5085216f443dc5b50c1d20162268f2a8fff144c47447ed872a1e9e3a7907d24261f823d2c8e3091e234a3d0c74f20fa310465344c98e9e41f465384c921111c0e1f183e90ac21c0c26d87998cd604dc689470387c60fa4a3446e387c60fa43a7907d194e422409b866b09c11ad604c8e508987130c2628d128cc70f8c79943f589920fd232dc035196918ee7f784f11d5d18462d785b90c7d17fe0d8928e8bd73c0c6d380f91c81151e2a38e9109d63cf22a3c4e909ce3a72263c4c71cde130c73b44c7898e1314797450b9e821aec7a54233847608ca234c3d707a60e6c37a43ef84923c1411f8efa849308ec11b8f18846708c411f8fd28463403411b8fe8826b15943714051826a08c46a7805128fa4a441248d0f05f6355436086b70465092635f86c70467355c2fc8d5284630144948823105f608cc210842328fa0da41b886cf07de521412443ef9a2a2f1c68e8607046a32fa124c6c71ae108ce118805125220bec688842308422f541248d5a846301442f485350d9e150c118921509ba51e411986f51ac908ce02882310bd2485429a854309ba51e42108c950d9e1b0437a8d7e84630144210823129323452118c0510842525c3618d1b1ac1057e059811e826b057c028947d026a08c4303823286eb0e5485188808467142c65d823319c508c60af81351a3a057ca3d8135846204d402885e90a6a150c1ec83ee846314f402885e9026a10642a1947d0462181c280815f0da60f8c368916f008e11a41ba8b9d0a8e33f46af82451a320f6490a8d7b098e315a2a3c051026a1064a3e82310c0e057c23484771a761aec6a543758a7a150c2808375048a151c23b847d1a1a34ec6a58c2f09d631a47bb81b10fd9151e6a28d7d09ce357a234c051026a1064a3e82310c0e14f42a18501172a2e3c5a286a70a1e358a1bacceb1a06139c678423180a217a409a841902be08c41ba8ceb197633f4678823308ee338c5c783d9242a33fc2638c4886eb01440af82310bd2) (ReplayFast.packedGroup 6 0x1d3c0c98fa9870e30720c9c19320b933ce1d68cf29a6f0ebc69b4f9d8ae64b92600c14718013e5e0df923487eb00c41fa4f898652423a7bcc56125d9045e01b81169a37161c68d48ab8ac222aa343c56b0d0d07a62ea81e8999f1604a264c4786da333a1adc5dd06b509be3188c4684270e2c13741eb83d6084a662d3531989058e367816298c30eb46304321875a0c82679c2b719e53dde2bc92669eeb0daca1b4cd3866e334a32ac3310ca909ce028827285eb014417a4487875e121a667c37b199d3d16910827c9e7f4b5c3f34c258a3e3092797c4b309b5307660e85909e5b0e8431c928a9e4b1b3c9ed428d91860a348424eeb8c9a3daa767cf471e5a11247b14ec78b0a0a2e252859e802f005c1454eaf8aba370a723c32505924f9207bc387075215d461483c901ee41e271bc5531a190a2e71b8e47051638e2672c38719c93a961c6845c9d470d0c5ee4e91870e15740e44e878aca4602740c8951cf74b743c64e778f1a41bca1f4d7b8cd635ea406c479101939be2518d629c5704dc9a646e987561ba2713c6f717c938962b191809c2b088c11d8fc89027155c33b850f1025383e87394509be31a4c2b092589aab1d3c400426784ca380c6aa82671be1373e2a891d89b9342341e34dc18a3e4cba69bc1711a6d36d61c38d8699eb0e1c67a4cb3918632cc8424ce78a32339a6c3c5750aa60f1c6e1878d0f26026483a878b03ae164c060848d0239360683e930e9aff15d428f8d7d8aa216426bdc13720fd35de28e94749aeb15cc3774d71813a071228dc51b19cd35b632680cf25f11d563aa92549ad70e2c12687889acf164487494448c77151c31d4d659c2a360c1138e0e87cf0f9c6b28fb1044e373a2dfce7b1d0208bc74345b79ef208bc7ce41f39f4608bc7bf41f18b7e16dc0f981f10c1e456a6b2c2390446371a6b1c563252509b6767826d1de6089c76e4d6182ca4e52284cea50a123e5a3dfc35f0f7d35761c693b49ab7127c2d2426784ce37d26abc6c71ea5345668a83ca84cb355476f82651e0d355613582691da1354e345920a9aa317ec8f34d4f89262a6a6a6d477126d31261a98c489a97244c24989dc9a93162490f89d49a8b0ab444282a69a8734ec4ce4d418926290a69fc923091e248269dc013001202e269cc3bb261534de28792b89007200c0ea4d358ac20fdc87c854109b534ce2ae809f1b8534be2ab87849a5b3c8478b86bb1e3134a61d382b327f1349e1de88068c43096c3104d2382d6145498b41df877a037c0ef462d870618b240ec2b310391f1e33e87c69a3f085488583cc821b1ce40864d1d8a2a164268dc4b702fe141268cc515119d345689b85909a230eac1a286e9a562418c2d1447588ea11dc3c2882b0dd1343ea368ceb180534361c3809d1eea5112451c253054e42c4451827897ff0e1c5ff4bfd89ba2ff426c4d098c9a49fa38cd0971689043e38c810e9a0741d482d4cff8b0a201c00881e299fb1d3c83e909299f30e1c1a28cf5a6be377a5fbc559028e2fda386c16b0e1933c690284e3085133be040807b004533ae046803d00210c361608cad26290b4630b86010b9104a6094830d05a21d0c0b94ce78a9a1642027cca7009e1f82671c58323fd17960208c870802179437340118022420266dc011282907de00881f6986700446194cd980223542665c01119950c5e0088316999f004466741f5802207d2442c01111090606008818099a300448844cc380224cc265fc01125a116ae00885aa98ef00448bc4815802244fa2e4c0110b91008e0088022901b203440a4c0d9e6e1b1c79c47138aa215cc3894c098a7a150c6a194828da31b4429a86cf0a861a4432185e509b52f3e321918f09b523ee5928a6f0c522c4247ac05118ed234e5ca864d15d50f3624983cc91770ea41c3855303961d3c6c08d46915712bc26c48a7808e2fd490691248163004405580b0914700442f1888481130044044800e8e8b00343a2444f9146113c71384491c49113e226844f2049228e81e8e2b089640a244cd43510ee36a41168ef290ef091c1178d9a8e0715d42c987f10f2a0e2c381485f86aa0f1a2ccd09720e24502010c33b0b85007e16183ca8023004400f8cd88023166400f88fb00423034469848d0b261f9c837943f0fe21e5400886bf0b45004600f8011003111ce09b84728fff13c479b42218582270a010c8770042154c11089430fce41bc45585990442154c3ff89430fd21d3c668905c87d3154c1f2c9430fce41bc97242218ffe06fc2cc83870042144c11086cf0ad2217c5e7909d0d1604dc2c38899279a4172110c22107ca0fa45ec88f4912b0e1ca3747ff803e23ec2a98221181216641d587ff11451f3e34f929e88ff15e4255854d0b1a1f9c83787cf0dd211fc279487d813e4e8a110c22110ef007c47d486d9e8e32fc79a48638aa6250a429c51f068a170e2a985c29097037c1de910490730ef492647a5a632466c146912e8b8f161c42b45c3928616f63f887950b470e1c4d24599802222ea0cecf15033a39c21f1c5350a7a168a00cc6fd1eb1005e0608cda8023005c008801f11f600643d283e30b31006600f88fb0ae6154c00c8592802f005c42545b586a6072a00bc01f11f6005c110c8530aa64cbc45340198fce41bc6614017802e1a844534017802e004443e85bd00320ee41298cb68033))) (q (q (ReplayFast.packedGroup 6 0x22544544837906e3a1c42648358d5a3a9a239c47310691ad61fb901f0cd60c4ca3286230d6a4512239c4730ac24604423853b051621c42af88b8908f4684239c55f108e14ec1d5828b117222f42be887508e6239ca058331114111ce29d88d710aa4b84a05817b08e522f629d83ab07120f841ef87c10f0a1e3440d882b078e1b6435c92e291730eac1f083df0af21e148494847908e14ec1d58389068a4ea41e348ad81324e0a423c53b0756211c1a28d3328160dd42af8c69118e239c311809919c1211e29d88470abe49e41f083df210e1e343e0857d11ad211e2af853b068a21161d5838917fe35ec6e44835851620dc2c288350d26211241ac55f0a760f841ef87fb10361f042be88428a7714ec3db88b9109234e429d88ad109a1614349884511da143c28e884717da20d2456c8490b0a22e42528693117a22b42be857911ae236428e8bed10a922b645c88491a72161425288fd072a22b245ec849117234e447e88490b0a129434988bd0afa23b446b48bd872a12944248585115b1a4c8464869a12e15f4934485d8e9e4d9229dc8690a7622b447e8395109222f44c5857911e623b45f6851d10b923b62af83db07c249c433b9164917b21242c2869311d922b643488bd116215f429d83db07c20f7c2af87c10f5a42744568491207942761458e2510cd40f604f845291c31a2c83f4869917234e4424c28b10e914ee145848d093e22e447088d107b60f741ef8875180603042ae809f08a61eb43da857d0909132e1ed83df222e1574434428b8996427437988b909960a2c46888490b021594460919f11e64b5481e8387105614ec822855911d921261458848a13b0a2c2d28849893e23423dbc4a510910a2e84e858309961edc2b2828b109142762c088f325aa428c4155087868a168a3dbc0f1088616041ee83df210e427447084850f6e428e2ae9044a13b03144705099a432114a849c82b2561423e1c488828f8741d43b0878d1062220c35f92e28997132c47e858107c20f7c2af87c10f0a206c41587c3211142364c588eca10f238446884911091262e1f083df0aae1f044c548c18ac644323e2c083036d1f0e35b8bc8899723f43e284cb0b02421c246849f094a157c1f083df0a5a1f0c3ab8717211a23049b28842a11b0f741ef8485018a2122843d1a111e5132e4768581099542061ed83e10cee155c8b287faa0f304dc0db44cb8aae132a3e2c57b07c20f7434f84f30fa620b496a44cb87b60f841ef867709961f12597cb2f018e030c5214b2f95be031450645b7965e16da138c27105e941c666581e69ec3147c4e547bf875609341c287be996b00fc011428da0ea41bc14645279ec2149c65a506d9e7a43a475248ff8ab623fa822c3df07c21e1281ec74f0f1e22543a6906f07564ac45a75029870605049af81c4a03f159c6899089026e208c9ac8f9a9fdf0cc419b832b136131562b286e6900b201462a4fe580b646dc8d9879c9fc700f49e0815a9edb154493b92da9ed30eac1c494570aa20f1c35f86c524de50fa7b2c5730b253d861da84931eaf19348984f3d8a9e23fa798c3852879393e06f82aa99d7044436b41f183e233aa677c1f119dd0b460f882d099ff07c467f4d0f83e2343a058c1f1016100460f8801099b707c466d4cd983e23362665c1f11995058e0f88162814f07c4053418183e20602668c1f119a1330e0f88cc2997f07c465f45ab83e216aa40ac1f1102917260f885c8804707c4011473d8e7a08b411c8e4e9e43139c7f24d95832a067c6ca4f0d8942048a132c26528893be625281229dcb15947634ea78d4600c274ec4c30f19315662a8df8900b313462a88049cf3124c89d4e4b8d4200c2704c69f006137363fd881b20de4ba26d8d26f25a9302e1de8f248e4f066c0cb8da68e43138ca10471f8ad61b9a384c69f2562145c6e646eb83fe07da34ac2ff0d290b1602980870e11090e01f917e806300c47b08f0d048e08ec1228db11dca3c841ec8f6d00623fbc7b041db8dbe1c9a018c0311df240a47ab81db1cf2485c12141db83b636c437582c50bee3da40ed8db1083e3cf40188ef90e3e3cc423b901f0f461e6c7048ea684873c84910907083b700c4822404d80ca076c9f04031806247b46d88f0d01f24dfc7254031a3da36c49028e9d009a1c7c7988f65048639e401880750e421e6c60593391ed93d968f68db1048639e40c892051d39090e2fe8243249236c2704c44908963d940248e088487090c90b906d1dc9090e8f682431b611c7e7f18f610e3e10946d84fe39fc63b9411d8f0c8e3f1c7c81e8f6120da3b9490b82439e42090c78650718d8a3db2836c2391e1940f67f182411dc940a68148ee49fdf1b047ab4f4b8bd2485238fc71f1e19076e07481db28711c7e38f8f611e963b947f1c0471eae1b043638f6d1fc63c827a5c71f04763d8238fcfef1e9640f472580551e1a39e407e8479080610946d88f57005208b40cf8ef900ea1c7c8ae8407240a151a81ed03d00ba019c6d890459df208b4786503d9e1a10946d891b9045a3be27a5c4211e9540a61118f0c9fdf105c79e46eb884e3d2a29dc53b0a7245143758c9e899f15640a384ce9fd3127c9734fe385f648427e9c00d001206227e2c137039908c61188ed89f6f0e1c89c4fb1867630727d7c32517fd064e2a983a90aea147c2c893170fd2) (ReplayFast.packedGroup 6 0x40c72951b5828e2ffa8d9c573281d302e1298c0a96b73a94a27814716b51ae635c943e98ef31dc056802281a7034c487814112a5460e4b9848f12d545e6218842b0bb610028bbc975091e25b28b7c065221d45a62ba940695b3030c0628ad8a2cf18748afc093088126be4d78fef9fde457a8b2c519158d26be7f789aea28b44348a249af868a0cec4d7515f93760d0457a51458dfe320289fc2d90b7644aa89dc51912b544de9dd8950a25b4eec4a54d5987561f9c6ac87f0a24b16644ba511f8a62483a31bc5190a3e243a318c6370c62172263bcc77004504360868594a21b124c24a8b82a1db14645734ab58dde43b432692db1569442e1d59109876a4802838c3bd20e131de63b88189e7b3cf41e68b82a1db4b6c59450a387564e5c96d8af882fb05f485150e78a322d92613c6fd184d276628f851913b1438622085c10b721aaa85dc0f716d507961b6935318ed05fe2c383bd03ca078c0bf8ccaa173124c24a8b58946314645184a39892a28e2630c6a118c142ce19a929aa14705dc011509da5b61a84195926ca13731dc1bf4963891e258a849c35d13b9423684b89dca10301a401150798d42460c96d50778b020c9a832c9e11e8132b61a28cad23b941161ac801c90cb2194153503d93c23d620b9c17306170c2c0034e37875638da811c6350c5e172280fd1af11292cb63508b2c9f37431c16c4ea78d5a00c474fc6a1169d3a1e15f8aa099ab15cc66a4dc98c92191c6e44e65a71e46a43fc85fd052138c6940882c9c4b0e340e5418d80be0632707cd3b22f5379e3118f7a920b0e9c4824dc9858a473a6bec43b0fb535ee7b68aba997b290465e931f0cd6188c24683129a4f1d3c6f34d218d42522247fd37526c9217647f885d0fd1313662689f88ffb15f471447d99c621e3a162c7fd0fb108ce11982c4809f08cc027466f846619ba670c233272507ae11981ea800f08cc003470f84661c3a380c2330e011f6611987d88fb708cc3ed45ad846616b2626c215152d20164028c4c98d3108426c4c6783323a7a617c8c3246e042260ec4290c0a319a4c5c55f182524161d28aba91fb191471448bb9a2e0622435c8d31ed50d76435835c81ef124c29340f5917603dc07a8103281123e61dc934891e7278478148ed8a3e2412473c51f2645239686087e891c31a8451248b5a612086c0358ea891630ef469381e302ea332a450c64d091e49fa44fd3ff10452196097886491230d1460e488d87560e1484b82b320c9219e93990e719cd2196035818890a3123c427c64d268d210e2c9883f8fe21e549dd483d8f1a1f9c40d83c70e8735f43628dce8e0b0ea4159907722810c561db907520de0c543c1453b87124974831946e87c342fc1f088c28a5b157c3a6881b185e2202239c6f325450c462ae83b71d5e0c44a1643e1846619e40299245214a344c4118125028a417c0b987e10e0a1d0a1efc56701620ffc7cd428981824c9a119c3e107be0a2499b882b04661d6c84285730aa61fa42c988c308fa4b6c44f423388e608cc14483e107be4cdc415852d17da4b6c432452d8512154c1f083df266e1fa4415945125b62282239c47305120f841ef93371056213a239c2890ae6154c1f083df0a3e3992119c2890ae6154c1f083df1cca08cc239851f10a108ce1198473051215cc2a983e107be4cdc3f485930eb620ac4339085118611f44584473851215cc2a983e107be4cdc732878f10560e1c1d5943f0d7e0f1a119c2890aa60f841ef93370fd21e3c1198473079a20fc44a883c88e708cc14485730aa60f841ef93370fd2164c29687570f1e22c41c383ab285a0f2408188428467238414485730aa60f841ef93370fd2164c246853b08e6223406f823288e70a242a9853b08e6239444885c71169239614483b107c20f7c2968757266e1e3c1c383c720ba0c8c09b8bd491c30a241f083df266e1e3c4588895113d236617d90668a5b0a242a983e107be15cc2964289851223e2334c38702e215ec40144b5896a19a230cc61921d9235e40a8bb091ab1adc36c48d182820d0484d48978776161c44b88e8918f12849c148bd89d6408a45cc5870302079a454c38328dd213e96d884e90d71c5c4179096890f121c3c0886a912f07c40f14879871251ba43ac0db01ae008a438c5511c1e4362437c6fb135121ae4168bc890d3128c8c04855a10a11f446148498aca1bcc2d04847a0fa1d3c6538d7b211121162c191ac906f334401183ff09b5208634590aa8f6f348441547ab8abe211229dc3e107be21a2268c3311a65132e356803088e70f841ef857924d22eca1eec13711c10f6e3c693ba8517467c8c685a485130a2c144886b051211cc252853b07b60f842c284cb0d26239446b855721021fec33b850f0a3a208446c83dd10a90a263db82890f550f763e5808302f641e4268428988e6161442b853b07ba0f7c1d5857d106e225c84b864d105a20bc41987810e2e1e5424580c11052059445486a106620c6c18e835505120f1241bc57d08e6161442b855f208a20ac84b925f11191eae3db828b10f215f429d83ab08e6129414583e107be157c3c287ab1056208c95887fb10e2468443747b7851621d4265c5651d8e11ce29d8473091a127c3db84cb11a111ce42484730516211c41b484d87fa4cd2423ce870a7611cc4238e2511a9211e88b874f0f1e)) (q (ReplayFast.packedGroup 6 0x3e92216c4e30bfa10b2238c0b5003a0e647e193ad220e017498d847126824bc49c85107803a02d49d68b2f1c993f0e7e180eb016a4f121fdc3fb08593f0e05a8fc29f37463c99a4cd78aa637024dfcca30c1d1ac62b8929488e34544358827884af4b6c4df41e584ae335a05ac589003a079405a847118834c0c12993cb0de911c600e81e5004a02d49818bed0772094c2c4847127de45ac64091731f363102238d1851196180c92484a701f502d6238801d03ca16248c490df016a48240bf90b7a312437c12983b922e602d41cc827b0dea43146df820898ef4fbc8bf8c8088e300740f2858918ee482401283b904a60e64253847127de0d3c17a936098ef0794012862f803a23a4070817f0b0e0ee40f182530732162437a84a70d9e3c94121862f0c6a12bc27c93cf2576441c21546e1801a44fa121c2530732090a317c6e10c5e490a620c3b904a63c9437a4a4984a606fc0bf80b51f660d3a39cc065222111c68c28c4101f5009600180250c4625a2115c67d1491079600e81e517da03ac1158589094e1bd485584712406456c44c8039242201ec7d58c7683cb00741cc873901d64f5c0e881bf0b0e0eec67690cd03ca0f4c7d9c2f504f130be9f5915a8e730074474822b0b12129c37a9203215618e424683991f660f4c7c6836d01324f2c83990b700e230bc39c50b78bd6276407b90ec9f6712341a782fb20e6456c13e8427013217ac4ec8c2f01ee01cc4d544718ad642ac31c841b084247547d991d10a0e11c40bb90b6979712bc5e5422b803a08ac075858707762fb48f7948ca28b065c760513b8bae4e12651c40d0bf2141a115c01d11d208ac2498ca2994b14bc8d84ca3965e329456f422b994603ec780803518ca3bbc1158f15079e322c111822f1db23d0c2ee8271041144de96790fb08611ce659787389e8b18e47a290aaa25b10c421585db22c5439e6d28f01045a3bba295c0930a5543361dd8bed069e0f4a851c5b3219940361a4938c8e73165439c81089fd718148754fad807600dc26d4e4980be018c95049ff941e4c3c4ff4b0b8926125458540f99c923c2c07c8dae979f2f3c26e4f85a34e34ec8064c2f931227640628c2e8487437c121827a8b6f16dc7c28fad04523faa570c0c315c141467a78ef1045e3c0a806d3c103053f0e9d6801c9f6b00eca024f4d9db23d3411f82251f853d3680682291f693cf64f189eb276e26da640c25307324aac86f418b8316363c6cf81a11b4d2d8e5b18a0c8ecb16bc3b245458a8a3202383c75b20ea1d3c83e87e70e0d2b860628ae08e7f070439f4f33a47e09f273bc3b9073246144658e77218e431463591569cef0ee4129899d230a00547cd4c818a864f3c1bf4b6381ee290a41fc49515ad1c6e38d87f085ff517c17f9102803b20fc4b287f3003a39dc3cb8b63190139de3f9883f1eb214645b94e53819e45a2640c7f30b1220fc85c8c809aa7164426187e699b7146c8748bba97ef15a46a948a5885200ec218483f8fe62fdc232801d107e22947ac85730a32314489d853b12f122963f98bf7003a20fc4524c5182aa32a2452c44305b609747ac86370a322ec41fb88a5195130ee8d3914a97ef20fc2c486fd17ed309e1c3834518452fde2c484a723063d325ecc6050bf210c25c8c14f193d2dd6257850100da46b255bc387113d20fe41f801d156e20845b1c443095e12e400e82db04ba162437f8b62914b0bfc79988a51dcd2d8e5d883f71e66229464f82ff1dcd2ade41f801d0b121bf43cb9144907f20fc2498553070e0b0ca1e4883870e220a557d2db1681220ea378ab6907f154c2c486fd107e11945c7851912861fa483e87fb173520fe1c385531e7a1fa461d8b828d734b6c5a545278ad6336a00ec01d0a4e2592294c6b926f5149e2948527003a162441f945311061fc43ca88a92259220e2b88553182e25aa41fc529003a20fa242c571086e123c242483fa73625fa293c527003a154c4a883831f0620fc2b9892311061e3c3c9874f0f1641742c981371952460a41fc01d12a2149c2578573179a24348ce869b1cee44da293c01d0a4e14a441f857119ce25da294c01d12a9149e4b7895126f61d3c3c78f83208a4e5a00ec01d0a4e14a45578b6b0aa60f343f4874f1d4a513c09b8ca91a3e28b25adc13719512abe29484af0a4e00745578553079a1fa43a7907d1d4a513c4008137195227245ec919d0c0a42945b1856909ba1a0c3554aaf803a2daa35cc74f0fd2339a294c527003a16242948553079a1fa43a7907d26f62d6c852945316e914a65b2854d26f61d3c3f490e70b2219f42948bf68a4f007458184930ae2154c2c987e720de4b6c57a401d8a4e1ae400e8aaf0e9e1e3c9dd4aafa0ba04dc654910c803b154c24a84930676394c557874f0f1e4e5c1ac801d171d2abe2c4937b1702514c5c8489f8576314235cc5270b87124c58b45278aa6227c1e687e90fe21d3c3ca911720ba04dc2938ca92146225457b4527a36e154c44f83cd0fd21d3ca168099222e1fc43ca87e720de16242e185270a32514c613452787422c34293863921622aba2e1c5890df2190c8e185190b861ae482851c39ed22c728dbc553214715cc421489f8aa615cc2c987e70fe241bc3ca90a28c3349c428c889e82c718640b1479997621e6465440f58aa603d285bc0b518ed394e86c90b71046) (q (ReplayFast.packedGroup 6 0x44342b9854f1a463fa428a854f0b1a1f9c8378bb31a4628a2886c0a30a9e147c525933b169d44262a787a69cf72ecc73d510581be2da40ef4f698d5a3822691c3b71a4539ee95e8a0091cf1a7c913452d8f1a14b44e148d587120eac2b994571ed220f43c7906f20fa2354a1f410d9cf651ba039c073057e0432051c0a3109e2752051c0a3220a213c2e38573002e239a883c96b262a2a4a473c96b11ce2a4a882c84f147a045459e43e1a14a206c83a83e0a0930edc8b44c19a20a32fc1d090c7114527fe2b8887d98321ca2427c9ff1aa6213c4ff887c909f27fc824854f109d412600b89369eaf459c7ab844093ff27fc2c38857014527fe82489ff1319439e2c493bca137274444a89c4a09327fc824909b0fcd42de4f593e313a1426e0518cb3a0de2f2434d8cb2a0f32fa44cf50498aea153c808cd490b2518a64fe862914a121f600b8589017621f2659d06f20ea42fc6598165202140a605289169fd3123c5214f5784b60aa26dfc0d901ba008a538c895145127fe53889ff0b121bf465dc35128063c8a4ffc5890dfa27fc1a88f230fce41d485f819b1eb10cf619e919894e329c42a7851f18c74cbc5144a7194e2028a5e1cd171b7e188c31a800318c629e465f80dd1a892d1e2ba8bcc94e315d41dc89ff0fce1fa483a8f730e9e450c1298fa893ff15d42a78cba934f047c09080350179263e1d6820d27ed261e2478a708fd7123c66a47a7891e307a3cfc495128d1ae61da93de834f1e7c3ed40a381462b5c2a983b5170619348988c431a91028e05181a7091e153c35c89df1b822d1a35cc6b90a3e123c3f6882b04ad1ae62b9854f0f4e1642358c51f0a322662093c57121d21ca2051c6b90146283409388e90182028c35c81a70b121bd43588217072e147c4d347b58c9a290a051c6b9034e049c3da80a311d2030428f86b08147139428f898f0146261a3dac6b9034e049c2ca85890dea1fac9d687b48d7315d42a785930fce41bc0e78f57022a147c35c49878a3e261a4d3c5950fd241f44ff89a7073243324d3c5950fd21d3c5f489a71786294a3f5c54f0fd5187e30f84409f532fa453d4f65829e055c01147eb8fd6335450047eba44e1a8451441a78fd6069a426c11516891fae247854f1a921c6628f932f1689069e0d380170a9e15cc3f585930a3e1c623f5c573002e16543da8947264629823dac7e90e9e1f9c837909717d22a6a38cc7e90e9e1f9c837908d134d1ae638c8fa8834f069c7ab851f0b2a1f9c2a7906f1f523c0c84b828d1485069e09385890776161c47481e30182035c0b2846903020c8c358851f034d187e30f837e834f16543f387eb20de1d2c0d381370f6a050c35c47b58ad22132358c54f0d621f9c7b246b1a0de1ed412b91870d613d5e7ab89dd0fce3ece2b887289f5328347b0d33b157d3d5e837908d1355305e24a8912910b42e444246e180121b82450c3b511411cf61d890788cd30ebc3344339867240a2394c54f182d18be39e8728856b0ad4078862e8d63123c35848d1871a23426a9d10d230520d627288349a870fdc7f44ceb802e3a9a2e9c05d19d50fd62e983f4804b03c40124c8ba412094c1dc837907323eca23ac57d08e9200e1d4880288ff143423f4c4f9856313a3d2c3870f4922462a883890a3e2242620c5531f51049e09388531881163e197858e824f352409347a7872a1e9c3f44c778ae2147c6a94c438a3e44ba620c127186b2d8455ac48f16d5281e5f48a8093a715c450349698ae2290a441c3b31ca5213e2b98c348eab09343aa46198646349a2dec3a712d1049e09385bd0c322b442b885530b261fc43ca88828c3318644e98553109d269e5f4899092d30acc4e145bd8a9e049c4b48ab5134e15cc2de8592956b18644ee4969824e153c2b88c170e2221464d585bd868a16f2388c54f10a118661d3851f068a16543f883871885163e1c39378824f049c2c78ac316b215c42a987108b1f153c0938619158a147c2b8858f0fce41bc55a47118a3e307a30cc1270a3e153c4b48571183d049e4e589a31392153c1da8f56814710dc2b8854f0c32305c3f387e90f821d3c83e87e1194e436484480a3024e05243368711095920761c2881c8eab0e441648754983f0ed4326887b0ddd2ad62b99109156929c628f8cd494934b6c4ca42b5959a0ad4544496996523d84997496392ce18a4499488592c62582317cc1f05822982270c0ff1b3d02d634584e0803b0e345384017803a005c95180b5002e00742c48c41003a005c05a930317da31dc1dc8399230a232c86290c7110a228c4b48a48816b007400b83b9016a0e642c490491a7a18bc85b82530b12129c8c18c8b05ea09e47078d42a093007400b834f241129261dc82530732437c61593c326d518be0df801d002e0ee41cc8a490c5d3f0e99789069a4f41f46934c2f985e22627a2cbf92091005e00e8f4517da03ac90180169e8b3d1405a8f590a3e244a7c5c2411f153eb601d84009e8b480c84d8fc30b121bd405a801d073222647d68687231232a430790731e8a00f434c8ca29f5b16247d6509b816a18dc7788fc3a3de005a778cf031de208b46d34fad894e460c8734e499c923eb262cc51f18b13eb67d680849a4f4a9469346658cca426a00bc0b501da005c4a341e583ca194a238c1991e8102d600e80b5254611c27d2c2470472) (ReplayFast.packedGroup 6 0x1c3603581ba86f315a44e6400d8426156c1bc800d0e191d1e5a9847316451c362ad83110cdf1b845f6866e8dc329345778b5320ee2c8a2adc21328a6156a006c25307723204792800d0dc20b6486382908e134c9c7d588748de30eac67c45ad8ed606d2243c3b70d3e1c321aac61d22ad0cce1c5824d0b590c76a2180bd19a2425218dc0d926650b9e8d785a2859715648da42b182da1d1a109c21316f60b2c173834926062bbc5a983350d420ac45268bed172e03b4356901c85632d4c1098b7b05960b9c350930315de2a9415883b50b020c6c94e86f086372d4c577929d18c10b9e1658aa504262dec4f48b5306660ec435082e715de0ee408a8a4d220a215c2e381df049615b45d281650dda4e5428b8709105620b41aa91090ed21e04255831d174208bc11490f720e50b9e1588b5307621a845cb857d0c9a351a165cb23154a084c5bd848727ce0cfc5a982c90efe2bbc1658a4d17da077c6b08ba485970b241d886a1067e0e2c47b858117921e24415882d04a2093c3bb878105ce0b9418d83190cf6015c108c21105951dfe16486a10efe42ca5a6c3b925851dfe35c877e890f2c8c4f48aa507162d4c350848715de09345cb857d0f11121e7c48ba50b8e121c5264abd9d424814727433986520ce2558c24d0afa11ca3a3c1410a2e334c3518577119a422c3a348fd89420c4a38ecabd11de2ac219cc34115fd0cb61aa871c84272a9447e8b4d149a0ef45a9838504264c945d282bd065a453a109cb5307560f044f4832f04262c8c67a93671741084e5a989e9065e0b2410983ab070a421c19c878d04be1e0a5a6cb5306622a945a9838527910f0e67a8ba084270e941c283c304261e3a47ecaa515de22345cb47cd8d162ec21cfc25b21a5084e0a082c9042509ae1cf8f8684c330043e690b6827b04f40b942138eee1d3c0e282e505d209ac13082128a4f18cc293485f8aba357227ac4f522664fea3dbc08303751dd63ba8e4685ab0dcc16a8d448cdf1ab45a680308b5b19347bb4129a0de1e0c5e4869d0251156e2ad8b88859733842d6866f05960b9a2adcb7b18320c4442f88fd175629342ad88c521262e945a98d310f6e2eca849c2532125217e42f88fd98321bec47e50e5815232fc0be8077037530665bd831121ca306489350e5870e2bbc15b90e4a24f449c552514f8756453a893c3ab1d4543961d58b53066249aa60cc85f1832293247ecaef01da3bac5cb485f870e2d4c2c0885f066223f285bc38d273d42a692992b51801426e9969126a1270ef48824c1983be0ef406f817502f23062723c1471c8d052e0a581510045391e33e8e468cd30cc433441ef83da07bc3c1507986564a6280fc1650fa315e434f92ef21ca49ca276c5790d3e1f44977448b89da122a7a3cc01256a495279ec4c103993a469a8913c9af31f246004d4798c21bc22aad25509561552143c6a1065611cc164828698c320bc3b7882d0f02318267ec56109b933ce9e8908e90bf16041d486a10662306c97180c1105a20cc15587810f2a082c42f83188f5733cc3c683a7056e1eaa4e4c39519f91b7633b86dc8f7f0cb44e347ab865a0f0a146c3ab0e9a1d3c1468d468c7f0acc19282c90f7d186e6bc92e286230c444f44473871a1e22188c3110f56186c23989ab0de64eb44e4898c8c3704d45f985df0c460e6c367863f0c3627544cf8e51135609341da907907221d3483a8783058e000c1bf83bb13ba45044c64e518de64a126b4c55d28591eae3d589ab21361e34837908c8f5735a43d589d49b1b1a8480f4d69a4a226344e293c72135275e01890a91eaa1aec7af49cd87421b9c83991ba85d70bac8dd49b1939a051c4d849bb886617ec21547ed866a26ea188c9e913aa0c443f689eb0dc6267a3f6c9d50fda27ac4899365013e1d3472890750c4635a44c68c030486275a6b4c9130536326c4d547ed93aa27ac2528d69135603b44ee90970c9a20ac3f68f469ad3494414d898c809f049402749d7a12626aa4e4c59913b926160b288448623275418887ab93a2244c4e283ab09a10c4618889d113d627a44e2925113561eac4f383078d4e0adc18347ab93d649444d589d113ba156c2be8437212e20ac3a7907d108e1e1474891d90982278a188c985131a0c444c689c52346279a188c7ab138a27ac2ad89d113ba0e2437183110b3235a44cf80991356363485b47ab938a27ac4f489d1136e3cf419287aa930b275c4e489bd130a160429d48cd86522334609508b8a4a422a41fc83f1281345628f83451a2945ae28a857307621a9c884852510b134762a980a30f962e1c68e87e720de2ecc59e487f875e1a8c43f5109976605b4884516984b2008a8b3c03d289523360a088cc855f1d343a882af0f81454615d897e9a3b15bc68e514d856a4532639d4631745220e2478882930f0e741298c731f2d1f2e4298986855f1f2c157514397d224ba89fc871159d0d4e1a9845ca2131a9c96f4987930e44348848495227e3462884d10d221215cc28a854f0b1a44fe3f3906f17662572884c5730a2a153c2c687e720de1fa43a79108a21b028c753510988ba0d4c9584987930e443488485150ade153c2c887e720de2ecc59851098a2a15bc2a785910fce41bc5d9854f0b221fa43a78b451f52442489f8abe930f028c4c3513f8776094c88249878a9e2e544c38b4ea21b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244645f86cf037e2442431c15110c5299e68e89aa90c726ac53a8a6715561f9c837886319d52aae68c8aea94eb005c533c51f128e1be42ca87e90e9e4ca453047cb936e1f2c5884a5b8b764db252aca6f162244f4592415182a2295452d8b1701da19345f68b210a261a7c356904c94b705444db8cd7160129560a88221160d199e33382d894a7027c04e8a6694774c845814a27927633aa50cc54123bd282e3f088810132379a4eac9eb13c619dc520899e939f4c8c6a749cd892626b65c792791735263e5549279153d25e64bf8bbb12ed25be4bf8cdb12ed1c66991899e89e74c8c54a415184421c64279937d0b121bf407681510d5a24f649e9055128b19345b5493d8d3e2cb223fc5530956143423a847e89e71c64110937d09e524ee2a983e489e742ec4b2447588ea13ca49ccceb126b154c41b46b397b21aca471c69f11c5239e19b92d88e33239c2a982210e3224e449a89d10ae2425c418878b20220eec84b882f0ede19342c48303133e263c4e24303a15618e4181945a92731c64110893513a20eec1cb8589269124d62a98c768e3327742a987188a370e4466694750e9e05943f481e30ada146a488c587063e23a40ab814f10e9240e6e08a7491cf239c07b83b50c9a316448948e793ba147c2b985530b22239c2b9932312e5239e3f38a9b20de214695e8cea844321441108ab290a30f042c486fd044203b47758b168dc30cc437043e58a26239a1efc0db01ae34ac66883df10e9088611083e510a2054445fc6ad1a4200c2428c3c10b121bf445f879715ce146442848bf8aa6214c46a89ac90c72ecc55f485190a2218a1f2c3e504410c7e2b5831e87cb0f940a888138d5a1da638e80308e13144c3f543e5878216241f286fd0f2e1c240518d1d13c2154c913869f13cd1c7634f8e9e8e130f941e085890dfa119442983e987d2267a1f2c55311aa0f9218fc68b20e612bc18f90f48987128435a425584aa20621f2c387074e27ac5cd864d07c9054638481510e1205ec03e81b687d322344ee43e58aa615cc8978e291aea0684680422187d20f9449d83ab098608845298ceb1f3a20c43c5871d2505130e1f483e50f1a41bc96d8aaa87cb0fa41f287690986214c48144c38aa6204c2618ea69027154c5fb89450a324cbc49e476987d20f9440b894887cb0fa41f28e3714b60eac249855310821a8452a46f989262b7a1f4c3e90df2254484b88310f16154c446945119d624aa37cc3e9070e1da444f8ceb0f26144c3c588ce8dc31a8c40943e9917e1be41f283e8898725e4a2843e987d2154c1d386e10ae61d1c2c882b30fce130c49946e18a2614647538bf712690fa6370801712223a9c2b783e8926b25bc44689348dc30e9c1e08553139a24e442986e0927315cc49c49cd8b124d9c31b43e5802e3a9c2b7855312860f924bcc7e720de3e724a1c5131d4d24e689c8d15070a240245fc8bf127233aa135c56b0c7209aa477c49513a922fe37c88bf05760e9c477855305760e9c4a185730e8d250e15d83a70a320e1c83085731cf22a52477cbf71d4e15bc47748bf917e1be249cc56f05760e9c477c5130e8d22fe1e0858926ce154c45f87f10f2a2ada45fc3cd13b2250a41bd451274e1f9a37cc6f9102e154c1d38975070e15c441b893919d6144c8a89138906f0e1c1d382b327f244e4672896d0a26146409b8ea7195225e240bc55111a91be61e085890df24ee23bfc6a717661f5440b47698aa60e1c830889f0f261e2c1e68a688e8f154c7db471d89262ab2370c2bb1fe919be1d992ac86eb157c2968375274a370a11ac567106d08a61148dbb1f4608d47bf42298cde08a41208dc68cdf3f241138ddc8c6b324c5db824118e9180e7a88dab033e39d2297c065224617ba19ace731cc606646c742eb801622fa109c07f00f2008a097cf2d06da0e841e9400d84260034097821328a6003610983a10d9e0cd431a81bf001a094c41c80df077a302c53c88a3054e345c0578cbf0c0601ac811907105d614bca20400d8c6a003445a93b101da3bdc5a9820d15dd0f0e73f8d951cce06646c8400d866a1bf43cb800d031e273c33783b507862d7c5b8855d02862ffc5bd466f95962b946508cf48c6b00345a981151499156e5bd82b715dd0ce61d58cf4866b084c19c833504a606fc41c8c0b03be431c9ab4335801a0cd42ad8afe866b003419a83390772084c129863511de293231acb3b144e15747b993f286730ce4591455b822a286219cc213066a00341d0855b219a0ce431a871d141518d65a9838d051e23bc3a693f51475156e0068ba51f122d4a0acc00902b10cd65bd800d07562e2442f8b2284ef06ec17e81b6801b156c13b800c86070bec2344277842604be31c80b304fa42ac7c683d91e190036109855b062200349d692a307ae0d24370400d8426156c188800d26060d24834836b06da0e8c1dd8bb501da04bc833921d16a629345cb8aef171210dc32680cf066a1ee480d8449200504be1d086350dbe4aec181827701da2d4c5268b9715de2e2421b864d019e0cd43dc8e210896400a006c2130742156c188800d015e04bc3378253077209ec104873f8b5e431465b466f825e084c05780a907421b849898bed19b22e4c0f1852f0dce46ec1258746825f084c1d086cf0c4609d4001866f07723c9473b80dd022232fc39f812f036d) (ReplayFast.packedGroup 6 0x18e46274029809613947558fd3229602dc7398dff0052021c068872f0e4601d4116814323f2256a429c2db0e8e0e5c88e476b86e6219218fc2db0e8e0c7c2e38ea6863f44347538ceb05b61d1c18f889101c2038c42980c10c6e21fc2ca87e90e9e41f43b5888312f121fe43f8d4a910701cc4c748539952220c481476b93aa2454938890e863f06fc2c382db0e8e1dac675885311d20384071831f0c6e228c7a0431f8d9e3d9418f4903829e008a451cd4b0ae6273c2a985910fd21d3c49b8ccd12ed214e429889191d21daa429c7cd0ed633ac16d87470c6e161c1de81bf03c634f4781885320a23d3c14e823b05ea3b6a429c427240a3bc212bc7e90e9e1f9c8378257155e15346668902909f0a9c86390c50c02311a3b5c84f112224443b588529097037c1de81bf04a60e7442580b314f2228a488c2db0b8e1d1a430c253073a21823b5c57116ee0eac3b54891909e0b6c3a385c70e21214e5b3885313b518de31b86b126422762427c84f05b61d1c7538589014605fc44886ff1eb2146444189e29123162400b86fd26ce3d64a0086371c6e1ac2441c4af19d121fe4e6857312dd213e28f80198b1200623cfc1711d91149661b817120ea1f9c94194510a4a162c43f4747825e24ec2d647118b121bf4388412f825e3a9a388c797207904be2d68711044204bc221884f06921624983854f1106110c4278bf7171e33745a24711844204bc221884f069205442c493070886213c2a78bf7148e337451447078fd251ca03bc121023e01dc058412f8442224448c85ad0e0e244409781b58b322e0a097c349025e2fdc2a9879f0a320ecc2ba8d730b22033c54d87e90e9e1f9c83a8391288a072404c81b48e0f24642d687070aa6005c388896a8e87013c0ea47118aea34943ad874f220d1c1e0a885ad123222443888c51002e1e7c1d985750e86075c3ad87070e9e44949948aa88e23246444885ad17ee154c3a38710912324642d680a311221544496859913b212bc2b3851f211a2724415492d8aa20ecc2ba8d730b22033c3f3906f168a4cec8464891814624b44f68891104224d2496c92d019e27b444880a313ce24d441584af0d16154c3a791df026e07241c88a9a93db24b406785530aea16443f3906f168a4cec12b492d876615d40eb87611062279c49648918a3e22424f3c51f211924d62cc89d8925b0ecc2a98d728e230ecc86187111ae52406480933b125924661108151126a246451e834917aa128404183010242274e0f881ba9233005c48c49698a32291a48cc9fd1232249a49ac5ad02a2263428f83b50aa61ed489749198ae6350498f4707872a1c1a448c59913bd218e06780c312e91e9608f928d02451d0e5978711819e25ca30cc82b212d0e9e2cc8b6a844308842d683a70c322ddc0c989e7070e15d43a18519173a05540418b4f06624b1c40146198b5a0e9c38887a50c32154c43188d51735218e1c38553076615d48a080cf0eb641d4a04874f091e417409b883d0e8e20fe6548b8a8e8f14643cf4619876615d42a9874726320acc0678b9b0c322a6a3d2c5ad076615d45bf8551072a219c5b98799186a394c5b54711874e16b438887430a321e943cf8bf701451e9628c87cd0f3f16645c747438766154c3d24711874e16b4388851f0a3227445fb8b728e23154c1d98d73019e2daa1d3c151149605441d38a35102e29421d3c1510b5a20fc1d38aab147a1c4452143a7874e1e7c5fb8743148e14644b48746907f054451a479f81461e7c4108a35074e263467c8a468f3f028c3a18a350f9a26346568a468ed7279c4488ba88e8728d415989fc84433a9c00b82208d2f350449345ad83fe2aca28dc74f00590c060418f0c836b04dc0da42998f3e20fa0ffc8630b5a0d241cb82990aa2054428d85750e8624640aa876b20d20dac1d18301060a22fc0ff866b1f5643940dc8f8d02ca188c34b81d48ed70d240aa839720d20dac3b58656923315d41a4839720d20dac1ca8bc510ce20ac9668ab892231624a2c474382a2218c14c85ad0a3615443a18ceb10333cfca28474382a2218c14c85ad0a3615d43a1881914c1224e02781d690331b8c40c894318a22b5a40cd323128d1d0e530839310ce2b9a28dc349072e146c4f68a011a4e20ac4e9925c8a37146c1a4839313a6219c504815517a9146e28d89d312320e4c4338a0914821b8c3358cb9140918661ce83a90aea15442c88c410c321fa22d6c15110c60a642d685750aa2063c4498acd07520e2441e886720ea416c0eb804f0e9e1d5c3c787e9104a1d0c847404f80a6013c0e445ad8aa22354501429990c6054449a8349141a15d414c8ac125b61a8441891a50f160594673930115d10a6614c88bf17ee43b214cc55314cd06d61a4839703aa075c0b280c1036a16b403b807d06e620640fb416f8aea41d48378e5520b6075c8428dc317fe05bc23e8910827b1d3435f8298805b0e44a22809b039200b409e4a758a262baa49ac15114ea28345668aeb075224d2555c58904d529d6579886317ee43b44318bf715ce1534533d32f157d0476059811c922300b4119486382a226ac506851f0aa63d8228dc9ed002e22fa181c54f106d08862c4914d23810546110815106062acc9be8acc8607054411088631566299c5668397077616249a489ab0776162418189110a3e298457383470a35)) (q (ReplayFast.packedGroup 6 0xb40b7831b1b1a00b40b7804b005105be231802d84d600b44b4826b005a0bea09ec3a917d204f45ee41298aea154c6ac859301ea0ea40b781ed062900b601681291b1a2d2a094c02d0a32154c094402d805a12d4014425f96c22fa43a787e9156a164a016c5190aa600a40c783b7265e20dc2ba85530b221fa43a783911ae64c5c02986630059012e981804a825315d42c887e90e9e51141c887e720ea0b6c014818f0752466c98c8c4120b6097c029906f256204a225ad30316e512ce68f8a9a88c7154c29343fb879a27d218dc51914ed0c4e3358cde85ff027c04e89f285ab138c89585fd086107de27181f722550a7e0ef817902ea037c1de807d0e4502d60ef80df077a04643918abd016a0104217426b877a00a4133d325102509968a189608097146454140298096099c2c486ff00520d442a98f230fda23543df404b84ce012c16d874704ca094c79680a30e21099e025826505b61d1c8738d3d07720e7412986cf17850996025872f19d500a6014858905b61d1c0258d1d04ca1bd4951839d06a23c8c1a2851f0aa615d499d859111ca2cca014c58905b61d1c0258d1d04ca1bd416d87470052012c9518cba84cb094c13590ab0c72236469e40a7826e0772025c04b1a3a028c030c72f0d5a392c4e0404b80c2012c16d874704323c3c97e80a704ca099c2598b9084cf1ac415e940084cb01847ac4073937610cc30785d90bae0c4a030c06105b61d1c0258219005201cc0c39059014d086612c80d9087e02ac04b40a78942084c090812301ba02c2039c58904320186025807309421ac44f0802913121624a5282db0e8e1bf437a83970772099c659874d13b209942718d07053e22942188429063601840538c33053a047c43680990b165112132c2db0e8e162437e802913122784659874d07720e5c37a86b105aa3a844df82a9234e30ec1b9820706121b7c2a982648547138c92481f78c0e141a039c8130b12529437e86f504ce0b6c3a3802903ee3a8468382ab018201cc17d41f78096128416d874704ce0ee41cb82a306360bfc1b982d31eea498c109840d01ba0fec0fb42ff85b61d1c014804b04ce1284151862105f60bfc2e48cc3096a1a6c9d0812124920aaa17fc4a105460bec2ba840d05fe01fc03c87e506fe118c14e811f0132154c2c887e90e9e5114293d32f14f5118e155860b0182472a17fc40d094210c217dc55318c50a8e16a829f85460a7c930812085ab456c918889884cf16bc2d8852684af165c328404b8096095c13385131d4e12bc5d883f719520bfc17e8ee71e4608dc78742679eb2095e409804b0b1208663e686f480e7154ca15404b8b12012c37e80728097012c40940738c6e3d62025c04b05b61d1c1dc8029043244a431b80c11146165412b857100e61c6448940738b2a1f9c7b98553110601cc4fe42198052012c31b93ef150e3bc2025c2db0e8e0ee41cb83d5009618dc6a5859504ae244c2b887188097162437a94a505b61d1c1dc839700961c7c311863305aa000c1bf82db0e8e09642c486f50e3e18cc01486370432081c05b830902b6471413342198c6e162437a871f0c6600a416d874700121dac10c82ab1a0e138c1fd846304cf03cc44842198b121bd438f863305b621fc3a3404b8b121bd434286890dbe529416d874707720e5c014804b05fa0bbc17d863704ce4c343f7872310a6458c8ad829f0432492431a837e8fdf18dc1338009133a311c004887f05561fbc30485069123154c441c91d2676257243fd163053e30ba133d1a716d24bfc12c80b701e6099c2a98901122d21961dc846890a7498c1558219188d213e9a687e88efb0fdc25084288ee31dc47d28dbc8ee33fdc7c58dd08ed700e4a0c472f89ca3da2391d16913390ab612d82ac8bd73b04278902c894f0184042431f9e0208ec7a141dd8722154c0e4402980520c7c2898f5881a33fc47908ffe816b43f442782aa810f305c477890a8053162437a85890dfa00a416d8747010e037c2538d1d1a920c7c27286ad20ca00c483980b51d2613ac7a040b585b61d1c04380e301c2037c0148589294a0c7c27283bd037e22ec06893ed17c20a7444c40878b121bf41cb86f50052529418f84e505b61d1c1de81bf1d521dac6358f97010e41cc308922311b5021e2c494a505b61d1c1de831f09ca1bf4754876b1f2e00a468e8d4913c23d040ee84a68053162437e82db0e8e16240148087077a17ac2b390591996055c1ff81e30a7202d437a45eb863e13944f0808700521ab474a803109e23cdc87e8d5120a1021e754802985b61d1c01480df010d00a61cb831f09ca0b6c3a383bd0b1200a442586f51fa61dac0ee868b20e64c1418487710242118c08c41dd85b61d1c1de831f09ca3f4c55e89e111e63d3c828935d0b5e081c11d8eda81a30e5c7e98c32810f0b6c3a3802901c607741cb831f09ca0ef42c483d322424fb40c480870dea159c367868b1432427a043c31f09ca3f4c16d874701c603841cb83bd037e27846488c33053a3bc2036d02b09e23ada014c58900524dc429c86f50d162e62014c31f09ca0b6c3a383bd13c200a47548f4119224fb403688bb114501b6035806d00eb44b4155404b85b634f43a34029863e13944f0858905b61d1c1de81cf037e0a1424685950fce1df442983231d5223cc72086f527da369c2f5802904a6) (ReplayFast.packedGroup 6 0xabc0a888bf03fe4af20b1c077055e05440b1820506260c542b98524862b161c0bd84af0a0646747f58bb0862701dc157815102c608141f28b56840b0544560832b0d424b6c416871501060fdc2508433062618343658aec82c70c5403b82af02a21624076831b040a15cc0b183df97da0c9c5a741638dfa058c1ef4205863600b403b82af01da05442c484e50d5a0f7c1cd8687040a0f945a28a7b0d3e19340fd8fa687cb15bc19343df8d5a1bf449e431b80ee0abc07681510b120f0437e8be310d6058e3678567037e058a18ac077055e162418a831b07be2fb457543df8d9e159c0df8ac90dfa058a18dc077005a0abc18a84e50d5a2b341cd8687040a2afc03b82af02a213943538a7514c207ec7d043158d9e159c0df858907821bf418a8aeb02c7161c992817b095e140c8ce876d06c218140b1431589ca22fa189d325264e0dac1ef42af90ae077c10c853902f205d411a4289a12e07fe6c0882a834f25d44a488a112d904664b9864d128d037e19d830c80ef069c5f6807701be04642a9802d1c6e29ac54a83cd0fe21e544548a76834f01dc06f8573034e2e3428984f2834f4c8454f411995064c845b240df80ee037c4bb407781be04642b9852900ee00b45f6894d1476299203bc02d034e01dc5369321162901de2b9802d0a1a4c8c534807714c5069e293897a8233037c2a68119028e0cec5ff411987560e1c2a6802d023234340868a6282330e1c016810d1295037e06f8151034e04645f681ff16922a745c68ab115c507fe0d3855303fe10e415741ff834e037c08c855307ca0c6a08cc151023207fc1898ac683ff054403e832503fd01f6992836b02f64c9c2a98bff026e4c3403e81b68233054408c8315158d046608c8b49153a18fc5714119823207fe53b8ab9111a2d0208ccbb320c622a206fc1a7005a231414f80df0ae6154c13581ff0242046424680990b2643a471241ff95f62c4c58c87091619069e0d3815103fb4dec3a7870680fb01f443a41a78a9a0a7c06f857303fa09ac0d3828902424dec246931c83fb077c0ba8179118a15cc06f829f0a9a00b40ff81fd08ea118c23f937b0e9e1e3c3f488a90e522d0a23fc02d14da21f458a44758a9a118c5878b39028e3eba231c54d26221fa43a7942f023110e62898439171e15bc2478c1f15cd10e62b7829f01be0484246858d0fce41bc5d98b4a855f144c5c08a8f005a2c341578ad306662cda157c56f053e037c59b81211766123443d428997da00b45878b1515fa14643f541a78ae6143414482af08c6069c2478f471535069e0a381a715a20ed43e341a7828e12ac286838d15ae0ed484b882b105a1d3c3e493370cc61f4c92984cf099a10e423a86730d0200bc0d344638a1a118a157c29f01be048408c848d013216348749252851312ac2868573005a054414f81df01be0594090848d0b1a1fa43bf933715f210dc57b41fd855e15cc0fe802d08fe442c2aa82890976123c2ca8a80851300b423f85550b162a04542828914ad162e88592550e9a41bc6ba858b0b2b2ca43aa8ac48b1719348b2455596b22c9c53f8ab1158512ee2b9858d0c321fa456185b114ad07f6016847f118a2d745428b67014a495424784370e9a1d4c3a787c10f621fa40fe84bb0b1911fe0a888c516090abe2ca802d0b16051c255850d0ade155430c847f16b22a04157925488ff00b423f858a8c33163460f87e916b22a042d8c74f24a915565618a570aaa2b122cac02d0b1615bc0ef81650efe2c9c594855514e5162e2b78b0300ee2bd2144c2891141149e2b7894b00ee25420d3c3f10d4a069a292cb511ad62a8a25ac147105620c43a787c9266e1e2c92984cd086a163404c83eb091a11aa23fd0971af220aa231c58d1af21fa218dc26b17da2b9c2b98aeb157e01dc56f431396ca0c4c30c431595062d945b7833316550986164832b04c10c4e54186b9165509ae14f81df01be05e40ba81ff816204620b7ca1f0fd628ba092ce31176501de3508bb30faa11fa027cc8324b9012e10c807701ba02c49758022805b154c16d802d025e0f940ff402d82de013c1c3802d04d604342a9804a809f00b4014826b260628d2016c1250752013c16d8029005a12e40c7816f070e0c4c0a4878f0e9e16c45ab866917510c4e09282db005200b40b78387075215d425c818f0aa62aa418d905b06260ea42ba858b107905be014802d260605ba0a4c2bd138504960278029005a4c0c2ba84630aa6049425a85930a4a123437186b528a22d72092c029260600b402784630aea04942c99135186904963f4874f0fce41d42ba84b905b600a40c7839103960724050809b062a075c0ea8053024a052439d8701113a05c4459404f85b600a401681550972063c5fb8527070e013c2ca83130b6315441d485750a5a162c6814313805205543a787570f1e2094a148dcf06460c4a2cac3a91d4620fa027c387075215d425c85530636416c0eb8aa914f6222402790a110f1149e16d8029005a4c0c5fb8553095e15d40aa84b9031e2a245bf83930a4e206c411907520be2cc41d781d50b1741d40eb81ef009d149ea24913d0cd6477c5b04525a8a22de225ac7e720ea2cc461b8b7688c729cc2928a84863741d43c68387107a225453e4315875e2cc217dca8b125e4d9453f416f8fe61e5a025c8d5145500b6135802d13fa))) (q (q (ReplayFast.packedGroup 6 0x28843e4856b0d3e12d440886c921aa39ea055c01d005a286c01685530aea16443f3906f25aa2c82010c56f0a263ec2003c6150c9e10ec40440058aa6001c00280c1004202ac61a90488157001c0b18021000e15cc2a9802d15122c1c5b5828d288a07749bd8099026e231c5b940218042001e05f80ab0aea001406083a903ae41d43c680f5000e00b49cb892a817f02ac2ba800501820ea40eb90750f1a0522055c0070aa600740558917017e1e4c3c583fa817f02fc055c007003a00b406f4007800a02ac003411b9526123c54d40ab8aea03041d481d70aa64c641c385750f85001e003801d015627cc4fa8fb30fe21e5405f40ab803a0e1c01680ab014a043451040bf803a00b49dd89ee800f154c00e802d14360eac9cb878f0e9e4174a16937b026e02644638a46800b04a400e8005000e22142b98553027a164c3f4874f04ca07fc05f4007800a04a400e802d000e0ea407a811b12ce24cc7c18bdc823700740028129000e15d407a825f0aa6046c421425f805a24ac4a7848f0625001e2a98573000e0bfca16874f0fd20f3451c8592800f15cc2a9802d1236245c69f800683ff154c68f411b82360f6a06fc55303fe248c06f8a1483ff4c844934129800a04a40b1ca8916d64c844b2413d93e228bc990891e8253001409e80f50aa604a40168955053e0b84753413d8aa600740168697143615cc2c987e90fe21d3c3ca905d285a0b744fe4129803a04f407a8973126e04a4382894682530a1407a802d12aa04a40ff413d8aa600b434b8a1b0ae6058c2c9411ba0ea41bc42a40ab8aa650b43a7878f0fd24eec5098fb31429001e2c987e90fe21e543a7942d05ba4172002c007015600141d38acc800f02ac2ba80050236154c0038a8904be0864289843916ed001e078811b0972001405582850aa615d42c887e90e9e1f9c83a802d160e22dc5448e25289e051409d83b7225e216485f88c30136014c119800709024cdc277865d0e1502ae00e80051469008600e8a34800b0c2c002802114c2166454d4021823600841858005005a02ac0658d290369032e56f89ff15ad02ae2b38513019610e41fb84a1015610fc23540cb95d6032c59040578386015a002c30b004211fc002802d14de0a140948a7a800b144c17d8553050a03c40c793bb027a1c0c002878c85f700b458883e505f5049e59e8b45024e3ea223fc30b0042046c10c847f070e0ea4242c0830676361a23fc02d0a262c8421cc08307ee1284654842b081e3342185c021023600740168a1b13fa0c2c51e8be90e9e1fa41ba430b8a26292c2a982e186762d6c5ff40218042154c1d485750b221fc43ca9397005a0b82010c01d005a008450d428d8e9a1d3c83a906f0fd221542c9411b82362dcc28c811b16e6046c2a9802d003a28d42ba85910fd21d3c9bd8b06819710e41c38553075215d42de82b3051a1e3467281cb20ea41bc0f781450276026c82d81d70dda13ac065830b09f910e631f8129870e22a4094878c800b0e1c1d4857520ea41bc09481d70dde11f41d4857520b600140eb42fb9f662c5a08dc2fb0872046c0fe8a9e82370bec15e83a9070e154c61483c9091a1e3c3a780830236072a002c05309321eec3968741000910e621c8475805a118e28c8b1a87cb0ea401687f10f2a0f944e14439870e154c1d4857518824c5c2c8832302ca1fa43a791fb03910f9615e8a6e86eb290c7d98a3c85f7069c00e82fb062b07f452342fb805a146450b41a7803a069c00e855305f60c520b1c7e90fe21e540b143158b2215c40fe8a3e85f71fa43a7937b148d0b862ba83a918820cc45804205a5b6434485741a7805a286a0b1c74f26f63894a2782dd13ed02fe5038b5880ef3dec88140578ace152c21f8234803b08140b18077040a015c753858702f646b405f8315003a069c2498495217238dc54641a78aa61a6c2b9859323661fa43a7931f05f5007605f8077040a015c75383150aa600b400e858702f646b434d81a722ee22141d5943f105641bc83e86db12c6123c498894f27020b841ba41a7817e01dc10280571d4e0c542a9802d003a161c0bd91ad0d3612bc28184030ae64c9c0609325118a0e8c0d386ed105620bc83e87170db6258c244864d090a250218ac077040a3a9c05f831482c72fb475340bf80ee015c102802d1d4e4c9c05f831b095e161c0bd850300d203a45d8843f011a38d49ec40bf895e161c0bd8503077a02fc03480e102c50c6e257858702f6140c8d68605037e1b3c3b6843d11ad0c562c3817b235a06fc25785030ad21b3c27b86050d5617042208093264d0c4e98f8553129e2534052931d1ad10b761c583ab1e620b744d2429f805a25545f1896485130f345a24205906a015c0ffc95d168a4c8453d41ed8b8625520b1ccd1193d02d6761904309d240ba02bc07702f2015c5a7805702c601dc0bc80b50aa615bc59e8513157e1e9c5a2405782c601dc0bc88350aa615cc1d88e81016a054416481ff040a0cac35092db08e605d4415882d105e05943a787810e2e3aa418c80c100ae07b452e88a1152d07b60f6838d014a093c12681cd19c22b6c3d49171090908165488d6b15a907fe5428d6b159105e699380db01ae33440bd87c482eb0cac164873c816b077c0ba8179053e02d20b1c077055e05440b1831503fe35ec7b68289168507fe03b831502c6) (ReplayFast.packedGroup 6 0x99606f83031215032e0658b63124e032e1328289076e032c67580531356309456f428984ca326c3b0883101ee030c14f828901d6390214fc85100a50a2628f89dc84cb251c2cc8972815302a42c940c79252031c507417995c205e212fd11715ad09561c6941e84a325dc1608a9e849f07f44f140a38146005c029423580a64c8c4cb4233805a2c5c9908a6e8443014c4d0932113bd08467528b3e841f07f44f240c7818e030c52241d78e9e38920bcc863129105d602f818482df0e348b6413382da233208ec019023a05444db810d109600b208ec871023904be05981278c720e84858411d8a2600644f5810d003227744e28175213a059433581df215626ac199899e821b00642a980df03ae006405180df01aa33544e240db81b63aa402f812081b31ed45064021971e4edc58b401980a600642c4810d073223e40298019021a4c0c05383b90042094c06c811d16222c5c247812e823b07f49f48b4a821b00842a9810d16620ebc02980830d42306c42080c1091a047461a410d8042020c1d483431b69033658380779b1a2c02010c053010600640669303212600849048323073249942c486f501b2286c2b98a29059201dc52340cd80a6006484980cd024e28dc0868a11073a287c96d90c11055049e0298019212604340668a1104a6154c2c48f2d145a4d9c518816e819b014c00c9093070e0332086c0530032424c51a8053071a006484980cd821a28a2054c38d0fd24ecc3f840a781660c0203bd2f30e3642da00cc01900ee00642d683b50ae6014c05380830aa61ed46ba88310f1600842c68513019900862468fe9024602cc51e4019803215d404180210b320c9c5a240218aea154c56f8abf051a05d4964944e803315cc0108019010602a409383271451049e2b983de815328340768bed116a1ab44698d211f9a378c1168ffa804300841da83b1157d008602985130ade0e340418553256220ac418874f0f16163424681210246026405780a9039a04dc10781b68033006401080778b5a032c0998599162d008600c83b7004201dc2c486fd00a60edc2a9821108ca30d4898807d928a2b3203bc38d09090086065801980a600642d6802112760882010c0a7143500668858019004201dc51a85890dfa03b47b581fd16e605e44694077803200849cb878f0e9e07f49cc833b05b6154c11a807714a201f45cf402180424e240934021871a154c010401984660e8c00c83ab076a2bac9928a028033144c00c42338b121bf40298465046607f42a982350ae630d42c987e720de1bbc5b9894511a605e4501423586764e5c3c6879320de1e2c2b986ef11a601f41ba4233871a154c01085130ade154c61a88e2842308442cc88af00e62db2108c88f00e62b3a107ccd90bdd04be2b98553198d049e8528b7e8193032411940cd825e286a064c481019a03243e0870f09de197425640d984a60ee495193030ad20de431186df00063c9473b812701b2037466884dc80af015c11a41258d4e0492102c50f0f9d080e2bc9108810f021c18841ff8ab211120ebcd49062106d60578860800b097400241a785b61d1a099c2db025d049e0998666823702b412a40df831e3472053d09302a1014e06f80a7000a2a6c2ba800500a6154c2cc811b1542298409385928197154c40c407787ee513c71281370132032c62985df00ed05ce24685930fd21d3c83e81d682c7058c2ba8553126e353c2c987e70fd241d43a78c4d16b6513a0b1c553005a27bc48b89f513f20e341e681a71951037e002801d0aa651443f3906f02c5014e0298553003a001406f89fc82c74b544fe4073a6c60f82029c07300a5049e65987e6814f001400e89fc800b029c00281630aa615d46a985930fd21d3c5f491068197314c64f84b10d21029e00281630aa6014c1db8837014e4ca43a6874f20de1fa496d8288814f154c2ba897312f60a340538ca8800b0014029807302c6032c5f4812725ba1d32065c02d02e60e440da8127169a032a0b9c5530aea2c440b98be883f7020c1fb8439085635442194073810612841fb807283af282c4e441a79c561fa20b9c28d162d058e00e802d14360cfc2b9838b10e628a40fd82c925b61a8423983b1040a20ac416824f04a219ec3bb878105ca0c64107821082931a1c1fb84a1028f26ec307843280a7014c54f805303fa00b453740df896624da05fc38d028d014e00e80df00a602fc4929321147d051e2a68147014904f61018ed5037904a64e981bc81eb020c4e98bd481bf014c06f80bf817e00142ba8b4b064e2b9c1dc93e881bf02fc00e805301060e2c06f87b7036e0c8c09b8a2305924b6c0fd93be81bf05940ba8a2280a7146402940bf88ea014a055c06705a902962ba884f0b21014e0d38575014a13940c780ab0716154c2c881fd0fce1fa447590750e9e4cbc85f88c303960724029809b014204ec0b940ab834e0294272818f005a15d42a9889b16360edc2c8932f1ae64c5c3f480530a35029605580bf0aea153c0528d66817f02ac00e802d1436292c00e8a47003a48ec85440ab805a02ac2a9801d017e0c542ba859103fa1fa483e90a5174502fe2a98a1b0aea0e442c887e920fa2c949398b1a815702ac05f85750aa616440fe87e720de4b545ce40bf8156154c00e8a47000a007433e8573017e427451240bf8cfa0e6c13084ab1802)) (q (ReplayFast.packedGroup 6 0x37e06f8f691641037e06f811d97c604365258d8d169d03de1c18b4f15d62e7400e877481bf0014772800c81ab035450b86771439035633c822a81973c0c3608f04819303247a28bf9202e1afc82940c98cd61f745fc904b0d8a406205fc6bb006102a60028fd51fae3f4473e91ab098a1dea052c0051351028e002886e810f477c26f853908c2167a029c585116100b628786cc80534d4436c401d86560a3a00cc0051465005e129839d130e1bac13c4005800a00b40148019002d00160028087003a014c2e380a3164245ac58040a3803204744da4053810e286c05180a50aa6021c00e8d2301520a6c44d8a6f00a62c5a054c0a30ae6154c002810d01e2021c00e8285164a04bc5378391162e0a340ee8ddf039604fc09c80c911d9029604380a31436021c0c98b068147021c0028019136d014e1c983b70ae6147c6bf8c4310ce216498b8d730e261f9c32486470d3a059c24086270fb61dcc3e04005810e001402981a70ae6035405187cb197a29ba051c05301aa21740d3813b000a12e40438ceb046a028c05f89b2814733ac28a823480a7021c59281a7010e014c28f89b680a703540298573010e4c8c537405381aa014c1cd8573034e154c00e8ceb014618e4289869f2162164442c80991891028e2a9808701be51444d987e9013e1d3c2da883680a7021c051805301aa1f2c0528a6f19d6515428a89b8814b38dc5834053810e035459280a90ade014c2a9808728aa2c2c2c980a50fd1028e04380a30ae6035499187cb14de515459240a58e9e014c0439455160e445c5884021a0de2ecc5804005810e118c05285510ae6021c2c887e90e9e329c002823500a6034c9918a6b19b6264a002c0a50ae6021c58d8cdb019602942a885730b221fa43a787e1072a1c4c653907d2112021c58d84c1266e111c30986710b9e00140f6889b160e008431593470c920b1206ac08712a9029604384630aa615cc04385910fd21f2405280df164a03dc675916b01a903de2a985730b221fa43a78087046624ac666895281ab42ac33581ff15f502960518087136d028e2a985730b221f9c83780a917662c04043c08701460434261808701aa02940518553276e200407b8573003a171c523828d171d03de28a93b71739035604380a3021a130c04393b7014600644f140878146021c052851f003227aa05fc573017e159c2a983f702e61ad205fc51513c5028e04380a5017e028c28f81fd0a2633ac75380d50f32088448a40d5841e243c9b789988147028c4a14087810e007408680f701aa02940a2839b07721a1c10c86cf19522ec40a4868304260704095812d062e26fc206877c81ab021c00c80d5014905162a98019003a27842b985c7131227641468801049d021e05f80f7003a0ee4052851319d618dc28f857319d6035425780870ad6154c367801d028a06fc2c3854b1a9610f421f85930fd21d3ca278137179613741ff88151172332c0c08d1b0c0a4a820a2c573122633ac0438d4b263e058a043c0df0146021c4bd931f133503de09d801901ed04ee0d380f7935e054205fc0a50a2602a2052c5530ae616443f4874f10021f9c1c680a501ee006400e80bf07620b2489787830c8a092c41c82c0817f260c2e38060814b03dc0788575003a0a142a9838d017e02942c8814502761f9c3f481d7019341bc83a83b7118642fc8428bc903de032207bc0f7042215cc2a985910fd21d3c83e880121b215cc2a985910fce41bc48a89c726462ecc67589a0842300742c480530152154c46787e70fd241bc3a78e2501322ecc12f823521be257c12a821084bf02a443880a9119e1f9c8378bb30fe21e549dd8b3284ab46249514235803a33ac1cc88e5119d03de2b980f7034e154c2c887e70fd241bc3a788011c4a02647e1932320da292400e8ceb21be2ecc31c89bc834f014c00bc0170d5a382405440f78ae603dc2a985910fce1fa43f8906f0e9e1e5440081a7264641b412a82351152265212acceb176651544de41a7921222a448341518b12456207bc053015203dc467906d0fce41bc5d99455167903de05485730aa616443f3906f17663e744ac40cb805226da00ec573034e03dc00e89ab0153014c00c8cea803b03dc4d5828901ee26ac065811d04aa15bc07b815100a6515400e83ab04be1be42a980a915e5097e07b8946803b032c08e80f7003a24fa12ac0f704aa251a00ec255019603dc00e9455227e054200ec01d132238dc4d142558aa603c42b980f70196054414c85930fd21d3c12f825481ef03dc2b981a781962f340a840f784ca03dc4ee8265034e014c0788ceb0513032c5f68f6884cb0994144829f0ae6423441588310e9e1e2c2a980cb021a05442c9848d1c4a513c04c813727050a7e1da8553121a19346a591308513032c0a88265049d069e0d380f713ba03c414441a78196054414f88170196054414f82d5034e0fa4a2a89ea85ab032c0a8801900a62f8c675429f876a0b6c13289cb1212193484b810d0aa644c4415848d0e9e513c7128137115a26c2132c3b500a6006449c41a7876a0434051826512f5032e0658019053e069c2d68c571301069e14f81a714360b541da829f01b235d46aa882a85ab0a7c06582c18032263214fc29f0b5a15d45e6829f019600644d5429f8196069c14f8599168e2c5a14fc59900322772144ca2700a5) (q (ReplayFast.packedGroup 6 0x16a4007803d01620acc3b38089987a2edc0c88c5a80cf070c0df80e700ce01745db8c7d045a31e2013c36707720f4c0e081c319de009c6df80dd001e022402081130cb210b48954027869207040e18cef004e008c0338659180a12fc5eb8bbd045e2f020e5c5232565069e2af907882770d8c99e412d80621adc7b340e5a3561f5c12f40cd9e9e13a479c40779b3a03c47748899044e3b449c68c0501ca03ca010c12d00ee286c0108b25019a34e458340cd825a01dc50d80cd136e2c041d28021164a15940ee8b21118a467c9938ab3091a030409d895509462c5c6848b10827701dc50d80cd136e077459088c515662c0415d8655162d03361a280cd0782063c1a68b1b031e39b2066c12d00ee286c2c2804b136e0d140668955075623046998b10819b0f0409d4021872a072c5908077143604b40668b0728da059401087d1163500860e58b2100ee286c1ca81d71622069c4aa845d00421d320ebc12d00ee286c2c28b08819b03344db81d7039703344db86d500ee286c0968b010762072c583946d0d4249e401890a323222c6c27d856117f9072e06689b7025a0cbc2c78cf503961e3a066c077143603344aa8395058a2c1c0ff8b21118a2acc44f8e9d162d07fe16281ff160d0b16096807714360e540258b1b17da51b480f8b2083ff012c58d86e11601012e03b8a1b025a012c5f240cd825a01dc50d8585019a2c6c025924e819b155c0668b07071204b403b8a1b1602494455983ad003a4c9c0608b17021a15f43268b11212e10dc41587b90e9e41f43c292131e7a4222066c077143604b42c28bed28da129459081650d2613b458d407780ee03320ebcd11164101de162807712aa07fc59081d705be26da162c12d00ee4a5c4aa4005800a4ec2160c0050ab50036002800c85670014188429f800a203214dc00511150a660028d30851f0014878428d800a125a144c00511ed0a1e002897c84cb00145d5425f800a148212ac0050939093e002849a846b00145d24233800a2932115c00516f5088600289e884230014552420f800a2e5a106c00515dd08160028b8883fb00145d040c3800a2d4a03bc00516460edc0fe89b704422c8403b8561009616842d28539162e317c3ad874f042204dc26d80c314de4a8c10240c3800a2c8c5f48c3116222c9422f8bf280ef030c03b8ab2818708845908c9b01861d7c3ae876f0f022c0410682b902e21a9c19040779636088459080770ab20edc9518a6f262a083c3a64221800a2c8c078858303fe16844248563164a2c4404f88ff15664a8c05d864111f6380a0fec3b7162e317c3ad874f0f5e084409b8143163608840fe8005095e2c8c2c186f317e6188c7bc8bcb091a0fac5f78b110aba1142110c18f039e2c8428b8b010d5a061c3cf4211800a2c8c65381c7164a2c44379846514de0e446b8420fa0ea317c58b4205956635b458041ff800a2c8c37981fd800a2c94591858303da2c6c32192710cee4b8440d813720de2fac7aa8bc90a621aec263919f08423d7a0f6c3b70b02211c415875b1792075434d898483af012c58d8b2103ae01de0028b230de642f4592404b809612e40c781ed143601dc75380cd000a15ec591889b0de62c941ca855f076e1a7c9588c1b105620c43a787610e8501de00281ed14362c8c2b084b9031e226c2c184af00ee2c1c3798b25072a157c2c083b713922fac3ad874d1126075203bc1ed00ee286a0f6c95503fa2fb40f68b0683fb00145918b010b0a3a9c0fe8b0718062ecc415907d000a2c8c3798b251102188c4aa8b1716122c4452a835d04862aca0fec95503db00145918b01074a15848c0849f09a22c420eec8351601012e0028b230ac2012c7638a1a83af0074583404b800a2c8c2b08b17019a1bcc2528b252342167c1ca855f164214e41db8db1256219ac025882b09ba0e643a7907d026e2c0444081cd1ada188c04c90b11565072e4238b1a82772c1c00e80051646021e25291a0809700143358b23164a19dc2528b1b23422c8434f804b103641bc5e481a71435012e0028b23094a46845908a6f164a0e4c52a855f1102188c09d8ab324a2086450d83b725aa20c43b0885b136e012c00a80868277001459184a523422c842b092bd10561d3c09d41a7800a051459140878ac239bc6688086832736cc6338f5882e7023408893ae82cf1e3c843416386a6317a0a8c583118105262eb8786825f3bec2708df6823b0d847c04107800a041a045c0051e2e367c74681bb03320c42003c5790756157c29686e320ea41bc85f88c31792421435284ef0f82022c2408006821b158c43440df886e425c415882f10621e1438b8761025d00760028f69003a003458f939b174d00767b4810d01be3b949288b211c4e0cec4828385023a0acc40e878d003a2d441c78b48821b3da408641458ac23b1a09fc069228d04ee73780991f8a021a09cc5470ffe00c207bc5631075037e06f80f7025a00141d5813927322e9a09cc005075615e431692b1105a1e0409c938b154e424c578828716a904e600283ab0d3e0cec9c582e7149d04b60028b2281ef037c07b812c825f15e4337864d019e122a096c6f7164a2c842af8dcd25d22c6c4158561249e14e44e440f781be03dc1d58be327322a8a08ecae315da19fc55d40f78dee04748498be50d5a03dc321869f0af2415c10286791745) (ReplayFast.packedGroup 6 0x7f410e88fd053108760618007069208ac1d28287072a0c8c09281df03d61f641e241eb84560a1c16082bd1c9e0844119839d19e502860618007069208ac1d282870abe0c8c3708be7046a028416041df81da02843978234839b0f0400e4171800e0c8c06180a1046a05c49ca41258416001c19180c303d608d40e6812502e3030c0b2817103be08ca0e6c1eb046a030c143820d039a0c1c11541eb801a02840e686fb01861a848f592bf000a41520d3c287034e030a0e6c00d000e0d2437a8c65043a492c3b840a1850e001c06188c5046602841a49363004102861158287118a08cc2c0853b0185001e0618257046a001c0bf8bb310661e5405080c30456041c45480208143095c11a809b014208341de84688143095c11a80070136030c0bf8bb310661e546648ab70455026e06191a30465001e0038287001a095c11a80c307622ecc415874f20fa026c1069303241200841ca821105924a242af8881211207f41af8299055e098c11981cd05c62b7204dc00704ae08d4061809b042242d410783bb1ada08ca04dc0c304ae08d45d9882f0ede20ac83e874f000e0a1c2bc83b1051209341c98e910abe2204844835f0d72189c312866b058e0b3c1668021072e0c1409b8155039a07f404d8269014212ac0f58d2f05260a54240864b1af9001e003800d062d001e12b82350af2030c353822b25c620ac143801d1b16003412b82350af2030c353822b25c620ac83e828711020a141088299000e09ac119425784ae083414b822b118a08cc6c680c2852f095c432820c84af095c06093270466033c1074257850a001414b82bb001a0a14647823317da095a15dc17f057608ac5f6823305a2323a14bc2d105ae2fb411982850186421441788310ede1d8414b8ccf01da0c3c7ec42d785a20a1418a800d02fe041c11580c300420e0c1928e290afa083a168c2850009028e051817e854f0d040104259886e1244229409784b24ccc04b82a7218a431c1aa40a7900a00a2044d20904a60ee4985873f014e0d3c0448c8b0da6171461540a7894a0ee4129873f0732021c98183130106029c0578379257636fc10480ab08560b5c13d82d105510de6129899d16d206d69fe81b681130ee4129873f2412021c985834f1a2e06d4645815b1b7e02cc0fa926116d20acc3c38089189d021e043881286eb1a7c47043538cf20d4a1b1c2a7073e0aaa07ac313010603d4090435d8bba474a1a9c67d17450cfe0a0814316390cee2b2800c866b0fbc000433387de3b747c78ed2865f112c405832d99560952195c8ab008a41fa190c1410041039626280e4862f001412b43158df63ff2189c0831df10c467598dd30332402a12bc0ed04ad03de25180f686173d4c6d681991d350c0e74d8f5303363c72180c4dd22aa315217dc53123ad0b9e27384e91d950b9693c8b7e85bf068c74a4191866a0b7c0c8819f1d290b7e6d381951b250b7687d8cf708610b563978b9c81bf28d45b5857f00522b345b58a3516ee157406f42c58a663e62102d11f233d08062b1820125a500a60148b87106a2cf2014c029056608141628b8b167a0e5419b86a11a162e14423882b24be2e0a162c2050b06059c4248b6082cf059c5c58205058a00a415983450756421c67a878d170a41bc16a92e30a4635745ff83dd00410b563508b3c82cf0b1401482b3040a49e45c2884702cd0b1616a8b8680530b1459e8205106a2e1c5f682e1147a2e2c01481ed17090b161628b8716c20b561c385790d3e0b541988b3c858b2d841c382c5147a23149938b3d15ae030435087aa858b363459e407397be01ca014c55f072a49c433b881b005241bc5c392cd17da28f2143c00d04c905fe14382c5124e05fc4bf8d3912ca0b7416f895d0d420b542be897285bf0a1c162892702fe25fc69c838712c90b76198895c85ab0eac30d417f85aa05fc4b282dd12ee1fec40d906f05be257216ec287058a2f9449342d582fe075636a86f682ff05fc010867905aa244c1a081410abe4b144ae417f82fe25dc162892705aa244c143946d02ca14740ea895c82ff257414383950abe0b744bd817f20fe19ac36c881b20de0b7e92f897282ff0a1c162892705ba25ec8d0848d095e0ec42b08395180603041dd8585037e225c0ab8cff02fe024c4b9811901da152c24f857d24be1ee460a896b088e41aa16ec2d5050e0b144938561072a157ca368c0300ca139401481890cd604ac09884dc85ab0b1449383bb05aa41a401042d5858a249c4ae8bed12f60b2e1ca855f0cf200a2162c2d5058a0b7c4bd82cb07360b74932894685bb0b744ae42c585be25ec16582c5050e1bcc5ef897e85bf0a1c16582c505c225fc9b1895c85970b1414389650706160419d8be310060b9c165897b02ca1a6c4228976839705a433c81ca858b0a1c01082df12ca2574162897f026a1a2c4bb8d3712f60b862c1884885bf36344ae41cb8712423c40181cb0f1d0b766b6897285ab25fc162c287058a25dc0f6897b23462572162c39524e6206c83792cd12b9097e1dd86f5175d095e37d8f6a83ff16948c6859e83bb13ec870854a83af010409141d5866e1a841d8867711ce342c196880e835305dc0a6930c82db16041db81a903a9044e924870d225503762d78b7c8163445412b40678c5228f2013c16b02da28a2007c027038206fc0338dbf01ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4135841f13ad01f61448bdb209d014e20e841923b5007e0418081000a06c419188130b0607fc246801f00a6452404c828700fa3c2204cc829018201c40bf82c31add007e40980050b0606c40d982930536020c0a881ff091a0a3c191818f00e2059c04c8a350756007c7578920803f007c161810e82cf13940a8829902ce247c04f8a2c82cf05440b3817e84af02ec12b429b800a06c420f842705f623c475381390d5e474a14ccdef1bfe38040728df885270a6c14982991d4d0a6e041829302fe3a9c704869b183603145b5429986461ba2149c00503620c8c14b815100e20a4c5b08b6b0213027c062849102121cc439990750e9e058a149c5830b461e348378beb17920bec34d8292852f020c0bf42958ac24cd4147c583084610641474293883a141a147c2fb0a050a2627484e71d9901b60369020850f06940bf40cd819a3a5a0f9ce1503e509d613a8f9504763f82142cf9f1f8e088c7f642759f763f7c1118f9284cb09d4132420189460802015c02b05350036728800c814b0294a2041fb81263d5a0bcc4a103f5056e17d8c9e82b3329c5d44015802a0562063c179018d012e175804b02b5022e045831080af12bc5ba91ad02ee015a13ac2e71d8a13c4825413982722efa135d03920663afc28384eb1d4d09a6129839907720dfa132cebd206213ac81b4263893e05ca130c61f0a95097e22d876c84af19040b880671c0501be00285e9008e01bc20a860921fe09362d3919e846b460400242338c1201bc2c190fe844307c40c541a585860ae4566401d801a129400e41a3837a062c15940df836e03d200ec01d0442068c0068071067646042cf85a50b061bcc0d280df0465069660381a50467020c15941a5846a147474a8c270465068e110801d001a09340d284251be2088412681a5003a1a2c1ad800d2342438c20f8425056600a4038833b074246042d282fb09b61b7c09b8c0704f6068c129854701da234c767424d81060072110cc2100190696006801d056600a411086f3034a468435689d6834b00348d0855d00e20cec335868b00420c84153838d2302513c3a8874b0ef20694174823306b2217a110c5a50019068e0148021054e15747b8944e81bf08d4051c51d0f41022e11081a32289007600e84330116028c6a881208147003419d919e81170074215404b80360054077401d803a022c02581208117003437983d68097012c091833b074202cc2f2404b8096007406f88210246028c0f8820d0115012e006801d01be0cec8c083a12522012c09180b3056646840c5833d0b56022a025c0af0095037e0948122803b0074091404ba2320baa00ec33b009642ac1d085e5015e003409a812105f60c0400e8dbf029a053c1a6401d80960e8485580af0676003417d83010dce467c13a85e52302188c0018135049a055400e80de849b1f7c1df8f2480970c8c006833b0742460409180b30bca1a2c125824d233e007409080c100962ddc51a92c1166109361a6824b801a1bcc94b423596e634445ce4233946a05ac5bb422b889200a2110cdd70336365a052c33b0aca029210ec69f12f508467118103201d083e453827c841b0d1c1a187ec83fb024c84041a78762069a0f5d2f50009077e04f845483974f0c9e941c58de600120d3c3370d42239c97d88110a464da20b3c09f02cd060e5298a5882e30bfc8148920824b027c04e8a8e81eb0644159406b80d603d489541078882187415640f5820e03d49028cfa822b0bec002410781ea01ac0d88c652446041c390853d0a7e160c2c39343175a44448878cf1069e0d44006801b0b5e0ee41cb8d1706fe48c414e9413281a0fdc4d34107836201ac098818301ea12bc91185af18ca138c90288a519e206042538219080103d687e9205086206c42ff8c65030e4714061d25100090296083817e8147062c32b82b281430e64732409b86a6008204ac4a501e9006604a837e800f43744684005800e030c1108005022a08ca002c0c30136001c110820f000a083484b882b0e9e1ddc35c88d1042219ac04d80070442262c60982650aba0062002c09b000e08840618f89046a083c2be83b1000a0e340a085c702fe028434d86ed10561d3c3bb898b1d4a0714468826500520274335839b051e1c7a050ce4b018500668558028800b026c003822101860014106801902fe02847c485c70469028600c817f050e026c11580c3000e088419481cb0465001604d822b0706030c003822106520a1410780050ff9026e010809b020e05fc00680a104be08ca050c00704420454061409b8042041c0bf82870456030c0038221178e1e34837925f041d001e050817f000e041c0104007814205fc00c80c3014608d4050826103fa1a8c1c682c902fe02940038323079e0ec42bc8bb3272a026c1938789105a0594754820d04961e040f180c101c2038c18c8539041e334410582a90c8a49ec64f80288147028c5f68233000e0d2401080a102fe02941e780c30b020c9c9f4820c814702840bf80070646030c11583a50146041c0108383078e1e343c78d3320ea1d3c014937b03fa083c18d90130465028e05180a18186028401082c902e2083405081a7004102860ef8125001a001c19180c306921bfc0f580a118e20832050c0c3000e0d2411583a5050e0e540068323024a077c0f5855f2596188c39b866b0142) (ReplayFast.packedGroup 6 0x14f424f93dd083a0acc252837b06e24f0c131803503ea201c0a08ea7251e05ac52380d90a22357a0a0cf850a05019e3678641193223ec0a08c3e80370014159853d0a6a01441bd837d06e21b3c2a181cb02ba4dcc01b91e5003604ac0d4828119fe3a9c0b5817100ce3042069c005094a127c29a854304c21b4461f84dd01a50986028837b06fa14f429a86cf0a86072c0ae91e50502353464c416b82d6317212fcf171d1a13a4789422180c6451a07dc0fb02fd07f6002858303f907962fb81e484231d948d4420f854a047a0ebc03b03ad08360d68a5e83f7145c753419780e202640cb82de83cf024c04690f8835f17847d641a9896e23c206ac95701aa19dc56c41a7870e38a20a6c14d1da237ac6b2824126fe38720a6c247045a08e47068de926fe384a00cc01904c104f62b191f2825f354421541298b06138c39088f0803300642a541278662496a08ec1110441043e70c8e1d0d8e386a084cc4b0b45041621f87a481f314740d340e389d23d02030c061000a054415940e19e06139c77f402b820a00aa05cc5f1011f11dc087408b82624d0a02ec20f08d9015e2b08f9b20fd005e00281a504ce094c00b80570b0a049a02bc10906a2042400b8057041a38ea00bc10906a2017400281a504ce042424f82b301e2022c04780e301c2005c2e980f922fd022e045808f80ba023c002408b8212047402e8005034a038c070849f056603c405c8129084e4fac0458f18825304bc07cc03d031502e60788a87017204ba045c23b1da50176002810901e2022c07c805d0dae053202ec10906a2017207dc0fb01fa02d605a85eb09d6139c75d40fb827a03ec27584f11cb503ee3728e2e80bb022c02e80f91d4e042410681a881f3160c045810901e2099c0d2825301f603e404286d727d6229413c91ed1d420d8415440f984ce0694129805d024e015c07c40fb84a6138c207840d0dae4fac13c827d06c24454867408b821206bc1a880fb0252022c0c581f1020106be08482c313a103e60848351041a03e472b41a98d5a1a7c72c80fd201d0536084820d06a23a9c356869f042103e6084820d06a203e4094408f81e2127c707808e827b397473084e91c6504a6094848d020104a609e848d025203ea09ec105041a367a07cc0fd01f204f42468dd881f303e407e8e3b00f60824078917a827b174c71d4127877a2da40f3411d85863fba084c2c300822cc41048a350d42015c60d40f981f2082402082c304ce06945b58a3516622a643ad812716fe41f43a781a504ce00142af8395194e04dc69a81f326f6008490686230db903e600282090082023c02b82c316d628d401481090922027c038822d1bda02ac70b408f893e099c0d282c316d628d45988029075e2a648b6875b07021ebc858862303bd015e1618b6b018a28d2020c041000a0474018808f05c2015c07c81531b320a3207cc00505c20824078834900a6190c04d80f8811f04743b4405780820a1400285610732047407888130b0621142578177027a0f4c1b6836f06e2152c02b808e827b001408e88132342338c25788450ac206bc20a84da823b01048f5800501e20a1435690a31a0a0b84395811d21e604f43f18349079e026c7b7413d850a0e6410480f120d20f4c04d805301f303ac07c411d8d5a0b842c18561234212bc08e8c2b093e479208ec6ad095e468497a856105c2160c2a5813d06d60db41e781a9011e097c22c811c811f0e648f28f8d04f6023c69d8cb4827b1ab42c182e121460e6483483d3232241fc19581af029a4a842078664808300141dc9069261601041e9836506ce0da409e85611026160c257854b03f6428c68291910fc507ee257858319c6015c28284e303f62da2146d0ad1e3e1afc7aa4153806234b435f86bd1e9d04f600283b9261641a43218041241204f404d8f1f046e3b8a020c005077241a4029828d0732094c05088130b0615140208153036e1c8444c41538732094c1dc8545035e4ff4282899d245e3024007826880830a341cc8253000a0ee483488130a8a014c07891a1008206bc14781528083094c0db90cb16d24a440208278851b00141dc930b20d20a4c146829514b643ac40991a1095e338c20a90ca852b41fc409428d8526014c00283b9261641a4321828d041203c46d780f901fe40548bd8e068527014c00283b9261641a407881af051e054c3218daf01f203fc8c98e0682a706bc029800507724c2c834814d02a6204c2c18845214630248c88c9d03fa03e2147c005077219ac14688130b064684455841525410a36002930b20d2026a13ac0eb01e50106020921a8413082413a81a48513369c07f8dfe83fb158425792a103fa152a142c2b9057e298213ac0051a722fb4753937d04120ae40108af305962afa135c6f71baa37942738dda84cf0b0c15f8a8884130ef413341f385862dca0d8c45f23c1043e0d8840880ab015423c810f080d06c6413824e82cf03ac074806528d9043e413828c8133367c78b81991d1901f65fa90c9009243ba029c005003e01ec0408349036606c40c7805309ca0b8414a828f03ee026c321807d214626fc10481f3050a16fc13a80e51fe501f6283841d0409014e0d88005003e06cc356807d00a604e4753407d810605fc1a481b128da01f4379813517e6356c2d2922d084e4a8c0758b2f192d01f6753809b0c86)) (q (ReplayFast.packedGroup 6 0x8fe04c828300f2045411f828f0a06107c2068efb1e3244ac178423f8a2e07b428e8b9c83d33a3412f84eb083e10640f441fb8a2e234a0f6c09903da107412f83151d4d07b614e81fa83d3307401841e385be0a140a880271d19069e5238b8d16de042423e81a680370da400d41e18baa1d8c0f44045886210ac022831a80e703f403941d184820aea0d9c68b026e0b0207ec1b3005101ce246807303a20c641208235005205fc5218387222e1d343a790750f1e230c07e942283a3071413e4073805206cc0f081e3056607440bf88df1736290c47f807315be4c0c01041e383c200a40d9817f1736290c1ca845d0e9a41d40f18c6f1d4d078e01481b31736078452181ed03c507860f082b3050a123414a81e3805206cc4d641e1805207445f6881283a306cc18c8b4502fe06cc88b874f0f1e21e45cd41b3892205fa071c0e31e6905a65c78b9b072a308a013c027169e05a4525414f83c2078c1de81d0828f0eec0c34091851a053c797400f828e003c0758091011a0444077806904f1051e00780eb01220bac04685ef110e04440778069036602cc14185af0bf217dc06f8147137e10040aa806105460c2a0f2c28304f906ce60282790bf20e640f2828303661c7419b88d30a1218ec6db8223047d0cde7d38ffb04463f3213cc283239a183a007c091073202241dc800f04a645cc13c87f9271d09e612983b91a7a1fe4627409187320244044825327de09e46458c0481230e6407582830f4a44ec0918093012209fc19b833b83ea183a19bc42501ed0b5616a8b3116ee13d451a432b85063d02194c44f00510c461418120854704e4469406d80da0a8c27384e91d710a8e45e8eb481eb1f1407a423f9d5a13a47df4081841a02040728403044b0a3c133811508520a648518500841b0394201828f084e045411f413d965e05fa072c32901ca083409e82c5035e0c2402982251e2a08ac78d4225844a1b1c7a04225858a06bc18486c704563d4209ec20d0652014c09e8f10841b0ca41068f2901ca04541478225083e0d742804225883e0a3c07281150652014c280850320023e4490382251f71083614780e506520454106841f047f3414280420d847e10a4040828f04ce090429b853504fa08340298083054646f40dc84ff062203242f392110cc248c48419090862303ac0bf8b2f1c850a8e11f922100a61f8a11fc1af058a0c2408a805302523d3401484491eb504f63638f2681cb1074213813d1e72063c2728053065206b407286c71e6d03968009005200e0394741413d884e107402981b9047e488409e9005066e401a09ec13d065640c211fc41d084e014c188823f200e08941518fbc86571b1481a423f883a014c11f8f12827b1b1c09e4311883a109c029881e841b0a3c14e84af041a0c42194c32908460a72194c32906550cde3609008865710640298f128653109420c8f390d8e0a3c20c842520620b7c7da813d8d8640ca056cbf5243a02b409e4327813a2a22192c2551956303a18dc5db0499058e0ef87ad0f6641d43ab8162863300a40bf849116d50c5e2578310840b049433e81828367328c67d41af857609040fc821105760a740d7831704fa10cc0d981ad040a46fc3f141af857607e41208211035e09f414e831900a646fc0a941af8632014c0dc82bb03f20a740d78241042210a427f80c886330c6415d81f9048219042f0829d190e487414583991e650c6615d81f9048208442194317808a446a0f3c2fd011a0482002c1e7000906a60d48004827b04f400241298252001218ad461000901f603e8004862723c40024311a19600120b3c1670009015e02b8004846708cc002415b82b600120a8c15100090c3e877800486134324002430799fa0012044c08900090c161958004810f021c0024095812a0012180cd3900090816102800485c30b84002420184020012126c24d00090b16162800485ff493c0024145828a00120ffc1ff00090bf6189800485f7495c00241ed83da0012174d2d300090436086800481ef03dc00242e790920012145c28b00090b8e422800485bf230400242d79a860012168cd6300090b3e7638004859b338c00242cb9a1e0012164cd5b00090b1e1f18004858722ac00242c1a0fe001215fd46d000904d609a8004857b300c00242bba33e0012157c80700090ab68ca8004854f20a4002429da342001214dcb0900090a662d38004852b1a4c0024293a1f20012147c58300090a362b08004850b16140024283894a0012140c49f000909f62d2800484f7168400242678b3e0012131c59d000909862cd80048483159400241f98ac600120fac611003a1d9209fc13f024105c68f390fd055505ae00285630bee0a0c2cb865282832f4c15540b1800a158c2fb80b081ff00142518123084a080206cc8c90009034e002803d02564a3c8d0914a8037006c00286cf0a7a14d42d086f7094a05fc0208c7e80cf01040bf4035a4fa31a200dc01b000a14f429a94870b41006e00285430a6a00d421184270036129402886cf06ee4714033830926ee5034924915a80cf0bf426c81f8806b001424f82b319222ee447a819918ba09041138c95240a31ea00dc005093e0acc25280d3003600d461f81cb17722fc407f8c7e806b32440cf8bb88037001424f82b3094a01441bd841d0846006c9bb8067188a09e400286cf0a86) (ReplayFast.packedGroup 6 0x1ee00f8005006a0a0421440758e3a009c7584053872a0e1c5bf403585021094058803523da0aaa01ac5d300b9001600f81f9005a014c1408235006a10a421585dd000a47b403a9163055501d60168009012900d603a8281003e014c2f4802d00120a1c03d843117ea02ac08d8047015a03b40be80971d4e2f6401a4075850200b4004801f00ea02a4218407580a602ac2f48281005a002400f8425014a02b49028074815b02b475386b30c7502b68e9850681570fdc0298bf5008e17a40fc8281046a00b4004801f01d6094c06384310156032c05690a701a20a9404b8bd919463a9c052863a81a344b415440cb805a07e4140823501d6014c5fa80c70156007c218800908ce18c40d786390bee2f6475390cf04d6420c0688d85045a08747e740c7805a0024054c07b014b005c0bf4095850e01ea029c09500a647b404a8053005a00240fc807b050e0a042128235000a02c41554005800a41ea04ac01f00a60a0421585db23a607e415d876880a7007c04a8053086211842174053812a00b40fc815100a60a0411a8c6d0002092403d4095803e0a0404d8053005a01ec11880a5015208dc04a8e12815300b404a8e1e814b00b4122823b02fe040c708409b850210c203ec32100c101be0fc82ba80bb0b14149401f80ba007c16f823322b501762fd860f082e00e614085d70135007e00f807d083201bc44c401f80fa007c140805d0b5e10342089215014a01241498541087e10cc0298039010a084c9c8810d05a65092052c281013707e404d40a1828e0d4202ec28100ba07e42e485e301373294133405d83f2017203ec28103f217ec20b85dd0b92017621e859700920c3a00fc281003e018c059805d226e10641004063858a01f202ec01f005a0a04059805d0c62182496782c50135007e0508281080607e4052806308324fac072823521fa088400f82870556001407340a5850210cc03792ce8143002414082df058a08cc967809b850201f4031841901ee4faa04bc5c904de081a04ac10302fd020e0418009056600a454f86e317d22e8c3a6830120ea291c9128b4a81072dcc1c3828304a2056c0928083091a1d4c3a787350f1e042ca1183c90182291c1d182ae8107117401440819d160664781407b80f6078c0298efa80f701ec7538081084e3c02040c151005a01ca03dc4271e021094213841f005a01cc16283090bae474c01ac0e10061007e0048433003e10a420180e5183a3f6a016c28300120ab4141802d010610c42198241003a0aec5fa90fd04d900b6041828303ce045409082fd001200b41468179055a007418e402d81060a0c0f38121012a0bf4004802d0f8a00f401a827702960bdc034842b22f2321c38f82ac806b00d41418009050a07fa01ac283010600d40e68080806b0a0c004828a805b0a0c004828b01060a0c09081650c1a030404a832300f619ac01a8241059e099c2b6809707560e1c1e383ab0f1a1e4483a871503b2291c0168a4a812f020c14180818242030400482d480f7020c141812105fa01ec04080a5190e04ba040c28300120ab203dc09500120d2a03bc07b0012020c0a88ea700ee02040bf8b6b191228d2040c05300f605447538281068607a478b407b8102025c02981b90fc648840a9807b22261fda04bc427083e0454749831301c63a9a040c08300e501de041828505be0a14264800903fe109c02982a702e600240bf8029034a027c0874067850a132201ac035270e1764048868e808301cc0fc8266806f17049ea40358b663622007c097020d002600780090ed1003e3568009806e0b84004828d01220a74257841b084200d406c865f0585002601b820d05c20024141809505fa04841a4900d0156426c04d83e6801300dc1068067069201dc0048c05213605441708bed01020f9c060800f22fe255c102814d0082360a03bc5fd240a06d48954009806e019c1a4820d05c22fb4004807724724fbc040920503ed020684d80811d420aaa03bc03700ce0d2484d820d05c202849018ea100ee255c08c8fcb1ff208b46f04077a40600dc1a4820d17da010403b40818c5e0f9c06a80c680cf00dc10681bd00ce17f404080430479020601b80670bfa083404091e90479020601b820d037a06ec0bb920901be0582033c0370c1e17741068113047900de033805305c2032c0728403010206e40d4803702aa0582040c06700a60204272818f035a0a5c02081e30151032e0728403051e0a3404884af23fe0c540d68bce8103108c04040678196056c06580670692063494882e1051e0a5408a8643025207b44ab822883db10c40c6815117da079c17e812103ae103c05e808901dd032e17080670692063402080cb1e16190c8c7829d095e105406c40cb8082032a0c6c42f09c622620adc28302fd019e0a881bb02b610bc04a84ff00ce3f6a0adc1bd09ae1f8a0aacd3d01bf0d2404a937d01d6037c08c8041027a38e206fc0ed01be010478440df869202540bf409182aa056c06f81ed0692195c11f842301220c5c9be818c847f0a3415d881283db07b440940df81be014c0dc41ed851a0bec5fb86f683c73c0c3638f0482b70a040ad4099847e07b40f18099232e147413c84e504be10740f442799d1a09e42138423083a3c647888f130b9a01642f6840b0f461e6c1f980331a5a1f8c769865f0bce1a5213cc0731e29))) (q (q (ReplayFast.packedGroup 6 0xa0c16280f11e023c1c0088f050132109420f8efd061211242e880551c7204446fa802f065a0fc202ac02d05663bfc78182831e0203c428b805481333c0c1418121024636740428081033e07c473540119e0600b4141860d013204840918d9d011a196c0308081033e004473540999e0e172c1418f011e060b1401680f101323bfc20c8efd0612112415982550f7a1e6c28e83ec81333c1c1418f0101e20a7c71c811105a237d404bc44d005102566d584491b4100fe01f804f82a2204a01fc0c301da025c14180990246026c0578095007e0af41678241005a0acc061814505ba36dc0148c850a3a2e3c5a58ba3153e11ec027409b812a026401f82bd01ae0afc01682b30186060445a81fb1b6d026604a82bd01ae026415f4097812a0af406b82bf012e026603f81811025025e15f80c31e1200fc97b8096807f0a0c09182bd01ae036c15f8145007e48740c0932a812f025c11682391ef9025e6dc82231b890256142828303fd01d61418121023a048a023c283024201d40168047050610c421585db012a075c14c4095812a0c4404b82830575025e0328283086210ac2ed8075005a1d140c2918b053245e409890e309b9025603a81f9005a0a0c04d4075850610ac0a2810d03ae45e2023c1870ece04c406c401d810a0a0c0238165003a10a4195819b013206547388f4b063e3b6200ec283003a3d02023c28301523a4c141806b01623f9c7e08047045e40ea023c0b1050600b40238dd700fe02b4947812b1d0a025403a806b1f82016c2fa84090f461e6c7f3807b084a028404b8111269640941ec80ab06b609cc820844f07e9025e1418fe7023e025c9a540b18506025402380751b4a01fc05680b10be600c2058c6ad015b0a0c08a80d91a0a0892054c2831d263c541418f410506021402381a11b4a02d4738409585060254749808501520a0c05880ac812b02a40428283012a02d40598f14816b01fc01680b5028a452a05ac12b005a4d0a059c2831e820a0c0d08e708163066c7a040aba46602aa056c2831e2902ae5fa842a815302a4055828322a502ae14180a9114a10a48518283049a1ab2054c075012a007405284250506092c750903f0906397c08880ff04220ca2052c02d06a1007604a81e500fe0a0c0528ed90bba081c8e99163003a1bdc04282830112045406c871d0a2e234c82340a5812a029403a8425010a0a0c054851d1fca088c7ee40a9815201d4042851d00b617d420587a30f3610941418d050f3a409a054c5170109029605282831ddd02968f68094812f025c9c64095808e0a0c6d2407b8506070c0e0821317a1011e03d82831d260a0c04a806b00e210c42158c850bb600b41418047053208d404dc2bb030d025e1388cb0812b00b4030807b05063a4c03882830242048c0f8819c80f701ec042c02d00c101ee141847080eb0a0c79a406f89fe061a036c285029d018e004806080bf00f4a2380b6806b13dc880401f868a15fc084400582a2001400f8281006a10ac2ed91d30ed100d6002801f0135003684190ce800b001414081f9046900160028151003e0a0401a800d00da01bc03a852f023e02cc031805f000101d600f800d02a20014140803508520fdc030806d00de01d403d851720a101ee1fb8b9d172a292c57581432282456c3ad8bf50e9e00740ac4075841625c431d8b9d172a292c5758559028645041d980cf0eb61d7c3a7876f06ae0722037c00502a201b4030801f050200d421483f7001a01d4037852f0a2e41444b8813880df00340a88005003e0a0401a842907ee0184036806f00eb2e745ca8a4b15d6050c8a082b70eb62ddc3a7824b02b101be03c821b0852145c2db815f17e901b60028151238a05d4006813d006a007c14091ef00c210a41fb806f02fe0ae40368aea80df009c716406d857228342438ae680bf03c4782831f1c720a7c77f405d820a0c3a01ac425050201740028151030e00d201cc2a3060500d600f8005001a0544212828102d6174c13e81f904ce00d48e98039016603c465280490002110c8d480dd0dbe017c469812d1ea5017e0368325016900e68e28ea702ea04e201ac4250071003602f800500c20864006807b0076007c01a828107ee0fe4109806f02a2021403a8323012e047c04a915b00d604e45bb83391739025e02f807b05d215b40028281010a0c8c0a88075003e00d403783f700c2030c00685d301660aac5fa806b000204e418f81a706722dda042c15100ea01ec0028281058a01bc02f821904260fe401d801f006a0214233811f0666025604b80510542182a042c28103f211bc2e980b317ea0cd203ac05f000a01ec0068035050201d48ad8bf5003a0ab203ac06f050201ec1fc800d0c0e172431082ac80df01ec02f8219042600141408079043e00d48ad8bf500a202cc107405180a24a4468b8bf480bf01ec01d801f000a0a042538085150e0aac02f806f1d4e01d48f8863a80eb0aac75391f101f5003603d803b003e001401a8281077201d400684a7010a2a1c1fc88cb00be081c1b18507000208ec1328e8712f5003603a83b900f6001401a828103f2030c006808900c22fd41fc8151058a02940c3846f0ba6000411d80271d2d01d604a800500c2030c0a881870d5a01d2052d0d70c7a03746604095877201ec01d801f000a129c0428a8700be0d8c283863b1d4d) (ReplayFast.packedGroup 6 0x8c173404d80020132052cea5000502868b68002813f000408b409d8356000a04dc30d000502666998002812f08540014095a22e000a049c0f3000502460808002811f00049f0408d80024faa044c00127d9021e0119352810b4d94001407f838e000a03dc023198901e6000802319d901d622e800280df008c84f4069813a000a02ec0c50005016e04f800280b3000405d4055800203a2028c0230a95012e011827a8093008c131401d8002008c86d801c80830004011848d0081011e011829a807f0ec4093403d851a2ff2019c03303c100e603b81b6806b006c1634031851a1362017c023051a00dc26a9242805b00b416d9245067e190c004815d17f500b69228ba280470a3c4094013851a024414784af053a006c016802f0062152c0a88023002607745ba40238256443c0118093057900c6017802d012206fc8b7800102a245f4000872502fd00960008024805f0004016829d051e07ac257831705821a3401781c3038215240118b7521d616e40d882d7004b00940bf402f80360e5c146854b08ae068c1e782ef003100b60ab83fd062d00ae25884d30d5217e42174027853a0b8c18a8605082a43ac161401d8eb2152a008d06f075615f437781ef1b910036000828d095e3922001c17f00030a0c07880110002007400680031e863d740138f390172016c779802f2491009e006801d0061000e006801d000600442eb8141022203fc19d400d803a0004015800d050603c40908da51b5a36a46a88da30172016c02c8d9b240a364a00ec03500210006008860d0072007401a8000803b0a0c2184001804e00e4001807f000203046df803d008e007411d8ed700a20a841178eec803b009c01c801d0056003401f802d01e211dc05c8a4300b201845ca82451836139c0b64047800200f403f80031b7e009c11d8ee100a20a841178ef68003009c01580110506047c024823b000100f614180390c1a10a201cc02b007a00e2018c419006100f61418221027d00e601590fd004e00e420c8876807300ac87e802710ee00c6001802b21fa0aac0b88011022208040fa4027800600ac006828301e23c046ce8079004e106487e841f228e3bf478280310555009e00880271e0a00bc8d440278022009c01ac617005e1942013ceff0bda009c745805905063c04078808f1e1100c6088804a804f00ac0134003805a00ac01f8187005a0044018803500c2107c2eb91d301da000c0158038806b00c4001802b007e00b40788035008e106400e803d0a5e01547898e8d00b202e202ac031000600d40238419005a00fc015801d007a14bc02a805d08ee303202ecb95048a033202ac01d005600b477d8f031dfe3a2c23b819b09d2276a025c32f1be9011e1418011006200ac01f803d0222017402381f523cd011e1418428807b0a0c0088003023e0124199403581da3d7400180ed1aae3c72001c0110c46000c05281e5079e00c403f802f235251748ad942704e64aa2018c00d002200fc1418121024636740468049110e4d546cd402f8b7600140fa402b85060a740a88011007e00b40178031024200ac02580f4806300440a881f505060a7415d8241247a045413e803103b61aac4eb40318bae107c8e980d8805f0a0c00882bb04820544320808905150036008803f005a0a0c0388121024600bc01880350bae204c0a882bb04fa0a7407a824122ce012c3c3800c806b0a0c0388123002210cc0438c86806301c400880310506048c21884330cb643f42f0824c80632f4c008402f80e20044015c2830242048c046803f0bde07c413e802702a20aec14e81a30482321c0358433029200343204027807e00b40c34011850600c40088035005e369c7a8802b1e4e075c01f802d04723b6c2f4824d030e00c474a8283002200d40178da71ea200ac79381d70bd20934016802700c100c60178011050602140188191007a06640cb80470862485c11c8e88808f00c4042803d0332004401a8e9900563a3c20b82471d2d00f6141802f024602140188191007a0484046803f005a364c3938d9f008e01a4077802702a20a7405e815d05f230b2013c03f004d011e01780850062364c1418115007e0c4c0134031805e0154018804680ab00bc0428075050601540cf8035058a02541848028806300bc042807500aa067c016803f00de00c420b86bb1b510156141802f0242048c03581f10022363c1168e68806b0a0c017812302423d046d280850332067c74981f11ce100be14182c5005a01c403c802f023e015400e807b191a3d0420c841f06123d0c15980971e2a026474981951ce2142c8808035053a090494386c11e910266141801d083e3d0c01f802d00de02fa04bc02d0506066c0d08e9301a639c202ac02d05060b1404b841906120acc20f807101320d1c04d90fd00aa414204dc28305760a741208b8f0a3a05a204cc02f00f2025c20c8283058a0c2404c802908fa3b3c11086010ca203b4145825b0772267204cce45045638f204bc81300fe02b202ac517172900be016828302220b4415980c100e2004401f80f1005e015404b88050832007404c8245013617b40508477049e1eec8ae840503a6290a050cf63089a381204dcf3b089a37ea04cc01d00221fd41178df3089a3bd204bc11105060b44014405585060b447008f43012e3d6a017c28302220b4421280a68023)) (q (ReplayFast.packedGroup 6 0xe40004003801a01b40014013801a01dc0004011801602b4007c81300022314001400d902600040bd80028017204c00093270005002600080cd000500160df80038006002451a800b000a0a043c7874f012a00a2000c00100c1002e0048a70800f000c46e8034800b02f4001c06300030004003818f000600140c8804f015e0094048801b0016024c047873904d1002e00480010006013c05380c68007013c00080a7000600b4005839707320164008400b8016006c0038003000a0644006800f0026005c301401380020af40df818f04fe02cc1b9804c801f0004006800b07760f54130801b057a06fc0538005000e06440c5818f0c8248f43b293dd0a5601bc007804d06e604ec17a82d8801f32bc148400d8016006c00083bb057a06fc053805900f209a4059876527ba3dd2005c00107760af40538005000e06440c5809100d6016403c90cf27ba02ca001c001057a06fc0538005000e06440c5828d047e012c00d83d100160034183800300a1003614680010776063c2a084af00f5002e00d828d00020eec04381bf000a063c0098fd300f63aac93a8c32800f00240078007000a063c0068151002a291c054851d01a230ec0054015800a00040098026801f063c0ae800d008e0a7400d84af051a017c006818f02ba0a7400d84af051a00540038001000a011c069801d01ba0ee4007400d800e0082005c081000a372a003c001000e0714002818f037e0afc006815d0d3208fc023800b003600bc182803d1d4e3824209802a801b000415f818f02560af4032818900020e5c15f82bd00ca0b2c1dd81bf000e00140c7801302a2452c8f1800b00860154645800d237200640228005010614746db4019800a106c048400d82a210bc21984ff09f2098400d801905da0bcc0644007800e063c05f815c800f02fc003818f22ea00041cb8217221d001e0c9800580120014003823f001a001421182c30041001e5238001001a04d4003400d831e008c006801f13f6029c00040238d5a007e0028021003e0b3420e823e803f00140c7801f03a2107401185068043132c0048374803f00240028a47000f0024002927914a100160008301000e063c15f809f05b600b40028088800f000415f818f000e05440444007800e000415f818f001a0222008c0010602190447d80c51c05001e00082bd02e6063c15f809f016e0eec043808d0076001c008801780020c040518c728023000418086411ea23cac76f8e030a3a01a401940078016000415e80211916032a002c31700ae10641664003806e457a000c007000200141a2800300222e8c54f855f013500461a2855923ba1d5c41287fb01362aa2002c001000e0b945b94003868a0974001800100a6001c00b8ba3019e157c1e5878d0f1e1d3c83e807511024764336867500222e3a001c00100a6001c3a4874b0e9e1e446ef908716e500060038001000a2dcc0a1801f0e921d3c0018029215619ac07c8b30803f00140038b73002f050c28e809c800b001c1a280050042005c0c7807d068a421c5ff878d0a4641bc97186a11695001600083450756026401490ab0d0a0012000c00700020e1c1a286f1153e02e404d8523007e2d2a00bd04519f100060048007146a2dcc06d8a890a3a0e448b08c231aee01c40b28067031e02d41e180011c35001e0038345008e00a41d58098800f007c164802916d6157402d8031002e1d4c3d880c107d60c5c16181370cd62cc400380210f2e344c5bf4031803e0b245b58ea7006200841588b3080632dac7538577005210dc039879700622dfa00fc0470052157400f8ea70a2e01040108133166101060ea8b7f003e3a9c01490730d16188c020813700fe1d4c3d880c316d5010628b83070952080c598401f801200a446e8a35037e0a342578051086a005c3a887790ea61ec402d855d00822dac598845301860fac3118317058604dc3358d1311a22dfc8398020802f0214052807f16fe06cc01040098012012404580170012017400f404980920714004805d012e4cfc5ab40978012025c0148395076e028204bc00900ba4d6c0a88ea68093073c0248281012e02ac014805b1c150126004805d016238fc0248072816301240e7800901aa00a4055805b1bf901260fc8048812f002402e8e4c802f002404b80b120ea1e341d4838700c6005c1e4409780c60024045c08b009e0354014800901ae188c21b857f012e2dcc0188b7f20e600841db80ba812f016c2ae8009086e15fc04b807f098a12f484c408b81163a9c0a880d8812f00243a69075012d0366014805b001201740e78e41015637fa045c00900ba4d6a004c04f00122134159400980120ea4027808b01320cc45a2408b9b1a2cd2004c00916d5017e01280508063157402d80850e9a1d4c3ab87c10f622094254845321120fac33580308047022c06c40039872000a006c02300190006000805e81bb000c000827480db000403640db864e000a06bc1630005035600080fc80e7000403940d38002072a068c2890005033e0f98002802f005c00140cd8412000a065c00102cd00660118018818f000412b40c58002060a061c1df0005030612c8002817f008c17f40bd804607fa05dc16f000502e60008250816f000454340b5856a000a059c001048502c68098002815f00047c240ad80024f5a055c0011c1d02a60008fe2814f) (q (ReplayFast.packedGroup 1 0x240098d9c800300240008ed08007204c00792028003000c0008013001a505a001c0150022000c0b080110016001c0068813000a000c0fe4015801a) (ReplayFast.packedGroup 0 0xa000400480031dd100061138000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30508 : (runProg 6 (evenMask 217) (s30508,get4 s30508 0) p30508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30508 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,Z7688,(R u1 Z4 1)⟩,⟨Z927,(R Z5223 u91 91),Z927,Z927⟩,⟨Z1763,Z6064,Z1763,Z1763⟩,⟨(R u113 Z2613 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4334,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1146,(R Z5456 u103 103),Z1146,Z1146⟩,⟨Z1993,(R (R Z6306 u16 16) u80 80),Z1993,Z1993⟩,⟨Z2966,(R Z7235 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z366,Z4736,Z366,Z366⟩,⟨Z1354,(R (R (R Z5594 u56 56) u91 91) u120 120),Z1354,Z1354⟩,⟨(R Z2236 u108 108),(R Z6486 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3317,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z556,Z4923,Z556,Z556⟩,⟨Z1500,(R Z5789 u103 103),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6716 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3575,Z7499,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7734 u108 108),(R u65 Z32 65)⟩,⟨(R Z988 u91 91),(R Z5249 u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u100 Z1856 100),Z6118,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2731,Z6988,Z2731,Z2731⟩⟩,⟨⟨(R u14 Z264 14),(R Z4491 u91 91),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1191,(R (R Z5495 u56 56) u120 120),Z1191,Z1191⟩,⟨(R u100 Z2069 100),Z6350,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7307,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4775,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1386,(R (R Z5639 u56 56) u120 120),Z1386,Z1386⟩,⟨(R Z2264 u36 36),Z6534,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3352,(R (R Z7442 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z581,Z4964,Z581,Z581⟩,⟨(R u93 Z1535 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6783 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3642,(R Z7550 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R Z7800 u108 108),(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),(R Z5287 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1920 u103 103),Z6178,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2784 u120 120),(R (R (R Z7075 u16 16) u80 80) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z300,(R Z4591 u103 103),Z300,Z300⟩,⟨Z1215,(R Z5530 u91 91),Z1215,Z1215⟩,⟨Z2146,Z6410,Z2146,Z2146⟩,⟨(R u60 Z3066 60),(R Z7370 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u14 Z471 14),Z4817,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1429 60),(R (R Z5680 u91 91) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2322 109),Z6584,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4996 u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R Z5982 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6810,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3703,(R Z7605 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4196,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R (R Z5427 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1963,Z6242,Z1963,Z1963⟩,⟨(R u113 Z2928 113),(R Z7156 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,(R (R (R Z4635 u56 56) u103 103) u120 120),Z340,Z340⟩,⟨Z1317,(R Z5564 u103 103),Z1317,Z1317⟩,⟨Z2187,(R Z6450 u88 88),Z2187,Z2187⟩,⟨Z3198,(R (R Z7407 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R Z510 u78 78),Z4850,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1484 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R Z6644 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R (R Z7477 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z772 u80 80),Z5036,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6018,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6878,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3739,(R Z7649 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,Z7702,(R u65 Z19 65)⟩,⟨(R Z933 u84 84),Z5228,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1788 u36 36),(R Z6076 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2617 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4353 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1154,(R (R Z5460 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2002,(R (R Z6316 u16 16) u80 80),Z2002,Z2002⟩,⟨Z2990,(R (R Z7293 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z375 u16 16),Z4740,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1358,Z5606,Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z6496,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3321,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z562 u91 91),Z4930,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1504 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6734,Z2435,Z2435⟩,⟨Z3596,(R Z7509 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7749 u108 108),(R u1 Z37 1)⟩,⟨(R u20 Z993 20),(R (R (R Z5254 u56 56) u91 91) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R u100 Z1865 100) u108 108),Z6130,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2754,(R Z7015 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z276,(R Z4507 u91 91),Z276,Z276⟩,⟨(R Z1196 u88 88),(R (R Z5504 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R (R Z3046 u124 124) u127 127),Z7317,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4782,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1416,(R (R Z5655 u91 91) u103 103),Z1416,Z1416⟩,⟨(R u45 Z2302 45),(R Z6544 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,(R (R Z7447 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z590 u16 16),Z4974,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3651,(R Z7567 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4035 u56 56) u120 120),(R Z7820 u108 108),Z88⟩,⟨(R u20 Z1009 20),Z5296,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1936,(R Z6188 u88 88),Z1936,Z1936⟩,⟨(R u63 Z2804 63),(R (R Z7079 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z315,Z4600,Z315,Z315⟩,⟨(R u29 Z1255 29),Z5536,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6418,Z2156,Z2156⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7381 u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z483,Z4824,Z483,Z483⟩,⟨Z1451,(R Z5687 u91 91),Z1451,Z1451⟩,⟨(R u109 Z2326 109),Z6592,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3433,(R (R Z7465 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5003,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5990,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6821 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3708,Z7620,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4220,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R Z5435 u103 103),Z1111,Z1111⟩,⟨Z1971,Z6260,Z1971,Z1971⟩,⟨Z2942,(R (R Z7189 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z349 u103 103),Z4652,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,Z5570,Z1330,Z1330⟩,⟨Z2198,(R Z6458 u88 88),Z2198,Z2198⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,Z4869,Z518,Z518⟩,⟨(R u93 Z1488 93),(R Z5727 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z6658,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3528,(R (R Z7484 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5047 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6887,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3759,(R Z7661 u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7712 u108 108),(R u65 Z23 65)⟩,⟨(R u20 Z945 20),Z5236,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u100 Z1801 100),Z6084,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2682 49),Z6948,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4379,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5475,Z1167,Z1167⟩,⟨Z2034,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2034,Z2034⟩,⟨(R Z2994 u124 124),(R (R Z7298 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z380,Z4745,Z380,Z380⟩,⟨Z1370,(R (R Z5621 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2246,(R Z6508 u108 108),Z2246,Z2246⟩,⟨Z3328,(R (R Z7434 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z567,Z4952,Z567,Z567⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5821 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6752 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3616,Z7522,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7776 u108 108),(R u1 Z44 1)⟩,⟨(R u20 Z997 20),Z5261,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6138,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2770,(R Z7061 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z286,(R Z4523 u103 103),Z286,Z286⟩,⟨(R u20 Z1202 20),Z5516,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2115 109),Z6382,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7341 u88 88),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4804,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1420 60),(R (R (R Z5659 u56 56) u91 91) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),Z6554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3392,(R (R Z7451 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z599,Z4980,Z599,Z599⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5958,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2507 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3675,(R Z7575 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4079,(R (R Z7831 u64 64) u108 108),(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1945,(R Z6208 u108 108),Z1945,Z1945⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7083 u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z321,(R (R Z4607 u56 56) u120 120),Z321,Z321⟩,⟨Z1278,(R Z5551 u103 103),Z1278,Z1278⟩,⟨Z2161,Z6428,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z499,(R Z4830 u103 103),Z499,Z499⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),(R Z5696 u91 91),(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,⟨(R u45 Z2332 45),Z6606,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5008 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1645,Z5998,Z1645,Z1645⟩,⟨(R u49 Z2528 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3718,(R Z7633 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,Z4231,Z141,Z141⟩,⟨Z1127,Z5441,Z1127,Z1127⟩,⟨Z1975,Z6282,Z1975,Z1975⟩,⟨Z2952,(R (R Z7194 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z353,Z4676,Z353,Z353⟩,⟨Z1342,Z5579,Z1342,Z1342⟩,⟨Z2209,(R (R Z6468 u88 88) u108 108),Z2209,Z2209⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z531,(R Z4877 u103 103),Z531,Z531⟩,⟨(R u93 Z1492 93),Z5733,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2384 45),(R Z6672 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3551,(R Z7489 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5211,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1735 u36 36),(R (R Z6044 u16 16) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3764,(R (R (R Z7672 u64 64) u88 88) u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,Z7721,(R u65 Z27 65)⟩,⟨Z981,Z5242,Z981,Z981⟩,⟨(R u100 Z1848 100),Z6096,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2713 113),(R Z6971 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z4448,Z247,Z247⟩,⟨Z1172,(R Z5483 u103 103),Z1172,Z1172⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z6332 u16 16) u80 80),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R Z2998 u124 124),(R (R Z7302 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4770,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1382,Z5632,Z1382,Z1382⟩,⟨(R u60 Z2254 60),Z6520,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3337,(R (R Z7438 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z574,Z4959,Z574,Z574⟩,⟨(R u93 Z1528 93),(R Z5830 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,(R (R Z6779 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3632,Z7533,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3984,Z7794,(R u65 Z64 65)⟩,⟨(R u20 Z1001 20),(R Z5277 u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u45 Z1885 45),Z6156,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2780,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4539 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1207 20),(R Z5525 u91 91),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2136,(R Z6402 u88 88),Z2136,Z2136⟩,⟨(R u60 Z3056 60),Z7360,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u14 Z460 14),Z4811,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1425,(R Z5674 u91 91),Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z6572,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3399,(R (R Z7455 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4989,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1581 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6802,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3684,Z7588,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z5422,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1953,Z6224,Z1953,Z1953⟩,⟨Z2893,Z7126,Z2893,Z2893⟩⟩,⟨⟨Z329,(R Z4627 u103 103),Z329,Z329⟩,⟨(R Z1304 u91 91),(R Z5559 u103 103),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2183 u108 108),Z6436,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7403 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4838 u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1473 29),(R Z5717 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6630 u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3460,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R Z750 u13 13),(R Z5029 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6008,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z6862 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3733,(R Z7639 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4247,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1142 u88 88),(R Z5449 u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1984,(R (R Z6298 u16 16) u80 80),Z1984,Z1984⟩,⟨(R u60 Z2959 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z359,(R (R Z4695 u56 56) u120 120),Z359,Z359⟩,⟨Z1347,(R (R Z5590 u91 91) u103 103),Z1347,Z1347⟩,⟨Z2230,(R Z6476 u88 88),Z2230,Z2230⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7421 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z543,Z4887,Z543,Z543⟩,⟨(R u93 Z1496 93),Z5741,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6690,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3566,(R Z7494 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z883,Z5216,Z883,Z883⟩,⟨(R u100 Z1750 100),(R Z6054 u88 88),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2603 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3774,(R Z7682 u88 88),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3818,Z7693,(R u1 Z8 1)⟩,⟨(R Z930 u84 84),Z5224,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4336,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1147 u88 88),Z5457,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,(R (R Z6310 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2978,Z7239,Z2978,Z2978⟩⟩,⟨⟨Z369,Z4737,Z369,Z369⟩,⟨Z1355,(R Z5600 u103 103),Z1355,Z1355⟩,⟨(R Z2237 u108 108),(R Z6488 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3318,(R (R (R (R Z7427 u16 16) u80 80) u88 88) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z559 u91 91),(R Z4925 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1501 29),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z6719 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,(R Z7501 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7739,(R u65 Z34 65)⟩,⟨(R u20 Z990 20),(R Z5251 u91 91),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1857 100),Z6120,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2734,Z6990,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z265 14),(R Z4492 u91 91),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1193,Z5497,Z1193,Z1193⟩,⟨Z2071,(R Z6354 u88 88),Z2071,Z2071⟩,⟨(R u60 Z3009 60),Z7310,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4776 u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1413,(R (R Z5643 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z585,Z4968,Z585,Z585⟩,⟨Z1553,(R (R Z5848 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2485 u80 80),(R (R Z6784 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3644,Z7554,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4019 u103 103),(R Z7801 u108 108),(R u65 Z69 65)⟩,⟨(R u20 Z1006 20),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1924,Z6182,Z1924,Z1924⟩,⟨(R Z2786 u120 120),(R (R Z7076 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z308,(R Z4592 u103 103),Z308,Z308⟩,⟨(R u20 Z1218 20),Z5533,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2150,Z6412,Z2150,Z2150⟩,⟨(R u60 Z3067 60),Z7375,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4818 u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5681 u91 91) u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2323 109),Z6586,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3424,(R (R Z7462 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4997 u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1627 u16 16),(R Z5984 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2516 113),(R Z6811 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3704,Z7606,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4200,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R Z5431 u91 91),Z1105,Z1105⟩,⟨Z1966,(R Z6246 u88 88),Z1966,Z1966⟩,⟨(R u113 Z2933 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,(R (R (R Z4636 u56 56) u103 103) u120 120),Z343,Z343⟩,⟨Z1323,Z5566,Z1323,Z1323⟩,⟨(R Z2188 u108 108),(R Z6452 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3207,(R (R Z7408 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R Z511 u78 78),(R Z4851 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1485 93),Z5723,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R Z6648 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3495,(R (R Z7479 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5038 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6020,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6879,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3741,(R (R Z7653 u88 88) u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7705 u108 108),(R u65 Z20 65)⟩,⟨Z936,Z5230,Z936,Z936⟩,⟨(R Z1789 u36 36),Z6078,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2626,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4356 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1155,Z5462,Z1155,Z1155⟩,⟨Z2003,(R (R Z6318 u16 16) u80 80),Z2003,Z2003⟩,⟨Z2991,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z377 u16 16),Z4742,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1359,(R Z5617 u103 103),Z1359,Z1359⟩,⟨Z2241,Z6498,Z2241,Z2241⟩,⟨Z3323,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z563 u91 91),Z4932,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1505 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2446,Z6735,Z2446,Z2446⟩,⟨Z3613,(R (R Z7511 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7752 u108 108),(R u1 Z39 1)⟩,⟨(R u20 Z994 20),(R Z5256 u91 91),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6132,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2757 u56 56),(R Z7017 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z277,(R Z4508 u91 91),Z277,Z277⟩,⟨(R Z1197 u88 88),(R Z5509 u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z6368,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z7318,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R Z5656 u91 91),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),Z6546,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3378,(R (R Z7448 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4975 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5864 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2491 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3668,(R Z7570 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4036 u56 56) u120 120),(R Z7821 u108 108),(R u1 Z89 1)⟩,⟨Z1042,(R (R Z5299 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1937,Z6198,Z1937,Z1937⟩,⟨(R u63 Z2805 63),(R (R Z7080 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z317,Z4602,Z317,Z317⟩,⟨(R u29 Z1261 29),Z5537,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2157,(R Z6422 u108 108),Z2157,Z2157⟩,⟨(R (R u60 Z3077 60) u64 64),Z7386,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z488,(R Z4826 u91 91),Z488,Z488⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z5689 u56 56) u91 91) u120 120),(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u109 Z2328 109),Z6596,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,(R (R Z7466 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5004 u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5992,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6822 u88 88) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3710,Z7627,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4223 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨Z1972,Z6270,Z1972,Z1972⟩,⟨Z2946,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4657 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1335,(R (R Z5573 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2199,(R Z6460 u88 88),Z2199,Z2199⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4872 u56 56) u120 120),Z519,Z519⟩,⟨(R u93 Z1489 93),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6660,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3531,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5052 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨Z2575,(R Z6889 u88 88),Z2575,Z2575⟩,⟨Z3760,(R (R Z7667 u88 88) u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R Z7715 u108 108),(R u65 Z24 65)⟩,⟨Z953,Z5238,Z953,Z953⟩,⟨(R Z1817 u103 103),Z6086,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2687 49),Z6953,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4405 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1169,(R (R Z5477 u56 56) u120 120),Z1169,Z1169⟩,⟨Z2039,(R (R Z6326 u16 16) u80 80),Z2039,Z2039⟩,⟨(R Z2995 u124 124),(R (R Z7299 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z383,(R (R Z4747 u56 56) u120 120),Z383,Z383⟩,⟨Z1374,(R Z5625 u103 103),Z1374,Z1374⟩,⟨(R u60 Z2248 60),Z6510,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3331,(R (R Z7435 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z568,Z4953,Z568,Z568⟩,⟨(R u29 Z1509 29),(R Z5823 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3618,Z7525,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7779 u108 108),(R u1 Z45 1)⟩,⟨(R u20 Z998 20),Z5263,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R u100 Z1870 100) u108 108),Z6146,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2777,Z7066,Z2777,Z2777⟩⟩,⟨⟨Z289,Z4529,Z289,Z289⟩,⟨Z1203,(R (R Z5517 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2116 109),Z6386,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3051 u91 91) u127 127),Z7345,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4805 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1421 20),(R Z5661 u91 91),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2315 109),Z6556,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3393,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z605,Z4982,Z605,Z605⟩,⟨(R u29 Z1567 29),Z5962,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3679,(R (R Z7577 u64 64) u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4088,Z7840,(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z5418,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z6210,Z1946,Z1946⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7095 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z323,(R (R Z4608 u56 56) u120 120),Z323,Z323⟩,⟨(R u93 Z1286 93),Z5552,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z6430,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7400 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z500,Z4831,Z500,Z500⟩,⟨(R u29 Z1468 29),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6608,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3455,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5021 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6002 u108 108),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6831,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3719,(R Z7635 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4237 u56 56) u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1128,(R Z5443 u91 91),Z1128,Z1128⟩,⟨Z1976,Z6284,Z1976,Z1976⟩,⟨Z2956,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2956,Z2956⟩⟩,⟨⟨Z354,(R (R Z4679 u56 56) u120 120),Z354,Z354⟩,⟨Z1343,(R (R Z5582 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2210,(R Z6470 u88 88),Z2210,Z2210⟩,⟨Z3306,(R (R Z7417 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z536,(R (R (R Z4879 u56 56) u103 103) u120 120),Z536,Z536⟩,⟨(R u93 Z1493 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6674,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3555,Z7490,Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5213,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1736 u36 36),Z6046,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2589 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3765,(R Z7675 u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,Z7723,(R u65 Z28 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z5243 u56 56) u120 120),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u100 Z1850 100),Z6106,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2714 113),(R (R Z6975 u88 88) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4453 u56 56) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1173,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1173,Z1173⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z6334 u16 16) u80 80),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z2999,(R (R Z7303 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z401 u80 80),Z4771,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1383,(R (R Z5634 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2255,Z6524,Z2255,Z2255⟩,⟨Z3339,(R (R Z7439 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z575,Z4960,Z575,Z575⟩,⟨(R u93 Z1530 93),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2475,(R (R Z6780 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3633,Z7537,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3996,(R Z7797 u108 108),(R u65 Z65 65)⟩,⟨(R u20 Z1002 20),Z5280,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1894,Z6170,Z1894,Z1894⟩,⟨(R Z2781 u120 120),(R (R Z7071 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4540 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1209,(R Z5526 u91 91),Z1209,Z1209⟩,⟨Z2138,(R Z6404 u88 88),Z2138,Z2138⟩,⟨(R u60 Z3060 60),Z7362,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u14 Z465 14),Z4813,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u60 Z1426 60),(R Z5675 u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),(R Z6576 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3412,(R (R Z7456 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4991 u91 91),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1582 93),Z5974,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3689,Z7591,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4096,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R Z5423 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,(R (R Z6234 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u49 Z2895 49),(R Z7138 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z331,(R Z4628 u103 103),Z331,Z331⟩,⟨Z1307,(R Z5560 u103 103),Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z6440,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7404 u16 16) u80 80) u108 108),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4842 u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1474 29),Z5718,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),(R Z6632 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R (R Z7474 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z767,(R Z5030 u103 103),Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6012,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3735,(R Z7641 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4314,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1143 u88 88),(R (R (R Z5450 u56 56) u91 91) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1985,(R (R Z6300 u16 16) u80 80),Z1985,Z1985⟩,⟨(R u60 Z2961 60),Z7224,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z360,(R (R Z4696 u56 56) u120 120),Z360,Z360⟩,⟨Z1348,(R Z5591 u91 91),Z1348,Z1348⟩,⟨Z2231,(R Z6478 u88 88),Z2231,Z2231⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z545,(R (R Z4890 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1497 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6692,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3570,Z7495,Z3570,Z3570⟩⟩,⟨⟨(R u20 Z894 20),Z5217,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1751 100),(R Z6056 u88 88),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2604 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3810,(R Z7683 u88 88),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R Z7698 u108 108),(R u1 Z12 1)⟩,⟨(R Z931 u84 84),Z5226,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1786 u36 36),Z6070,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2615 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4340 u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1148,Z5458,Z1148,Z1148⟩,⟨Z1999,(R (R Z6312 u16 16) u80 80),Z1999,Z1999⟩,⟨Z2979,(R Z7265 u108 108),Z2979,Z2979⟩⟩,⟨⟨Z372,Z4738,Z372,Z372⟩,⟨Z1356,Z5602,Z1356,Z1356⟩,⟨(R Z2238 u108 108),(R (R Z6490 u64 64) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3319,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z560,Z4928,Z560,Z560⟩,⟨(R u29 Z1502 29),(R (R Z5798 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R Z6730 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3591,(R (R Z7505 u88 88) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7741 u108 108),Z35⟩,⟨(R u20 Z991 20),(R Z5252 u91 91),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1860 100),(R Z6122 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2743,(R Z6994 u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u14 Z267 14),(R Z4496 u91 91),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1194,(R (R Z5499 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u100 Z2074 100),Z6358,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z3016 63),Z7311,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4777,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R (R Z5648 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6538,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,(R (R Z7445 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z586 u16 16),Z4970,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6785 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3645,(R Z7556 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R (R Z7802 u64 64) u108 108),(R u65 Z70 65)⟩,⟨(R u20 Z1007 20),(R Z5290 u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1925,Z6184,Z1925,Z1925⟩,⟨Z2787,(R (R Z7077 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z309,Z4596,Z309,Z309⟩,⟨(R Z1225 u56 56),(R Z5534 u103 103),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2151,Z6414,Z2151,Z2151⟩,⟨(R u60 Z3068 60),(R Z7377 u108 108),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4819,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u60 Z1432 60),(R (R (R (R Z5683 u56 56) u91 91) u103 103) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2324 109),Z6588,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,(R (R Z7463 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z4998 u56 56) u91 91) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1628 u64 64),Z5986,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2517 113),Z6814,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3706,(R Z7612 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4207 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,Z5432,Z1107,Z1107⟩,⟨Z1967,Z6254,Z1967,Z1967⟩,⟨(R u113 Z2934 113),Z7174,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z347,(R Z4643 u103 103),Z347,Z347⟩,⟨Z1328,Z5567,Z1328,Z1328⟩,⟨Z2189,(R Z6454 u88 88),Z2189,Z2189⟩,⟨Z3208,(R (R Z7409 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z512,(R (R Z4855 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1486 93),(R Z5725 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R (R Z6652 u64 64) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3506,(R (R Z7481 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z774 u80 80),Z5040,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6022,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6883 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3756,(R (R Z7659 u64 64) u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7706,(R u65 Z21 65)⟩,⟨(R u20 Z941 20),(R (R Z5231 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1799 100),Z6080,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2628,Z6946,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),(R Z4375 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,(R Z5473 u103 103),Z1158,Z1158⟩,⟨Z2030,(R (R Z6320 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2992,(R (R Z7296 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z378 u16 16),(R Z4743 u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1363,Z5618,Z1363,Z1363⟩,⟨Z2243,Z6500,Z2243,Z2243⟩,⟨Z3325,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4933 u56 56) u120 120),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5817 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2456 u64 64),(R Z6736 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3614,Z7513,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R Z7769 u108 108),(R u1 Z40 1)⟩,⟨(R u20 Z995 20),Z5259,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u100 Z1867 100),Z6134,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2768,(R Z7056 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z283,Z4519,Z283,Z283⟩,⟨(R Z1198 u88 88),(R Z5513 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2107,(R Z6374 u108 108),Z2107,Z2107⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z7330,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4801 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1418 20),(R Z5657 u91 91),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6548,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3382,(R (R Z7449 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z593,Z4977,Z593,Z593⟩,⟨(R u29 Z1564 29),Z5954,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3671,(R (R Z7571 u88 88) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R Z7828 u108 108),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6200,Z1940,Z1940⟩,⟨(R u63 Z2807 63),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z318,Z4604,Z318,Z318⟩,⟨(R u29 Z1266 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2158,(R Z6424 u108 108),Z2158,Z2158⟩,⟨(R (R u60 Z3078 60) u64 64),Z7395,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z489,Z4827,Z489,Z489⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5693 u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2330 45),(R Z6600 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5005,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5994,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6823 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3715,Z7628,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4224 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1116,Z5437,Z1116,Z1116⟩,⟨Z1973,Z6278,Z1973,Z1973⟩,⟨(R u60 Z2947 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4659 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1336,Z5575,Z1336,Z1336⟩,⟨Z2204,(R Z6462 u88 88),Z2204,Z2204⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7414 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z522,Z4874,Z522,Z522⟩,⟨(R u93 Z1490 93),(R Z5730 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6664,Z2382,Z2382⟩,⟨Z3536,(R (R Z7486 u16 16) u80 80),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5208,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1733 u36 36),Z6034,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2578 49),Z6893,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3762,(R (R Z7670 u88 88) u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7716 u108 108),(R u65 Z25 65)⟩,⟨Z954,(R Z5239 u103 103),Z954,Z954⟩,⟨(R u100 Z1845 100),Z6088,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2693 49),(R Z6959 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4408 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1170,(R Z5481 u103 103),Z1170,Z1170⟩,⟨Z2045,(R (R Z6328 u16 16) u80 80),Z2045,Z2045⟩,⟨(R Z2996 u124 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z386,Z4749,Z386,Z386⟩,⟨Z1376,(R Z5626 u103 103),Z1376,Z1376⟩,⟨Z2249,Z6512,Z2249,Z2249⟩,⟨Z3333,(R (R Z7436 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z569,(R Z4954 u91 91),Z569,Z569⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6767 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3619,Z7528,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3975,Z7784,(R u65 Z62 65)⟩,⟨(R u20 Z999 20),(R (R Z5264 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨Z2778,(R (R Z7068 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z292,Z4531,Z292,Z292⟩,⟨Z1204,(R Z5521 u91 91),Z1204,Z1204⟩,⟨(R u109 Z2121 109),Z6390,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3054 60),Z7353,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z455,Z4806,Z455,Z455⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5672 u91 91) u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2316 109),Z6560,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3395,(R (R Z7453 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z612 u80 80),Z4985,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5966,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2509 113),(R Z6794 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3680,Z7580,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4091 u103 103),(R Z7851 u64 64),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R Z5419 u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z6218,Z1948,Z1948⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7117 u64 64) u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z325,Z4615,Z325,Z325⟩,⟨(R u93 Z1287 93),Z5553,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2172,Z6432,Z2172,Z2172⟩,⟨Z3158,(R (R Z7401 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z501,(R (R Z4834 u56 56) u120 120),Z501,Z501⟩,⟨(R u29 Z1469 29),(R Z5700 u91 91),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),Z6620,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5025 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6004 u108 108),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6855 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,(R (R Z7636 u88 88) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4239 u56 56) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1131,(R (R Z5446 u91 91) u103 103),Z1131,Z1131⟩,⟨Z1978,(R (R Z6294 u16 16) u80 80),Z1978,Z1978⟩,⟨(R u60 Z2957 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z356,Z4688,Z356,Z356⟩,⟨Z1344,(R Z5587 u91 91),Z1344,Z1344⟩,⟨Z2212,(R Z6472 u88 88),Z2212,Z2212⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7418 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z539,(R Z4881 u103 103),Z539,Z539⟩,⟨(R u93 Z1494 93),Z5736,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6676,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3563,Z7491,Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5214 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z6050,Z1737,Z1737⟩,⟨(R u49 Z2591 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3769,(R Z7676 u88 88),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,Z7728,(R u65 Z29 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z5245,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u100 Z1851 100),(R (R Z6110 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2719 113),(R Z6976 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4469 u91 91),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1186,Z5488,Z1186,Z1186⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z6338 u16 16) u80 80),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7305 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4772 u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1384,Z5636,Z1384,Z1384⟩,⟨(R u60 Z2258 60),Z6528,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3341,(R (R Z7440 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z579,Z4961,Z579,Z579⟩,⟨(R u93 Z1531 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u108 108),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3635,(R Z7546 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4003 u91 91),(R Z7798 u108 108),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),(R (R Z5281 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z1905 109),(R (R Z6174 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),(R (R Z7072 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4547,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u20 Z1212 20),(R Z5527 u91 91),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2140,Z6406,Z2140,Z2140⟩,⟨(R u60 Z3061 60),Z7364,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4814 u91 91),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u20 Z1427 20),(R (R (R Z5676 u56 56) u91 91) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2320 109),Z6578,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,(R (R Z7459 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4993 u91 91),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1593 93),Z5978,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3690,Z7599,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4107 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5425,Z1095,Z1095⟩,⟨Z1956,(R (R Z6236 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u49 Z2907 49),Z7143,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z332,(R Z4632 u103 103),Z332,Z332⟩,⟨Z1310,(R Z5561 u103 103),Z1310,Z1310⟩,⟨(R Z2185 u108 108),Z6444,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3183 u61 61),(R (R Z7405 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4845 u56 56) u91 91) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1477 29),Z5719,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6636 u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3463,(R (R Z7475 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z768,(R (R (R Z5032 u56 56) u103 103) u120 120),Z768,Z768⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6014,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6871,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3737,(R Z7644 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z178,Z4316,Z178,Z178⟩,⟨(R Z1144 u88 88),(R Z5452 u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1987,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1987,Z1987⟩,⟨(R u60 Z2962 60),(R Z7227 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z363,(R (R Z4715 u56 56) u120 120),Z363,Z363⟩,⟨Z1349,(R Z5592 u91 91),Z1349,Z1349⟩,⟨Z2232,(R Z6480 u88 88),Z2232,Z2232⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z547,(R (R Z4894 u56 56) u120 120),Z547,Z547⟩,⟨(R u93 Z1498 93),Z5745,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6696,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3572,Z7497,Z3572,Z3572⟩⟩,⟨⟨Z908,(R (R Z5218 u56 56) u120 120),Z908,Z908⟩,⟨(R u100 Z1753 100),Z6058,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2605 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3813,(R (R Z7684 u64 64) u88 88),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7699,(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R Z5227 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1787 u36 36),(R Z6074 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2616 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4348,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1149,Z5459,Z1149,Z1149⟩,⟨Z2001,(R (R Z6314 u16 16) u80 80),Z2001,Z2001⟩,⟨Z2989,Z7280,Z2989,Z2989⟩⟩,⟨⟨(R Z374 u16 16),(R Z4739 u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1357,(R (R Z5604 u56 56) u120 120),Z1357,Z1357⟩,⟨(R Z2239 u108 108),Z6494,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3320,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z561 u91 91),(R Z4929 u103 103),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5803 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2421 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3595,(R Z7506 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7746,(R u1 Z36 1)⟩,⟨(R u20 Z992 20),(R Z5253 u91 91),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1863 100),(R Z6124 u88 88),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2752,(R Z7009 u108 108),Z2752,Z2752⟩⟩,⟨⟨Z270,(R (R (R Z4500 u56 56) u91 91) u120 120),Z270,Z270⟩,⟨(R Z1195 u88 88),Z5501,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6362,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u63 Z3018 63),(R Z7313 u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4780 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1415 20),(R Z5654 u91 91),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2299 45),Z6540,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z588 u16 16),(R Z4971 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1555 29),Z5855,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3649,Z7562,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,Z7813,(R u65 Z71 65)⟩,⟨(R u20 Z1008 20),(R (R Z5294 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1934,(R Z6186 u88 88),Z1934,Z1934⟩,⟨(R u63 Z2801 63),(R (R Z7078 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z310,Z4599,Z310,Z310⟩,⟨Z1254,Z5535,Z1254,Z1254⟩,⟨Z2152,Z6416,Z2152,Z2152⟩,⟨(R u60 Z3072 60),(R Z7380 u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4822 u56 56) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5685 u91 91) u103 103),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2325 109),Z6590,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3432,(R (R Z7464 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z5000 u91 91),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5988,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6815,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3707,(R Z7615 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4211,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z5434,Z1108,Z1108⟩,⟨Z1969,Z6258,Z1969,Z1969⟩,⟨(R u113 Z2939 113),(R Z7176 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4651,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1329,(R (R Z5568 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2197,(R Z6456 u88 88),Z2197,Z2197⟩,⟨Z3209,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z513,(R Z4868 u103 103),Z513,Z513⟩,⟨(R u93 Z1487 93),(R Z5726 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z6656,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3527,(R (R Z7483 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z776,(R (R Z5043 u56 56) u120 120),Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6024,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3758,(R (R Z7660 u88 88) u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7710,(R u65 Z22 65)⟩,⟨(R u20 Z944 20),Z5233,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u100 Z1800 100),Z6082,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6947 u88 88),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4377,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1161,Z5474,Z1161,Z1161⟩,⟨Z2032,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2032,Z2032⟩,⟨(R Z2993 u124 124),(R (R Z7297 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4744,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1368,Z5619,Z1368,Z1368⟩,⟨(R u60 Z2245 60),Z6504,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3327,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z565,Z4935,Z565,Z565⟩,⟨(R u29 Z1507 29),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2457 u16 16),(R (R Z6749 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3615,Z7516,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,Z7774,(R u1 Z42 1)⟩,⟨(R u20 Z996 20),(R Z5260 u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6136,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2769,Z7059,Z2769,Z2769⟩⟩,⟨⟨Z285,(R Z4521 u103 103),Z285,Z285⟩,⟨(R Z1199 u88 88),Z5514,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),Z6378,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7336 u88 88) u108 108),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4802,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,(R Z5658 u91 91),Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,(R (R Z7450 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z594,(R Z4979 u91 91),Z594,Z594⟩,⟨(R u29 Z1565 29),Z5956,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3672,(R Z7572 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4075 u91 91),(R Z7830 u108 108),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),Z5305,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1943,Z6202,Z1943,Z1943⟩,⟨(R Z2810 u56 56),Z7082,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z320,(R (R Z4605 u56 56) u120 120),Z320,Z320⟩,⟨(R u29 Z1267 29),Z5540,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,Z6426,Z2159,Z2159⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7398 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z495,Z4829,Z495,Z495⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z5694 u56 56) u91 91) u120 120),(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,⟨(R u45 Z2331 45),(R Z6604 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z724,Z5007,Z724,Z724⟩,⟨Z1639,Z5996,Z1639,Z1639⟩,⟨(R u49 Z2527 49),(R Z6826 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3716,(R Z7632 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4227,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1117,(R (R Z5439 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1974,Z6280,Z1974,Z1974⟩,⟨(R u60 Z2950 60),(R (R Z7192 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4660 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1337,(R (R Z5577 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2205,(R (R Z6466 u88 88) u108 108),Z2205,Z2205⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7415 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z524,(R Z4876 u103 103),Z524,Z524⟩,⟨(R u93 Z1491 93),Z5732,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6666,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5209,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1734 u36 36),(R (R Z6042 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2579 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3763,(R (R Z7671 u88 88) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,Z7720,(R u65 Z26 65)⟩,⟨Z962,Z5240,Z962,Z962⟩,⟨(R u100 Z1847 100),Z6092,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2708 113),Z6963,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z4415,Z244,Z244⟩,⟨Z1171,(R Z5482 u103 103),Z1171,Z1171⟩,⟨(R Z2052 u36 36),(R (R Z6330 u16 16) u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2997,(R (R Z7301 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z392,Z4769,Z392,Z392⟩,⟨Z1380,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1380,Z1380⟩,⟨(R u60 Z2252 60),Z6518,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3335,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z573,Z4955,Z573,Z573⟩,⟨(R u93 Z1527 93),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6771,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3620,(R Z7532 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3983,Z7785,(R u65 Z63 65)⟩,⟨(R u20 Z1000 20),Z5266,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u45 Z1873 45),Z6154,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2779,(R (R Z7069 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4537 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u20 Z1206 20),(R Z5523 u91 91),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2122 109),Z6394,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3055 60),(R Z7355 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z459,(R (R Z4809 u56 56) u120 120),Z459,Z459⟩,⟨(R u60 Z1423 60),(R Z5673 u91 91),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2317 109),Z6564,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3397,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4987 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5970 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2510 113),(R Z6799 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3682,Z7582,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4092 u103 103),(R Z7852 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z5420,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,Z6220,Z1951,Z1951⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7120,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z328,(R Z4623 u103 103),Z328,Z328⟩,⟨(R u93 Z1299 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z6434,Z2182,Z2182⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7402 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z505,Z4836,Z505,Z505⟩,⟨(R u29 Z1470 29),(R (R (R Z5703 u56 56) u91 91) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),Z6624,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5027,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6006,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R Z6856 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3726,(R Z7637 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4240 u56 56) u120 120),Z172,Z172⟩,⟨Z1140,(R Z5447 u91 91),Z1140,Z1140⟩,⟨Z1983,(R (R Z6296 u16 16) u80 80),Z1983,Z1983⟩,⟨(R u60 Z2958 60),(R (R Z7199 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z357,(R (R Z4693 u56 56) u120 120),Z357,Z357⟩,⟨Z1345,(R Z5589 u91 91),Z1345,Z1345⟩,⟨Z2229,(R Z6474 u88 88),Z2229,Z2229⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7419 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z542,(R (R Z4885 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1495 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2393 45),Z6680,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3564,Z7492,Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5215,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1749 100),Z6052,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2602 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3773,(R (R Z7677 u64 64) u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,Z7730,(R u65 Z30 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z5247 u91 91),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u100 Z1854 100),Z6114,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2726 113),Z6986,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4483 u91 91) u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1187,(R (R Z5490 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u100 Z2067 100),(R (R Z6342 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4773,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1385,Z5638,Z1385,Z1385⟩,⟨(R u60 Z2261 60),(R Z6532 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3351,(R (R Z7441 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z580,(R (R Z4962 u56 56) u120 120),Z580,Z580⟩,⟨(R u93 Z1533 93),Z5841,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6782 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3639,(R Z7549 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R Z7799 u108 108),(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),(R Z5285 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1906 109),(R (R Z6176 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),(R (R Z7074 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4590 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u20 Z1213 20),(R (R (R Z5528 u56 56) u91 91) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2145,Z6408,Z2145,Z2145⟩,⟨(R u60 Z3062 60),Z7367,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u14 Z470 14),Z4815,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5678 u91 91),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2321 109),Z6580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3420,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4994 u91 91) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5980,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2514 113),(R Z6806 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3691,Z7603,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4108 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1098,Z5426,Z1098,Z1098⟩,⟨Z1962,Z6238,Z1962,Z1962⟩,⟨(R u113 Z2921 113),(R Z7145 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,(R (R (R Z4633 u56 56) u103 103) u120 120),Z334,Z334⟩,⟨Z1316,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1316,Z1316⟩,⟨(R Z2186 u108 108),(R Z6446 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3195,(R (R Z7406 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z509,(R Z4847 u91 91),Z509,Z509⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5720,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6640 u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3464,(R (R Z7476 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z771 u80 80),(R Z5034 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6016,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6873 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3738,(R Z7646 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4333,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1145 u88 88),Z5455,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1989,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1989,Z1989⟩,⟨Z2965,(R (R Z7231 u88 88) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z365,(R (R Z4716 u56 56) u120 120),Z365,Z365⟩,⟨Z1353,(R Z5593 u91 91),Z1353,Z1353⟩,⟨Z2235,(R Z6484 u88 88),Z2235,Z2235⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z551,(R (R Z4899 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1499 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2397 45),(R Z6708 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3574,Z7498,Z3574,Z3574⟩⟩,⟨⟨Z926,Z5222,Z926,Z926⟩,⟨Z1756,Z6062,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3816,(R (R Z7687 u64 64) u88 88),Z3816,Z3816⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30508 ok30508)
