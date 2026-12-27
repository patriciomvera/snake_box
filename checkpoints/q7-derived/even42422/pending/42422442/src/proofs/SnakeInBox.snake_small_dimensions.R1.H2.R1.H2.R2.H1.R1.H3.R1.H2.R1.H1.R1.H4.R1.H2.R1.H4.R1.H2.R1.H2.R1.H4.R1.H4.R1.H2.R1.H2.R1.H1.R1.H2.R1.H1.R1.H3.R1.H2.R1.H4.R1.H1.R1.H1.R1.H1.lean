import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s35618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 1044917586049024008) (lf 57349)) (node (lf 55528357437477) (lf 138551552344136) (lf 1044942878038065208) (lf 55528357437477)) (node (lf 16980091053) (lf 918834384642424862) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 963875879145553984) (lf 1990885) (lf 1990885))) (node (node (lf 40134926082057) (lf 3162479) (lf 1107962482066325516) (lf 40134926082057)) (node (lf 90673421238059478307651596) (lf 7084324422609508073488) (lf 140753864818804) (lf 90673421238059478307651596)) (node (lf 1477229061188665412) (lf 100060390408232) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 68726792429645) (lf 1071941932593037320) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 26939175854089) (lf 83567716098072) (lf 7969876226739257507860) (lf 26939175854089)) (node (lf 7717969971) (lf 83565568311320) (lf 7717969971) (lf 7717969971)) (node (lf 134704470319253) (lf 1135001672419442732) (lf 134704470319253) (lf 134704470319253)) (node (lf 1103514964915290292) (lf 127553751924758) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963870385950048390) (lf 878297596391964716) (lf 1071984265669754916) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 918817894384107544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 864790089736650804) (lf 123709622493337) (lf 123709622493337)) (node (lf 3482023) (lf 138004280148036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3227973) (lf 891787497708060680) (lf 1335443)) (node (lf 56628540153895) (lf 117655261069379) (lf 8781541999571487998020) (lf 56628540153895)) (node (lf 11806208975238779568176) (lf 5235081246) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 1135019264605519944) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3375485) (lf 9003074034455920082956) (lf 11476770955)) (node (lf 34637904994343) (lf 9297942718657935556624) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980293) (lf 112157702848552) (lf 13758980293) (lf 13758980293)) (node (lf 7584211023) (lf 138004279689228) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 100066497314846) (lf 1044926383081701398) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 864774695634141208) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587207) (lf 9298122878036193493036) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913337) (lf 1071946881670430756) (lf 7986913337) (lf 7986913337))) (node (node (lf 5972893705) (lf 819750800632234030) (lf 1044943976341749798) (lf 5972893705)) (node (lf 3825639449) (lf 1134990677303492632) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 98963563331636) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 138004280311896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 1153030365385375752) (lf 13221568645)) (node (lf 31338833174537) (lf 7822104113566684741648) (lf 1044953874094030918) (lf 31338833174537)) (node (lf 1663171) (lf 1008922871206674462) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 963882477960216652) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787525) (lf 89619861585936) (lf 1044936278149627918) (lf 112709673787525)) (node (lf 1071961176664260774) (lf 8264961079325340647440) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879339913230) (lf 7084333445201925619756) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 202317723713644) (lf 972862741193359374) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 99516071190675) (lf 116553870237726) (lf 1071984264730230806) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7527055291976643887128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 7822284274044454305838) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088509751603462204) (lf 1130534359494672422) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 972878684850651272) (lf 1135006073083625524) (lf 1107986671322202160) (lf 972878684850651272)) (node (lf 1414164371881738282) (lf 819749693805658142) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 761933) (lf 963870381587365942) (lf 761933) (lf 761933)) (node (lf 3178785) (lf 1108019659154571380) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 8707529812508821061644) (lf 2617434119)) (node (lf 15772000427) (lf 1008885487810887696) (lf 1099005866923688024) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 94565516541992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638249700) (lf 698139315229851656) (lf 15638249700) (lf 15638249700))) (node (node (lf 43433863667727) (lf 1008913528579162128) (lf 6789077440436839301140) (lf 43433863667727)) (node (lf 26941055115281) (lf 7822338300747308433424) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 7822239236948668891180) (lf 1744981) (lf 1744981)) (node (lf 7852679221) (lf 891797948303196180) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447000599) (lf 95668450738216) (lf 1098968476816900132) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 819738702581776408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603545) (lf 1135002771931119662) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249042624) (lf 134150821412912) (lf 17249042624) (lf 17249042624))) (node (node (lf 532505) (lf 107215269249088) (lf 129757942218800) (lf 532505)) (node (lf 1548349) (lf 963865983540641822) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 9298167919530025418806) (lf 6375989279) (lf 6375989279)) (node (lf 3326251) (lf 639585917098639368) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 7969732104954111623176) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 112157702848579) (lf 8781623057767711047736) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 1008906378532012062) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 7896161332227578953792) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209030) (lf 3408241) (lf 1044942875085275148) (lf 79791760605869320014209030)) (node (lf 130303739125901) (lf 7822194185559232315408) (lf 9076897093423981297774) (lf 130303739125901)) (node (lf 15772262603) (lf 100063074762792) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 698140415009931276) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288473613) (lf 1008913529116033048) (lf 8707836061681529323540) (lf 3288473613)) (node (lf 16308936883) (lf 819738698689265688) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 8265060173910305767468) (lf 119311307415701) (lf 119311307415701)) (node (lf 974935) (lf 1107970730551590934) (lf 974935) (lf 974935))) (node (node (lf 31337759301653) (lf 918828887084204067) (lf 1153051257985663012) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 1008889885857792024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 864790092018352180) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 140750642962500) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3227975) (lf 1107960283043069960) (lf 872488965)) (node (lf 127005875364007) (lf 123158389456992) (lf 8781623064364780814404) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 7516782622) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 1008922871206674504) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3473789) (lf 6125057700878335901710) (lf 13624500363)) (node (lf 61026049810471) (lf 810727102998806544) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738501) (lf 7516831784) (lf 14832738501) (lf 14832738501)) (node (lf 7449960495) (lf 698139315632504846) (lf 7449960495) (lf 7449960495))) (node (node (lf 7748434236364146507923) (lf 105557613084702) (lf 1071939182068629526) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 83570400231448) (lf 134702591025331) (lf 134702591025331)) (node (lf 47834326425623) (lf 810743595270570030) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716105818168) (lf 137999849750566) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 119307280507029) (lf 1008913530592428078) (lf 1062977066549215270) (lf 119307280507029)) (node (lf 106115288719541) (lf 100059182333982) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 954862084565925940) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 130857454231662) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 1062977064535949320) (lf 11074183301)) (node (lf 31339370061833) (lf 9297843639466133225488) (lf 1062977068696698950) (lf 31339370061833)) (node (lf 55531042086981) (lf 117655261069342) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 117655261069390) (lf 16577798375) (lf 16577798375))) (node (node (lf 918813498284261508) (lf 774708755769425936) (lf 7969885230639977381902) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 864770298527350800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1671312) (lf 8264925065921484406828) (lf 1671312) (lf 1671312)) (node (lf 202317723697200) (lf 1062934733740933134) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 117108257235077) (lf 123156241842206) (lf 7969741127546529169444) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 783709905562746904) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 954858784151896110) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131228) (lf 101165472088112) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1279072875734794252) (lf 954863187500105782) (lf 127556502716464) (lf 1279072875734794252)) (node (lf 1548443) (lf 94563234840606) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 7896125297933001785398) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 140754334695542) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 7305649320498383061004) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 783705503087001616) (lf 9076870059731589120088) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 95662343831592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 747682759421771784) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 1134996725959720976) (lf 1153003977911222292) (lf 96216999387271)) (node (lf 62125695672337) (lf 79172354031632) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327403610133) (lf 9297978762848117375020) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 138004279754772) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517438318590189256710) (lf 105564055535656) (lf 8707691955289546227748) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 8265006119719660945432) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 8265105211006091182126) (lf 5973401625) (lf 5973401625)) (node (lf 141304157438144) (lf 891813891691561016) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 794689) (lf 1008913531800387648) (lf 17181769776) (lf 794689)) (node (lf 8389140541) (lf 819754091852234782) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 954868679756546112) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8781289765007005958152) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 9076536749378697986056) (lf 1597573)) (node (lf 1026919682631049378) (lf 123151745400899) (lf 1108013064030961720) (lf 1026919682631049378)) (node (lf 516143) (lf 918839882200645662) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 8265105220901695832128) (lf 1925315) (lf 1925315))) (node (node (lf 684626317392527492) (lf 3252619) (lf 8707754992490189996044) (lf 684626317392527492)) (node (lf 846771849111306380) (lf 6715398548333900709904) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 954868679756480552) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 828747552983023628) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956873) (lf 13086556190) (lf 1099005862360285204) (lf 9731956873)) (node (lf 1482805) (lf 83568118448152) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 94565516820524) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 137999715532836) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5972893719) (lf 107213927071788) (lf 1098969576328527910) (lf 5972893719)) (node (lf 3825655861) (lf 8265096191712208519192) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154291384394) (lf 1008905279020531764) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3178765) (lf 127556637646918) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 8707691939896383438856) (lf 1409392645)) (node (lf 1035923583015338118) (lf 684626310210977808) (lf 1099005865581510724) (lf 1035923583015338118)) (node (lf 140750441906360) (lf 112157702848542) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676901) (lf 1135024762163740744) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020038157) (lf 3383707) (lf 747675606690611214) (lf 3020038157)) (node (lf 91277957943850287122169894) (lf 810727105280507920) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1135023662652096552) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 1130494775464869902) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704425491) (lf 13086818334) (lf 7305793441184017317910) (lf 5704425491)) (node (lf 103916265447589) (lf 774702704026288152) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 819750794525327406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 891803996086911014) (lf 2072827) (lf 2072827))) (node (node (lf 101715094446217) (lf 864790095440904244) (lf 140753058971686) (lf 101715094446217)) (node (lf 105565532897460) (lf 5234819102) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 1008905280094470196) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 138005219967094) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3408215) (lf 140753058725896) (lf 1105927)) (node (lf 10920724719606218129416) (lf 810727101253795856) (lf 140753059233862) (lf 10920724719606218129416)) (node (lf 97926681115943859833552900) (lf 138546787516446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 963886876006727764) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 819744752043212816) (lf 1062977064938602510) (lf 918828891648401540)) (node (lf 62125695688749) (lf 864770300809052176) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 810742495758942252) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 1107970730014720014) (lf 16443662547) (lf 16443662547))) (node (node (lf 954846693886673028) (lf 10939662366) (lf 9076545771971115532324) (lf 954846693886673028)) (node (lf 65424767508519) (lf 8264952076524132401176) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 918829986730311726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 138001997414448) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 253969) (lf 1008913531129298998) (lf 127556636950576) (lf 253969)) (node (lf 1564827) (lf 94565516541982) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1008906378532208694) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 6124949611188743929864) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 1044926382410612748) (lf 13355835527)) (node (lf 24741897609229) (lf 954842291477217296) (lf 1071986469256413292) (lf 24741897609229)) (node (lf 117661100425350) (lf 95665028186152) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040943819) (lf 828747552714588168) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667176464522) (lf 107212584501272) (lf 1044926382947483668) (lf 95667176464522)) (node (lf 62126769446929) (lf 954842293356625936) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632852) (lf 7896071249239915102252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 738675561106538518) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615582834823) (lf 116559171977256) (lf 8781532974780047196196) (lf 100615582834823)) (node (lf 135802102669479) (lf 83568118792216) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 9298167915131978907694) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 138004280049720) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 1135012670153392192) (lf 1099009158747635760) (lf 319523)) (node (lf 499757) (lf 98961281417246) (lf 499757) (lf 499757)) (node (lf 15101305049) (lf 1135012667535720512) (lf 15101305049) (lf 15101305049)) (node (lf 3178801) (lf 6789068426640514777096) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 8707610875103090622472) (lf 1597575)) (node (lf 1368103) (lf 138546787237955) (lf 9076870042139403075640) (lf 1368103)) (node (lf 12819292335) (lf 1008911876090232862) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 9298167925027583557696) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83572548509830) (lf 3449251) (lf 1062977064804384780) (lf 83572548509830)) (node (lf 8707709974640019669132) (lf 7822203192758487072784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249052438445024641036) (lf 117653516124200) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413930401964) (lf 1130512367516958732) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1543675923) (lf 95662008287262) (lf 1153055654958497812) (lf 1543675923)) (node (lf 64324987297813) (lf 83570400149528) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 954857686519414828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928128694) (lf 1130512369127571492) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 5972893717) (lf 94568939651116) (lf 8707691956389057855526) (lf 5972893717)) (node (lf 3825655833) (lf 963853890657894424) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 8265060178308352278580) (lf 2056413) (lf 2056413)) (node (lf 3211535) (lf 1098987171132375110) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 8781532959386884407304) (lf 4630814725)) (node (lf 31338833174565) (lf 6641512492847125954576) (lf 9076870048736472842308) (lf 31338833174565)) (node (lf 614467) (lf 123151745400862) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1008918473160114252) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 1062927584633159694) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 7527091316375616405520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879339946054) (lf 123152819290152) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040935598) (lf 882790748645785614) (lf 16040935598) (lf 16040935598))) (node (node (lf 3556941829) (lf 10939383838) (lf 1044953870872805398) (lf 3556941829)) (node (lf 134702591025301) (lf 774702706307989528) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 819750797209681966) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585663037532) (lf 127554490163238) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 828746454143238280) (lf 963869287243235380) (lf 1153055656166457382) (lf 828746454143238280)) (node (lf 516157) (lf 7516520478) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 7822284278442500816950) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 1099008061853302892) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 1153055654153191432) (lf 4764803079)) (node (lf 7181017131) (lf 918813493921300496) (lf 1153055658313941062) (lf 7181017131)) (node (lf 1026937276964839618) (lf 918828887084204072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15503777959) (lf 1135030259722092640) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 107212047974416) (lf 140753058775054) (lf 43432789811215)) (node (lf 35737416622097) (lf 1008885487811231760) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 7896017206044386557996) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 747682760227078164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813060) (lf 138546787147806) (lf 972867685371478052) (lf 954862087250813060)) (node (lf 93694038668630720082395158) (lf 819738700300075032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 954858784151945262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014103650366) (lf 16846225456) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 4362330129) (lf 107215269199936) (lf 1062968266563715120) (lf 4362330129)) (node (lf 2056371) (lf 864786790262095902) (lf 2056371) (lf 2056371)) (node (lf 6376054863) (lf 9298113876334496874550) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 8781280757807751200776) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 127552744456204) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 1134986279256391696) (lf 1099009166532313198) (lf 59926672416781)) (node (lf 48933166964805) (lf 1008905279020367912) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478765) (lf 127553751810056) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9346855575561) (lf 810737553325326360) (lf 1098959680723877908) (lf 9346855575561)) (node (lf 91882494649641645491159056) (lf 9298122862643030704144) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 134704738771155) (lf 918828887084433452) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705544077493) (lf 882790749182656534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 819738705199775878) (lf 123158389325864) (lf 8707836070477622345764) (lf 819738705199775878)) (node (lf 135801968418967) (lf 918817892102406168) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973286937) (lf 8264961099116549947444) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 1130512371275055172) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 123151745351747) (lf 140753863868464) (lf 1400995)) (node (lf 12953559213) (lf 98963563118622) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 8265060184905422045248) (lf 843811) (lf 843811)) (node (lf 3326257) (lf 9076464691784659927048) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 8707538817509052563464) (lf 155655)) (node (lf 29140078338053) (lf 112155421147203) (lf 8781532985775163473976) (lf 29140078338053)) (node (lf 1564735) (lf 100060793061406) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1008911876090347584) (lf 1876163) (lf 1876163))) (node (node (lf 79790579942186610048679940) (lf 3244399) (lf 1044936278015410188) (lf 79790579942186610048679940)) (node (lf 90673421238059478307602444) (lf 774698305577123856) (lf 140753999036534) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 954863182198259752) (lf 1663051) (lf 1663051)) (node (lf 68726792429613) (lf 140754333794312) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3288473615) (lf 107212584845336) (lf 1044942875622146068) (lf 3288473615)) (node (lf 92487031301390908245950482) (lf 774702701744472088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007239381) (lf 918828887218683948) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041811574325428) (lf 138004279771158) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1253401) (lf 810742501865848876) (lf 1099005863434027044) (lf 1253401)) (node (lf 9076653869361651925158) (lf 9298077831044803428376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374647448) (lf 7822284277342989189172) (lf 119311374647448) (lf 119311374647448)) (node (lf 3514795) (lf 1062957274601717828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3293509) (lf 972852292208689160) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 123152819290147) (lf 9076689904751377694788) (lf 88859811084653856798556166)) (node (lf 141300197744825) (lf 116553870278686) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 123151745400904) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3391869) (lf 1153051256375050252) (lf 13624254603)) (node (lf 26941189316623) (lf 7084360451406527102992) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480331) (lf 1135019264605519912) (lf 15906480331) (lf 15906480331)) (node (lf 7584210991) (lf 1062934733606715404) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 100060054863902) (lf 9076545764274534137878) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 83567715876888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 1008900882047959084) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986683961) (lf 1107975678689460260) (lf 7986683961) (lf 7986683961))) (node (node (lf 5973155865) (lf 864786796906020910) (lf 1044953871946547238) (lf 5973155865)) (node (lf 4362543145) (lf 94560953106462) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 1135006070466002996) (lf 1826971) (lf 1826971)) (node (lf 3162391) (lf 1062968269717995608) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 1044953869933281288) (lf 10000375941)) (node (lf 31339370061861) (lf 7895891089861657165840) (lf 8781623065464292442182) (lf 31339370061861)) (node (lf 1728707) (lf 116555749425182) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1008918474234003532) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552868493) (lf 79169333739536) (lf 8781478919489890746382) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 819734304535265296) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 783720897994670124) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662171696) (lf 1130522263255973902) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117108257235091) (lf 116561319460894) (lf 1108013061749260310) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 783709903281045528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 8265006131814288850990) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719085) (lf 1098969578946330662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 864791194952532022) (lf 140749836845104) (lf 1269907)) (node (lf 1564861) (lf 864785690750451742) (lf 1564861) (lf 1564861)) (node (lf 1024093) (lf 1008906378532159542) (lf 1024093) (lf 1024093)) (node (lf 3277089) (lf 140753864188020) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 675616913140924428) (lf 4765048839)) (node (lf 11745452171) (lf 79172353638416) (lf 1108013066178445400) (lf 11745452171)) (node (lf 1630279) (lf 1135001672419213352) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 698140414741495816) (lf 15638249700) (lf 15638249700))) (node (node (lf 81604190059559036492267526) (lf 79172353679376) (lf 7969669061156398088212) (lf 81604190059559036492267526)) (node (lf 62125695672361) (lf 918813496337596432) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327135158341) (lf 7896026213243641315372) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 1130512368053829652) (lf 8389566549) (lf 8389566549))) (node (node (lf 30238650327059) (lf 107214061027368) (lf 1107975676205858852) (lf 30238650327059)) (node (lf 101717107957927) (lf 864774696171208728) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 8265096203806836424750) (lf 6510288983) (lf 6510288983)) (node (lf 141304157438144) (lf 135250333057072) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 794649) (lf 954870336271843392) (lf 130857453862960) (lf 794649)) (node (lf 4362575925) (lf 1008901980485435422) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 1135007169977909302) (lf 778271) (lf 778271)) (node (lf 3375405) (lf 7305550239107557474312) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1044925282630533128) (lf 1138821)) (node (lf 99517413499013) (lf 1135019264605519939) (lf 1062977067757174840) (lf 99517413499013)) (node (lf 4228309023) (lf 100063074762782) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 8265096213702441074752) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209028) (lf 3457393) (lf 8781532961585907662860) (lf 79791760605869320014209028)) (node (lf 130304812884133) (lf 8264916043329066860560) (lf 1153056760509939822) (lf 130304812884133)) (node (lf 13758980235) (lf 1135007169977434152) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 738675560435449868) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288473609) (lf 1134996726496591896) (lf 8781623037976501747732) (lf 3288473609)) (node (lf 12282388627) (lf 864774695634059288) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 918828889500385324) (lf 134704738771093) (lf 134704738771093)) (node (lf 974903) (lf 747687708499165220) (lf 974903) (lf 974903))) (node (node (lf 48929945346069) (lf 918828892922937388) (lf 1153055656032239652) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 83570400542744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 9298023803242437673012) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 140754334285892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 140746615554056) (lf 1409359877)) (node (lf 127005338427527) (lf 1135030262339436640) (lf 1153040265016705092) (lf 127005338427527)) (node (lf 1153027620231151800) (lf 138546787188766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 116555749425224) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 738668407435853838) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 7822230214356251344912) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906480325) (lf 138546787237928) (lf 15906480325) (lf 15906480325)) (node (lf 7449927759) (lf 698140415144149006) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 107215269134366) (lf 1107967979624464406) (lf 1220629)) (node (lf 99517816152213) (lf 7084324427007554584600) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 7822230230848925761582) (lf 65426781003799) (lf 65426781003799)) (node (lf 1693418338862694456) (lf 828753601303609382) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101715094462601) (lf 95668451278894) (lf 1071984265803972646) (lf 101715094462601)) (node (lf 101717107974297) (lf 105557411561502) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056395) (lf 9298113875234985246772) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 138004683096174) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 1071984263790706696) (lf 13221666949)) (node (lf 10920724719606218145828) (lf 79167521800208) (lf 1071984267951456326) (lf 10920724719606218145828)) (node (lf 46734412128261) (lf 1135024762163740702) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 123152819290190) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 878296495001272336) (lf 1044943974731137038) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 7822284257551779889168) (lf 26941189365801) (lf 26941189365801)) (node (lf 15034056848) (lf 783720900679024684) (lf 15034056848) (lf 15034056848)) (node (lf 1990771) (lf 1071941932995690510) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 123151745310750) (lf 1044926384021225508) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 9297942723055982067736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1008901980485648430) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131196) (lf 107762541953072) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2080563215) (lf 963870386754863158) (lf 1071964470836232240) (lf 2080563215)) (node (lf 2056381) (lf 954857684640038942) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 8265060179407863906358) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 5239505895649074839560) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 7969732107153134878732) (lf 13355786375)) (node (lf 1417261) (lf 810727101253877776) (lf 1153052360986968152) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 95662746484776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 1130494775062216712) (lf 16040960235) (lf 16040960235))) (node (node (lf 783705509597364358) (lf 1134986279256612880) (lf 6789140490831622602772) (lf 783705509597364358)) (node (lf 35737416572945) (lf 1134986279256702992) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135043605) (lf 864785691287486508) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 1062934734143586324) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84023517546404981246148614) (lf 107215269134376) (lf 9002839860469435924516) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 864774698855563288) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 963865985285799982) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 1130512370469748792) (lf 3162371) (lf 3162371))) (node (node (lf 6510092305) (lf 105564055928896) (lf 1071986461069115440) (lf 6510092305)) (node (lf 4094074925) (lf 864790088797028382) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 963875879145504832) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359023) (lf 9002650693891923230728) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1153011673687425032) (lf 1138823)) (node (lf 1026915284114751620) (lf 123158389325902) (lf 140753059119160) (lf 1026915284114751620)) (node (lf 516127) (lf 105558351282206) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 963875880890449984) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 3375481) (lf 1044953870201716748) (lf 684626317392527492)) (node (lf 1062952877763674276) (lf 7084333429808762830864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 963875879145439272) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598604) (lf 882790748511567884) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731940489) (lf 94568939094046) (lf 1108013061615042580) (lf 9731940489)) (node (lf 31339638579237) (lf 954846689523646488) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 1135001672419491884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805189939383) (lf 828752501791981604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48929945346057) (lf 963864889196724268) (lf 1107976775717486630) (lf 48929945346057)) (node (lf 35737953558569) (lf 954846691403137048) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 98963563282484) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 138004280164422) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 8781478916191355863048) (lf 2483134469)) (node (lf 1035927981061849222) (lf 684626310882066448) (lf 1108013064836268100) (lf 1035927981061849222)) (node (lf 1597507) (lf 1135019264605519902) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 123152819290184) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167521805) (lf 3408255) (lf 1044926382544830478) (lf 5167521805)) (node (lf 91277957880799342247591950) (lf 9297969740255699828752) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 1008923970718318632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935654) (lf 85221681004558) (lf 16040935654) (lf 16040935654))) (node (node (lf 3556974613) (lf 112155286593566) (lf 1044942875756363798) (lf 3556974613)) (node (lf 103916265447573) (lf 7822194189957278826520) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 819750794927980590) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056435) (lf 1130512369261789222) (lf 2056435) (lf 2056435))) (node (node (lf 119307280490633) (lf 98966985883700) (lf 1153051258119880742) (lf 119307280490633)) (node (lf 101717040857240) (lf 116553870016542) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321741) (lf 9298167918430513791028) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 17181769883) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 9003074032256896827400) (lf 1006706695)) (node (lf 1400875) (lf 819734300642754576) (lf 9003074066341757288518) (lf 1400875)) (node (lf 125908377247941) (lf 783720896249823272) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 9298167936022699835476) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 864780748316999696) (lf 1071984264193359886) (lf 1171471)) (node (lf 35737416622121) (lf 79170072281104) (lf 35737416622121) (lf 35737416622121)) (node (lf 7718215763) (lf 7527082324569524437036) (lf 7718215763) (lf 7718215763)) (node (lf 16443662515) (lf 1130538755930636302) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087250813074) (lf 7516741662) (lf 1153012775078117412) (lf 954862087250813074)) (node (lf 65424767508503) (lf 810731503327019032) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 7822338317239982850094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 118757658394672) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 532511) (lf 100066497790006) (lf 1062958370958917680) (lf 532511)) (node (lf 2056383) (lf 1135001672419213342) (lf 2056383) (lf 2056383)) (node (lf 6510338127) (lf 100063074959414) (lf 6510338127) (lf 6510338127)) (node (lf 3211559) (lf 7305541231908302716936) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 828739301008605196) (lf 11208417415)) (node (lf 59926403964965) (lf 963849490866176016) (lf 1099008067020685420) (lf 59926403964965)) (node (lf 126457193447558) (lf 819754091852234792) (lf 126457193447558) (lf 126457193447558)) (node (lf 15772246187) (lf 882790748243132424) (lf 15772246187) (lf 15772246187))) (node (node (lf 95667176464518) (lf 89620398538776) (lf 972858889278455828) (lf 95667176464518)) (node (lf 91880723694654925561987088) (lf 9298113855443775946768) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 8265006130714777223212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664461525) (lf 747682760361295894) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118207768879239) (lf 117658683621416) (lf 1044943976207532068) (lf 118207768879239)) (node (lf 135802102669463) (lf 1008889885857742872) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 1135002771931398190) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 1062950677531951160) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 112163272884296) (lf 1108016358136594480) (lf 417827)) (node (lf 8389107757) (lf 954862082686615582) (lf 8389107757) (lf 8389107757)) (node (lf 17248821469) (lf 918839882334961728) (lf 17248821469) (lf 17248821469)) (node (lf 3211569) (lf 7969660047360073564168) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 9002758780282980319240) (lf 1204363)) (node (lf 30239724216359) (lf 1008922877850550356) (lf 1153052358839484472) (lf 30239724216359)) (node (lf 105565935550638) (lf 105560632983582) (lf 105565935550638) (lf 105565935550638)) (node (lf 7315693637) (lf 1135012667536048192) (lf 7315693637) (lf 7315693637))) (node (node (lf 83572548509828) (lf 3539321) (lf 1099005861823414284) (lf 83572548509828)) (node (lf 1062952877763625100) (lf 7895990169053459496976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124496039062568972) (lf 123151745351720) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1135037413527748780) (lf 972862741059141644) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3422740499) (lf 107214061027358) (lf 6789140491931134230550) (lf 3422740499)) (node (lf 93089501971846011145191444) (lf 1134990677302820888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 9298113870836938735660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1112522164304265398) (lf 127554355945508) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759285257) (lf 107213927350316) (lf 9076626837863919976486) (lf 31337759285257)) (node (lf 4362543157) (lf 9298122867041077215256) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 918833287546896436) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 1107994370387132486) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3539277) (lf 1153029265873731592) (lf 9463472261)) (node (lf 22542605918217) (lf 7084234350616960499728) (lf 1153052359644790852) (lf 22542605918217)) (node (lf 680003) (lf 7516831774) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 112157702864972) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3539327) (lf 1071934784022118414) (lf 95117487743115)) (node (lf 96218744414351) (lf 819734302253563920) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322848423038629232654) (lf 1135030259721961512) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040902830) (lf 1130511268139532302) (lf 16040902830) (lf 16040902830))) (node (node (lf 5704425477) (lf 5235040286) (lf 8781623039076013375510) (lf 5704425477)) (node (lf 103915996881045) (lf 9297933715856727310360) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 864786790799114286) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585663037500) (lf 138004279902246) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 972861642219094152) (lf 1008905283517022260) (lf 127555697311792) (lf 972861642219094152)) (node (lf 516147) (lf 138546786926622) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 7896071254737473241142) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 140754334613612) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 1153056753664835592) (lf 1543626759)) (node (lf 90068884478223274941366282) (lf 79170071937040) (lf 1153056757825585222) (lf 90068884478223274941366282)) (node (lf 954875284410613892) (lf 94563234840616) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266164902) (lf 698134917183275016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863553039) (lf 89619861979152) (lf 9003083042754686468110) (lf 43433863553039)) (node (lf 62126769446959) (lf 79172353982480) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 8264952087519248678956) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 85222083657748) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 138551552344094) (lf 127554355068964) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 7822239225953552613400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 963865983540903982) (lf 1777753) (lf 1777753)) (node (lf 1720439936224313406) (lf 129752774836272) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 6509813777) (lf 918839888039215168) (lf 1071975465952673840) (lf 6509813777)) (node (lf 1400987) (lf 95662343831582) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 8265105215404137693238) (lf 778327) (lf 778327)) (node (lf 3375401) (lf 9076428662987640897544) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1062926485121531916) (lf 1122313)) (node (lf 59926403915789) (lf 6420241635954756255760) (lf 1108016365787070574) (lf 59926403915789)) (node (lf 40136939708425) (lf 98963563118632) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 138004279656456) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973581) (lf 864780748853870616) (lf 7969822183543728963604) (lf 1140973581)) (node (lf 1466419) (lf 1008885488885170192) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 94563235069996) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 891797948437413910) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963853893275631750) (lf 10939662376) (lf 9002983975657512042532) (lf 963853893275631750)) (node (lf 105015642742935) (lf 7822338305145354944536) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 819754095744565300) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 972885282054144068) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 123158389325896) (lf 140753998102576) (lf 1466531)) (node (lf 16980123837) (lf 1135006070465789982) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 918839884616663104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277107) (lf 1153002877594271752) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 8781325793804024987656) (lf 155659)) (node (lf 88253503491431971867082756) (lf 954875276826345539) (lf 1044943977549709368) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 954863182198259742) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 105560633098304) (lf 1876131) (lf 1876131))) (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 8707691942095406694412) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 7527046280379342618640) (lf 1153052362329145452) (lf 95119232770189)) (node (lf 5302231115) (lf 963870381587218472) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 698136016963354636) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957193) (lf 918817891968114712) (lf 1044943975133790228) (lf 1140957193)) (node (lf 12282405043) (lf 783709901133430808) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237781) (lf 7822338316140471222316) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 1062934734277804054) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 819749701120606252) (lf 1108013062688784420) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 954846689524039704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 7896071253637961613364) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 1130533261996294212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 127552476020744) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 123156241973344) (lf 1153030369411907652) (lf 88859811120682653817520134)) (node (lf 141300197728441) (lf 117653516124190) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709733) (lf 7516831816) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3416479) (lf 9076870017950147264524) (lf 11476787339)) (node (lf 61026184060967) (lf 810727102596153360) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980237) (lf 116553870327848) (lf 13758980237) (lf 13758980237)) (node (lf 62129856700463) (lf 1071941932861472780) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161207443) (lf 107214597963806) (lf 882787994900496406) (lf 14161207443)) (node (lf 101716973740197) (lf 954846689523728408) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 9298167914032467279916) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852466233) (lf 140754334023716) (lf 7852466233) (lf 7852466233))) (node (node (lf 84122774184073) (lf 954858789453594670) (lf 8781623047872106397734) (lf 84122774184073)) (node (lf 4362543129) (lf 95660598951966) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 7896161325630509187124) (lf 1728715) (lf 1728715)) (node (lf 3211543) (lf 129757942603884) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 8781623031379431981064) (lf 11074117765)) (node (lf 26940786647049) (lf 8264825971336519286800) (lf 9076770970644182138950) (lf 26940786647049)) (node (lf 1613893) (lf 1135023662652096542) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1135019264605814860) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 107212047630352) (lf 1044942875219492878) (lf 112711552835717)) (node (lf 1071961176664260750) (lf 864770298124697616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101173905) (lf 7527055302971760164908) (lf 15101173905) (lf 15101173905)) (node (lf 1657386792662171696) (lf 127553751859214) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117110136283283) (lf 117658683621406) (lf 140753058840598) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 7895990173451506008088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 864786793483468846) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 1107976778201088038) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269899) (lf 100066497462326) (lf 891820483057057840) (lf 1269899)) (node (lf 1548467) (lf 94562832187422) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 100063074910262) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 140754334679156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 7969669056758351577100) (lf 9597689991)) (node (lf 15772016811) (lf 1134986279256309776) (lf 140753059381336) (lf 15772016811)) (node (lf 47834058006599) (lf 819750793317302312) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908966) (lf 738675560167014408) (lf 1908966) (lf 1908966))) (node (node (lf 81605370723237347941498886) (lf 89619862257680) (lf 1044917586854330388) (lf 81605370723237347941498886)) (node (lf 35737416605713) (lf 9298077826646756917264) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327403610181) (lf 8264961094718503436332) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 972862741596012564) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447049751) (lf 98966985670696) (lf 140748494602276) (lf 47832447049751)) (node (lf 101717107957911) (lf 7527136356769936703512) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 954858786031042606) (lf 5973401673) (lf 5973401673)) (node (lf 141304157438144) (lf 882806692436803640) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 532497) (lf 963877535526600768) (lf 134155988795440) (lf 532497)) (node (lf 4362575917) (lf 95665028186142) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 918839882200711232) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 7969633025762309292040) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 8707601867903835865096) (lf 1204357)) (node (lf 125906229502117) (lf 117658683621454) (lf 1071984267011932216) (lf 125906229502117)) (node (lf 516151) (lf 1135007169977434142) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 954868681635692608) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 3482023) (lf 7969885229540465754124) (lf 84122371432583)) (node (lf 130303739076749) (lf 774698308261478416) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 918839882200645672) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 747682759690207244) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724190736521) (lf 1134990677303123992) (lf 1062977065341255700) (lf 79724190736521)) (node (lf 16308953267) (lf 83567715794968) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 9298077842039919706156) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 1130494776941264932) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910025) (lf 918841537910636588) (lf 972868784883105830) (lf 1677910025)) (node (lf 1515577) (lf 1134990677303214104) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 918833285130944564) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 972886381565771846) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 7969822176946659196936) (lf 2483101701)) (node (lf 819750800901554310) (lf 1135030264486920288) (lf 1062977068562481220) (lf 819750800901554310)) (node (lf 140750441922748) (lf 954875276826345502) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 1135023662652096584) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3539325) (lf 6789140487533087719438) (lf 1155085)) (node (lf 61026049777679) (lf 7896017190651223769104) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 1008922871206674472) (lf 13758931085) (lf 13758931085)) (node (lf 7449927727) (lf 738675560569667598) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677893651) (lf 10939334686) (lf 1044936278686498838) (lf 1677893651)) (node (lf 134702322573477) (lf 774702703623634968) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 8264952088618760306734) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105588792) (lf 882796796832153638) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 119307280507017) (lf 1135002774548742190) (lf 1099005863568244774) (lf 119307280507017)) (node (lf 106115288719513) (lf 4832165918) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 8265105214304626065460) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 134155989114996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 1099005861554978824) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 774698303697960976) (lf 1099005865715728454) (lf 10920724715757726105608)) (node (lf 97926681079912863791333380) (lf 123152819290142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 138546787516494) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401546) (lf 783715955024183312) (lf 1044953870335934478) (lf 918828891648401546)) (node (lf 35737416622125) (lf 7896071233846752313360) (lf 35737416622125) (lf 35737416622125)) (node (lf 1835152) (lf 9297942734051098345516) (lf 1835152) (lf 1835152)) (node (lf 13651122103080490516530) (lf 1130534357884059662) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 117110136283269) (lf 123158389325854) (lf 8707610890496253411364) (lf 117110136283269)) (node (lf 1499191) (lf 7527082313574408159256) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 95665028399150) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 138001863180336) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960982613777367054) (lf 1008906378532012067) (lf 140750642249776) (lf 10551960982613777367054)) (node (lf 1564851) (lf 963864884028997662) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 918834387058524214) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 5534653800828964536328) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 1044925282898968588) (lf 10134610055)) (node (lf 26941055131685) (lf 819734300642836496) (lf 1153055659521900632) (lf 26941055131685)) (node (lf 127008023044231) (lf 963865983540641832) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 85221278351368) (lf 15906726091) (lf 15906726091))) (node (node (lf 79174434898054) (lf 89620398456856) (lf 1044925283435839508) (lf 79174434898054)) (node (lf 62126769446953) (lf 7896161305839299887120) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632900) (lf 7527136367765052981292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 1071941933398343700) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615582834835) (lf 112161125400616) (lf 9076626836764408348708) (lf 100615582834835)) (node (lf 135802505339063) (lf 9298023787849274884120) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 9298122879135705120814) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 1130522266074546232) (lf 3187075) (lf 3187075))) (node (node (lf 10625756967207314849808) (lf 105560633008192) (lf 1099008059235991600) (lf 10625756967207314849808)) (node (lf 499765) (lf 98960878764062) (lf 499765) (lf 499765)) (node (lf 15101321433) (lf 1008911876090298432) (lf 15101321433) (lf 15101321433)) (node (lf 3457327) (lf 9076437670186895654920) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 7969741112153366380552) (lf 1204359)) (node (lf 1026919682161262724) (lf 10939662414) (lf 9003074058645175894072) (lf 1026919682161262724)) (node (lf 12953575607) (lf 954868679756480542) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 9298122889031309770816) (lf 1990851) (lf 1990851))) (node (node (lf 79174032212100) (lf 3408249) (lf 8707836057283482812428) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 783705504831881232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 1008911876090232872) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1130511268005314572) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 79724123619464) (lf 107213926793246) (lf 140753058824212) (lf 79724123619464)) (node (lf 29140480991253) (lf 963853888912605208) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 7896161321232462676012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259798) (lf 882795697320525860) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1677893641) (lf 1008900885470511148) (lf 140748628820006) (lf 1677893641)) (node (lf 4362543159) (lf 9298113859841822457880) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1135006070465953844) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 1062958374113345606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 1044942874816839688) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 6346364587667236257808) (lf 140753059217476) (lf 8486322024707295297670)) (node (lf 565315) (lf 116553870327838) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1135030259721961544) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167489029) (lf 3441023) (lf 1153012773601722382) (lf 5167489029)) (node (lf 91277957943850287122169870) (lf 7084369458605781860368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 117655261069352) (lf 52232104501263) (lf 52232104501263)) (node (lf 131407344877742) (lf 137998239137806) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5704458261) (lf 112161125400606) (lf 7969885235038023893014) (lf 5704458261)) (node (lf 101716973625493) (lf 7895981166252251250712) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 7896026214343152943150) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 972868789379727398) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007061) (lf 954862087988478004) (lf 1153052357631524902) (lf 119309428007061)) (node (lf 105565532897432) (lf 117653515862046) (lf 105565532897432) (lf 105565532897432)) (node (lf 8389402717) (lf 1135006070466281524) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 17181925608) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 9076870015751124008968) (lf 1543577607)) (node (lf 3154485291) (lf 864770297587548176) (lf 9076870049835984470086) (lf 3154485291)) (node (lf 117111747289221) (lf 864785690750451752) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1135023662652325972) (lf 16577781959) (lf 16577781959))) (node (node (lf 43431850270731) (lf 864770297789153296) (lf 1099005861957632014) (lf 43431850270731)) (node (lf 26941189333009) (lf 954842291477479440) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430150867) (lf 810742496161595436) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 698140415546802196) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230218758660702340) (lf 13087146014) (lf 828752495148138532) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 7084369463003828371480) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 7896125293534955274286) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652350) (lf 138003205521456) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 794655) (lf 1135007172595253302) (lf 140750776483888) (lf 794655)) (node (lf 1466539) (lf 810743593928343582) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 8265096208204882935862) (lf 794719) (lf 794719)) (node (lf 3227943) (lf 7969624018563054534664) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 891789696731316236) (lf 13355901063)) (node (lf 26941055082509) (lf 1008885487810969616) (lf 1108015266275442796) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 98960878764072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 891797947497889800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95667109314694) (lf 774708756306296856) (lf 127553281327124) (lf 95667109314694)) (node (lf 91882494582086001678942224) (lf 8265105194513416765456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400518164) (lf 864785693971841068) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461493) (lf 85222217875478) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782161559) (lf 123151745089571) (lf 8707755005684329529380) (lf 118209782161559)) (node (lf 100617327796375) (lf 83570400493592) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 819754093060210740) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 1071957876786708536) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 117660831105096) (lf 140753461166128) (lf 1351843)) (node (lf 1024061) (lf 963869282075574302) (lf 1024061) (lf 1024061)) (node (lf 17248821465) (lf 7822338327135587500096) (lf 17248821465) (lf 17248821465)) (node (lf 3244337) (lf 1044916486537379848) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1153012773199069192) (lf 1335435)) (node (lf 56628003282983) (lf 1135023665269669972) (lf 1153056756886061112) (lf 56628003282983)) (node (lf 1581121) (lf 1135012667535654942) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1008918473160097864) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3187075) (lf 1108013061078171660) (lf 1006739467)) (node (lf 1433647) (lf 8264925050528321617936) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 7516782632) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 1130522263121756172) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 98966985670686) (lf 1044925283570057238) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 810731499300388888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834291348) (lf 8265105209906579554348) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805122822326) (lf 138004279885860) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48929945329673) (lf 1135001675037114412) (lf 1044942876830105638) (lf 48929945329673)) (node (lf 31339638497305) (lf 1008889886931681304) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827027) (lf 9298077846437966217268) (lf 1827027) (lf 1827027)) (node (lf 3260687) (lf 140754334302278) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 1044943974328483848) (lf 10000343173)) (node (lf 31339370061863) (lf 684626313029550096) (lf 1153055658179723332) (lf 31339370061863)) (node (lf 1614019) (lf 138546787237918) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1135019264605536332) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 734170311808974864) (lf 1098956382188994574) (lf 112709673787531)) (node (lf 131403384938639) (lf 7822239221555506102288) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920480632667160590) (lf 138546787516456) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 131407344877742) (lf 891797947900542990) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5704687637) (lf 13086867486) (lf 9076770944255903072278) (lf 5704687637)) (node (lf 134702859460757) (lf 7084333434206809341976) (lf 134702859460757) (lf 134702859460757)) (node (lf 122610110881943) (lf 7527136368864564609070) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585662906428) (lf 1062940781927301158) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 972878684850667668) (lf 1008913530995081268) (lf 1062950674377408560) (lf 972878684850667668)) (node (lf 516139) (lf 783720896249823262) (lf 516139) (lf 516139)) (node (lf 761941) (lf 8265006136212335362102) (lf 761941) (lf 761941)) (node (lf 3490079) (lf 1108016360619688046) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 1044913188270882828) (lf 2617368583)) (node (lf 11745468587) (lf 954842291477135376) (lf 1062977069904658520) (lf 11745468587)) (node (lf 1026932878448541828) (lf 963864884028997672) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638249700) (lf 698136016694919176) (lf 15638249700) (lf 15638249700))) (node (node (lf 25840603750411) (lf 79170072240144) (lf 9076870019049658892302) (lf 25840603750411)) (node (lf 62125695688721) (lf 1134986279256653840) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 810742498443296812) (lf 14430134419) (lf 14430134419)) (node (lf 8389566579) (lf 882790749048438804) (lf 8389566579) (lf 8389566579))) (node (node (lf 30238650343447) (lf 94568939094056) (lf 1062939679261065252) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 7896026202248525037592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 1008901980485697582) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224555201) (lf 130852286480432) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6510092319) (lf 918839882200670272) (lf 1098997064119550000) (lf 6510092319)) (node (lf 2056363) (lf 95662746484766) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 963870383332311094) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 6051171642093026263048) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852209157) (lf 3309933) (lf 1071933684510490636) (lf 40133852209157)) (node (lf 90671650296583557193433100) (lf 6641602564839673528336) (lf 140753462165614) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 1135006070465789992) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930605) (lf 1062934733338279944) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854093) (lf 864774695835664408) (lf 1044936278552281108) (lf 26939175854093)) (node (lf 3691421747) (lf 9298167898639304491024) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 1008900880974020652) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980596) (lf 1130512368188047382) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870386017198226) (lf 138549404860456) (lf 9076770951952484466724) (lf 963870386017198226)) (node (lf 135802505322663) (lf 7896125281440327368728) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764505) (lf 864790089333997620) (lf 119311441764505) (lf 119311441764505)) (node (lf 3416479) (lf 1130522266879852612) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 13087146056) (lf 7305793459875714990136) (lf 1351717)) (node (lf 12685058221) (lf 864791188308672542) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 9298077853035035983936) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 6789077433839769534472) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 1153003977105915912) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1008918479804039244) (lf 1044953873154506808) (lf 88255274378863047984037892)) (node (lf 532543) (lf 963870381587218462) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1135012667535769664) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 7969876222341210996748) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 774698305979777040) (lf 1153055660864077932) (lf 130303739125925)) (node (lf 99740291179273090748661770) (lf 1008906378532012072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016382146554406048989228) (lf 698139315498287116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175837705) (lf 954846689523949592) (lf 1044953870738587668) (lf 26939175837705)) (node (lf 12148170899) (lf 810731499300306968) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 7896125292435443646508) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896951) (lf 1071941933532561430) (lf 7986896951) (lf 7986896951))) (node (node (lf 13745439023113) (lf 864785697394393132) (lf 140753058955300) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 963853888912998424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 8265006135112823734324) (lf 761939) (lf 761939)) (node (lf 3383707) (lf 1071964473856475204) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1098953083654111240) (lf 1089541)) (node (lf 100617059360903) (lf 123152819290179) (lf 1044953873959813188) (lf 100617059360903)) (node (lf 106115624304824) (lf 123151745351710) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 138546787237960) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3441021) (lf 1044916486940033038) (lf 13624270987)) (node (lf 61026184060943) (lf 7527082309176361648144) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 117653516173352) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960527) (lf 1098963530625744908) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161436819) (lf 105564055535646) (lf 127553415544854) (lf 14161436819)) (node (lf 101716973740181) (lf 1008889885857480728) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 1135001672419770412) (lf 65426915254295) (lf 65426915254295)) (node (lf 206716105818200) (lf 91269867372582) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 101715094462613) (lf 1008901984982138926) (lf 9002983976757023670310) (lf 101715094462613)) (node (lf 3825541145) (lf 98959536488478) (lf 3825541145) (lf 3825541145)) (node (lf 2056403) (lf 8265096207105371308084) (lf 2056403) (lf 2056403)) (node (lf 3277079) (lf 138004548878444) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 1153040260990173192) (lf 13221601413)) (node (lf 31338833158153) (lf 684626315713904656) (lf 1153040265150922822) (lf 31338833158153)) (node (lf 46734412161093) (lf 1008923970718318622) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 116555749425230) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 89619861667856) (lf 8781532962685419290638) (lf 774698310208405636)) (node (lf 1071961176664227982) (lf 7527136352371890192400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1835212) (lf 7895990184446622285868) (lf 1835212) (lf 1835212)) (node (lf 202317723713584) (lf 138004279705614) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 99516071190661) (lf 117653516083230) (lf 747687701318516772) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 8264925054926368129048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 95662746697774) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653533) (lf 1130538757541249062) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 172045) (lf 100066497511478) (lf 972885277557686320) (lf 172045)) (node (lf 1548459) (lf 918828887084204062) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 1135007169977581622) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 140753998405750) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 6789140486433576091660) (lf 10134560903)) (node (lf 15771984011) (lf 774698303698042896) (lf 1153051261475323992) (lf 15771984011)) (node (lf 98531217785703672605851654) (lf 864786790262095912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908964) (lf 1130493675550572552) (lf 1908964) (lf 1908964))) (node (node (lf 96216999387275) (lf 79172353941520) (lf 8707538824106122330132) (lf 96216999387275)) (node (lf 62126769446957) (lf 954842291477528592) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 819749697698054188) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 127553751908372) (lf 7852564533) (lf 7852564533))) (node (node (lf 84022336846697872777953286) (lf 100066497314856) (lf 1044936279626022948) (lf 84022336846697872777953286)) (node (lf 135802102669491) (lf 864774696573861912) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106505241) (lf 9298113871936450363438) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248813248) (lf 1130511270958104632) (lf 17248813248) (lf 17248813248))) (node (node (lf 794641) (lf 1008911880586788928) (lf 135255500439600) (lf 794641)) (node (lf 532541) (lf 1135002771930857502) (lf 532541) (lf 532541)) (node (lf 15034212566) (lf 105558351347776) (lf 15034212566) (lf 15034212566)) (node (lf 3440941) (lf 1044913188002447368) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 9002749773083725561864) (lf 1335429)) (node (lf 810742502000967812) (lf 117653516173379) (lf 1099005864776204344) (lf 810742502000967812)) (node (lf 4228243487) (lf 105557948629022) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 9298113881832055013440) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3506547) (lf 1044943974596919308) (lf 84122371432581)) (node (lf 130304812884109) (lf 9297933711458680799248) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053954476615417994) (lf 105558351282216) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 85221546786828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731956877) (lf 10939072542) (lf 1071984264596013076) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 918817891967811608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 1008900880974069804) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 90170355744804) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410071) (lf 94568939372588) (lf 127554489286694) (lf 3825410071)) (node (lf 31339772813353) (lf 7896161310237346398232) (lf 31339772813353) (lf 31339772813353)) (node (lf 680011) (lf 98961281581108) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 1130522267014070342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 1044936277746974728) (lf 4630585349)) (node (lf 1035927981531652258) (lf 138549404860528) (lf 1071984267817238596) (lf 1035927981531652258)) (node (lf 140750441922744) (lf 1008918473160097822) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676933) (lf 117655261069384) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167489035) (lf 3359103) (lf 1044925283033186318) (lf 5167489035)) (node (lf 91276186993368266130636814) (lf 8264952072126085890064) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906480269) (lf 116555749425192) (lf 15906480269) (lf 15906480269)) (node (lf 7449731119) (lf 747682759824424974) (lf 7449731119) (lf 7449731119))) (node (node (lf 3556941843) (lf 4832387102) (lf 8781478923887937257494) (lf 3556941843)) (node (lf 134702322573461) (lf 7527046284777389129752) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 810743597954924590) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206715971371064) (lf 1130511269750145062) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 119309428007063) (lf 819754099167117364) (lf 1108013062823002150) (lf 119309428007063)) (node (lf 106115288703129) (lf 112155286634526) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 963869283820683316) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 135255500742774) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 1108013060809736200) (lf 7231862348606289805445)) (node (lf 10920724719606218145800) (lf 783705503086919696) (lf 1108013064970485830) (lf 10920724719606218145800)) (node (lf 97926681115941660810297348) (lf 1135030259721961502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 8265105231896812109908) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 810737552788455440) (lf 8781623034677966864398) (lf 918828891447050372)) (node (lf 26941189365777) (lf 8265006115321614434320) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 7084360466799689891884) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1098963530759962638) (lf 16577896691) (lf 16577896691))) (node (node (lf 810731505810817156) (lf 7516479518) (lf 9002758795676143108132) (lf 810731505810817156)) (node (lf 31339772698647) (lf 810731501045317656) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1135002771931070510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 108862053597232) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 253977) (lf 1008906383028650038) (lf 972886377069330480) (lf 253977)) (node (lf 1564843) (lf 1008900880973791262) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 963870381587415094) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 6051162634893771505672) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 9002749775282748817420) (lf 11208351879)) (node (lf 59926672416811) (lf 864770297587630096) (lf 1153056759033544792) (lf 59926672416811)) (node (lf 126458200121538) (lf 1008901980485435432) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726059) (lf 137997836484616) (lf 15906726059) (lf 15906726059))) (node (node (lf 783705509597364358) (lf 83567380250648) (lf 9002749779680795328532) (lf 783705509597364358)) (node (lf 62125695639569) (lf 8265096187314162008080) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762089264516544363790356) (lf 864785691690139692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 140754333892628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118207768879251) (lf 10939383848) (lf 1044942876695887908) (lf 118207768879251)) (node (lf 101717107859607) (lf 918817891968155672) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 1008901981559586862) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 127555698122808) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 107215269527616) (lf 140753326932016) (lf 303139)) (node (lf 8389107765) (lf 918833285130780702) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 105560633049152) (lf 17248821471) (lf 17248821471)) (node (lf 3522863) (lf 5534689829625983565832) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1044926382142177288) (lf 1335431)) (node (lf 8412526040113556504708) (lf 7516831811) (lf 9003083065844430651448) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 963875879145439262) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1008911877164236864) (lf 1990819) (lf 1990819))) (node (node (lf 83572078723204) (lf 3424633) (lf 8781623033578455236620) (lf 83572078723204)) (node (lf 1062952877763674252) (lf 783705505234534416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601153092) (lf 105560632983592) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1067481769849749676) (lf 891797947766325260) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 95668450738206) (lf 1153052356423565332) (lf 1204243)) (node (lf 64324987412517) (lf 1008889885857398808) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 8265096202707324796972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259766) (lf 891802896575283236) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3825410069) (lf 1008913530458210348) (lf 1044936279760240678) (lf 3825410069)) (node (lf 3825655849) (lf 8265105198911463276568) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 7822338320538517733428) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 1071965573368102982) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 8707745983091911983112) (lf 4630683653)) (node (lf 26940786663461) (lf 6420151563962208682000) (lf 1153051260133146692) (lf 26940786663461)) (node (lf 581699) (lf 117653516173342) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 138546787516488) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167751181) (lf 3473791) (lf 127552878673934) (lf 5167751181)) (node (lf 91277957943850287122137102) (lf 819734301850910736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 1135024762163740712) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 828747553117241358) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 112155286855710) (lf 1044943975268007958) (lf 46732801155093)) (node (lf 134702591025317) (lf 8264916047727113371672) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 8264961095818015064110) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 1130522264866586662) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007049) (lf 954870335466537012) (lf 9076897053841562697766) (lf 119309428007049)) (node (lf 105565532881048) (lf 123151745089566) (lf 105565532881048) (lf 105565532881048)) (node (lf 794717) (lf 7527136373262611120182) (lf 794717) (lf 794717)) (node (lf 3408159) (lf 1071986464089030764) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 1153052355618258952) (lf 2617319431)) (node (lf 3020251147) (lf 79169669283856) (lf 1153052359779008582) (lf 3020251147)) (node (lf 125908377182341) (lf 94562832187432) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 1135024762163953750) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 878307490117713936) (lf 1108013061212389390) (lf 25840603766799)) (node (lf 62125695688745) (lf 963849490866438160) (lf 62125695688745) (lf 62125695688745)) (node (lf 16309199059) (lf 7822230229749414133804) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 738675560972320788) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087049461892) (lf 138549404860446) (lf 891802890870849572) (lf 954862087049461892)) (node (lf 65424633159703) (lf 7527091320773662916632) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 918829989012013102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640521278) (lf 15570526256) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 4362330137) (lf 105557948653632) (lf 127557845057584) (lf 4362330137)) (node (lf 1466523) (lf 819750793317302302) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 954863184077553718) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 1044912088490803208) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 972854491231944716) (lf 13356032135)) (node (lf 59926672416805) (lf 79172353720336) (lf 140753327947884) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 954862082686615592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 972862740790706184) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 783715955561054232) (lf 1071938082557001748) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 963849492611383312) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530437) (lf 9298023798844391161900) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664330421) (lf 828747553654112278) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145171) (lf 123156241842216) (lf 1044953871812329508) (lf 118209782145171)) (node (lf 135801968418983) (lf 1134990677303164952) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 7822239241346715402292) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 891820488761327684) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 123151745351715) (lf 1108019656671526960) (lf 1368227)) (node (lf 12953559221) (lf 1008905279020367902) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 7896125303430559924288) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309873) (lf 8707529810309797806088) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 882780298319101960) (lf 1597579)) (node (lf 30239321546759) (lf 1008923977362178134) (lf 1044943978355015748) (lf 30239321546759)) (node (lf 4362543153) (lf 112155286896670) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 112157702848584) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3219847) (lf 140753058758668) (lf 9597722763)) (node (lf 26941189349415) (lf 783705507516235792) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601103884) (lf 138546787188776) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211051) (lf 127553751842828) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 98960543219742) (lf 9076536757075279380502) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 819738698689347608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 963864885774172204) (lf 1761367) (lf 1761367)) (node (lf 7986913369) (lf 1062939682415673380) (lf 7986913369) (lf 7986913369))) (node (node (lf 3825410057) (lf 810743601377476654) (lf 8781532975879558823974) (lf 3825410057)) (node (lf 3825639465) (lf 9298167903037351002136) (lf 3825639465) (lf 3825639465)) (node (lf 1827019) (lf 1008905279020580916) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 127557845606488) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 8781541966586139164680) (lf 11074084997)) (node (lf 26940786663433) (lf 684626313432203280) (lf 1153056757691367492) (lf 26940786663433)) (node (lf 1630403) (lf 963886874261880862) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 954875278705459276) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 684626312694005776) (lf 140747018207246) (lf 95117487743109)) (node (lf 855780147877691534) (lf 7896026197850478526480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879339945998) (lf 6641611587432091074604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946225) (lf 1130512367651176462) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980840614172431630340) (lf 116559171977246) (lf 1062977065475473430) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 783709902878392344) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 864786791201767470) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585126035516) (lf 1071947981182058534) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 972878684850667656) (lf 98966986162228) (lf 1071957873766367280) (lf 972878684850667656)) (node (lf 417835) (lf 810742494416699422) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 100060793208886) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 140753461534830) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 8781289767206029213708) (lf 4764852231)) (node (lf 11611234443) (lf 963849490866094096) (lf 1071984269159415896) (lf 11611234443)) (node (lf 1026937276495052932) (lf 1008900880973791272) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638249700) (lf 1130481580922486792) (lf 15638249700) (lf 15638249700))) (node (node (lf 25840603750407) (lf 1008895936393117712) (lf 1153052356020912142) (lf 25840603750407)) (node (lf 35737416605737) (lf 918813494055895056) (lf 35737416605737) (lf 35737416605737)) (node (lf 8929188018558074372242) (lf 9297969755648862617644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679253) (lf 1130511268542185492) (lf 7852679253) (lf 7852679253))) (node (node (lf 47830836387863) (lf 107213926793256) (lf 1071946878650023972) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 8264961083723387158552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401685) (lf 95665028448302) (lf 5973401685) (lf 5973401685)) (node (lf 17249042656) (lf 138004682096688) (lf 17249042656) (lf 17249042656))) (node (node (lf 204817) (lf 105558351306816) (lf 140751984590896) (lf 204817)) (node (lf 9224227824150015983770) (lf 954858784151683102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778319) (lf 1008906379606097974) (lf 778319) (lf 778319)) (node (lf 3457321) (lf 6124958618387998687240) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926016521) (lf 3342701) (lf 1098955282677366796) (lf 40134926016521)) (node (lf 90673421238059478307651620) (lf 6715389541134645952528) (lf 1108019664321953908) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 864791188308672552) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 1130533257969762312) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140973577) (lf 878307490654584856) (lf 8781478922788425629716) (lf 1140973577)) (node (lf 7717953587) (lf 1134986279256981520) (lf 7717953587) (lf 7717953587)) (node (lf 117112149942421) (lf 94565516771372) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513849524) (lf 972862741730230294) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963870386017198214) (lf 783720904101576748) (lf 1062977066414997540) (lf 963870386017198214)) (node (lf 135801968320663) (lf 8265060162915189489688) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 7527136372163099492404) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 127556503429188) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 138546787188803) (lf 7969876246530466807864) (lf 29140078370853)) (node (lf 16980091061) (lf 100060390408222) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 954868679756595264) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 7969669054559328321544) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105c99653c9879e0a4a9e3c43d0b8a171c23053c183ce4f029e2c3c7079e10b2408c8bb0782207440853c386ba22d4404c89910114f060ef81d1162d4efe38b8715277b0dfc2a853bb86e615429dcc4170d694ede0f281df03a22c2a9dac09f01914ece0e280c8a763027c07653af857e03ca9d6c1f904be00929d5c35104494ea620b842688cf10dc23353a78ca21aca9d2c30507bd1c86390871f240d4e8e1e483db05214e860258150a73f07dc3298618a73b015c02c91a0a73707c40c68357010608949ccc6b90f114e5e092853909bd4e561e485aea7274e4c55986e315554e4e37286e915e54e4604387c78f8e4e3e44f878a8feb22443fa47f1913a1fc2413c087104e22743c4538d802a006c076538b84ba0afa9c4c3f926a14e1e2769385914e212644c8848a707310c0e88af0a70310f4020845ea6ff2b449bec1d314c54dee53781d314954de657d81d118994dde458880c880b10142104897914e1cac3bfc77f112d113621a844ca6eb2274413537383de081a9b8c067012543860ca818d033e43829b7ca3103a628ea9b6c1cb14954dae15f86b69dab3b9c0ca81851cf2019c7804e639daa398c0c28e609dab06540c68ed4a6d30fbc39d53678c8e19723dcc7330da216ba068c6f70e990336066800b01a116263848752893f0fcc342873e8937126c2c4849e8e9f4c6c3dc44318b9e1d3a0acc7310e9a1d3c367862d0c31054e0a9800d02b110be0fa803f0c6a0cdc10a409b88620f0c21740998136002404c47718096116a3b7c0070ee21dba9b2c671091d11de03a8476a6c74a644314477887e153432a8476a6c3475c8dd872323cd4d7e3148458a6bb18ac330535b83ee0dbc1194475887e11d29acc3850aa60c1426a81568a1b13f428685ae8577029415d80ea861b0c341ef5357a1ae433439190c088e310fc2385355887a07d40268024a6a713542d7535184ba0a423cfc89f0f3d220644e88809d973b3476585aea69f18dc026845c90472184411534d913e1f1a9a5c6cf0e3511c62a08470a693192c9a244758a8211d23e7c11f07bd1dee3bd87ce815707140555347887e11c29a2c43f08e54d0e32893418cb20b0299bc43f266d4cfe2e185b71a49175e2eb85e11a1d4cf600d8180a6771a7416252af89761eee3c087ba90834abc42053398cd61aca99bc65908e54cd632b8232846b07dc11a5333824605e2998c11d02f14cbe0a1814900494cb612e82c4a657172c28a5329887e11da993c43f0cb211da992c1f70cb208d243dc8210f2b22443ca483d916220f23d0c8850f41200e448887a8f0b1e1440153238e621d3a990c89f103d4c7e32c8232909f22c442747818f02210298ec8a50fc921564358854a6371dfc429531990aa21ac4055317904621843e653158b9e12ca989c3f925c11eb640088990f594c460e280eca61f1b941f7873ca61b07fc8ad530b910e1b12984c8011132229a983c64f0d6522be45788b10ff94c1612e82c0a607192432e52958c4e1bf4304865c8f0717f438b46678ae638aa332c6650bfa199a3bed2950eba1e0c262877ca603182430786b2a5ff17f42ff86b2a5fb177c95252fb8f6222aa97cc64f0e2d4bd635092ab25d1221e45788b1110d4bae35092f69147191c332477d8efa2b6c0e88c288efb4bac56986a125ea4bdc97c88a314ae0fe40e78427147a0ebc3be92d715494be60ef81d1161a4b945f6877d25ad4bde965867d11521b14445c78111154bd656e81d118554b2e1f892ca91472a0c0e88bc48efb228c3be88890d8d2b4e56981d118414bce3ab92f1a5322282975d2eb03be073c52b52eba5d62b4c56e8a57147a177c350841325ca1d6455292ef91664bb694f92d6a5d707441778baca5d3177c3508752a5cf0fe421352d787da4b5a972c3af25254a5626287bd252a2b12971c1f903f60f7a970c25d052d4b7e24585aea5bb1cc420086910ea14b6e0dd8327037d4b660328095001603b296bc5c30dca1cf23d5c8a50f554b569628420a5a712bc14947ff914a1ffa968c441088616ba967c2fd063d4b362af84d109e14a8695086c8a597170c33e873ea5930c14963c25d07fa0f7a962d29f102d4a560e88c0e8f0f0fcc33e86c5110e22243c3877d107a228c39f858525294b0e56980e114ad1ef60f287bca5830ff414b52bf85fa0d7295ec5c30e794aee0a581c0a573189c32e4ad58c66117a35dc7c50d7322743e840f38d72181c35d40f181e2004c0794783898a17d42f7878315aa07442fa84c50bde1e0c56a81e5181d4ade45d842110371e1440d47ef8f0a1fba95ac6a30e161d52436c6a10bbe1c2c3a9476d8eda21b42fd52af911a22da56acac50f7b074c52b478388060f4c1e885c70eba108c20a8417255e2b6c56e8ad314ae2adc54a85e10d4203843ac88b711721e043c188410f7a12fc26081cd0906118c0ad815d02ca16bc51e8ad7037e155c26d84d50e2e2b542fe864f0dc61bec86d806501e54ace15a92b1916e1fb644687eca55f100c0e88c2917b6308416e86a5255b177c3ac92ab915e1e1c44386c6a5531a8c953c5e30eb14a9635087588fd722c43f552a389aa145a950c889253f229445147b591621ed294ec8b9253721ac3de5299916222ba94bc3c507054a562c484bea5270fdc213529187fa0a4a3d8c7830f614a3e16d86a50d8d4a3633a83db0b5d) (ReplayFast.packedGroup 6 0x51de2ce8514a8eb17243a454738b8a1452a38c1450251187e30f844ea8df0a8c111546787860e2aa14c0410c521172447c2a3111d50360ea8d90a80b075464d53f98c9250a2699cd5b02ca34ca9f9cac302ca2bda446c88d22cd4fc62888ad4a77f2eb41cb8bfea73701ac9a34f1980d621ca78bcf171e3216ba946c397073e2fa2458c7770fb12296312865c913f18bc22e489da602516244cc8b3253e4b2a448c6472671223e07293f1044522368ad823d229522163298230800f1e84003487596d2074c58b48738c964ca2438c657277d21ae02a939a90d301949a2486180ba4fca42fc7352519217621e946690b306d4a0246878d7e1a1a42bc057281920ae21e93f8903b018c41540d18e6203422c4c5db0b1108160f78204841307bc1044451886a1142234c43708d1088e0f8822288d710dc23547bf903a1efa3d9c81d0f651f8643587e0907321ac434481390d620e212dc81304b51de640987788ff3204c3fc477790c21dda41bc88d106d20b6446882c8fbf22343ef4801913220023eec8990fb91dd64528774878322941e04833914a20ca3fdc8b10ff5201645888048607221418147c3910a1f0a243c891090d1e4e44f87928ed722743b546cd911e1b322fdc8750bf520be43985fa901f21c42fd459190ba16423fdc8570b211f8642f85908eeb21642c84487905e121a1e0c80f07810c0e3fd830284b71f8412d40078eea001a3b9c773000d1dae3b580068eef1ddc00347798ef2001aa36c65108dd50de02f9436a8d706dc04c541180c65042320c47d0c810d2e21f834aa7c707d49f142078c3a081a9cbc443272d4d96220936488631cc42184771887a1dc2a34c41725cd11c603a8470a6bf10f49af447580ea11d215dc06f057504a60e181288db31ccc36c426983f209a2118c1f7046108be0fb822e891f1104247421783ea085a10ac1f5042908460fa8210842707d4109422d83ee08b222dc43d08b5118621e84608ceb1cd433a474d8e621d323a5c7310e951d263988748861f07ec18744df8886137a107c1f5041d1d463988750a57b0fd495e445d887a117222cc43d08b14cd60399334a81f01cca07532580ee4c929a7c43d269d4b762e792dca8cf12b422e546587aa0f3c1c1429b89aa153a14ac295078e0a6a9b6c10326d9518e03594618ca24d12a2fc66b0d2512c631784b0a5931064964545d80d25062a2dc36307bd51663278714a8af002c077533583ee0dfc99a545583ee0dc432b822ea83307dca0c53e98caa4fa2423c8a5108d514e03b9326a7c304842d7450f8a1e4f82a28c1f1055a088a227c435089d08960f88224a89f03e404354178c5a505a98fc1f7263d50060f8940090b714bc429c59110a6226442d531f86de4c7aa26c0712651506632b9418a89719b42d7416b8232062c0b554498362504aa23d399010550762a5941ca83f01d4a0f44fb89f616baa22c5cb0a2d510e3258473887e01ac2394879913e21e23cbc89d0f2d220e44888828d0f09e430d84950d0d51060ca8082a7d701640c3811927d51f463e882f4a87f006c07a53eb86ae14b49f5941085f307c417c543d8366504e01e809682cf18a4a094005800a059aa09c50928252036458880d078150ee08c818b2873139c01b813ea81b07c411f940ca86f18f425b8466a86b1b3c38b543383ee4c7a28ec1a5012d146628c85950a3950c6313936688bf10f422f542f81ca1e6c41447f187aa0afa17cc22305f21f463f887d0a85b05d438a542b878e0afaa14c6630c021c52a13c41507020f1421354258c9a05fa3d1c89d0f4512c621e84b0a8470ce42858700811707c404546878cd21a1aa10c11902d5507e3258474a807182c3068024a7ef0d941ef482b886e0d5c9fb9411280620aa258c04709621172a0ec5450b5d506e0ba81be8c830164320437786ee0df41ef486f913e21bc2fd423383ee08ca9d5c64b02fd207e40f80848117190c9d540898cd61a5a000c0890002022aa0cc3710465504e21e9412a7ff4ffc34954178d9e1d0c37d538f84ca0f7a40fd38f103d50560f8864306ae0892a09c04b08bd50460f886450449503e326935aa81b0a8c111540b853a03d2320c4370c82148c234540980120064319850708bd501e2848150a80b142c19c8154a80721843ec453d8a7a14e42d75401854a088a9ffc60f0df5155e21a861f09ca113a2aac5550b3a155a9fec077266d4fee26a8552a7f31b3c319861895ab10f456a53f78c8214b4234478f90c21e3a9fac1ad0713019c04b4387870e0f341c4416980b6072c0b453f383e20a8c11180e327e31f543cdc8910f354fbe006800902f14fb6004817a88df10fc23753eb82d61f5c3d3c8850f4d0d2e0388472868f0d2c1e28346a63f01dc98f53e98a7e11ba0bfc6290cb905f60bf801502f91c0e0fa8045041d1bfe08e814e8d371c0c30086fe8d331a6c2ff8698a7cf22a43f4c88d0fd14f9637286e91c1d4f8e31b8216a7c313fc2d747878d420ba43c353df8cd61ad29eec2e925ed4f6e04f80c6a7b31b3c37e53d78d9e18cc37e53d588320e0286ad0d521814f4e08e817aa7a34f4484153cf8bfe1ad286ad0cd0e4a43523f2d3cf0fc94f4684987252135081e0f7803304f6081a38ed3010e011c6638c86090e394dde20883f525ae0bf41e0937711414f3e45288b2a79b077c0e88b18a797)) (q (ReplayFast.packedGroup 6 0x19542395503a7ee540c67f8cdd17a2159496b84130bc6347c450817525320e143828756aa43120c24285af1c4a15942b78e4909aa391a9fbc5bf16a62e2c59c930f090a1a14a8042f9898a199405a8ca10eba41841d682f927ee543c5945519902622aa594c69916a62e045948ba116721b940ff868524e645fca8ac63504214fde9fb950f16a62e845c592d70bc2104c45092990eb21a7435793cb1691543e2bc94eea7ef2c642bc8c2885f3199405a8ca1084a0eb41c6875d082a418417c950f23ae4fdc5fc92d70dca229c3bf872ea7ef4334a8393f706de09748d182a3039e2d2298bcb29039e2ee217cc4c50cca02d465083ad0eba418420e80f70d32543c98b90cd23ae541c1b783732346498c02e864305460be411f8237208650ec8bb53f79f423e7c9fb95069943026c1d68ca10bee17143339264aa1f32746285507a19a072c89c531798622f44884c68524b932862f2950f24c932760e78ba0915b123c2d740b5a0c2199420a84c5021e044465095150bea1d742f985ef193a0fe421383ad2a0e22b405a91092a324c5ca8fc1c7220d547614882610d25546e3718e36a62f5464135815309c2544428994d709aa1364148814f04ba09840048693268e17f411891a322ee489c82191d7248208dc23d9316aa33543c33384d52a2f145c28995118096227a884c297052a0f6c1ee80a504c24d3c24785af29ae146488486678cce2dd42b78b928ccf15e433354d78092535a884d50d092a071c884550faa1e2dd42b28b98aa1f15a42bc8e2eaa1b071c8805507a9e60a5c14a80a504c218d41ed848f0f721bf2a79c62d0dfa4a4e3078692915b4a4c33b94f316ea364c09988aca9e753cc456813317421b9484d5293852a4d3c94954f398f654445a948ad8b820fb40e487af0f6620dc456849d25ae12147265293a52653c65ba94ef839e30a2949d0891fae11fc8494c9d898a19940878111194254542fa8c9d20c310541d49292993b54543ae869901a6105483083ad037e109c0ba83c529de3274a79839f19ba53c46da54f398c232f465a80b70d0a159484a54ef8d32541ca778c6129e632f2a83ccff1c6e53ce05b8685210953be20a94ef29e654348415061aa2e543c64e90612a0d327664e839f1b25545ea8383f120c233faa8ac415085a026c1f083f707f20fec1c683ad0d32543e2e0950720c232746c98cff1c6e1b9409981ff016e07243d68322aa0f2ce4a788ba0a0c3541c0408c7b18c232f437281330af202dc342909521424184285869aaa0f3f5c0e79506994304443328415098a387ca87842d01360fdc1fc83ad1b36342c5c08ca103fe04cc040900b1fea544e024820eaa1f131470f81110cca17d43ae8e450b86543c1d68b81194254462bc80812085543e71d85df01a6105421383c507ee366c98788a10f6a4a64618950b8826542aa86c5e1016e5432929c47d24a554366938cdd25ae104c45087b52532542e0e6875702b654263828384aa0f02dc5e85505986238ec7228d9b0bc24b5c20988a125321d6434e86af058a355aa81c6850b7e127ca80c8a9106e53fe05b849ca9df2f4461880b729fe30c45e88fd701022c64a7183fb29dd53fe6188bd10eba53be34c94ef18a153f63578ccaa9f7332c0708d10a9f339340708d72a9ef18ac10854f59a2202dc71d54f38d32344471d8e4d29e302dca77c685213153b6108820f0bfa002411854eb81c231c2a74c075268d53963328e251716539465454e78cca35345a48c7129cb020482854e3882a0eb421554e18c4652829e9c1a527a528de51f8a3701c228c2a6fc03f0425537602981010105536e3228222a72352840839390a9b3047c187488580de2212a1fc06d287e0602a6bc121029d00060828000a9ab027c08780eea9a701c4a30461f89d6187a2c8c7810b2114160378504889f183c380402b805611fc22754c185460bca3e3c6372981082612286210632020c3e38208a96b0124a5a54d18da60c3aa67c04302ad4d6e039935aa99b012431a833f0429532e023845aa99318dc0268460a98f105497254c581464d92002c1cb0009530e30785ff0e01513e0148053289d5306026845e8a7714ec29a85ae8f431e8410454bf8a121dc2a5ec63710b952ee314885ca7e3012c9f8485d808e2172a5cc49d296f20dc2c854018c7e5002a5ac62b29670cd410a54b18c960d2aa56c63f005203e4a5654af860a0e123d0c7a1027d52b615694ab810e4e6411154a98c96198aa53c65904615296326865ea94701a404b54578222515c04952758cca49d29b8c1ad26e1223e02e888ea94300cc13a9372911f027407e888ea93f18d410a549d8c9a4ae2a4dc5930aa552662fe9344a92f0ff4970549582964a8aa49c16f025152463158212800b016c3cb87a3000a038a227c4e7089d4c5e3119373262e113aa47c233046208549648212a91b18dc10a548b87f2109ca44c3cf052d521e31b8212a90b019c0d58090a87700fc10747cb806e10d408c800728751e863d087caa907010404a5437a23a06148764885857a194c11a4505857a221227dc50509f50a261d6842681430a2433780a088531054214542f80be50dc153942ea9030c141a0547f8cae08c2a3ec2650c3151ee0948024a8f3072c2968c368a23144423042698c0e1a4a050c0a104d121ee30d809d006a09e405c887b0899) (q (ReplayFast.packedGroup 6 0x378c69384850bbe10343858757116620cc42d8e550b72111ca9a485b90661eac2e083f1016e1dd424c81c9099e111409585148f5f09cc1fb80b5098a20ec3d785c501a24fdc0798daf10b639346f18c511f12395c24285df081653e43879285897e428e420875a9b5f373470f8e3b1aae3904618840b0bbe1abc232870f01c21d6c42084c090b713143d785c504e60fdc068869927ee20ec05a8daf0226026c1d7871921461a1442d50a38cca49c4a7286af29cd36be34c871910b61a1494290a3267653d242dcce71a2253f4385928a8f5f131413987af0be2172442d809b075e199c3328daf1726073c6214daf8d3249746d79107026a2e843428b389b5f1dc419c922724c2111ca8d485b898a391471f809b075e19943338b810dc6498409a8339220d1ebe13983f7107602d42628daf0f5e373470f8e3b1aae38fc72084090bb21abc3d4870f2a1e1d6a3d7c0b5098a09cc1fb883b0f5e36bca9985bf0d32216c1f98685016e54dc6eb8e510e1a1c6493a485b99ce33fc6888d1f1a32157424285d90e1a1194268885aaa6f16fc3718741115220dc24e849b090a111c71255339c9a38dc6f18d271caa395c24284470aba16e42ec870d08ca1344297953710a136be26280b504e60fdc41d87af0bca17dc2ad857f1b5e373471d8d0b1c8a355c71f840d0e16177c1f986af0b761b8c3ad9501a5e21cf26d7cdaf2a0254cc7268de31a4e39547c485df090a103438585b9088e1d6c4599537906654d605b8498aa671a146738d1116723464206870b0bbe53f41cc86e30eb654c6395952f8efe22d2a80c69901e64a147c485bf2676374c6888e4717161c2c24f86e30732225a99dc5bf0bbe1abca7e8d39093e4bc4a944f899c9a1abc6b94813902622e26d7c0f30d32387c67f8e3719421a1494247af87ee1cc43a693230dde1bd436d86770d2e1164303866d0cd61c5c32e87af0bca17dc2ad8daf1b8a387c7128e2b1942103438584850b72177c7de875b0b5e22cc717c4cf0ee936be6d78dd31c76391c3858447246536be7c48daf1b9a38bc6ab4daf890a36ba7c4cd651bae38be357870b24f536be2dc8447092e20d442484ed099e3e242d747af88de1ebc2068daf1c3e38947178e2b19421c2c24285df0b724956268875b24471f8445c4daf9b5e38ec723870b088e48fa6d7cdaf1ca239046b584470e161abc91c4daf8e1e119492a92231aae111c6b247af9b8a374c69c8ddd0e124952139c0b5098a09cc2e4875d07f61d34991862d0d2e183c303866d0cd620ec6d787011ba637142e487310e2e4fdc2378ddd0e121eba6d7c2730eba0fec26285c90e9a4c8c31686970c1e1c04139875d0b924fdc13983fb0eba17243a693230c5a131434b8607081a20ec237933b1ad6347c7248daf0d5e09542ef83eb05fa1c2ca90533b816a09cc1fd875d0b921d34991862d098a1a5c303860f0e2e103441d866b0cda1b6c39885db0e1e4cec3fe95010f5e364c67f8d4d19420fac17e82552a4320443ad47afa4aa1ebaa80cd111b420fac17e8391063a07fc65452558d5e119492a533b8e1e176c05a827307f61d742e4874d264618b426286970c0e183c38b840d107619b439892990eb6328499d87af8f5e357a99dc70f0bb6103494c875b0d5e34446d0825507d65482650ce250d5e353241dc41708591ebe2328f9b0f5e17b42b292448f67105c16247af8bee0c8627c85ae84e702d4262933b0642373471d8d9b1c8a177c13947a98bbe1194387855d09a214ba139c40d07d60bf41c886e52a5222cc3ff929f063a1cec13983c086434cec65084852a0236d42ef80b51bc610341f585c1016e1ebc72a85c50f66127424c844506421ea40e4812b02662e842c08515099e13543ba8e5711661eb638787568643171405a8de3081a0fac17e88050ff620342678273064217d42c0857b01362e8472b838d0e1605841ae43218a2a144c09586db03921eb419047b38b8a0fac262883110761ed43fd87b3099e072409581331742160428b85150c66217422e808f022a06ec069815b039a3142a80cca1090a4cec05a85bf0d0a54046bd85df016e1274418952da53254a2a80c3f30d0a16fc24286e52a021d02a95c5df2a531034a93c70b0ead548617e880c994302d47268da11ba60e443728ca0a7ef17949fb47af8b720fac3d786850dd61d0445587b12a091ebe2dc8e37088e02dca8287af093154161f585b9016e540e09e81c8a9f716042e285f6a7ef15ec2fb533b816a13146858ce71a22349c66e85bf0bbe4426206870b25e64c3a3f7c7ef10853286385952705f31ca43bf88a6816b131420a866520c202d42fa842d01360fe41fd83ad05f11ebe41b87ae98f742640899048965300fc04b42f996521a6417c8c7b039e30c263dd3f724ed0be60e78bd0816b105405a90610cca1314650875d0be617bc17c8427078a0f1c1e483cb07f25414a8191092676481c1d383a118f54fde34281cf18a14cee9fb8ba0a213131420a866520c202d4650875d0be617bc17c8427078a0f241e583f9078e5414a8186992a42549c450910925321ed46888bd10bc2104ca858759267653eaa93c5bf093e4c3c66e55219c9a314471b85e10826541c0ad81751cae119438487570a66543e42a88b8aa07543ca9095031c6e2e842b2856f1cae39540ba84d50aa20e14a92c1bf2a47) (ReplayFast.packedGroup 6 0x1c2c2ef8485081a1d5c45988b70ffe20cc3ba87811a16133c28985150d4e51a46b98f8929ca3142353c12b0db60e3419c8db507da4b3a333c27307f2124c12d84c50cce10b42fa875d0bde39347228e370e1615bc2ef8485088e10343ab88b310661dd46858f7b092d199e20b840304b61314333875d1c9a39146288f8929f2177c340c48529cd199e20b840304e60fe4249825b098a026c353866718a230c46148c3b2646121422385df0cee1a0424b46a787f232847c4874d26461a3436d86770d4e1abc6ab8485088e125c4188835109e21243d48d6b0bca17dc2ad857f09ea04d45a446a789c2116471d84471abe1c2c654821b0cca4674a2a92328ccf09cc04d83f909c2124c12d84c50cce389471d8e4d088e1d34991868d08b2073c5c583af0e021994367870b2465199e2f1827301360fe420b80f308060f441e784e10926096c05a84c50cce02b408780bf08b61a9c2428da929f24c8c33b849d0d0320c494c86809b53121486384bf088e20fc71b8833264619dc24e46a79b5e17942fb857f039e2e02333c5e309c20a4414b86310cce1a9c24184851c8a36bc3a685e5066e35ee3dc87008d4f12fc3c088b70d031c2c3ad466781a653e408a842f0e99124e12d827307f213142d885f30b8a172441d842d1caa39347228e3718a23e241e785df090a111ca7c84bf107e20cc24b86a70931096e13983f9016a131424985b10be217cc2e2883b013610b41e7825b0cce0e341fc85e30d02374c6e68d7b1bae34e424283ef0dd604f435780e1097e20fc3d587ff03920c8c0568b5383fa0a42340c5e30d011a9e0568677052d1a06a9488b3253e4c3c6d44667892617cc04d85c50be2199a12dc3f9085a100c04d8c0b1876096c333c3af0cce1ce212dcc310bbe30a4621894f12a609ac5fc82fd04b5124e13980b5098a124c5a985f50bde1a9c60586810bbe30ea688c6af0eb11a9e2e184130bc6442495786a70e161d5c459929f0b86344498784851b414abe6bd8ddd261e1c2497951098b861a046e98dcd1af6121498788a125321fec3ac8757099e1a7435787051a72153c355c41704ba50cc16046818b861a9c34091091b411a9e8848d9a8d031214688425b87de12143758447257a22844549299101a1fec41b875909a6125c24c86a70d5e1aac34080af04b617ea688c5c32a5222cc94f930f1a2236a695e86e31b512d4e249827307f202d441d8b52a14717840b28465255e07325a9d4fd16a64f225c9d0a309712d4e39b85e527ee17dc34d857f16a62e4c0a986e52a3704f488c53c981e61c64332951b1ba64f2469c551b8e16199494154fd81360e342e194fca9ff181c32e54fd839e2fe460594f585fa0fbc372930f02664c2418f54ef91664c5e94f930e892709cc1fc84931076026c1d7866529ea4c5ca7754f581e62e2c5a493c98d5e49f298bc27307f220ec33280f3262e020493e91e920a204440e790d9054e2f92673cca90d5e31c239cc66524c9124e6738273016a13142fa84930e7237146e98dd7090a111c2b786e32791539e3ac8841097d4f262df92bd114e22a4424883709ea342c24c812b2a191ce66738273098a02d42fa84930e72177c3859529116622d445b877f0f024f227bdc677099e3dea9e4d29f1066177c6738485098a02d413985f50bde124c2df83f5257a1dd439f86e3099e4f2433383af28d2359462186af29cb038425f53c99c5619dc2628273090a342c1fc8f7b092a4f2408994e528d20e3439654e58bbe03cc6b286af097211ec82253c9a92e03cc6b286af212d3dee24c8f7d1ef602b42d78e2f852e19ce0548673091d1ce62df8e251c8e15bc3718447257a22844539299109254a42c584ec89270fe439c8dd30926178c61d449387ea16fca9488b30f564a7c68892bd0e7e124c36d8677039204ac28c934f1c3f0d241ea82928e731ce424285bf0bbe38bc70f85170a32133ca5b8d0a9c5f16fc36d92bd114222a43fd8837099e342c28a8e1f82962d840e78c0a8e7312142df83f90bbe54a44598833253e342c70f86db0e7219dc3ba84cf0a2a0ce419f93c9084d342e2228d0b0cee125a70fce2f0a25344694f88330b7e0fd495e87750e7e1b6c26786770a26342e222934f093202b414a4ce784e602d42628dcd1c3e38ec2e183f519ce342c2ef870b2a5222cc45a87ab253e4c6c95e873f1a221b6c33b85130a2e4d3c0958295267702b40e44e4184e60fe405a84c510764fdc6d74d0b84e60fe405a84c50bea15ec41d8dae99cf131471d80b51b9a38fc42dc70b0dc6177c20687570f5f4bc495e4273816a131413987af0bea1d742f9885b19ce373471d8d0b081a0fcc38585df0eae22cc94f8e411c7e45f62dd86e30e7939062ef8dcd081a1c2c3ab88b5263622cc94f87ab07e6387c2e192bd0e7e1b6c68885130a2e4d3c025812b029611740e48b810c0217f413d85790e2e45f2688c4cf09aa390423285650a5d339e2df933b19ce1a1424f88a111524a6441b8d111ba653d4a94858d0939344634285bf19ff1214a7f4ce78b7e339c67f8d11090a0fd42ef870b29ca22cc45a929f0eea1dfc39e84cf0db6145c0a58b390af20e64396533ba676344472394f50d0a0fcca9b533ba67622a441b88a1253216fc24285df29ca1a14a7f54e5aa52339a99dc5bf093e3464693c6e32579216e7268e451c6e)))) (q (q (ReplayFast.packedGroup 6 0x349c95e92d718461b6c6ab8bec9afb0e341d683af17fe2fb438586e505f24c3a5b1c34d04360e5c8cb8e3724192b16a878530947b1754a9448718e161caa271c1cf147a074c5b187a909c621c46f88d7d1126172420085811bd216f42bf8deb09a217742ad84130e121d5c4598775158a1d44722c6db0e4d2b163488ac51bc935f62bf8deb0bba4a6469dc4131bad21c62c08de90afe21c46f54ac5890a379a438c5dd08261c249798d2689c7074456287a909c637ba353c0bf25a9138e27184c51bca379c2e084850bc61a8468588b3116a22dc3ba877f0f02133c25c84bf08c6034c0708d3b04ba1a9c6f587090a421c9a353c5e50a9e15440ba86a70c02182436793010cba49e2353d2f910e20b0a271c4e31be20fd42e186db0dca391437185e31afa1a9c72652a5a532342e2f084132549138e36d84010b9213143a88def1bca19dc6f385c1090a104c2f186a10eb222cc4198775092e342c26784e30a2637a298cc6a30eb14b5605d8024a59f0bb48dd52af8c5e117a949c7e111554a1696a873c909b1e144264b5384a62d4a56cc6eb15b1442645092991f13178ca944f7b88424b1439f4e25aa32125a353ce2511421a9a726cde90296145a723c8930e59221e44386c08d4f1cfc26286a69c8b17142e48de90dc637c2720c2fd15b30fbc56c4e3b8c66117271bc653045d38ce03782c49c63178c716c70b0eae38aea9787289c53074c0e88ac49c4b379c26787fb090a13146f24e2389b204a2710c23b231d378e11380e9057d375e38487569b9b22849874dc58bc203840e64d91852235d6318821495b30c7c40088a70e792a960ea81d115b128f61fc8a3d154a3644a348427082a36346c986651b9a501251eca3d075a2a946c6838d154a37146ba4dd387f220ea6e2c5e30826370e3858757116a1dfc39486db25ba131a6e0c4d50aa1364e0ea8d4a9b232a946d74d75954a28f46ba83ad075e36346c88d929b5f07547194d759b2635d41fc8427082a36346c8c5e32a5222cc94f81d525ae36426bac3f9084e10546c68d751b27075471a4d8d83aa370a6bac3f9084e0f342f1952911664a7c69381d51c524af46a4c14b0db60d12698c21b06b52a965528adb83a22b6a694c2fd0e16086c1ad8809116a54a256dc0b515b52a960e883f9147a34a4a7185e308260fe469888b3116a4a7c404877f01360e341d78aa50b921d3436d87290e121c2c6e08d478bca15fc2fb4aa587f2351c3858aa51b2a0bf41c8883b06b6353c10d8c9e9a8f371c96b8d749a631d643ab86a30e1620ec6984d298bc6104c51e875d1a520eb41d78d471a921d643ab86a10e1636fa6a4c8b3253e178c3ae8a3d1a520eb41d78d4708460e340e88aa51b2a327c1f68dc706b322d43bf88091166104c38582fd07820d641ae835b0e5a1ca41298d4f02b6059410c855b0dd238c416082bf1c5a179426a94d30aa12a961fa85c325ae1cfc552867b098a36326a3ce371b8a364c97795289a531d742f183f91a5238dc21383cd082a3714a9488b3253e4af496b86db0dc6364c1a2814b1c5534a6a3485e3082634a45b787589a531d74459929f1a521a8c6a34d29a8d20fe46a792bd25ae1b6c3718d291a924b946a6c14b079a0d126a3c8b70f021d742f183f91a8e074456e8427079e10546e38d4d018636bc7104dcd85ae0e5c8dd4daf9c4e03846d44d4d916e1e0445a87dd052207f46a68115098a034c7138e211b53121425f4d4d80f6327c16b839704a1351e459929f1a8e0fd42e1873f0cee522a6a3c0ad11664a7c3d583f9084e0f346d08d4d01860fd40e892bd25ae170c0e486db1a8e2a926d0c5bf0cf635ce1fa873e9aaf052c1a24d4da53e1eac95e92d707ea170c0e486db1b1a351e095834486b3178c20986a305ae086c3ac88b5116e20243f6835903960ada69cc06f00492dd635187be96df1a8c3508d46964718049494a3d839e2dcc0e78b7507f2104c2f181d1147a34e45b7883b167e03cc8fa82d716452dbe69c875d16ee0fd42e1875911664a7c39f867b098a2dba69cc6a116e12dce0ea8b72994322ac41c85ea9727030c14b48438b764c3a405c3390d35201e0708e228f7f4c2c3ac47bb8f7612fa3d4c1d503a637b2353cdef0cf63792333cc290cf6307a299c67d25964f9c13f452b8e1e0bf4a9044938822104c5ed42ab87f620ea139c65508dd096e07085e10d5e12fc41f88430f021dd43df88b7039a14ac3ad40b5898a02d413983f904b6124c1558dc51ba637346f184850eba4c8c2ef85c1107610b433b8d391816100c07086af097e20fc421878110661dd43df88b7092e07343ad84470a56375c9fb8ddc8557096c26282ab0a661d742e08e448a67131424982ab0a66170472045338b8216f471f42ab84e60fe4249825b098a199c353883b085a100c1558e471c7e359462184850bbe038465042ab84e60fe4262825b0926199c353883b085a100c3d4809b071a034472093f70a6630ec6af8da11c921c2c2f183ed05fa05941ae8807101620241e0929b116a0734155875a8a6712142998c2917ca312438585df0d5e11945c94d2f908212e2299c5e11aae03846a68d2f1ad61c2c17e816508ca15941ae93190a65355e2f08ca11a9a428c6b54ca18e161abc94247a99c9a391471b8e551ae6314424293f701c2428c72b46a78bea1d747268e451caa) (ReplayFast.packedGroup 6 0x9543518759116e1fb415a80e11c4d1a7e34f83f707f60f0c1e28807193e4b2c20985e311424a64a94875719021c14384838502ea3262403cde91b2a4b2c45092991a16363a34fc3f707f60f84125838d075a109434f47e785c64acc107870300921f8e83c81c721e91a7e33287e3193e31d4640867d25961b9420582fd1142229c40688011c9a47bc26286988497092c67e869f084a1994a0287e385c647a234fc3fb05071d7c04d424b99fa092c33b867d0cfe0a0c1c683ad1b1a07542058e1d1c6a173c3a886db1c610a0e9d481d51a96103c16882550bc61a8c3ac88b70fda201c15a424b84964ea46c9840f0bc62cb2125c24b075e0eb4a068d8d05fa075470e8c9b03fe0fac332838d050638d496586e50ef90a0e17191e125661a2c108424b81ee060c3f1838d075e0eb4a068d8d05fa0fac0ea80b713ee27e464d82e303fe2eb414181390fce4c743ee880111120944125831d043e088437386e1010a1e2c437869f0d851f8e9d48d9307e202dc14087e325324aa620792a8a7ab0fac0ff839f06454f26318821299fb075467e53bf81c21fbe15a87ef097d4e8e20b92e4889f1d743a693230c5a113c34b52fb8eba4c8a967c5bf0e7d4ace171930ca53b1c2c17e88110ead2dc611383b2967f09b418d4b2d85a22dd23ded4f1064e08ac3de81cf165a2cfc5bb92cb11424a646858b70967f104c1fd875d10762dc45b78b3f25fa095416880e1256549b63848897257930ae395952f0ead309e0b28c258eb6303e94e81cc97ff20343f1827e975b0fac17e838f03fe0c6c936828296e718c410847bd839e2dca157c21b055d0c9e1938c288efb4c2418e4573a59e4bec0e444938b8a4fda193c22b178a15cc61583f30f7a303c33e8327071a4e8c5f683af0752124c5868bff175a1994613870b05c64efc3bf87290e5a1b8c2b48c23184a17149fb877d0d3247829dfc8b5114e54a42c2873ea7470e3433e83f30dca1cec45388a910021fa45d692f385c607fc13f92d5877e0c72249c7bd181e0c9c1d792f2864f15cc615822b178a1ef46078327084e105c20a8bff11321c2c24943278f7a303c2b98c2b04562f141f983f717da4b2c4509299175a0b8c0ff83270a65124e5ed84930d461d526f4c2e3073e37a2193c3bd064d15ce1158bc507e215ca2d9c64f0d6915ce3de8c0f07f608ac5e285b30eba309c61481e3161a15cc5f683af2746199483093bf237515ce2b987bd181e16cc3ae8c2703c62c342e7822b25a94e8e1688427082e2f6a96ac31118520fec5e28bad0cca0b8c1cf81ff25aa459c999c2110c6a18c43a852d5875a456c5ff82110e1618042fe8e478e2e479a610c3af013516ce3de85b317b6308460fc66514af03cc93e45b38556303a2b9c7bd183e16cc4598a57184e303c3ae83fb0ae62ffc206870b085a105c5ed875518431abc6104a578b6622cc3de8c0f03c62c341fd8289147a2ffa2d9c22b178a02dc3de8c0f1066295c3ae8c27185216cc33f8e4685030954168828094af1eac1158bc50f7a303c1fd809b14ae1d342e485cd184e308c0f19505161a0ebc5f64a5784562f143de8c0f07f6026c3ff86db14ae2c3496a85c903c6309a96ac22b178a1ef460783fb25aa309c36d87ff0f7a303c1158bc50136295c979c1e316194b5636d87ff0f560fec3ae80b70b82072404d8a57161a04cc09a8bed01a2308a52bc38d29c60ebc5ff8bed175a0bf40ff831c8f7b295c3de52cf8d0a16fc3a04d7da5324bf224fc5bf093d295e6be8a56a4db20043f34e4d877e09b418e4e47893a12146104e37890a12726bec22b1afa2f126ebc4d10abe14c26becc21098a307c61482e7113719fc20384e38d42177c3df422b89c608ac6eb8d7c8f0b1e1444d4dd798520e345d682ed1bad37ae42484f09baf101c1f38dd69bd319948dd4dd78842205494c83269b87089c9ea4d7d8456138c6148bad0cca0e8c9674b638d3649b252bc1e9184d24c6203892d8bb6375a333c6db25790c9e97e8c208457138c61484e30456309c60783f903c62c341448bff0baa0c9c20b8bdb0d46199c5d6866516c5199e206838d075e2fb46948bac864f138c607822b184e078c5868d7d185617541fc828917fe1034213838d1b850a2620a82888457138c60783f9045630ac3ae85c918521d3436d832717fe15ce20a842c864f374c5ed86a309261c2c3aa88b50efe026c1c687288457138c6078a570b860fd41fc822b28d2109c5ed8493082a30a43518bff0e161d54459929f0e7e19dc33380c3291508ae2718c0f14ae37a458685c307ea0fe41c6822b17fe0ea45f681330dca4c3c45388ab10021dfc3d883230e521cbc0e481fd0e1215cc0568c2518464e8c14885e50b8a13541ee825f04c21314456422b89c630a41c68c0f14ae37a458683f9126224b41a6840d0e1637ac5f68bad0cca38dc2118e4d04564b5410c83272832195c037871726024f2a193c38d1f623ebc96382fb064e0d6c88988050332391a96ac25d057e0b04074930125f23ec47d791af258e08dc1938325266650da115c25d1eb23d5c8f392c7060e0c9418482910e2e4be4353822b058139365d68bdb05ae086c8f39455231d38de6e991e905ae2f6a6f5c5c329e9295e2718c0f14ae077c5868de9985235f62e183f91afa51a42138bdb09260f3420a86a317fe1c2c3aa88b3253e)) (q (ReplayFast.packedGroup 6 0xf4401582c1058a262c1e482970b5a070c2cd81c526aa12cc3c687f781ee03b23c6c049038a070c9aa829d004e200c44186bf0f1a264413c82f50fe61fdc43c878f0d0e020c76e8183030e066c77c8f6506de4fba4c8ce9308f626423c6c6bf038a070c9aa80870f161e3499087f505ea09e47498e870c3e3a9ca4e8e9e91073a947c382791bd1200e0e281c326aa01644c8888310063e5a4c8c8031d2d220e35f827905ea1fcc43c86871eee200e32c834a81d7009c2d685a30b3616a469d8e8b1e42041c35f888305ea1fcc3fb88790f1e1a1c78a804b1dae03ac04180591bcd03ae0e181830336061c7898ef106de05e2015c02b01d6200c66283c907b60a5c4c589911a76352a6f3c34b1e2d352e0e28c53054e03d47564cc59b2a08c4441c64d1e35200e075802b1006365412282310c9a39e2401c88307920f6c14b898b0056264469d86bf040e1f2440187f5198a1a1c0e28d4b01ea3ae26a5c98b0096071407a81c71d51220e07583c907b60a5c4c5802b132234ec7458e5b048a220a4cdc055030e5082441c3c907b60a5c0e28e2718a503ae1e483db052e262c01589911a76220c74580eb046e352a075c61d0d7e009c9b987c90fea03ac74282a7177a074417a40eb838a03aa441c59b0b5a262c02084b307920f6c14b802b13221afc69d81c51106266c10387c910061fd43438cc501d63ae2662c2a701fa0bd24cdc0411bd23c52441c0411106331478a4883808208dc4cd84951105264669d85ad0b363a947908de71d0201042598f87092a316411b89909bcf3a942d6859b048a379c776804b1c5312cc7c38de9892a31626f3c1c71d4900ae4c5804900563a946dfc1c71dd9264679f8fa90c9a08c2015c59b0b5a07140e193550966262c024803f004e0f241ed82970cd21afc4c88e931cb63a1c30d802b1a973a34118864d1d3d00ae11f802a932309e44c88cc5892a266e66286af1a05264613c8e730faa220e79682310c9a3dfa3eac2a5047e314a015c1c5054a18fc02b82230fa61f543ec932111061e3c01586b11d3603d474284b729ba3a5c0c384711d11262e1e483db052e371c6df83c907b60a5c0e183d1038a37a46f38d3b1316264416282c103ee00946a58e291d4a1afc4cd4e29892a38a26a5cd3b1d463c7c05988cb0222352c1228e7c932334ec0e181c5130226447db82a51e7a07dc012860b046126464c081c501ea070c0e28e1d03ee009421e89909c5310f44cd86bf1f0d389e15380f51d0934ee7138d3b1d45379e6f48dbf07920f6c14b85ad03860f442cd81c5096610f401281f7058237ac70e89811c4e379c7514e2784ea09e478f4e1d9c3a0a9c1518f3e9c3b16b42d1859b0b523abc6f7c2a51d9537ae0e280f49bd336fc1e483db052e16b40e183d10b3607147ad8e8f1eba3c3c6f4827b096610f401281f705823c9c4c082ad01ea3aca6f4cf0f04f6070c0e2898b092a3d2c21e80250c0a11726f3ce8d1d0a3a2c15182771301371e0e181c51b8d379603186451b1e396c017847b1baf071407a9311053a03dca554dc7842607d430180249b7f070c0e2898d004a353e3058d4e931b183430986b29317070c0e2898b131a00926d7c1cf11e926464c8898d122a038475c84951d0936566ca8237048a39a26cacf0b047e39926c9cf1b046e3ce26c7c11126213636111940b1d9103ae08880ea9a9f18443594d4b84ea257a4c0c1c3038a26044bf80249a7709dc7454d0181ee4c42068c5cd07fe034267ec337042133ee317862d0a2533ae39a86710b5d330e2ea85b70ee9327e13182c499371bbc37a8618981f18242fe87008f5316942cf85528ac3075452a44f183ce234a191c5bb0dd61d049c28322864f19b4247432389a21584278424b8826303a115c24b064e08ac3d442c7a6120c8a161c2c7079e0b0a364c2e30d9132662ee8d3a99031ee426f4c7581a60732613d46505812eb63848dd68f7f0b8c97a422b84960c9c11587be95bb1c2426884850b72488c3ab47bf83a633ac7148def098a379c6f2867f0b8202dc242849d254a20c239dc6e507e619f439d88a7115220043f492f284970c9c12587be95b7172497d4aa58d3a086420b82c0952b195c11747bf95b636ba3dec6eb063d1a7e26e812884970c9c1258aa5064e1ef412587bf0d3e2a52569c03d01291a7e115832704961a7c96588a12532342c5694a95952a2ade1fd875d29c51efe193824b0f7e074455b47bf8f7e1a841258ad2952b074456e47bf84560c9c12587bf15292dbe1fd9322952b1a7c43788b3253e074454a841725962b7456bc3fb15071d7421647bf864e08ac3de824b0d3e1efc541835903a22b5a541c3270496035c96147bf84aa0b442f184130bca15fc54180d716de1d7456e867d0f7d2dbe2fb85c925ee2b72541c413056a1fb445b886e8d3f074454143598bc6104c3878c2684971ef4193822b04960d6434f49f987ee0ebc215469f8d3e330c351886f116e222c62b880785ae1b1a34fc4130d3e34049d18cd10dca4af44508d7d19f51a7e1fd875d100d0d6634f8359100f20ec5b7883b183d0d6634f824b13f21d74459929f25960d646a782d1100d0d661448dc7082e4e8c9d48d95071a0fac1ac8c9e93f327e41d685e31a1654a46df49f98d3e4ea45b7886e93ef44fc0e590d0911337ac453486f88264a9a403c5e30826) (q (ReplayFast.packedGroup 6 0x181c34b419b838615040bd417f84160a42045c62f00ab12ac22e402b9292074c4f3402783860714a01400383860f441eb817b030206bc1c14001931600040018f4b009a01047878e6d004e08ec7ab94251e4d009e1e483db052e262c0008f5b1d1e000c7a5802b1eae01347878f5b1d1e081c3e6878f0f8a1ae40258edb008239b4013805502fe3d3c326864900b23c9c7b1941127d6022c1a68ef51e9206bc9f74055a83e52c477a8eb301f20bd2015c0411cda3d4c015847d00a900ae0208e6d00963b6c7a9819d009a3c3c13d85a30b52066c123823b00563d5c7a48f272832503c3268f630aa63bd41198527166a345409e83ab19b1066e3fb820680570104736804d1e1e012c2cd85a90a2e315c11d861e800700047478f5b131600ac13d80031e1d01560cd8f5680070124001402b8b3616b422284b300023a3c7ad849513160f241ed8297005600fc0248e6d00aa11347a48c590482187e7ab949d1e4d113602a82058c6a33f202acedb088a166c2d48f610a361b2a015c59b0b5a111425980011d1e3d6c24a898b004e0f241ed82971e1e00ac736804f040a01540a683391a0a1d443f98f60840b39b478784951e92091c62c419ba6923d3a02ac4950c36066c0c181b5034e3d4c77a847f00aa041440f844c8337125430d8b2f02a6138422888250ef6081c0408cf8805700f4001c1c71db500064c5802b1d46000473e803d038e3baa000c02b07920f6c14b898b040a3e0c75180270c3e3c7c0248fa51f06187c78f8003000211ec9a48f94800718ac11f880280033e0c30f8f1f0c563bac000878b0f121e7c35c80030d0e3e540cd8803a94a3cf20cdc1c50c8a215c6c640038c56000c02c805700aa3e5479e8f050c964d6ca0f82111ee63e8c188819b28710006083800105ea021c7d18f0500b2507c7ca461f820e0914a7087cd0f1e3e949a48f9500b211ec04342059d46009c0268041009634ec78f8e7d1dd60914083820500023e8c7d2802705ea3c14a0f8f9500b2510217ac055030e020a000c19d0002537423e8ec91f2a52c47d24205848a1e2c9a69373040a18841888fa51f72187c7d182f527563e5230fc507181e05fa17ac47d18ad00ae4c583c907b60a5c01582f5100621ec01e861f04f2220c24a81c71dca21f4a308ee09107010401e887690f70f241ed8297131600ac17a861f10f61254739876d1cf121ee17a802b13160f241ed82970c3e200ca308e751cee09e443e887a90ff027407e80b890fb16b42cd844508f212cc67c480385ea0f241ed8297131600ac30f82790b5a166c4018445092a12cc5e383c907a207540e98d0919da17d4216480387920f6c14b898b00560bd4401861f10f739cc02581c71cc121e63328e789007200c30f4877838e3b72401c03d038e1e363328ee68c3f396c020803f007a34ec74f94311d0e3a2c74983c90b360f5c2d48ea70692146c3c642f580560bd430f94611d2d187e17a802b1316200c7428e9f0c8e21e430f847b02fe3a4a30fc02702023a7c02c80870f164c849a6861f1d16187443b461f804e070c0e2935500923a4c743861f25723a9a43cce9f048a4d7474548779a764dcc74548039a0201640138deb053a0af4746823f0c8a088c6f287d91d261e3c0258083032a3a1a17ac02b1316009c33287f900b20bd47628deb053a0af479c823f0c8a088c6eb87d308f64d347bf8207009a3c6a17ac059086e041c013809d05ea3dfc026804b1e363b9c0f78245040e1f143e6876b0f1e04b404142f5820e11ec17a47f9a8c23e423fbc7cd0f1e00023f9c6e31a191db6323817e8d9713ac68242f7838a0af407a42f5892a21ea075c3d70b525064401402b9316003c00883c907b60a5c2d685a307a2166c1eb85a910be00ac16080eb05ea0914124876d05ee3c847d486cb1ee91db61eb85a91d163a7c74886cb8c561934a0c887885ef166c2d6898b0b4616a442f83db07a200ac16080eb05ea091412487f309660b14013800f00220f2414b81070d961db417b849529623dda17bc279150a0bdc78a8f770d0f18aca5442f784f22f1c35f868710fe1fe417b476d9e3601240e38ee68d971b2c7bf861b0d0e125423d887d10461132365c63d086e09e4334864d0fee3c4c7b2862b0c361a1c24a861910ee2624365876c8fef19341eb85a9281e50643fb862b10f31864401ccfd0db11fde2d184630b52156478a8ef11e4612542968d068fe7003c00883d70b52013478d87f71e250bd607583db07a200ac160859b0b4616b42d4885f1316003c00883d70fe60bd42228803048639e473887f78c9a18a4a0c861925721b6217ac7f31cb609e41e483db052e262c1e8802b058a0bd435f85ad0b3607142598e730d0e125443f8bc70ff203b417bc29d01ee074c17b47f387b60f4401582c5022207141ed83d1005603b4162478d89d60c6466b42f59d4a3a0401e8dbe81d70f6c1e8802b058a0a744c583c9052e071407587f7004e1e3435f88791cb6010401f8e931a763a2c30d82f526e64d343f948798d7e09e417a87f310f24d3434382071007200c02680411cc9200e739803f1e291e362d6859b1d4a3a0413c80411c5103ae1ed83d100560b04162829d1316009c3c68d3b01d618749b987c90fea200c17a86bf1f523a9432694b11f2e01649c8847b02fe3e1a401c3db07a23404162478d87b6) (ReplayFast.packedGroup 6 0x71c74f412d800601440ad85a30b52154411181f1025a3b940e38e9a825b0c440968ebd1eee3b8474b809d0f9504b60968edd031711e4115412d831604b2111c5a90b3614542d1815b0aa23cd47988f2d1db2062e29284e703162e3a0b3c29d0445000600080090d0e3e0c115886b1e7a32fc764807100ca01b47ca8e7d1e0a11f47d28fa3297618a40b394091d46117c7758fb91c6200a42708119030e3c7c11d862106321e8265fc86b1e7a08ac3438f83000200241ed83c907a20f5c0698e291e0a019c03a8e7d1f2a11f47d28fa32976059ca048eeb1f7238c478f829906920c647ad82bf054634ec65f4e31a9760f6c1e48297290d38a6069886b1e7a1a1c7c1800100120f6c1e483d11c5239f47188e3502263d6c15f82970546521c0e58d3b177938d60ad886b1e7a1a1c7c183d107ae37ac04c8ea30396071c77581b11ee60e041a78a529c631a1c7c180f71bd603ec7514e2981a621ac79e83db07a23d6c15f823f0546072c5d2486b8d0e3e0ca128fa484471ae41114687845638a473e847b005e11fc7d28f951f461a1c00080190012379479e8f1f047601c47648f5b0202000403a8f05003200246f28f3d27d249d4321886a9c53000400483db07920194034806b00ce3b2479e8f951e0a191423c8fa51f4638a4a488297022651ac7ad8f73047a4db2714cf051e7a0f6c1e481c51c523a8c0898293018d38a678f81cb013a03ec7ad823710c11dee319877a800300047d24e278d764dca6f5c047095a4eca6f4c3db0792071406480cd008a0a4a233c47b08cd00060008e7d26923e5400194bb04123e0a000c0011bcf044c01d80949bcb070c0e281f700ee00923ecc1c3038a1f626ebc07306de08b26e3c57f08dd36fe01393449b5f36bc60981cf16cd36be0f081d31621363600480f49ae707546084d4b992a074c5db4d15839e2982684c5c31ae534060b2870f1e1133f602a806b013206dc43b48fb91f6073c4934cf980ee529a662c1c3280d315e79c823f1ead1f4615287d1280104fe1c0823d069e3192003c007027d29a62a881cb0a4a297a4c8c4b71ab5262e001898b1d1e041407d8e6d00ca3aca4c5c10b0212040c72d80651d09246e4d481d51235231646281d311ad26260e78a3491072a0443ec1d3149921ee11588779efe21dc7c847f78c06181401240558c5e010402a412d9d261fdc7b24003800604b4401887a825b199474f82f507b60f240fa800f03ee0a4478d8d9304ea04b243dc6651d3e000c0e181c5038e3b9c01e8025087e3e4401e8f7f012e06cc115887788f23e7a413c03d02ad209601f8dc6864707544f44137826e0c8a40fcec505463ce2401c1c3038a10f402080248ff324240e7894c8fef0cd443b47d983ea00fc01247d59b5e244a096c1c3038a25744af8024820f4c0c2a940af810e4e64a00408580ae511ca00400385ea000c3328e9f1f5239e40578107266e3ce411f805728021f4c9a69345004e012c0248f7f010a3c6a083c0af0cca39e417a8e9f020e000c7d483db03860f241e881c50fe60b1476282a7025a4d541488f1b04ea045453d412d85ea199473c80af07b6000c1e887f3058a04b474f8ec51f523b9c7bf87d5266e3ce23eac435013a014c01481f1295a500423f87d31f3e1dbc23881191e01190608a8a68825b08fca538f38815f199473c82f51d3e000c00083db03860f241e881c51f2204b416081f70c8210f4317935509560094148804b015e1dec3c7cf9f0f1711f411546419f2239e47bf820988f608aa0f7c2491edd04b63328e7900063ea474f82f50c8207dc0968f7f08f603f46f58ec4825b0bd474f800107b6070c1e481c5087a18bc9aa84ab004a0a4402580af0ef63e7c23e80fd01ea3b12057cee71e3609d412281ef00b210dc083802907920f5c7d683490c420c6410494a119a604b43e280af0ed5190600186651f5218f473c805905ea3a7c083802907b6070c1e481c51e7208fc15282230fb21e3c043847b1efe4d541488f1b04ea1f5231dccf303aa2f0a282c5050aae2a041688ad08aaf0b3416d8a8c8a0b29ec54f82e715250bde6a282f383a62f920c9c62529fe1a5a075c1d305e5000e40f8002810b0914a7040038002000c2a082f51d3e39e47bf8029020e02140758f1b29c2188c3e6878f02d64e44a2780571d8a0bdc79c416b88f61fe2075ce79010a18c43fb93390c761944329939d1e72021c3c48dd70d72215c76240858cd608fc12282491e723c6c7b781f70ca618c46e380eb00221862001c00105ea0f6c0e183c9038a0a4431893550fee200c40f8e9f1efe00a408380031f3e190411f8249104a3ce47b78faf0ca61414119935b1d8a0d3478080530326149c042878b0f124c843d1855702d63eb4a668ee68c8319ac31887f70006041c01493071f3e19ac7d78469274e3e42234c059104e1902001c107005251847c88059267218ec013864f0ca601247d78f391dce08fc9f580871e021e2400193750a3e11a2412c23f04923ce4a0c8f6e903f224400048038002224473c47f7838a070c9aa94610fee4d9c73c47f78fee11ec9b38f908fef4d9c7bf47f387b60f440e280f526820d2a3cfc78b01051dee28384588d9702dc59c40fd813a03f425b942e8c3f193c99c45418cd618bc255869688d30164234444d8cd64e7a17ac6651ead081e1b88716833b))))) (q (q (q (ReplayFast.packedGroup 6 0x28965128a290c3138ce18380249c5b0b0471682c49c634b8ca3e83de9c5b01bc119471b8c0217f438d429985320d22714c3df25c6098430c4d8f87fa363a6f2c0690459373e1df82b09b7f082c14a4d8f85260c9619283de9a730cd414a4b8f8cf64b3a14cc3d505312cb620590a295b71044596453387ea14ca49ec40d1c591e662e78798810b08fc042446988fa11a2462c3eb1c9921ee20893188aaf0b642ab413787de04da39dc39f0e750c0e02e946e83e707cc18144878872121a36cc5e30db11ae620686b890af01ac6f3481f80c6536a40ec0651b1d1ac603393d28cd310fc9f445b3896e1afc31e82a70cd21ac2197c32f0b6511d631984748fb30134a4347ad87f62b6a3d1c04d27c51e6639884ab09424e54991427da5aa09f23c4d34f09620a4236cc4130ead1ae62ed87ac8c833a7474d85ae8c430f3c1e18292800f0274018800688630b04162809f1a710d86348843086bf0d841dd835e8b67047ca6845118c620a2c1094475809614421a6cfe7216e08fc85942f59fbe08dc7ee41efa15642c411d8fe081fb070c0e280fc833718b49ff41878e8617d43af416b80124d120b3c06d01e904060e98df8810f2e3c462402f820200bc03587cb1b7d01660618692805f1994017805900023d5c73c8f910f96059c04380031d3e01a403280671e723b147808645013a072c430416782261f62080c02f10f102be01c862326e500be332802e810f03dc49e4077827a04d451c402f845601dc00084b11eae01641ed83d11efe00bc23d8f91087e02bc6f280870fb23ce408782bf103e07bc5d28fa9039e0212057c47f1f3e11ec7c8802f07b60f440048043015e05ac7738fa90fe63b1416280530202020c04287891e721e8c32c9327264a11d428f834d28423c02080c183030e066c78040fd83ea011401240af81ee04049888ec4810f03dc3ec407780b2000c07e806f010e000403b8621000601444c58f571d3e3ce47d48029015d021e03b80010c4203f4000866b000601b4037807700a2262c02c8f911d3e3ce478080290c8a20740438faf0f12059c2d940fd80ee3e4400180510012262c02c80011eae3a7c762802905ea021c3c486b901fa3c040398f390c8a215a07ecf571d8a3a7c001807700f6056c03c800100120bd407e8fa90ca64ce40004621800600247c882f588f6022c7bf40779eae000c1e8807107b601dc15f898b00f6016417a8e1d0c8117e6255934e85eb0f44001807107b601dc15f800103df19ac32886b680b30004332810718ae119c43d800300ee1994083846710f6000c0f78c5700de01cc1ed85a307a216a417a8f911e023b142fc80591b9e0b147d485591f5e0a9c31045f99f2212dc7d486532671119e7ab82451e35041e33281071cf10166335866507ae16a462b865303de4d6c17a82451f223b147808f1b086e0164080863110f6000c74f8019001200a404e939f042a084c19a833704d63b9c36c811928aa0a7407287990f361e4c3b7882910fe17e42338491269e3dfa0f7c1ef1ead1896312930290f7011443d4dcf87b60f44a2a8e33283134ee6ca8f271e1e08ec7364d3381f6396a662c04b198920964128e7899fb03fc0828e84904b3ce411d8f1a8f433e4423d8f7e87273b140e58f00844705d40de412d9d8a03ec74f4107820e0f6c1e88223104a019403482bf025a02341c98ef71e923adc795810303960a8c5274393904a04b4046810707ae0f4411180690702019400483c9084e1e8469981cb072624f63ec898a872729541c98a52825b2094035806900ca0f4408383c9084e33f46d7893d1d8a3dbc09684b71f5124f6412806b0b46019467e83d107b601a415f810707ae088c1c085a9114a19242ac893d1dee3adc7958f6913223dd249ec5a30446209403585a9114a19242ac822b07a2041c1e4842700ca36bc034893d1a673abc11e8eb299fb0f44412806507b601a49d7493d904a01ac0348223025a1e8423281cb031e2c5243dc631051a084a412cde70005200e0e9893c8647074c19142238386071403380030076209467e822303ee200c012843f071206b443d4cfd80ce000c01d8687004e197a435c92b03d225323d0cef3047a3bd2096cf31047a3d3a083c5a30b5204b40db81ab10d6041c0fb94191006154c3d0932710f52e3e0e881e512551f6625793b28f431894a524107825a06ac0db85a30b521e843ec8625020e3c623ecc86b0f4210fc3ec82228f4321ac0968b8f0f42023c01388a48f431e8404a4b8f825a06dc115805510ed21ae09681ab036e0194034806b011a21ac67e822a90d7168c2d4855107b60f441eb862511224c0c164838b10d62e3c7a28eaf1e623cfc65fc4b728f12e3e5c78ebd1f363e5c7c682ad06ae149c69a4b8f8b4616b42cd85a9171e3ef476583570a5a072c6034b8f93223b04768852506ae34d43578dce93230ab425b8d3317b921ae2d183db07a20b242d485511dfe3aac7798efb1e0e3c2429182ad132104b6096886b00ce1994780486b800600ec0898090904b0a3441247f7839e296a096c12d0f9700243d0c03b00051e369db936e8d0f070c0e287f68c4314b46ad412d8132044c00180690c4218c410a83350259188633282239b263d5a096c0990226000c0358069022201541c6859b0b5218c421782150a3604b43c6815b0b4616a42c185592606) (ReplayFast.packedGroup 6 0x51c6913847b248151be0fc8292a8d719dc017542f89ba50baa32d34f08b21dc43198346a89f189c3158342a88f056c2a85441a9920d0a992c415082e4c9214cc04d053146360ea85e92782078c518432d87fa0cb28acc307030145261ff8c9b0ea140568ac918d0476408a75cceb9202e08f48174ea3860e0f641848ea2a013452480a823720114526122823f229150e69a78346a86f11740078618818303040125431860e51c2a17c3072925140e9a78502a7cf0cd49f345038a2a0cfc28943218a060c82714c3fd1c5150860f49420a84b0754493542183aa2eaa6b9c1e91ae5387e1fe8e1ea83f07540f481e3161550663178458a8230f341e183489c6b00f471a8096a81f0c1c1a453cf807a0d229d7d3af07460e545d44e699cd24f3aa06c0030b5d0cc6035803f01290c961988324a81706ec19a81be963f2c7c1ca8b20a80f501ca058239048e405aa05d197047640baa03d167229609048055405a2ee410c11d91a2a80718cc37d429987fa011c0258298a8030f541e38348a7ff463c812824123754fde30484dea7d70c1c0a08128a7d301b40378eae8ac3079c0f48560a7cf4d3c19b85189c674b8c71983dea34b0a9c15191a4a7c718242fe86fa9d5707d40fd8eaaa7a74f8c9e982d905d62e929f1ca4f14aa0b4c52553d397b20b545d54eab8c2e181475553cf97562f641658bc2a76741dc13d9158a75f2eac1cb8bfca73b2f142b78bca9a6310246984e699cd22e941668ba29cd30b4c16f8bbc8d9f0d143678b539dee39a21e0c3ed0f561ffc1e081c916a60c6a9cac0150012055a9c8c5dd02ca07323f2c407256e24b2140c2810fca21ea841d083038e43f2158c2cb056114c6298930e85630954158538f85ae0b8c6644d29871e34a297bc6a325ed4e160ff82e322c94dd65e781cf166d4dbe9b38647279d4db643d92f1171d4d76978873ea6ab0bf486851c38746470a995c3df06c60afa729c6350df9369e6d38e531b65369e3728da686f30de4995535383ca279a9a0c00b001203b299bd51516e61d22995c1230dab1b54187532787da16f4a814dcf84360e5c6e78d30a54b08b46f28073037137369528dcca64303dc26652c583ca074460c46818bbe1a843404405a58a101298cd52f0e5944268848842a61307445f152fb875a026a09cc16502714bce38492f4a5db05cc03281bea5ab0e3c2088d289e27103478952cf997207fc6914f27aa263c9a6d3c6e31b4d4b0ea8a8b730e954ad61569194a54f0fa439f52a587de0aa28f7c4dd02520f642d750d184aa0fac1e050b987de1d0232dc0f30cb50c5e98e83c1062e09fa858d2ff28bd0d862008360a15710041ef50a3852241ce33586310d2540aea8c8e369ca71ba472946d38da61bf27f0c6d709ba0c3a7efc4010d223d2496e4fdd8bbe30e27dec2fd06393ee62068f130e1e05849e14fb78ebe374a789c5db1e250aa617e82a89f5f15f428b4fa587de2e3a7cdcf9b1ade3e8e3508d5c9f371a8c74e4f9786160e12154c70b05511de621b87788dc31b8437385fa863f04f4374831e9f2b192c30c48b1a53221ea40fc6cf181e1c5a3bcc0631162207a09cc40d0e1e4f0c35c412f825e04e43bc4f8d85223e1e31882b69f07089c15f4f7786160f7a7bac25d25c20a4c0228f738c56085215bc03f04290ace15b83bd05653dbe96b92f112591ede97687b68f7b04f43de4f079e0e4b5a56cc5c3027a2b627b4c03d029d3d962fe86fc9eb7170c7a9d4ef1f113d3e026948c9e97189c37e4f49852e0a4c7a2c045293d3cfe00e800f01913cf6022804306813ace3858eb29e73101c97e4f3580120542514c3ff14521d42798c2c5058201bc9d84f2d87fe1bdc2e687509e571c2c97a414d88aa05349954f278b9612cc2d2851a9e333c6401f83409e470fdc9d445318b0e14c2790c1f903ee0b0278fd1bd22aa09ec8394f1986823bdc1094f1780ca4ec278ad2fd18713c4e387875a9e1f1cd49c74f0b8c0e1a52772cee505853c267808073057d3c1e4508f058bbe54b2780c2c5057e194e32982329dff172c9a94efb8d9e1e0c37d4ef989ba16ba77bc3410c6a0d12514c3430c6228a277ad0b904f642aa779c03d02a13bc603681788553102494c880505522032776c411056b1a8c15a4eeb8e1a13442af81650a613b9632b87169dc33abca3f83849dbb164c28a4edb8bbe380a76cc767264538868ad8e2120493b5e2ef94e696a702b45a94ed180ca01a415f4dc382e2370a196c3d5065a0a4a765c40925693b26815919504764592762c4612992011c1484ec187fa082c74d4ebd9cea1ad274fc6491d3e1c5a75cc249047e465a75bc6a11c053ace3848dda9afb10346be4eaf860a0e02756c8a125321ae2755c6fb06853aa603381789d4f0f541484ea58076024a751c4df0b5d3a7e300865e9d3b1abc725432b86560f7a74dc03b05213a5e16282bf0ca63a4e03482329d2340ac6f291949d1f0fa439e42a985521d52746c14b068d3a2e1d582229d13191c30c4d118bbe3442743c0470a293a16032806d03753a069fe85549cfb16542d284b29cef07ec7194e758e6a09841ef4e7380ca0252738c1c1037a019c04a42a9877e0aa41ad4e6d83860c1c9634e698df60d12732c3a3176d398602181509cb70f541e383db1c6139361ea83c7068538d60a0802494530d0c1a280490425)) (q (ReplayFast.packedGroup 6 0x284e2328a129da7184430586030c2a2894503867b14593b0e30586031d8619748214ecd89d60c644db4ec38c06182c21f8ecd08f23b0a766c6030c1610f432e90349d87197481e4ebf8882110c2f785f30b5d3aee30586030cb93ad694c8d109c4b170c7128d089d33222c3604e959a22284a744c3f7085938ee0e98dfa86d30da4a2d4e358cd619bc162419d8bfa06726a5cc77026a2c7268ac0692891020e07c8082994f135476e8dc098cb042c0818fe4987f529c8124acf87e619f42da873e948b12bc924499183a60784580486b84f21f42410c795104211423e1c5650ade30fa3cec5151c76145a3bcd4211a95192604d842707f61d7a191c32310d5191e0c190cd013a541c89c805b01c61e743e181ed038e107c88381b1240d190616b8b748c57172496345f98e12329a2acc069290a0dbc0888f011bc9001e003822a840f1ccc32b82068a7f0124a5940078cca001a1aac5f50e621d7a003c0070a7e4b3c73d8f930f8e11f47d094bd0a12551a0c3c1c71dd104fe9e0918d1a2a2912003c53f007e061c7b98f93030e3d3c01f8f73000e0194033806918ca044c04c8f8107a60f7415f84791eb23b1c79d8fa1054606dc09f41878a7e001c032806900ce061c04c811300320d543328f0286ab17e42d087350e66169c0fa83551e763ac431586190c92191c2ac8f47197e3d021aac5f907a60f7415f87350e6616841ec85a703ea0d547638eb50c5618643248647071615647698acf1d990d5639a873303ea072c1aa82a3055a3d647af862b1d110d562fc83d307ba0afc58286411eb2063c1aa4641974a08f41aa8ea1027e071c19a8ee886ab0f4c2d087350e660f642d381f50c561864324838b0ab22f5c5f0899106aa3ee22fcc3d307ba0afc75f8f331dfa3a647a882a303962c140e3818f1dc63daca5a8f92830f001c046806500ce01a433283d307ba0afc7638f591e763c0c151813f075e072c9e9413f9e063cec1e983d9027e3dc2003c03f0a7e0f741e58007087a180c3058213042a379c14b81870cc23e847c984791f01061e04b860b07960f649b5818725723ed2003c03f012a0f742d580070063379ca4c4007807e025c0c180950a7e1cd41ee85ab0e660f2c2d083d30b320f642d381f5004a045c2fc8de7022231941888e35025206ac0b68f191dee3c0414b8619254a01540038f8f1f423d543208f7d1d863db479b8647234a00d404e823d03e21de2003c0311e663a6475f8f791dc607c402e843509ce001a018c4791d2a3aec7978f4d1dbe3d9c018943d813a07c4151823d0ef131961ee83cb041e085431882968bf34fd4a1e81288a7f14fc6328f8118ca17e43ec5499822202aa9b5d43d036e0d1229fcc650a7e39ec035949918ca14fc73d806b007e0cc421f81f5295a085479d81f10622025c0c1843507ba16ac1ec85a70222044c7638ea1015601740128e35022e04a4774800727ea139c7d04c6583ea18ac7ca453f88fe0f741e98fa10a7e3ec42388f032a9250cc79d835726d63eac7ac82c1047e0a9463255498a7e0f4c1ec93fd071552b639a8733087e52b229fc7330caa14fc38a536b8e6a0f741e9865129a64daaaa3cee9038e3a823e8c6bf0fa117e631b85f910ba3a822fcc3dd079602b42fc82969f931c247e4424b8bc6092a7cac7350e6610fc7ca55458e6a4e9a69ac7091a692b3e1ab852d159d3a0e7c5847b1d05550e1e583d30e62109c3b04acf854a34d22b0c561258a29840e98ace90eb507c43a9541839e078460c553f898a1172a9ec6550695512ea6982c0a6e717f438a52cf9f263e0423d8e7a8d77191411b83030d7602ba963c3fb28954a1e0348094a48f09dc9b952258026123a835c27720d5411e2f8853aa08318cc9514ae3a0822bfc3428ae2a08319fc33e8ae49e8b0cdc7a24ebd87fa4b1c75e451d80ce00f428e503ba076411c820454b8a9609ca823d22508fe491a81dd03b208e11ec915503b88f211f481d52678232001a8a6c8b3253e3422818d2cf1b6140863508b8ca03f407c23c90209c7f16942cb85129a3334643428e3ea03317946e0500da4ce4a1a365c6cb17010906120900d206208e480c4241aa7a091c120914caa7b45a411d9198aa77172c289553980d208c279ac0151e6954de0618294a4cf499c2729236aa6b19fc631544b8eba1d32951c5c50af64a8a67dccfb0d261cd4a254e8f875e0a0a6abc3050756355a44bc8971d1d54ce1fc8288aa5b0b9c21055218c9611baa87c39b0fc9542e2f495038ece0d82408c255102221ea444c8430dd622220e6c413039953fe1078211001217f41194eeb8bba3baa3f9d4d30fe54e4620593909a231044688529d87b600bc33b83c9052d3c862f1950a889f172422744319e4210c213ec3eb04f914ae206852aa02b103494e425b8826096a804d009202953f60ea81e311e153e6092854ea9eb07540f18b00a9e3078c58454e786864fc41a042498492090c80554dd8bd25372a12c1e9284953960098009019d50be0a0942ea9bb0c8c0f4892aa9b718cc23054d188360f7aa58c0130012031aa56c6590c3152ae99a854ea953099c33a54a7a39211ec8e854a5a40211ec90242998532116aa4ed471208550e6a1c851aa92716942cb8516a9230ffc3a8548782420542a37c1f528dd50c626c9430a8fb13640c053ff808e146275cceb927fd) (q (ReplayFast.packedGroup 6 0x274443782fd07220f0445943138d4626f40578023002243dc8df814f072254cc4e8421793e628b439889b7135225ac4de83ed015e184430586030046004422086150886265c10b8a2505a21ad420886a321ee46fc7ae915f02ae0c4c2e688110ba216ba4f9c96b137a170c4db89a9261e228494c8e94936f26dc301801112d608544bc89bd07da02bc4f98a2d0b861b9496b88a7115620043d893d50392265c056938893e726f44bc839f0c06004410a86110c16185439883fb144a197c4f9946922ce07fc4cb49f3937a02bc0118011075a4acc0a7899721da3b9c87a825d046e0da487849b78c0600444b5821512f2182c00c861513a208cc38b870b0cbe46bc8c2823723cd25ae4b589788a670954168853292d703ac1fb82890032182c9d1823113520ebc30a89d104361c5c1cb870b2335258e3af842c815f02bc0754429875210a2411c3f7104502be057832291af1b8c46b495f8e160e5c10d919a91e31c2497786d890c345848a7823f201d02be05788f1140e1854301860b0c2228944308a1b027a26f49d189a90d6a1a8c301860b087a27ec32e8447245d218630a86030c16218421f843d0afa27ec32e8a1f0e2a1c24919924f038e11ec84e8113209d23c64788a2d0c2a180c3058861025610fc47f899707e2257c4de813d143615f44fd865d143e1c543848a13249d257e47f899707f61854301860b0c2228941d793a3184226a420882d104aa257c33b8743068e0d140fe82fb17fd257e3058603087e110421e9315022627ec32e8c3e91ff110421e869101864c52478c12b0e6e23c447f8a1b027a26f41d783f70e6e18545a983cd084d23fe3018615087a110c2e5851b1d1e1bf2478c7370c06182c308843f087a1a4c769865d13f6492491681c708f631ea46bc3e92509232e2e6851490c3007c4fd4823860a0ea41a247f9860a0ea43cac415070106d63ca892b03c223c20aac15525a2182c301865d1f6505561ec83cb000e018c0aa81b50ff2001c792843d1f16110c777851b1d991fe621f8f9d087a06cc741822a836b0d240da834282ab05542708023002210f47c584eb02a23bba0aac063000e0f2c1ec802300221fe40aa89b702a20d223fcc60b0c2a208c3fc857b0e2a3f244fa4823887e3e7421e80190022025c74147f99206078c4fd4155800e3c94011801106220c640aa8eee8feb11042218fc31f8a16ba3e6d29925d11f269b185ea8f2b074c0e788fe8c8b27cc4fe86110c0611042218a010d2619ec0008fbb0b5d188e3118fd901fe417a311c10501f63fa2248d31119fa34cc72e44518bca153a15dc2fd027109ae11b91a2819717942a840638456007e30586030cba018c00f8479087a032c7c0843f10ee3afc77b40cb80c6032c2ba85791211032e031801f08f23b0c3058603087a032c08881130cc643148448575129a072c89981a510c1032e0318575015f25340e888e0810f474c8ab827b20e9007e75d801f087a10fc90f401f9d8600640088097087e3e4c21e88770c16180c00c80110fea481400f91d1048608f48b9948f2341007e21f8f93087a21dc0438ec30c16180c00c8011003e45cc057811123a2432c4b58215291e4e8c8d082a312c502be76180110032025201cc4172715007e21f87f5010e3b0c32291a10ff2007c46b81d11255007e21f80631d861fd432291a10022021c3fc91d10072188c21e8877003e0aec057826b04ee291406540af802200e4311843f1f26007c05787cd1046026c75f8795132e032c2b5849108a11e56305801928d208d6a998234857710fc8e881fd211e09d4a5087c90f2a257c46583f90522132415d849110fe432a4afc43f021247423fcc60b087e006408991d1211e25ac118827528d2257a3facec30032004404a81131e8119160438ec3087e006400886450f921fd48e880951bce03dc088908f219609d4a604645887e3b0c8e8843f003253846f3908e810f018c0438f2f087e10f47a38ebb10ee3e0475f87f91e9a19127a3c0870c16180c21e8f470cba3d3620f91c89e8f018c30586031e8e19843224f4780323b0c0898087087a3aeca248f33a11221860e391028ff3018c76180190022024c0d581b110c215d42b787f8810f3ccc20e80869e67018c23c860b0c0610fc799841f0cba4742799cec30226018c23c8f331d763d0621f908f0032512479bc1c722093cce23c860b0c0610fc32e92049e5f018c75d8ef7887a3bdc23c92349def10fc92848618aca018a3fcc43f087a286c6538a1e8c8f18749234645887a191423c92008c8b10fc9024433aa3e424a075d4fd0ff1018e30586030cc610f49138ec30022006404a843d1dee04446f380eb000e180c305843f10ee523c3238097042a0c440c180f70866468c84990cd03e2018c3228861047a481c0d5842f066a44e4930910709d6499a430d0cd013a21840e38efdaa0e06948834ef7887e4902075c60b0c0610fc0758663248103ae07586479d76475a075c60b0c06198c00880191d86025407b8de70222191c3058019087a489c8bb9093219a09d4a7086bb0f92468c3fa8231053a03ac48846479d86004400c80950222379c07b80970c1645dc84982370486468c9038233046206ac1d6829d29ba191a774c27521293b8e8e3847b239d3b0e21e843f1d863aec76fd47108fa11fc90f4edd88f240d24f0c46513c1) (ReplayFast.packedGroup 6 0x31a264dc00f003a031c1b08f3e98f7074c0e888d298d31214a5c4bff93061b944ce490b91f21b944854b5392ca2c86372897c943b27043748a1c95c70f0c1c049b58dc626d256dc6f729292a363858ac0950b2b8c5428a8d0cf62a3a534c64512b929160098009019128b60b283910e1a102c95f4a2582964a8a50fc30507560d1250dc5d908ca13021b2c3e32a1d089612e822486a709749968225857e4b841b2829080af0ffc3a6402d805a08ec02b8e2704490a2e143828b07bd020e1a9834f2325014e03893468053014c01480829427179414d4a0782da05c40604a018c661d424fec66d0146123a008c011286d27ee0088e2893eb00448a449f3802239da4f7c0111c6527660088e309223004472d4431802210c207ec01101f9223e008932e9113004464d46a780221a9a43fc011275921ae008939e82b300440ac461980221862012c011004921a69a28607091d1f4e0888e728fa316ec44447938082116a2acd47f070a08b2234ceb511410d5697886d88607548c2a842078d364f5c28a4187830e081c669867b19b9081e342867d1b35061e6ce8cdf0cfe36d2018c9110062550a042c64d1d2500c64888665040e3e4c0428e7b006201940888187036e3e84115847929063e020c3c111013100c67ac8f93010a39ec0038f1d07ba0f2c1e987311d8e017c181835502263a8414882750456061c1ec85f5098a3e8434c84791f4e3e040188f3b057e27943e880f31f55061e0d8818686ab3d641818ec71f26021473d85a10b4e0d540d581b71e0629a47d04355810a026473d430382063b1a103c6651222021473d82071d8e0c0c0818f588607199448880851cf6081c76395451f56001c78e83dd07a63d649fe82c113ca276479d88571eb218fc18187d3269a1e4c02e80071e3a0f741e587311d420a44019888f04ea21fc43594e1090a389466642078b42169c1a5865527360d542a981b7040d0d560d5820790d21562042cf59010a081c7d893fd1f260d540038f1d048a00b40858468810b3cec0038f1d048a00b41ee83d3021627bc1608fab054a0214634857906ab0d547d049efaa8a3e4c1aa878b1f4116ae0e78a468ab301aca2b43d980324dd2018c0111a2a01a40fb83dd0b560f4c1ec85a70082520c2ac803128f527a60038f1093b30a9c4ec8eb093cb08dc79d49e3921e245c165891293b316ac2d085990b4e0a8c6f74155800e0f741e5829109620552434c3dd07a6534c160865910d1255623f822a928708dc1228e6a9257001c7948f11047639ba48dc91b0d5e1a846b5491b9ab61a8c72449118cca3ed2484c4d50af6144a47fc0110832097418292c91cda071494e8f3d004a4fa47c1457387ea02dc2b948b1809a1f64a4b948c803f007c31d81d3179d030600880bd0181200e8708ff1030a3ff2226c1331a9510f658081d316410d96008863108990c8e00880fd0005040600693ec80c707041b281ba804735cc0808c2e803f07540f48bc2803307540f18b028023008c03180190b02007c0088d4f12aa200c3508f3911664a7c4a187310b9217d42f68fbf25a1008e191801f803200444ec801f0ab610f4011857f0b0227944f185db0e12134449586d9116a4c6c47f852e887b0044a6e41b5909220d2075c7c910f500660da80118032004401185d51161006621e80111a9e25e400c80ea91630044011890912362444458886292230044011891113d1246e008891a911b10445ba460b882a223211ac5d510f5006621e8d4f0c16006420b825d13c238b200cc43d0c16006411a49b7a17e4ad48fa4979882e4c12492d289236e0a948fb4915a3260ab48f94911802216dc01149038f9228f221ec43d002203aa46cc6a10b1122361d494ae9023414411d91b08c8b22343228243046e465a322d1bb0472463a30ac4111021184633e8ada887b0044011843d0baa28f445c88390b6e27a221ec43d07f60a24008802303aa2492301c2e31c4110f6301860b0cc2184434a80110046242448889b723c20b8c21e443f836e06ac2aa443d83aa2452008c0630bea00420aac3dd12f1004603185f100221eb433b873100c617b401792d080231854031860b003200442f6815525721914049843d1206077c46c443d887e10f44f746458c16018c2f681552572185421f8019002210f42628645012e27be9678fb325a1185603186030c2a160437d85ed02a91fd6978849e82ab05543fa495b848a08dc80b494387ce074c4a1917d12b527a62f5822b0ab6007a4f0c3ad28d110a61fb842893a30fcc4ded35d10dd25564f781d312a926de0ea89150cfa256a488c1d5122126a62bf94e30e31265e17486c492f3001c14947a18f4239e21dcc3b9171d25ae00383dd07960a4a4a6c3e9171d23fe47f89e4921307544aa48ff93c22762470c465097117462f5931710c9146e2e5851a80470c8c01189e888871c2c93a4441800e523a191c41d06450f062de86e92599085ea52902e815f34e4a454023842e26dc4d4896b00461854301860b0c22289405789790cbe0b5c87a40238c2a180c3058611144a26a401180190022053c0d88979042a08c432f831385ae388210bc6150c06182c3088a25042e27cc51683fb136e26a44b589bd015e008c00886b50d460c4c16e88e111fe281c2e083c11212053c1d090fe878326dc4d4841112d626f40578289129a)))) (q (q (ReplayFast.packedGroup 6 0x1c2486e48f985fa43444c78359132521863028617138226bc315875d0e02124c4d989b906b31abc0708358862f0c5c0ea89ba862f178c00884150806218418b81f5130a259c0ff82cb22c9218600884150806108c18b8cfd12cd0c5e17e90d1062d1e564ce935513a91d062f18011082a100c4598741135e1c2c3ad86af13651d0600884150e82004420a8895056a1e5445985e30022100ca9347958c0a185c4ea862b0eba1c0404d8493071a272c38487288e83178c0ea899511f2273a30ac69d136e0a9c15290b4856b1b6c0088417082a100c30a862b056a260c4c2897f132a175418bcd2912b90ad636d86150c56004420b841507860ad43a885cd062e1e5215ac6150c2e004420a860d0e2e19dc36d862b082e10541e18795056a1d342e683178baa0c5c0ea891c862f0fac37489a50e82272215ac415082e1b6c31587950806184c30684232772175415a89d3135e2684168887b07d6095418b88b2856b17540fa870b147a22dc3f6886103ee267c4df825505a2245415a48618e160fac1c89015238209b48b647959292273c4d3879513751f561f590148c2b004420b841517fe1f5430a8677082a242c4b285e3229a54a230ac617082a183438b84171c62185433e88608c2b27044ab89d5135a178c1f582fd0c29259637289ae92171b9448e48f987d61d02430d2750dca1c2c4d747d59382255c4ea89ad0f2b0fac2f1874184aa4052120cf5903ee07d44f28f1c802300c400881f903f60fec1ef8e49005e19dc3d681f703ea090469d8573921e07544bb4241802e044c00140118c0a185c12087410faa23e41fb80110dfa003c0fa801d10c2242c2b9867d1c6115ce0e7895680231d042b988f907ee25943ea82410c2618343028617036e1bf44b887950a3225bc00849718c0a185c37e800f03ea0074430c8610226031a4b7c8f907ee181430b86fd0e821f54120801703ea520c08984c510c238c4515867d03aa255a47cc74103f2005c0fd83df0006044c72447d58ae623e41d787d491f315cc3a0860503ee003c0fc80170c2e07ec47c83df0006392437e810d057e26045ff8f611e860a8c767496da0fe071c87c4965801e00840d8814e91f3109430281f70c2e07d437e8bff23f246e48c5823712b915ce30686050ae619740fb81f514d115ce67e8572919f0e7c8aa4573848215cc4be486190c209ec13c916090c341bc13b907e8e8309043a088cf07ee23e430281f70c2e07d437e886112ba47e413b918a91f307dc0fa8bff16a63b2413b9013047e454a467c42d0e8309040fc81fb119e0f7c0fa81f71a761d02467c42519fa1d023dece6b0c891e5650e86e513691d064be895d0ae719f44bd4241805e4b8c1fb8e5b0f7a15cc2128e7704821d0430681f70c2e07ec3ca42418c2618140fb81f504811d06309860503ee07d44b282418d2a09022b9c3f707c215cc3a0898312ca233c17189be8e831d045908bff119e0b8c71848cf83ee07d476447418c0a185c37e81f703ea1d044ae886190c237bc8c8823b204d1d0630286170dfa026c1d688cf12fa259c2e1874111424a64a95896e8ae725b41fb86050c1a15cc32f81f703ea23e44ad8e208ae725944be895d118e15cc47948f987ee181430b86fd0042003c0a781f511f225944be88f302661b9487748f987ee181430b86fd0042003c0a781f703ea3aec430890b026623e24b6c6170c0a0fdc37e897107ee25b473788f912e6233a737c1e311e5233e0fb81f5119d25ce0f1890a92db07dc0fa89bb145625dc467c1ff10c11ef630686050cc600bc97183f71cb60f847378425119e3a543de896c92e326540f188f492db267430286170dfa1b9494047bd871a184c30686050c2e1bf44b681b1036e4bec758897d12ce170c17e86e50e822284453880510021ef44b885190022511426a8973145a243a4b6c6050c2e1bf4007802103ea053c75a896d11e6242c0ff918292db3afc4be89770ae704cc2e186e50ae613144b64ebf83fe04cc75dc1f521d93ad60f188f31d6307fc750c1f5230d3a561fb89650c26181434a8e2983ee07d48bf91a9046e478247cc3f711f1233e46488cf0c0a185c0fa86fd118e07fc714918a9d0745a48de8275210939be7378e7691f323e40e7891c9cef39dc309860503ee07d434a9169233208dc8de4e778c26181430b896512fa1bf43728695242939be30681f70c2e07ec0fa8e6b0c8a25943cac3a1072223cc4b38795285a0e0a735c60d0c0a197272dc02f25c60fdc007801d01ee031c30286170dfa396c7378e6b021238c48504e6f8c26181434a4e6b8c0a185c37e800f003a03dc0638e6a9cb7181430b86fd001e007407b80c70c261a5472d8e6ba0f647b40588bfe9cb7184c30286950c2e1bf408482e917fe4282724c00f002e007406380029c6707e40fd83f928de51ac1ef4e31937e1b945174a2b93761b945154e2991d21b944674e278d221004a37402ba84a00aa6f7c245046e406a6dac1971fdd36766ce81990342068c7f84d9d9b3a40b40cb8ff29b3b067c0ca90fa9b37366c6ce818d032a438a6cecd9b1fe606147ff4d9b833206840c88fee9ae7005c010817a9a9f03dc63d81e5124d352e4d889eb1f4a276a69cc2e505e22662666cccd137d34ce0e8895099fb183430281f703ea19863308644999b3ce44d9479583ee07ec3ca4c698bc2) (ReplayFast.packedGroup 6 0x124620c932a889f10246e743d787f6113a192c2d125ed0c5e2ed852a8533506414c431587ae3a8a150c00706490a7e0f392c483f30f7448841d989b21452077c4010d222e4a00ec57309e200742b980ef00b2076432f88cd03a2245a077c1f703f20f0c1fc8661134607a41c789a6803b15cc0fb81f50c2a124400e80ef13d613c402c89f107c20ff42e183170c260a5405680c313b6352c33d88a1115646cc8c487b1053e0a840e483151019184e27889f113d6184c30286770d2634244509299098a08d44f344f188021e5427840ef85b6074c4a8401d89220a74309860d03ee005c00e80ef0d7a0a8a248c61510c20a743fe89eb0922234a0ecc1d918f60e3c49348618c2a2184a3780590cee00bc278486188021d82278c1f903f613c435a446988d24b5a30ac3f928de19dc048805910c2342445092990c2a0b7469946159a22236a151c61521be0a8c8da486191d20b7451747fd85b20b6c47246b58e6242aa32fc1f7131a25e22b9c011130e074c48940598c2618140fc81f505220164a3744f18042024415244e390c223ea152c96903a6243a010c60d0c0a00840f5c65f03ee3a840edd1e9046e46c2010ccfd1cd600840ed808303ee07d471081b121ea071c089907883b70084306860503ee003c00b81f50cbe025c710402183ee1834302865f004233f41e180910c2607ac1d584190d6a0a948d5886103b507ae048860d0c0a197c00b861703ea1c5c1da81eb047e08dc8c2900b035606dc88e917706ae4d142938555139507ae0fa81f7229618340fb801703f607d44ad91af036206ac0db8349224209ac3a193450a4e51bc714855504ee264a010ccfd07860244041860d0c0a07dc0fc81f50cbe0ec420c802105220a940f5811312b50a96309860d0d6a07d411b918103b60a9417689aa83d707dc0fa914a8123183430281f703ea0244271865f03d6108c32244e381221d742b941eb8e620326719801081230fec216809105561054309860d0d6a181430b87170cbe0324385928281932684351927c81230aac309860d0d6a10544d589d30122086c4bd409183ee46d43578a148107024404187fd11a5020e04888c10106075446f40838eba326c04187ad0cee024446083fb0e6218340fc861703f607ac45e8ab711a21c5c3858fc707be105c06488cc83d702440e788c08193103c47285e316e9024604880c926a603dc0f584f089230bc416e89a28593137c45641db93d61a8c4d140c981920b22048c0c901ee1cc400781f9002e07ec0ed8d4f082a0fec55b83df01221242041c1f903ea0b2404184010521076e4c68017003a03dc07680c90e6207dc0fc81fb03b6000c16182c9083642ac04142c983f207d41fd82910021076e4c68017003a03dc07681f703f2076c16484171a9d076e6a787ad0cee34cc0e889171272104427140c981ee003c00e80c71c4e03220ecc1d9124e23040f5894883b307640ee81db11a507664f381d911bd23260d581b70aa5225e985886e862f0c5c4d84241a8de22941204317862e0e3e43081d3071e15fc20e87fd12ae17943098605001e185c3b08951092617dc262893f0df64f1c34989350cf64032430c1e103a623b23fec1d303ca23023cad46b28dd19864c682c0871f1e5430b860d0e2a07dc0fd8661071a0e6c1c383831ae60f0c1c781d312390e3e0fd81f5071d198633081d312ad198633081d31289198620381e10e1224b433088b3253e4af40e988ed0db607d449f890b02960eac1a347958f2a0e541d189668f2b101c3ca892d139654ac5064795880e074c1f381f903ea22cc45d929f103610844ab8d09257a19dc485929112260b7c48747418ec2124a34ac237235919862dd86e30abe225a221c605001e171426a953f0a290e3e1a0814b1d550c5e0f489ba856b0f8c1f28982835317543ac4083810634e446482e711c9020e46989eb05d2261a010c02112fe268c17389aa804300844c382db1331008616682d113d5004630b8011082a183438b8317056a105c20181f7002e008404183af02f206a44f185e3071e2584479870b02ba448c15182a518490e3e0fb81f50e160e3c47b815d223e08dc891438f83ee0b2c10d88f502ba448a0d4c1a90e1607dc8c9912b0436245c0ae88f68353243c479870b02ba44aa041c617002210543068717062e0ad41e181fb03ea0d041c784430c1a18140fb870b2382020c1cc912b11e606a432f936088871c2c1cb91c0871f004430b84150c1a1c5c18b841703ee110c1c7895f12b9110e0fb81f512c21c2c1cb919b046e45b21c7c2d1059625ea18bc2b5002210544c28967082a105c4d082cb078607dc00b81fb03ea0c5c1a18349084651247644317882a183420b89a105960c5c95c91e8862f183430281f703ea108c33042b58022105c20a86050c2e07d415a83170e6e1bf41c78985135e26844b382cb03fe45821c7c3170e6e0ad40088417082a184c30686050c2e1ad438b86fd0c26181439b8695071e25fc4d5867d08850e3e0fb870b12490c5e0088417082a0c5c489891d1242245c48781f703ea0b2c10d81ff228d0c5e2f182b50022105c20a8403062e25fc4cf89a107d60bf44b081ff071e0c743fe92992a4e268218bc7410022105c20a8403062e21843ca86170c1a1c5c3098605002e0074315875d0e02124c35e80f511f2271c4e586af01c2)) (q (ReplayFast.packedGroup 6 0x352457642c594be4b5c45092990f6a3d6c4378abf0d3a105414483ad078a0f1c7908af701a64aa41628a9a8b0b290c0e78a5e892f125c57a44f5a2fa4bc451e449783aa297a21dd2d514e510e63198458886b10d40f181e903aa16dc21d8439125223bc2ea8cc30fc222cc4558a3d1246125c4ac83f525ae4af48be891f0db625041fb8d56892f10d40ea81e311de07a4494843b0872330c4598a3d12460eb41fd93a9123208d44a9448187523c8a21ac4351296104c21a8a27121e2842202c49f059a101221bc2550fdd10d624b843b086e10d42ed87090902275c2b2852f263622d44f692e913bd120621a84f50b0a120227ac5db087610e42e184f48b0b10d438485db087610dc31586db04561594297884f11261c9a240c435086e27fc4ac85650b0a120221ac435128e10d45078889144113d624087750aca22cc64c892e890310ec21b84390bb613d221ac5910afe156c21a84810b6204d43fd44818b2215fc2bd8480886b16442bf857b086a120648381cf128110d624085c10b22156c21a843b09de21142d88605121625623fdc90b121916c62d884808c0b12042e0843b0c09120624085910afe1fec45f81cf11850d863ae83608ff716442bf857b0ab610d421d8439098a281448285bd026a13bc42287fb1405181621c86048b6316e42d885910ab610d421d84390f5a18ac33b86db036912062c8857b090215fc48444818b22156c485882b109620b42c8857f0ab6077c21a843709022402415c5bd0b6216442bf855b086a10ec27784ed026a1b6c315890c8c1b13c43bd87488b63125c49485910afe125c0e788fc8b2318342f285910b62074449b80b3086a10ec21c88ff0f79183624b860d13da183405a88e68c1b17942c884970c1a277c2c885e5111e198e2e4875d0bed183630685b18b62198c2fb460d8d42177c21b84390c1a20fc25c4663892e198c3ae85c113b9198e2e185c1141516462f284970b8e17dc262882b0b22074446e88d50bc21d7447586631a15164624b843b087224a43ae893b12b2177c2c888fa9057131447381d112a5125e415849712211fee2ef87fa905720ac24b81e511b913ce37484f291b7179446d491d82b2009422a8514892f125c2628a091056280a48bc0310b5d20ae2ef8437087220aa48ac46f268e17f4004845c92271174313491183ca239a47fc5e311fd125e24b81d312a518162f187fa892f074c30241b5892e06d427646058b82101c49d843b0872177c302490fa5fa210447d490b8b8610d421d8d270dc64e1a484c1df120d23fe2ef893a91f7177c21b84390d4212e22c8c5c30b21223e21a84391432280c2c38a169113178c21b8439111120ae4158f389113342c415c6a11a5d1ef6a5b84988d4f19dc98946639166170c3064605a4464bf22c3c67b1c4916162c3858489eb1dd427a4587a63622d464c44f590a21812279c4f30b0e13d230cc61901b6035c61d46199abe03645f2402d86ae00b2135c26b22ed0a1614282a08c2f48d423d92508c1b10e421d87748b0b161c2c286058e1214ba2dac5c90ea113c6255941889c70f94a9644438b6a53bc51e443d847e09148a8438f84c602aa15ace9911510a9679c86a1110d089e0868ea4801f003c1134241801e10f20fdc00f140d07de00788fe8183003c06041f5801e3e520f5c00f13e90566007888e8193003c4444091801e1a9a041c00f1055016600781588057003c30c4025801e0092010c28b042500760309414802f2b1c008c1d314b1003e00b801109c6003c00bc1f700b207d43de400f9cd601640fa81f7004223ec71081ab036206dc00e83ab002e003c02c81f503ee388404a860d0c2e463c8eb912700560d5c723402b938a15d42b2856f139e272c22189c88043004400e83ab1386183430b87170e16479c010805903ee08dc8d7402183ea461200ec0590022008447d801d05c627aa008c0590c1a00441fc824101050086302860d0cc6008401589f10c0a185c37e838f23c9020e0f58423019100ae010805903ea39ac2788091130e4c344d8402183ea07dc01080591cd63882010c021083a00aa010c41d00b20ec40d881ab036e0e340fb81fb1cd600841c5808321ea13c415a841d03d6183430286170ece0a9438a842108862054089870125323334484831912d924260fa915a83d70164306860503d523ee02c82df003923e6122901c91ef08fc80942f585ea08fc12290a8918f072c58b45d18b6a15d42e985d0871f1b944d8402b871e00aa152c4070826249a02cc2a5121e01640e888c680b3004427883f900b123d620d89ee91e70ffc38048ed81c2095477648119022461a474c12b0a2d23962da8ca11085235e1d188d691bf540464c48db89aa15ec2a948d3a86652aa468c5cf0ea11dae20392fd05da4ada1bdc20b13e50dd61bd837507bd016e08c805b0ed523363a1819a8d3f0c2c34f48c18c1e1a5a45ec6370a7d21861d687188ffb117422f84a98952128427b85ae8fe70cdca4f4795807e528a21ec1c30d4e4a721a9c43d039e26445d542278832097415f82270e6210041a986a703863dda1a9c4010e62106412e929d061a0d4a145c00705151af62be8ada878304f41e0466188fa3b7232fc57b1425189e2e289088c2b189c9ec41cd8bc607320fcc3cf03f1184e03887f2894f129c4fe4573800e3c32295c0071ccd) (q (ReplayFast.packedGroup 6 0x1a1462849ab8d4226aa4f5c4192749279e11483b293cb039c074802485f70bec18d49ab81a626aa158c40904360ac24f1c1e303aa2c124efc2d104aa103c24286a5277d27765c58b8d07ea4db23e4c1d5160d1d662e987588ea717543e4875293b71f64a89851493af10449aa49d58df214624e9c1e31621273e0598bd68aef15d42bb8b0c939719ec33f8b3a939319ec33f8bd2936b2c9409e8b1c93071a845ee491f8096260a476c4d5123d155e0e191ee85eb0b4447640218c6200820f7c2f503dd0cee4da80f70aad001e19d8006844f019411349a181ee26824c9d46904ba105c94e83f9132519062088640938f25ac6c7444d830611320fbc3fd03ed1dde1ff80c90e99112e33d92a68893112c2248776938b097c130848e93874a7c6d049c1969636845a446c58d4a1b124dfc1351b051b1633f86c4937700f408a440587d210123acc4110d5e1f243ac46c585a21b124dcc70b16a926de57486a3152d26d64da8d4505d233024dac2dd059e33d24d9c6a31c0926c624694a88aaf0bc42ab82e5199508969808671298a08924cfc02f133e4a723c4c6a1152d190e9a78789052500b6321802c935f08fc8d849ad848a461a151c2a3136d257e388871312bd26364c685549357174c6d449a790fe0a424d2c62d0691268e1fc93c505210c3620a830c915b06ac0d3804f12151d1e3a3868911592686017898b133f19dc6f4499d8dd231124ccc0db176126560ac81c093270a8414849918d422d0a4afc36712bd232e26a88ca82530f54094887e8f0718043c1498f8036053a4c6c4db0e2d024e26a897f12fa024a4c3c6552869261612f80aa9307227c9f8875093031d0c4a0497f808200f428a497d80ce01ac6e0497b852e258c349469fa7fa548c1c3430386060caa0bbc1770d3d25de103851692d3155426d92f884d709ac8eb496181ae25a236ac3df12c21b542a949738082536a4b8c25d07f2364498942698bfa09a24b7c5a912c11aaea6986aa92db09747688095007e3a6a4b4c0d91ac11f3e0e187ce92cf547414a496581b630d2448c0d701b62c42435c41707f24f2c01c889126024bfc787886a9123105c12e8f01279600544484963852e18c414849618b4e3f841ef495f9cea00aa3bec77d21711af62e686bc85331164319829892bb029c2d749258df224924acc4d50a9e01d49fd42d985e20b641758c7092af173c0f549538f8e0a5248fc4010b2a136c3a6891f26452546020889e9297070c77c49498082012c0dd4827837e209c0de407780ee29040998aaa928f1b945544945a69e18a4a034941852e0a54024887e927f035c06c8d588ce319c449dc0a7091d24e69f28d8b0dc6360a49bce4d052124d61cc8c7e86571654a4d4007800e0caa497c87f015524a67a7949f0a25249e2a388690b5d185e30b9050924b114ca9d4923a7fa534c982492180361374456490b82e6242a48fc68d0e0124660b9855100d606ea488c48f0c1e181c38b48eb83aa23aa227c70b089d24361cb8d3091d7079c2f48561027e17544868a6512220974a3493a313c23f7c1c68a5114a6103451e870b05fa24f445a86db0dd2202452e835b0afa086447d88eb007124460f38a63149e08d445b888b0d46292c4038a4e921b17a42b0813f07f20a245298a3d11664a7c693890d257a29741d7890fa5ca1b6c6a6490d94a2110c529490b82de0092484c6e90fa328f438583912a61162e2c587d0920f15d42f548f991f2454a482c3fb0511164604f88c30eba1642460c6011181240e98094d89203178c96a48ff97321a845c348fd8ade1ba439748e78d1a1a2401548dd8e1636ea04fc09f058a074462482ef17692246980830e911f1c2c6ee482b905631741748cb490570bbc1708d1e8d1f1c2c64240b38baa240a04fc09f01660b122d8cf75114a2244326897881670744625409f858a027c47381d1179a4bac61b409f813e230c2d884170b2220ac16283f904ba4e8c05980c51e62033697f821525a502ce1fc946910c2105c4f093a304ba4c4c148898b0d1e0a2c6ba853f0da62374447409f858a027c06686990166239a04fc8c30b62105c2c8882b058a0fe412e93a328d227844778861111e160447d8a451e02027c9da815927fd23ee12e83f926260a44318853f1e9e1462475ca452761223e44788eb23ed02ce059883f20f523bea798f488b630b1407880f30b62246c85d48eb83a2125a473c1d11891230e16281e5118523762c084550a3123561ca92b72a55230e16281d1182d22fe2238498911f1b943718da4905b0ff450f4591858a16440e88c468eef1ddc41648898e16338a2d8c5b117c2036c61b484b8e1634d2422c70b1b9102ce05980b11a0d20fe33d867d1a0d0c36399830c905f3ce461b44358252009202dc43500b51b8621a86e0825f10d40974773886a1dca416c435105d17ee21a85fa901f10d44074777886a1dda3b7c4350edd20ae16287fb8fc21fbe0e88b148fc3077c16246058cf616fc1dcce37106220dc94c88a907724bf22d8c0d701b2356a2c8c1e70589161620b8962892f1c2c603443b8876331c1708c6c88770b3c16a8c5c858b0b1456681d314bd0b1624b82c50eba2b5c04d8a5f082a105c2f181cf157e2a6c52183af08762ab2162caf90b860fd42c282c5155a0fdc83092e5075e2afc1e68a5f1f1222cc94f8d270e7a) (ReplayFast.packedGroup 6 0x1b8622391fe8bf73bac3a7939088973c4c42084be85ff112c011412f825e17ec37082ff0639112e2258c190e96112c70c8e1707ea19ec2df8eb71379112e3a581d3189a313c2df844b1122228243dc41f24351d2e46389b910f61d2c60c49c181760244485808d037d1d2e2f1841304ba100464a8e170ece27046de870b072e1b6449e88b50db61dfc3a6874b0e5a17343468e0b1d8a139491a9303247d270600780d30d02380a43dcc951a863b6c70b82d70d464aac43d49b99832325470b8cf305c619fc75b889691ff07fc8af48c7910e231c0e98e64918f074c46348e18d46237e2278eca918f2edc1f3876b187122fe069868091234a6479c8c38863f0fb418f488783a6313241bc08d0049204e40d87f58736138a3cfc76f0f3d1f360a0814700491ec617682db18dd0a6e2be829a8c1b0e8c63c40af815e1322294c6650c2d132e1c88dcc893b374c34c448191222d0c06c8b04850b12143578284877f1b941f788de872b29240e88b1a86c71a8c22742fba79a291a152ca3303a22c02142c5b90e124952112c529098502be15282fb016a0a1415282fb044a2c3c1b18b8316f2342c45987ab253e1fd45978d090cee4af436d83f50b861b8c9878b7b169a4a8c26580ae86c70aac3d68991168219dc44392a8844b0bec14282a5093a0efc1fc85e5118e105c6e9946904ba17cc2fa80310c86089426a85130a2a0ce43e794f3029e010c97042258456231c1fc860d0062231c6e985f304ba105c1fc802f09020f7c2df83630d3a08941ca85af1622133c6d084850bbe4a4a1b1d46912f24f2c1b1810f13e9183633b867b25c22e3458d8b95015a342c40988be893b17942e482ab0c561d743318ad7132203cc36d84930136183420a838d04561274223923a893b2c4c5098b5a877f0efc4e586990002179401884810b7e0fd43d88b8f0f9a22a42e284d5106e222c2d78483093a26e4455c6a10d811ec62df83f5171e228445488ab253220dc3d88a9b1a161b64598870b2a0a2d648308b4e8f9b2c4c5c289d1166512065058b8d14d22c6a1dfc2ab0f5a1d744c880f3033a229493e439587ea26f2142c2a505f60efc05a839507f2238420b946904ba1f345be8b0f16f22e0c35083f50b8626f446f86770dca4c4c1498b4d050a12040be87191a022d5a3e6c8ff16362c4458a8da10e121f3445048ff91fe27045cd48ff91fe27061fa867b0b7e2e3c4de88a10d424a644e148ff94162e3443788b70f0212fc5bb48e1918e2df45878b7916822e0c1ac83f50b862d5c46f90610dca2d32463c8c716362c4458283f50bbe4db2463c9910bc6104c43788b3253e270447089dc872b0aac3ae8ad701e610541ca8b9916322e2c5a4835916c10e5638c899125161c241ca43bf854a0bec1df8b81165e2c3c5bc87f59a1622cc45b929f0fda0bd45a082ab25962e0a1dfc3bf118e2e6458c87f51741231e4e588ff16062c6c58880b7118d23fe4e58a11166a2e6c47f83f3148316fc4de4a11939632643fa88b3171a2cec41986cb8b8233fa1dfc2ab0f5a18ac3ae819d0c5a1a5c307871501e60efc5cc8b190d962e2c5a487090d5e038485290dd29ca53521dfc99125161c245218a41162a0efc5c349d18d4227424e1cb1119322e1a3fac41319321fd445989c3167126e605b8b30918f127c2df902a9137082c01247f58fea24b224cc617045510de35780e1086d0e563858b5c854b0bec44d878d118e0a941ca8b6514222c2a1cac2a514e60fa45c788a125323ce46d742a5854a2d945b68b671616104c35084851dae034c0708b3d001e178c97e88b70f0212e444588b50efe17044598833080226e4360867725c216d405686db093208ac23c8726854b297c5398abf155a10046d784850bbe1a842038ed701a6003c5558395054a19dc2da86db12792afe6d78d11116e222c9474aad83a62c12555c1d316112a6e58180b71c6e2c4244dc89b16ca29ce0e98b0e9137226c463c8c7163122fe2dc8485117d226e44d8b2b0cfe2d9c3508b0b14d3104c44392fc9137074c58182e71135297e0e98b1a93bf1a8c470c48514d1226e58c8b0b1606226c58848c783a62daa265c12b267512fe2ec848511c10d7e80a82fd167d0bee265887510620fe45ce8b7f14be105c12e9469071a17045c4848506be2e7c33d83f51b4200bc45388a9100220dc71b80ad038e4c4c4c9829116a207f417d828a86bf51a41c68b9d0bbe1a844ef88b5116e20243c084bf01a600e4007821916be1c2c463835e94bf2dfc5c4848514bd29a60708ed694bf2e745a38b8908221a9476b80e1162d113e45b87ed116a20242274831973a2dfc59b867f0b8202dc5c48e3710624a644efcd0b162d0efe2f089de85730efc15c4a438e122cd2520c709168928be2e285169457024414a4a19943211ba513c3ed20290aae3ae82aa944315442aa84db25f23b9250ec4010ea23cb47a4432d865a3d224f5c3b713d60ed250cc0531429285e23f922e942b19449fe82c29427178c49e49918d4626424d2c96707aa2692508cb671a164bc46d04a0ba0422e82282c7090ea5058635c816114150cee19d8504941f0ea4a40415f82c2057c5294a0d84c627aa505c70f158928263648ba6940f4b0c8b24a0583fe09fa501c3f309e927fe33f8e1a93fb17a47db49f5a8d2264c1d949f185c607fc8ae49ed97a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134e2ba822a86031b7c269870706021b32333c66703aa2f52333c9e313a2276c0ea83af07ee0a245eb92e5079a0fd427a8a3d17be22cc0a5929f0cce0d124e8c9e313b607544e889dd298e2f5a4eec5b70165276e0ea81e917b127465f385630ada2f8435e8bde8cb30eac0ba8713070e19642aa49cb8c123d92187c6d7061d26ce1cb872c8327086c0c949078d5e26ca46ec70911b921c61cc88708ba7174c48349bb8ba617aa282c5630a0926562b180b2912b1c2444746ff8dfe213e02189ba8e5715f44ca45318dca1cac4498895109e4a7c298440f881e371248ec5cb1239270e7eb823f20e121362be8222886b023c0d8843490871c0c42642c790861bac09e82c6937305b47cb48e191c2460a4bac3c528cd23f60068009030123a62fe821091c346b411d904c91bf012c22e48c7918e2f3a462cbcf118e2fda460c00b1b19224605f8dbe910f221c3d8c7b11ade0b4c65c48879a86385c16b8c9490db00240a748538b5e1d1c71747f5938a16ba3eac4d110a63baa3cfc1bf067206ea3c2c17102da024217fd4cd042a023c0e0406185fe131c03080ef04be1a44061829525ba1004970948b085e1fcc3b9cd8d02291c5e2fe92ff1c591b0e20989de86bb072c1ae407380e606fa1b1cecb05ae0d8a312c5cd14390bfe030950305fd121e3c288fc889f121c3b9435fa5620ac2140d4e505010c2e50a93448503033c0ac8e8684e3039c64f426d878a2b8a110c30b0286388a0c9d195152a47ea0b1c1d317ed04e62b78dec820f0b7c1668c6e80c3041c626810702c6377c3fa8e1700c204e43858cb9274635bc69182cb0822178c0c98e9d0eb5064e6ef8cb91ade3a742274061820e36c46918cb92062058c6ef8c4d05fa1034385839f07d6288c2f186d9202a22cc45a825904ae1ffc404831d06360d741ad86e700c204be110812e82c7041c3fa8e17120a04e60838c4d020e073c5ce41078e6222441fd819304da4e8c20b93a905120e340b18cdb18be339417e870b081a09c468785df10da24f445988b50db61ba43ff88090efe345c1ad872d0b9a08fc11b855b0ea2041c1f68a27179e0c6c129813902560f7c68e8fe10a2d09c60c9889107f6058c1448ce51e56343a0b1c16305c6224413683fb03260a249d182710d42367c6e881ff0e160a041af94f71d3e458a1afcd9f05c64acc8f095150cfe234471c428183fe0b8c5b992b30c4a458a138c163112209b41fd819305124e8c33282e323c64bfc980821125f24acc8f3870b1af1080e381943b0229058e448826d07f64ea41c681930512105c9d1818318f2321c36183eb0e16080c45988b50ffe20240b18bb70faa178c09c8253118a0d7c659896f0db61ba40958cad0b9a3eba101c6d9176d058e643840d0e161b0c4ba8c7906b60d7410c8061176e1f540b18253057e0b0497f930125f20844101916284db064c44883fb04e20ebca638427079a1e7c1368c6f1a6e4e3c1cb870b23764704a27930284db0b4435180f304d909c60c9889104e20eb43cf8891032609c41d6838d07f60a046968c6f07d607fc9c78be30e2e108c50347179a6e1c2c38b8d2c850322440c98271075a0b4412a87d5050223846bc42819122064c13883ad04aa1f541fd80f3137223fca8a8b7311a20a02138c19311220fec14482710f3f332462f82d70f3d09c64438d2d18de09c40ff938f1385221e16882550d461f5446f88870fa9225e1cf89c28fab2edc63c8c870bc61f52443c39f106307fc4e1479f9992317c4708ce48e2f0bf42f1893d0db204e480a86db0dd222cc6b482531ac61ffc4b7857d0b9a23a418d46c398f20bf464342719a5a0e4469b426d8cca478a0c9c26d11220fec13893a920c20e341ec81930b9e1b1417186c30cca1e7c38591e70e2e234436d893d0bc63f7238bc61f13a2478a361c2e3162e2d7c20985e30e1624f43ab86db116e524444586770d861a845c446c58d8a2c9a0c9c3d91062225c362879f0cfe0b8c385871703263a7c93a4717a3c2479c0ce88c10e2d09c613883d9110e272c58b8b4716be2c9c1b192a893971b143cf88e113b51e7e0e78c08833f1e7c0cf818f20091e7e819818d225d09c6448906104db272c1ec420384ae03dc101826d04e21e7c840810d2051272e44884c71396173c1fd933313ba1b1495988a313a223fa4eecb2725662e2435088a311fd237e46f8d789397272c5a849db839e2f8a4ebc5e32029274635081cf1871272e0e78bf6912f073c61746c5839e2eda140c2811d9622cc45b89d7111636643628d9e850335e46e58dd107d602dc33f82809123272c17f85cf0fea224475b8677183233cc3bc82e3112d1c3e20981650e1e4f0c78949cb8fea3adc3fa8c191b0e33cc43788b30ffe272c4ee8e0a9397272c3fa89d11c221d9c6c382ff0b9e33cc26a857d0ef2276c9c249dd827a1ba49ea877893a31fd4679851f0e122744171877893a31d9c8fa889d23f50a062ef828093971fd4aa08b6891ff0b8c47f49c3a37653dc8aa49b98d463e8a443c2d105c631ba3fac8870fea107400f495784ca4c1a463c1ff176d22461ff8ed8909b1e8c5b984b290831f341a247f583a6101c20e82ff18721a8497e88b7111622ec40d87f517ee0ffc2e782e7083a1d9c99186770d851fc61e0884d063d1d3e2b2872c8c1b0e6c306468b8d16255a3a5c7f10715) (ReplayFast.packedGroup 6 0x26fa2f5d39b268e179e03881148bab0384373458f8b1e12e22c2c0c30d22100497045758186264a279c1d5061e2c1a0e4d29f0f560fd468481c90cee02b4a4541f383e620e45f2406384ba106400786b501ce03a40ac806281d703ac11541dd8e121a3a075c12f01d617a40ee83f90b0a04bc12e80ef274654cc2ea85b70bd215d40ea80b30bd630045f48865108e13cc2f38c0483bb175407585b70aea1d1c05985eb10ca4a7c0ee812f03d207545568bfd25ae2a5495e8b0902961b6c41641dd8b6e17542f58863107a02cc39b812f03d207540ee8bfd001e26ac609474783aa2b12381c5cd0a2e247c28940eb8e0604bca9981d50aea16dc07589d117c91c0e2ba85b703d2075460d875917b113ce09e84f28dcf37fc6fa8db91c12121459644f3888e13ca0fbc3ab03ed085e10b841f187d1b3674b81148bcf097407784171ba64e8ca9985cd0c4a19dc3a1802f0d6a21ac09380e701d2134c0ac8faf0bcd1b1623194468ccf02ec12e817f285e0244485808d28164a42308c8131239174e1d58a728ba30754407458b8832309a2b5d4f50d890cb61ea832c82c3176c0b044098ece4de2157c409055d13d62ed8bac82ff02fc0bf435f8cce34b2187c31106bd049e093830e89a71cc43a3444386da257a1f5c1c312410c6e35092ac83bb17a401181d503d23074a85812f825e07542bb81dd178a2efc2db8bc90ba2174c5e9886310ce4a64445831b147a2f0218dcbd107f60eb49d48ba3177a20e4403412f83aa04ba163c1111d2d096616886c684af4ccc10fc665256506a60ff82e3119d04be0d4812f09ea077462885e90ebe4bec2218c0a835306a409785770bd217543af825729ee50eca7689af043d06a60ee81a9078e0f0c09785770bd21d7c97d8257042253fc97f82c084af077497d84f5270a2eec2218ba8840b1e8c1028b730e063c9a0d4c12f09ea07742f485850baa087c39d81a917cd087e5dd8611174904be27a81dd058e15dc1fd85cd025e087c5f285d504aa289c60583ad26662ee40ff839f0cca459a075c5d501d6273a097c1dd07f613d49d48289071a04bc10fc5b709a504be2ea83eb129e2ee460581ff05fa28f43858a27081a22bc45988b504ae096437387ff10120c6c1ad821f025d134e16384f503ba0fec2e6857726660a242698665256602cc5d444f58aee2fe40ee82c709ea2fec56788a9111619f450444f58b9a16dc5fc858b09a615ac27a88b88b1717541fd93a905120e345d38be9147a24f445b86db11161d4433b86c8858f0b1c2c581d51795162e0ea82c70aee2efc37486cd027a1f442c58bd28fa315dc5df81dd07f60a243e88bc0907307cc4c1458b8b1623923b3c1d513b91b7e36f8739a76609e483546dfa2f23ba48ec456daa2650ec0e042c783aa0b1c2b68575184515b62b682c689eb20e44dd8bf0890f1cec5d942c783aa077424385e90ebe4bec2db857713be0fc44ff84f50dbe07fc94688a1058e4a6451e8c04890f07542db81dd07f615dc39c87670b6e0eb49d4848718861d645ef448792121d645dc8487185124265d28bdb090f04f424347678aee07742db87391212310c602870b0ecd24263748909027a280c4dd8c02940721943ff93d517511ce61fd8bf914061ce45f44a038baa0eb49d480eb0ccd1ce6385873893ff31144848c0c93bf2fec5f98a0317d123661c882ba8ecf1d4c61a47398ea62fc213ec39f03fe0b8413e44878dd20e7c24393d48dd71a144ff46df8aee2b3c39e89df0dd62fe2110c16d044115ae5fc82350ccd07760ea84d303ba16dc60d856b0bd2236436f857d0ece1ce246cc5d50bd6218c94c88d915b5204e0e28af883bb07745628577161217a400f8adb080e4bf440988ba95c707fc8b9456b83aa2b8c586856b045522be51e88af1f792c362bb85e9003e2c242ea85b70bd6219443387ab111607545628adb15c61a8499386c104f21b1a584c1e903aa2faa580c15703864f8236fc1d50dbd2be62e585af0916247257bc4d928892bd64db86af0d422a7a576cd7d11411d4e35087528fe30bf41c887f095c707a460a4adb83d2304a2bbc1d50bd215dc00f94210bd21d9c56282e30cca47a2566c1c7213d2b160f48c1a957f23f4a72933d019d2ab60f48c1c953717a4263457786222a6c1af83f727520e3483081d529e215dc51e88b50efe1c2c3964aaba5e2349a27acba909ea2eca0d4c5e90ebe3144a7186a3181a06a45dd4a9b86224e8c1af483f9a3e20fc6904a959a4e305232bd4330cae08ca539c3051b861f34506c1c5141929a617382e314dd02f613180e7091602f405546578cae155252fce9305851a2e2fe85ff0d15290e17682e31501076e0ed9186946f105c3244a238cf638da330d49d1dbe198481e4a1da6865132509d28324a214b48a24a1185ca31824d6d1e9135a4142505c03f279d26be82889af23d1278ea2989e30585281e8eb89f5a4be1afc92e498d931a15424f1c2bf26024bfc32881f882ff09741fe817e829b13540a64481890228da4efcc43159e2f2a3acc5d501d50d7e0ea87590ccd06a6208835f03511d662db822b13be30ec2ba875893bf17542ba80ea93bb079c5314837811e20da4edc1e3163527463ac8c3a901f078c58c41f38d5e1a8c61d411b901e046c0f942af84aa0b2c157470781c2035c57546df83d2305a366c56d1795)) (q (ReplayFast.packedGroup 6 0x6d62dc81b4964b12142dc844703691f265fc81d30f92362200cc0191f351ec600c87b0910f006444341078032041a463c019118d018600c8060815f00640574a8d80322a32590c0191b4d2c7600c8dda939b00644e64b1780322c5a58cc019166d2b0600c8ac0953b006454e4b1580323322587c01917c52c3600c8b46961300646b84afb80322bea582c0191cb12bf600c8e4e95f3006469b4aef803235e256ec0191b952b6e00c8dbc959f00646f04ac580322bba558c01918812abe00c8b90955b00646ea4a9b8032382a54ac0191a392a2e00c8c4694eb006470841ed803207b2539c019185d298600c8c08947b00645fb4a2780323062506c0191899282600c8a609407006470c49ff803237e24fec0191c2d278600c8cda93bf006455749dd80322d424edc0191b59274e00c8d8693a300646d949cf80322e5a4dfc01916bd26ee00c8b9c936f00645cf49ab80322a2a4cec01919c9265600c8d24930700645e749658032345a4b0c019164d257e00c8c78929f006462f492180322eda48ec019190d242600c8c9491d7006465d48e5803232e2467c01914e9231600c8e4a917700646e848af80322bf244dc0191ad121ae00c8d6e90cf00646ae48658032350a431c0191c8520be00c8dde903700645c44813803230e2407c0191b3d1f9600c8c4e8f9300646d881d1016a2ac23c4c9b902ad1d4e92f950703e51d3e9f192b88e8f4c040ba94588e8307840f4473584ba428c9704733948a379a0f4c0191c3207a43998e150afe2db40e78c1c8e67307470d8e071be211940f4855b0b1f104c35087090b1d07a66f881e91c2a15940f487328b1f17643ad88b5116e4c6c3c0858f0a5d1cce70d8e070d4238543b087090d8b49ac44e926e83d3006470c85e51be21b1470787610bee1ccc2b781e88e6737c43628e0f0ade006470c87610bca17dc3998df08d8b00643a08e18898722e494d88b70f02178407086af081e1b1426141e9803238642e385c52992532ca0c8295003238642e38dfd19ee07a405b90948e67006470c85f30b8a383c2e38dfd088e48aa390c7330e6a00aa387c2d705a62b422e7c3c329110aa615485ce8dcf006498445e980322f8c6048bf70996313a2c2ce8304ee09e483344bf80323c5210bc21704550f8e47e845a86cb53a49a3939b272a06ea142c1131f1908964f2811482c7121468888b3116e22e43ba878125360892031c16300c6101c3a3839b03a630dc2718c4882c7018c0b182e706ca058c03182e707ca074c3f283a3174d058e387839b03a6101c384892d116a1dfc3a78c2880c7018c14281630bd20f8c0e98c4a87c717a496b88a103a64a6441741638032058c03182850e8e0f8c203892d11664a7c6d081d30e410a16142870e844b176c20786af01c208921f1c1d317f50a162f486e680c712fc1f187470e1e0a142c280630032018426281d317e22fbc5f486a108962fb22c2c407125a22dc44581d30b090a16142874783a62fd22c2cbd505b61a8c3634285850a161420381d317e2176c5f98add17dd0a1600c8061050a074c5ea42858bb6101c0e98bf117e60a14390c4c517dd1c3e0e98bf880c7006403085810442018a1f1c5e90dce074c1cd83e3186e1dac5da4063801e2794074808f0482018a373c1d3189117a61cd84070e1224b445a877f0e9e08aa25fc5e919ba336400c8407125a22dc3c0806119aa1a8425f860d898a334a25fccd5097e33422f4c40703a62f34384892d073622d43bf874f178917462e88bf30dc62fea2e8c6e51339173e81380ff217916de2db9261241e1c8c93f45b78e42498c39292108aef19fc60844e3a5fa22ec40d84e28273006409c8e0a8aeb12b4a65456380322312282c0190c1a361c1cf8c9489e713cc65886e518ed13ce37186e918f90c3e926923108f24982154c10b02063faa12cd1410396434a12bc479240908d6350870e83d3386c67b867f1bf9079e38484131855078e756873c83ab346433e867b1a0904be1c882a881df006475940eb8cfa19ec67640b39c0600660f480b3046a00642e881d503c604bc07781e70aea2c1c07585e90e7615aa11ac12f03ce03ac39b89fc83cf02cca0f412f8166078c27980eb0e6e07542db8b051026218a077c0b3231903ae05980eb231a1b9c54d8585003217a443a85750f92173c1fd85d104ae15aa075c0b303c646340ea86e7160a17443518235116e222c0758259003103ae0f185e910ea13cc1f6830f1536030c96e869101de522c36d95370e8e0e340fe88ae816704bc282857713c204bc0f380eb11d60b142db80b3132a2b0a059c1e701d604bc47582c50b6e1c242b1875301662aea2bbc0eb03ce2b2456886a10aed14160f380eb025e23ac16285b70f12203c282457783ce03ac09788eb058a16dc2824575953615d42bb481391424a6468889d28ee7241c40940ef882a0fec061869125ba109c0779537085e097c3b9949e90c74c3c58d483981864c4a416cc431e7230d23c4c5b70a0a1e2454f48139a8a1a8469f480f8d5e26da403c3fd075628342e983052902370c44d47a38f46297206dca6501b62f9a383c9610e0d0b9617282f117a11f260f187c881b7036c06b8c3c8fa30ecc04d47ab95e217ec56147078e0e2a823d1c96517bd1d9e16e82e905de314a3acc06702f51d1e0ea94f08dcf07544ed46b58266) (q (ReplayFast.packedGroup 6 0x1d2e20c874a92272bc4489463f8c7e514257fc195031a43a257dcffb030a401a578c62700964a8a574d105220e11e48814a0188b2506450041a38346065c0cc92068347441c0d190fc95a317c429e4ac38af6197c1bc8dc0934b1d8c5908b6291f323e48ca420b87fa224410589a5052127b607989ec8773170c05b83b8856b0ad46844a0585c6281254fc0f30ee649f2523ca471951298e35086a318d5295e7f390b3047642ba523d4eb177118f631e927c8fab1f5464646a591a2073c0f08daf0d4a2f62512c1e1182925ee0e781e1182124e623c903e925f24bc49ac1f303ae1dca497c92f0346063c89d492fa4120644897490788ea047ca18944091eb44b40c290fc874b0e9449a48e3a1e2071c83848d78a4614948a148d183c2073c60d4863876a0d021dcc67b077121562dd88d690a30efc728484d8c6616d2423c6a30d4235423fac01914ad058e60d8e050bc2113c6a28e051836384c2e0816284b7018c6498bab191a323c63384850b82096a3eac1d3175d1b0e3618c8c8f7735147028c1b120e177c24280e10f76103a3d5c5c313791d6e1ed87f48d87323c64b8bab0d86319a39cd2af08b62b5446846419836305c5d58bd90bb61902356c06312711aa66088d3d1bee37cc1ac8db68b7b05b447a448d84be02ec055848d12f51126089811125c21cd422445ab82962132298c08d011e044c088892f106d14be0e780ae89eb13540bc93ef26620fac28a85ff08b9113e618844f083a38ea227cdfb089e03740e88c30889f02d44314449858609a474943bf83a6310c268855f080e176c384892d116a4c6c2978c2908ca30ea180c061160904ee2b4926c81bb298c09d80dd15fd04ee180813b058a4dfc1fd83bf10762a7a1dfd37f15f6073c5238ab715d22b0a06ec5c302760b141df80dc860304ec162937f01ba2bec3ae88f115fd04ee0e78a4715f64dfc06e85e501be15fc57f8f5b25ae2b0c4508415075a05d41119299037e1ce436c4131874214c206fc5e50afe198a06ed37d02622b4406e80df11664a7c57d862b15fe1f240e78d27148e2894578413182622b0c56880dd01be22d498d8afb0f920b147758af1039e291c1d7814b0b0207040de851900ce520a098c7c920c22b4206fc7c91f12037a06ecad10f92037409886d90e0a1c2c561860b02ea16aa098cafb01ba179436d88b3253e073c523857f0cc64af457f40dfa0c22b0a06ec6db15f60b1406e875d19321ebc57f40dd858a1c2436d84130bc61f242148ac327e62d0c57f86f715e21eac27a88512636215442388b506021d6c2d5855f09a21f242148ac30bc6238c4fc84170b7a2a7c96687d509da0d6406e80df0d5a1aa409d81310892113a5a1cac30f5e3e2202bc5c900ad2ba61ac8ae8968324241768b3b85c618ea53bca770c760b6c58a4aed80c21d7a542c75f1d1129de16882e710c927b63b289ec94cf0b5c168894e93db221c8fa49c99e32070223ed22108fa40e24dac9b5203e408a4dacee308fe11f48e249aba04a474423e91d692233a7c2aa48e995da4b2a442c665240d21e6332876923d121de8258195221d1f4674487d0903b152448885ae8f9750644a947a1898a02ba3b6c99500c226aa298c5db0e1215a429847398e0a00f44dc935885f31ce466b8ce125ae1c2c17c47398dca1b8c66b40739d2601cc11941d583aa346a38dc9bb136e1cec4ee46ab83a22982326c6a1230117e60e889828b5b0744490459ba542342228dd30b0b1112ce2fe8f0a831344548a281892425113640190e11b69089e4e48bc70cfa30ca106c9ed186103165a083c9082e109c0178677004e0f6c0e183c9082e12cc4cf929d052603141138f45064610c4036806f089a083419a9367167a398c152444da53a0314017867707b60f2414981c30b523dd47a7814f08ce146c773844d136912ce0e280ed004e00bc33b83db082e01bc03294b1058221e409f87ad131600bc33b85ad0b362a14259876d18ae29dc533867d14f1119e69d8b3f00120c8a013cb43075a0f6c20b8467058238b40379433004e193400180470f4208aa233c3c9005e19dc2338b43075a0ebc1ed888529a608ac33287a11eae3d3c6c982931e3609dc4a7446787b6105c11586ab289608ac2338b43079219941d683af07b6168c2cd87a11e9e1f2c00480e90bf217dc59d85911bd600bc148856513161ce453345f980120f242bf85812812117c95785b50e3613cc04f8fc11f3211942fc47cb9686199411587a103860714012804700051e8643b81b70f411aae5a183c90cca0eb40e181c5082e01bca198025000610b402385f510ed119e33281c3038a1aac037802506461f2c2338e788d572d0c33283ad075e20742bf81b7104a2d1c355807111d24ca25a3c8251e9e1e8240ecb43075e19943098877103a3d3c69d4b458cfa4a849654b43882e0f242134b4181d2043c0014b3f9a763dcc59ecc571cf12cee0e185a30b520714012890b00e2154259cd0bb039644a22f4c0610fca0c442e185e8966f203c51e80e106bd27be0308768921324244a782e711c90dee1fe83df13de0dec05f8b2694071f940e98a02966b28340e989fc966748048ce823d23912cc6432821b15b52cbe710895b229608fc8054b2d8cc208aa027c091004a0a54278804e9657413411f91ac964f0f147534435835610d2118c08d0461) (ReplayFast.packedGroup 6 0x3c240d580e906ce199424c83b9092623f438b845c8777105c216839d098a0f1c07e82c70cca06ec2bf8581143208ac30b83b98e2e11621cec0fd082e1f421c1d03b04550d9e9a19344826704cc0e78bbe86ab49d40e78226857b30cc61e844b181908a60c68ff6835318049b940fd835203f405a422182a636720edc6e50dd2395207ec1a9098a105c0d4822928d2088456b80fd0e0a076c5dd868518c61b6445988330d95076e830841703522b5c0ed8221045251a407e8705084e0f1c1cf835517a634342f184130db2170445988b5116e1dfc3c0888b0e5a156c15e86a1090a1a043ba84b90d82034c26784630a4220fc15f85e527790d5617188308453088420b81a915ae0eb4057838304420eb405781cf082e06a456b906106aa1a645e98229044e0b8ca7b91e086ab03f41b881a9082e2b5c1fc93050072043c39a422183521314110430d857e255c161422181fa105c18683f904ba51a4582837104820b0411092ff08850c360ed86e501fa1c14186839f168e4da4450929906a90c3607e870503b60c341aac6d925d20ef2186c6e51c55088620b82c1061a51620edd06106aa06a4110841715ae2fec07e8ba706ce0dc43e481db084a0e745df930500724bfc980864f018a1c844ec439d8cfa0b8c2cd41dba0c2105c6e9842d078e076c160435584420eb40d481cf0f4108860d4841715ae03f4382906128d2109c1f087c904420d5466f86d911664a7c5c7860c86ab1f2438286d911321f243828c7d05c64bd46d1422197f62efc96588a125324ba45f841a9844216140d44221835203f43828221129e23941fa85c30cfa1cfc1aa8920844306a403090610ebe4bec1dd83d883f707ec4f041a980c206a447542058ae627a411f852a83530e74830806113a206a41fc899503fe03f41dc83710fca073c4db8205073e459a102c06106fe1f941b889d10c2a0e7c8b5911b1642072c11090ad13ca023c0a48204877306a41e3806101fa105c16087e5039e26dc1d68747284d0e760d483f900c241844e880fd29ee544ca1d87e5040a0ee475c420586fe0dc40dc89b7073a200a0d4c06105120e144db40fd81fa018410287e503520ee61d683b8870b073c3f24383839e2eea114c69917f60e0c5e940fd83520eb43d081a9082e2b5c07e8665075a41840e7822b17f62eec2bc813301020e1437f91072086147411494488dff03f420b8ad70af6312c38485f525050e1634d81530ba2444207ec1a9075a1e840e780b5070a41840d483ad082e2b5c262874b13ce03f49e586990dfd03f634e933901f91d2e01c82c3044e1a7415a43858352105c56b874b0d3a02d41c284c501fb03f411382b48e970e1437f471b845615e450346ff83520eb43d0841715ae131405a80fd0cca089c2488a07093b17d493b44918af208aa1c2c385082e2b5c0d49061098a043c248869929e623ea248c41715ae13142fa849c81fb25ac98983f904ba0a4c0878b0501fa12422b5c5c900c108160d4838520c20eb439b875f0b0a15ac1dd82048b1723e4764823711ed076e45192ff0422076a1ddc1cf14820eec50645858e6e3eda1ecc9dd13761cec58c43bb8e760f62102c0af13ba26ec58c820527090e162c283bb20c21cdc0d4869b075a054c2c58385026644621c2c7370d36446409a83848b1716148308737039e17422c2c3bb20c206a41d680af098a1cdc34d815316422774a8d8aae87770eec39b875e877706a483087370d360eb42fa84c50cca02bc0e7822b0ba215e49304385839e2fca1c1c22713e10c760808096845306a41d6906116e203a43a541a983524ea41e387b301a610641e2838507f60e0c114831c8773073c4db431d82b631440e6929b1172326472b8175193908a61c180b503524ea41e38419078a0e143d980d304520f84a34906102b61b9496b88a1114e1ed440081cd1242158c4c1839f27aa0c7409983bb162e3dbc0ba8a8a870708a40d493a9078e1ecc0698419078a0e140ad83fb07c251a4830838307721edc0e643b987720ef65d8873b17910ee635083b91242260c17188ff0cfa2dcc8f543b98d420ee45d186e5073e483494a9216877319f496583b9114222a494c87e925fa0ef450284c5175d0e0e15e86a104962eec5e982e3073e46fa15ecd13195607fc1718896845306a49d483c70f66034c20c83c5070a056c1fd90610f9208a45fd824b1b4508a683087c9035251a42c58229057a2e9c5df8bf105c61a8433e91e3114a47aa15ed0610f9206a49d483c70f66034c20c83c5070a056ca3482bd19aa092e1258d0a857b41843e481a927520f1c3d980d308320f1496588a10f6a4a6479042038b0a3c7a0fdc9d10cfa1f220d4c41920c24ea41e283fb07f20e0c1c282bd040606a405e84c503f61bfc2b583d90e3629040ff839d026643aa520c1cf147907ee0fd89b9106e04520d4d06108324ea41e28383057a0fe410183fb07c21a7434c8a410352228c5a141a98d3a4ea41e283e107f60fe420c8383057a131c520906104060e140c380b5044e06a40e7839f015e05d441f870911464842520ca410d0b1a145a3953519452d1e33e867b18b11a162278c610d0a32f2520cb47089e32f45208bb8968f2d1c63187ab17452d1e5a38bbb175e0ee45d84b4790de22cc419929f1a121b2e65186cb19552d0e905917f04864782582c4191bc5)))) (q (q (ReplayFast.packedGroup 6 0x2304a4f460d822610bc1484603801a005404b45e98122269a2eecc0f2689173626982968b634a742b584010e62006c26c88528b37073c0f9458583c21ad22b9c01b002a03d2295c0610eba026a290c0f3125d144e05f9351118113d64288e0c8997227c426845c897301841ad44978ad617241ad44698b4a13744c28024856f00fc03595232736510c2f285f5056e0ff404a8097098a50bc012853110fe12342d2829711921d0c2db42b788e617f415b446588ca08aa1bdc37b161109de38482c4810f021c234906904ee4242234c27504f245d2228c8b105290e961d283a707460e5c5aa43a5874a2c7a226c22b0c2e4d3c4d64081810208aa225c4470455079e2ee81e688931b8c0f14443875a0d5221ac4d519f510c694092830e3e4992164d3470026005416444099b3602ba1f9c803031e11321f6c153034602ba1f0c59f0bed0f7e0e78c16878b0f148e843d98f8e539a1eac45d2082116a041cad50c66020c286848908b90f168eb847923910dee1bd8b0d077b073c587437b877a4b5c450929907aa2be420a83ad05120f1458788f10db20dec44d43d5aa56219a1dec86503a62c3a1ddc0f70bf2064c09f43b987f216c20c9c19306b74c84013431f90263444587419380c21d7c0c942b98396447210cc83709ba0af20c9c193004e0fe4a7180611076026c1d7821906be2c3c57c8f5b1611086604d83af00c20fe4a7182b904322b3a15cc3f9085a100c04d83af10760184a7182b90fca274448088ea85730c7c51e85c305710c7e7ad85e8857736442e742b98e16132c7c4895f101e2cdc45a88b704361abc40487ed0572243210ccaef08d222ea0c9c3f929c620ec2d686e705aa1aac3858192825f1c2c206839105fa4a64402812f101a1d541ad8b0f04a62a92013ca090ac204fc1dc8ac108160eec457873107f62a3436c88b3116a1ffc404877f077a2a7420b92e5084e233c4ef838d0e5226cc1f682fd13ae0aec18f86db0ab60d6c12982c5158a08644b785cd05820afc28b802712060f7a1dec3b900322b041b188ce87770fd42e183b9158204fc2b08a091ea63e244ef88b307ee0ebc94f8d270e7a243c56243b9827e158450483ad082a418421389df078a0fec4578415075a4b5c45088f125320b1436c837b82ea54221bcc2ed01b90d9e1fb8a0e83b7076c3e443018b7e288ca8c894c85f315fc0dd42b383a6204a141c24106f509fe3858ada84cb02a41ef401984ca0064204420188e610fa00cc30100320be44178a0d166a0ebc7ad87c8839b0fcc100868304fd006659a8019146e21aa00cc019141a03844624019853a00640e68409053a03cc030828313fa1d9443d428380c20a0a0e6c367141a0a7417c882f10de22dc45c87ed25360acc0e680f3069e46fa1b3c29d00310be617c8b3506ab105432442f9966a0eb4132c9bb039e2832074c0e902f203f420b82c7011a105c1ea83c704c6109c41b84dd086905e61ce85f5044a05e40a980af01fa19941d981a2844328542394179873a17d49d183f7082e2b5c1ce80e9044a03f42f985ef058e044401883d507b60994131848f0b5e05e400a806700d601a451082c32602137a0bcc097001a4fbc50593e30da24d144c684de81d3048c112839d082e2b5c07e8115098a17cc05a85f50bde031407380e90d3219941aa82f9274602bc0bc94610e3505e6057803102f208846cd417982fa05e440e94f885f30e34332803107660d9c0dd837905f21f6459642f98cca1a641158661135611641dc92ff05f2281a1dcc69b0d321b7c17184f30d0a494c8294379924e0d921b3c69b0cca1a64a89877104561984a309433140e0be430184f30d0a49ca17cc56f05f2346a1aac4171e46109c09383c703820d9c110c7711659049e11080ae8247097407e841700620d549d1812307723a5a091c39d00620d549d1841701fa097438b946907f208941dd80c501d2248c1ef81270bea0ef40dd812306f211440c043bd8f9e14fca678290877709747808f09272a17d40dd4355882e03f412e871728d2089456b83b31cda05fc4c9815113ca030c2188e971e1202bca2f8e63138d08961ce85f5044a51a412e83f90b8a105c56b835509aa131432185150a260ce44774355844a097420b83550456089412e83f9082e2b5c07e8665098a112432186608773023c086897086ab28744f142bd811a10d2112c3b904c609941ee83db0b8a0e7407e84c50bea17bc24785af09b2135415e8837044a23f40a481ba844b033c11242bd8b8a0ee41ed839d0bde0f741328263098a123c2d784d5143203f438c841715ae17d405a83c7084e02bc0be866507664f9c1dd811302220af4a0084fd04562ba40c28199038e419215ec69906aa135468a822b039e0b0c34e874b057a125a1ddc3dd07b6366c2878b2c877317141ce841701fa0ee426285f50bde00c41dd80af058e366c0be8f0901d213d21ddc39d006217bc2fa80fd082e4e8c16381bb03823c2421280c501d20f7c1b38123158606021dcc4c5082e0ee41dd80e91da204521ddc417073a03f438b85f5058e0d9c33288df16590ee620b80fd0086539406780e71e010e7607e84171ba610b41e3839d098a0ee41dd81430292279478094e50d990eee20b809b085a0e7426283b90cca3a240d883c70ee24e541b384988773026c20b842d073a13141e380fd0776) (ReplayFast.packedGroup 6 0xc3e18e804e85170a2c027806700c217bc089929d098a15ac2008731068a1d64080801b024a0c3c2e64345809e019c03085ef022613142b584010e62023c18782970e860d1218ec06706390d16033808f03560c3c1428a1f22b20d12187c75b024a21fa145c06104c2013c20084c5024e0444089861504560a2c0578665078a0c3c14a82910e860974a0080f300c61dcc0b186c305ae09645ec430f8456199457481bd085e0c3c1f987c309d215940e98e0887e7071c84943ed838e42721c5d25f227249048668cbf24c50a2e0278183051600540888401022608ac5949351069303cc332838a8517018402784c504c2185408881830bde1004089929d04561cc4196874305160f341e78665069227ac079838b8af21d4a1a4c34507d90a2e13080610bde0cb40c1804f02264a74262856b08021cc4145875b09a60a440098b288517098403085ef065a1d0c346804f098a1854200812702264a7411584df0c121b5c32e828b15d20d242c2432d809e044c94e8061098a15ac20087310b6a0a5c4e28c810eb50986030804f0802131409381130c2a15ac05085190a2a076446587430b4a14c49708295015e1d64079842f125d049e02084ca81434c8c2fb805528ed013e09380a1009e185413093fd2a4253a475c81bf06a509862b5840100c2131402781270372247c194424193ca0b0a0dcc1c11b3a02ba093c0a1009e0184262856b08021cc42fa85ed26461d3433b8689005e0da42d783210f724e5c26f812103720fcc05740a1809e0184262856b08021cc42f280a10bea15fc2bd9323015e19dc344802f07d60da4568838b07e5028603085e5098a15ac200873101421354381875b0dee129c7a440a18ad6018420084c51402179411587310142006c00a83eb129617fc30388690cba1982050c0610bca15ac2fb804f08021cc409381c1037e02842b9817312162704120895d0229049e0278061098a100405781271b3a054405f804911221d0c49b40a180c215ac20084c51402013c1158261037d013e030822b098a15ac2008731009e1d443a686770d121a342f785f5005e0da42d780a114020a0c16484db11ce0cb4204826103751026115857302ae0cd4332866108da17a2196c5f5098a0a0c16480af065a0e2e2b98150865b08ac6cd82618a8e0982164d3f707150a0e09081250531028603084010ad6013c3a685ef0ea219dc0178731098a1a241b485af0bea1a3430a89130142190c28c82c9065a0a444f58282865b0cd4a6b428381e6131405786430456043c19694e905050cb6057822b0cca03cc3a986ab0ace246a164c6430456052c03181a7065254840298a190ee61aaa050c56b0802013c3a880610e9a1314346891304ba028414381150bd60b24289889e859317d41944283926a0a0c0d0893908f90a0e921904508f648a2027c61500c208ac262856b08020a0c027832d05921bdc20485e50bde4c8c294825d01420a1c08a85eb0a26132c81d45298bde179411584c50c8614542b986830a5115ce0248513109d14a62f284c50c8617bc0a78063065217ac50c828d0b16058a204c04f065a0b2437b828300c213142b584010e621d6c3218515081219dc3448743005e53ec2d7848f0016263a204c04f0ad60cb41648061098a1cc43ad8624865b0184262856b08021cc4346863526460a4c2f7875a859315ac0308401098a2804141832d0bca0e2c607833905920ca21c5c22b0cba11bc330432d8ad60184262804f05061cc43ad832d0b5e17dc03084c508021d0c14b829301760cdca61848e865b0184262856b0e621d6c200929d005e19dc7a28292809f018426287310b3a16942d4804f0a1a10e2027c04f05060ca611582618cca1982027c04f00c215ac20085290506185426287310652530c130432989aa1404164d4e9053306ec2044261a7fa1b442d4859d07620edc1968f49079e098416494e90a0206ea130c5a90b4a50742a3838a809f01842b584010a521b442d4859d050608ac26287310dee0a641948339066e1bd414983cf04be09844fd86650cc20b2423683eb009d14a62ce828300c215ac253c7430bed0a0e030822b098a15ac20087310bea17b43bd93230cee1a24346802f06d20c843dc82830e02239c12e83370522043c50a852886d3129c24780a702290a0e2b5840100c217d49918677005e1a3426285ed0c2a1cc40798283138a1d6c05083210f724e5c08a94230ae6137c2bf80af06d22bfc82b441b9b5e073c5928a2486d31a9405742838ad6100403085f5264619dc017868d0d1213143bd85ed0c2a1cc4141857f07d6106c05f810f094e0a3404888590b5e2b44823807911da0da41948862883715ac20080610bea4c8c33b802f0d1217b426287310522045419b88ed127616ba141c22b050617ac29442838cee00bc05d84a70b5e0c843dc858309be1c0400a83ab08360a0a30ac061098a15ac20080b502461d743d6862b0a562b5c34683cf07a2190c3068615017e129c146861701be0ebc2c585ed0b0235ea2c5c66504561984a298c1f0b16298a355c0f32096285c3a9461795ae10541e8862b0eba08ac05786170bee17940be8d9b0672053c341c015268e40ea324c649034206448024649a276063482246178c561d7411587310bda0c842c190470a51185620080610c5614ac56b83cf0c1a048c1488115066e)) (q (ReplayFast.packedGroup 6 0x1f7c06081cd257a3424128824f0dba09ec33c821d101a046c83144bd8ec63a4225dc19325ae2782253c779094e16b401344a780c223ac2e183af12be24747a989208457548c464407d80fa08aa03fc07f045511fe2b7822a88fb159c115447b8aca08aa1d2c55d04550bce2f083a4844f15f417940d9844e0362224c5bb089111e657f8afa888f047448343dd87ba1d6a21bc40709c50eee24b8a28853f0eec14f442fa9961f2a20dc2d50e1d10260c1804e80bb017431f4401892e1dda0f5c49703d50f16314938080af015c25c42ab855601821dfc49729210ed605f89c085ff18d417f43a5882210da1c9c3ef0ef90e0631488de86eb005443640838b8a179446d84d52546195428a93450012020a1a9c22b136a4d7c4d540db8e0e036a1a4c4c10b1a12f2169ca770cfa3dea083c107162a0b4c4a742db85da0b9c16d8c52868b325c33d8c8c867f15c4115432da64623cc3a443218b22230c5b7809e863b009c2c085c700620a1426a831d0c22050c4a584a103b10c762c0803105e61c1426a822b0bc205cc48c897d1b8206fc231865506960e3418e86270db64ae43949507112620f41908eff090612ec0e5900108fe44ca190cf7f08fe39e218ec4a10a1e4eac1c942f389aa25649fd816f0c210a2e0e98aca850b074c564426183a2306a12fc1d11821095e97283f702960ebc1e689c8825f0fd42e181cf14c228f4987812f1141089e46b91390a5a498a06cd1372482149c92740d781ae26645d240d781ae0364635420d8d4232920d1c2ef0635063e50d822a8253089c106411fa69e519474684fd0df211744bf92ba80670bac019404fa76e07840e78a5480670bbc16a8d44801f100439880610ad6131430a804f02260444007939b00d6088423985e50c0e0fac01985f7056e0a5459382910e86097c3ad887f106e151c50583b70a4202ba019c061009e003c23985fd0c124e6c0358113253a13142b584010e6217d429d857f0af61d344e287011d82025a007c061009e00cc2fa811f036e1994909803300c217d4027811f0cca06b42bf81110c2a053c0c7800f11ba1c640949142831f018401985f50cca185454f814f883e47a2094d3af0396436208fc4010ad6018401985f50e9a013c08f850b024f3cd4a09411f8e6210042b58061098a013c08980330bda17d43a693230d121994057929d023e13e4190857b0eb6123c306801b0eb204a447a411f8e6210042b58061098a013c01985ed0bea1d3499186890cca19dc2ad8615023e1ddc3778583024e063c0578129029d063e03084c50ad6100401985f526461a242f6873107d6013c0898665253a4e5c75485430eb60dd432d414f815e1b6c11588f50c1a1d6c267841b12f5049e03084c50ad6100401985f526461a242f687310b060fac027874d0cca02bc088861504ba003c3068ea9074a23d208fc4010ad601840278113006617d43a693230d1a044408f825d05221e5438e82c2823f00cc0938061098a02bc2fa8615023d04a60cb818f21c9049e30a83b6823f03cc08f86a5032e445a08fc6a5243500ce130804f025200f40308401098a049c08881130c2a08ac3588033022e02bc08f801500d2053c3328f2d03460a449f38521001e0e9412b9206834708ac33283c504ba0a1c07983530d4a46ac11b9180823f100402781290066504c08bc03d022602340a58143128221fc14240338252013c13086b100c2100426281270222044c30a822b0ad60a2c2cf85ef130a4c8c3a682f3011a06c429887cd299a045c08f828500c60f3c12e87730ab203cc1c086a90346111c901908b2396431c8cf922122e200cca1e42f3880215ac030828b0bde1d34094804f04c21ac426281130c2a02bc0a98339067e4d44290428b809e04a401e80610ad617dc145815100c2013c2b585f704c204a4145832d0e8619dc3588401098a049c0888615045606c433283c506920bcc007834506390bce33282f2868b0d1416982ed077e35aa1a4c665009e044430a82f3001e03cc3b982590c810bce38c85b68517013c089929d00c213142b584010e62006c090885284c3013c094803d0222044c03085e504c20a2c79a8096851700f404681a508d21542130c061009e15ac2f285f708021314093811312fa189c2d889808253018402784c502261854115828b015e09842bc812901e61dcc84b81c7221509861798061009e098420084c5024e08ac0948665063a0f12094c28b00c2013c2b581290bca044408984c508021cc41a442f380c21314145804f0ad604a42f284010222044c39882f30693003c9708a211d521a241f542f380c2013c07984c5051602bc11585710802049c30a86a512f6111c914428b80c2013c2b581290bca098420084c5024e0444089861504561cc4047808d0cca11a41e2875b0a9e154414b861f266a056c0d582c305160c741a282d305da0bca1a2c7d50ade107c370431d861e074c5d9430f85a60bb46b2428b8d860c3c3dd828b05ae3502187c44f05ae34f2145c4471665068e6a08c150baa37fa094c1a3009e01842b5828b0bee167c29884010e9a1674094816d0356131409381130c2a08ac33283c515d21c641f98257083e23749198479249d095e12b92008253023404781bd025218320d1c665061e018426280af0c2a0ed40d1430f861e018426280af009e0444115800f0691) (q (ReplayFast.packedGroup 6 0x6dc0d880ef00d60254020803b002e097c02880ef00d6025401d8085036e06c42e2897f09aa230c439847b086503be0288037036e06c439980ef0f26005c12fc1390896097c23f910084bf071c23f9086827304e41458a5c8273074409c4017802e079412f424faa1a421a077c051006e06ac0db81b101de329c461866508f61ccc21940ef810a014401b81ab036e06c402083d52852520c7398a45118603bc23d88c324824334849846501f6296a077c0ef11850806020845b023317143ce4051836e06ac01b808f00a204640318201036219943b0911502262b32100c00f0cca50ec9cd820101b21c140d4889d08ba099c1358271192e2eac6478c8d049e104c45f427183fe1f243df8d8084d733d467786a108ca492a133d17722e6062c8b74201a87619946c28c931c264acc6784177a736036208cc119010a06c42f2808d035606dc088934928c2548c18587a90656155c298820103e1046601b80850362023c1ea85e500a206ac0db85510aaa169426e8531022604443328837023202ac1d882670e261adc08d81771cd1093e5d580ef192501461d581ab00a2093c088866503a61c6446e90d70396450a127d42f106e06dc1d581ab010a023c2f280510226044433282012a4615444c685a50c9e04640bb4201836e06ac0888113106e023c04687a90aaa0464a30817783a604b63b9825880a30eac046808f006e02140d581b7036205dc2f2942f106e071408981110cca00c4028824f0f5215541008531023251842fe819d025a084c0f98e69273a457c8f5827b20f9093ea918551131a1694234864f023207c60f98e6923c505de1d58719036e4e6c0bb8c13182e1c2423d826a82ef4e6c1d58719035606dc1c6866501b22ed461b8c4907ce1daa0b4c59707c104b60f980f31cd2476a08cc9e5071d00de04284c5036e02140d58037025a179433292d903a20462096c1b7035600dc461866525b203be23d9506806f06dc04292d901de093401b81ab036204b4461939b08ca11ec84680fb219104b63328031025a01440f28c15010711fc21940518bca020c6e04037806e0144077ca5507ce296c525838d01dd014601b803b010a06ac0db8051118617943328e7302330c7414580d588fe541a028c1b7006e0a1401d81ab0a3e4e6c23d846500a2072c89a403783a200da028ce73273611ec23290c8806f00ec0db81ab0362060c0bb866510ae12b47398095250e01449139107227243348d18037023207c4126924101aa11943b787a502d109360f28c1282ef06ac0db81b110ae12b423d847f1186329c09cc1e51829046e8e491d10316475a083ca91152e2a6442d8aa081df1dac06e403381de00cc537841b152500ce01982dd18cd03be64b803301b903061e783c30575021604283ad0ac2024604283ad0ef201840468085075a0eac0d581b703620e3406081770ec602440f489d3144e1b9496b85e30826228445392990efe1d5c397870502720cac10084d51396145a048c06101de041c88a91e905be007c0488acc820f4a5408d40ef934a11fc0e98ab0818302141d58061075a02f603181e913a629d44788a26810b06dc2539321004e01840608193075e50ec07780bd0d362c841269261010a041a126c47f08f62bf205ec0ef2642009c06083af0326129c0d581b7036202f428c824f27361994126426b88ca4912127c1b1036e1464046808f045a194c74984170bfa09c422e8af7106d0936a1d826b2876044c126811100aa09fc12788e284ff4474836917f22b6149413c8a94849f158c11b847b13ee41e413d8a94849b47448d0823722e502f699080270226129c0608193075e50ec990802700c2272c7499295036e09ac077934b011a4ca404781ab0362093431984fd08ba1b4c15e80bd01b22c7444d821b11c5093606c8f33152a276c0c58ae281df4c8401380c1075e064ca1d8061011a129c0d581b70362195c332824d01de272c1279345194d093e4e593d708e61552126c69b164208768f282198d2a460a08dc51909aa5114a144107a2f6469c11b91dc81df135428b8593060503061d89321004e0304030808d011e06ac0db81b107fa041c2f49431285e503c9cd8ad501dd041e0db81ab2642009c0308107286250bc3e3939b01df1d8c38c80ef24b649bc0c5923e820f4c84013808f00c203041fe88370236041c3d88878839b2b3488a411b93ca02f42464107a642009c04680c100c2023c25381ab036e06c40f483f507620ff4083811b039a289c13f86d911664a7c8be8d09153619dca18809125c107360fe80b315b60e3403d8b31049a3c143ed411b87fa01842f49431281e04e43a7826a81834c8401380c100c2129c0d5838d0762046c20381cd13061f941f282df10aa1084558881728624a7c41b849f017a29ca0e6c1d302370ec499080270182023404781ab15b6289c08d80d301ce27944f98219286229d42fd8a9a8237289c03086650ed243640e59144820f517404286572866036453a40c1a642009c253838d00f637940608adb0c76219459882cb049e1f6c3f582af0562034c34e80610ec60a8a060c1ab094e4c84013808d07620e3403d8407020e073408d80c0839b018458a8b0907ca170c169801882370184083821b097903061888061139a2b3c4ce8af907d2215412a8421080a2ab440a881710322b74a18931d253e) (ReplayFast.packedGroup 6 0x63c13e835f0d42162445b888b072a1eb433b899705f509f63d080b0831f02c405784c501620a84057827d06c2027c17d80b1015e0d8404f82a10d42074458d87090b1222cc45b929f0f024b5c6848b070cee063c06984812796105c791825d113a271c0818f6284fb28d40e88b02816302c44df84b9136e0a5c58c881b11d20a82058d06113ba0a5c25c89b71632206c37292ef1a222c3407e802701624af445388a910021fa413e8960852f0a5c25c89b6852f206c4e7835b052e26fc07e8b0d082241847b789dc852f02bc1fa80c30e6e0fe435c88b3253e342433b8839052e173c58682530d5e0c5c54289dc86bf1fbc162432b947e07445884205840a250c49542fb835628c2150c2fb0f420062062c41704ba0fe49e58f31018a4d049708291054235d2192c3251ba61e32192c0f301e2120417d899121bd0aee250850e846f42240c5909282170f0ca1540c792aa4222037c47b118501b686690cb03164312032c2bb01ee042c081810900ca01bc063806d019b01ec01d8e70818f199482e406f80ca0aec74280f72762042408592d9018d0196084810b01ee019403793b115a6031e3328fd680df0194081810b01ee2b4c036c6651fcd0196081829f05760054004806500da055c1d7809b0eba19949ab8efb21a901b6084810302160a7c15d80f70b8a01b40358e5d1f96319472f8a45094a12bc13f847b064101b615d829f0b8a0424081810b00de1c6403680c700ce31947f185231fd9031e33280d880df05cc80c406d853e03dc04f83210b222b5c04d841700f610ec7e5869114890196084810b053e0aec07b806500de01b403881bf075e4e5406382d91fa23f347e985251fae52d47e78237203221843478fda818f01bc00493db148a0fe40788979018e033218ec1d103e50c663c185b6860707442e842f1a7c616da175d2a328fa28ba15ed38d02ad0a7e00c82e9053d0aee15d82bd032617e4174801885c31c242c842bd85760b840db82bc85c3042c33285f520a109860f28260855f028c15740c784c60974063424d83a20932158c2b11bfd001e003815685b3042c0848fd485ab03dc16c8032859f1d9c1678ccb05c231c2167c2cf05aa318216fc37b06bd0b7616e82eb05de0b8467a42dd85ba0ba41788c5485bb284464b42d3992e1a8464742bd8bea026a15dc1e503a209841778baa8563112c6f942af894a123a142c28514b50a2e332915a84ff179477f4271808211742fe847284a32bb4266422b83a62f1a0bfcaab1259008618283fd253a09740bf949708320084148421d889648d210cc0812095068e10381e514b904f61038139027a2c4c10381df14b904f66218ab1176604f45e581a318422fcc0ff873b188a172431587ad266e2adc607881f180a229438591848347081c52e82ef15621d745a28c44827b2ecc1038a5d05de2ac409e875d04322f7c20881a3186908669d185d10d360ee48f2413d9766374c09e821d17bd081e621821917e6081c5e5822b090e3112115cc43040e2f2c1158c1505562f7c16880f303e62ac43ae91f4845708645f9839b040e2f2c1158c42840f2ac40078207182a048c5ef8c4317660b5c35182190ba21a6c8f2936f23e108665d98c431562094460a8219188a0aac3ae8bdf0852087210cc251182a08645e58c43064a2f7c07e8c0511d230d2128cc4304322f2c5d983a3045710dc61a42199562003c10c8bdf0246081c60a4219976608ac10c8c148457310c830821d86c6301210cc41d0272003c103c41d0272310c6228ab1098a30b44a688a1253220b20edc0610fc906c64718239210506ae23d84650b1d05de2f285ef0d8904f61fc94e2821b15fc03140858b8a1d7404240a18ba207449c9408587f6028203dc037075e06c404281ab075a06dc332817701be076c10e820700f6043423f8bf31aee36ac1b18f8907ea34ac4598417253e2e3c9658d9719ae13141fc896c821b1a6c8839261038e1744849950700760434739407b810a00dc3328177043a037c1d781b1036e06ac103869b075a04f403d90e52222174437285e303a2072c6ec92d52726429c6b384c5021a03a203dc085006e19940bb81db043a0e340db81ab075a06c406f83af040e04f403d82190ba21b9418c85e31bb24b543858d670db222d43ee825105de0b8c9c981231a35086604280370cca05dc0ed821d01be0ebc0d881b70356081c34d83ad038e426c8f2803b05de08ac93f945d0f06085410c422b8e16044c55e413d827a11fc88342078b8a4a8c26a820711b508760db81ab010a00dc0bb80df075e06c41d6838d0456179413885e3127a31cc10e8c8a84e32e9c10e8bba84571b6c95184f2843b4b5c37288a70efe1ca439787050e1611fc9fd8c8283b7021401b817701be0ebc1d687c903b62ee46448f5b1979076e0db81ab010a00dc1d7817704e217941158037075a06dc0d58085075e05dc138943301be199426a80b50d36076c198821c84e3037c2f286651b821a6c0ed80b524c211fc9c14177806e06dc042817710c206ac2628665273603642e38321013e0b14348882b00aa046a135c663098a027a0bbc03710c2021401b84c9011a19940d881ab075a06dc0bb826b2226044c1f6426b8cca223c347826b1bce1f8a135c2d705c6212c091888884bf0cac6a340ef9a8e01462ca832b2a46032a01bc051006e))))) (q (q (q (ReplayFast.packedGroup 6 0x58624983050756058434d4305860a15fca0d43058afe05d407740ab862e351c0ba942f0afe17941d5869f0aa216942d38223028e02ac2aa87110cb20c14a9c87f90ec20efc47383ba81570eac1828dc3100e00946f387d3015503260ba857f0bca0eac34f85510b5216942aa80ef028e1964a17833d282e174c1d5869f257203cc064837d06ee01a4118887f084e0c42064ceaf0ff20f3c3b0867501910c4619d811a860f0374008c011046a0fd45c788a1253219ec2e08027060e2bd420b8a5b19321b647c481cf058a1c1455d80af0bca0eb44dc857f02ea088c0df803d26b10c1e4de8a5a846b0fd45c788a9111619ec455401194b2178c1888ae507422ae4a9488b3253e4af469386db15c208d45538011158e296401381cf015e0ebc0a58581060e14621d0c235154e00448308ac6862308d45538011158e009c3ae831108522ae2188c235154e004456380270eba03445708a590e161b6445a931b1dd60b1406f852e846b296411a81d3158d08d611a80af039e296211aca59004e0c4416288f115ca2adc55c82fd07222b7c11a80dc8623009c1888ae114b2037c5728f5b03ce2ae2188c02707422ae455b8ae507de0eb48be88a71092228494c841509c20c4452c83c1058a15fc0ba8223037e1b6401e87050f110e8652c83a122122b921d0c02701be1fc416242eb8cca49420bfc085110505862e48d46810b0214162817f151e05841fd8a83004d05fe04282c502fe2a2452682eb14fe104c2f185bb0742228494c87570e0a111c30581cf02ea28d2223c027151229341758a7f0826178c2dd83a111424a643ab870502c2073c51a857f02ea0eb44dc882687434c3c8308a7c85d72aac7c4417f810a0b14526802702fe29fc4c481e78af617940ba83ad203254949fd417f8bc654a4459929f02c24b5c0e78a7d25ca28d20b0c0270bca0f441e98403082e105453d8a4d14fe178c38581610eba1d5c54788b3253e349c54485c50af613542d7848309862a1a0b0c02709262a2423f8a4d082e29ec06e92a911664a7c0b08d27151d0586526841714f64aa445a877f082a29fc013862b01be1b6c4388a34810b21f454081e714fa021454484d10abe05fc214816114fe105c53d8a4d1dd64c6c45a8ecb01b905fe013875d151e05fc2098a4c82c3079c53e842913f229fc0b08a34810b21f454081e714fa293464c88b3253e262401383af0b02052c0de81c1010a019c54792bd0db6208c17541e783ce2a3c4788a4c83cf079c51a8027156e29fc46c8a4c83cf0e842b4844703ce293209dc3a10275111e01386db0dca18ac54742f38afe03ba070cabb01c22a42165c48505960bca215ca6d14d63d6c53c44078222297a14bc8b50efe0a5a1c0c25d12460afa1a3c44d27fa26ba1a0c413080e289a18cc4652481068e0e981a28613074c530430787ee009c9a78319068e0c24183844706810d1e2e2850909ee141ca1c430987020fdc9d08341068e0f34184863308561d7437d43818b02519218cd34f070213f423a804b08c218a4830831889fb0d1c4b981b88703418427e847511be0e0418c44fd804e4d3c1a381b909fa080224ec5f5027d0de679c86a1255500ce1bc8032856f1994a31813f093a159a0b4c4730bfa4e6c089806b007e537c10a8097056e50bc2bf81690a6115ae5a080188acf01843af9276827f04fc92e4565a476158e92b820920ad10de21b8cce8abb47348ea818b23bd15660e781288aaf073c4c1454f8dca1db229dc4910901148e29190588a5b264415045299fd2433c4aa90c68a4748f410492588a4302bc2628a308a3711fc09e44e3a8ea138c26642518bea094228bd41d04e5144e2f9891689d3074c0f444e380c217d4a3a422b845633b21efc3c90b6907860f083de87cf0f9c71e867f1a25134e46f850f0bfa08a40099344899707840e783e48983325c0eb8bb8897b1c2494144a783a634240f4449fa9d206ea243cb2d113e10120ffc1ff19e23154234c47b280907fe21b8469280a07fc8b9878b201511a664b867f1919114e350851a84774474800823b224107b622990c4800b072c00287c103d9114e7f38209219510ee89991370412400221bc7c90cfe35fa055c3ab060a02ac1c783cf078e3c640d28ee0886753a45964421a45248843c5903888371c24496952f0e4d031e60b8c1b07ca2f642ed888c80bb059438691428053031c4aa922f233a431402e9399005110462f2943311a6032a202d04924ba1e2c92443eda09248b44aa925c87cf19f433d8d0287cb2f0c2bb8c1a84cb09942d7413f827e48b21f0c79302b208021dcc1d302510e6e2328c8e845317fc229848e81d707a4075839b19e906561148195030a400a114c22921cd0e6e33e86eb089d0c5e18b85f1072b199418b85c700a202bc24885f324c90dfe0e7820680a30c5c2bf8175075601440df437b829627521afc5930b2a0d7a18bc4970b321d7c0fbc42906f6006433291e910ea221c0fb8909062e2cea1bdc3a9075621d21afd3bb0a9d0c5e00c87690ef20bb48e142fb80c2009a010c061004227b214bc4910e5904fe0c59248825f060c09781db027d04be39b8a61030621d4097875f07ee20ec5878363124109f623d91d6831f0dfc2db40b1816202bc0c78b1103a2131451f418f8542063c13e82970cfa0fd435093dd0f5628c214bc2a10162) (ReplayFast.packedGroup 6 0x5444258800d1b3606e408a8101022e3bc20adc19d001e09a2097c66d06d1030e3d08018817b11946d7409180321714494402380ca004606e801114f10086608867b1835006601193210032008417d8fb68033024405e801902ca28f2059c651003f009c9a240198046007c00c9061039e04ba013c06b0bcd00860109321004e008c07e801f039e260c00c932105f61f9453088e91025008601083bd003d008600c802105a202ca05ec1cf003d02ce332932105f61d7c8f44091803e4c8417d83848043155c00fc01926420bec00f89b7162e008c01089dd25ae228494c8d0b1035008e00f88748043008499082fb1509008600f8019082e105458689bf06c6258200fd32105f6007c747801f2642009c0c982fb004203f420b8023132a260c99f899d13c20fd425d86e508160bf41c888a11c82203456c87b5100a04ac1298965145a2a542eb857d0122056c63a8f088047007c990819300320bec01189d103f64b2c454888b0d92257a011c01f00424c8401380fd00320bec0118acf0e762472011c01f00460bf41c885c30dca006433e839303263d6c4634023803e4c840c9866500320bec3f388ea8043007c010932105f60b7c0c986650032299c011899d129e278410d854f231e47944e5822e80474c8417d82df03260064533866504aa008c0ed87e713a1008e99082fb12be24749bb88ea8043110c00fc01f044602f4990802703e2006405982b3046a1a8401180c3004102ce990802703e20064059820d0d42008205ed32105f6009c01b80bc84474c8401389ef0cca0bca106c0192642009c05680c30c0a27fa0fbc415252e0a220edcb45003102469908027037a02440dd4165a5ae4bc418f401f83e2007c1f4834102ca076c0e988d51025076e00f801905da24840e9801e82cb0c2400fc1f12642009c56d80b3144e0fd42e181db14ea05941ac886500321a844748235049626f400f89ff01a619dc12e80c3022a173c16341db83e2170c1fa80b315b621d4a958f071166274c94f917d0e7a2a6c36d857d09aa052ca2281da83e34c8417d8a0283b74c8417d802703e213a40ed41f180460d0400c8da111424a6425f81d31a1602ca0f3c4651185045e1b9865e81570e9c14b875681170eb43b0406184c20372028c2dd02fe29a406e4037806e01440f38355022d00de0288031006e05d42f2857f0be6018403d869f04463704065803d015607da030c06100a217cc2bf803102ea06fc1d58665011608340f884c8841b15fc0dd85e501962cb42d28949160107c6028857f02ea06ec0df83ab075a01840459395057219942f985e5006200dc9a285fd0e261d8429f87a925ba2c049a0830b03e1022e2bf817500a206fc1d6806107560ae40dd85e5006e135446d901915e2189c389808b268a0834250876107be144a106c01300622914064898b08ce4dea030c0510afe05d4262806111b60a7c80c40618afe13140ba820d03761dc4030420d80a217cc2bf85e5006200dc0ba807b0156023c34f8223019607de2d28b0080c305d4332857f00a2131401b81bf03762cb41d583ad05724e5403041f181e607c4079950704b21dcc23f81f7061e38820fbc20d195d01869a287130ec225d42da800f033901460ba80510cca01842bf8493098a351c12f80ef05f21dc41ca8713272a0c12030c665062201440308031006e4a040fb8b208623014403084c725f600c401b84d50afa07dca9d84550b9612ac33289292a6e0bce2b591e880a3014424992fb0ac101460ba82f3099a15fc6a3825f05f206fc1af80510e264e549a242f382ea0bcc26642b986e23a02118c9552469079e1d6811682c348141e291fc822f1d8c030856081931dc422e82290a1d00de0b08037156e079c0644037822e00dc3b040c982c215fc01881750d361e7c74593f1019100de01b81610afe045c0ba87430e8a132415c8311067608c418b8c0f08e6032a19dc0410e710c5e26e803702c215fc1188e7d0076055c066431182c215fc0ba81bb0f3e19949f89395181e0c169a28b2c8573058408b80370afe17942e484c90e8605d426a88db1b821bb437987132a7a548c9fe802b037e122442f836d061a03ca01bc1610afe179408b8175098a00dc46d8dc1053f079c389953d2a464d1408a826d8ec2003ca72403782c2131408b843904621a6c3ae81610afe1794262843904621a6c2e481170e8a05d40079333181e4ae4a61803107d61acc3a18037165a4ff41a582c304da0a7c5238e2112b60ae4734429f965a4ff452b8ce70a5109b659693fd07da281c13683130d461b0c82582db12aa4722136c29f05b609b47108c6a853f319c21b92b3198109b616d8378806f023c01b8157044508c60b0857f006205d43cf80c91d15058608b84cd00c2058434d94c70ec5058603081750afa1d8ca6380fd075a509c0df89cb0461045e0b08117075a158408b83ad006e0eac0b080610d364a544e5857d24ca47a482887f50ad61e2c12e9251160a4d1208bc161022e0d6c030869b006207da08bc16102ea15f408b93fd0aaa09b425c829e84db05d42be8dc10b421554388806125f607dc0308f4b0a0a484a08bc57d09aa05840ba838704da1c441828dc10b26168425c835b29c607dc9eb8f4b1ca614542ae8b2d0c8a045c484429f8afa1c44013829f0b564f5c7a5811a860b05d42be869f037d)) (q (ReplayFast.packedGroup 6 0x36606c83af0ec103660468699080a2cb49a78063030e03ac1d680b5043e20fc08f8719044a0f8c06c411f8e320364085d43f157e045207ec1d31cd1031e56a85b6818311ec18c408f82b20462046c08d00420a5c9a3859f0b3a01ec047821b03e21f4c089809b0182199407e838f106e0da403680c71836381470981cb08ca047c0d28159021644c208fc1191c1a042c1d2824e818f031c031816d27d503f633280c100f600840f8809b0436023414b93470b26058c031811f0236107c90940c78e3222548f3841f24390306332807b004207c404d8113011e1f4c10d808d052e4d1c2d185a10b3e1674060815b00aa4ce408d80c701fa54e409694df1f0e14441438531130a16f49f5412d8c8a053c007896707fa096a07ec21b02b6101c20c8e35265a1a5a063c62d035210c2060c07b004207c404d8113011e1f4c10d808d052e4d1c2cf85930b3a030408d934f08ba047c1008369052a4bfc03181a5071e1dcc59c80c6818301ec01081f10136044c04787d30436023414b93470b3e164c2ce80b7269e117408f820106d20a5497f8063034a0e3c0968e68816f4944932818b2469008603d808f011a086c01080b70fa6044c9a493fd08e60c2c0b4815b0c8a0a5406080fd029f0b6c62a82d118cd03f6a318a6323c5030614a8a47192e31c4630905d059a3bd205bc07b0cca0cf4010821b011e02343e9811304e24d1c239952302d218242fe815b052a0bc419e830f04ae1bf2010c21b011a008408980030182092c18b80b7016a088c33280fd140e1a6467d85a5072502de01080b70cca475a05bc02100f6221420f8665011e086c060823d0226008405b8055269e0a5436f8192816f19940a780c1011e086c11e8113011a000c010807b212602dc0c9800f03d20674121839105fe0e520cecc8d191e2eac33d85bf090a17840f5813e816f0b8c05b8c8c832733bc18c8cf0829f023c10d80c1047a00840c98665029d064e03d8884829f107c70283191c25030603d821b00421e4c44280c10cca046c20f81132126023c3e9806d0a56003c0e3814f220e497c0d292ff2a0e02241f2925c818301ec10d80210f2622140c980b50cca03f408d80c113e9064e10d879300421994913821b0f26199408d841f0042044c849808f0fa6064c0ce81c71dfa30420cec44b092a324409f90730485042e0858e0c83270084332925f04361e4c08d841f0226424c04787d300da071c0a7d241220e12dc0d295071825042e225844e804300840c9807b03aa042c04d8665029e0672085c21b03aa1e4c010818b03260b4c20f8665033a02d411180fd245e1afc09f80c181821a6207ec08f0fa601ec04680f3275203f4329810a833b0674232847f192238241cb80371b71075604780210326086c03d8317047a08d413e837b00c6075423d839f1b090dee125807b023e0b4e332811a84fb089433280f323c609f448d423580f6107c0ea82d3016a089411182d708f6356c6b682351aa90b4e0c5847b1c02384c6fb82e3090a33c42c3800f03d107560ea839b192508f61b184d5034a04620eac113016a0894111866501e6075402a948b0d0a298c93841d581e6062c531922e8043064c10d808f011a044c001866523a2107c010815b00aa08f40ea82d3016a08949ef8a6324950b4e10d815b26720b4c92541eb849619dc67d84a7099e4a4a0eac08d011e064c08980030cca086c8e8802102b6015411e841f00f6075406081ea847b08f412191a10c621102060c00f0226023c3e9807b011a026c97383f9119a03041e6848d108107ae23f8c9083ab056c9e48699048614ac6468c9126720b4c22592208043064c10d866523a2107c089808f0fa601ec1c2806d027e0dec01081d5010e090c1c3809b18a9075603d856d29be17f42ff863503d6487c847924d04f213940ea4021883e01ec007948b03d200840e59137034a0e7679b908e86f7086c089866523a2107c1c2808f062e0dec14a8391293e0e560488e3f0727136429843918496052c28181d90b4a14c21bdc07b070e15b41bd94de870f04fc043824318aa088c34242438486099a1c2c4450f264d3c18b8295010e0e141219172870b318462c8c5b18aa1214111858718c50066290801882d305a400c437d8a2600621bbc41100310dcea3a801886e3127400c436987c2006217cc2f9003105de0bb8018821b043400c40ef81de00621b1d0190031032e06580188233046400c4201840200621b0d473003109fe13f801884d709ac00c435f86c20062091c12300310d6e1ea801886b3244c00c417982f20062074c0e900310896112801886ab0e7400c40df81be00621a0cd4700310cf63318018867716d400c431f91b6006218bd4fb00310c4632f8018861f189c00c430993520062182d2a300310bee315801885e7411c00c42df95ae0062163cdc700310ae63d680188567124c00c429f87ae006205ac0b500310a5e2f2801884c317b400c425f8af6006212ac5810031094e2bf80188497171400c42238eba006210dc4c5003108362fb8018840717cc00c41fb8be200620f8c5ef0031076e2e38018833b11fc6ff419380f6064c332920483270064262807b011e062c3e9811303261994900419380321e4c02a9429269e080c86082952106069480c912d039614945e64165837a01ec0dd411780321314596848709e2) (q (ReplayFast.packedGroup 6 0x4fea0eac21b04aa01ca05ec0bd03c1065e01783d125ca119c3424125824a1d6209ac5d92971045e0e781f3027a04d488740cb840e075c706406983aa4812013c25103e219dc3328069019613240ad8073005e04bc9a2846f06fa01d401384d5014e06fc1d7826c81b347248eb89552049032e26480af00d2199412881f10cee056c0978117005e0df42378545268a151c4ac8f35053101a633282510992056c046811108e602bc30180cb007a147404b80691ed23bcc1b180d9044607a206cc0af02b61a6406c93df03d2418438c84910715032e1288665099225440ad847302360444036808d015e044c0f58389007e032c1338199032e424c9209227240e09d435d935b234507ae33281eb0332061489c41eb8cca032a0f4cdaf03c211f418c41b19c4210f44ad901083270a5c1258092809f013c3c6416984124112070d2430842255481f406182121a8403040d58076118c12981db002e13544bf8363062200c40ce402181e203cc57a8011241a434c1cb80e114a5005e129803b032601ec00b81a5052e00842318665019a08dc0e380cb82d2441a00bc017006e0a5c129833d0076118c2aa8efb01960084264898d036219940c981d501aa019408d40d581aa51a457a92790e4a497a06ac0dd096605fc73e813f0cfa3c5c57980d514c90756903818b2401005e332829704a6008401b803b08c6005c07481b1034a019c8838de707e506c64b480ca8213093414240178076118c0c98253052e008403080e924be005c08d8a07095e424c08486a10509067614b890b0a9205620c9c2530082117c56a83c5006e00ec2318783087e16da0c7d24b0d7e492200bc139002e03a42259226830f186406e416da1e6071c83b416182b2132201dc03b02c205b403d825300ce4bb40358037122201b489b92410396146a01dc07b030e00ec01e818f0cca420a0c7c25300f6061c01e81bd007600dc01f816102da0a5c010818f28661534a21819d03aa3ccc0d88193038e139c84941d5a22643c41a8823914da07445d4419da0da071c876418f8cca063a0c9c13d03a229c20c7c03d00760e720c3c29704a6008404a416d852e094c010824b09aa25f44bf809482c30a5c129802102c225f4a4141618f8e0f1414b8253004205bc8b9816d088a0a5c129802102de01ec0b0416d878a0a5c129802102de010401b816d1ce6025448590cb00d244dc0e591a104720d3c5d4416f808201ac04a416d8016004c04a4169a206062c8824167959207a455a88e9150105960c5926482c733ac4d8415983b6071496f415584a61d0c34c899f02530a5c094414189aa0d82096c42b1495024626a82970122234ca03842a8253092c21a411f8a9a16da074c47f0271036600790b10481029e1298173272a0592022c04504a601cc14b8021006e4d14303815b01b205bc2a380e91456092c159811f014e045414082af038a0df2053c61302ce029c1be411f8616039c309886906f901161298073052e008402240e982de01cc23b8075011a03a4022d3fd268a17f40ad82150422011408a85cf07022302074c5dd052e51849fe93450bfa056c22c8a2b01d20ec42db40e987da0cf405a868507ce38844ad864c81b3047c039808d02ca06fc04793450caa0364021884f076203a4460411f82e605940479394819302341f681a700e6502c1d792db0666051c0a0833900620efc07582950c424a442f4810f07b611b43338ebd0ec247a41a382a3174a0324638410b811e02340398165037e09cc08583af06720efc3b0843082174e549a3408f811a01cc0b281bf021650cc0a58119268e11bc50c946d04e617aca7285fd0a7e003c1f683b1011e02d208cc31f130e0c3a085c77111be24543c1831e81b30d940ab82970506154a064c3ed0d7e096205dc405140e1afc03cd24b0f16412a039c08d165a01cc00780790556241415c80df021654440b2407980e60234596800f00f2121c202800b1292011c025815b09e218bc2a0811503824d6c34b866f01760ec41b582c102cd02ee1d586bd11f901e60468b2d00e6003c33b807902ca070405d8f2d08720efa05dcb2d269e0ec401b836f00c607fa03cc4970e621dc49f8891f009613fc1b983c903e203242d780a701460452039c08d165a4d3c03c81b9037e1dc446f93f12a224aec2fe840501761a144a2818f00e502ee04681bf0372047414a8621076a1e14973806300e607a475c834480f30234596934f01b210bc03c81f1023202ec24384051292115c023945f04d24d6c349811512ce19bc1e182c1118102ee217824b02aa4d3c33b829510ba02ec3198229023e059427f850f07ba0f24321411f8cee0a540d387851c3e0ec208cc08d00f207c459680d9085e092c0aa934f075a02d4091842501e6190c1ed89c507ba143c26a816510c223f46eb8487113e023e503808f0cf603cc23d8cb71236478c4ad9180811f211c23d884524f501e606c8079011a2cb421783170b3a092c24384050292011ca8b820b29e501e60468b2d01b210bc18b859d269e19dc14a8621021e217402380bb0c664bfc08c808f265a069c03c9455086103660468b2d269e1a642028685135a023434c84050d0a0e34596934f01b200dc094811f075e02d40c383e7043e104c68588b3116a4a7c40492d71a1a33a4340870b05fa0d7208fc08d0d321014075c3b901d5) (ReplayFast.packedGroup 6 0x11410d849703f6032c039869901860fe407340598cca4bfc02280050436016408580e1019e07ec03980cb018613c4318869905220f3c21680e6821717f430080f5852e1c52067d2ff0bfe180402280050436038406780b589e2116c064800d016a018a067c0cf085a18042fe8665041a03d407ec2530e2903d606180e7843625ec10e837e81c317f400f40cf8bfe17f410d83d107a6033c1399345244a5072067c059043600141e789630d320f4c33292ff0bfe011406581a90f0614dc129854307d60db403180c302a2062202cc5ff0bfa125c02c40cb816e03269af879301760d4a05fc491018502d629b84de8167010497f845c815b056c99c408ba7fa0e0203ec005016501d6812878b23a1011603a8665008a007c03e8005043601cc0ea825308b2116c30085ff001a137c0314075808a199405a821b089e007c0458251032202bc0ea80c8803f001400f4045808a07ec2fe821b02b602b41288609065a001405a826100ea199422780bf015e0326129821d09e902fe12880b50436113c06580a7089648da056c04504aa01f2052c00504be17ac047c2510931022e332821b00e601f2022c66501160a74022807c808f0a5c12584d5122d011610d815b0bfa02d40028073011a17ac2368115008a230407a845d014a036496080fd008d022e33280b500fa0bdc10d8607000a023408a893b00e617ac2368003008a0a5c2fe80e70f9a0a642a3837d0566116402e407d8322030a031c26103f6018a03ac6070bfa116422e84f700c7002c0048031091e5032023c0b50436113c60d8e051a8a33d41658c96800b0014130804702260a5c031952103e20e0a031c00503e209840314005800a19940fd820300c7011c089805da0a208c493240058436001415780a30c0e0174128806308e219a4434846f058e0054004831f0186044c0a8847880c7001402e82510226011c332849880bb044c0238329055e181c2ff821b298a044c09780a3008e043c43493fd08de01d416187a905324c0c1f680d900c601f40578037011e017203ec1130115018e089804701b24ff40df8eb90186067c35f80b50981015e0708421031605a2002c665000a094403e85a90b4e015c1798062814f086c4bd88d10cf61d0202bc057000a0944031c113008e126202bc00504a2015c061807d0b52169c089847108de4d1c304801509be13ec23c400580ae030c002807d008e044c1f680d9165a018ca74946d1432022e32486bf016a24d2031c04702262cb410d828309aa151c730829880bb0324053804480af001403e80470226086c02b820d05062cb49fe805d00c602b426f94e904e60a6408581bf0a0225d419d808a815b011c0898b2d27fa086c2a38037053206fc06483b080c7011c0898b2d27fa086c141806309aa151c14c81bf0192533a031c04702262cb410d934729d2042ca9994e480bb180426b84db0591015e023811304a2015c30482c70931015e129825504a2011c08984df002a4d1c24c400580fa011c089810f043603dc013815b041a199402b841d01360d5405a93df015a1a641fc806303060d0416381af0612159448d81f300ba07b421d86a30009018e10d8699017e044c06180270d320fe421684150b52169c03182b309f605f423c40639646009c9cb8062815b01f410d8027041a199402b815b06aa4f7c04d85a9001e0bec27c87b90c5a508c14f83af022e030a02bc057001e086c013867700fa133c05680cf021a0c5c0618daf0e8225ec0f084850b7e04d2086c21b02b611bc0078b23051a0a3c0138677099e137c090819b0226011c00780ad281e04343568522821b003c10d80c31b5e1d041bf897b11a2078418085bb026e31a45f540cf80ae02fc10d8027041a01f42d485a70226094c159853d0186018ea43847880af044c10d94e5004e083403e85a90b4e015c159831709f61364061817b08f1015e03e85a70cee086c013820d0d32056ca7293450226011c2d484cf021e02b4067834100ae043403182b0821b085c08683ab062a0ffc20082330cd619bc16194d080c7009c33b8063089637dc091c46505d5018e09e8df50b8231a202bc047043647240318057034637fc2e0812280c7113c11582e71bee37cc232921e80af156c056849b0b7220d442484ed0db6015c03181231c020f046c041238226011c08780ad090a07b490f84b50f79033e2ad8047015a086c06185831b5e0dfc4bd88d10a7a16e42258e37090a20d40da88490db613bc02b81330d6a0614173912480fb245c03e820d07a2011c089810f0436033c00782df29ca199419180d9165a4ff4a30830b1b2a38740a78c70819f071410d8197019e1d840238113024602d40798665005e036435f8fa8832f00bc089821b017e010c14c81b90ec215640578197075a234c55f407d922e09443328fb2808f086c42e94cb269e011c25885ff04960abc03e826109ee245c1e483db03d21a1a0c8c0b511a101f60898047043652ec0f58487299621742fe85ff055e075c0ea80c3269e043c03e903d208639e473d819903223fd4800850f023a0a5c0f8817d02f602f4214837480fb0684040807d219a45dc92086470f8a22042d992ff24bd07ae42e85ff055e17f4258934f29964d1448a8297056613541be83c907b607a614994e483af092c7ac8f57204a475c3c591d1268a245403a8297283a)))) (q (q (ReplayFast.packedGroup 6 0x2b9a05fc8f114b502f60ef87f681771b9409d40b991860cf404f40b785b2029a05ac25f032502ce16a845105b902263328088814f0a5405340ab8e3202aa056c07f208502ae384800f801e498a020c0050382010473840a78dbe05fa052c3a3072e2ad204ed3410579025e2328108805f3314017408984be021c0a0808909aa092c14b891709460dd412f830f165a00149a289cb0572013a044c30f0de2135412f824b028a052c492814d052e00140498665165a01f448b80879cf23e7c4aa8f7e80fb1224245802b08da009203ac24b028a0762039c93f0f45018ea0883b280bf0014078405b8b06016602d825504be017c02c405b80c6001412a825f0ab60b1402d80b1146628ec1d193191261016e12a8005009e01f4031800504be01cc04382fb0a16088c02d8255000a0264332905b093211dc23c4073800a01d4031807d0cca097c00282c50bb6095404c80ab074e104c2068a5301120614039850b209a40bc37283a914a1022616285db0156104c2068a53026241845284087858a176c5328a79082602aa03ec00500f3020403ac1cf149501ce12a80050132097c7fa93f91ff1018e002806304be09da031c00504aa097c38487fa80bf077c058405b84aa097c02c80b10a12001404c82610062007c25486650386398c76a817a80b30954013c005009d006e14a808702fd000601380050cca101400d84c9000200bc88684ad038e4262017c03103f60984a5f804b0a1212843fe89170c0200bc090825309bd011e51d82b9149101161838a64805f012ca434027803a111433283ed04a249da00ec01f008e01149fe80590cca46a400e823f23c1007601393fd2352076c000800524ba12840179275003a53a41908527227d0076000851f052e16bc2a3913f06ae00743eb87a713361c7c88693f124e50166332922c80ab097c79a401f800a1322005c915052e007c1ad800b00124d1443485fd08b214341ac40479f4e3e1431481f4808b40dc82486290c9601140b5845c808b18a473f80012a424d24004845f094209fa01ac54b005e1954139801f268a00241ad402f83b6128428b40278002004a00fc4d30ee1004e0fd8261094200bc48b8535268e11bc00a93f6801f413c3c5924e801b01e492f400780ea475a002c007008a001410d800d001e118ca21801f0bd6518c01d815b04be02fc503400f801a011410d800f2852010402a845d00264bfc0654013800e003410d800f285207540618055008a094438d800f043602cc006400f801a011410d801304a2009c04680c30cca003c09f40138cca004c928800703aa030c15980bd06aa166c93e40138026003410d80ad056d004e0068111006a228c0094035800e138400280f7213e47a486c9235013a09e424a80350c36208405c4013808a199405a400d8cca001408a8047001a004c5964047800e001410d801f0bd6184c303893b008d004e00680a5000d00360098045001a17f4314862f003e016412880ca801b004c0028115000e011410d88df08ba002c004800d127621a4193860700b6094433280ca80b7524c95c8059817601d4503400d800a086c22e80090006003446f8007008e2454017866504360a6400381d502f500be125826109ee245a009c005022a001c10d807d0ce219940ea80c300264d3c97f88df0112117414a80090006011c07982250202366c0ca82510a0e138c075401380fa19940478b2c800f1994022802f000e004c128807d0195004e00393fd08c600bc10d801308b2001402c91e120f2472400f80d9231e475c24a865102224e6c01d90b723c6088406182ad067e354a02cc00708c600bc10d801308b20114002807d0196281c0f882030062007c2f5860707d600f401d80c31de6016435f8199221901660cc910e807b0fb435f922f12aa412a003c02f0436004c22c8045000e04fc03980c3016e003e02c803d014e003c265403d800a086c0bc80f2800f00bc10d801308b2011412880cb000e126200dd049245a082492440078222025c128826103f6086c0098459005e001407b82b71f66427c91a925121b209e424a8035013a017c05c8791007a245c675936500c6006c05493f5228a072c4998bc700b60a542e78007222900f60028251213e03dc08890d9013a02e43c88797008a086c01e91450396038c16b8bae812f09448f4402f8436009c01791e8807b06b429c8124805f086c0ad801f0436004c22c8677005e02240ad8027000a03dc93e909f246a1264928811102ca18f486c81fb04c2027425b82a700be03943cd882908d6147c01e86970c1e19b448b93970e2a284a01ec0050436009c84f826103f6004c33b802f001e1a4c0e3866d222a245c0d9803d290d022610d945f001e0222009c045000a086c97f80970cca004c06480cb816a49da064c6310c5a0bec4d186988027011497f80970cca02d400985fd043649f4941927709e2007c91a849924a204440b280e721b202bc25b8253035a51e48a240b5a4fa1afc8f44097a5fe17f4022821b04a2009c00f80c90cca016602c8a0680274bfc2ff85fd0c020114002821b0cca004c1288027140e007c05a805986e2046c35f818f031648ba009c0e125fe17fc2fe8601008a001410d80b501ea17f430087150c0217f433280590196083407e83c90bfe001410d8537122e018c49d848f022a004c04b40cba5fe) (q (ReplayFast.packedGroup 6 0x2e005846300764e6a005c00b000a000c26480d51186199403a400b84a2002c9cd8003000a230c04b82ea8017094c07740038016094404d800b03f60ebc002825500060bec15c82df2986303c31683d100561b4401184c880070014001809f0016094412a8021075e0eb403d800f0cca03c44d7869b002e13cc154400f8cca33e4117822d0bfa303c00482fb08be003a010c41705be0082011c2610946245a010c00b04a24bec0058251082e27e46e9801f000a199401081b70135008600582550d36000c00d82c70cd2514c2fe8211014223840ee927e80371a6c0ed80110b4a210c00784ad09e200040509183213609ec04281052099003e34d80a1001d0046130869b014200c40ed800f09423eb42d7400fa49a48c4104904c8017000c005808d00f6026c2c8801101ba006c010828907f2021457a80f3001e0b4452781ab152d0086001800b011a004403d809b04ee1c6400d80dd0b22088c57a80f324d2486407890dd017e036c97487250f5d006e005808d002201eca3480851e46000c04d85910446023406e943b002e0b8c10f8aa9156619f42294017949629e44788a6a8023000c005808d00f64e6c0088417084e0f1c7688665002e520c96c810300d9005ea41811a8023000c005808d00f6026c2c880f3063a03c4007847b0206433a007c47b23b5002e007800b067a008c00d8665000600847a78011043609ac256802500a62864a36801708d204b2012c00b0006004413580230cca02aa008c0050cca008400180230036003c7a7871900160cf400880651c4207748f340118e3209dc0d880108043002c0118020801f0ebc02b400b8cca002c002802300061c64007400b8046000c38c85a30b42006c332800503e2002c50c946d0956033c06588952515008e1d6809b03e2006c1d681c120c2012c0df811d02ae13fc0b8802505120f2c002816080431994001800528a602ac05c400f800e003c032827680371994596800328a6006c1d6942708ee07da00dc665165a000c50c80030e32199400280f3003603640328af520aa49a44aa9238803703cc0ee889504ee030c17791e2802f0c7431140038cca037c00180170076118c12982970496019c26a829b06c606944bb4017802e000e001800500420ebc00d8f4f075a037c129812d004613541bb8b2e80471a6c9c9918323ca0914826400381be00841d7801b075a019400191e5204a1a6c9eb89cb01fe0c441a590b680071b6c00189a100420eb41d7801b01be008c2128423060600c41298297060a050c28781a70ce61b52011c2b30605006e01e80230042037c1298b2d075a0ebc08c801a807b094c002802300420eb401e82f901be2cb41d7811910160274154403d8042094c59683ad075e008c08c800501be0282011c021075a094c59683af01be069c2a681410036019434d91e523ce1c7c8eb401b8d3600145969433272604b459591e4800700841d6803104a60a5c0ed821b004606ec0b98003165a021c06c854728c201942d780dd094600f4503400381be00841d780310046094c0dd80290d3605cc0ed829704360eb42ba84f10f8e128400189170a8e001c03280b700364e4c3c5904c8053094c14b814108aa0322011c02104a60a5c10d83ad075e00c406f81a7004613549fd814906ee1e0c9ec830f057612b459f898b0259008e0108253052e086c1d683af0062037c405802301b201949c99261209a2554918402383b6012c2508b00804300c41298297038206fc0b9802100ce0fdc3e6801f03b605641a0854700462cb41e683d88043008412981bf0382037c34d811d02ae012c08f8b2c8043008412981bf02e6070408e80050062037c14b81830052052406440298d36055c025804300924d0459693fd28c2501c279926100524132011c253038206fc0b987cd028e0fdc0ba8031004601140ce80c68047071414b8b2d0a8e153410185b7065e0992010c2b304a606fc0b9872b02ea07040228b2d0a9a16dc0188297049607142a38023000a05540b185af12764d5c05480df0296272c1198f091d72035c010402384a606fc0228b2d000a15340ba80df264a4d8475c8022808b094c0df81750382001401880df052e11d402585b71216152403981c50496052c094850f02c624ec05190d527a203ec048804480e7012c3c1846080af3c8c00280cf000a03c483080f300ce015c03291db217611fc0394057a5ca0f341d7800507ee019c06883d900ad03461d7800501ba4b9420183cd01e2026c111906101e60fdc03380d11df61b3c1a1812b03fa038486190db0e4a433a070c09b0446036c3aa88b3020e170c29981c9010903461d7809b044603cc033926924321c9493d874f2511015e06783af01360b840338017075e03cc06881bf02e64d2402b40d181e60ebc906872324bd033e18e8af481871c2448d4067819e019c12a814b018601ec02040cf80ce007c2558f2c8187052c12a81c1075e1d8406140c9833a089a061c66504aa00140a5824b0682034404f80c3075e01ec24f80748187092c12a80050682034404f866525764e6c04d807480cf052c12a824b06c2167410685190dee019c3b04075800a030408440678186052c12a807b037a019c03a814120c20602061c255029605040dd8665086502fe1118aeb07ea170c05f8aa9075e0fdc83092e515760f3422481e31a92) (ReplayFast.packedGroup 6 0x170c51f8d0b11664a7c98790611471005e24880050006199404c80792085002e00280150446000c05a84d50f320222004c0b501110006002800900022ad40028a9301ba295495488b9253622dc3f688b50efe178c56482f5081e2a040ae800b14750006002800315ea03cc0008665001b0014078925f0a76434a000c005000603cc57a800d000a09442508001247611c49f793710ac50036006803103b609440008fbf0a79002600280170012000c55a8a5500c2178c43788b500271dfc005c015000a076c012820d00061d8438592dd0db624f4393838d0046002a004c00504ba0374027800928d2105c0068dd306be0fe4062930125f2228c045831100320ad433b829300261f1c1288b2c8033001453281cf1491005e00280dd0032013c004817f002e21bc45b888b0d8219dc33e81cf008d005e00280dd1462296c52988e90922177c20683990e16299400b8c2a8033001406e80031592295468588b7111622d43bf86a115022ad40b383f10e161b1c360867704de275c5518067077e03a4722400d800a09dc006400b804a002a00ac0050032007406e80150006002400d401d852e00540ef801080370a5c00a80110e1215a413081768033001414b80150fc2004200bc6db05f500560028027052e009446180610e1211ec0bb400b801606fa006c00d000a004400a81df02bd005600287e0801b000c0be87190022124489e825100190006002800100160262009c07b0131000600080130bfa005442e8665004a00bc0e640158002009400a82a10026001433284990ca2002493e4015801a199400b4013800200940068665002612641a5801508f211bc02a9344802f06348284015a0a2436407f81cb0031004e0008665004a00bc23c80af095a0732000c66524ca1994000801320a21e2c92840139f660174018803480030054332805d000a0034941852700260a5c2aa93fb0f8e13c42ba800127fa41448c3909f2362187413d802c802b199424892648027230c008c0030161003633291448013002435080bc80131a8419540078cca005403f8009003a00440068b2d095612b400380130942001473d8e79208609fc03740158012005400e8011001a2cb425584ad000e004c25080050062005c51f801b004209fc3c78f908043001406088c2803739e481e827f03cd005e002800d0811001e5968005002e001a009c95316590036332801d0022002459684ab095a001400a800d2626006c1508013000d003600e80110012005400d852d01e6003200dc01d002202042489042802300740048665011e199402c801d002a076c25582510f8e0044022804b076e1a2c196401180b21f1c1288015005e12ac15c80112806026c03187d0802312ac15c8015005e012400e80590f8e0944002866500120d9c00d8011064a14e423c401d802a001404c4015802a010c0048015000a00943328b2d007e01ec0148e70802b19940128009002a00742568b2c803b005400280250052033200ac009002a00a403d8025008201a4121803c802f02cc52180dc802b009459684ab000a000c003829500a1004e17782e302fd00269fe8665002a005c75c8013002a005c332801d000a00249a0946100064ff4185834d0056120200ec0130006005400b866527fa001400e802100720d3424080f30057033c10c4021a7fa534c4bc80f0803b0054002820f04260cd42fe85ff06964ff43328015002e0d34009800300764e9c06788770901004e0028012802f01ac01f80568027199400a801327fa0cc475c4013802a0cc43328013002e012450c801c802f00541988665004e009401b83b10042502a00ac005002a199400b8463006600aa01dc417007500ae9fe825110210056332801727fa118c0028033280a00ac00a841700760d2c03880ed04c64d0a01dd3fd142a0b0c15f92ff03f1005600193fd08c600cc0788014806700ec04c402b800a004c3328017052e4ff40ed8825280e5014018801d005600cc2a381590b5e1294456804e805700c49fe81db0caa54f4a0e8489094600ac31c943506da0c32019c005052e4fec074401d800a00cc06c4017a7fa4e6c13994e9003a0124002801711850126012805a803b000c02d800301624e6c9fe84912809004e9d580050025005629d8a56802712ac00a801300924ff475c81db10ba00743e3804d0fe622f44588059060a014ca748321069a061c503847d0376120200ec01310ba12840248445003a4ff410288251c420a544e1827900ca286416182971dfe4d0422f40659c420b3c06e831314f5004e9fe80490bfa18dc1a588251c4207bc161801300664024001853a802b00542ff93a6802b5184004801528da0a5c9fe8049040a117c03e8b3d1dfd00ce16a803280af001404a404b8ec226b2024c00502dd011602282490516091c8124045a2ce40bc12291ba80873d3c03387c6807b007c012866501aa4e6c08d84ad005205b406a8005000601ba014c1a500150096332800504a2000c12988c30212048c00188c304e612f2010c00302120084129847104a2048c46140218006008446194e900e9008601180030062035401b8021015a029409c9207034e0ec48838025165a489c98f84eb280a0cdc93040258f8e13c42ba80a68047000c018847b01d2230c010c02902920a5c0644017a80a08ec29381b0801f000c46192f30211))) (q (ReplayFast.packedGroup 4 0x7c01b8c1317fa4ba42ef92f5116a004c0074003804e0006011802100062c4415080070d42094401c8b030036000418d8b1b08060b7a003c6650042008c0018007015e076c0088009002a04f409380828013008c010800300122c441508007015e0044012847f027a002c58d86a100020ad45818677262603cc0064025a086433401490928013008c01080030542034c0038b1100be00b458d86a100560ad43538b02800f001c0118021000602bc0088665095a3e7c004851a800f008c00180af03b6004401884a5004a136c0038034801f0084019801b178500069ee8000800b0014007403b800a018201cc005064900d600282a480670b940004015800a0054049402f800a230a016c015067900ae3c38000805303e40004025802a16ba011c1df000100860e88000803b0794000401b85d2000200cc1030003000400f4009800a0022000c0050002107408480050002037400c837905da292a00cc1d30001005e45b8781069100060028001002e006416280dd159206ac52a4019800a000400b8037009d005e00a8005002e0b14008856900320cf4830801b000a037420981ab0836251c575401b800a0b1453280bb14a100660248017802e0944002825f000610a40a980770cca445200bc01503b6083400280dd0006088c00b8a491462) (q (ReplayFast.packedGroup 1 0x8400180050e161c240178037003a2ff2002c02300420004003802f003a2c2c60d8c130076001423292e90032005a003c01d004600840008b0b1836) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35618 : (runProg 6 (evenMask 217) (s35618,get4 s35618 0) p35618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h60 h63 h64 h78 h79 h80 h84 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R Z6773 u52 52),(R u1 Z3 1)⟩,⟨Z896,(R Z4584 u100 100),(R Z7691 u52 52),Z896⟩,⟨(R u93 Z1535 93),(R Z5249 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z5726 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z161,Z3818,(R Z6980 u88 88),Z161⟩,⟨Z1119,Z4802,(R (R Z7841 u52 52) u64 64),Z1119⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5353 u84 84) u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2751,Z6014,Z2751,Z2751⟩⟩,⟨⟨Z359,(R Z4083 u100 100),Z7250,Z359⟩,⟨(R u29 Z1267 29),(R (R Z4921 u79 79) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2172,(R Z5471 u100 100),Z2172,Z2172⟩,⟨(R Z2996 u124 124),(R Z6270 u52 52),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4316,(R Z7553 u52 52),(R Z564 u79 79)⟩,⟨Z1407,(R Z5025 u120 120),Z1407,Z1407⟩,⟨Z2281,(R Z5600 u103 103),Z2281,Z2281⟩,⟨Z3335,(R Z6548 u52 52),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z6820 u88 88),(R u65 Z31 65)⟩,⟨Z945,(R Z4679 u120 120),Z7737,Z945⟩,⟨(R Z1628 u64 64),(R (R (R Z5269 u79 79) u100 100) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2531 49),(R Z5759 u100 100),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,Z7028,(R u65 Z226 65)⟩,⟨Z1153,Z4824,Z1153,Z1153⟩,⟨(R u104 Z1951 104),(R (R Z5386 u84 84) u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z2795 63),(R Z6080 u52 52),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4206 u79 79),(R Z7326 u52 52),(R u65 Z441 65)⟩,⟨Z1332,(R Z4941 u84 84),Z1332,Z1332⟩,⟨Z2191,Z5497,Z2191,Z2191⟩,⟨(R u60 Z3056 60),Z6386,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4374,(R Z7599 u52 52),(R u16 Z583 16)⟩,⟨(R u60 Z1429 60),(R Z5052 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2320 109),(R (R Z5628 u103 103) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,(R Z6632 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R Z6855 u64 64),(R u65 Z65 65)⟩,⟨Z997,Z4744,(R Z7776 u52 52),Z997⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5293 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z5803 u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z286,(R Z3982 u79 79),(R Z7122 u52 52),Z286⟩,⟨(R Z1196 u88 88),Z4844,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2002 u40 40),Z5420,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R (R Z2861 u40 40) u52 52) u64 64),Z6142,(R (R (R Z2861 u40 40) u52 52) u64 64),(R (R (R Z2861 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z488,(R Z4227 u79 79),(R Z7384 u52 52),Z488⟩,⟨Z1354,Z4970,Z1354,Z1354⟩,⟨Z2224,Z5535,Z2224,Z2224⟩,⟨(R Z3183 u61 61),Z6436,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z617 u80 80),Z4462,(R Z7641 u88 88),(R Z617 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5210 u79 79),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5666 u100 100),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3469,Z6702,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,Z6912,(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R Z4779 u79 79),(R Z7820 u52 52),(R u93 Z1077 93)⟩,⟨Z1763,(R (R Z5323 u84 84) u120 120),Z1763,Z1763⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z5962,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z320,Z4032,Z7177,Z320⟩,⟨Z1213,Z4869,Z1213,Z1213⟩,⟨Z2136,Z5447,Z2136,Z2136⟩,⟨(R u60 Z2950 60),Z6198,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z522,(R Z4258 u84 84),(R Z7509 u88 88),Z522⟩,⟨Z1385,(R Z4998 u120 120),Z1385,Z1385⟩,⟨Z2246,(R Z5564 u103 103),Z2246,Z2246⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6482 u88 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4524 u103 103),(R (R Z7673 u52 52) u88 88),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1500,(R Z5229 u79 79),Z1500,Z1500⟩,⟨(R u45 Z2397 45),Z5700,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3525,(R Z6736 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z6799,(R u65 Z19 65)⟩,⟨Z907,(R Z4607 u120 120),Z7714,Z907⟩,⟨(R u29 Z1564 29),(R Z5253 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z5732,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z166,Z3827,(R Z6995 u52 52),Z166⟩,⟨Z1131,Z4806,Z7849,Z1131⟩,⟨(R u109 Z1905 109),(R (R Z5359 u84 84) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6038,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z367 16),Z4104,Z7273,(R u16 Z367 16)⟩,⟨(R u93 Z1287 93),(R Z4925 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,Z5476,Z2177,Z2177⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6286,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z568,Z4333,(R Z7560 u64 64),Z568⟩,⟨Z1411,(R Z5031 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2299 45),(R Z5604 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R Z6566 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z6827 u88 88),(R u1 Z36 1)⟩,⟨Z980,(R Z4696 u120 120),Z7750,Z980⟩,⟨(R Z1654 u88 88),(R (R (R Z5273 u79 79) u100 100) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2551 113),(R Z5769 u100 100),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3877,Z7082,(R u65 Z239 65)⟩,⟨Z1161,(R Z4830 u103 103),Z1161,Z1161⟩,⟨(R u104 Z1961 104),(R (R (R Z5393 u84 84) u103 103) u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u63 Z2802 63),Z6102,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z455,(R Z4211 u79 79),(R Z7339 u88 88),Z455⟩,⟨Z1337,(R (R Z4948 u84 84) u120 120),Z1337,Z1337⟩,⟨Z2204,(R Z5511 u100 100),Z2204,Z2204⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z6404 u88 88),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z595,Z4404,(R Z7618 u52 52),Z595⟩,⟨Z1440,(R (R Z5196 u79 79) u84 84),Z1440,Z1440⟩,⟨(R u109 Z2324 109),(R Z5634 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R Z6658 u52 52),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R Z6869 u52 52),(R u65 Z69 65)⟩,⟨Z1006,Z4749,(R Z7782 u52 52),Z1006⟩,⟨Z1729,(R (R Z5299 u79 79) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2603 113),(R (R Z5824 u103 103) u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3990,Z7138,(R Z295 u78 78)⟩,⟨Z1200,(R Z4851 u103 103),Z1200,Z1200⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),Z5426,(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R (R (R Z2866 u40 40) u52 52) u64 64),Z6150,(R (R (R Z2866 u40 40) u52 52) u64 64),(R (R (R Z2866 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z500,(R Z4234 u79 79),Z7494,Z500⟩,⟨Z1358,(R Z4975 u120 120),Z1358,Z1358⟩,⟨Z2231,(R Z5544 u100 100),Z2231,Z2231⟩,⟨Z3205,(R Z6450 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4486,(R (R Z7646 u52 52) u88 88),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1487 93),(R (R Z5214 u79 79) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z5674,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3491,(R Z6712 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z6950,(R u65 Z117 65)⟩,⟨Z1091,(R Z4785 u84 84),Z7828,Z1091⟩,⟨Z1789,(R (R Z5330 u84 84) u100 100),Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z5978,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,Z4042,(R Z7187 u64 64),Z332⟩,⟨Z1217,(R (R Z4879 u103 103) u120 120),Z1217,Z1217⟩,⟨Z2152,Z5452,Z2152,Z2152⟩,⟨(R u60 Z2962 60),(R Z6212 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z534,(R Z4270 u84 84),Z7517,Z534⟩,⟨Z1391,Z5007,Z1391,Z1391⟩,⟨(R u60 Z2252 60),Z5572,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6498,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4536,(R (R (R Z7677 u52 52) u64 64) u88 88),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 Z1504 29),(R Z5235 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z5710 u100 100),Z2435,Z2435⟩,⟨Z3531,Z6744,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z6804,(R u65 Z23 65)⟩,⟨(R Z931 u84 84),(R Z4631 u103 103),(R Z7721 u52 52),(R Z931 u84 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5259 u79 79),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),Z5738,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3854,Z7004,(R Z188 u84 84)⟩,⟨(R Z1142 u88 88),Z4814,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,(R Z5366 u84 84),Z1924,Z1924⟩,⟨Z2780,Z6058,Z2780,Z2780⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4192 u79 79) u84 84),(R Z7280 u52 52),(R u104 Z386 104)⟩,⟨Z1307,(R (R Z4929 u79 79) u103 103),Z1307,Z1307⟩,⟨Z2182,(R (R Z5484 u103 103) u120 120),Z2182,Z2182⟩,⟨Z3041,(R Z6356 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z572 16),(R Z4340 u103 103),(R Z7575 u88 88),(R u16 Z572 16)⟩,⟨(R u60 Z1417 60),Z5037,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5612 u100 100),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3372,(R Z6578 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,Z6834,(R u1 Z40 1)⟩,⟨(R Z985 u84 84),(R Z4734 u79 79),(R Z7756 u52 52),(R Z985 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5281 u79 79) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z5777 u100 100),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3881,(R Z7095 u88 88),(R u14 Z261 14)⟩,⟨Z1170,(R Z4834 u120 120),Z1170,Z1170⟩,⟨Z1969,(R Z5401 u84 84),Z1969,Z1969⟩,⟨Z2810,Z6120,Z2810,Z2810⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4216 u79 79) u100 100),Z7353,(R u14 Z466 14)⟩,⟨Z1344,(R Z4958 u103 103),Z1344,Z1344⟩,⟨Z2212,(R Z5522 u100 100),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6414,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z605,Z4426,(R (R Z7622 u52 52) u64 64),Z605⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5200 u79 79) u84 84) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2329,(R Z5643 u120 120),Z2329,Z2329⟩,⟨Z3456,(R Z6668 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R (R Z6873 u52 52) u64 64),Z88⟩,⟨(R Z1015 u52 52),(R Z4771 u79 79),(R (R Z7786 u52 52) u64 64),(R Z1015 u52 52)⟩,⟨Z1737,(R (R Z5308 u79 79) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2613 113),(R Z5839 u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4002,(R Z7158 u52 52),(R Z299 u78 78)⟩,⟨Z1205,(R Z4855 u120 120),Z1205,Z1205⟩,⟨(R u45 Z2084 45),(R Z5433 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),Z6162,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4238 u79 79) u120 120),Z7499,(R Z507 u78 78)⟩,⟨Z1369,Z4986,Z1369,Z1369⟩,⟨Z2237,(R Z5551 u103 103),Z2237,Z2237⟩,⟨Z3209,(R Z6460 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4496,(R (R Z7654 u52 52) u88 88),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1491 93),(R (R Z5218 u79 79) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R Z5682 u103 103),Z2382,Z2382⟩,⟨Z3498,Z6718,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z6965 u52 52),(R u65 Z127 65)⟩,⟨Z1101,(R Z4792 u84 84),(R Z7833 u52 52),Z1101⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5336 u84 84) u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2719 113),Z5986,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4056 u79 79),(R Z7221 u52 52),(R (R Z350 u79 79) u103 103)⟩,⟨Z1221,(R Z4885 u120 120),Z1221,Z1221⟩,⟨Z2159,Z5458,Z2159,Z2159⟩,⟨Z2982,Z6238,Z2982,Z2982⟩⟩,⟨⟨Z546,(R Z4286 u84 84),Z7527,Z546⟩,⟨Z1395,(R (R Z5013 u100 100) u103 103),Z1395,Z1395⟩,⟨Z2257,Z5579,Z2257,Z2257⟩,⟨Z3320,(R Z6512 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4546,(R Z7682 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5239 u79 79) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u104 Z2472 104),(R Z5715 u100 100),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3545,Z6753,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,Z6813,(R u65 Z27 65)⟩,⟨Z936,(R Z4643 u103 103),Z7728,Z936⟩,⟨(R u93 Z1590 93),(R Z5263 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z5745,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3861,(R Z7022 u52 52),(R (R Z192 u84 84) u100 100)⟩,⟨Z1146,Z4819,Z1146,Z1146⟩,⟨(R Z1946 u40 40),(R (R Z5376 u84 84) u100 100),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2784 u120 120),Z6068,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4199 u79 79),(R Z7291 u64 64),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z4933 u79 79) u120 120),Z1327,Z1327⟩,⟨Z2186,(R Z5490 u120 120),Z2186,Z2186⟩,⟨(R (R Z3048 u124 124) u127 127),Z6368,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4354 u120 120),Z7583,(R u16 Z578 16)⟩,⟨(R u60 Z1423 60),(R Z5043 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2316 109),Z5620,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3384,Z6590,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,Z6844,(R u1 Z45 1)⟩,⟨Z991,Z4738,Z7764,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5287 u79 79) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R Z5791 u103 103),Z2574,Z2574⟩⟩,⟨⟨Z270,Z3885,(R Z7113 u88 88),Z270⟩,⟨Z1174,Z4840,Z1174,Z1174⟩,⟨(R Z1998 u40 40),(R (R Z5408 u84 84) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6130,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4222 u79 79) u103 103),(R Z7377 u52 52),(R u14 Z476 14)⟩,⟨Z1349,(R Z4962 u120 120),Z1349,Z1349⟩,⟨Z2219,(R Z5528 u120 120),Z2219,Z2219⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6426 u52 52),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4446,(R Z7631 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R (R (R Z5204 u79 79) u84 84) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z5656,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,Z6678,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R Z6882 u64 64),(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),(R Z4775 u79 79),(R Z7795 u64 64),(R u29 Z1051 29)⟩,⟨(R Z1759 u100 100),(R Z5318 u84 84),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2617 113),(R Z5864 u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,(R Z4012 u100 100),(R (R Z7162 u52 52) u64 64),Z309⟩,⟨Z1209,(R Z4863 u100 100),Z1209,Z1209⟩,⟨(R u109 Z2116 109),Z5437,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z6182,Z2942,Z2942⟩⟩,⟨⟨(R Z511 u78 78),(R Z4247 u79 79),(R Z7505 u88 88),(R Z511 u78 78)⟩,⟨Z1381,(R Z4994 u103 103),Z1381,Z1381⟩,⟨Z2241,(R Z5559 u103 103),Z2241,Z2241⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6472 u52 52) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4516 u100 100),(R Z7668 u88 88),(R u16 Z785 16)⟩,⟨(R u93 Z1495 93),(R Z5224 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2393 45),Z5691,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3505,Z6727,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3811,(R (R Z6976 u52 52) u88 88),Z139⟩,⟨Z1111,(R Z4797 u84 84),(R Z7837 u52 52),Z1111⟩,⟨Z1820,(R Z5347 u84 84),Z1820,Z1820⟩,⟨Z2743,(R Z6006 u52 52),Z2743,Z2743⟩⟩,⟨⟨Z354,Z4070,(R Z7235 u88 88),Z354⟩,⟨Z1226,Z4892,Z1226,Z1226⟩,⟨Z2165,(R Z5464 u100 100),Z2165,Z2165⟩,⟨Z2992,Z6254,Z2992,Z2992⟩⟩,⟨⟨(R Z559 u79 79),(R Z4296 u84 84),Z7547,(R Z559 u79 79)⟩,⟨Z1402,(R Z5021 u103 103),Z1402,Z1402⟩,⟨(R u60 Z2262 60),Z5593,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3327,Z6536,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4571 u100 100),(R (R Z7686 u64 64) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5243 u79 79) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),Z5720,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3551,Z6762,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z6774,(R u1 Z9 1)⟩,⟨Z900,(R Z4591 u103 103),Z7693,Z900⟩,⟨Z1553,(R (R Z5250 u79 79) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R Z5727 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z162,Z3821,(R Z6986 u52 52),Z162⟩,⟨Z1121,(R Z4803 u100 100),(R (R Z7842 u52 52) u64 64),Z1121⟩,⟨Z1871,(R Z5356 u84 84),Z1871,Z1871⟩,⟨Z2752,(R Z6028 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u16 Z361 16),(R Z4084 u100 100),(R Z7251 u52 52),(R u16 Z361 16)⟩,⟨Z1278,(R Z4922 u79 79),Z1278,Z1278⟩,⟨Z2174,(R Z5473 u103 103),Z2174,Z2174⟩,⟨(R Z2998 u124 124),(R Z6272 u52 52),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z565,Z4318,(R Z7554 u52 52),Z565⟩,⟨Z1408,Z5027,Z1408,Z1408⟩,⟨(R (R Z2292 u100 100) u124 124),Z5601,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3337,Z6550,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z6822 u88 88),(R u65 Z32 65)⟩,⟨Z959,(R Z4693 u120 120),Z7739,Z959⟩,⟨Z1639,(R (R Z5270 u79 79) u100 100),Z1639,Z1639⟩,⟨(R u49 Z2532 49),(R (R Z5763 u100 100) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R Z7030 u64 64),(R u65 Z227 65)⟩,⟨Z1154,Z4827,Z1154,Z1154⟩,⟨(R u104 Z1953 104),(R Z5388 u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z2796 63),Z6082,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4207 u79 79),Z7330,(R u65 Z446 65)⟩,⟨Z1333,(R (R Z4942 u84 84) u100 100),Z1333,Z1333⟩,⟨Z2197,(R Z5499 u120 120),Z2197,Z2197⟩,⟨(R u60 Z3062 60),Z6394,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4378,(R Z7612 u52 52),(R u16 Z584 16)⟩,⟨(R u60 Z1431 60),(R (R Z5193 u79 79) u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2321 109),(R Z5630 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3422,Z6634,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R Z6863 u52 52),(R u65 Z66 65)⟩,⟨Z1000,Z4745,Z7778,Z1000⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5294 u79 79) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R Z5807 u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z289,(R Z3983 u79 79),Z7124,Z289⟩,⟨(R Z1197 u88 88),(R Z4845 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,(R Z5421 u100 100),Z2003,Z2003⟩,⟨(R (R Z2862 u52 52) u64 64),Z6144,(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨Z489,(R Z4228 u79 79),(R Z7386 u52 52),Z489⟩,⟨Z1355,(R Z4971 u103 103),Z1355,Z1355⟩,⟨Z2225,Z5537,Z2225,Z2225⟩,⟨Z3195,Z6438,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4470,(R (R Z7642 u64 64) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5211 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5667 u100 100),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3472,(R Z6706 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z6920 u88 88),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z4780 u79 79) u120 120),(R Z7821 u52 52),(R u93 Z1082 93)⟩,⟨Z1765,(R Z5325 u84 84),Z1765,Z1765⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z5966,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z321,(R Z4033 u120 120),Z7181,Z321⟩,⟨Z1214,(R Z4872 u120 120),Z1214,Z1214⟩,⟨Z2144,Z5448,Z2144,Z2144⟩,⟨(R u60 Z2958 60),Z6200,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z524,(R Z4260 u84 84),(R Z7510 u88 88),Z524⟩,⟨Z1388,(R Z5002 u100 100),Z1388,Z1388⟩,⟨(R u60 Z2248 60),Z5567,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6486 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4528,(R (R Z7674 u52 52) u88 88),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 Z1501 29),(R Z5230 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5703 u120 120),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3527,Z6739,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z6800 u52 52),(R u65 Z20 65)⟩,⟨Z926,Z4615,(R Z7718 u52 52),Z926⟩,⟨(R u29 Z1565 29),(R (R Z5254 u79 79) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z5733,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z167,Z3829,Z6997,Z167⟩,⟨Z1139,Z4808,(R Z7851 u64 64),Z1139⟩,⟨(R u109 Z1906 109),(R Z5361 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z6046,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z370 16),Z4114,Z7274,(R u16 Z370 16)⟩,⟨(R u93 Z1292 93),(R Z4926 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,(R Z5477 u120 120),Z2178,Z2178⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6350,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z569,Z4334,(R Z7565 u64 64),Z569⟩,⟨Z1412,(R (R Z5032 u103 103) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z5606,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R Z6568 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R (R Z6828 u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z981,Z4702,(R Z7753 u64 64),Z981⟩,⟨(R Z1655 u80 80),(R (R Z5275 u79 79) u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2552 113),(R (R Z5770 u100 100) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3878,(R Z7083 u88 88),Z244⟩,⟨Z1164,Z4831,Z1164,Z1164⟩,⟨(R u104 Z1962 104),(R (R Z5395 u84 84) u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2804 63),Z6106,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z459,(R Z4212 u79 79),(R Z7341 u88 88),Z459⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨Z2205,Z5514,Z2205,Z2205⟩,⟨(R (R u60 Z3075 60) u64 64),Z6406,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z599,(R Z4406 u120 120),(R Z7619 u52 52),Z599⟩,⟨Z1442,(R (R Z5197 u79 79) u84 84),Z1442,Z1442⟩,⟨(R u109 Z2325 109),Z5636,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R Z6660 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R Z6870 u52 52),(R u65 Z70 65)⟩,⟨(R Z1011 u52 52),(R (R Z4768 u79 79) u84 84),(R Z7783 u52 52),(R Z1011 u52 52)⟩,⟨Z1730,(R Z5301 u79 79),Z1730,Z1730⟩,⟨(R u113 Z2604 113),(R (R Z5828 u103 103) u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,Z3992,(R Z7139 u52 52),Z296⟩,⟨Z1202,Z4852,Z1202,Z1202⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5427 u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨Z2893,Z6154,Z2893,Z2893⟩⟩,⟨⟨Z501,(R Z4235 u79 79),(R Z7495 u52 52),Z501⟩,⟨Z1359,Z4977,Z1359,Z1359⟩,⟨Z2232,(R Z5546 u100 100),Z2232,Z2232⟩,⟨Z3206,(R Z6454 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z729 16),Z4490,(R Z7648 u88 88),(R u16 Z729 16)⟩,⟨(R u93 Z1488 93),(R Z5215 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z5675,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,Z6713,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z6952,(R u65 Z118 65)⟩,⟨Z1095,(R Z4786 u84 84),(R Z7829 u64 64),Z1095⟩,⟨Z1791,(R (R Z5332 u84 84) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2708 113),Z5980,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u79 79),Z4043,Z7204,(R Z347 u79 79)⟩,⟨Z1218,(R Z4881 u103 103),Z1218,Z1218⟩,⟨Z2156,(R Z5454 u100 100),Z2156,Z2156⟩,⟨Z2965,Z6214,Z2965,Z2965⟩⟩,⟨⟨Z536,(R Z4272 u84 84),Z7519,Z536⟩,⟨Z1392,(R Z5008 u120 120),Z1392,Z1392⟩,⟨Z2253,(R Z5573 u120 120),Z2253,Z2253⟩,⟨Z3317,Z6500,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z797 16),(R Z4538 u120 120),(R Z7678 u88 88),(R u16 Z797 16)⟩,⟨(R u29 Z1505 29),(R Z5236 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5711 u100 100),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3536,Z6745,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z6805 u64 64),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R Z4632 u103 103),(R (R Z7722 u52 52) u64 64),(R Z932 u84 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5260 u79 79) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),(R Z5739 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3858,(R Z7016 u52 52),(R Z189 u100 100)⟩,⟨(R Z1143 u88 88),Z4815,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1934,(R Z5367 u84 84),Z1934,Z1934⟩,⟨(R Z2781 u120 120),Z6062,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4194 u79 79),(R Z7281 u52 52),(R u104 Z392 104)⟩,⟨Z1309,(R Z4930 u79 79),Z1309,Z1309⟩,⟨Z2183,(R Z5486 u103 103),Z2183,Z2183⟩,⟨Z3045,Z6358,Z3045,Z3045⟩⟩,⟨⟨Z574,Z4346,(R Z7576 u88 88),Z574⟩,⟨Z1418,(R Z5038 u120 120),Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R (R Z5613 u100 100) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R Z6580 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z6835,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R Z4735 u84 84),(R Z7757 u52 52),(R Z986 u84 84)⟩,⟨Z1659,(R Z5283 u79 79),Z1659,Z1659⟩,⟨(R u113 Z2556 113),(R (R Z5779 u100 100) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3882,(R Z7101 u52 52),(R u14 Z262 14)⟩,⟨Z1171,Z4836,Z1171,Z1171⟩,⟨Z1975,(R Z5403 u84 84),Z1975,Z1975⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6122 u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4217 u79 79),(R Z7356 u52 52),(R u14 Z471 14)⟩,⟨Z1345,Z4959,Z1345,Z1345⟩,⟨Z2214,(R Z5524 u103 103),Z2214,Z2214⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6416,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z606,(R Z4438 u103 103),(R Z7626 u64 64),Z606⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5201 u79 79) u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),Z5645,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,(R (R Z6670 u52 52) u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z6875,(R u1 Z89 1)⟩,⟨Z1042,(R Z4772 u79 79),Z7788,Z1042⟩,⟨Z1755,(R Z5313 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z5845,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4006,(R Z7159 u52 52),Z300⟩,⟨Z1206,(R (R Z4860 u100 100) u103 103),Z1206,Z1206⟩,⟨(R u45 Z2089 45),Z5434,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2928 113),Z6164,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4239 u79 79) u120 120),(R Z7500 u64 64),(R Z508 u78 78)⟩,⟨Z1370,(R Z4987 u120 120),Z1370,Z1370⟩,⟨Z2238,Z5552,Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6466 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4498 u120 120),(R Z7655 u88 88),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1492 93),(R Z5220 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2384 45),(R (R Z5683 u103 103) u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3500,Z6722,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z6971 u88 88),(R u65 Z128 65)⟩,⟨Z1102,(R Z4793 u84 84),(R Z7834 u52 52),Z1102⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5340 u84 84),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2726 113),Z5990,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4058 u84 84),(R Z7231 u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨Z1222,Z4887,Z1222,Z1222⟩,⟨Z2160,Z5459,Z2160,Z2160⟩,⟨Z2989,Z6242,Z2989,Z2989⟩⟩,⟨⟨Z547,(R Z4290 u84 84),(R Z7533 u52 52),Z547⟩,⟨Z1396,(R Z5016 u100 100),Z1396,Z1396⟩,⟨(R u60 Z2258 60),(R Z5582 u120 120),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3321,Z6514,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4556 u100 100),(R Z7683 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5240 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2475 104),(R Z5717 u103 103),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3546,Z6757,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,Z6815,(R u65 Z28 65)⟩,⟨Z941,Z4656,(R Z7729 u64 64),Z941⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5264 u79 79) u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2528 49),(R Z5748 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3864,(R Z7024 u52 52),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1147 u88 88),Z4820,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1947 u40 40),(R (R Z5377 u84 84) u100 100),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2786 u120 120),Z6074,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4200 u79 79),Z7309,(R u1 Z420 1)⟩,⟨Z1328,(R Z4935 u79 79),Z1328,Z1328⟩,⟨Z2187,Z5492,Z2187,Z2187⟩,⟨(R Z3049 u124 124),(R Z6378 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z579,(R Z4356 u120 120),Z7586,Z579⟩,⟨(R u60 Z1426 60),Z5045,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),(R Z5621 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,Z6594,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,(R Z6847 u64 64),(R u65 Z62 65)⟩,⟨Z992,Z4740,(R Z7765 u64 64),Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5288 u79 79) u103 103) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R (R Z5792 u103 103) u120 120),Z2575,Z2575⟩⟩,⟨⟨Z276,Z3886,(R Z7114 u88 88),Z276⟩,⟨Z1186,(R Z4841 u103 103),Z1186,Z1186⟩,⟨(R Z1999 u40 40),(R Z5410 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6132,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4223 u79 79) u103 103),Z7379,(R u14 Z477 14)⟩,⟨Z1350,Z4964,Z1350,Z1350⟩,⟨Z2220,(R Z5532 u100 100),Z2220,Z2220⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6428 u52 52),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4450,(R (R Z7637 u52 52) u88 88),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5206 u79 79) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z5657,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,(R Z6688 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R Z6883 u64 64),(R u1 Z99 1)⟩,⟨Z1065,(R (R Z4776 u79 79) u103 103),(R Z7796 u64 64),Z1065⟩,⟨(R Z1760 u100 100),(R (R Z5319 u84 84) u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2626,Z5954,Z2626,Z2626⟩⟩,⟨⟨Z310,(R Z4018 u103 103),Z7167,Z310⟩,⟨Z1210,(R (R Z4864 u100 100) u120 120),Z1210,Z1210⟩,⟨(R u109 Z2121 109),Z5438,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R Z6186 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z512,(R Z4248 u79 79),(R (R Z7506 u52 52) u88 88),Z512⟩,⟨Z1382,Z4995,Z1382,Z1382⟩,⟨Z2242,(R Z5560 u103 103),Z2242,Z2242⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6474 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z786 16),Z4518,(R Z7669 u88 88),(R u16 Z786 16)⟩,⟨(R u93 Z1496 93),(R (R Z5225 u79 79) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5693,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3508,Z6729,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R Z6977 u88 88),Z141⟩,⟨Z1114,Z4799,(R Z7838 u52 52),Z1114⟩,⟨Z1822,(R (R Z5348 u84 84) u120 120),Z1822,Z1822⟩,⟨Z2748,(R Z6008 u52 52),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z355 16),Z4078,Z7241,(R u16 Z355 16)⟩,⟨Z1254,(R Z4894 u120 120),Z1254,Z1254⟩,⟨Z2166,(R (R Z5465 u100 100) u103 103),Z2166,Z2166⟩,⟨(R Z2993 u124 124),Z6258,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4298 u84 84) u120 120),Z7549,(R Z560 u79 79)⟩,⟨Z1403,Z5022,Z1403,Z1403⟩,⟨Z2269,(R Z5594 u120 120),Z2269,Z2269⟩,⟨Z3328,Z6542,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4572 u100 100),(R (R Z7687 u64 64) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5245 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z5721 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3559,(R Z6763 u64 64),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z6775,(R u1 Z12 1)⟩,⟨Z904,Z4595,(R Z7699 u52 52),Z904⟩,⟨(R u29 Z1555 29),(R Z5251 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z5728 u103 103) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z163,Z3823,Z6987,Z163⟩,⟨Z1127,Z4804,(R Z7845 u64 64),Z1127⟩,⟨(R u45 Z1873 45),(R Z5357 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,Z6030,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z364 16),Z4087,(R Z7259 u52 52),(R u16 Z364 16)⟩,⟨(R u93 Z1281 93),(R Z4923 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2175,Z5474,Z2175,Z2175⟩,⟨Z2999,Z6274,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z566 16),Z4322,(R Z7555 u52 52),(R u16 Z566 16)⟩,⟨Z1409,(R Z5029 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z5602,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z6552,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R Z6823 u52 52) u88 88),(R u65 Z34 65)⟩,⟨Z960,(R Z4694 u120 120),(R Z7740 u64 64),Z960⟩,⟨Z1645,(R (R Z5271 u79 79) u100 100),Z1645,Z1645⟩,⟨(R u113 Z2549 113),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,Z7032,(R u65 Z232 65)⟩,⟨Z1155,(R Z4828 u100 100),Z1155,Z1155⟩,⟨(R u104 Z1954 104),(R (R Z5390 u84 84) u103 103),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2797,Z6086,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),(R Z4208 u79 79),(R Z7333 u88 88),(R u65 Z447 65)⟩,⟨Z1335,(R Z4945 u84 84),Z1335,Z1335⟩,⟨Z2198,Z5501,Z2198,Z2198⟩,⟨(R u60 Z3068 60),(R Z6400 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z593,Z4394,Z7614,Z593⟩,⟨(R u60 Z1432 60),(R (R Z5194 u79 79) u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),Z5632,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3424,(R Z6654 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z6865,(R u65 Z67 65)⟩,⟨Z1001,Z4746,Z7780,Z1001⟩,⟨Z1712,(R Z5296 u79 79),Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R Z5812 u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,(R Z3984 u79 79),(R Z7131 u52 52),Z292⟩,⟨(R Z1198 u88 88),(R Z4849 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z2071 104),Z5422,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6146 u52 52),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z495,(R Z4230 u79 79),(R (R Z7387 u52 52) u64 64),Z495⟩,⟨Z1356,Z4973,Z1356,Z1356⟩,⟨Z2229,(R Z5538 u120 120),Z2229,Z2229⟩,⟨Z3197,Z6442,Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4474 u100 100),(R Z7643 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5212 u79 79) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R Z5668 u100 100) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R Z6708 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,Z6925,(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z4782 u79 79),(R (R Z7822 u52 52) u64 64),(R u93 Z1083 93)⟩,⟨Z1770,(R Z5328 u84 84),Z1770,Z1770⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z5974,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z323,(R Z4034 u120 120),(R Z7182 u52 52),Z323⟩,⟨Z1215,Z4874,Z1215,Z1215⟩,⟨Z2150,Z5449,Z2150,Z2150⟩,⟨(R u60 Z2959 60),Z6206,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z531,(R Z4262 u84 84),(R (R Z7511 u64 64) u88 88),Z531⟩,⟨Z1389,Z5003,Z1389,Z1389⟩,⟨(R u60 Z2250 60),(R Z5568 u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6494,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4532,(R (R Z7675 u52 52) u88 88),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u29 Z1502 29),(R (R Z5231 u79 79) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z5708 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,Z6741,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z6801,(R u65 Z21 65)⟩,⟨Z927,(R Z4626 u103 103),(R Z7719 u52 52),Z927⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5256 u79 79),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),(R Z5734 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z172,Z3830,Z7002,Z172⟩,⟨Z1140,(R Z4809 u120 120),Z1140,Z1140⟩,⟨(R u109 Z1917 109),(R Z5364 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6050,Z2778,Z2778⟩⟩,⟨⟨Z380,Z4115,(R Z7278 u52 52),Z380⟩,⟨(R u93 Z1293 93),(R (R Z4927 u79 79) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,Z5479,Z2179,Z2179⟩,⟨(R u60 Z3009 60),Z6352,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4336,(R Z7571 u88 88),(R u16 Z570 16)⟩,⟨Z1413,(R Z5034 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2303 45),(R Z5608 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,Z6574,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,Z6832,(R u1 Z38 1)⟩,⟨(R Z983 u84 84),Z4704,(R Z7754 u52 52),(R Z983 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5278 u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z5772 u100 100),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3879,Z7084,Z247⟩,⟨Z1167,Z4832,Z1167,Z1167⟩,⟨(R u104 Z1963 104),(R Z5398 u84 84),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2805 63),Z6114,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4214 u79 79) u100 100),(R Z7347 u52 52),(R u14 Z460 14)⟩,⟨Z1342,(R Z4956 u100 100),Z1342,Z1342⟩,⟨Z2209,Z5516,Z2209,Z2209⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z6410,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z600,Z4414,(R Z7620 u52 52),Z600⟩,⟨Z1445,(R (R (R Z5198 u79 79) u84 84) u100 100),Z1445,Z1445⟩,⟨(R u109 Z2326 109),Z5638,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R Z6662 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z6871 u52 52),(R u65 Z71 65)⟩,⟨(R Z1013 u52 52),(R Z4769 u79 79),(R Z7784 u52 52),(R Z1013 u52 52)⟩,⟨Z1735,(R (R Z5303 u79 79) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R (R Z5833 u103 103) u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3994,(R Z7152 u52 52),(R Z297 u78 78)⟩,⟨Z1203,Z4853,Z1203,Z1203⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),Z5429,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2916 u61 61),Z6156,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z505,(R Z4236 u79 79),Z7496,Z505⟩,⟨Z1360,Z4982,Z1360,Z1360⟩,⟨Z2235,(R (R Z5547 u100 100) u120 120),Z2235,Z2235⟩,⟨Z3207,(R Z6456 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z750 u13 13),Z4493,(R (R Z7651 u64 64) u88 88),(R Z750 u13 13)⟩,⟨(R u93 Z1489 93),(R Z5216 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R Z5676 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,Z6715,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R Z6953 u52 52),(R u65 Z125 65)⟩,⟨Z1096,(R Z4787 u84 84),(R Z7831 u64 64),Z1096⟩,⟨Z1811,(R Z5334 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2713 113),(R Z5982 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4054 u79 79),(R Z7209 u52 52),(R (R Z348 u79 79) u103 103)⟩,⟨Z1219,Z4883,Z1219,Z1219⟩,⟨Z2157,Z5455,Z2157,Z2157⟩,⟨Z2978,Z6218,Z2978,Z2978⟩⟩,⟨⟨Z541,(R Z4278 u84 84),Z7520,Z541⟩,⟨Z1393,Z5010,Z1393,Z1393⟩,⟨(R u60 Z2254 60),Z5575,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3318,Z6508,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z802 16),(R Z4539 u120 120),(R Z7679 u88 88),(R u16 Z802 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5237 u79 79) u100 100),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u104 Z2466 104),(R Z5712 u100 100),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3540,Z6746,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z6811,(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R (R Z4634 u103 103) u120 120),Z7724,(R Z933 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5261 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z5741,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3859,Z7017,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1144 u88 88),(R Z4816 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,(R Z5368 u84 84),Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6064,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4196 u79 79),(R (R Z7282 u52 52) u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1315,(R Z4931 u79 79),Z1315,Z1315⟩,⟨Z2184,Z5488,Z2184,Z2184⟩,⟨(R (R Z3046 u124 124) u127 127),Z6362,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4350,(R (R Z7577 u64 64) u88 88),(R u16 Z576 16)⟩,⟨(R u60 Z1420 60),Z5040,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),(R Z5615 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,Z6582,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,(R Z6842 u52 52),(R u1 Z42 1)⟩,⟨Z988,Z4736,(R (R Z7758 u52 52) u64 64),Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5285 u79 79) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R Z5781 u100 100),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3883,(R Z7106 u64 64),(R u14 Z265 14)⟩,⟨Z1172,Z4838,Z1172,Z1172⟩,⟨Z1995,(R (R Z5404 u84 84) u120 120),Z1995,Z1995⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6124 u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4218 u79 79),Z7363,(R u14 Z472 14)⟩,⟨Z1347,Z4960,Z1347,Z1347⟩,⟨Z2217,Z5526,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6422,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z607,Z4442,(R Z7629 u64 64),Z607⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5202 u79 79) u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),(R Z5648 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R (R Z6672 u52 52) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z6879,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z4773 u79 79),Z7792,(R u29 Z1044 29)⟩,⟨Z1756,(R Z5316 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R Z5848 u120 120),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z304,Z4007,(R Z7160 u52 52),Z304⟩,⟨Z1207,(R Z4861 u100 100),Z1207,Z1207⟩,⟨(R u109 Z2110 109),(R Z5435 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),Z6170,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z509,(R (R Z4240 u79 79) u120 120),(R Z7501 u88 88),Z509⟩,⟨Z1374,Z4991,Z1374,Z1374⟩,⟨Z2239,Z5553,Z2239,Z2239⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6468 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4506,(R (R Z7659 u64 64) u88 88),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1493 93),(R Z5222 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5688,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3501,Z6724,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z6973 u88 88),(R u65 Z129 65)⟩,⟨Z1107,(R Z4794 u84 84),(R Z7835 u52 52),Z1107⟩,⟨(R Z1815 u100 100),(R (R Z5342 u84 84) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2731,Z5994,Z2731,Z2731⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4062,(R (R Z7232 u52 52) u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1224,Z4889,Z1224,Z1224⟩,⟨Z2162,(R Z5460 u120 120),Z2162,Z2162⟩,⟨Z2990,(R Z6246 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z548,(R Z4293 u84 84),Z7534,Z548⟩,⟨Z1400,(R (R Z5017 u100 100) u120 120),Z1400,Z1400⟩,⟨(R u60 Z2259 60),(R Z5588 u100 100),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3323,Z6518,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4568 u100 100),(R (R Z7684 u64 64) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5241 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u104 Z2478 104),Z5718,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3547,(R Z6758 u52 52),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R Z6817 u64 64),(R u65 Z29 65)⟩,⟨Z943,Z4666,(R Z7732 u64 64),Z943⟩,⟨Z1606,(R Z5266 u79 79),Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z5756 u100 100),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R Z7025 u52 52),(R u1 Z195 1)⟩,⟨Z1148,Z4821,Z1148,Z1148⟩,⟨(R Z1948 u40 40),(R (R (R Z5378 u84 84) u100 100) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2787,Z6076,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R Z4202 u79 79),(R Z7314 u52 52),(R u65 Z434 65)⟩,⟨Z1329,(R Z4939 u84 84),Z1329,Z1329⟩,⟨Z2188,Z5494,Z2188,Z2188⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6380 u52 52),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z580,Z4362,(R Z7591 u52 52),Z580⟩,⟨Z1427,(R Z5047 u120 120),Z1427,Z1427⟩,⟨(R u109 Z2318 109),Z5623,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3386,(R Z6600 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R Z6850 u52 52),(R u65 Z63 65)⟩,⟨Z994,(R Z4741 u100 100),(R Z7767 u64 64),Z994⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5290 u79 79) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R Z5794 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,Z3974,(R Z7115 u88 88),Z277⟩,⟨Z1193,Z4842,Z1193,Z1193⟩,⟨(R Z2000 u40 40),(R (R Z5413 u84 84) u120 120),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6134,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4224 u79 79) u103 103),Z7381,(R u14 Z478 14)⟩,⟨Z1352,Z4968,Z1352,Z1352⟩,⟨Z2222,Z5533,Z2222,Z2222⟩,⟨(R (R Z3181 u61 61) u64 64),Z6430,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4452,(R Z7638 u88 88),(R Z614 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5208 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5658,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3465,Z6694,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R Z6895 u52 52),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R Z4777 u79 79),(R Z7818 u52 52),(R u93 Z1070 93)⟩,⟨(R Z1761 u100 100),(R Z5321 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z5958,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z314,(R Z4019 u103 103),Z7168,Z314⟩,⟨Z1211,(R Z4866 u100 100),Z1211,Z1211⟩,⟨(R u109 Z2122 109),(R Z5439 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2947 60),Z6194,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z518,(R Z4254 u84 84),(R Z7507 u88 88),Z518⟩,⟨Z1383,Z4996,Z1383,Z1383⟩,⟨Z2244,(R Z5561 u103 103),Z2244,Z2244⟩,⟨Z3306,(R Z6478 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z787 16),Z4519,(R Z7670 u88 88),(R u16 Z787 16)⟩,⟨(R u93 Z1497 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z5694 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3510,Z6734,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z156,Z3816,(R Z6978 u88 88),Z156⟩,⟨Z1116,Z4800,(R (R Z7839 u52 52) u64 64),Z1116⟩,⟨Z1827,(R Z5350 u84 84),Z1827,Z1827⟩,⟨Z2749,Z6010,Z2749,Z2749⟩⟩,⟨⟨Z356,Z4079,(R Z7242 u52 52),Z356⟩,⟨(R u29 Z1255 29),Z4896,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,(R Z5468 u100 100),Z2170,Z2170⟩,⟨(R Z2994 u124 124),Z6260,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4306 u84 84),Z7550,(R Z561 u79 79)⟩,⟨Z1404,Z5023,Z1404,Z1404⟩,⟨Z2272,(R Z5598 u100 100),Z2272,Z2272⟩,⟨Z3331,Z6544,Z3331,Z3331⟩⟩,⟨⟨Z883,(R (R Z4576 u100 100) u120 120),Z7688,Z883⟩,⟨(R u93 Z1531 93),(R Z5247 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z5723,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,Z6768,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z6778 u64 64),(R u1 Z18 1)⟩,⟨Z906,Z4604,(R Z7712 u52 52),Z906⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5252 u79 79),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),(R Z5730 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z164,Z3826,Z6994,Z164⟩,⟨Z1128,(R Z4805 u103 103),(R Z7847 u64 64),Z1128⟩,⟨Z1894,(R Z5358 u84 84),Z1894,Z1894⟩,⟨Z2757,Z6034,Z2757,Z2757⟩⟩,⟨⟨Z365,Z4095,(R Z7272 u52 52),Z365⟩,⟨(R u93 Z1286 93),(R Z4924 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,Z5475,Z2176,Z2176⟩,⟨(R u60 Z3003 60),Z6278,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z567,Z4326,(R (R Z7556 u52 52) u64 64),Z567⟩,⟨Z1410,(R Z5030 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z5603,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3341,Z6554,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z6826 u88 88),Z35⟩,⟨Z979,(R Z4695 u120 120),(R Z7748 u52 52),Z979⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5272 u79 79) u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R (R Z5766 u100 100) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R Z7047 u52 52),(R u65 Z233 65)⟩,⟨Z1158,Z4829,Z1158,Z1158⟩,⟨Z1960,(R (R Z5391 u84 84) u103 103),Z1960,Z1960⟩,⟨(R u63 Z2801 63),Z6090,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4210 u79 79),(R (R Z7337 u52 52) u88 88),(R u65 Z452 65)⟩,⟨Z1336,(R Z4947 u84 84),Z1336,Z1336⟩,⟨Z2199,(R Z5504 u120 120),Z2199,Z2199⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z6402 u88 88),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z594,Z4402,Z7615,Z594⟩,⟨(R u60 Z1433 60),(R (R Z5195 u79 79) u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2323 109),Z5633,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3427,(R Z6656 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z6868 u64 64),(R u65 Z68 65)⟩,⟨Z1003,(R Z4747 u120 120),(R Z7781 u64 64),Z1003⟩,⟨Z1723,(R Z5298 u79 79),Z1723,Z1723⟩,⟨(R u113 Z2602 113),(R (R Z5819 u103 103) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z3986 u84 84),Z7133,(R Z294 u78 78)⟩,⟨(R Z1199 u88 88),Z4850,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z5425,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R (R (R Z2865 u40 40) u52 52) u64 64),(R Z6148 u52 52),(R (R (R Z2865 u40 40) u52 52) u64 64),(R (R (R Z2865 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z499,(R Z4231 u79 79),(R Z7489 u88 88),Z499⟩,⟨Z1357,Z4974,Z1357,Z1357⟩,⟨Z2230,(R (R Z5543 u100 100) u103 103),Z2230,Z2230⟩,⟨Z3198,Z6444,Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4482 u103 103),(R Z7645 u88 88),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1486 93),(R Z5213 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z5670 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,(R Z6710 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z6948,(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),(R Z4784 u84 84),(R Z7826 u64 64),(R u93 Z1088 93)⟩,⟨Z1788,(R Z5329 u84 84),Z1788,Z1788⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z5976,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z329,(R Z4035 u120 120),Z7183,Z329⟩,⟨Z1216,(R Z4876 u103 103),Z1216,Z1216⟩,⟨Z2151,(R Z5450 u120 120),Z2151,Z2151⟩,⟨(R u60 Z2961 60),(R Z6210 u52 52),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z533,(R Z4266 u84 84),(R Z7516 u52 52),Z533⟩,⟨Z1390,(R Z5004 u103 103),Z1390,Z1390⟩,⟨Z2251,Z5570,Z2251,Z2251⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6496,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4534,(R (R Z7676 u52 52) u88 88),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5233 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R Z5709 u100 100) u103 103),(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3530,(R Z6742 u52 52),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z6803,(R u65 Z22 65)⟩,⟨(R Z930 u84 84),(R Z4627 u103 103),(R Z7720 u52 52),(R Z930 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5258 u79 79) u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z5736,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3840,(R Z7003 u52 52),Z178⟩,⟨Z1141,Z4811,Z1141,Z1141⟩,⟨(R Z1920 u103 103),(R (R Z5365 u84 84) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,(R Z6054 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4190 u79 79) u84 84),(R Z7279 u52 52),(R u104 Z383 104)⟩,⟨Z1304,(R Z4928 u79 79),Z1304,Z1304⟩,⟨Z2180,(R Z5483 u103 103),Z2180,Z2180⟩,⟨(R u63 Z3018 63),(R Z6354 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4338 u103 103),(R (R Z7572 u52 52) u88 88),(R u16 Z571 16)⟩,⟨Z1415,Z5036,Z1415,Z1415⟩,⟨(R u45 Z2306 45),(R (R Z5609 u100 100) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,Z6576,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z6833 u52 52),(R u1 Z39 1)⟩,⟨(R Z984 u84 84),(R Z4714 u120 120),(R Z7755 u52 52),(R Z984 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5280 u79 79),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z5775 u100 100) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3880,(R Z7089 u52 52),(R u14 Z256 14)⟩,⟨Z1169,Z4833,Z1169,Z1169⟩,⟨(R u104 Z1966 104),(R (R Z5399 u84 84) u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2807 63),Z6118,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4215 u79 79) u100 100),Z7349,(R u14 Z465 14)⟩,⟨Z1343,Z4957,Z1343,Z1343⟩,⟨Z2210,(R Z5517 u120 120),Z2210,Z2210⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z6412,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z601,Z4422,(R Z7621 u52 52),Z601⟩,⟨Z1451,(R (R Z5199 u79 79) u84 84),Z1451,Z1451⟩,⟨(R u109 Z2328 109),(R Z5639 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R Z6666 u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R Z6872 u52 52),Z87⟩,⟨(R Z1014 u52 52),(R Z4770 u79 79),(R Z7785 u52 52),(R Z1014 u52 52)⟩,⟨Z1736,(R Z5305 u79 79),Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z5838,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3998,Z7154,(R Z298 u78 78)⟩,⟨Z1204,Z4854,Z1204,Z1204⟩,⟨Z2083,Z5432,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z6158,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4237 u79 79) u120 120),Z7498,(R Z506 u78 78)⟩,⟨Z1368,(R Z4983 u103 103),Z1368,Z1368⟩,⟨Z2236,(R Z5549 u100 100),Z2236,Z2236⟩,⟨Z3208,(R Z6458 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4494,(R Z7653 u88 88),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1490 93),(R Z5217 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R Z5681 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3496,Z6717,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z6956,(R u65 Z126 65)⟩,⟨Z1099,(R Z4788 u84 84),(R Z7832 u64 64),Z1099⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5335 u84 84),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2714 113),(R Z5984 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4055 u79 79),Z7212,(R Z349 u103 103)⟩,⟨Z1220,Z4884,Z1220,Z1220⟩,⟨Z2158,(R Z5456 u103 103),Z2158,Z2158⟩,⟨Z2979,(R Z6232 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z542,(R (R Z4282 u84 84) u103 103),(R Z7525 u52 52),Z542⟩,⟨Z1394,(R Z5012 u100 100),Z1394,Z1394⟩,⟨(R u60 Z2256 60),(R Z5577 u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3319,(R Z6510 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4540 u120 120),(R (R Z7681 u64 64) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5238 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2469 104),(R (R Z5713 u100 100) u120 120),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3543,Z6748,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z6812 u52 52),(R u65 Z26 65)⟩,⟨Z934,(R (R Z4635 u103 103) u120 120),Z7727,Z934⟩,⟨(R u93 Z1581 93),(R Z5262 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R Z5743 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3860,Z7018,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1145 u88 88),(R Z4818 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1945 u40 40),(R (R Z5369 u84 84) u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2783 u120 120),Z6066,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z406,(R Z4198 u79 79),(R Z7289 u64 64),Z406⟩,⟨Z1316,(R Z4932 u79 79),Z1316,Z1316⟩,⟨Z2185,Z5489,Z2185,Z2185⟩,⟨(R (R Z3047 u124 124) u127 127),Z6366,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z577 16),Z4352,(R Z7582 u52 52),(R u16 Z577 16)⟩,⟨(R u60 Z1422 60),Z5042,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),Z5618,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,Z6586,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z6843,(R u1 Z44 1)⟩,⟨Z990,Z4737,(R Z7762 u64 64),Z990⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5286 u79 79) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z5784 u100 100) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3884,(R (R Z7112 u52 52) u88 88),(R u14 Z267 14)⟩,⟨Z1173,(R Z4839 u100 100),Z1173,Z1173⟩,⟨Z1996,(R Z5406 u84 84),Z1996,Z1996⟩,⟨(R (R Z2836 u103 103) u120 120),Z6126,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z475,(R Z4219 u79 79),(R Z7364 u52 52),Z475⟩,⟨Z1348,Z4961,Z1348,Z1348⟩,⟨Z2218,Z5527,Z2218,Z2218⟩,⟨Z3158,Z6424,Z3158,Z3158⟩⟩,⟨⟨Z611,Z4444,Z7630,Z611⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5203 u79 79) u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5654,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3462,Z6674,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R Z6880 u64 64),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),(R (R Z4774 u79 79) u100 100),(R Z7793 u64 64),(R u29 Z1050 29)⟩,⟨Z1758,(R (R Z5317 u84 84) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2616 113),(R Z5858 u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,Z4008,(R Z7161 u52 52),Z308⟩,⟨Z1208,(R Z4862 u100 100),Z1208,Z1208⟩,⟨(R u109 Z2115 109),Z5436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),Z6178,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4246 u79 79),(R Z7503 u88 88),(R Z510 u78 78)⟩,⟨Z1380,Z4993,Z1380,Z1380⟩,⟨Z2240,(R Z5555 u120 120),Z2240,Z2240⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6470 u52 52) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4515 u100 100),(R (R Z7667 u52 52) u88 88),(R u16 Z783 16)⟩,⟨(R u93 Z1494 93),(R Z5223 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R Z5689 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3503,(R Z6725 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R Z6975 u88 88),(R u65 Z130 65)⟩,⟨Z1108,(R (R Z4795 u84 84) u120 120),(R (R Z7836 u52 52) u64 64),Z1108⟩,⟨(R Z1817 u103 103),(R Z5345 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2734,Z6002,Z2734,Z2734⟩⟩,⟨⟨Z353,Z4066,(R Z7234 u88 88),Z353⟩,⟨Z1225,(R Z4890 u120 120),Z1225,Z1225⟩,⟨Z2164,Z5462,Z2164,Z2164⟩,⟨Z2991,Z6250,Z2991,Z2991⟩⟩,⟨⟨Z554,(R Z4294 u84 84),(R Z7546 u52 52),Z554⟩,⟨Z1401,(R Z5019 u100 100),Z1401,Z1401⟩,⟨(R u60 Z2261 60),Z5591,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3325,Z6534,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4569 u100 100),(R Z7685 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5242 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2484 u80 80),Z5719,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3550,Z6759,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,(R Z6819 u88 88),(R u65 Z30 65)⟩,⟨Z944,Z4676,(R Z7735 u52 52),Z944⟩,⟨(R u16 Z1623 16),(R (R Z5268 u79 79) u100 100),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2530 49),(R (R Z5757 u100 100) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z7026 u52 52) u64 64),(R u65 Z221 65)⟩,⟨Z1149,(R Z4822 u120 120),Z1149,Z1149⟩,⟨(R Z1950 u40 40),(R (R Z5380 u84 84) u100 100),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2789 63),(R Z6078 u52 52),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4203 u79 79),Z7318,(R u65 Z440 65)⟩,⟨Z1330,(R Z4940 u84 84),Z1330,Z1330⟩,⟨Z2189,(R Z5495 u120 120),Z2189,Z2189⟩,⟨(R u60 Z3055 60),Z6382,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4370,Z7593,(R u16 Z582 16)⟩,⟨(R u60 Z1428 60),Z5049,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2319 109),(R Z5627 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,(R Z6630 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,Z6852,(R u65 Z64 65)⟩,⟨Z995,(R Z4743 u103 103),(R Z7768 u64 64),Z995⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5292 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R Z5798 u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z3975,(R (R Z7117 u64 64) u88 88),Z285⟩,⟨(R Z1195 u88 88),Z4843,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2001 u40 40),Z5418,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2844,Z6136,Z2844,Z2844⟩⟩,⟨⟨Z483,(R Z4226 u79 79),(R Z7383 u52 52),Z483⟩,⟨Z1353,(R Z4969 u100 100),Z1353,Z1353⟩,⟨Z2223,(R Z5534 u103 103),Z2223,Z2223⟩,⟨(R (R Z3182 u61 61) u64 64),Z6434,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4454 u120 120),(R Z7639 u88 88),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5209 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R (R Z5664 u100 100) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,(R Z6698 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,Z6897,(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R Z4778 u79 79),(R Z7819 u52 52),(R u93 Z1076 93)⟩,⟨(R Z1762 u100 100),(R Z5322 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z5960,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z317,Z4030,(R Z7169 u64 64),Z317⟩,⟨Z1212,(R Z4868 u103 103),Z1212,Z1212⟩,⟨Z2133,Z5441,Z2133,Z2133⟩,⟨(R u60 Z2949 60),Z6196,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z519,(R Z4256 u84 84),(R Z7508 u88 88),Z519⟩,⟨Z1384,Z4997,Z1384,Z1384⟩,⟨(R u60 Z2245 60),(R (R Z5562 u103 103) u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6480 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4523 u103 103),(R (R Z7672 u64 64) u88 88),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1499 93),(R Z5228 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z5698 u120 120),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3512,Z6735,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z160,Z3817,(R Z6979 u88 88),Z160⟩,⟨Z1117,Z4801,(R Z7840 u52 52),Z1117⟩,⟨Z1833,(R Z5352 u84 84),Z1833,Z1833⟩,⟨Z2750,Z6012,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z358 16),Z4080,Z7244,(R u16 Z358 16)⟩,⟨(R u29 Z1261 29),(R Z4899 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2171,(R (R Z5469 u100 100) u120 120),Z2171,Z2171⟩,⟨(R Z2995 u124 124),Z6266,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4314,(R Z7552 u52 52),(R Z563 u79 79)⟩,⟨Z1406,Z5024,Z1406,Z1406⟩,⟨Z2275,Z5599,Z2275,Z2275⟩,⟨Z3333,(R Z6546 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z894,(R Z4583 u100 100),Z7690,Z894⟩,⟨(R u93 Z1533 93),(R (R Z5248 u79 79) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z5725 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,Z6772,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35618 ok35618)
