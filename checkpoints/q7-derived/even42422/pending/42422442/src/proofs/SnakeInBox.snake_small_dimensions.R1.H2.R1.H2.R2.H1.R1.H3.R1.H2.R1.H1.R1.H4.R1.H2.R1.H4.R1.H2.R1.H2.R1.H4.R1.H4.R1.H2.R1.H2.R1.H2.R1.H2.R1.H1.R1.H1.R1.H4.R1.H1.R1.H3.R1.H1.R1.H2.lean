import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s28374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 972878684850667668) (lf 9297915701458217795608) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101716906541208) (lf 1130512368053829652) (lf 101716906541208) (lf 101716906541208)) (node (lf 15638241445) (lf 8560226080294565445652) (lf 15638241445) (lf 15638241445))) (node (node (lf 40133315338247) (lf 918823944382414872) (lf 40133315338247) (lf 40133315338247)) (node (lf 100617059377319) (lf 918820090991345692) (lf 100617059377319) (lf 100617059377319)) (node (lf 125357547602052) (lf 1130534360702631992) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135037413930598572) (lf 114362363281476) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171471) (lf 819754099167117364) (lf 1171471) (lf 1171471)) (node (lf 12684992677) (lf 11274879016) (lf 12684992677) (lf 12684992677)) (node (lf 8707854107422429315212) (lf 134149546344456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986815033) (lf 7674728331454972461094) (lf 7986815033) (lf 7986815033))) (node (node (lf 702645114753925252) (lf 6715326490739862650896) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702322458773) (lf 9298077846437966217268) (lf 134702322458773) (lf 134702322458773)) (node (lf 778267) (lf 129751768203276) (lf 778267) (lf 778267)) (node (lf 3490073) (lf 1153052359644790852) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 121506572181645) (lf 6715425574329711493144) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056371) (lf 1130538756467507222) (lf 2056371) (lf 2056371)) (node (lf 6912794663) (lf 129752439291926) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432581) (lf 85766739353628) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 92369580261406) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 1130531063107223622) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726417) (lf 118761215164496) (lf 7315726417) (lf 7315726417))) (node (node (lf 96217938911371) (lf 12214362166) (lf 96217938911371) (lf 96217938911371)) (node (lf 16040452267) (lf 819749694476828716) (lf 16040452267) (lf 16040452267)) (node (lf 130855441318030) (lf 7674674271766769500168) (lf 130855441318030) (lf 130855441318030)) (node (lf 1711436585126035516) (lf 9076689898154307928120) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84023517438318590189256710) (lf 783705504831881232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512781245968695318) (lf 112155286896704) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1810637) (lf 9003074034455920082956) (lf 1810637) (lf 1810637)) (node (lf 3211559) (lf 8560262142076933308496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 112160387203096) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 15570526312) (lf 12685058221) (lf 12685058221)) (node (lf 860201) (lf 107763145932836) (lf 860201) (lf 860201))) (node (node (lf 13624500363) (lf 86866250981406) (lf 13624500363) (lf 13624500363)) (node (lf 11342749833) (lf 918821190502973470) (lf 11342749833) (lf 11342749833)) (node (lf 99135754491495030974873608) (lf 1130537662458789992) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8389566565) (lf 135255500439656) (lf 8389566565) (lf 8389566565))) (node (node (lf 1225023080250834952) (lf 13690830915) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11544101008) (lf 9298122878036193493036) (lf 11544101008) (lf 11544101008)) (node (lf 65426915254343) (lf 9002902895471056437256) (lf 65426915254343) (lf 65426915254343)) (node (lf 3187075) (lf 9003056044246666379320) (lf 3187075) (lf 3187075))) (node (node (lf 7895918115861830975622) (lf 112159850332176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 1130481580922486792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17181671632) (lf 7969732108252646506510) (lf 17181671632) (lf 17181671632)) (node (lf 3424565) (lf 9003074085033454960744) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 79169669586960) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 7527046286976412385308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 828753601303609382) (lf 581699) (lf 581699)) (node (lf 7315742797) (lf 129753513033766) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321394720901) (lf 783720904101576748) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 9297933724652820332584) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114897932) (lf 81372987424776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974903) (lf 7969822192339821985828) (lf 974903) (lf 974903))) (node (node (lf 12013723795) (lf 6715299469142098378768) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 972895731106496662) (lf 1153051256106614792) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178765) (lf 1153030369411907652) (lf 3178765) (lf 3178765))) (node (node (lf 10330428896601853558792) (lf 6346391613663047041048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638497305) (lf 140747891343368) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925283) (lf 134150351650836) (lf 1925283) (lf 1925283)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 237595) (lf 774702703623634968) (lf 237595) (lf 237595)) (node (lf 1414163271698956314) (lf 1130537656821645332) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 16443547845) (lf 1153040261795479572) (lf 16443547845) (lf 16443547845))) (node (node (lf 40133852274697) (lf 1134996726496591896) (lf 40133852274697) (lf 40133852274697)) (node (lf 6715398561535624495238) (lf 10469572636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 1130512371275055172) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1957999) (lf 130855037943876) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 12080930868) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906349229) (lf 7896125290236420390952) (lf 15906349229) (lf 15906349229)) (node (lf 14027415695) (lf 6789140484234552836104) (lf 14027415695) (lf 14027415695)) (node (lf 7852466233) (lf 1153035864956862502) (lf 7852466233) (lf 7852466233))) (node (node (lf 810733705035423876) (lf 9297870661063897497616) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002839869819446395028) (lf 100060390490166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 17181016076) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 8560226107782356140102) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873420) (lf 819738699897421848) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 16845684774) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638257831) (lf 6789140491931134230550) (lf 15638257831) (lf 15638257831))) (node (node (lf 6198790635083801870468) (lf 10469531676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940896786378440740) (lf 94568603549726) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259986953) (lf 1130538759688732742) (lf 57729259986953) (lf 57729259986953)) (node (lf 202317388120144) (lf 134154378182736) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10671480967) (lf 112161125400640) (lf 10671480967) (lf 10671480967)) (node (lf 12819226767) (lf 9297978762848117375020) (lf 12819226767) (lf 12819226767)) (node (lf 5436448785) (lf 1153022668803866632) (lf 5436448785) (lf 5436448785)) (node (lf 139104664527037) (lf 8707800052675719594040) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 87421443301511) (lf 7527082309176361648144) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 13690830912) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832738461) (lf 90169483231246) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 9076843033735778336848) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 9298122867041077215256) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 15972810779) (lf 16980091053) (lf 16980091053)) (node (lf 128108541542568) (lf 127554355527716) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 42332338626565) (lf 10603749406) (lf 42332338626565) (lf 42332338626565)) (node (lf 15637881001) (lf 10603790366) (lf 15637881001) (lf 15637881001)) (node (lf 1925323) (lf 1130534364192292972) (lf 1925323) (lf 1925323)) (node (lf 139104664576181) (lf 135255768875116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114908697059465) (lf 1135019267223158860) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031301390908245950482) (lf 100067235512366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151174) (lf 8707800026287440527368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 9003074058645175894072) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551422750854) (lf 6198808653873847435288) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 1130494775062216712) (lf 31339772813353) (lf 31339772813353)) (node (lf 843843) (lf 82473304375316) (lf 843843) (lf 843843)) (node (lf 3277113) (lf 1153055660595642472) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 734173610880778264) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 783712101901647900) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1130522264866586662) (lf 1630403) (lf 1630403)) (node (lf 8389501005) (lf 17181229094) (lf 8389501005) (lf 8389501005))) (node (node (lf 112710479126669) (lf 918828892922937388) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538124849165) (lf 810740296198815784) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 7305586267904576503816) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805995245751) (lf 7305793448880598712356) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29139004465171) (lf 83572547584016) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 819754093060210740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 81373255860236) (lf 1777753) (lf 1777753)) (node (lf 3375377) (lf 9002947964452679057476) (lf 3375377) (lf 3375377))) (node (node (lf 84122774184073) (lf 711652308303462424) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 1130494775330652172) (lf 4362543145) (lf 4362543145)) (node (lf 7315726437) (lf 8560036929110215540756) (lf 7315726437) (lf 7315726437)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 1269907) (lf 6641611576436974796824) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 16845553686) (lf 1548443) (lf 1548443)) (node (lf 7449944167) (lf 90170020102166) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760533807327459983364) (lf 774708756574732316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 7896125283639350624284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 1130531062973005892) (lf 14430036103) (lf 14430036103)) (node (lf 7449927727) (lf 114362497499206) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961448981879698046982) (lf 1135006073083625524) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1433647) (lf 783720897994670124) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 6789149491433807593480) (lf 16040681671) (lf 16040681671)) (node (lf 1693418338862694456) (lf 7674728341350577111096) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 30238650343447) (lf 756683907067609104) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796967) (lf 918834384642572342) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728667) (lf 7674593209172499939340) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 8560262136579375169606) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 1288081172555055126) (lf 83567716073496) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 4362575901) (lf 13154607172) (lf 4362575901) (lf 4362575901)) (node (lf 16577781959) (lf 8560117995003019984918) (lf 16577781959) (lf 16577781959))) (node (node (lf 756688309946753158) (lf 756694358199435294) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 101716168335525) (lf 783713201413275678) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 1130537660848177232) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986896947) (lf 129756868477016) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187857) (lf 112161125400648) (lf 1187857) (lf 1187857)) (node (lf 11745468585) (lf 963864884029161516) (lf 11745468585) (lf 11745468585)) (node (lf 14027432081) (lf 8560172030501967134728) (lf 14027432081) (lf 14027432081)) (node (lf 9335178535360133824700) (lf 1153035866164822072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118207768879239) (lf 7527091316375616405520) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 13690830920) (lf 135802102669479) (lf 135802102669479)) (node (lf 778271) (lf 114358739402766) (lf 778271) (lf 778271)) (node (lf 3457325) (lf 1153052360450097232) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 29140078370853) (lf 86871887822876) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 16846323828) (lf 12819226783) (lf 12819226783)) (node (lf 15638233256) (lf 135250937036836) (lf 15638233256) (lf 15638233256))) (node (node (lf 42333143932933) (lf 783718705078321192) (lf 42333143932933) (lf 42333143932933)) (node (lf 1400875) (lf 7896125284738862252062) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1130538762775740532) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554908754100) (lf 17181818990) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14026940557) (lf 16912769148) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 963865983540789294) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 8560262102494514708488) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 1153055657374416952) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 6715317487938654404632) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 1130517864806744072) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 101165002326036) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 1153056760912593012) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 783715955561054232) (lf 13355835527) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 7527082315773431414812) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505183301) (lf 1130538757541249062) (lf 55530505183301) (lf 55530505183301)) (node (lf 110016824868412175078228012) (lf 118759604551736) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112711552835717) (lf 810743601377476654) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532865973856059428) (lf 819747495990444072) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323533) (lf 101164197019656) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805928128694) (lf 7969885242734605287460) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 86321931657363) (lf 6641530507245635469328) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025331) (lf 98960878862388) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973286937) (lf 90169349013516) (lf 5973286937) (lf 5973286937)) (node (lf 3522833) (lf 8707836088069808390212) (lf 3522833) (lf 3522833))) (node (node (lf 119307280507017) (lf 7895918115857467949080) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974313) (lf 1130531059214909452) (lf 101717107974313) (lf 101717107974313)) (node (lf 7315693637) (lf 9076626827968315326484) (lf 7315693637) (lf 7315693637)) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 10478164980977407000588) (lf 7527055291976643887128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564827) (lf 1130512368188047382) (lf 1564827) (lf 1564827)) (node (lf 7449927751) (lf 108861718052886) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605869320014209028) (lf 819744752848519196) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 6715371534432717832222) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 140750642962500) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407344877742) (lf 130855172161606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9731956871) (lf 100060390514742) (lf 9731956871) (lf 9731956871)) (node (lf 1360112928808026126) (lf 7527082324569524437036) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 130855844004038) (lf 9002758780282980319240) (lf 130855844004038) (lf 130855844004038)) (node (lf 2056427) (lf 1153029269094957112) (lf 2056427) (lf 2056427))) (node (node (lf 47830836371475) (lf 774698305577123856) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 7896125297933001785398) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 8781587004781436207116) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 8707908146763358076998) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 87421510402190) (lf 1134990677303099416) (lf 87421510402190) (lf 87421510402190)) (node (lf 8389107765) (lf 13959913552) (lf 8389107765) (lf 8389107765)) (node (lf 1908841) (lf 1153040261929697302) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 819744752982736926) (lf 9597722763) (lf 9597722763)) (node (lf 15637749927) (lf 98966650126366) (lf 15637749927) (lf 15637749927)) (node (lf 48933703852041) (lf 1130533263338471512) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577880275) (lf 17181638744) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 138546787188771) (lf 44531361882121) (lf 44531361882121)) (node (lf 95669055717520) (lf 1135001672419442732) (lf 95669055717520) (lf 95669055717520)) (node (lf 14430134419) (lf 7674737322161552801800) (lf 14430134419) (lf 14430134419)) (node (lf 25636487262) (lf 9076770962947600744504) (lf 25636487262) (lf 25636487262))) (node (node (lf 100615985488007) (lf 918813493921644560) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 16912449608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248755921) (lf 130851414065166) (lf 17248755921) (lf 17248755921)) (node (lf 3506479) (lf 9003074076237361938520) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543626759) (lf 711647910458277904) (lf 1543626759) (lf 1543626759)) (node (lf 88253503491431971867082756) (lf 92369446043676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223011896) (lf 2097307) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040943819) (lf 108862791794726) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 92369916067880) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468587) (lf 9298122870339612098590) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 7674476113383164837896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023543) (lf 6789149506826970382372) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 5829855753602429288464) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 963865983540854830) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 9003056017858387312648) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 8560181070686570725444) (lf 3178761) (lf 3178761))) (node (node (lf 31337759285257) (lf 85772107743256) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 1130533257969762312) (lf 3825655833) (lf 3825655833)) (node (lf 1990887) (lf 118757188632596) (lf 1990887) (lf 1990887)) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 819738699561877528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 7527091322972686172188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940561512599404548) (lf 1130517868027969592) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 139104127590605) (lf 134152767569976) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046280383705464964) (lf 95662344003630) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234469) (lf 92363809095720) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 118756383326216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913385) (lf 1153040262869221412) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516339658901) (lf 85771570872336) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 12080185396) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 108861046964236) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 9076843027138708570180) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007061) (lf 6715371531134182948888) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717040857256) (lf 1130533258372415502) (lf 101717040857256) (lf 101717040857256)) (node (lf 6778560549) (lf 8560172037099036901396) (lf 6778560549) (lf 6778560549)) (lf 3490121))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 7969822186296669536392) (lf 6641602569237720039448) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499763) (lf 1130522263658627092) (lf 499763) (lf 499763)) (node (lf 16443613413) (lf 9002947938064399990804) (lf 16443613413) (lf 16443613413))) (node (node (lf 40133852209159) (lf 10939990040) (lf 40133852209159) (lf 40133852209159)) (node (lf 100616656707719) (lf 10469507100) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 1130537659237564472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1067481769849749676) (lf 118760409858116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 17043571204107) (lf 98966985769012) (lf 17043571204107) (lf 17043571204107)) (node (lf 11611185293) (lf 963862685005971496) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898083468) (lf 135249057988616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986683961) (lf 1153029267886997542) (lf 7986683961) (lf 7986683961))) (node (node (lf 810733705035423890) (lf 711647910256951312) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 6936804533563976614036) (lf 117659824472116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765570287955020955674) (lf 130851279847436) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375389) (lf 1153055658179723332) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 846763051944411276) (lf 810731500105793560) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 11007123492) (lf 1400987) (lf 1400987)) (node (lf 16040927463) (lf 130851950936086) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454789) (lf 918823944650850332) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999397) (lf 774706001621647390) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 1130533262130511942) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317522370664) (lf 127557308317776) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10671480971) (lf 963870386754863158) (lf 10671480971) (lf 10671480971)) (node (lf 12819226791) (lf 7527091331768779194412) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 8560117987306438590472) (lf 1712209) (lf 1712209)) (node (lf 141304224719085) (lf 1153030368606601272) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84023517546404981246148614) (lf 7527055287578597376016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 589888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2072797) (lf 81373390077966) (lf 2072797) (lf 2072797)) (node (lf 3227943) (lf 9002983999846767853648) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 352291) (lf 7896125281440327368728) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 16846225512) (lf 12685058205) (lf 12685058205)) (node (lf 7047028777) (lf 108862657576996) (lf 7047028777) (lf 7047028777))) (node (node (lf 7453250302387237781643) (lf 918823944785068062) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 10603724830) (lf 15637749925) (lf 15637749925)) (node (lf 99135754527527676485877768) (lf 1130538761970434152) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389566517) (lf 17181769832) (lf 8389566517) (lf 8389566517))) (node (node (lf 79724190736521) (lf 963882476215304227) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 810743594733699118) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1153030365385375752) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 9076843020541638803512) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551489900690) (lf 117657408552976) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 1130485978969063432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181638864) (lf 1153011674090078222) (lf 17181638864) (lf 17181638864)) (node (lf 3359031) (lf 1153051262549065832) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (node (lf 99517413531813) (lf 94568469331996) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 1130504672680280102) (lf 614467) (lf 614467)) (node (lf 7315742765) (lf 130853024677926) (lf 7315742765) (lf 7315742765))) (node (node (lf 95117487743109) (lf 810742501865848876) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 783718698434543656) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1153002877594271752) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 8560118002699601379364) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 684626312492679184) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 138550143057966) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108004270019068054) (lf 1153052355618258952) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244301) (lf 7969930296323065118788) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028832560988180) (lf 6420178589958019465240) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639465) (lf 140754333794312) (lf 3825639465) (lf 3825639465)) (node (lf 1990819) (lf 135249863294996) (lf 1990819) (lf 1990819)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 253979) (lf 7527046284777389129752) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 1130538756333289492) (lf 1564861) (lf 1564861)) (node (lf 16443547813) (lf 9003056024455457079316) (lf 16443547813) (lf 16443547813))) (node (node (lf 40134926016521) (lf 1134990677303123992) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707362447522) (lf 963856087936204828) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 936856485035114564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909419) (lf 134153572876356) (lf 909419) (lf 909419))) (node (node (lf 25840603750411) (lf 12080144436) (lf 25840603750411) (lf 25840603750411)) (node (lf 15906218125) (lf 9298077839840896450600) (lf 15906218125) (lf 15906218125)) (node (lf 16040730823) (lf 8560027915313891016712) (lf 16040730823) (lf 16040730823)) (node (lf 7047159865) (lf 9003056034351061729318) (lf 7047159865) (lf 7047159865))) (node (node (lf 1237015) (lf 6346436645261274316816) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 918834384642506806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 7969732107153134878732) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 9002947965552190685254) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 7527091320773662916632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 12348489755) (lf 1548349) (lf 1548349)) (node (lf 16577847527) (lf 8560027923010472411158) (lf 16577847527) (lf 16577847527))) (node (node (lf 684626317392527492) (lf 963856087935901724) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940896786378440712) (lf 7895981169550786134046) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48933703852101) (lf 140754334302278) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990771) (lf 135253889826896) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 1335360) (lf 11745222791) (lf 11745222791)) (node (lf 16040583343) (lf 94562832351276) (lf 16040583343) (lf 16040583343)) (node (lf 5436416017) (lf 7305793433487435923464) (lf 5436416017) (lf 5436416017)) (node (lf 9445872513900345131228) (lf 8781587028970692018232) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100615985504407) (lf 98965710602256) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 963882476215304256) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353181) (lf 91268994875406) (lf 16980353181) (lf 16980353181)) (node (lf 3457321) (lf 1153049061915164752) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 1400995) (lf 6198817663272125448220) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 15973179502) (lf 16980091037) (lf 16980091037)) (node (lf 128108541542568) (lf 129753378816036) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 24740957921293) (lf 963859941058854942) (lf 24740957921293) (lf 24740957921293)) (node (lf 15637749897) (lf 963857187447832606) (lf 15637749897) (lf 15637749897)) (node (lf 1663115) (lf 1130537662727225452) (lf 1663115) (lf 1663115)) (node (lf 139104664461493) (lf 17181802604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14026940559) (lf 14362001443) (lf 14026940559) (lf 14026940559)) (node (lf 12282405043) (lf 95662343979054) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 9002947931467330224136) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 1153051259327840312) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 1130504670667014152) (lf 31339772813337) (lf 31339772813337)) (node (lf 106994141370981130044981282) (lf 8559964871516177481748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 1153056760107286632) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 756694357796782104) (lf 13355786375) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 95667980976156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 1130531060959739942) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 107764488110136) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552868493) (lf 11544059948) (lf 112711552868493) (lf 112711552868493)) (node (lf 59927477723173) (lf 810740296735686696) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510062301381) (lf 1153003977105915912) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805189939383) (lf 7969876235535350530084) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29139004497941) (lf 9297843639466133225488) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 100067638165556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401673) (lf 7231790286609372577804) (lf 5973401673) (lf 5973401673)) (node (lf 3408145) (lf 9076734940747651481668) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462613) (lf 711652308840333336) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 1130504670935449612) (lf 4362543129) (lf 4362543129)) (node (lf 7852597349) (lf 7674674278363839266836) (lf 7852597349) (lf 7852597349)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (node (lf 1269899) (lf 6715398552731947221016) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 1130494776001740822) (lf 2056381) (lf 2056381)) (node (lf 7047274567) (lf 91269531746326) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605864921497911300) (lf 783715955829489692) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 117658213859356) (lf 1384489) (lf 1384489)) (node (lf 15503777927) (lf 1130533261996294212) (lf 15503777927) (lf 15503777927)) (node (lf 909359) (lf 118760544075846) (lf 909359) (lf 909359))) (node (node (lf 87420906365067) (lf 1135006070465912884) (lf 87420906365067) (lf 87420906365067)) (node (lf 25841409253391) (lf 95669054717996) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624729743) (lf 7305658325498614562824) (lf 13624729743) (lf 13624729743)) (node (lf 1693418338057388088) (lf 7969876246530466807864) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47830836387863) (lf 9297915697060171284496) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 12214403126) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 7969741114352389636108) (lf 2056395) (lf 2056395)) (node (lf 3178789) (lf 8707836089169320017990) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 1288081172555055118) (lf 918817891968090136) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 8389140541) (lf 16845930564) (lf 8389140541) (lf 8389140541)) (node (lf 16577781927) (lf 1153022669743390742) (lf 16577781927) (lf 16577781927))) (node (node (lf 756688309946753156) (lf 774708756708950046) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 92919941079177) (lf 95668115193886) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166948361) (lf 1130538760359821392) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577896691) (lf 130856380121176) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 589891) (lf 9346855575561) (lf 9346855575561)) (node (lf 11745468561) (lf 918828887084433452) (lf 11745468561) (lf 11745468561)) (node (lf 1712273) (lf 8707745983091911983112) (lf 1712273) (lf 1712273)) (node (lf 210014640652382) (lf 8560262128882793775160) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782161559) (lf 100065222246416) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 963882476215304264) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832836817) (lf 118756785979406) (lf 14832836817) (lf 14832836817)) (node (lf 3359023) (lf 9003056061838852423768) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 55528357437477) (lf 7895918118056491204636) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015575691422) (lf 16509747227) (lf 105015575691422) (lf 105015575691422)) (node (lf 7449976939) (lf 17181212708) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 819747502097350696) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485291) (lf 9298077834343338311710) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 140754334679156) (lf 59928820162573) (lf 59928820162573)) (node (lf 134706416615604) (lf 135256305746036) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14026940553) (lf 16912449603) (lf 14026940553) (lf 14026940553)) (node (lf 16308953267) (lf 1135002771931004974) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 8707836055084459556872) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 1153056756886061112) (lf 3482023) (lf 3482023))) (node (node (lf 31337759301641) (lf 702645109048705048) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 1130522262853320712) (lf 4362543159) (lf 4362543159)) (node (lf 1876163) (lf 107762072190996) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 783709902542848024) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 98966515908636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 140754334040102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 139104127639757) (lf 127555697705016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552966797) (lf 819750800632234030) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532857727317475340) (lf 7527091329569755938856) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960629957) (lf 107761266884616) (lf 130306960629957) (lf 130306960629957)) (node (lf 1112522164304265398) (lf 8560181053094384680996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516071190675) (lf 6715317483540607893520) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 918833285130879028) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549287205854838808) (lf 91268860657676) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3195157) (lf 9002983993249698086980) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007063) (lf 9297870665461944008728) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 1130533258238197772) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315693605) (lf 1153022669609173012) (lf 7315693605) (lf 7315693605)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606868) (lf 95667712540696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056383) (lf 1130522263792844822) (lf 2056383) (lf 2056383)) (node (lf 7449927719) (lf 114359276273686) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432583) (lf 819740898585133084) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174537) (lf 756691603112132638) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 140754334285892) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976937) (lf 134153707094086) (lf 7449976937) (lf 7449976937))) (node (node (lf 96217938927759) (lf 918834390481076278) (lf 96217938927759) (lf 96217938927759)) (node (lf 1360147563759878182) (lf 98967589650476) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 114362766901390) (lf 1153012773199069192) (lf 114362766901390) (lf 114362766901390)) (node (lf 2072701) (lf 7674737348549831868472) (lf 2072701) (lf 2072701))) (node (node (lf 47830836371463) (lf 7527046280379342618640) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424633258023) (lf 9298077847537477845046) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 9002947933666353479692) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 1153049061244076102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 104464276209814) (lf 918817891968155672) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094009373) (lf 16846028880) (lf 4094009373) (lf 4094009373)) (node (lf 860263) (lf 1153049058022850582) (lf 860263) (lf 860263))) (node (node (lf 11476770955) (lf 89620801388574) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335497) (lf 7896017198347805163550) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 1130537661385048152) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577880243) (lf 129757942218856) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224988445433233416) (lf 138549404860488) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11678351528) (lf 112161729380396) (lf 11678351528) (lf 11678351528)) (node (lf 16309182611) (lf 7969885227341442498568) (lf 16309182611) (lf 16309182611)) (node (lf 210014640652382) (lf 1153040264211398712) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118208171532423) (lf 9664266256) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752254075088) (lf 134149948997646) (lf 140752254075088) (lf 140752254075088)) (node (lf 3195187) (lf 9076897081329353392216) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617368583) (lf 783705504496336912) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 7895963154052764991516) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 21475369020) (lf 2097403) (lf 21475369020) (lf 21475369020)) (node (lf 16040943787) (lf 114360350015526) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 92363809120296) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611234443) (lf 6641602578033813061672) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 7969624018563054534664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974963) (lf 7969741127546529169444) (lf 974963) (lf 974963))) (node (node (lf 10134659219) (lf 6198790635077291409424) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 1135002771931070510) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 9076842994153359736840) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211529) (lf 8707755023276515573828) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 7895909108658213191704) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542185) (lf 1130534357481406472) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892547) (lf 127553281785876) (lf 1892547) (lf 1892547)) (lf 3473729))) (node (node (node (lf 1122313) (lf 83567178965016) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125358017388738) (lf 1130522266074546232) (lf 125358017388738) (lf 125358017388738)) (node (lf 139104127590573) (lf 135252279214136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046286980976582794) (lf 918829992434565166) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611234445) (lf 918826688061112360) (lf 11611234445) (lf 11611234445)) (node (lf 8117504253868195217548) (lf 127552476479496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913369) (lf 9003056033251550101540) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516071190661) (lf 9297861653864642740240) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 1135006070465953844) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 114358605185036) (lf 761931) (lf 761931)) (node (lf 3277079) (lf 1153049061109858372) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007049) (lf 756688304577249304) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717040857240) (lf 10403086356) (lf 101717040857240) (lf 101717040857240)) (node (lf 15906709733) (lf 8560181044298291658772) (lf 15906709733) (lf 15906709733)) (lf 3539273))))) (node (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 972878684850667656) (lf 6715389545532692463640) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499755) (lf 1130531059751780372) (lf 499755) (lf 499755)) (node (lf 15906676933) (lf 1153035863748902932) (lf 15906676933) (lf 15906676933))) (node (node (lf 13745036271621) (lf 10201096216) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875314855) (lf 1134992876326354972) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 1130538758749208632) (lf 1630279) (lf 1630279)) (node (lf 1135037413930401964) (lf 127556503011396) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 17043571204103) (lf 98960878886964) (lf 17043571204103) (lf 17043571204103)) (node (lf 15906218149) (lf 1134999473396187176) (lf 15906218149) (lf 15906218149)) (node (lf 14027415751) (lf 17180983304) (lf 14027415751) (lf 14027415751)) (node (lf 7852597337) (lf 7674737338654227218470) (lf 7852597337) (lf 7852597337))) (node (node (lf 810731505810817156) (lf 711647910793822224) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 138550545711156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 134149814779916) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 1153056757691367492) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 990878240020267148) (lf 9297969744653746339864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 16845668388) (lf 2056363) (lf 2056363)) (node (lf 16577798375) (lf 135249997512726) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001325701) (lf 918820090991370268) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112224777) (lf 774706002158518302) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 1130534361642156102) (lf 57730333745223) (lf 57730333745223)) (node (lf 202317522370640) (lf 129756331606096) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 11745222795) (lf 1135007172595253302) (lf 11745222795) (lf 11745222795)) (node (lf 11745419407) (lf 100067101294636) (lf 11745419407) (lf 11745419407)) (node (lf 5436448841) (lf 8707691939896383438856) (lf 5436448841) (lf 5436448841)) (node (lf 141304224653501) (lf 7969930289725995352120) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 87421443301523) (lf 95667175669776) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 117653516124224) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810589) (lf 82472901722126) (lf 1810589) (lf 1810589)) (node (lf 3260711) (lf 1153040265822011472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 9298077831044803428376) (lf 417827) (lf 417827)) (node (lf 16980091061) (lf 15838961772) (lf 16980091061) (lf 16980091061)) (node (lf 7047028777) (lf 114360215797796) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155085) (lf 918821190502998046) (lf 1155085) (lf 1155085)) (node (lf 128105521160357) (lf 963857187447767070) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679563) (lf 140753058881640) (lf 1679563) (lf 1679563)) (node (lf 7852564533) (lf 130857722298476) (lf 7852564533) (lf 7852564533))) (node (node (lf 9731956877) (lf 963882481382768716) (lf 9731956877) (lf 9731956877)) (node (lf 3691421747) (lf 98967723868206) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 7969930263337716285448) (lf 65426915254295) (lf 65426915254295)) (node (lf 3219847) (lf 1153049060304551992) (lf 3219847) (lf 3219847))) (node (node (lf 7896026202252887867526) (lf 138548129792016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 10402988040) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 1153022669206519822) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 1153052362060709992) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 1134986279256612880) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063557) (lf 7895981168451274506268) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 1130511269750145062) (lf 680003) (lf 680003)) (node (lf 7315693645) (lf 134151559610406) (lf 7315693645) (lf 7315693645))) (node (node (lf 112709673787525) (lf 94568939257900) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 783718698971414568) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 82472499068936) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986896951) (lf 9076626836764408348708) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 684626313029550096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 9298122879135705120814) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108004270018969750) (lf 1153055654153191432) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211535) (lf 8560226106682844512324) (lf 3211535) (lf 3211535))) (node (node (lf 10330573028832560988168) (lf 6641539518842936737816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 10403020812) (lf 3825639449) (lf 3825639449)) (node (lf 8929278100447367282850) (lf 17181081620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 1286299) (lf 94568200896536) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 140754333892628) (lf 1548467) (lf 1548467)) (node (lf 15369543845) (lf 1153049057888632852) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134926082057) (lf 734173611149213724) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 1134992876326420508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 1130517868833275972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960495) (lf 135253084520516) (lf 7449960495) (lf 7449960495))) (node (node (lf 9961376916589078724614) (lf 963869282075574307) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130303739076749) (lf 117659019165736) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 9002749773083725561864) (lf 14027382927) (lf 14027382927)) (node (lf 1693418338862825560) (lf 1153049059096592422) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 17044108140563) (lf 6641584550441164013584) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424645268) (lf 12214337590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 7231871351402665394188) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 9076734941847163109446) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 12349300792) (lf 4362575925) (lf 4362575925)) (node (lf 16040911047) (lf 9076536757075279380502) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 963859940924637212) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10920940896786378424328) (lf 9297933719155262193694) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874309) (lf 1130522267685158992) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986913395) (lf 17181573200) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745353871) (lf 548928) (lf 11745353871) (lf 11745353871)) (node (lf 16040452239) (lf 918828887084367916) (lf 16040452239) (lf 16040452239)) (node (lf 1513254010118275088) (lf 7674728314962298044424) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9445872513900345000124) (lf 9002947957855609290808) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171548823) (lf 819734301314039824) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 14362001472) (lf 135802505339063) (lf 135802505339063)) (node (lf 778327) (lf 101164599672846) (lf 778327) (lf 778327)) (node (lf 3244331) (lf 9003074071839315427408) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 711654507326717980) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 16846274670) (lf 12819292335) (lf 12819292335)) (node (lf 128108541542568) (lf 130852890460196) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 42333143965709) (lf 1134996726899245086) (lf 42333143965709) (lf 42333143965709)) (node (lf 128105521160329) (lf 1134993975838048286) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 140754334613612) (lf 1679437) (lf 1679437)) (node (lf 138554908754148) (lf 134156391448686) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940489) (lf 14362632278) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 918829986595995694) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415315) (lf 9076734907762302648328) (lf 135804250415315) (lf 135804250415315)) (node (lf 3326211) (lf 1153052358839484472) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 6420169582758764707864) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 1130511267736879112) (lf 3825655861) (lf 3825655861)) (node (lf 1892581) (lf 90169885884436) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 1153052362329145452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 774702701744513048) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 7895990175650529263644) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 1130533259983028262) (lf 1728707) (lf 1728707)) (node (lf 7315497005) (lf 108863999754296) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049477) (lf 963864889196724268) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 98967321215016) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 90169080578056) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805928259798) (lf 8560172045895129923620) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 29139004465157) (lf 5829873768000938803216) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740197) (lf 7896026217641687826484) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106505241) (lf 8559955859918876213260) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457297) (lf 1153035866970128452) (lf 3457297) (lf 3457297))) (node (node (lf 119307280507029) (lf 7526983234382605828120) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 882790748511567884) (lf 3825541145) (lf 3825541145)) (node (lf 7047258181) (lf 8560117993903508357140) (lf 7047258181) (lf 7047258181)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 1286173) (lf 783709902341521432) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 1130504671606538262) (lf 1564851) (lf 1564851)) (node (lf 7047274535) (lf 101165136543766) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869319544422404) (lf 783712101566103580) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 138548935098396) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 1130537660042870852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 127556637229126) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 100066497396790) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810471) (lf 810742495222071340) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681615) (lf 7674593206973476683784) (lf 16040681615) (lf 16040681615)) (node (lf 2072827) (lf 8560172056890246201400) (lf 2072827) (lf 2072827))) (node (node (lf 47832447000599) (lf 6641602564839673528336) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508519) (lf 963870381587365942) (lf 65424767508519) (lf 65424767508519)) (node (lf 1663131) (lf 7674674273965792755724) (lf 1663131) (lf 1663131)) (node (lf 3195173) (lf 9002983994349209714758) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 105014031999119) (lf 10201071640) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074925) (lf 13288824902) (lf 4094074925) (lf 4094074925)) (node (lf 15503777959) (lf 1153030366324899862) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 783715955963707422) (lf 1006739467) (lf 1006739467)) (node (lf 12416524455) (lf 810734798640676894) (lf 12416524455) (lf 12416524455)) (node (lf 57729259970569) (lf 140751448268880) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662547) (lf 134154915053656) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 1597512) (lf 44531361898509) (lf 44531361898509)) (node (lf 11745435793) (lf 11543314476) (lf 11745435793) (lf 11745435793)) (node (lf 14027432081) (lf 9002893888271801679880) (lf 14027432081) (lf 14027432081)) (node (lf 25636552814) (lf 8707836081472738623544) (lf 25636552814) (lf 25636552814))) (node (node (lf 100615985488019) (lf 79169669562384) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 1135019264605519944) (lf 135801968418967) (lf 135801968418967)) (node (lf 17248788697) (lf 127552879132686) (lf 17248788697) (lf 17248788697)) (node (lf 3408175) (lf 9076843038133824847960) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 55528894308389) (lf 9297870667660967264284) (lf 55528894308389) (lf 55528894308389)) (node (lf 175926223011896) (lf 16510050422) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040960235) (lf 101166210285606) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 92369916002344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251147) (lf 117658348077086) (lf 3020251147) (lf 3020251147)) (node (lf 59928551661581) (lf 140754334695542) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135041812513980596) (lf 17181868148) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 936828446616682632) (lf 1135024764781297750) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929043885775664726162) (lf 918829986596061230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415255) (lf 9002983960264349253640) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 702645109585575960) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772715033) (lf 1044920334828765192) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 108861583835156) (lf 1876131) (lf 1876131)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 810737553325326360) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 7896017197248293535772) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1130511270958104632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127639725) (lf 129754720993336) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6346382602072256233604) (lf 819750794189783086) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532865973856059404) (lf 7896026211044618059816) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 108860778528776) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805122822326) (lf 8560262117887677497380) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 99516339626131) (lf 702640711002193936) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 12080119860) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 101164465455116) (lf 14564384921) (lf 14564384921)) (node (lf 3277077) (lf 1153040265016705092) (lf 3277077) (lf 3277077))) (node (node (lf 101715094446217) (lf 6346436649659320827928) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107875993) (lf 1130538755796418572) (lf 101717107875993) (lf 101717107875993)) (node (lf 7852564549) (lf 7305793440084505690132) (lf 7852564549) (lf 7852564549)) (lf 3424585)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 10478164998020038606860) (lf 7895990173451506008088) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 1130531059885998102) (lf 1466539) (lf 1466539)) (node (lf 7986798663) (lf 118757322850326) (lf 7986798663) (lf 7986798663))) (node (node (lf 92918464454791) (lf 89620667170844) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999399) (lf 756691603649003550) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 1130517868967493702) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976913) (lf 135253218738246) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671497359) (lf 918834384642531382) (lf 10671497359) (lf 10671497359)) (node (lf 1360147563759878158) (lf 7896017206044386557996) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 130855844003982) (lf 7231952413996934955016) (lf 130855844003982) (lf 130855844003982)) (node (lf 1711436585663037500) (lf 7969885253729721565240) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47832447049751) (lf 94567664025616) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 117659958689846) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 8707836057283482812428) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 1153055658313941062) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 104464276209806) (lf 10201137176) (lf 104464276209806) (lf 104464276209806)) (node (lf 8389107757) (lf 14496784472) (lf 8389107757) (lf 8389107757)) (node (lf 860261) (lf 91270471270436) (lf 860261) (lf 860261))) (node (node (lf 13624254603) (lf 86866250719262) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 7527091324072197799966) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745161) (lf 1130538760896692312) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007157) (lf 130857453863016) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250851340) (lf 138546787188803) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11678351504) (lf 7896125292435443646508) (lf 11678351504) (lf 11678351504)) (node (lf 1089988771729391762) (lf 8560181037701221892104) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2105596) (lf 8707908139066776682552) (lf 2105596) (lf 2105596))) (node (node (lf 118209782210711) (lf 963849490866438160) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 9298122895628379537484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14765719760) (lf 135249460641806) (lf 14765719760) (lf 14765719760)) (node (lf 3375413) (lf 1153055659521900632) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 819734301515366416) (lf 4764852231) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 774704902110019612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475369016) (lf 747687708499165220) (lf 21475369016) (lf 21475369016)) (node (lf 9224444023324234301610) (lf 118758396592166) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 918826693899681832) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452171) (lf 774711499716657192) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 78074452492296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974951) (lf 8560036937906308562980) (lf 974951) (lf 974951))) (node (node (lf 12013707411) (lf 6346364587667236257808) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 112161863598126) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 1153049057083326472) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 9002902928456405270596) (lf 3293449) (lf 3293449))) (node (node (lf 48932092846101) (lf 9297861658262689251352) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 1130537656016338952) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892515) (lf 129752305074196) (lf 1892515) (lf 1892515)) (lf 3506497))) (node (node (node (lf 13745036271623) (lf 89620398735384) (lf 13745036271623) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 7896026204447548293148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112163408068740) (lf 1130531062167699512) (lf 112163408068740) (lf 112163408068740)) (node (lf 139104127393965) (lf 17181376568) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980775231620) (lf 918829986596020270) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15906218155) (lf 11274813480) (lf 15906218155) (lf 15906218155)) (node (lf 8707800064226900869260) (lf 129751499767816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913337) (lf 8560118003799113007142) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516339626117) (lf 6198817656675055681552) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 112162266251316) (lf 134702591025301) (lf 134702591025301)) (node (lf 761883) (lf 118756651761676) (lf 761883) (lf 761883)) (node (lf 3293463) (lf 8781713136357328388164) (lf 3293463) (lf 3293463))) (node (node (lf 828746454143238280) (lf 756688305114120216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 833265998702641304) (lf 1130494775867523092) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16443580645) (lf 1153030366190682132) (lf 16443580645) (lf 16443580645)) (lf 3391821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850651272) (lf 774702703086764056) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 1130533258775068692) (lf 417835) (lf 417835)) (node (lf 15906676901) (lf 8560262109091584475156) (lf 15906676901) (lf 15906676901))) (node (node (lf 22541666230281) (lf 963853888912908312) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059360903) (lf 918820090991411228) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504451858498) (lf 140754334187576) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1135037413527748780) (lf 129755526299716) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 25839664226311) (lf 918833290969448500) (lf 25839664226311) (lf 25839664226311)) (node (lf 12684992653) (lf 112161460944936) (lf 12684992653) (lf 12684992653)) (node (lf 16040730827) (lf 6125057697579801018376) (lf 16040730827) (lf 16040730827)) (node (lf 7852597305) (lf 1153030367398641702) (lf 7852597305) (lf 7852597305))) (node (node (lf 810733704834072708) (lf 86871082516496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 9298122882434240004148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 135249326424076) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 7969930297422576746566) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873428) (lf 819738699360550936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 11141341222) (lf 2056347) (lf 2056347)) (node (lf 15638257863) (lf 17181098006) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001391241) (lf 10940022812) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 7527046288075924013086) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 1130537660177088582) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317522337872) (lf 130855843250256) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 96217938911367) (lf 10939334720) (lf 96217938911367) (lf 96217938911367)) (node (lf 16040452263) (lf 7896026213243641315372) (lf 16040452263) (lf 16040452263)) (node (lf 44535388905489) (lf 9076626821371245559816) (lf 44535388905489) (lf 44535388905489)) (node (lf 141304224522429) (lf 8560226100085774745656) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 100615582834835) (lf 810727102596153360) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669491) (lf 138546787188800) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353229) (lf 1153003977508569102) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 9003056057440805912656) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 117657945423896) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 16846258284) (lf 12684992669) (lf 12684992669)) (node (lf 15638249700) (lf 118758262374436) (lf 15638249700) (lf 15638249700))) (node (node (lf 24740152582149) (lf 10940039198) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416524425) (lf 918821190503039006) (lf 12416524425) (lf 12416524425)) (node (lf 13758980235) (lf 140754334580840) (lf 13758980235) (lf 13758980235)) (node (lf 13724936101522781798452) (lf 134156257230956) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956873) (lf 963882476215304259) (lf 9731956873) (lf 9731956873)) (node (lf 3557187603) (lf 7896017207143898185774) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 8560226073697495678984) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 8781713129760258621496) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900678) (lf 5829873772398985314328) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 16845438984) (lf 35737953558581) (lf 35737953558581)) (node (lf 827427) (lf 1153040261392826382) (lf 827427) (lf 827427)) (node (lf 3424567) (lf 9076897090125446414440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 734172511369134104) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 6641611578635998052380) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 1130512369261789222) (lf 1614019) (lf 1614019)) (node (lf 7315693613) (lf 135251071254566) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 94562832375852) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403964965) (lf 6715425583125804515368) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 6124994647185017716744) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 1153022670682914852) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 7526956208386795044880) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 819754092523339828) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 1153056753664835592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244303) (lf 8707800059272789360708) (lf 3244303) (lf 3244303))) (node (node (lf 10330573028832560971784) (lf 6715326495137909162008) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 16845471756) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 8560027921910960783380) (lf 1876069) (lf 1876069)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 1302683) (lf 9297933715856727310360) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 10403102742) (lf 1548459) (lf 1548459)) (node (lf 1892455) (lf 1153055654958497812) (lf 1892455) (lf 1892455))) (node (node (lf 79790579942186610048679940) (lf 756694358065217564) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 112160655638556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 1130522266879852612) (lf 15503909063) (lf 15503909063)) (node (lf 909415) (lf 17181474884) (lf 909415) (lf 909415))) (node (node (lf 9961448974183116652550) (lf 963869287243235380) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 138549740404776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730767) (lf 1153011673687425032) (lf 16040730767) (lf 16040730767)) (node (lf 1693418338862825528) (lf 7305793459875714990136) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47830433718291) (lf 6715371526736136437776) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 963870381587300406) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 7305658327697637818380) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 1153035867104346182) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 1288046537603203086) (lf 9297978751853001097240) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362575917) (lf 16845832248) (lf 4362575917) (lf 4362575917)) (node (lf 16040911015) (lf 7305658333195195957270) (lf 16040911015) (lf 16040911015))) (node (node (lf 756688309476966532) (lf 963856087936163868) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11342766245) (lf 783713200876404766) (lf 11342766245) (lf 11342766245)) (node (lf 44535120437257) (lf 1130531063778312272) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679219) (lf 127557845188696) (lf 7852679219) (lf 7852679219))) (node (node (lf 6420178585566483398790) (lf 138549404860480) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 11543248940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712333) (lf 7969876220142187741192) (lf 1712333) (lf 1712333)) (node (lf 9445872513899808129212) (lf 9076734934150581715000) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615582834823) (lf 819734301850910736) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 16912449600) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054815) (lf 108861181181966) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 1153051260938453072) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 7526983236581629083676) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 16375832692) (lf 12819292319) (lf 12819292319)) (node (lf 15638249640) (lf 134151425392676) (lf 15638249640) (lf 15638249640))) (node (node (lf 42334217707533) (lf 774711505823563816) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560118005452542083208) (lf 112160789856286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 1130537662861443182) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135041812513980596) (lf 135255903092846) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 114908697043081) (lf 14362001475) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 11677466670) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 1153035862943596552) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 9076897063737167347768) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 6641530511643681980440) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 1130512367248523272) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 91269397528596) (lf 1925349) (lf 1925349)) (node (lf 3473723) (lf 1153055660864077932) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208351879) (lf 774708756306296856) (lf 11208351879) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 810733699665920028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1130537658029604902) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 114361557975096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093893) (lf 1135001675037114412) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068316684945203691532) (lf 819747495453573160) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724033677) (lf 91268592222216) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805928259766) (lf 1153029267752779812) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10182836929063844724740) (lf 6420169578360718196752) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 9297978767246163886132) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 82472767504396) (lf 5973401625) (lf 5973401625)) (node (lf 3490065) (lf 8560262135479863541828) (lf 3490065) (lf 3490065))) (node (node (lf 101715094462601) (lf 86871619387416) (lf 101715094462601) (lf 101715094462601)) (node (lf 94298575369917379513745432) (lf 936833944040112140) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 7047258149) (lf 9002839851673342902292) (lf 7047258149) (lf 7047258149)) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 10478020865789331144716) (lf 783709902878392344) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564843) (lf 1130511268676403222) (lf 1564843) (lf 1564843)) (node (lf 7986864231) (lf 107762206408726) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605869320014209030) (lf 810737553593761820) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 6641584558137745408030) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 1130538759554515012) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 129755660517446) (lf 16040911023) (lf 16040911023))) (node (node (lf 87420906365063) (lf 100066497462326) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 810742495758942252) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 8560036922513145774088) (lf 16040648847) (lf 16040648847)) (node (lf 2056435) (lf 8707746009480191049784) (lf 2056435) (lf 2056435))) (node (node (lf 30238650327059) (lf 774698305040252944) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508503) (lf 112162400469046) (lf 65424767508503) (lf 65424767508503)) (node (lf 1126020867216195738) (lf 8707691942095406694412) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3227941) (lf 1153040265150922822) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 855771350710796430) (lf 963853888912883736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074909) (lf 16845946950) (lf 4094074909) (lf 4094074909)) (node (lf 9076870068535266164902) (lf 1153035863883120662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 810737553727979550) (lf 2885787659) (lf 2885787659)) (node (lf 11342766217) (lf 7527082316872943042590) (lf 11342766217) (lf 11342766217)) (node (lf 57730333810761) (lf 1130531064315183192) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443662515) (lf 135254426697816) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 117653516124227) (lf 44531361898505) (lf 44531361898505)) (node (lf 11611218065) (lf 963864884029227052) (lf 11611218065) (lf 11611218065)) (node (lf 16309215443) (lf 1153029265873731592) (lf 16309215443) (lf 16309215443)) (node (lf 25636552798) (lf 9002983986652628320312) (lf 25636552798) (lf 25636552798))) (node (node (lf 118208171532435) (lf 9664200720) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 14362001480) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248788689) (lf 129751902421006) (lf 17248788689) (lf 17248788689)) (node (lf 3457327) (lf 1153049062452035672) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 734172510832263184) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 756690504137375772) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223011896) (lf 16846340214) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906726059) (lf 107763280150566) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 92363808899107) (lf 86321394720907) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 138549069316126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 76974940848136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554908639412) (lf 17181884534) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1204243) (lf 5756068777307456864272) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 11677532206) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 1153040260990173192) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 7969885260326791331908) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846103) (lf 7526974227183351070744) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655849) (lf 1130531058946473992) (lf 3825655849) (lf 3825655849)) (node (lf 1925351) (lf 114359142055956) (lf 1925351) (lf 1925351)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 819744752580083736) (lf 13356032135) (lf 13356032135)) (node (lf 30239724216359) (lf 819740898920677404) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 1130512370469748792) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307900154029) (lf 130854232637496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7526974222789667537028) (lf 95668450885678) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068532865973856010252) (lf 9297978760649094119464) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 114358336749576) (lf 130305886822541) (lf 130305886822541)) (node (lf 1112522164304265398) (lf 9076770951952484466724) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86321931657349) (lf 702640711539064848) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 963869282075672628) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564376728) (lf 107761535320076) (lf 14564376728) (lf 14564376728)) (node (lf 3162391) (lf 9003056050843736145988) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 6641584554839210524696) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973658265) (lf 10403037198) (lf 101716973658265) (lf 101716973658265)) (node (lf 7852564517) (lf 7674728321559367811092) (lf 7852564517) (lf 7852564517)) (lf 3457353)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 103914386137229) (lf 9297942723055982067736) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466523) (lf 1130537656955863062) (lf 1466523) (lf 1466523)) (node (lf 7986798631) (lf 127553416003606) (lf 7986798631) (lf 7986798631))) (node (node (lf 92919001325703) (lf 89620667236380) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241161) (lf 7527028273677414498334) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 1130522267014070342) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944145) (lf 17181491270) (lf 7449944145) (lf 7449944145))) (node (node (lf 11745239183) (lf 12215148598) (lf 11745239183) (lf 11745239183)) (node (lf 11745452199) (lf 9297969755648862617644) (lf 11745452199) (lf 11745452199)) (node (lf 130855843971214) (lf 7305739390291907379208) (lf 130855843971214) (lf 130855843971214)) (node (lf 1711436585662906428) (lf 8560181064089500958776) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 84022336846697872777953286) (lf 6715398548333900709904) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512781245968695334) (lf 9298122883533751631926) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389369885) (lf 9076770938758344933388) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 1153056757825585222) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 1134990677303164952) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 16846094424) (lf 8389107741) (lf 8389107741)) (node (lf 860233) (lf 101166076067876) (lf 860233) (lf 860233))) (node (node (lf 11476787339) (lf 89620801454110) (lf 11476787339) (lf 11476787339)) (node (lf 12416524453) (lf 86866250956830) (lf 12416524453) (lf 12416524453)) (node (lf 99135754527527676485877828) (lf 1130533264412213352) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852679221) (lf 134155988795496) (lf 7852679221) (lf 7852679221))) (node (node (lf 1225023080250851336) (lf 13691543628) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11678318736) (lf 117659287601196) (lf 11678318736) (lf 11678318736)) (node (lf 1761367) (lf 8707754990291166740488) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 8781695115361749106744) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 1134986279256653840) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 138552827412566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17181671640) (lf 17181032462) (lf 17181671640) (lf 17181671640)) (node (lf 3391797) (lf 1153056759033544792) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617434119) (lf 89619861864464) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 774704902646890524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 828752501791981604) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 127554489745446) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 1134999476013858856) (lf 112710479093899) (lf 112710479093899)) (node (lf 15772016811) (lf 7527046293573482151976) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 1152999579059339272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974935) (lf 9002758795676143108132) (lf 974935) (lf 974935))) (node (node (lf 14161191059) (lf 6420151563962208682000) (lf 14161191059) (lf 14161191059)) (node (lf 64325524332597) (lf 7896125293534955274286) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108004270019068102) (lf 9003074032256896827400) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326217) (lf 9076689904751377694788) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846089) (lf 6198817661073102192664) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 1130538755527983112) (lf 4362543157) (lf 4362543157)) (node (lf 1990891) (lf 130851816718356) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 22541129293831) (lf 83567716098072) (lf 22541129293831) (lf 22541129293831)) (node (lf 88859811120685952352403462) (lf 85766739329052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 1130533261190987832) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1135037413930598604) (lf 108864805060676) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7527046286980976582788) (lf 11678277678) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739125901) (lf 918826688061177896) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 130851011411976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986815065) (lf 1153022670817132582) (lf 7986815065) (lf 7986815065))) (node (node (lf 6641530511650192507012) (lf 6420178585559972954128) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 7896125296833490157620) (lf 134702859460757) (lf 134702859460757)) (node (lf 778315) (lf 127552744914956) (lf 778315) (lf 778315)) (node (lf 3424537) (lf 9003074065242245660740) (lf 3424537) (lf 3424537))) (node (node (lf 972861642219094152) (lf 7527028270378879615000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717040758936) (lf 1130504671472320532) (lf 101717040758936) (lf 101717040758936)) (node (lf 15638241477) (lf 7969930269934786052116) (lf 15638241477) (lf 15638241477)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p28374 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37440ed8e70838f07640ef8dd88387071c00a81c2a2030f6c87c50ffa1fe440472482a11ce5440615282a71c7d43fe67d8cf1054633b287eced51ca60d9c6f250fb848e010c13543c987c20f241ed8a26a1f30fb41f48a228daf131428d46d18da2376473881cf1c391b463688dd103ae3722368c1dd03a23852343c6d70ba21b42342c6870b9e1a1287bc8430f6320943d850f58d862eba879c2d3063943c632a8698a1df02e407a50ed8d661b3a11ec411081608f2875c123004143a61d683a708510a4622784510521439e22683b8a1cb056c0e050e38b9a43862e78698a1bf3c9c795869b1e513fde7fb831c84bb08fc01782ed04b943760ad8184a1b702e409746f5817203e2378c6f10bb21bd2811c20f2046165a86cc24921af18cc14850d58b0e14623e8c85508121f843e850d38742434642787c790661f1a241c4670c12120a831c45120c5433e37786ed076e15821d9c3b30ac108a61068228a19b02e407b50cb84960b6c01050b380ae42ca3f5c39504f91d063ac87410fd612227ddc0170bc93d3e310848988c2122223dc46708f50cae19586989e733d3c38387051e713d3e7a7870b1f75432623080630915431e23390c69057206c41550c7807e120a862c34b0851430e1c58400a1831bf437d8f32a17f01240c050bd8f3e1d6285dc1630a9e14f285cc2bb0c5e01a414650b793561b0c4e247958f2a42d641c875a9007427440150b388c2122404990b18fd620dc3ac50af88ce42b601f8480a157179438b86b90b2d42a6391873ca14f188c32450a587b20fac5c450a3800e1e4c41b873ea14308fc8298260906310c422c47518ea220c284fc4330e3911d622f84749ad700bc01b8d6a890f1184243509d906e1faa84dc58b0b2a13ea84cc39515e1425e11f825ca12b019c055509380d6146a7f6c7171fd9424662a8c3d0dfe3102840c45f0bda12b423a47638ec61e5a802c4c509f53fb635a85969b630d842f7803304bd03fe0ad818081f703ec00580fe8e67113c802466f84160644118457b8dbe1cca270c43d0cde1c8211dc20f0475136e26d857b09c11cbe2cd86691fd906262d3872e83071c54396872f0d66180c2f240b3830600340c440b1816600240584daf80ce02c26d5c04908f91d1629c850d0ac11d0e00387450e85139605e84e501f11dfe419877e810317fc23d407d80a6015402b8051009e01f46d78e191cb20c94124908f1d2a02043198e9d0e0239b415a83af051102068478e95049242441488e6d076e1c0474e407f8bde097203ec13900a6014403e8e1b0a1a369203ec13900aa0144027807d1b62396c1928635211e41848488ea3076e39bc3808eaa80fb01fc03e808100aa01440278dab0c6a41c484890810a1a423c8498db4a10318d48489071064a4204849cdb30e1636b2848c249212141c62349070a103092431a83251b6a0ae4840908aa1230ad41d7828ea1034204147508f849218a415c828ca11b0d4c214508b88d2189c24a508986960eea843c43308b542160248184a1070b8c19e5081836627f23e4c81b0f9136ae2868daaa0ff13ac2cb507d88ce120283dc60509e6120a3b9c8390ee541e628285590b2d41de306804b08fd1f9e40587e6a0eb20e43ca5073878e27da838c553092941be0ae84288f3b1544379474f8e9e1e72061c21301850c7e191831f085141b62d084c50a5e13ea835c01b039141a61248290a0cf056c0df4fdb8b4a3f6a832c50f0a2e3a42831c20f025a08f2830c2490c6a0a423b1c82d0ec51dd640d8774903320b440c505f8d661b3282ec5a109f5416e2d1844520b31c54397505790721f9282ac635051d1ebe41f87ae900b2034402504f841a413a829c7e710161e6a828c5a70a01201e3f28839100d3f762d48fdca09f16ac2258228a09b1b0c21c871ea0971954340504990461a92823c6250c8d41162e686ee8ca3194438287071ce1194673987091d5d193e32785cd0ca1410e73c8eb50e163afa3c4c7891089410631586ee90931a9c411c849109620723a9c7531045407e21d901ea07f3f8c41d503d907a40ae21b902aa0770f0c81cc41d065d40de0778228a06b092c1268428a0671bf437d8e70a0631c54224867d0e6140be37d86f91d5d40b614c8e50a057167c361871ea0531d4c3b6813ca04f1f5c3c2c83f0f09409680984568edf1f7409e87558eaa1dba811c16304751efe41f87bea04311ac23685969fd73fac354501f8b3e19ac390501d8696406a546c43308622a3280dc2d9088210a280cc2090b3e086a80bc16703c540561ef86c308ae1c74809c83d0fad40462218179044d403e114822508860612806c4070741402e1a283a0a0130fd410250078b3e1c7a802c20f035608ea801c609090140063c9879f906e1e7a7ffcfdf08b93ff63ea84569ff721543efc4570eaf1d5c3ef480f8e82203c2e54ff79fee1ce27fcc3f5013e06bc1024ff790a21ede41287b69feb0c7440e87b390961eca7f9c15b00413fc6107823c9fdf09941674fed8d4a1c847f5c81f107b20fc41e4fe98416116c1198fe78faa1e2e425878a9fcb214c3c8c80d0f213f8e42588489fc3116c7efc84910961f527eec20d01e63f6e22382289fb310c4104845b01961f7410e87898eaa1e227ebc13d1fab1e1441f876a844f0834113465d87a21172211c65d0846165a7e9c4c90a31) (q (ReplayFast.packedGroup 6 0x410c77884a11de944563f987a904f5433e8e285bc9def147c76dc3270c5e0a326e0cdc11de2125c7754dc18956127c77447759db60a7441f40078eea001a41fcdc11dea3b6c77b805b107e0262860c1c1038a113c7f8483f8c2a016c3d387f1107e3bc42508488a08712dc24f8ef2a06f18d424a500f82161d0a425d1bd0b7920fe8c987011ded20e60e8916e906f40848d348338c66433a147c2b5051d20b6106900e904b186489c44238e32108a328c6512085205e23391ce902b01948e1481383f244aa406c6232321171e02f85c6901717ec89f480988ce446a400c46122291ffe031917c8ffb1be4860407f847e01fa2bdc5ad0af5086e104821a845f082c1174233841608ca3f0c5a9206d096e11f825a84c308fc1304259847e096212fc23f04bd0876104821c842f082410b421984120862239c45f08e511e622f84788463082c118427f848209fa13cc24104f1122e230848a84f7090413d448d88c2123223bc4b108ed1dc63f087708b0720342c147f9901a20023e9c80d0ff11e0640687808e9b1f4c3a6475f8fa61d7a3a5c80b0e951fc640587f08efb202c3be47f7904a1ffa3fac8250fed1eae41287aa8edb20943b647cf90661fd23e0c8330f811d2641f87488f9b20fc3fe47c390961f0a16bc82d05ad0d2641c83488e7f20dc39f45cb902e172a3ddc8150b951eb640985ca8b0720242c144098f9e10223a4c7cd08110d263dd834885af1eb416b40078e92001a3a3c747000d1cfe39f80068e971d2c003474d8e9a001a890c7230c0644828afc05d22bd44b60fc912ca3a316942de510783f6441a89ec06322790f0623483c08523092414850b9849242e212ec5f304b942ee23690ba9e9f018c7a74d6b806635aa0c4c715031136c61518db09b57119c6d5507b88ce41ea040c467010141c603a90709fb708347ed416584220592170c24b05c10a36124828c851709241454223841a088a112c20d044908ae106822a84e7091c1394271848e09c2136c24704d909be123826e85130924144447d88ce11f2396c7150e591cae38a872a892b11a424a4355849a0d5229ec46d0a7909ae123826a8473083c11c4237841e08da398c7150e61401e21f900688ff119c23f51938c62464a847c06f211d418603b9060a0ef119c83b50318b4e40c28e7c4ef08fd473637089729b5f0adc0a38daea39706940105055857641528e4c3730851471e0348249056e0c9414651c58b0e14728e1c2c7028e02a28e0c147226111de01a8476a37f11a42a883c0a37b161c28d44f58c0a13d280ec44d20391ea63e987a8a2db0a748b651bb8b0a157a8dcc3a5085146de26284fea36b18ac37651b3807e444a8d8c6551fa5440e0a68307220546be2c68566a35b131428c428f84920a3c14683a5063d4536124914c88ef117c2f68476a3570ad482a51a9a04e11528cac4612329469e7f6859702c614f28d2c15f0b2d468e120831704f5468622f847684fb090413e516d848218548b6519f888a10a28cec2b5075e0ffa89cc24122be0c5c89c47418c261d0286bc13301250ede0398249076e435a8a4c6032291466e3098488a0ab092482a5199804e076c04a5197824a00828cac543091541561d79054a29b18cc8a6518b83ea462a8b1c07522c5464e23480750aba125240dc05f10354646165864aa31f0b2c327518d83ee462e01d80aea28317fc8a0448188ce011424047cb90961f2c2045189839615da8c3c62722094616220838a86730c4419c51838d661bb28c0c5fb012d45fe2228382a2fb0e4c89e517b83ee45e601d80aaa26b018c89a913ca2ef092482a517583d202ba89ad1350f5145ce2fe90a6a2e317f48a9c6250c911f963f2883900c6454a8b7c03502b211dc0d187e30eef20dc3bb45c78b8e17148b6c39304f945ae2c6855e89eb119c02284f486df0ddc1b78428a26f015c89b8094a2d3131428e4099848202621d3c3a7075a0c1a8b3c53f0de145960ac81a2a2c7189c838508f864a423a894d1290fe113d627b847e89d313d42748596a2c3155c2cb515f8c3212228aec5a30719204641c88110b95456e124828ea2b3189c8abc5ff0c9945561be86d2a2a71fb47a75151a26e02428a7c01b01f91fae12080550133187c3f540978caa1a0a000c097000202628a6c3b1051d452e22f802b08ed45062339140a23f447c33f51498d661c8c36650b5a16a1f928a3c21f030d4516015911ca287090430f839d04f945060248480a27f0ae4324513d8482188413e513b871e14fc37951398fe244a413d51378ebe44d63e987f31e9d44ce193908ea26307ec16380b0a007002400c9002860f0c1c17d8428a25f415c3f6512d80120054895c37d030944a640587a6a24f18ac82091258bbe1a62891c30b09ee03e22a7c54f0b2d4486340911f8bbe1b3288ec45f0bea11da856c4692159446e35986090bc9446630490aea22f119c801400380a6068c0018094a2130e7488451158c3a151c245475d90161d72889c1f100ce02ba1e0c63100d612521dfc3bf082a0f02888c5fd0c9936c611f8db0a2130904884510f8f461d9e4168766a21b003400481bea21700240e051098c2a017c13e481b848205640e7839304fa068c3d2877b90361dea883c2cd01610e3629985bc87130e342068388a0ab01dc82a51058bfe191a881c0390152004c07c41c7838e) (ReplayFast.packedGroup 6 0xd2c8cf524582ba0d5232dc65b085101f62f780290eb61d6483a879f00fe097c3e2843505a64912000c09500fa0002922c61500aa1f1413e834508130c743db8408a47b14a491e5243826242ca920c601214d403e01384b323411726021826e833f1d643bb879f0eb60904904839302b2172413c900f033d48fe1b08258a47b1f9423a42c5808e0b1235bc6b706a9451e0209146a3f3183402591f8a477011c305838104e148e6022847c8cb7196c17052378056025291ac5df0b9e1b4a86bc02500a2435a919c553206d48c615f837b04e148be306804b20f948b6282922b8a96165a8b6c04522d948a60e68094a44f0ad41a048178bfe205a912c049222d205e0228816a447144c2cb42c5858a1804910c37904e1486e1b1921aa43f17f4323521d8bf211d290dc5f704bd3b862fc8ee0a433186401281392165485e30d827aa42b21fc3ac521380ee0a3a85ec61b00aa04dc18b8093217a09ea908c0b5062e043a1bac301051e1734138826f06da0be418f842907520a22180c30106ea09aa907c635051948360128133216301448af90b101211d8603480ae8e7f1cfc3b080d4a41707c484a520980be0e4c13e5207869611341de464d8c4e1932902c0eb09f9480e300826ea40317fc85651ff8fd21d3c12f51fd90fe1e4a8fdc6230c8d47e68ad828d04e2407413751f78c1a09c28fac7d10e6947ce306826ea3e326f428f51ef807e11f28f6c30304dd47ae03381ef015147a63a687f30919479e83a83cd04bd479683a825ea39f01ac05651c3807e02b28cac179088616a4113516d89de11f23e2c615053e09ea1adc75b0eb241d43cf825f212e09ec13e843506b60b4c3a487c50741140e02a829f233113f627e85870a0511ce01a8472833f05640e7819e9c2301848ca42ff85fe195c708508186960e0a77bc63305190b7e16f85e49deb163428e4eed8b2a146a715c5d70cfd384605d82e09007188c1b2452d9e9e200c2964937a37a16ea45ec05f22d921fe84e8f4e8eeb168427c4135826a01a43ba90371ded1dd615b8134831f00c48404135a31e04d20abc195091504d66d48157026a1dd40c788bd10fe190472448bd82ae38420c7c18f0eea055c16382931c22390c71e8ef51c7d063e3ba813502ae391403591d71dda02c40578131004600fc01c803b031d21fe8e190b9239d063e11c8e1100b221fc49b8acb1182063c45e80b51ae124de02c8e491c7a06340c98d711c82090449b80b51c5521fe02c887f1c7a35c472691eb016a0c5c8f1c765021d473e4fe8b0303262a728e1c9fd160606545784eed858e0f04776512988160f0a3a3c747021d3bc601f8e2d8bfe11fa3bac1350aee3914778806b211644a209ad1c31c5a1dd409a8157231e00e48e7814d23ab01a415b80aca39f07ec8f351c39c5a212a85cc44f046d3bd61c991349c5b01ac1e0908b1c5a07ec776d1c31c7d3bae1a681649c5b01ac84583c1239d1dd672287751c5a3bac7224ee98c4a460a3bac775026a00e436b847c9c530d440b24775826a00e48ea41359ae239140ab91e30eea07ec77681351c52390426891bd200a2ec2715cee9210138a603583c1211640dc1df8e291c7e39247158e3c917b043445e87469ddb38b4775ce43092e3902716c06b211639042568e488e8f1d9c3a347758eea36a26e0d12f09151dd6722877523ba478c6e081571c8647a45db49bd856e01a476d47759c5a07d472281350eea478c6e081570a3e26f471f80a701363b6c8f28e3c9c5b055c8f187750402055c28f8eeb064e42e23bad1e302ae01ac1e090370ee938ae1c9829d15e2029c4d74e299c5638a43808e2c8eeb3bac0fa87749dd7384472380591c9237347208d711c7a11dc0ac802d08be02d41208ee89b833704035908b1dda3bac2568ef4a3d7016c1208dcd1ae238440ac802d016a1d0a4dec9bd1c8647a672385431c21478e8ef91e2a3cf38f471f91e5a3ca0e4c70851e5a3ca0a7472451e5a26a390a8f1c03f237a41f423e91e18c0a46da8efc03f23ab01ac8ea51dd80d6422a8d3c6230a3d40ee2ff907c9de7203428f44c7898e030a772c44d20753b86268847482af055c77243658bf6192a0abc36502ae00e47708e4486cb019c1b2908b02ae00fc0068e451b8207c48604ee98e7e1f8a1b2c3651dcb019c0ab800d21810d967228157001a00fc01c83651dc302844dd81359b5204d46b84775a34e3b921b2c0671dda0d948c99037218207bc0f88ee10eea3bd21b2c3651de612b47744eed896e12ac77651dba0ae46828ecc78b0461475e3168494a3ab12542e6907c82af055c03391d5015e07bc71f51d5858e38fa8e7ce491c8e1bfc72851299c9212dc7234ee59dc23b9437f8ee2a22b44a489e508189a242021b2c4a1092e3bb20abc0671c8a055c057911303d2469c845851f1de2188c3258dcd078a17f41c48e4f06ca2de20abc2cb02ad20fe88a8f4e82af20fc03391a703e202ac8e78156a3a7181423f415780ce0adc0a68da92182390c71e8d7100ba055c0ad846104823d3c05a8dcd0fda00b43a151cfa326470e72487011ca1469e723870b1c9145f60ad90c0907f20fc0f88576a2df163428d483f907e3912778ce47093e390a41fc29305960adc7789193107e12dc724513f88160eea89cc0d7004144ae2d284430451446e2d28224a087043c887827a9de3))) (q (q (ReplayFast.packedGroup 6 0x4874266911ea61f00dc2fc90969f7700647dd505388ea414c84b483f8c4220fa926c7930eee068a8a6c5ed08e909860218260a123011c95c4c6180924c9a62fc11f00820552405c80b1789317662e8c610526317c30383050c9e0a4c620829f054e309c616914d261e315437c8c4e98bf317c6304c5d98c20a4c00492b918b931860088bc498bf0a4c62ec80b2696493462f82a10536317262fcc61052e317a405cc23054a310233bc60508f50c360d9820084c3181c186826e802319dc0088c270c52202a008c011185a0a4c14a82609007200c151829d18b9200e62f829918c119de0088293185a3104151826080230a4c00881fb0cee200c8a69091249b17ec996480390060a4c327467785260194034806b0cee200e149935d04c3098461146778b2a200c2904261807a4ae2008c29326b6008c01f803d007200ec00885cf0bae4d0c17186770cea2f946118c310bf24d6461c924d04c21e6c3f3818f0c963102926cbfb06ae0d9c9268c4ea6874d6c01c803b007a00fc14993590b2a162c27d86850822107c5f28c2318622fec61c84d118b21c8c1c59343189d4d660a980b0a18717ec3264011a6b24d6c01c803b007a00fc14985950b16054c27d80110b9a19fc86187230b81430e208841f218500469ad803b007a0a4c208841f0022180c86140118822107c33f90c3001e00449838400a6b70a4c057806b102a4d6c776535d984e0a64620535b82a64d6614980b0a5730c1495c53578b7241629aad0b5233148c63059230a6a71804161864aa6a3203429047958f2a36c24d4c99501a626a29a7c60908f54d36800909689131274244534b8592193a9a4c14f007202b29a3c2110426092403b8020a68b0a5c049534386ce2df2997c06b007e4cbc2ea847ea6830ebc144533f862e186c821533d8b6208ca99dc13917c94ce62cf843f0e414cde7f38458a41f01dc90753358f621f6a999c5b125123f94337521989464862003c00702dd4cc6310881aa63f181401f931ea62f4c5c618532f8422084c233803f004125de4dc897701a62662996c6290c9149762d8925c8ec717ec34185d70c8d03563b180d4a5cf011c97353238c0a4c8a995c60509da025a994c05709154c9e108820d03014c96302931ea64713b423d53218422083c2a981c0a63f13b423f531d8536077c04a531b8422106420f820f038207240f983ba94bf266452f80cd16654c6602981cd011d4c5e61a849b18814c5626a84b508e94c4e3119104a62311d485a8092a2cb14fc1c78053039a4592645c62905192fbe2a883bc97db2fbc26984cf17d92fbe5f784d5191547e631a807723f14c3e1bd826ca61b034c10e530ba09e010496e5309836e06ec01052e787024b9a983c6c90d961792982c44f037a08ea981c5d90b9a1b4a980c44f035608da97fc1ad04714bf60d6823a85ef1824912907d01de08aa179c2f7080a0bca97dcfe30f164afc1198689020214828d7d1af0a414be621d80cb04394bde7b28d47093a3e2268fc497095e347a97ac4af095a3572979cf6d1a6e12ec7bd52f18b4a15dc1c652ef8232124428f52eda456146a975c44b0e594a962d592a4a5bb16ac96e52e9885e4a9a973c60b04e54b962488520a577110c95d52e385020efa422c8450e412da61ef83d316d14b862d29010a5bf03a482752dd8896089a0c4c44b0312413a96dc6e1171106262788188a5b3115c96bcfdf0e6d4b560748224a5a718cc14552d18d862ee2967c53902c94b3624886d6a59700ec05652c98c822c12963c06f05114b162d1926aa587464c81b83baa5831a4c95fc5b10e714af626580c2a57705e411152b98c0e09ba95bc11f22d144962ec9124a56b166c39052b38b4a0e32958c6b90a794346868873aa55f169493552ad80e60a223dcc7910f714aae3498734a553182c3038730a54f0b4c17a52a588964162270c59b09c14a8e26284f8a543124c28f529589964a5294fc28721cd49ee3a587baa4c316b493d5251a0921a942bf9261103d039e22380e7044605c40bb92510b0e026c01090cb253b051c061529781c64a5a94dc26307054a663498738a52f03640105295822a030a949c5350b794a4639e85c2a51f181483e48458b062112946d0250e3d4a2e36c818b077d4a262d89252a50f115c942d0130e414a0e2d1872c8ff31fe426b52818b4a3f6c113804101ba05c401047c188721f0293fc62f051549f62d282269083111c42048358eae20d293dc6df0e6d21062d292508f830dac3e088410e3d49e632086a8a4ef413c2d5830b20b149d63a986a6a4e7039c8275271891e1792937c5330b8549b63708b94a4d714cc2e052698aea16fa933c5750b7949963499048a4c715d424881b10ac941268248738a4c31f3426e525f8f6e0c6a08dc4510235497639b8fe50465496e7f686d2a21b443488952598e22495e3a8884ea4ab1b9c39b52538dc21cda26cd25309b1046e08d8ff0a4a71fdc3c34805900a214a3fcc7f9108949460738228a49f01248e9524d8c061b3c2ef867e9b43011c1354d9d83161b641de4d979b2e36743848da09c5f16941144d138eda1e3a674c44d23720cba673ce2f19d2018c0308ce699d338bc689805f19d138be029805500ae38ba925c03d04dd492601b921b20a64472110c041030e083411085969fe701b47f952478c4209ea8cfc6d30d9a) (ReplayFast.packedGroup 6 0x3f9ca0644c785ba037c26342e785ce1c72a3acffb0e714af616e92bca8e71d4c35150f7a1ee1c72a38c38328ca09baa37c6070d011cee373873a83731a5434b85e4836b06e40da8020a76f1c5c9db546d99f633bc14c8ceca5d34ba4a3448058d6641143664549900a1522a35c5390b2d51a6217845aa8cf1f549bc43198f161ecc1178319031609d41dc478d8f1a1dfc0f152718a3a147c26492708b9351942e483829b3b16c43c58fe31b3951961c1860b070d518e098833ca8c31b642b3545f889e0eea9cec34b27395176084925c9a27344c09d545b80760602a2cc8530f224dcaa2bcfe3271d4dde3d99376a8ab01b40df5453808a43ba803d013200d3fde3498ff6a8a31a4c18e544f8c7e1aa268bd20f0a3d344631886ee9a0f344468382a31a2d5136a168ef707795076a0e8cf11caa0a7c739544b86fa4b72a24d4130fa9511e41486a6a4a314a434992509fab3f540a05445835208e2a21c5ab209e0c2c398544185323952a1fcfe3251150f60d7929ea87718bc34c543980260a229f0c6d903164f82a1bc0dd018550d621f9362a8670e7c11c54318dbe497280cc43f203107860b381e0872b39a41ca8e7ca85f126c69c542d86960ee2a15c23b00da3fc2a14c44102fa03b411154278b0e14828fac4c50a410e461c891f4a84b00e405554238c7e1a9aa10c53d0b2d4f7e2d79255033a4f7aa0fd41f05420a6c71e541f99de0a54676541da83a0a7414d8cfaa83b397c1538cee9d633ac4759869b1d5d47d61ca831323e94fbe11d93ef1fe1506e1518e3c9b4b01bc0398da4a8331b8476b54178d323b42a0acf3b1c72074c6ab54139fc64fcaa08c693276a3f9495f540f8b5a4a621e1c6d903160f0aa01d27f280550362d8866ea81701cc8d7540980120a22a03c0f3280b16a48db5403a0c24b1c28f540187a211629ffc7d7210d4ff61a6815b07051c7e219871ea7f7018c24653f98faa11729fbc13106814fd620a834d073e3fc29f9c6e125550c563e18fe30f961b8418a8734a72b11049ca8382a7e30fcc18653ef834a0e7a950c6970042465c95053bfa77e1582974d33525d14fb69e69362830740840c153eb8d7a1c3a178c65f0e460bc412783849faf03347eb53e9882e0c3a9f3c43126c54f9662d9034a7c7019403681fea7c34e3c9efcfe5046136769c78d9d04614f761f4845ca7b709349e153d9835a4df29ebc78926d94ed62d893b4a6ef4ddc18d413f8eaa04fa3efc83b108e0e5c3ef51cb8352472a9e0c065015943ae33582d305e140a607993c08f1f40a43c7439f825243aa18ac407062a0e7a8cbc12b232d406e108834d2035049e2cf843f27ae086a090c12702414f5e3c490068f631ec43c353d58d9a0e12146c07305194f4e3668386a7a305d40be8020a79f1b341c453cda04e116a9e5c60b0d994f267f38232a78f3b44761869b1d95048609080208f031e043ee53c5820204fa9e1c34d004149d693a87daa78316a411547558eaa1f729dfc58d0a314ef611393bd04510b7e81a82df0851480e0219202a77b010407c53bb8452089c02086f4a773397c73386f91cc94ede1a78428a76b042411953b3833a08ba9d8c5d10b9a1bca9d7d39507154eb600d81c4a757400412f53a9818a05029d3c069051102fe05f82e0a74b097c800827ca74710cc27093a1908e4e7e3ab845aa73b113c21451ed808647b29cdcfeb25694e663ab9378a56b19a495a501fa03e167c3c492f8a72f0f9c22e5395883a0c3a9c9c30f05b20cfa91ec443044d067e02f819e86eb14ac91e42b185620dd28a7c49b229d05be019816ea67f016c99f531d80aa4c72949c5a32525484e31a921285ef182417b51e1898a47829adc5f726b5122602b8488a633009c98c5277889249da000c0250001140e25e8502a47f00cc91f4ee1805e3b8201ac0352341448e0229122869309141a442d784860b5a9c8c43b26194e3e2d88736a6db10fc9b6538d8b424daa990c06b2691487601b921ca48f018c923523380ea4c828a2c4b32289405601a911c86030afc1804f3980ea48ca400c06110013cde21990148fc33ce437c87010dfe3cda1b9c20d0fc105761b9815ca71718249b0534788d24d1a8f9c04b23e54bae2d592eaa06f01dc81b530d8b3a4c329c4c59d08b2409c986538784524c2c07c53858502439a92ac5ad24a94e0e2d686df25ae4de29c0c4c50a5e14729bfc42f08a90bde23d85a905ed0e5e2d8878b1fc608c41cb8736a6c716749b1537d88a204b411b537b8c62155c24a51e1a3c213ea940c44725014de61f5845ca17306f485c53779fc61ce439a858107361f2a9bac3cf08b9001e05a802d000d4dce2d7819304614dc608e8154a6df04747f841ab8356113c1dc536d8b3e08729b5c4c50a5e13fa9b4ca7f019a2e829b3c049251d4d962d48228a6c7033410e51db807a0b0495c44f389ce13cc2cb514f805617b48a7809523b61d6a8a7c613005617b42b78dc123410a46148823a82df0d9c0b751478082087c8a7914682bb057435b47c580aa1f129b0c04908fd4d7e01b85f92341192e31482bd0c954d76033815b03d2071288fc603223d4c6e03a919326354d6e1b3825ea637154c98d53438a160cba996cc31187a126461a50538bf2414a8ffc5f9006e47fa41fc063107d414e01b9052904b018c41251ffa23a0d9c8ff5327806e)) (q (ReplayFast.packedGroup 6 0x2fd40138cd106064b9c6054c198582339c161842108360ee431b8c19072630742e687170e2a1c1c3668c1e9833183c16182c1052609f43d287a70ef61d743f886f10a7e55946508c19179e074c00184b5245e3222ab2c2c1091655842549563a45e5512ab0c2c117ae126caafd22f1799557664d849d17c5556eaad8bd3193e1274647555baab62f342538c88aab712642598bceaaaf555c64784ad195955663838cd0aaaf12c425b8c8caaab1834856555399661c0463c4cd5990e1c0466a5551aaa212842568c88aaa3327424d8c8caa9f553c24d84a5191d553e64f84b1191155363778c70aa971c6438b824708ce18342f255498e0e31baaa3ccb9263e32b2aa2cca1192212745eb45eb8bda17ac64a42b380d200f415980acaa8716cc9155541a8da0a9414f8e3caa7f116c202831caa770f4c22a44798bf211e28bac067007645d2a9cd5392a76350aa9ec41f08320ee2671d53d1aae0774671553d83be0764704553b9ec212cc7cb5539aa72355c24e8f74aa7312642538d36aa6f019405555358586480a9a2c0292689480e1819202a193188486455338c32203aa98c3671bd554be71f8e55052e33c296bc5ad25ae421aa96c40b081a464c81b83b88ce3194c33854dba9b64b2a850d3c10a4111e685084789317262c04489f4a8ff0054a3f4ae18cda2b82a95c4330cd64a14a3447d185a61f4494c54778eae1172a21c4492885453e02b914e8e9b0fd43a6535b829a51da95ec03326b5049609292bcaa5300a4722435b80660d6a03ec29f00f94c9e3019326908b10cc42252fb8b624bea41cc45f10714b0e03a92c2aa3f10c4a8f55278996521a697cd2f095a3542a92c385244a0e0aa91c51d099603f2685c2691a155486009800901f9547e8d4821ca7f34fe499e44e18f121382a8ec4530851546e2c9851caa3301d424a55178026002407a43818702544a9d7d3af08f953fea7e8d2f29fe3542a8ac5cd0929544e2228730aa2310542058384aa1f45ac290550d89aa35eaa85c15f030154262d58730aa0f164c28c5505896a3d8a9cec20f2739540e917830309f94f469e88226aa0310c410e54fda9fa3dbc24e8f90a9ff126c69d54fd895212d47ab53d3836650b229dc53b27a553ee83b847b1b5618241c453878b56413c05c9386a9f317f4300838482fb05f423e53af80964ebaa7bc6e114f94e2621d9388a9eb1114983873082fb110c0be8045044553ce2d384f8869f0d34210834f284153c622193db070e0e1412393d0a9df16a427c43b7876e157aa76c24704920b3a148c633076e0a42026c2650099521ea4380fc81cb039401054eb8c0e492aa20c7071cdd48667368cf11cee48646ba4efda88238fa76ecf871f4212a46a24bed97da311276cce3f05da39d2685c17b00993426035803d0159341e6858ed91a120a641528d069db3342c153829d1a0d3426684829f1db1342e6858edd052a0a846834edd9dfa0a5c6914d0b9dc63b7414d8d0aa9d305ec0b9839ea75f11040228049275d539e6be8d7f0dfe361a9fcc78b27f1539624a85d90a79538e1a694e28aaf155c91154e382e6059252ec0cd14b9538608488f6a787110c1069035278610a29eac5d90b9a1b329d0c247049a4f5238fc43327421c7a9b2c0e926c94f562f185d527a9537e30d881aa8cb1634290413f827e11729e9d46527a526b61ec89aca75b004c9d654dd823a4bfaa6dc0150012061aa6cc525289d409e9c8902728d1535e7fd9260a9ab113c9b747b181a619b43d85473a8e62142a69cec31da24386853862321c140fe94c903f256953460d78287077d060e10685ab0305515630586ce825f04bca2a465b80360d4432d54cf81da531e0bb8222876b0ed4a63412f8036005409754c782c21aec1aa5301a5ba05c4a639300a74f0a249d3807303f953262d4817729911d360d3874ca99b3fec92a416d833a05b2a65c1b100ca08129d4d3a9209d40a622390289e6f19ac79b54c981de0892a63d30b024153160de937ca9870c2c19e472188661c82a60c5f7212d0c567f183150b02494aa5fd47b284951161cf9445004142ae31890aaa97b1b0c3438ed4a9770b4c21a8748a8b3516493054a1a5ba4c2c0c253e1889a0a042d8938527c20eea825d04b0caa5282a5cd063067952de2248428a96b182436954b38c0e19faa58c63f1d4552be00e8017025d522e21f948aa95b0f1c22a50d19fbe4a221b4c34506d10e8e86883a2a957006c07b54a9885a434aa53c43108b51cee2d6873aa8930f4ca248454862b0d1418a53ed88624fb281ec4312079529636f8ed6a94700e407b54a18b9a1a62a4fc19502d952761a883bca9371f547f19260a9331e2c7f1933d257e0404a4c476f8ede11728fac327206e47d2a4cc689065d525e32f86a28d8b197c35e87308d671acc37746bf8d7e1b142e554958c4e1792986c10121711ec695387b12619524e35993030ddd52461408ee4a07b40f43eb90d387be11623a6c351270905b637390d324a905a60b4816d0e99523e3008270a91b1e2c99e548ba86a1e2495a54898db21cda8fbc04b23ed02a6006801501515106a208e72a90f010c0208382a90b515c3ea5483885e0bd2a40d2d708b951fe0048180a8fb01241c1547b8026002407c4397872e1e0aa3cc5b1046151de01c91d48e3b0f4438e5471a8e200f41c1471d88b2) (ReplayFast.packedGroup 6 0x42742e486331e9e31aa2e4c7170dda1bbc29f83b1219231aa1fec01b0032000c38b85c906f207e46d085e70b9a181c1fe86ed076214fc9ac8a9919222f5c65f8c6b005643243f69057060611d426a8bf095332f8c639829f18150ece27c84850032000c38b858f191e32f460c8cbb1532300c2e485cd0dda0ecc3774a99890a1c5c2c7883318d21f9480a48bd807a0de40fa87eb815206123e4c01b188513e627c85b9187d1e961dd829b21311dee38c8327287513e600d8cc70db213e460c8cd48c57334c64d8c631819172602392208a0316e466644f9998e1be4669446f85361faa1f7c7e3213a122200dc0030c9d00662378019003641dcaad83ef09f216e4aae44f989f2128c24e8c8c89f32f4424b8bcc87df006400d907708de556c5e78c89095e32742dc8caa803748bc00d80030b26162424592030a01052600185930b1213ec13084f88037006c00c846f2ac5006e00c846f245e1dec5e7849b179900662378003007a0064a47801b0c7e328200dc003003247dc01e948f0036126c621401b8c7e324200cc01b00ca11bc2c9851b00064d6400d8065003211bc38c85930e2e091c1f7863f194218040a485e487df006c0e5835708360194033823700d2000c38a84210b92129424d862b078a0ee43e483ef0826108460d87a5182d1f26209842118d231943d2c1f717810fbe1c9829d117a2bdc54c87a50e021f249c783ef10aa10cc9cf462b8826108431581fb03ee31d45e0d119070d18ae237922f2a9d1726621801b00ca11bc2c9860126a105263118520803700f42378003015e02b400d84670ba6176c1388153082610843159551178244446508c91092e32ba00dc003007a02b405784250b26104c2108bc90292006c5e98bdb23ed006e2c98425000600f40568bc90292006c057846f08261084123862b231a07ec5ef92970b9209aa5efc003007a164c21280ad253a2f220a4d3490292030a5e4c003007a02b4210858f048e00845ef8bc897a7000c01e80ad08de164c2c4862b23e641dc07584ff0c9e197c5e98c21193a12946574c21896e127c6504bd3993e32dc2509546979311bc2c9858923b6054c0a684ff20ee18ae3158bc9193e125c6564bc98956126464e462b9912323424f8c8e88df000c21285930b1210842c7824708d211bc5e4862b007a34240358bd323b6054c0a6814709fe030c83b80212aae2f7e889918d02c92f6e88c8bc097a72fd4aaa8c9097932f245fa846f245e32425e4c46f097a48bc38b8c8f1786308464b4bc38e021be463a8c19192918aeaaf846f88d21c6438b824708de179424982470e2e1c64234846f0bca18b466784ad096212d45e1862b17b52f0e123846900061094210858f007a34241378bc3222646340b28021252e4a525e1c15319592f068c681fb070d11be66784ad096212d423780030c162f045e89557196200f403580af03f61c1c63c4bc18c16181c2f6845f0a1a4424027807500ee01ac5e18bc917a62f645ee8bc10c2a142c5ed8653062e44546388bdea22b0904356839d0b961ea413f51098b9a1254305904117a62f742a886f917bd41060018d1182a63422667cc4317eb091c3008bf497df45dc5f7903680070abc0014c858e2e1c549e54c818e2e18cc3764c718e2e3082631c49b2029000e15f8002984318c42a886ec983b17b425a914a98331c5c38a837b28a9302e38b86ed0dde14fc1c78c0a8007000c1618c42982b0154099921096d32da45c483cd16e1302e88a90c897eb1c6438b846929291bd60218303028a1bd2001cc2f00061c5c38a870b0e021c1c9e58bf497ff1c642c984270b12325c644846921552fd638b8cbb19a2334c2aa91b5199e1a7c2dc8cb097d71c543664be98916328a5e5c69b1d9117a601281390125000e20d842107720b0c0018c7d0bd2321438b848b20822fa463f45e98582000c5e58c6300aa30541618c7d052644243d3875d0bd22fac25a8bf497d71be464192e717fe009c91445e98586000c63e8c630526305488487a120ae0b045e58305060631fc5f585e917eb48bc63a4be98d3632022f4c0250bd24c5237bc4d508e9000e16180030e2a1cf466340038e02000a245c7190e2a122a315c7190e2a1a6c5ec848b860a51ba001c2c30842106c1dc82c105261c5c001848b1a222f7a245c4690e32164c38b84270b12091c2458c6b182631c402981d30c6242acaa586f70c1631942a88c6f0f3a31a4315875a8917015424586311986308445e81d30f4e1d743ce922f192d1e7625a92368917015423487190e2e091caa585e50c16122caac86f70aa21c5c2c786ef0ac5122e2458717183a330c6488cc103a61bdc01580950aa21d6c65b862ba0ae4512245c7170916330c64886f70966154465b448b8e2e12f425a8c970f3a323a001c2c30842106c1dc82c10526122caa580032a8a18ac3bdc4a9096a3222315c2c12ac22f3a001cce70e2e000c3778bde80071dec001862a8ef71c5c3778c2080070e4c0e980030ffe22f465040038e2e1e943d3877b0eba000c04a853f00561bdc64b462b8e2e5532245c2c119ce0b0c210841b07720a4c307862b18d62f246098c6718e212a45f48759213a459c2454be983a612a4000809517d2009c1818bfd25ce5522315c2c119ce0b0c1498c190c56330c5ef8c21195212a445e81d30f4e1d7400080950e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x392070c14901c244e2634ce1519e207346e84c6798ce27ec1ef89f698cf0f941f58ae88deb1bd45764c6589ea52d43984c63801a442a62cc179253531361f992069887151c7494c3f847e17e401b927a98771d5c61bc4312a7530ce3418730985310b41ee845898431cf49354c1f8b12170260dccf519fe209466e4c199cce3b3c18b8dbc982f3acc7498db3104a3972609cd831c9a0bb47624c119af2390c1768e9698071b346014c0d8dde5062605c4a1097634aa604c0eb09f5301e7938f1109363c6a600cd371802350a602c4d1099e3602601cc03180a3f2c37e8f44980b1be43838f5298073d447e887011f91300624d8d5c97ff3a04a868ea497fb03ac8364bf9a5ea4bca3d8c43b0f612fd60668d8897e710cc95a4bf1a66e4dca5f4c4a91a592f8e8d4821a8457112c1154bdf8b524b525eec3e91ce52f6e216949b21a52f661a283cd02d92f5ea79815120a109fe30f827e97a710cc9464bd1886650025e7c38b03f20e125e0ceb51ce20d8c7234a59a83e54ba49ac5a10a5e16f23e4c5011c39176e2d285be8ba73abc24d8e8288f353f425384bd09663d62236c499094a34c2235c03708f111a62588d3c88cf3a0c749849d19f105262348467126a1f242358149265a30d424b8a5888d711a461b849b0ba6310a0a4c5db08d611b45e081490b6a165a0a4c4690ba605225e0c46b08da16dc2cb45db8f9211a474f85db0932296475c47c98f9211a42338c331d1e39fc618849f17823a0a5e6d0012435176e23484671d1e125c74f45d38bb6174c3234bc9896a50ba3c4c7892031138627093909787090c122874894b3296461c8c3b17823ab226cc0cd09b11f265e187c908ce16dc6198c3120412f0e2338e80978316d48104a9989a63a1a3c4c789267129662dc8c590b7216cc62d9020917b4f5c99c47c988ce3a3a3d2c29524911dee1d491b88e3317342eb86828deb05ac52c462b80d2462a305c133011d181e02881370976024a2e4c0530b91055e3cf909d02ae09f22e4c02903a60a8404a43b38be20eca0a4c1491d5e3a842508e928a03140470c85451d3914062a185411c490b160ac90a28293052475184a51d21052625b849f1d2900d62ff880c800748bc001401b8b72316a00cc43f204a4ce2001c0030a022fd416240038a022fd4234801b006a148c0a4801900061c6438b82470b92181c6498cbf005613445f980430c56332431685e50c16332c3bd8c6d053e015437a830317f209ac09b80930eb6415c80a8707180e0de463f477b8c0e14043158cc9000601dc76d462b8c0e00d4280862b18da000c90786890a461e92315c607006a172464984d117e614045fa8cbf003600ac291814900320a7c85e86f517f117262808bf5003600d429181490032000c2c98aff0c5632fc14f8c6d241e01dc76d83250a39006e2e4801b17ea00d429181490e32164c3158ca30d3a2a6465245c9803630dc01a852302920b143e485c90c562f62303c0350a462f022e4c01b048e17243bd80350a46052464286070e0a18ac665460788d21c642c984270b12091c65c8cbb0c0e1be48558cbc8ef700f401a852302920064001841b084246fc3bd88bd222645dc2688c11172230a41ce8c56917b000c623826117cd1f2616280350a4605243158cbe858b0b1462147a5864a546a3bdc06b237e02bc88981fb0779122e0fd80ae858b1a8401ac01b006a1f24162848b194241045eb448b800618045fa8bcf214e054c3bd8ca4858b1f2401a848b0036006400188bd1912328422f85f10c021e941628c191802329c80a87e30c92183c31186250c5232946548c670ca61ab4120880e8f4b006c00c800326a631dc20d84210c4a18a465487a518cd22f63e48cce90671c5439e47c98f9200d4280850b18991f2601a869b09151dee01e86890006164c8504501803630da245c01b17d22fd4280848b197d1406245877b091614023bdccb90e0a321466545c99926181c5e18bfe806b006c64e8bf5195e00d400d8c9d17ea32bc23487190b26109c2c482470c1642ac60c9552806b32c437c8705196631c4656401b8b92000c45e9241117a30cc00d8149006a18ac65f85f100321dec63588330dea2f245f84035917a1dec00d81490c5600d424280030b261a84636829f17b21f2428d4bc98fca0eca5e0c1490c552a663118699065a146a45ec4850036541a419c4850b26146a3e4c03d00ca051c05646f780ba466a315c7190e2a52ca2f5c4d1160d172600d8c3a876700c437b401b803600d600c80031601006e00d80350766006438a8c8519824b4438486fb16f231f466183790b9100d601a83b30ad2121438b858f0e0a1bfc6428bdd19a20a7c4198c6e806b321400d8c43076600f400c80030c2617ac3e48c95006a384460f862b0f922a641d9403580321fb482b8035181222f454cc70b190522f6001815311791f2638283b28c57054c8f543b3876618ac3e48a990e0e31ea54cc7c90c560ecc2dc8a9895ef427427c4a998e0e321a315cc8518a113e6309848887fb015c01381d901290ece1d98c1907fa16e466943fd89f2315c1d9801b00321c5c2dc83fd0b92184c54c86ed0dde14fc2aa83b10c5631945fe8c13202a01846e04a99876616e43198c730766006400d85b907fa1724315c3b3183216e4031801923361fb482b862a8b93324460290150fc6) (ReplayFast.packedGroup 6 0x924125824d077210a40c5821f1bc20d844718903122222dca34871f11131f542bc91d8865b0074007801719a231441238e4f1cf2313c124824b049a113c0d58429043e37841b0890307d621d207cd3f70baa178c1f891f70d9e3ff41c780c707ea2224a3180f90bc21754164832d1d7e1a04766869b1d8d03e6098800f003a0c441248e6501f20a4c6dd805b058e09e468087a120ae04dc75482c909de3afc60e8e8aa3ef04c4007801d071e031c9fb83f107ea222407a801f29413ff6098800f003a0e3c06393f707e20fd444480f501f208342f085dd1ffa1c542259035089e1134a57869927013ff69fb83f1182122267fe904f11113d2647186c311dd22262ea85e30d9e361444491f71e9202141638cd6a3ef091c6b8800f003e0d9c0c28d68911321d436188889ffb091c6b885d5001e007c2f1817f1ad200cc7a483670da636127a4c2491ae6091c6b8829305920b1c6bf8cd70bde185402a93a490df238c437816b1121311e3ea9086984b09241238d711ae60a546ba4c1192a21ca6361890888ab04cc68240c7a8c61ca406580cf018e47dc062844d20c6311c463844d0492092c22a904f184a227222ac455129224a4608908688ab115444e824d27c20fd47a44455885e1154608c7d5089a3042623c249049622c446a8c25a6fe2f1ea4c87d492774f2422e4729818e47dc467872907e2238c472842d12762f1c83188b31ffa3046124824b29312f1e06391f7119e1ca447283f111c610b422a87d50f162f1c9828bdb11d92f1e47093b5116524ee227844d1166238408493f88e53518c12380c71c7e00bc1248e55185a30bc8fb88cf0bc217742ea85e3049a0e3c226938505be0eec49d87a120ea097484b8e750bee39e43948680927744f48c98e6c8dab0eec2ee85e30dd9031e1e281310492093406392030775031e06383c50daa17742f186ed0db2092412681ab116606cc873945d11c11b56063886f07d62392063c3c523ee0924126838f0daa48441dd83b9178e091c91080c701960314098800f0496005c1268c250852311c0559193182248a41768ced246e022449d52378cd62222914c3c50bba09241238e4b1cc233f489e87a120ea486c763921f29da3aec25488d8a443308c1768c449e93003c00f8f48978f1b549088bc69e9316a44164bc7a4422f1c06580c50bc21754340904f1e92022444f4bc7819617842ea824b049a2f1c5e28429188e1a02910c131001e005c0554c47888a112c44b8f4907ba2272612c5e10baa091c38a8c250d020bb462352118262480a36ac6d50196229a901c44d06791b5636a80c5257608341e28249049a033c00f85e3048e480c612893f0b5208a420583b9036614f4903c4c50b2d480e1b189088dab031495d85d50bc6413c36a85e1048e393c17686811d8d47e6226832ea3ef0a4c9fb4f4990ce032c4374f35a3ee3cd437d8f48a3ef1bf43818fb8a3d701b403a91bc9a5711b469551e78026002407b500b833a0f34371900aa3974cdc11851b986964a7a885c0130012442a8d4c59d019a547a8cbce7b1ce21bfc739518b8a6246da8b3c11d0471452e2289098a273062c1175115815633c2888d399108d442e66181170471417e2fe905ea21314bc2e050cb8a7206dc2b150bd87d642d69308fdf106142ae219928508b54146262844b0cfa40c407982f720a12f8e2188be2a147059c3c290188f03079c3c08458a1431cf42e047558eaa050284ccff1029208ea3c6c78d0461323e2578c8ea08300a414b8055269a09f2811c7150b1219fc340830b200940861849034a02700ac25780552621403e05c804102913fce7f8840b04513d4e8f994eb09f93bde2d1844b044e38bc9858ff1047602e40a44c93839a324a32ac6550c5a1792012c051004a182a770ceab1b7a04dc6814007a032001c9b64dc18b62370270cc59f2a3e386400c4e97a6da4ce470cc0c50cbe4e326e0c78b1fc64cf439c8d1182021a249c04bd1a0262f42317c5a10a6a1702145c62f064e1dec1454cdd808a13d423f8cd58c121cc20a4c1491fe5334e0a493d099a30524a784ccf829253d2666c14927b5332e0a494e8999305249e141b5829206d2663c1492889330e0a491ca99830524a194cbf82924c020dcc149037132f60a49270997705249f74cb982924fd265bc149232d0e7e0a4839e9967052495041218292048216fc14905bd32c60a49280995f05249844cad82924c1a655c149252d039e0a480e69953052486545e582921792010c1490041329e23095328543185402a82a10052329c13e8ca907b20252654c5ef23ce1d6a653c0550bde0a8401487a10f4e41d43ae825f07ca025203ec05500fa3222652c1372165328e15791f899430b046884c9fa6aa403a64ec1f3269e15dc27584e30a9d326e64d8cf5093233ca64dc4b3094e39fa64bc069056e463264acef7077a0a22649c02900a60252648c4ed249d2e065c0866b0cd22c625c0cb810cda2c7a49dc66b1275323e77090b50bd1323615b8760991301549a24c87a13a121a642c3252681320e4198c5a98ff05348984c7d8c4a1bb2578c6e115e131ee163935898f3053ca124c7795ce0f4c5744c758076019c0f480aa98e717343764c7182be408c637c40b044d31b610785a523a2153c11d4c6ba79a087227fc4ff26ce4012072c41d081e0e0a06dc14901b6)) (q (ReplayFast.packedGroup 6 0x2452440c899115a4f7c44646f39236230c9ef894481ef03d41ca887d0b4617842ee86990de616f449a8523117640ac07b886a90fb1114125824d048e031c1f98fe5061d21ae34988f68de71114098824b049a091c5e78723061e0cf236ac5ad24c90e562d185bf10d615d488485dd01ea178c43e81f103f61b543798249072a22645fa891a90fb091c12485dd0baa191c43a887d059e236431f8ec290fb091c12485dd0baa168c2e0864710ea003c884847f0262005c2df886b0aea12542f1801f0a7a072c0f98ce710fa22045e28c31184e30d498b8c41242a1e72440c7150492092c12684290b2e11242838509065e0cf243ec3c50b4621ac88485d50bc6102c39686d307ee235444791a911b921ae2ee85d50b46191c8848131001e005c055886b29da0f14867887d10ce46a444050cfa0a6249c44f91a91261414e0448d0490d7091c1248131001e005c05585dd0baa191c43a88d910d618fc0448cfaa09b092412591f881ef10c422d87d50fae3f8c3c293e711f64fcc48d40f58262003c00e80f501ee19f42ea800f098a14bc759d07d29e5120e18881310bc2177400782471222113c34c86931c9a0cfc19e829305c63f74a21927709063acc744852b0a52414a409d2dd0b46003c00f92eb1cfa204c2df4eb38bc6177437785e106221a6434988bb8bba17547678ea70b72191c75986ff1d79217e47b885f282222ea466c5e10bba0cac205824b048e0cdc19988cd061e05340a8904ca16b07cc1ff504d8bba1754324904d21473b1475386a11d7941362ee85d50c92092412388750d262342815c69311253f9639183849c3309241238e631c9a0a6475e48cd8a660c2c46683370bc217741958e1892ab25546ef4e198bba147c8e280171c32399693384949c3305540078017015d25566ed869f1bad23ae218859d0435233619983370816051c0a2824b048e0c3c4aa8101023a2334475888e92ab17842ea92731fba19fa475c5dd0492091c47548cd8cbe233447b88d511761a4c3208925a8e64afa475c36510e9233621885dd0baa0924123864908b621d43ea948d1161049e22083828033006409388cd124921de1f583d310ed23362ea800f003e178c1238181279d049e453801912a20f1421884591cca1f5c35e87852032059c09389551c3224fc27088ea8033006446688a71fca0f142ba84310baa178c36689510b3e11643eb87850436059c4aa88eb09c23f6449f88ed10c53f961e28c11086239944a848cd919a249649288a692930f7c1e98900924b25442cf8c110e3d233600c88a7086209249d0840b27a64bf449289491199249645382470b3e10c422d89250e3d252622d87d51292515a394c21f0fad049e3948883024d25561268247230925360a985c2924b1af43eb90a30711243e08e88f18a66433a476c53511e1006645380190bc617743768249049a23b41e283df077e0eec0c5840b089e4e8445b890f24c23f94a3c48eda16a253200cc8a708620934123892510621f543eb8fe30f0a20f493089550032399480c936d2056197c35e8167018a243c1c5938d0882251406988ec924b0f4c49289230dbe4b5a465d261119540963708876a00f04748604395872a3b5a7fec43307be40948264e97a6ca1a0a732d00708b13786433888d266622626ddd2bf118536a66ab8e39039a3822471c42d085e238a689c2d30d264dda5f3c0cb042d242644c86e31159220e4418be7121108ae2d5822a99a3116441ac8350e2503e607c8901122a0f7443b49498dc22492477c94911de19a44744c9b8baa178c3694c518526313e2ee85d50c912526335866d12912fae2d0910897cf05ac453492f8492005c00f824d0382517c0e244679936119a478c5a10b7921d6aa0946d1cbe0a5c72448578bba175412482471ca639a414c82971d864644682432da0f2543a18cc5b124c9087e3c2883d1d2d06ae22694988277215ca08889281f303e41e583c710f903e643a83d11205031e098800f002e007406393f701f20cb435e821f0276334407a8d7505961c1c6bf413b82620cf49fb80f9035624bc063821f00f6238c831824d116e4f8445b824d11e23784169813b06321da2497c1ab043e01ec19686bd01f2031c123844f089a544445b8de111e2344c9da4911841a1c5422590348dab177412485e30dda0efa0d5c131002e03e4124824d043e003c05581ab065a24bc0d98911089a1b52488c24702622442497c21f0262003c00b80ab048e03e41968249049a06ac09890e7122352bc48888ff0212231a488cdad06c636a210fc0f90492093410f90e728c5087e12393f7049203e41968293018e0e3c10f8d711ae635d466b85f706c600a412f87930f3e44f42378d792326361a10fc13101f20cb435e800f002e007407a8cd11212003c00e80f512220cf4361820d0bba17542f1824d048e113449783df185e38fc16f8367043e3742488c20d0e2a2442196d211065a031c09885d5001e092c2f1801d17d603d45f38be5233d2fae12480f9049a0eec2ea85e317d608342ea800f0496005c126801d199210a422590ec865b04c4007801d018e361407a8c51189e0cb4488c44b240640d2196c01d001e03e400b8131018e361407a8cd11cf20cb4488844d295e36ec6f083df29c222ea6f0c8b7021223c2488c32d003a003c00b8cd118a2091c7278e79189e) (ReplayFast.packedGroup 6 0x31e1248e69081617742ea8017003e178c1268247086623fc228844d0dde3b5c3668ed518224e841c583c502ce11643eb87852032229c0bc81bf1c4e0e7448f40b7818e3b4405b873c818f17842ee832a816f17842ee832b016e0a4c6278e18816f219c76888cd016e33fc0a68d8302a63a9c17281471b7202d41238e4d005e22341cd88911892031c38d831306521c8c76680d505d21f2c44b86af06ba1e6441586c681ab00bc06a4329848e304c46782cb21450c762f085d5048e1a0c60988e885cb17842ea8328816f3b441238e4d0736219c466888d018e102c2f085dd0baa003c00e829709ee224c062904f10ce22341238e4d119a02dc14b83131122312417240b7848e3934014888d052e3b441cd8867119a031c2f085d51b72052c0a28ea71b060c7405b8329899a134c3418ec4863b219c6dc8145209e0ca444887b3119a312418e88f705cb0e6444087ca816f0b9405b80d581aa425a1ccc2471c9a00a444682971da20e6c44887b310ce233420584070806116c3ed8753073236e418e8329028a23846c182ed112e1a8c3c9879f0f890e661238e4d052e3b441cd8867018e17842ee85d5001e00741cc84f79b06054475384f70d0603f476285ab25ba1cc49c58e89099e404a27bc1511d4e0e6c2d384f70e62487c8514399820201ec76882471c9a0e6c43380c502aa148c1cc439b8be617dc1cd8ec486270b9418988cf066a23821ccc2471c9a00a414b8ed1112e0e64353489784ba097c762835d07371c8c76643998c2a016c3c9879b0f3e1d7413e90d707360e642548ecf1c46464c74c48939da2091c726840b112e1c8c76688931cee226446a82c91d7a18fc49348998bba0a4c1b28e1889ef13340a684f719fe3a2414b9012912f219c46688e5048e102c2ee8ec5182619b40a889292146169c90f87309123219c466840b0faa224422d892a9127093412383c506c60e144814891848e393443385e10baa2244472843b05d6227474b8ec49123219c2f085d5049a091c440845d085e238c82792dd26ca0f141c2815127161a0c4748ea71d12133c762488d8bc21774124832b1cc522062178431112121f62ee8017023a53742998877892a147a438c5f9202521be2ce951e90d317842ee8693282d219e063886290273ffc9604483a05a399a196cc2717ee0c5c62541ab886e4d8a07ac24d048e45fa063c92b01ea244406381ab08a2007c00b844d037e178c2ee86ef10ee11743ea8fe3065a120c40988670dc222e2433c45d0fb61fd43ea8fe30f164afc9fc940d0d12040448b91af0a5618fc2b8808910bf1214261481391965164999892289071134228887708ba1f547f1832d002e178c2ee86ef02621754007938f0c8e02ac45f863f0112356a196c869204a4e3a0d5c0c7125603d448881ab065a113c43b892b0bc603d42ee8911089e1bbc35e881308ba120c39187d50fb223cc7f187510dc21cd45e5870e865b24ac063886707d611743ea8fe3065a1b649c792ab11690cb649580c701ea244443383eb08ba1f643bf84530bc2177434c81ab089608342d187150baa09242f1824d048e217c1df818b125e0cb42b486d3202e0e0a196c45d0faa3f8c3c5818b026252bca3c88b50d264e041968dbb0a523caa433c871282221a242fc0f50356512c64d81ab81ea04c442f40c781ea244409881ab018e114442fd4430679031e07a81ab10be24442299443018d217e07a8911089a24ac07a92e11292217c21688c7123e16c437092d890bf240445b86f38b621b84a4041ab8baa178c0d54395889a303448a41aba5c21b4a09dc4450da503e6222939c81ef14a47eb93e681eb03d407b813b01f2227443388a326f24e3433e87d5018e3f8c42f40f9827603dc1ca80f50496091c0d580f908920c3c33e893e81f3007c007817f018e0fec07c8d751ba2032c43741ab927e1114007801f049a091c9c6872303020e2a09dc0f7072a04c407a87150bba175400784cd0de6111409d80cd27da14a46bd85b90c8e11fc45d892682770924125889d10ce4de43ea8fe310be4e7444681ab0275217e44c8de127e6418c44946f38bba003c00f85e302fe1bcc1fd86ef01f239ec46c8d748de71c541258247018e112418787230de603349f68d711b0a35a41b389028de722b4982885e81ef0e5407a87150496091c07b86f30e66031c224830f0cfa21f442fc24b048e031c187865f02620934440889d019a2f9442f844d0851220609893ed112e223429483df27f216c409d904902021a24826487d8492092c4838929118610b486994110faa06ac47d46f38bba178c377889f115a21f42ea800f20fa41b4379487d8bba17540078017003e21f406685b9030e41f424a8880915b227444b8bdb1159220612482471ae635c46bb8d791af635ac2fc837490fb13342ee85d5001e191c23f887d12120334440489f8bc6177437785d5001e15d449a864708fe1bcc43e889f1176236606686e1113122ee6be8d77096235fa44fc92727da227a43ecd871d1a3b0475b80cd0962227a379c5dd0baa191c2f186ef123624c4370863f1d8103de1ca80f50bba17542f1887d11b21bbc07b90630de615d4323893f0bc6177437788a7019a539a440cd7d0dfe35fa379c017003e072444088bb0de52366222824d048e4e3449a8723179d22ee12480cd1ae6361c6b7839d27da))) (q (q (ReplayFast.packedGroup 6 0x13c681803f075d013e15a84a91d3a46ac8bb903722ca3892000cde3257a1e6c3ae823f04f6399c0278d031926000471281cb233909ee0128ec11bc6090415f8e5105321aac0278d0300aa09ec0228d87058a3b4c95e87930f361d742f490d71d5636f443f8898858b09ec0228d8704820afc72880251d820a64355804f1a06015403e8de318aa315c01985e919263aac64e8e24806700947608de300661d6c83a807f04ba0b8c76491211dad09ee12082bf1ca2009476082990d56013c681827b1b0e0b1488b8ed2858b01540128ec10532378c95e87930f361d742f48eab0bde22e213dc241057e39440128ec105321aac0278d0300aa01f46f191171da64af43c9879b0f3e1d7413d8c89062204c476b94c306b63b22027cde3006601f401f9119058e47040fd91b3015e31fc46d8ed31b7a38940278d87257a02d416246ab857e394403e80251d82143c681803f058e0eba287c0251d820a6413a8055095212ec74e8eab0bde01142858d870c961e4c3cf850f04f5192e12e88888bdf4c9476485ef05da45b46c345ef804a3b0414c8de3006609d403f87930f3e09ec285850f8a1a30621d7c1fb015e4d640358eab09423a7215fc04b057e4ae4764807d004a0ebc76045038d423aaa1d7ced706b71a84153c5b91d5501f60128ec11d6e0ebc73d807d004a3b041538e9d075e39ec2e28eb70a1e340c6f1802718a617bc152864b1cce0154281835b0eb61d640c590750f3e07fc12f827d06ae0e3c1fd464b804a3b042878d03054a0a9c74e83af1cf6378c75b81db097a46ac15a81ff13f9182e34f8eaa8b8b18543088e671d9e01dc15a8eda875f00944158ec0854f378c75b850f1a06009476084bd00ae0ebc73d82a70e820ff21d7c0251d82378c75b850f1a060ebc03ece51009648c403e43af878a015c309848503b612f40138c530bde0a9404a875b0eb241d484e825f265238441ab850106b6399c15a83af07f1143e75b80251d821c1488c8ed289033d3c733407d8e0a3b4a028c4bb0a1a3aaa012c07d0bfe378c24080251a06480477940259bc601f401284811d5636f40289159234e455a047d0b11d9d014609b802700a20a4c16482c3057239ec7288e67115a0d84047875b033e41d4712825f22c6171474e84ed89463292240cdbd102e4d2c6c38e7b005a463c68188ad09020a4c16182b91ca20d842764481902e361c2ff9157214e45643148ecf1d3a399c14d86cc804b01f46de85ff1bc63adc0128d03240200fc165880d1d3a3b3c230805d0c32120440b864b02a6361c73380ad005a02d412080671c4a14040ac91e8890348042ff8ef2804b3adc03e8dbd1bc601ec028802703b60094240829305920b0c15c8e7b040e39441b084ed1d563b8425c80910eb641d412f89650be6224c0aa44ed9cce36f402888171b0e182c3ad875920ea1e7c12c825f04ba0b8c2e28ec904f64cac60c44819b7a17fc2408817214e45646c38ecf1d3a129c90644819b7a01ec7558ee1097212048ac8e9c890301440488759213a3d3c8588e6722663b3a012cde31d6e076c013807d1b7a014403d8009004a389403a80731d3a399c2538621090213b4770915089db17fc40b90a71b0e48347674481894e009c028829305920b0c8cc8ca51cf639443ad8eab20ea205c992923f1b0e0bb476440259bc63adc0ed802700fa36f4028807b0316120414982c9057239ec733819f004a023c6c388171dc1120603d848122b201e2240c62922ad01f6240807d03b348bc728407d9bc601f48478e6680fb229c681829700fa3a7484585170a1a14fc7678eab0c361a7476490c3059239ec45b881b097221a4712407d914e340c14b8033047e17fc62a8c5708c2188403e8eab102e361c2878ecf03b222fc2538eb7269639ec2768ec90be60bb412e865320821e4c40783930d563894284847b217641fa276c4ed010122fe14b913683b3076445dd34b1cf501f631088a71a060a5c03e84a3248512062ff800920f901f603e8ec1114e340c14b8481059239ec45d84a309723a7475b908b0a2e45042a9853f1d9e378ca6f8e24917701f47608481059239ec4538d030052015414b88ad012a1d648c388b990fe3a7245bc8a71a0600a414b8055115a02543ad907524363b4c3ac909d0f3e17fc62a8c570a7e432474e92250a2e378c76783610c3611ec12f92090be63894764855909e522b60ec91411bc5120603e8ec1114e340c14b88ad0bfe264409c84811b0d22d695e8ed2915b17fc251864d1d39229e03281470596470a03ec07d1b0e02e40a291230d423b2203ec10118a6229c68184bb02721a7c03e48a780ca051c01f80ad058e39ec451d119113f1c1c76948998a1a3a7244bc8911d9d224e27a8ec89123142c755488d8a163b3a444d3231d9121a62a98eb690571c2c75b47c580d200f41584799889654220e2c00d0012071237bc62326a51b3618b8c15221e491a363d469111254aa001c003194511b6253846c8d5f12b45e4462b92223bda15dc2bb0c55196e25086f687230c5c1c841838e2a060a27bc2110cb510f633b93ae8737110c669434f883e0d3a1ccc3052a050e5619291f486bb17746594313887a43aa158c00305610ba61268cb885cb1314298851c837f112c818867d01e640a491d939282f31c54a5b40d5862221a2063c0c7016e17742f1839510d5) (ReplayFast.packedGroup 6 0x474680031d8212b4755849b1d3a01dc2588eb7096a340c03f81f103ee38946f18db10f261e7c904806f1ccd01fe03e8e7b0066000474680031d8212b4755849b1d3a01dc25a8d0300d612c475b806f02a6399c8bd80ab1bc600346d887930f3e482471285530a1a430203ec0031d8200047468033096a340c2568eab09623adc0fd8c7a80ef000c76086111119012e391911e806700cc68180031d820004746804b20ae3072025c0031d8219043d0875b0066340c0008e8d00063b042f6804b1d6e453c382870b1d3a3b4c73d85c500ee1e7464f81cb03aa378c712837d23560fec733838f04f901de02a80531cce46ac712404b9dae1d6c0018ec10c76012c74e80771d9e1a7c153407780023a340198d030056000c76085171b7a181c448404b8fda000474680330912340a019c0031d82012c73389bd1d9e1a6c76480331d6e1c1403e403380023a340018ec10096399c4de8ecf011e1a6c76480331ca20adc034918d1bc647fc769807f00ee39ea03fc04b1cce26f415b807f03f647049ac851e811f012c73380031d820a4c0478e51054639ec4de8ecf01263adc0fd93590c15024e0258e6700063b040478e51054639ec15d8de3137a3b3c03f8e9d0c26000474684770fc64274708915f1c4a36f40f78dae811f012c73380338566000c76089bd02a600ca03fc04b1cce40dc29f863500d209240008e8d00063b042f682b726b6471c8bb920f1b7a0e3c092806f1d6e01fc6f184770fd21d3c047803d1ca236c473d90551c4a016441c408f80d20924646802103660d44967407f807645d4010815f0ac501be9ad82b7241e0494191831122ee0e3c31a91c71b7a40dc29f80690492000c7608c970aa6378c712815900b201bc73d8bef039e0d440d180210ef200f483a8db11ca101be9ad8d87016a0004746803108be31543e291311ca204c411f87468097012c728806f23b63b22037c04b1ca200f40018ec100023a343508eab058232840a993591d3a02b403790570766361c181947b2a2e4654135406f80c61fb48cd404b80063b040258e9d00de3b24350869b112d01be0018ec10532012c74e806b00de01f676990a91dad01de0018ec100023a346d88ed70f361c8c3f3932680df000474680031d821c148ff87071d6e378c73d82c72319014682b935e809f177c341404b80023a3401b80031d820a642f6804b058e39ec02787ed0fe641d43d4825f079a44f2027c0031d82018c8cd404b80c6000474680031d82012c7558153233600dc14c87ed0fe641d43d4807f248e0b8c19c404b80023a3401b80031d820a642f68375132205340a38d871b7a063c897865a8007000c8c78d02804b0b34327400391760094733805500023a34015829b0096000c3d3875d0fe24c7404a8eb703a638948b180768097012c72880011d1a127474e862726a5000e0128e67053601540008e8d0056000c3f187e90ebe4c7404a8eb703a638948b188b88007000c74e804b1ca20094733829b00aa0004746802b00f6013c6de80510a163aac770809300de38942e3819f08ea378c26782c321223b22037c0251cce015414d80011d1a013c0018e9d00a2012c72891631d6e4514769806f1bc6327c23985f1099a3b24182918080df0b0c91d404f80063a740258e5100023a342868eab058654d46c384d1076611cc76490911bc5000e0258e51048e0094733829b00aa0004746802b0ffe491c89e8e2506220e3c02787f30ebe000c04a80931bc6072c098804702b601bc1cf812e80df012c72880251cce0a6c02a86f700a1013e01284808097012c027875b20ae01ba03bcf4f1d3901be000935f1d1901467338ecf1832485a027c0251cce0004746804b053600ac98e85c91d6e38948b18e9d004a399c0008e8d0bf247f412f921b06ae3b4c981921e80970094733829b00aa0004746802b093a12cc2578e9d1d6e3aac31391630a1a389490f83931da6486c3c9879f04f2142c60c40258572193a001c49d07f90006000800322823b02001c001244a3b4c3838e7b00024894769800303f21c1475b4003800201249478ec91b56315462b85030006138c27591a4800701248428dab03020ddc27784eb045100060128ec1000239ec00182a303b1000e0008e7b004a3b0444f80031d3a000473d80251d82378c88c8d03245e12a41fe87951ca1000e0ec80011cf6009476080031146340a019ceab0d3e3b3a001c003000239ec0128ec10066399c28782a08067000473d8de300f600947608db10f361d74151807d18aa315c79c90371c4a172498c80511dc21414aa14003800239ec03e80251d82378c62a86130c2a184474e8e671d9e000c79c9037137a0c9c7288e250a7e340c8308db100a607340ac838f249900060128ec10002184c2e28e9c800301f40128ec11bc6315462b827b1cce0ad40198d030002009c728804b0c1a0c0400182b123da09bc74e806f00e6361c17c84a91b7a38941458133039a023a000c27b1cce0ad403e80331a06013c76d8ecf004a3b0415280011b0e13d45e5404f804a3b041528de300ee01cc74e8e250952324c3ad9075200622d2019c03f03f61d82000c27b1cce0ad46f180011da64464681804f0066324c86b8e251b7a3694642404f804a3b046f1804f09761de475590750c95000613d8e67056a01f40128ec11bc64af43c987770002)) (q (ReplayFast.packedGroup 6 0x160c3ee845a8bd3168c39e400f8b4a111c7ed800f044d1786219859b0bc117961f591a889b314a426c45e38a92253a07ac6f101e9152623284610dbe49842d685488bc3117c23185290cd21fe495a45dd8b0a15822eac5a50b81136622f846327ce167426c45c987d620c22e3c2750c82021c15545c58cd242aa287c59b0cd22112281c669267113f66e087d489d70e74820448b89163dec24e8f9a891712d42548f608913440463344838ce6074a240c6a710464afa23ac3d307b20f3451144739cd639cc24d8e6c88ab01c484542b38b461cc200ec2b3003910460b880e081330a5404c43fd807e40ea1d9c041295606020dac1b50475052626285a904d60ebc20d84130476052411343af841a31c42cb439f88964e1a1cdc52f0dad0e4e16e80c286ef111c1144375882a40e21adc52f23590ce66e8832d96f228f40b58a88801f003c807432b801e442a194c00f0ca90c8e007914a863b003c84c40e1801e038206dc00f01b5052600781488603003c1cd42df801e333a162c00f1995060e0078182836b003c0da42bf801e331a15dc00f19850ac60078cc0854f003c65f41b9801e06e2151c00f19790a860078cba84df003c65b426b801e0e7a090c00f024109360078cae8497003c6564249801e32aa073c00f01cd091e0078cb083b3003c40441d3801e1792010c00f0041067e02f914282ff088c205823a827704ec39540f58dc6000205bc44326c902563378fe70cb9024e3418798811f0b4ca28401d980a35da008d2f317f23eac25a8d4e801f003c5f58010802f04747f94011801e004404985e10baa005c33f8ecb11de0cdc04a88de802f003c9628092801f007426280930a6217842ee808f028a003c195851c801f0074049873d0e2a13142988017002204c42ea800f016e40d43928eb2816f13342ea8249001e091c6138c2318722f14438907d1861023e049873d003a169c29890050baa003c83e40358a6203a4a024019a56a006441d401d8e7a00440478035002e092400e8799122202dc46a833b119e09bc831844d1162234ca3485b10faa1e2c7f194790e6e0e7473040b78bba175412485e3048e4b748aa921f059d007604985e10bba00748318699023a14cc0e9401d8022023c049801d066a235446e88cf204e223a00ec011011e007405b886b1102067a00ec5e10bba1a6400e8011011e003c07e8715006a024c29980f5206a10ac0bf819f1d4e360c269831c833f21ac815845b04d61f543eb8fe30f0a067c9c892c11185067e96088b282ff024c29985e10bba1a640088035002e05fc124800f048e3a9467e8ec51c96398402a8c8f0d3e3a1c7168eba82ff007400780fd1b0103d60498533188a30e434e8c4a811f00d404985e10bba0924125824d048e2334199833702f21124468830f028a1a641964035812617842ea824b049a19fc3418715119a0ccc19b8179033e234446a888f041e10c4458801f88b61f5400ccfe32581005e04985e10bba175400c801f0d060ccc19b8699002d007e049814d028e054c00881310bc21774124801f213645a46138bf717ca00d402d80b51882185434c83112085007e00c8093029a051c0a985e10bba175436b801f204640142d391c50d020cac810401f8baa42b200cc093029a051c0a985d5003246dc27e90ad23790066049814d028e054c125824700321044776932f061e2fb45f2922111d10066049814d0022092c126801f119a0cdc0bc808f0032235200fc093029a17842ee800f003e1cf438a904f03b240d41958017058e029c0bf818101e9005e049814702a6005a0bfc093029a413c0a9800f003e0b2c053817e83b3024c0a6904f02a600442f085dd088a076413783350596029c34c800f003e05fe0bf888312a909be46e866d119d07660498011029a051c0a981310bc217741248d811cc236dc05a933f06521a6419a88dd119e034c44740118542024c137814702a60a4c124824703b2162c20885951006004428e82a70e6245cc62041d98526215c049826f054205342ee85d50bc60934151833b054e1c5482782b105be1c9c392918b0c9209241238c251dfa0fa40ec42b397fe301454c42b18126051c14981530bc2177419580178a3e47142ee800f002e399405742a78e7a215a151c0930496093446681790e790a8642b809304de0a4c00780170e7a168c245838c85170cac28f427b8802341a137c249048e314443a426b91c2409c47d41d991ca2274069892883a7459c00b801f0a3e21f448785532181067e1068447206901fe7f1878b0b6201fc118418f8dc20002097c6df000103560c594608127024c43389508127219c39e8092818f19a42cd90aa8127218c433809300322274a458beb125102562f085d50cfe3b2c33488dd01aa0cc447d409390ce024c106844701aa031c9f2409390ce0cf404980950622003c1258017003a04bc335818f018e316c664418f8baa178c3678f491da904be2ea85e10d023b2a04ac8670e79024e43388630032239480f889c811f092c1238447061d01fe945938e80fb36fc22a8d8880ef12cc67d406f8b4e1cc2019c4d1092e487489788008007016405a87468003000474680031d8200cc24d84ad096a12c474e8eab1a063adc03b806f1942120a03bc0031d8200047468033096a340c2568eab09363a7403b8ca11ca101de03e8e7b0066) (ReplayFast.packedGroup 6 0x125216bc2d7068e1f2a433c3d70d8921963a587a690c710c463548618662296a42ec0ed0041216e218842d14e91cae96e81770e56413a362c64124f21b143874859819e19b417a46b98d72058c29e48578cf619d40e9466593b64fb4521463d8c7a19943544845a90a30da41cc6e1171d20ae3708af48d3316c434c412188a2204441581211fe120ae0d2823a904f18fc2404017802e2efa38fc03f040d005e4e18bad0866005c4138838802f2eb400b8741108a4b84415881b0e3d21160638a9090734fb45dd482b8b362eea413c72908b5208e8318a5290371b0c5c14811888e533a0b2c0dd0b0a0afc15d8164901f14aca27480d8e961eea404c6e1164d1b3637894f700010526a6485a9029208e43668ff28fff063c5cc47fb8dc22e623e2c6690cd62cf23cec65f2545005e00b8bbe8d8f02c46834017802e2eb40638a430d8e287483189f10d9f370462346c7818e290c84387d7043e276c7ee86ce802f2eb400b86c70ff61e74a34879b8f361f523ced0870f3a1f52363cbad002e1f14831843308b61f5c41e87d51fc61e2c3ff92b5167a2b44363933d257e4e3c0c581010d121b64401d49106811ffe21987ff27462e6438e8ad08fff2c9c38e8aaa802f2eb400b87fe8e2f1c5c84647ff975a1fec3e287ff1385179656885e514a520060b280208fff0b64219845b0faa1f6c3c58fe30f56031c568871d257e0fac99e8b990d1204042268331065e171e2e38b088ff7418c3e243238b4a0c8a3fbc4fd08b51f163e2833c8d9f14bc36787f70ff31cf42ea47f788662994a9587f38af21bda3e2cbad0f8a005e36787c51fba2a4a001c0170005001e00b80068fd3005c61f46bf802e1afa0b4c01702d11eb600b87ac8f77005c3dd47e7802e20422e5c0170b951f7600b880e8e97005c3a54743802e1d0a3e9c101031608e23e2cbad0866116c3eb883d256a2eea3d8c44703691e766e08aaa8f37370456a4795a71a4a3c836401d803a2ffa3c7c64105551cbe34986690a521cbc35284051fe91ddea088b608ec31e3c99e475fa47236ac88d475d9d1e1d6e2dc8e828e8f110c0da47418e7a2faa263c121098d1cfe2659436836b169471782270082113c0da80b91fe11cae06e84d68e4f182483e800d0a791bde7f092988d9f087c9ff46cd81be0aea085c05902161e1441e8017087e167c80c821d256a0564016873e8d570d2c1f893e08d3310cc341d2531fbe54ea340c331037d0e5e2ce886f072e5402337c0e1298d1856218940089eb1c0c0004237849a08da03fd46900fe1f5217bc44b0c2a0bdc27a822a8cb7037c07780208cab0384827464b8bfa17ec3cc46498922158231dc0b903fe4f8c01c80208293048c0a446158092489494787988c230d8473844f589ea1e62306c5ab023a08e47f9930b01ae0932305c539036e05d47754117834e06bc0704113822e044c010407f80fe0a041a045e3a5ba413c98580df09ad160e22585ab19ba08ac024938b08fe18143cc454980d6475a287c63f0e191196058864f19f5117e991934f0e55005e496845f1266005c23288a5086215244a38583260a418c48e944911f911962f189350c1615a4232850e8c1724d48c485e3926618fc22f89350ad222a42f1843107d6172466887d50dc2370449093051191117e00b8941190624cc31f85a5041a117c7ee893517d614bc262873d0b2e4b7c82792dd2616057c06f80210c1615dc29e81f90ba217647f686b920fa191c78a8f770dfa3de2305d2ed02560cf2303c24d047117b626285a1041e4df4096938107361a5ca8c85590bc3320c2cb4583802e160c46245498ad61522191c4471fb6037411380ed064503d61c780f488c71bc4000446188fa11ec0049514802f005c232856908be118449988850a4a0fac31f84bf28ee1fea00bc017099a160c10585b108c6178498585ed08be24cc23e88850ae23a0a2f6c45f25c24c2c499847d121618fc1ef8e85269639aa2f1c4651109143e2a4888688cb15a42ba85e288c71194231850e8bc3005c2668583127a1494266873d127a4abc43285e1111602242f645f1807e17be03580aa8bdb117c2308ead1d3e3a3c682850b263e3bc49e345e188be4b84747891320ee4d3c6d590fc89b31d5c1e9845c802f232426c80171142149483188950d2618fc353881d1fc64fcca07889b260a22ba260c63f02fb21249f94017802e413c464862b08a24c2c2d1817d09820cf41c680d722ce137e126857689834c2c96e904f09ae035c19e417d802e413c06288c90c561144227930b25ba133442080dd09ae13040be88f910b623d443980890eaa19720bed04f01ba2104315844f26164b742d1817c89831494294886082fb1a4c26b845f08c205f448c885d10f218fc04486a709821f4c41344d782e20afa0bec45f08c2135c0ba830102fa0ac40dd80750de21b847af44d78d260f4c9f9885110aa1d4c3ab86a708ae18fc2168904802f254c46484d908be118c334859b08664ad42f088430fee135c26f8525018a228443085a5002d136626c84310bda149446088610236535447c9449123117b626c85ed10b2230422f84610a663a047489187296117b621884d90bda218431f906310b61a4c93a845a8bdb046c299845f08c23a0474891871d4618fc32088f911b61ec419b88e68b0725042d888a90b3a10c4105846508c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8c3ef89e902364c1450a940f146d1f7e7f183332582285234cc433018e275c2cf952b14161a644f6811b260a286452187218b5a1bda34cc4330b621bdc1998a188b3751e4468933c872f29041cb8901018e21ea1cbc3970b3628e44ee8a2f0862046ca248a1e8b370e5c2cd86690d3242ac4e946998a06211c3ab8699210e289a34cc50310763f8c34c811b27e6285234cc5031876211a1cbc6990fbe0e5c3908901947225ac9f689dc8e431c844b0948b13a11c86390887b92c6522c4e94397872e1f7e4f489c70fbe27ca1cbc39713a2289c51787df8cd2167485543978fbe28e44ee85b108620e5c37b80d3143e0ccc50747df826216c4334872110f6274c281843f117a20ec81f80d10f1651e499e819700051c862cd84330fbe1c8234cca45146628ac34c89ec91ff06540c98abc91fb051482743f187e250b2072c2f901c923ee1ff8e1491f30b744714185a1ba52740c248ada61622b247bc6f1025d23d6217843114c123ce217842d132923a647489ca8e871d0c8f148ef90fa5282474d46913a5239e3918ea891cb0a0416748e3889a4312470c8a103090f8663383e121f1237e35488dd8cd219b450748db8cd219b455648d98cd219b459448a7a1c647ea06acfe30f164beca3c938f0b1a0352337c049114d135e006866e82af05dc26b406180c2055a194d12506510b5e1fb82d681eb14fc07a4437885a10da0abc62102ad060e225818291ab10c437b47218cd21c82469c42d28e923460ac8002919f034c4cb48cd9fbe4dfa465c6e1144d23263498b4c8e9f0f4c50942739fe2105c3a78ff2808709cc023804304550ca68718328876f41841db8560918f189c2af48b3a58e22ca462c7e11f6522ce85c943911650ede83083b69187192c32344eb8c3e13aa460cd4f1c6e073470248ab9156159245fce5d0532391a45dcd05053e39a245cc62109191d2e08281030e9522de1b19530916b174482248b3a172502411b48b18e020002457c9bd1a2d22b686e92dc915714dc37748a985b6030a453d1d3244a1cc2452c23b036e09aa14acefd052a0a74a0d42959c920a5472f489d99c634a444e8f3a838f071c6708cf103ba33e2451c5cd1c55174e2e98e9291430844837489fa0c243642b2489d83b637ca144d061258e49fc14492d32815141e283859691374a3c80248998aa646f221bc439086e2a1244bc4bd096234b244ac21720cd0d560db83549117222c761489390fa09ba21ec47b0c1210f2448c24d259d223e3138564911b169c16f488b89363a7a444ce911d46126c2548e81007e33da443c03f23a522167d5869b1f5d220e288922a910314dc42b487f89523eda43ec21128d521e601f804903fd21ce4bc896902d626aa438d22f251e0c3a079c0f3205121be1f589ac81e716a407984c509fd19d633a92350f3111d6437847507d60f7c510486f88ea289c1f28b6690c343d45ba485d8b0a158a411c6eb0dd23eea407d2f70d5e2fa47aa479b81ba1e6a3fdc26b0a72488c2b047eb9e7638cc0ea8d288f5b3c64694849d1e45122e2458c008f3703b4126474f8b0e030a39fc8570f311c9ea3285608d9b10b4a56466581ba21722f2c2d9089a52842f1c35102f1171e22385850a720ddc11380ed03090ac63059429056209ac0dd824d19521cfa260d2fd082a4bfc0d68123057e135c96742d7888e3162154c74f0b9509561a98c7c809f10a40ae92450f3217440274217802a00240c241a380761faa0c4c693098105a6a2992a2819306242e1401782d22eb44e180c9002e085c52981a31b821f54411421788621e6c22d41a394da50445294017a0c6005c064833d098a168c38a820f0b2e14bc818867d1fda1c9c9514169975a270c064801703464144262852f05ee41b4a7780c50cbe05a4a3487d50fb637043a9880f159505a65558169166d068e29785e30aee47420b4c52b0c7e1d8468884808193005c3668bad138621bc0648a9102d2068c52141698862116c3ed87ab0fae1e143ea8fe30f16250c8318ad1267a51e49c792bf02020414081818b0db21fec36d86dd0d121a2c62694911dca2dfc584827507be190415582a90266095410b81690b95068e548843108b61f6c3d587d51fc61e2c1f590630bca16c4a0691cb267a4e3c95f8b99031604042e340c99386005c5d686cd10de03249f688ab0a520c44332906314a6082c41187d50fb61e2c7f18753267a51e49c7863d02020414081818b0db253dc36d86e1189a216c53a92bf0dba1a2434594910f761eb452d877d24f2068c33682d6904751a422e8a6507d22182064c9c327da22ac064882290df21bc5dd8871176e14a431f877715aa2e0c2d88481085a0f7ca548689209e3fa48e587d50fb60314080818b1fc61db49c781410db21b840458b9d29222c32438d2e1148d21be3bb886f15a216c499983eb26f224ec5cc87d50fb604043c58fe30f5651e495f938f0316171e34486d91dca52442e3486f8eee2b544a580c890d70b4442c477788a218aa366cbbb13862eb43bb93ed14da5044529886b13b61ccc366486ba7da29b4349852926f21f6c3a986a70c7e2a2a3bbc01713861ddc43540c98b6214a41f5937927f21f543ed810502061e2c7f1876d0ea651e439c938f0c7a0634347868b0db61eec3a5808501920502435cad50c56113c378800110d31b845ce4347802a) (ReplayFast.packedGroup 6 0xf5e8b3811d23d647148eb91bc87430f4c9f988550eae21443db884f0f8e1b8422b8405080651443e983a0879f498436f856b109e1d4428740d38a52034a1cbd3f307a62332180c301254d0dde960842d07be3fea180d33526fd094e3ea937e843b115428e4197832e0f3c839419793f20f6c5104175881e0b749de410f888648f40ba80e10451041e18a87d481eb4344a54408b8b8216fc284854e803f065c00f808b1469034e932857924a1022e07a808b1432282c21794690faa1ecc7f182d30d264ddc93092c1011e28ac521930d13d9022e50680f5020e10bc3369027139a0b4ca3492e90dee1a4c3ea80d30b624ddc04594d513a1041e07a842f0cda413c06292e908b61f6c3a994d9142d03d651a80f51482041c3bb810f141a19b4a3487d50fb61e2c7f1875328f24cf495f938f29b2062c08086890db21b844018a28820f1ddc2258715209e041c087c9e10cda51a43ed875329b227aa083c10728d252a422e93dd14060f4c4fa86ab1409041e0628131041a0c443ea87d70f163f8c3d79479267a4afc9c7818b00b20404344868b0d1e1b6436d86e1020e19b4a4182f304860b4416a810f0eca1f9c1298257066a27e447189f6820f2814a48853313ea193c50486410a4a3a8a07ac0f511ea282c4eb845b0faa1f5c7f1878524c2290c083896725f215e4180873713da1b84a628a2a820f03d447a845b0faa3f8c9308a430f161c5408d811f0a6627b4a3c92bf271e03540c586890db21b8451d851d145618fc2ca94911dca27fc083864f24262f7207ac21d0602022c9be80f50316034c3ea87d71fc61f0c3c287af24c2005c0de83771396255c4e8842f10b21b841e9900c86ef1674a80430181ea1f543c58fe3068251e499e92bf271e062c08086890db21b84a488a2c843b03d43ea87d70fb61e2c3c28753060210c410e4301939619b4a6c89d4843b16749c888eb043a00b41804107881a102c2078445293210046ce917681eb529c474408b938e409c4f0401f81ea022c00f8841067d007e0cb801f108e28ca00fc0f50116065c1bb801f13fe28644eb93dd07d210c43ea881329ae3f8c083437781ea022c0cb84490b464164372865f13fe28649ee86410fb61d4c34986a281eb022c0cb844901ea28cc50c83771082259ca0889ed036a0f5c51543779466275c218845b0faa3f8c960940f020f4fcc4f68a43260a28aa07ac08b032e1b9451a8449003e21041bb84d90a5203d42f2829308920f4c1cb83d30d2614a431f86a7103a207c41088291fc61ecc3e687cf0eae4a64a0787352a7e116c2bf85790e061b6c36e8107080a0c6c120827d0f4e1ea43f8848d098612fc099847109ba19842e545e58d26112422e87d50fb63f8c3a986a727e618fc1cbc9eb036a28a207ac8410892278c0da8a13072e3f6c98580f5018a037400b876f049a040411c44d992be25640da896107af13649f94377803e21044b494111435022e198833306ee27fc320896713fe193c51d80b1011633ea1bbc19708920cc419982d90b461c54436820d06461d841bb896313f627a4294864107ae407451183e30c9e39ca1ebc8cb144e4e3c1eb8489909e21443a887530d890dde38a844905b208343b0832312d212244ef83770c82193c4f580b10116348a244c449041a1c5416c837708ba1f547f1938f0dc228b480e85e486ef0fa424483d306ed136626c8854908b1b84422486d832e211e00f86e48fbf168c2de474fa0ee0c3a26dc4490cf617f4398437791c627e200fc4db003e14943a78377067e18fc34986a7103a20a47f187570e6a1f7c75188a71d4d1f7e2dc884705961f7c313808108cd211e757870308ba28d23a7c3370c9e18fc2998ea289b7112438a82d906620ccc32780b10e9e136c31f8ea319f631042dc87611d5e12cc742907721fe256c4e493ed13f5007e51889d509b6285c00f843108b61f54a6a8fe327e628a23f4cf651f4212cc6a347df8892191c90f867b0565007e51889d513d6285c218801e8ec3100447183fe8dcb065c93b86e48e9f149429489648bc70b6422685e28dcb065c9628a3513b24fb44b44699a9fe11e469544db92ca28c49f689d4872f1d3c50a4377942a257c9f689cc860321b409883110236166c4f040d381a6033c06689ca81a7255c069895c800f05640034197872e1a645228a390602065c1bb89f3036a111ca5c437792d614a42d89411143e0ddc50788dd019e51a482487610faa1f5c3ed868902021e2c7f187af0eda1d4ca3c938f05e6050446f818b0db20a94a488a0086ef25aca088a1f089a0cc416c8a0127ba1f543ed8fe329321eac3a992bf04ea49e434d83e90556022c51f4301948a210434288dd09c1065e5178a39148a065c4f994b912d614a41918a1f0d26504c2d2837701ba03143b487d5103a050409e93750d9a1174353807b0202280451283c50c7208e4131830100e60b3a0cbc96b148a14a451785b10fbe283c46e80cf28d241243b087d50fae1a3c345810502061e2c7f187af0f9a51e49c782f309b6065c37287e88fbf504450f8a2f287e1f549ba833114011a6634c8a348e4319947ed44e18e7a3b2a1cbc39709c2291451c89dd08624fb44b59027141e1f7c4f9811b260a287c3908a488fbf16c437b8333143d1386270869910f628ca34cc0c71481138634c8a3313a6140c270883b140e)) (q (ReplayFast.packedGroup 6 0x16942ba8fdb018a091c0d892670a46111c113820d0e2a19d493184910e4e088c37586e90d120a1c874833111861cfc03c923b00f6032408488c3088e1c5416c820d21d219d409080dd0c7e04ac1f483df09022a5a084c141052a1da406a8a9c81bb111c38a82d9041a43a409080dd0c7e04ac08483e309022ad2084c12109022a6a06ec29515f1032606e81090c7e0324095cf3303b2126478f4109852a264206ec983104e26d2064c3df07d22632009c013017b169404b80170aea1cf42df4013812e005c12381b1088e16941138fdb0aea083438a86750026498c3248537017a130ca4982ff056502f604b80170aea091c0d88fdb0c9216349318715041a208c87192e5074e532a04bd2e106fe025c06480dd1fba02f206ec0971fba0324021904f06fe14fc36f926100022154378875704aa51a49ee8ada81930dfc5ba40bd8dbe4b5c2878b1e812f0dfc06480970d0a2e0427040978b4a14fc106871508964b74827839f277a05c4a3d80bd0b2e539429e94650ba21ad404b82b281930dfc084832316ea2ae4064873d0b4a170429f8c83025620dc46640c98e2a0dfc084853f02ea037406488f682eb04242d2853f0b7a04ac47b40dd848e005440885a5088e089c7ed80dd0b7207dc0fc835d11860cc4181944321fe1af41e78aea825711342d2820d088e0b64123871708520054143812b0a7a141c1ba40c9889a1694106844b25ba4c2c97592a502e2180c36983530e2e0b6416e817500420324896943c86ff2f6c1bf86df0a7e1bc4084888d0eee2b0c5ec8b8c86ff0dfc38d873d297910e65e3845a86ff2f6c1bf8baf209e010c1a08255821214fc3a683f50872196c04f943d29a2095431d443982121d342258715089a169429f820d02ea4ef438b80bd28410dfe2d28109136e0cc42238fdd175e2ea457e85290dbe49841f1848885cf10e422b8bd30afa0b9a084c37f25c204245a248378866535c1e98b6a821320dc47792e106fe042455c48efa5c226ac1bfc83706fd0c561e68314911b1cf434388611fa120de399888c8ccb19ac3348b2c86ff2f6c1bf44c3a48a54721bfcac3136e50445a742118e2a084413442a18e2a23ba134c44107e60dfc261834b210250f4134429f853e2f7a139d02f0001088e393869710d9059605e883682af18a41df401382ca05c40ab8273002619920b2c81105421054223822302ca089a139c17702e2055c135827291f32974596417fa5fe13040d6817e91eb1b7ca7b48e9aa2e5092112d0fb1b420892308ce470c2237620b5c16b1505207e0d38e288e9f19f490244bf897e038c3b243a381b20e8a261c3f30985015601480548bc748e43a7410787be041a16dc569103d016608c8058842308442f140d981b20b6a3fdc20f0ff5239679a8ec891c72bc400048df904207f246ec3e3080d23365b793df170d232e0ad81c891571a1c4308fce913706cc804463b87ea239201ad4c9006916ae77a832922dd131e0d38020830f061c10891a4854f25c45ed8974809f131c228820f0e2a4b742d582a708964ef416e804e82ff00340bb863b02fd131ea64937d034a131c15d489387ea4b8a34cc8212a4241ac07e45cb8b964b92084c1092861173e3e28b4089870d2ca1e817b06ff084c47c429786fe472213cc0011c36151c74840358a6200d202ac055052e4eac13c44798b9a173c261446d898a224a0dcc6c9037111a6a7f869908f211b4234489789463e42446c53f11ed21ee71b8f31039e3812436c8ab0ac1001e00382308887028422145a9886210bc53140358b5200d4074889a907302e401045a78d26249226cc7150b4e136202cc5312599001e02c80070435135e06680cb16310afe36f8838835323dc00b40e1823a4dbc8b3840b034a06a407084d704e60afa3b2d36f082e459c9b892950ec9218ea6e811d22ce06a429886d723ae45a23dfd383002d0da601c90ee85cf0d1421a87d705ce1efc1b442e78faa1f5c3e5883d05cd200605081f51001216685681548217421c3ea87d70f1608cc08582308993167ca95429f8b52132214cc2991a1a3bec14f8ede8fe3207c3f84847881a44a2410c00d0012072214cc82105320a9468c48219e160a5c6ac481f903e225c3f4481f895612dc25c8d30901b37646e481d519c1200e6a38edd094a34e23f8cd2f1a891f4e19b86848f9f076c67747c7992a0ee23dcd07700391ede37c80008e9f19dc3a7466181d619f4330476581420aea39dc1fd014e51c2178c44505e11b9636e87ba8d8b52144184107886a041c9bf4667898a2f5a330c5a72315179608f85e48127177c04945e5898a0b942e5c5970a6e06e22cac66710191366262887d0a620b9436b832909221362287d49b28d113fe9d987b921e5136606d91b6899303a4262853109fd130e33c888c846f132c11b4301885e0c02021c44b0b564aa402144078dbe4964a07425184a23b8a1d1c119004106762d8819d0dce1cec1d18851080e497a0b6c16d0806533225fd36f22ce105c0d281a90576092494a40d184160342238c59d10c5034621888310fae2f0c2d884310b3a20c4a8f91cb17c61f5406881590f16000c11944558a2e05520ecd17103b23c52221c09b0041108e1ef937e880b040489c81fe82f705cc0bd802085b70b6c94a43db8992108a122c3890e464e52121c243048a1f2a134c2690041) (ReplayFast.packedGroup 6 0x1054205841b03da07cc0b2826f05161cc438c90f110ed0a2e9819235092a0a2a2becba329aa063c2bdc3a1172515ce2e185598bd216f229dc53307ae0e32281cba71742140c53f411386561694208817702263fca1c3c63f0c822c0a0c7c53b0236063c50d8b4f16c20e1ca6a8b48870f0f4492a88550eae18549bf838714d5063e08d818f169d0e1e4208b12831f4c1429d811b22ce0e1c5358b49143618543eb883d031e23b41c68b5d0b46140c5b1418f8aaa063a16dc53305b6170a1c3d2af0c1a1cf20b2d48702ca0e1a29dc733023614ec5a486e10a66459c43194dd07ae0e345a78b5d0de207cc1e985251e5d14ee08d8b568467082433482328a1f1aac19a8b170f7e14ec2d881cb0112262c355899511e60f74614947527f2472c3ea86890202143a29dd3790a761f5429585251b82266a29dd3790ae218fc3ea87db01aa1fd442f4439889a16c456e86ab05022c5c21683dd185210e48e587d50642143e0c58fe329125242283c4330dee15e42d687c5215514067f5933886531314297839b065214720b4c52f0b4205a49c644f5aa2e475c1cd44f1a8e615ea276c5a12545139646d8aa70cd62b4a270cbfb178a073460744cd862a1ef2119c43f0a061e2445e883b005a1e2c121823111a208ca071c0e31a15130e0f78800898314eca7143a38746055225fc03709321f9488e4489807607d440a447799c233f46798c9119ed108e2588477100e15ca203c8b520f90fbe21d8be6874f21e423e4273916a411a090c27302410dfe2008c6706e71bd46e843539d3639fc8ff8dd4863b375c6ed84a11ba90bfe75491ff1bad0bae68281cd1bc902e605c814329450b768f39348809f1694808804e85b7459c08e88990b8109be29983d7214109766d580490f29091e2d28ff3223638bc091840b063905268e881490aed088e1d792ed08160dcc13541eb88622fc20ecc06b092904e6289922a820f33c471f802905263954167862103b239ac09c8dad09da041a09cce3f19e204e4083ce6f2646041a09cc1010c4200a461584a31e9e42cc41f91350fda04c409c90751aea02e48918e750be6425c12f82d305d60d1434e840883b312742fc8029234218841f741079c7e39d42f9823f102e35d476c825d0f26041c73c85ff0c8e4c4c3128e770002194c3568ca6820f205c6ba825d0f2e20642f9934f243e133431193d51cee1c6c33840bd893a47f4987400783d6088c399811b000e041c12381d907be168c1c68569084602f43ec863f0ea221a4389424782361ccc12383df085e2d849bf87d5062a2e72123c73316da2e1c1e9859f10362f4a083ca7514fa041c536422383d6001c1118a9315aa0f7c41893890faa37045dd4223957629d4813946909fa2dfa0f5c50f000d05d62808c430001042e075938c8177168460440078176001c5ed810b168205d4399811b173e0e845b2417595b20ddc0ba410b97b640f454940078176001c53a8b8702162aec399811b03b1042e4868b1d026216c40858222800f1cf40e58a7303d62c7c084800683d74984426883d0a0618bc5be40078862498442682091786214c3c887850b5a1b7c5c2859f1572001c92e417586662d9205dc0bb02ea04240f58abb10b616c437b822386662d1a0f5c6610666498442887530446299c53881eb14dd088e2d684310dee2d120f5c6930a4a508a0eccb6d07422d1a0d8d03125261af42b4840682eb04245ed833315aa05d43498b6082eb16c41ef88d2821314cc25f40bd972a0e845ac40bb96362f6c59f404f809e02f203bc1b103b1013e04b80172616130404b80170aea24d496e804f03ea07a4084844b209e169404b8017041a1c549338013261613942cb85370aea0e7c9de80bb00ee130c111916102ea18fc75784f5232d076646287e11e821c0c7e341b18d7a1ff43f08fb50e123d0a03bc013012e005c96e804f03d20e7c827947b26161c542d280ad24ce01ec10684e5018a148c03b86d922c2148434481b10e6a21443b681408363004c04b801725ba013c0f4839f209e51ec98587150b4a02b493384e5012e005c4db801311e6169410680770db2458429086891fc21cd203bc8930679013e04b8017041a169438a92670026413c98584e50b2e14dc225804f00ee192c36982b309e21c64461404f8026013c19e407783d6413c2d2844b0026025c00b926700ee0acc27885750e32197c0d883c5041a1c5498584e50b2e14dc29181d90dde091ca3b8828848f1aa43db812083d7413c2d2844b0026025c00b926700ee0acc27887190cbe06c41068715261613942cb85370a4607643778247289e20747f18b8d25122b0a090ceb502423afa03bd2dd036207ac225904f0b4a025c00b820d0e2a499c009930b09ca165c29b8c65008615d42df872326061b4c2f381d90dde21b42858935244e09bc31f8eaf00ee3a12137c0011d621bfc72f8ebb1c9233ec70f84eb0cda0e745c842558cda2b02123c18f171107661fa83408363112c82785a5012e005c106871524ce004c98584e50b2e14dc6328575040a06cc2ad855908d205d65b491968213025c00b92dd03ee07a43258108825747541df41218dfe0002084c8c3208e223a06ec7f105b603743f484af1edd037625d950481932c3c3618aec8027091c4088015002609bc04b80170b4a15d42df873d0026048416c8097002e))) (q (q (ReplayFast.packedGroup 6 0x7a145d077249e0e2a0f5c4d10a5905ae0e2816b0022007c06c83370a6607ac1ff828b15364ccc577428b87d639bc2928b0085131bc4000824d8dbe20aa124c147237a15248e2421b86060c143dc41eb8a6607ac19b8011038a05ac199940307fe0534327829523b61ee20f5c33700220ffc19985332806296419b81c5066614cca01801107fe07ac0b58303060a00720f5c64f20ee341a0e2c6610e81070e91594e4836313142988147007e424c057416b972e069c06c81b103860cdc199828900220ffc3278acf003e05ac0c88e15221a50720e1c337160d06c619b8011003e05ac06c81c3036221040e28b9914f207ac55e41c58022036419b801f0436070c0e2421b91fe064456841c5803e05ac47d41b18022007c06c833706662bec5a68b8b158214cc0c882772806384a0b5c16b07ce0f545c5416b95f60f4457940d986660cdc0d3884101b200448b394d5038a086c00f816b060605349b7840b082a4ab40d881d082d714cc0b540d9a6de105c205811d22ce53540d38011066e154c0dd81b7073609242f1864f07fe007c06c857d07d611ca10dc11d0a6203ac36b91690a9205520d8c3ff0c9e341c1f583ff01fe06c41b941d18de20d9a0d8c3ff070505ae08e81b122cd0366008801f023a459ca6a80d9066e0934420853305b607441ff815522ea1cf40b5803d048a2dd20e8c1a722ce155406c824d26de105c20594d5066e0474008853305b6193c1ff815522ea1cf401e830f048a1c8c23a8df11bde1be46f641b1a22605520b0cbbb0dce2e5a073c64f01b9038e40680e3039a076c70e40e399f2074467240a18b4e2b1202bc441061e447c1c540118022210402b838d0b4602845d78a83126a039c5d440a182c200441c685990a66015c42080a1066e06c4218845b0faa1f5c3c5878501c506c62d18a950b3224d40d8864f01ba3ff421e8a70836310cc2928669256a4a1c42183c50ea6081c3548dab0c7203720b0c011071a168c49a80571082038419b81610362292c52a8a4f0c8610cc2928669273506c600880e1071a168c56b8337002203844208057126a0e342d181610b3214cc05080e70c9e03747fe843d156d069e1c685a30e7a49ba073c63f01cd05865d78a9b149a2b0432180e68213182415940579082004405080e1126a14cc1c685990b46015c55f8acd0b8a2b1a02bc109175e29fc5d085030cd220ec3c488bd0f16015a084ca8d08b61f543eb878b0f0a2a24071d5010436015e0628167080a0552008c0110892168c19b80a10212058407190590b72198431f843d0c9e015a071c10902c20044050867d06160c1433b80e3034e1c8c96241a78892168c3968bcf0b720d341d1410982120ccc07084530aea1bc400884490b461c5419b864f108202840d88001057e001c0d3828b06f60dc443a880b060e4b1c0bc815505fa4d5a145c4490b460cdc199872d056616e4185830502aa4b1c43a41a7a83a43fc9d38305070104260d38ba306660cdc420857501c2004422481a70362168c32780a1000e0fcc1a590ff02120c0c18290590b721d3c30641b196062be454e8a5715ca16bc46a41a78c7e0044224816107e60d2c08483370c9e0284299805682c315d44208337000e2bf432188410aea001c070801106662eb45a78ac316ea1a4c1f181b1090214945d44109a45e51f403740118e7a0042073c5250cd2140202bccfb1d4612bc74240118aea0cdc1998beb0022015c5d78b4b15f22e945d086410cd21a4c278405780220ccc0508beb066e193c2ba8841039604c4003843d00ae483c073401197d60cdc05080110c9e15d4420843d0d0e14ec31f8fc88023193c299801081cf193c76188bb160102464078091095e125c69e40919a62128c7ac405789163b0c74f8e8f1a0a015c015809115ee1d62072cfcd1f8a1a847d840a182a60f5c2d1926701ce0284003816081430f5c2d181090656054c93380e70142069c14581f701c90a2e0a98572834f051c0a6815303f60a2c18488a882c30f5c2d1810902a6069c0b081fb0ae5069e0fb838c8213054c08485bc82c30f5c22481530b46499c0a3814d063207c40b083090e6222a498184432306069c1b3c2bf00010c6605083d7089201bc0a985a324ce0cac1008569063101be947847d222e01ba18ccba30892054c0a3814d066e0ccc3a7859f0d7a0acc32f91db026a2ea4327863b06ce2b8c292831886cf17a41b3863f07c637b22f4cb77168614942d792648b3f193c2f487230ce219242cf467196962be45d288dd16e11926292863f1f4d18ee56283cf957e2abc29286d481cb0cdc3278449029a054c19980e5048a21c48ed83992a261af42f4860d003a0f3c31f8bdd153d0f3e2d883cf152223545af460d803a2ecc57f8a87158e1b7c1f486c48bd317a400e8ba08bd300742cfc3cf17550f5e0a3814d02a6039c39e85c30aea07ec0fb81f10b0e22a42cf844107ad167e343853b1da9161e2c385c08a77001c43043098b0e16f215dc85d24cd058618482fd1906051c0a680a1066613042c3858b1152110c15d81608983054c2de4161834e0584a8e43d78142026c2218ccd09810cae0a985a30b810a2e050809b199a054c26181fb04df16142de4165a666007a08dd2e1016e007a084c1f1028e08e2070d4dd10c60424195811b041e14cc9b7811d22ce14ec070876507ae) (ReplayFast.packedGroup 6 0x50ac11d930520c60d6c0bf820f0a7e09dc0008315216a0fec149826506de0dc47688e9f1ca6379476a8617047e17dc95e86ad0f261f7484e8653091a3b2c03188a320d239a218ad1bb0b7d09de11d930506b605fc10783b50aaa170c35d801f0dde22d4312847b07fe0db41b7837105260b1c24582770eba382477c91ff1f7909de13b87051c1a076c6ae42779c1e076c6b2404da0c6083c214835b04ee0134a7d867706e20aca026c23b1fe204049b78277273a18ac2d1817f06b6007c107804d0a12165c2a7855b05ff020c07bc00125b61b8407b42e981ee46a41b940838ae218fc757918f08cd013613b820f08520ba4a15823b26de4e7431585a306b605fc29f85bd0b823f4c2aa8315009a020c29581d38a4a26dc4d883a11345020e000833f0526020c1b783b322f24862041c02306ae0a4c132808306e2012c73b869d1ce9020e18c80831c82390c727861d090e42746e687e32029020e1a9825f0c3a321c3c9404d885201347378e8107fe0db41b7837105260bfc722404da76e007c19b804d01620b2c1638c06809b008c1ab80570c9e0a4c026826501f6391417184db04b2074c3c9860f0c5242740418d3927f63452041c083091a3a4219bc36f22f23c4478d849d1a410c5600f886f214a0224295824502ba45e46a686fd1a95091600f886f214a14ac04483c519ee509401e824506790b1614986c684ef083c214835b058a168c982823b036e09dc35b85d10bbe30ca162c2c50c5605fc059835b047606f413b847507f617442f1864708e60ce2162c5d9047609de0de8354835b03340678a6282ff15d40d6834506d6029410283c5069a4bfc162827727b21ccc080817f126a0cdca6e85730a1a1594436862508d203dc1b9843108ae0dfc3ea89a1062a269a1bfd1a917610dce1d08a6886d74bfc0d6826b0e8a15ca1a6c34525fa105497f81ad03fe4b3c1a64345a9ba4f6419f40f7972229dc07b89ae84ef4f640d6873325fe04a444f92fd082a05fc49a833729ba0d140ff92cf017209ac0528b8d17460dac1b98afd04ee2d3a1b9cd8d1b2612ac24c8d910a1a363a1b5c9b706cf2ea40668a82868b4f640d6873325fe05fc19b8167058a0d9c10283c5171a2dd41a2850d0aca21b4312846917450d161a285bd0b32168c43084370f820dac2668b5286cf4bfc16292fd08361ccc0d681f500761fec42e85a3292621845c68e79079a2dd21a6c0a504d50cde0d6887925fe09ac982840721950c2e33c848285f713142d594f2840736ac23e803f04050a967d08d4505960cfa146d2550d262122119c65f0d364fac3cc4019887e006411940d190260342145c6a309a61a9a119c5b1046509c671d8d5d039a383210dd0df04363d1c3508f3e8437437c10d869f1e79086e34e90de83d707142508d50838b042c0b584b7093e34f20b5c4bb0972225a085c8031dba12f42538f8881d73a8c34e8eba81b318dc16f4091832e0f24511403388164fa2008c0110a660244019801f01d616848f04033812200cc19b8011080214cc0b580d9034e0ccc0e28147115e042c871851e838b0714019884100220cdc0f580b307c202442e68401066631a4146941c838b0cdc32740bb8b46136a048c3370c9e00cc19b80110a6621040b580d9034e0ccc09880bb038a024419b8011006607145fe801f0666069c06c816b108202ec90783e1080202cc0f58c691a0e154c631827083d702cc1bf41c5838a11ea05dc4010a6605340a388af02160e6c86380ba821746fc03583bf015e154c63140bba0da007c1f084010a6604c47358e551cda11cc6ba81eb1cdd02460598057065a374c6ed8ce11baa00ac27c861321661fb415290571b9a45341cc821a80af024440786af181500ce19b82e30176015c019810b06160d3414582fb0c9e14cc00e8b0706ae1904724846b1d090a2e0b580bb00ae00cc1a6830b0022042c00f81a710660d2c22083570a660cdc171830f029a05141b3837d06e643a43bd842900020eac3278875160e0e04710828b19f90e061c08e45099e39021c0c5f304b61e4c3cf83811cb6067c70d4381899e1a8474243739dda48cc270436788820caa1a6c44106f60cae159873c861700cc085843c851707346ee41b19c3e07346ed403380ae00cc330873c80670bf41858057106605ac1a584410a660cdc025828b006610a462e8c31187217ac5f24033860a015c025844102d60d2c1458319061602ec299833707520eac1d6873d000219ec0d88e5b1ae6384c71e8e570066396432693b886330c6472785f51c810c662fc85f71d1506c602b816b0e7a19ec05d83ad00020eac1d4884100220c14220834b00960e2ca3f828b0616069c299838f066e0b8c098918d0c3e0c6482081b119c90c667228d7119da390426890130c9e21d20d8c61f2082335c6798cf709a200cc5838cf50c9a21d202bc0bb02d60d2c220853306660b8c96285c117d6307c2c581b106160bf418288a3223e015c874877b085243c41458001075647147478e531c4e39a476a84890bea13ac68241b1866e0ccc2998ecb1d5a1a7435094d2817702ec2998337066606c473a8e6f0d421a7473990e11ced02ee00883370176071400f830787d62bf20d8c1c502d60d2c2208305070a012c962911e81770f142998011066e0c1c07584c501764e340d8864f060a43fa183c01107da)) (q (ReplayFast.packedGroup 6 0x1b6409f91af24ee0e7a09fc505245a496c79d837d1b5104ce1f5845d0fb61db49d4412d846208bc2bf857909ba031409981e1045504a62d8852902620b8c217866d28d201fc7f490490fae040434487af10d633a2091cacd018e2b1a088d22f2a49004e97080128217004455240bf8faa529a030c20d0b461c5415880bf0542171c911851500c1041e95180f781e201ba069c4630dbe49b204ac5b1012903060608428817f22b411c40bd8136130a045c10b038a05ac0f58d3a80fb1744639405d8c7e4b22028c5a1240d01360268ae116150136335866915bd00f617180bd12ee032c543400f8c36468a005c35b001e102c045800b00c2509c28f853304720144a328521089e114420a817f009a45ac1db88b504e6017400f847b007a01f402380b310ea305c19f8fef06fa2d5c3498e991d9a3a2473184bf1c9901f618c81c707fe0a4c60b807d03b6306a01ec0b118ea00f4149807d065a31ec1c1407d9bbe37546d188251b9d017600f847b017d01361ad800f01160184a13851f0a6608e4004844f08a205fc00f822d0a7e15542dc804d000201f40448dbf1da23a7c682861700ba50942468d890fde02d43b381111b7e3b44682831701620adc734407d804621bc6df8ed11d3e39f430b805d216a0fec246829306ae09943f68e5320ea420c12c40519c5e1e6c9de404d8b72013401d804100fa26ea026c44f003e42942dc840b18de03dc0268ed11d3e39f422f872d22be0fec747837b0fda014472940618116008c004800f089e114420d840b082a05fc1ad801f0a7e047411a80d3020e048c86a85190b82089c2c68567052222d423d8129214a04b40c48293027e37446e48dd51ba6373c1fd806106ae09943c98dcd0bf2097a09fc35b116a11ec1968265027e0e2c74488050e461a74743418981620ffc634413f84ca0e2c40287230d66183c312813f1d321a7c74a413f890e1fb40288e490d42392a096cdd71d223a9c7408e6f065a186424383ff04ca1fb40288e448253047409482730a562222094c35b04e6074c4444123823a04040bf820f0a1216cc2cb82270a9a03dc2dc8101003e048c4378e271cfa37940e691c11a09048e291801f02520fac0914129969e06245c641238112148c09f410781a6003c11a817f06b6007c9df80e318f61b42069c00f046a0474080808b089e1144205835b007601240208e2f01a61594083827308d1041e0bf801f214a26ec0dd8ba281a7003c205808b008238bc024803b046a0474080844f08a205fc1ad801f01a614642c68567116a411c02b90a5137606ec5d08b4b26d214a43498d9881a7003c205808b008238bc024803b023a0404227841b02fe0d6c10785090b66165c2a680f70b72007c069886f09164d2c3d640d3a0a6007a045c00f082a041c069808a820f1484265860681a7003c22784510836102c0bf835b003e04740918129046a09ac29c80ab0ace36ac14880d30c16091c2d293bd075e0fec23a850904ee26ec7368cf1010e0c0c0838b0081a7003c11a826b0a72159c22788b5025211441ad8dab02fe047405581010836007c86680b3025a168c43e90470a12015c85289bb067a0cfc13180330cbe06ec5d08b4b26d2034a0ddc2e9176104b639e88b506b6411c245804c801f003c452800f046e1482045c123112209aa041c1ad11f2032c540400f801e020c86a85c10e7a4dbc831840f081a083c0454083a6de418c007840f081a083c041808b82f20cf2041c20f001e104c11d8ff10a120cdc041808b0e7a176a045d36f06b60132041c009041e003c209823b1fe2142419b936f02fe0d6c0458c75284a00fc88d80828117083c007841304763fc4284833706b61cf4a9c808101163412041c01f0106013205ec1ad12ed022e0458f97097a3e6a045c4a710fd01364dd8a891762522c5dc400f811614cc11d81bd009a10940bf835b003e083c8318ff10202142419b800f0e7a0c5445a847b010602f2007c20f0a120cdc1ad85330246003c08081bd02fe007c2d185970ab60bfc06cc47b0cee335205fc5710ba5022e11d81bd009a05fc1ad801f0a3e14647e9811d024604b418480bf001e15540ee808b016222cc06c81bb00ae36ac917843d058a1bd418e41bb85f20b1447140d982fe0ffa045c17f009a08ec0de81b703763f4c28f85190612109486a808b0aaa077409680bf06b60474135824504360bf415a873d01b20fea10dc2fd043509161e2801f0e7a11d485294fb048a45e402b41dd86b6147c08e812d017e007c32782f9211e0b2c164834d10de077485242779cde347c73541dd8a56022467b40e581ca221434e869f1f8502f65dc8b5713761cbc5d8404d99060d6c9b78ff10476048c007804c8117083c045400f8b4a003c9de404d809a02f486a90a0817b3fc411d804d041e142419b8339041e08ec7f88509066e09dc452942b26de4c14831804d085205fc1ad801f076a156c14885970b6e02f4058864f038e057432840bda9f609940ee80bd100a0e2205ec2930a46007c0b383b302ba45e419e82e3061e197c05e8345069b041c736434583be33bc23b8ced0f4a340205ece9319f2391c74180bd1cb90776a7d801f03ba45e4a9c41dd8712417c23985d303ba37542528dda84ef083c214804d04ed0ce639e8314866f16cc2a742778e7a09da18cce5d0f9e373a13bcff1114a) (ReplayFast.packedGroup 6 0x236046803c8117022c01e405780ae00f2069c4690079033e0628300812b406c134403d807a2e8a03fc8e71d4901762978169236e13d49c040538cfa112408391b6807b014c02e803d0526034a029cac900fe2a24029805d0a5e370436780f301d5014e029804f00ba00f47ee80df1b821f54a349397141101fe02e8431019e116a02ec0f101de03c403f803d00a6013c00f939707ce021c3ea87db0f163f8c3d5805d158e16c4a08809527f208c49c792bf16aa2e4c080818b0db21a2477282750f1d017601e80f100a6013c00f93970fb61d4c3b68087052602c42d2807f00ba14a4091814108960314327822b0c8249e433784d51a6101fe03f80f180a626ea03fc03d00a601fc077c10b151101fe149833f06460d0201ec053007a264403f8aff27da01740638a89153a2c142258777036a15ec572407f807a01fc54e80d38bda014c19f407f80a600f46e087d5294e51a48438a8915ba06fc582403d807a01fc544818d294e1f5c3c280d3159217b4218805313762cd45ab87f325f1034e54494a70fae034c10f8bb881a719f406980f12719034e297867d2062168488b92a280ff00f4029807f1fba034c02780df282206445888a091b8202543ea8b931852143a06fc0ef1fba037c55240ef9906052206fd4690fae1ebc3ea87b31fc610bc029820d0b42320c297805101be2ac4047810105ee0bea06fc4c50896083464182f729de13ec32f8679018a03bc06f82f505a204fc5c99255002e11b443e85cb0cb504fe22684290e2e0d441ae830a81a73f7402980d3133206444c240d38896014c3bb8fdd036a26844cc8397172501fe641805300fe034c0a4898481a7014c03f86cf137d01fe069807f159a50445ad8dc1066203ae3ea94691671034e03f9087019f03ac3ea407fa0c63f74029833c807b014c01e80d3151204fc027801f019e2ed421990870faa3f8c03f8b930e3a048c83193f316a901fe0b5807f158d05ae0da9063260a111c2838b54819f014c027801f00ba031c294812302d62e4c2278747036a3fc45bd844702020f7459c80cf0edd05ae32e87d51fc6418c9f98b5a827f014c09f89be81a700f402980d3021604fe06389b8821705ac09f40d380a626fc9f68bb4807b014c0858b9307a61b840698a89086230dc96c87d50fae15e47f18785027e547c9f9803d06622682069cb930dc2168c641820d030a1ddc0698001224e002c2ab855d04710616029804f003e1b841e9807f130a2b1c29493790faa1f5c3ec8fe30f9a1d449f987370e6a2ac42bf857904660cc426e80cf1549042e03f80530216007c9c18017030a4c144c2418580fe042c00f93790fae1e1409f8a89089606d4564410b80a6013c3998a89130a4fb4563407f80a616c40858b9300fe0614a0888130dee0ddc4d383eb086210bc1a5801f15120b5c4cc4185934201745aa407f866201fa085c053266621140c4801e80ff16c422686ab050201fc0dd87d50f163f8ca4c8231271e10741e1407f80a60f141ef807f162d014e0988053030a06b408581d303b62ccc068884507d20f7c5c98add0d562c5a0edc33303a7014c218810b0b621bdc0c280111621042e0c2857d021506b60c2857d0216014c0c6c4310fed06160299027176251a43ea857d01d73704564405381d651a43ea8fe31512014c2d29261071a4abc39e92df003e15d45db40eb9512014c08d88410b4a28241c685750359014e54488410b4a0834641857d0396074c0ed844b25ba413c96f930b02ce0fac0ee92b30ad216e40298aa50b624ccc409878d17262c440c5844d01d610b458b810f0d560d2c8dc82870c9e2b741bc910310e903ae420857d154a204c588844d02ce16c43c6818b039616941068c8308b251d496c87d50d121b6406a811f25de123c772810f051e0612029d2dd03ba4acc2b483eb02ce15f4098842f28d21e043ec877f03c62b2402994690fae1ebc3ea8fe3085e413c062820b10264fe495f818d01aa090c24788c303c2197c34d80ea83c30bcc17a802905aa1d0a0eec1cb25e1076e39e81d3a55e2a220e6c5750ae507165f5801e829314bc0a441bd838a3f240de8fd0838b071437c87051f7d07167e586fb1f6d06f637f8fbc83771164a54842f162d06b65958b1717b62cda0c8c4fd28d105268e885a5041a0644262822302910646262852f18da05220c4c04f151105ae3c287d7294d04fe9f38bb0826725c40d68a70825b135c4d44129835a2a3c0658b3a81c7038c00f408587aa2d9a01ec03d14bd0176042873d00b9021609893ed1512013c00f83eb08ba1f543c59479010a4fb45448131009e007c1f5845d0faa1e2ca3c933d02025044225871516ae0a4c0c88b9306624fb4544820d025210e2042c52907d611743ed87530c7a1db43ea8fe30f164fb4544818d025a021c04288d70b624cf439b92bf0d161b6c3a586e4825b14a49d4405d8a5204c49f68a89009e007c1f5845d0fb61d4c31e87d51fc61e2c063812d127216c4a069411267a51e439b92bf0d161b6c5c98b5b0202062c0c686d90dba1a243dd94910e96017432780b1010a3572096c13127da2a24027801f07d611743ea878b0fb21dfc3eb87cd0a52320c952865f025a3ab40c58131009e007c1f5845d0fb61d4c952865f0d4a1a2497586bd0c061f543c59373002e1f643a885a5041a04cc03d81d50e22)))) (q (q (q (ReplayFast.packedGroup 6 0x9a475642c58b4215d41f981b304060b1410280a70c9e06fa162c5a30aea06cc2c285a107e61584102830d00d60c5c96541bf857616dc16281be862f06cc1f98575040a080c165873d05750c0e18183171d0a088c74a431784d208d473f431583ba0964389430f87e60d2c0fe873b014e102c3e342e78d860b9a185c28104563e62181ce911d0208bc75142fd841e418c08e82fd04710bfe16c844d203a238217ec52f22d2014449a912521750bee1e283be810b02440428aef07962ba2042c3c901090be66ae82811a6d0bd61408cf285e7355c6ae82451a850ba667a822b19e50b7e00090331cf21c0c75a42dd8002465c38187011d5d025e04b801685af16e46ae42d59ed63e341188d4c85373a8c1438e80849f093c14d42ab9a82088c6a5429b99e633ec1178cf484c30ad4024871e849f093c74282311d29093e12482871cfd081e11f861b001e194c3d087a90d7e47920ead037077d06fe74282d51d5d052e2d2815102963fca0d0c66d0b4d04f63168517092a036ea908154819f14cc8e2926a818b33c473881d51c2902f68f9877504c24172043cac3017a27bc02c898707d611743ed875301b629440438ad7018e2b3c0628128810f02f44f78059130e0fac22e87db0ea6021c09e8acf019e14a43368aa906622acc34981dd0d4d04f606d8a510b4a01644c380bd13de0fac22e87db0ea614bc17b879d025309cc0d040cf817a27bc1f5845d0fb61d4c0e98ace818b14bc32f866b280e2aa205ec059027a261a043c059130e2a8456180cf155204a40e3844713de021c1f393970fb61eac3a9820715ae06fc56785290c8202f493c82ad018a197c1279392840f2b0c09480cf1552031c7ee8ace8253033c5548ac30252294209ec1c7040d033e02c82e30681016656180cf15720f7c09e85a30e2a004455480cf157210d422b87d50fb63f8c3a98059159e19b40e9413d819e2ae40088aa91e6e2b5a067cac3019e1cf4067829b255e2942067cac3027a033c19a8ab2819f033c56780b7040f036c52840cf80222aa422285a30cda033c8138a50819f046c11483eb019d04f65618aa100222aa406d8a51016e046c56783e70cda4dfc3ed8753040d036e0948aa9053651a438a85a3204e1f543ed8acf1fc61d4c09e898700b313149308ad500b221f406d938d0cbe0774351827f0d262aca09ec129155251a43ed876d0faa3f8c8138acf1fb2032c2bc87390d124e040808273027904a610a829b0022112409480f78cfa1314297938d01ee53ca14dcad70866116c0638729159d0256226809485231cf4317427f823e4e049c68689292d081e079927883a703cc0d0c1dd0d51067e0fe820700ae1a6485d931b244605520cdc01f02df15d4003405f8d0a1a1c02680c91f71008e14d864f004607bc0fd81f5078a072c0ee8ddb1d5e387c0ac81dd00f62b0c55093dd0fb61f643d5875102d60ab4155831100be05bc12c81a082df017c0ac87790efa1dcc3d3816f0e1e0e7413f419990ba49a2094ca51130e4fb456740bd8eaa1172011c02303f624d48f74023825202f40fd864f056a008c03591d7264224d418480b90a39008e09481ef03f6008c0e9838c80470ad41e08001002e0ac4162850d004615141408e16804701ac05680230782000481b8e1d1b6639741488d7d0332066c05a824110ca067a15ac2b51d2a3abc1158e848253193c0fd893523de0aec16b81290e790b16162826905023a82162ce8303c63a02094c131039607d40fd853f0c9e24d48f782c5190602f42d185bd05ba04a415a848f1a1214142cb85370682112442b9392825304c416e8eaf1d0a35fc11581291d2a11242478d090a0a4e4c440859685af07ec49a80bd078a1cf42d1838d12f226dc06889c085ab061475142c597f630c4620842318790aee75c8e8f05023b0a15ac2b5048a0a0473f42b59d2608bc74142b19d5e151470f42a185420ac47b4822b1f450ac611982231ee50a867ca8f5d030a3e2a0a7d1d7022a23c205ec04f03ea1694113840d223607ec0a780d704de02f214dc1ef047611440b5427784ee3f52148d0371a1222fa147c07d22a500f6259803c850f12d401e4281896200f213bc527007909d62b8803c84e714ac01e426b895e00f2134c4ad0079099625c803c84c715b401e42598ad600f2124c4a90079091e253803c848b129401e4237894600f211ac4a1007908ce24f803c8463127401e422f893600f2115c4990079088e24b803c843712f401e41eb897600f20f1c4b700790786322803c83bb18fc01e41db8aea0aea0e9c153049106fe00881be822705c4089414382860da2007c05b001d071e098804e8383004434041bb8b460b7a0dac55b0d7106b62d19512832f0f9c1ee83d115cd02460cb809113f506462d2911b007620b20c6c3290ccd06262ff9360830b12ac01e41759fba007a0b5c33b00220cfa09bccfb1d4604dc6da41698d0a3d047e08d591e160a6c026413b827641620b1c47b00ad04fe0ba87c88113022401e41339c623ccc0ea8d22825b04b40994123807a0f8420080b104ed0276051809d0041042e10381c7003d042601e855f208e11a2083c15f02c6038e0ff80e2815f003400a80ae81bb037401e40e781ce00f2079c525007903c68e9810908fd03be004800d200e0702075c03d11163a3a06fc605215d000e0ac802f0005) (ReplayFast.packedGroup 6 0x9bc18480b5088605ec40f40b587e60d2c0618393082e103ca3881e92899029e00f80470086029c1f98205035e042c0bd81b329f6053c32780d2814f007c02383f3008615d4a7d834b0c9e05ac12780a1889a40dc96190e68087011c00f8011014e0fd404e804302360d2c0d394fb014214cc02b82b905861d8c0db873d088a06b41c18ee903da0efa050c0a7013a0fd481b80791fde14cc81b801100e212540898631022a131c1df407180e2036a03cc011211614cc03c409d8aea226a036c1ed022e446a02fc05f1efa1a7c7b3405f84d20a1c6a44043803e011c1fa80a70022017c04e857502de1d7c03680a10b721cf402b8043206e0b3a050c01f008e027402f92af02dd01b600f8047013a017c0b785a50aea0fd400882b90ec601b4610409d80be029c44d92b3000d017e05383f500be027429980ce813b017c05383f511363fe484580a7021645743e9833b0295017e1fa80110aea017c15c876300da0cec39e88aa80db0274312930300d90276323921f00fa01b6159840d227d017e19a801100b615d402f856900da082c0ee809d175a16bc050835f06b22cbc3e88b4e81432d0c58a81a116e5027603a8b3117562d4433680a080eb1b7c93092570e1901b65d481dd01e63d142dc8f2680bf2b14560816d079d011e00f8047034e15d402f81d10aea15a41e28011000e0fdc378806d013a01d43ff409d94c6296c47a80b480eb00049c4880880db00442d483c529ad017e02f81a7003e011c0fc92dd02360fe416487d303ba3aea02fc1a7003e15d402381f925ba046c0fd911b02a21d7c08e85a5044e10ac1e2805b0022061c2728b8108ae1f543e1900b0b9e1f143368bbc808f035c00f805f014e01b403a804702364abc00880a7206e01d402d8047013a03042d280ef190616e407e81550822124c08c804311860b3a08cc11d00b6004409d818709ca2e0408c86cd0faa1f0c73780f316760b9c8058bbe827704740088685027a04ec794411d8d0e0044342833b10c2047209ec3d307be2daa08cc187078e2e02060d2dd0e7a4aba04ec82102ee07f203ac05b040a042c03a88ca808f029c008809d0d0a011c2998079027a422c072404780b6029c0778c83206e00442dc85b5008d027602d80a701de320c81b80110b464b142dc804780f2422c24a82cf0bb2067c02380fd022501e60048119022501b606b801f00be01b403c81cd258a168c02d80a701de320c19a80110b72015c22986f105861d8c04e8c451d920afc0038445035a1b2490f85d702c207f40b9815d052e14f406082e082c3016c008819c813b16e402d80ef00220274003801100b611140b0816703fa067634c93fd02aa04640e4409d8de205b415f820b05aa02740798b4d17562cb45c58a810d3a13fc0ce843b0721058600885a90de2116c00087d711ea1e144758160839b016c00f80d700be029c077873d036f3414747818f84623a7a03cc5330b4a01e496e90a080f3007c036805f014e016c06b80ef00ae0ae40f681710ff2195447e807880db035c00f805f014e016c102810b02b6072403685331095061e46c8b9b0cd62c8a0a5cdab029505b612a8aa2818303042cb414b829634fc6a9822b1a65052e0a58f71048e3d6a0a5c03d04623e4a09dcd2504d63c5a067c10b1b56037202fc01f01ae017c0a9864f013600448f78289060640dc24a82950b9a492a02fc01f01ae017c327805b019d04362ec85cd0e3204ea067c0ef0a66015a02fc53302d6007c02f80d7019e317c0b580d70022043408f92af0225043606b816b206e004408f810d022504767bf8d5f04d63eb2089c155027a548a086c0d70de2017c2da864f00b6004408d82251a0e09340868afd17b62b9c63b816d152d04363278387161203cc7d440cf80b600440fe9071023e18b40aa80cf0d324b7439e40fd80e20454289817b004205c40c340ef88fa36ac46f40e19c8a54a401b8d2c80e701cc7ae82371a6901ce13582aa80bf007c10280d700b6042c0ad81c900e601d407080110b4a046c112864f0ebe022c6838151209e1a14343804d0192017c1858f7e81c3081402d810b02b6072403680110d3214cc0aa40d7803e14cc0e640b583c251a41f48834813b3cbc69382371e41023e1248cf680b702740c783a10022535459280e126de106c17e801f013a418c0b58293031e08b409883eb000b10bc169869326fe1f543eb8fe30f66344c3d787352532023c18d861f0b02016c120827d0e921e843d186b10ece043400280b506920c0417782570cc61f9a04ec53301ae459c0db82db26de106c17e840b023a418c0b585730e7a154c2da800b0a36036445384cb013a015a06bc0d701c24dbc20d82fd08161054a6a811d22ce418c0b580ef02aa0b1c160935d07060afc37884751cf503be00880ef275a03f206bc14b23a2175439e92dd2616413c47e811301ae137c11c433b802219945d7433983ba3b0a19bc29b19ed0cce200864f1a450bd67db81eb1f490b161628f751f4a09ac6ab42c5858a3db41328d36858b061401e8d4e84ef33ec17a8cf8819b16845d485a50b422a0c18e82c5003e168c4db8baf011250d40668276863b14cc18e85a325210c762da85b3063a3ab41968269231e3b0a196cead04d6341218ec5b50b6616847478ead010247bc76181eb1a090c667478ead04463a7a18bce8f1d86)) (q (ReplayFast.packedGroup 6 0x39cc001816b058e077467d4003866a193c0028035011a078402080031d8616d401883350c9e001404681e100823a8c0798ba880630cd4327803503c200140468c83006205140a68bd50dae220c1724031823e1b5c83691e110b1000e19a864f006a0784002808d062215a40e5801102620f9c02080310086117467d87d9028e05340578f5328b61dfc6da8d7f1c92376c0f2823f0005010e00281cb016e2f7c1998217231900c6002803507ce0cd432781e1011a0c442b4813108ba33ec3ed87d9028e05348f787ab0efe36d46bf8e85055a079c0f28031047e2342020c15305ad00d619a864f03ba00d42dc8ec2806b01040ee83350c9e00d47d5404183ba148c01a831d0b8100d619a864f1d460cd43278c8301e616d419a8b071882047c26292ec803b39bc1648ea2800f00141f583e516ea00141f58007175a007400283d907d62e3200ec035000a0f140e5834b0082102c00e814d02a60b0416580a3056e44ac2b983832a4a03fc1df85510605007601a81a70a660104205834b078a044400283eb019a106c20c8335003a438c44191fb00ad0076020840b06960f14088800507d6033420d8419066a00440268043028a04e483680570ec600744644043a5de010c00881550a3a4e04a93404d9d4e33fc1358e8880830d2c1e2804107e242242ad85550dd6157402c873d129a013488281b680b315542d184c1088a15742aa855b009a53e4823404d859e022c133853520ee0422020c34b066a00141f583c50396004414282b7055e0a0c15c8043009a2ebc38a8445070a0e0c365824b00b2016c89084f70cb214cc0c090bf29e6058c020845480b700141f5804d175e0f141a58445070a1b2436583830b461c5400880592242077402d81df1d5e16e4a92805f9d0a09ac14d405b97aa14cc1518fd307b604e413740598e2a416c339865727160a5c6628be1050e3262026c00507d61c6c39e804d0e3600442998beb0d0a0392026c011209614cc5f5833b1ac23f0c0f58fae808716940874035860e0012003c05b00b25164002c05b010e00140038035000a001c2d0853524ce017c0368043175a0cd402685690022077410592610dbe01d4426884f0ea21c4c5978b75169e0d64a5d406d80be193c0b58005000e168429a92670022131408f8395017a147436b91d7013621d457e405f800e001402682910b4214d4933801102de11e4222805f02d6131408f834f017a14740dc8bce80bf0134002816f008700141fb8335000e0a4422285a10a6a499c262834f022241b40a2818c800b00140088a0700b627a400385350b4201b419a89fb0c8213145f5811f017a1cf428e86d700be1a5c34a865f03764a8c511840122b2010a036c011000a281c50a82d300b627a402680070b622fac39e8ff7020213642bb4005800e1d04008800725be16a403680050b6201ce7f0873680db01b40028007002201cc50792df0b521fda039c007085e1fdc002406d80da0044506406d88660014105866b1e6e01cc18882d302d60a4c03c809326fe1f543eb87db04861f2c3d7883d0ea61ac4189909f005e1b0437c825f00da1a8a049c7010b4d01e6335843306024a9c37e90f680e71324039811b13b101ce79b84c9000e273c50880e9066a27dc32094690fb61d4c13f406d8d221a341544005800e2fac003806d271a004402d89e1085e04c439e871525be271c104807313be0cd44f1832905a61a4c0028101078a0f7c879840913ca1ed41a187af05e101ce003938d0b4214d48f0801100b62784217829318ba0fa40b585e529ae27c2036c007098a14d402d8011028a053436b93810c5a01b4194833506420c9c4ef80bd18ba1cf41b287150e4a1d84683406d800e14d40a286d70b424a8c9c0862d029a131402d80110e7a441403689e3066a0c9c34a89df017a06ec13d406d800e1cf402d804d0a6a1b5c9c0862d20e200444f0813106220e5c0b584d9224a279c1499037236a0bec002405f800e14d432089250d124ada026c935000f069c2998006808f19b45b9404387c60942003c01f0aea029c0218047009a01cc003846100bd001e00f80470086029c02680730aea01b400380a1258a0472039c57500da001c0f980a10022193c0398057206e546457e85cd04da341a039c0a108f648e433b860902aa01cc2da85750e6201f4206840b02d60c941dd407388f6182433b8092809b007c0238043014e028402680730b6a193c02b875f08f648e433b860902aa01e4049c5750a76001c19d8ec680f315d4398807d02d60c944234073803e011c02180a7009a017a038c0731f16352c1188f6880bf161c28d811f02d5013632780710b4a08342ba9037009a07e488d8227028a102c2078413108e18c424a80152562165c288832f02d5013603880790b4a0044112857508c240dc05081fd077e341c0b8952d256238bc64182210a2203243438169009a1a1402f40798aea40dc00892dd03f20efc318918300fa024c37640718aea40dc0508011000e01c403c84950b9a18c4981826d108e2bf414c853b0e320aca050c5750046026c0f891ef014202d418183c103a902d6645828f077d02860a680a106a2049422140a18aea051c0f88023014247c487340a78086011c00f801106960fcc0538153013602d42ba81f103ee47bc18780a10183193c18140b58136054c0a681470022) (ReplayFast.packedGroup 6 0x164c2c785890119001e2d28447044e005403a844705b2001c22688a10e41001e00a833100ea111c003820d22b61764922831e802b0cc4420801308020c8c00a807521ca001c210841b19020ef40148c2e811b01342df40759082004c10b8092802b111c2d282271082004c10b87210662001c4208013088e083400680150a72056c03a86330c6a159a03ad15b19060bfa003c841002605d44208013011a0fec03a80910646001c44e88950131001e003873c813350543f581df03ae33aa03ac841002602341fd8475088e169404c822901da3f7400f82270b72001c343821700ea42dc7a84099800e1fe2048c8410026111c2d283310346089a014c0290121024e223927c800f001c4208013066202a4a504007908202340d48099000e2104009808d07f611d40e0801f088e19d42c183310246193c2dc80930b8e22b40c185668133001c0e083310c9e160c06940079082004c04683fb08ea070400f87150b4a08342c180991186001c02a805b03ba04ca04cc5831082004c1fd8475003e1c5422386270126001c249850d1082004c22385a5041a089c062907922f9024e2d280930b72089c337800681274c0c941408d888e16941138331011a03b47ed408d9082004c86e884100261004106844d088e0ee421082fe801f193c0078646810b029c67c8e9304623a0a03ac13101124452039c085002201d40394085810e00444db9411169e021451a833103ba02242324085802226dca088b4f010a20bc40e8783038e2a0c22485a3011a08445c686e104e60cc44338afc811b00444db844916ea06ac07b8ba8810b3f8c9c792610dc22eb40318b8c80eb01d403ec003136d01d6098817f002e26dc8318b4f0e662e3413981dd051901ce51a89b700e6418c0ee8273169e01d43d88b8d0d2605f203acb4f03ba09cc044836702821dc4349944680e7077451a8275190626dc1398089041e16840a4852f098a17b40298a83175e0a9410f85770ed64f1497640638aea15cc03a8073013a02941fa81b300c6320c042807d0b6e0ce2042c1b30aea24d403983f504060ad203ec50522c24d1ca9e4075800601cc04e80a507ea06cc09540738aea000c0d9807307e64fc410292cb237205aa039c575000606cc0398205061a013ca6d40738aea24d400181b3004607fc6d5807300c6034c285850d068205ac16c844d065e0ec41d281990ac61cf42c8817880e715d449a81b3004607fc6d580e680c7193c1fa800f00c501be10d803d1ef501b617c8d5680c701640ab864680b3193c0079046808f00fc03740379c6a15147cf40318b5a01ca015c64f001e47ea014c1970109003e02c8031008e0b2430085ff0bfa0a4c16582b9001e34dc7c18f031dde00a490d87930f3e42742378f8500563d84286850b232601d47c0402b8b9a174489e913b00d9003e2fe86010bfe003c05a80a10126343c6a180372436018c3c9879f213a026489e806d1ace0e3c29f93b0801f17f430085ff0a1a142c04d802b007a3b4428685fd0c02173403e800f1cd101f66e38dc320e20232007c00f00fa394a04dccdf0136346a046c07d00ea39a203ec7a120ea486c76a40758c36003c9048da680b300c402382c90c0217fc2fd85fd0bce0a4c7a88ee71e323d2c01b82cb057234a477f82311e4614342858dc5040e3d32018c04700623ab202ad0792a31011e02382c9006218042fd85fd0e7a06b432582b3017610342058ea50b7214bc29980fb1b2e04b4472807d116a015400f80b304ea184202ac09d03660af41dc4047859200c430085ff0bf617f42f380750b723914276873d035a192c05d8059011a000c16582b9067a0c440618363025a011c66c8d9107a60152061cf110192365202cc1ad01f6030c066836306c2016470140cd81f606b47968059116d030e02380c31cdd011e0238b1481870fac0cd408d9ed203246cd408b800603ea03ac5fb0bfa02342ac873d035a192c15980bb059614bc0458533025a0ae407d8601067a0c4406185e70e121bf466d8d8b1b26367c03a8054818703ec2fe8d848117103c2058533059218042ff85fd05960ae419e80c3011614349a140c386c6030c67640c989aa0bb459d408d859217fc165808c81872f0401e8e40817b010c740405f80be345205bc27512d1024e049818f0eb902860508d64816b3c1c1188d1a815f029c67c875d04623a4a053c2e9007a091c73f408d9ce233c401e8e6a8117023404540a384ea33e2050cf8304623e7204dcd291ac6359469b8d0f001e00dc5e640938126091c01e8f608127350c1158d36811b023469a822b1a810236123803d1eb9022e7b98f950462355203cc23d065501d61c788b480db018c45c405f9e0208c4782405ba45a15da02cc011228e0aca026c5b70bc1010e67b82311d21010667982371cfd00c60018031006b03cc13989c08063148c2ff85fb09d9001618185b90569000e00280032312069a001c003034d007619b801d19e609a467d401d83d6017a003c01d000e09ac1348d22803b3c4469082871e4d001e68e81eb1e29000e001816b0526001c01882c9006a0b0c15c82cb03ba0d348c3801d19e209ac73540358b7239f2018c035006214cc0ee8c83000a072c02f8041217e318412e853909d236aa020cea3036208dc2a98e94806b00c429981dd00be0a7c3af4031800605ac14981dd000e))) (q (q (ReplayFast.packedGroup 6 0x841e08003002601ac8458017000207741584047808e016400180130aca04fc00b40478062004c49a83a70009004e001804f006216d42ba8013009a011c8f7803f23be037c1cd879500ba4f04032833121b501362dc85750056477402c809d006a02d2023c031000a15d4001803100d6475c02380a500a600d40264053809e16d42dc9381200a00cc877404d806207ec2ba80c0808f01ac2ba8003006207ec056803920da00d40604013a2ce08e411d840b0062004c0618097009a050c39e804720d9013600980310067168429780530e79004e11d840b26fa08e40188013017201340088033058205aa026d37d0679004e2d28013277500c604f852f006100de01b8f968063463c01891ef01d500c60268031013e463c81b81d900d60f048eb850d06ea328405491ef057502a62e685d9013e07dc0fd85b3180604342249283024e1b4a04fc00317d6027a018c003006205aa04fc0351d5900c6018804d8aea008493484850bb900c600b8031078204ba018c031231e03140754031813e0134018409f813e422c05440c9801e189c0db40c58a5e47ba060c5b91cde47741e088b11d45010602080bb003902f646789748167000c00b4049809202ca047c08d07360d6c0248ea3011e4192020c041017902d62ba801703e209e2046c02b06b501365f591ee8093012411b81eb1d2900262d0804d09e64a3c046800d0012070a059ce91011e3a8a057cd3703d63dea054cead1d8609a40f58e8f23be341200dcc6100350276262821d06b5026e00182cb0161024ea9b839a811b139c33b40718b723412024ccfb046a33d201ec071007a012411b8d5c80e33eac7c782491a9d012611a803c80830104111826b19e9006e2d98dab009213bc271907d00361744038815f0aea14f203fc52f003d01ee04e800e80e301240af882d2a1501be80092bc80db14bc9a7405f8a5e464c6d580e280a3152c028404da71a0144022907d0ba217341a3853c808716e45f5402f890a02c414982cb056e0b041638de71c0237a46f68233008618847039119007e482c70595371b9617dc1b192090f4241d490d825b005e0b8c6b6839b297d012e122822f046a37dc6ff91192262380c3838dea8087010c11a82691be9010e6fd82231bf100f67cd81eb1a850096036806f1f6e0a1c7ba40239d3e008c11782491a6d006e0268597003616fa011cd5d04623dea00ac07b118207ac13840118006004400a85b90cbe00d4011907122c6464c01288a2804700542dc8011006a008c01e8887006202c201ec0430cee3a02011c1f10cee0cdc74091630085004633b8011002a16e401180930605008e00880150b72008c3b183028047004400a85b901820c1417182930046005400885b900630b2c1814023802a16e401a80112362015c2fd90470056003c314867f05aa14643078ce700be1c8c2c680710ace008c00b87930f3e1b8c13e402381c2530472240118046004424788a30c4e00d400a85b90cbe19dc2bb8ea30b7201fc19b81fb2881008e00a85b90006008a012c07f0f6e3a8a011c035001e077475140158cee005400780250c4e00c200ac573002a007c33b82750eb6008c757828719f1008e01185050cee00f4026804b00d64dec090403d986230f41408c40804719dc15a40158cee0ad400a8677007a023200ac677011a12140118015013e12544518723090a00541e08120811b0374046807500d612543ef88a2804b003c3139323004901de6319094804b16e403b8025015d01de2dc800f11461c8c2fd904705bd00f603b803d04ed01de2dc809b04ed008e01185b92646193c033c27703ba00f2011c5330c9e16e403380a90162008c02581b500ed019e05485b9110e193c15a80b1004612142828015009a083c20f84192586019a054c0b10046221c32785b904024b2c03582b48137086c143875a807b3abc01e8e8481270044007408d81360232018c031012502768c7862306b60274042406780ce2084056409d9de206249a5810a8043005404e80a50aea24d423e4015816602a404e80b5058e15d400a809f014a00842db82ba8043141443e80210426458416e40c38aea24d205ac0b30aea0ad2059c2cb013902a604e85750b7a0b2c0df409d816602a42ba806700d6018c04e82b4816715d401180b30076080405a855d05ba02ee313800e816b193c011857504c102ce00180ac815302a400180a7004639b2054c3fd0006029c74a870b07fa15d400180a7007e3e4488b87071f29029e01f91ce81430a74998409d8aca1894436409b813a078c04d409d813a08cc0c28f58813b3d941158f888137023412282811ea902660078059118d00b6016859a8123003c02c888e80eb499c2d185a10132499c03a80910aea170c06e81f503d2076c8a485750ca101d693385a10b46026403a85750b86026c04e914905b901d604d809d0aea080493385a1110e168c04c80a1054201d4384808c8143157403b409da4ce1684443857500460b340df409ba4ce168433b857524ce16842d180dd013317ec45186468123012483d407581220264119807481333c441158f1a81273a0c74982231d41024678e8f2504463c4a046c08d1ec63d5c11a8f6e811b02347c3822f1f41023611182691f2101d60c28f0e806300c4748822b1d0100c611981851cfd0046008871880531b7c0184015884e) (ReplayFast.packedGroup 6 0x2eba00cc00100e5004600f805904ea16e46be8cf900aa31e2000c0010e7a02fc3c5801928f100060168001078a529c3ea878b002251e2000c02d0892002438a85a30b7a010c0ee8025003a00047398c2d00a601ea016c431003e0fac02885b10dee0174016833116b9016e29781dd00b5019e05d808c80cb02ec015851e800f04a4003406187de001a001c0032a6d017e00188e880bb09cc003405b826e001a02cc089000d015e9f6800680ab000c8f34051a352001a027d48b000d01369b1800680934cec00340478206001a022c105000d00ee00180aa8073032c00340358282001a00dc0070006071c0069094802f000c00b8263003500b60038003011202c46828cf70b72028a008c18b0069003e01085bd0b7e1cf400785090a0a08f4021807b0099003e0108c83041e165c007853d034a0004083400f804216fc00885bd041e17442ec8fed08f6003c03c850d009900a60388040804b021405d80668047320c10684c50a5e24d4915802525d9006e0038003011208b40c98cf900ee3872003c003000e26da00cc18b0025001e00180391382006400f8029000600e400c801f07d627040168003004626cc38a80390032007c1f589c1000e006c4bc80170b3a03442e48be3010e1f54439820f21721ecc022901d02020b44a2889a4800f000c01189b30e2a00e400c801f07d608343d880871026269480e8006805300a48888bf28047000c01c8019003e0fac4e08023005b01444ce4023800600b401180170072006400f83eb0092021c01d89790c2a1f643a88046809300e400c8164805b000c01c8019003e27040148bd117e500a600189c4804700e400c801f07d6527c2d684030d050066001801900520f4c370817f13864984011884e8053000c00c87331365008e3a883148033000c027801912da16c401185a90d0625cc0148063002d008e001804f003225b401c89c1018e25ec38a802312e20a9c07a801700c625ca011c003009e00644b6802d012a008a00cc0030032012402b899d086200e44e0845729ae1f5c3ed87d9002e20f43a9875117e6262422481dd00c601544c082b30dc24faa02bc00300722704028c05126fd01260018019005a00e44e083e912fa0cc4813899c8033000c01683110072270442280d10032409c1f483df133a012419880570422264a016c00300b210c41048039138211c422d87d50fae1e14475805b1fc61e2c121802c80b7000c02c843108b61f6c3a98039138211c44bf869303ba0a2a02cc003009e002401c89c112da25bc34992c1109a20f45f9897b0b4616f429181dd0901015e001898f0662267a011c003009e25cc1e980231ffe4e3a02ac65f00ea148c35440518fb6012e336875303a501260018331131900e649a800300fa00e40048969010e00cc1f58dc104a6267201cc0210bda320c107852f098a1684915835b0056438c01c4025800614bc00485a10b821cf417b930b2a6e0092019c52f0b4200cc2e040478006077437080b70e25011638a80f8805b4b040164005800a03aa021c5a301b100fe00081fe806b002401a403d8006013a01dc72b00c100e602490af060500de0018083017a270201ac001040900c60108934805f14bc047402586b614bc02b86230a5e003c02b401b800626dc00d89688047000c8e6401ba17a25e200ac0451071004e0178025002a072c63d81cb0026000c00d8015004600ec2f780ea8047008c7134013800600547138013005e072c05882cd004500be0128015000201fa009c0150026026a012c0150002071400180150036389c2e18319062e01ac883917b004739f40e78de48037000c00a8031002a02c41638015007e02ac03485f10036008c7138037004a14fc1fe9117006a00e40178f0d26623d1201cc0151c4e08d40258f3101423c2201acf231f3a1c1c7cd4025806e005401f80ab00d254dc2f880250036008c71381352232005c01c887b032a00d46fe8235005d00d60e78f231ea200d477f4039aa6e011a01bcdab002a00fc01b4025802a41dc01f8025006f17c4049402580620052011c03f0526029c05893c1001224da00dc0c5002b009400480150036008c0648ec28047009400a85b3001215a46418639006e008c5f0805a806f0a1c3ae401b803600dc021801e806f0bac7134015804a00dc31c803d1a0a002431c8c83050e07ac7b68cb50072002400a403980a215da01bc0371aba00e4040832d1a6d00de756803700aa09ac7474055810200e62d085c0806f09ac0128009015e00dc00ac01f1b56005201bc025001215dc662803d19060142012c025058a00dc01c80551f5609946ae40558436078c6a74039858a00dc17a8d56806f16ec2d08080804b00dc01280551f6e00e46ab824900be3e5a02ac03700aa0164179821b048e3e6a02cc05f0049015601b8025007301b40de4037806e000c02a8091002e00e402c8fbe80ab00dc0018e270a86024400b4037800602ec048801700b200da01cc5470a8238e2006c00d00720642005c02b0015014e3138054809b008415a40478736007a01ac06f227900860048576803b07bc000401383d20002004c009005602ec1ad8081002601042dc81b6801300242dc83388013008464180130aea012400e8461001230e40f58bc48043320c00985751d46000c01a8c410092002400e401383e2004a000c047090a)) (q (ReplayFast.packedGroup 4 0x1a002c0030012019c00f4003800a02cc2b7805d00b2000c0e58005016615bc04d8006800b09d400380010176002a000c001010d000e0028d048003000401e8003003e16940118030800b33dc2dc8cf88007000c000c005000251640594001800a0004006400783ba001a006c27503ba0034003c0071d85003605d8a8301aa519a003c1dd1d5e16e400340058002003400980631506001453d4013803e00462978067000d00360598259001a00c400f400d83ba002475780bb00f500161e986f28007016413a81cb002a003400d803b0006004c035873d0736112c07880050c7200ac03294650b72004200acd0519f21cf417b8028802309d400b80991d5d001e0ee805d1d4500060008215000e00440108935000d004649a8c83098a168443e852f00120044020802f01761244915805b178a30e400a80488023168402f936b01be41b2003c2150116004400380371b11004610a808b000e00dc00880091752167400e8025109a214c3c28791043251e40b38018804b49849c780b30dc2018c590401d887601340258786802301740088d7a800f01741058431017e529c02b878b1fc6090c3eb87db16764cf4a3c92bf271e1e143b6875300720184023804502b21a2c34786db006a001c01385948033062c01f4001806600045d48019009e) (ReplayFast.packedGroup 1 0xa00040bf8002800b00140008003002215cc00385b7001d001e00386f1294a02ca003c0030e660002001c0110006007a002c0050ad2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28374 : (runProg 6 (evenMask 217) (s28374,get4 s28374 0) p28374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h31 h42 h56 h60 h63 h64 h80 h88 h96 h100 h103 h106 h112 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z614 u80 80),Z4950,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),Z6200,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u113 Z2552 113),Z7266,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z148,Z4086,Z148,Z148⟩,⟨Z967,(R Z5139 u96 96),Z967,Z967⟩,⟨(R (R Z1762 u100 100) u106 106),Z6520,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2782 u120 120),(R (R Z7445 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨(R u88 Z1132 88),(R (R (R Z5375 u42 42) u100 100) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1975,(R (R Z6790 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u60 Z3061 60),Z7589,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4772,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1353,Z5623,Z1353,Z1353⟩,⟨(R u45 Z2305 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3437,(R Z7765 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z715,Z4979,Z715,Z715⟩,⟨(R u93 Z1495 93),Z6288,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2591 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z178,(R Z4151 u100 100),Z178,Z178⟩,⟨Z1003,(R (R Z5201 u42 42) u106 106),Z1003,Z1003⟩,⟨Z1824,Z6580,Z1824,Z1824⟩,⟨(R u56 Z2852 56),(R (R Z7461 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z340,(R (R Z4487 u42 42) u106 106),Z340,Z340⟩,⟨(R u88 Z1178 88),(R Z5443 u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6831,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7703,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z534,(R Z4816 u100 100),Z534,Z534⟩,⟨(R Z1383 u31 31),(R (R Z5708 u96 96) u100 100),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z7028,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3500,Z7797,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5022 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7401 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4215 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1027 88),(R Z5259 u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1841,Z6664,Z1841,Z1841⟩,⟨(R u60 Z2957 60),(R (R Z7477 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4595 u42 42) u106 106),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),Z5497,(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z2197,Z6853,Z2197,Z2197⟩,⟨Z3318,Z7720,Z3318,Z3318⟩⟩,⟨⟨Z560,(R (R Z4869 u42 42) u106 106),Z560,Z560⟩,⟨Z1411,Z5960,Z1411,Z1411⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z7088,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,⟨Z3566,Z7834,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4011 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z908,Z5093,Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6406,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2737 56),(R (R Z7418 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z284,Z4314,Z284,Z284⟩,⟨Z1091,Z5325,Z1091,Z1091⟩,⟨Z1950,(R (R Z6749 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7515,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4739,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R (R Z5566 u42 42) u106 106),Z1321,Z1321⟩,⟨(R Z2237 u111 111),(R Z6877 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3372,(R Z7740 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z586 u16 16),Z4922,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1427,(R Z6026 u64 64),Z1427,Z1427⟩,⟨(R u113 Z2517 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4956 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6224,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u113 Z2556 113),(R Z7277 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z159,Z4114,Z159,Z159⟩,⟨Z983,(R (R (R Z5150 u42 42) u100 100) u106 106),Z983,Z983⟩,⟨(R Z1788 u39 39),Z6536,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2787,(R (R Z7449 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z308,(R (R Z4442 u42 42) u106 106),Z308,Z308⟩,⟨(R u88 Z1136 88),Z5384,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 Z2007 103),Z6795,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 Z3068 60),(R Z7611 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4782,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1357,(R (R Z5653 u96 96) u100 100),Z1357,Z1357⟩,⟨(R u109 Z2316 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,Z7770,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),(R Z4992 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2605 113),Z7309,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z188,(R (R Z4163 u42 42) u106 106),Z188,Z188⟩,⟨(R Z1011 u24 24),(R (R Z5215 u42 42) u106 106),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1828,Z6596,Z1828,Z1828⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7465 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4518 u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1182 88),Z5452,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u56 Z2046 56),(R Z6838 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3202,Z7707,Z3202,Z3202⟩⟩,⟨⟨Z543,Z4829,Z543,Z543⟩,⟨Z1391,(R (R (R Z5718 u42 42) u96 96) u106 106),Z1391,Z1391⟩,⟨(R u109 Z2364 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3506,Z7806,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5045,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z6333 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7405 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z260,(R (R Z4227 u42 42) u106 106),Z260,Z260⟩,⟨(R u88 Z1033 88),(R (R (R Z5270 u42 42) u100 100) u106 106),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6676,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2979,(R (R Z7481 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z386,Z4614,Z386,Z386⟩,⟨Z1278,(R (R Z5525 u42 42) u106 106),Z1278,Z1278⟩,⟨Z2210,Z6858,Z2210,Z2210⟩,⟨Z3323,Z7724,Z3323,Z3323⟩⟩,⟨⟨Z564,Z4905,Z564,Z564⟩,⟨Z1415,Z5980,Z1415,Z1415⟩,⟨(R u49 Z2497 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3585,(R Z7841 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,(R Z5105 u100 100),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2748 56),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z288,Z4334,Z288,Z288⟩,⟨Z1112,(R Z5341 u96 96),Z1112,Z1112⟩,⟨Z1957,Z6770,Z1957,Z1957⟩,⟨Z3041,Z7522,Z3041,Z3041⟩⟩,⟨⟨Z465,(R (R Z4744 u42 42) u106 106),Z465,Z465⟩,⟨Z1329,(R Z5588 u100 100),Z1329,Z1329⟩,⟨Z2242,(R (R Z6902 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3392,Z7745,Z3392,Z3392⟩⟩,⟨⟨Z593,(R Z4926 u96 96),Z593,Z593⟩,⟨(R u60 Z1431 60),Z6052,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2523 49),Z7221,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4966,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2576 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z163,Z4130,Z163,Z163⟩,⟨Z988,Z5159,Z988,Z988⟩,⟨(R u103 Z1809 103),Z6548,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u56 Z2794 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z326 u39 39),Z4462,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1148,(R Z5421 u100 100),Z1148,Z1148⟩,⟨(R u103 Z2015 103),Z6807,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7689,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z518,(R Z4789 u100 100),Z518,Z518⟩,⟨Z1362,(R Z5663 u100 100),Z1362,Z1362⟩,⟨(R u109 Z2324 109),Z6963,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,Z7776,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z5002 u96 96) u100 100),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u29 Z1503 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2615 113),Z7347,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z192 u100 100),Z4190,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1017,(R Z5225 u100 100),Z1017,Z1017⟩,⟨Z1832,Z6620,Z1832,Z1832⟩,⟨(R u49 Z2908 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z353,(R Z4554 u100 100),Z353,Z353⟩,⟨(R u88 Z1228 88),(R Z5458 u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u103 Z2060 103),Z6842,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3209,(R Z7711 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z547,Z4840,Z547,Z547⟩,⟨Z1395,(R (R (R Z5754 u42 42) u100 100) u106 106),Z1395,Z1395⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7074 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3531,(R Z7814 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z894,(R (R Z5066 u42 42) u106 106),Z894,Z894⟩,⟨(R u93 Z1593 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z7409 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z265,Z4258,Z265,Z265⟩,⟨Z1042,Z5279,Z1042,Z1042⟩,⟨Z1937,Z6704,Z1937,Z1937⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4666 u42 42) u106 106),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1292 93),(R Z5536 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2223,Z6863,Z2223,Z2223⟩,⟨Z3333,(R Z7731 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z569,Z4909,Z569,Z569⟩,⟨Z1419,Z6000,Z1419,Z1419⟩,⟨(R u113 Z2508 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,(R Z7852 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4066,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z933,Z5118,Z933,Z933⟩,⟨Z1724,Z6444,Z1724,Z1724⟩,⟨Z2759,(R (R Z7437 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z292,Z4370,Z292,Z292⟩,⟨(R Z1117 u24 24),(R Z5353 u100 100),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1966,(R (R Z6782 u16 16) u80 80),Z1966,Z1966⟩,⟨(R (R Z3048 u124 124) u127 127),Z7532,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z486,Z4755,Z486,Z486⟩,⟨Z1337,(R (R Z5598 u96 96) u100 100),Z1337,Z1337⟩,⟨(R u60 Z2262 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3399,Z7749,Z3399,Z3399⟩⟩,⟨⟨Z600,Z4931,Z600,Z600⟩,⟨Z1441,Z6080,Z1441,Z1441⟩,⟨(R u49 Z2528 49),Z7246,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z693 u16 16),Z4970,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),Z6260,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2587 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z167,Z4142,Z167,Z167⟩,⟨Z993,Z5196,Z993,Z993⟩,⟨Z1820,(R Z6566 u64 64),Z1820,Z1820⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7457 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4475 u100 100),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1169 u24 24) u31 31),Z5434,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6815,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7696 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z525,(R Z4803 u100 100),Z525,Z525⟩,⟨Z1374,Z5674,Z1374,Z1374⟩,⟨Z2329,Z7012,Z2329,Z2329⟩,⟨Z3493,Z7782,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z5010 u96 96),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1507 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2628,(R Z7382 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4206,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1022 88),(R (R Z5240 u42 42) u106 106),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1836,Z6636,Z1836,Z1836⟩,⟨(R u113 Z2933 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,(R Z4581 u100 100),Z366,Z366⟩,⟨(R (R u88 Z1248 88) u96 96),(R Z5471 u100 100),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R u109 Z2122 109),Z6848,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7716,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,(R Z4859 u100 100),Z555,Z555⟩,⟨Z1407,(R (R (R Z5772 u42 42) u100 100) u106 106),Z1407,Z1407⟩,⟨(R u112 Z2478 112),(R (R Z7078 u16 16) u80 80),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3542,Z7824,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3983,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z904,(R (R Z5081 u42 42) u106 106),Z904,Z904⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2719 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,(R Z4274 u100 100),Z276,Z276⟩,⟨(R u93 Z1070 93),Z5301,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z6723,Z1946,Z1946⟩,⟨Z2999,Z7490,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4734,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,(R Z5545 u100 100),Z1311,Z1311⟩,⟨Z2230,Z6871,Z2230,Z2230⟩,⟨Z3351,Z7735,Z3351,Z3351⟩⟩,⟨⟨Z579,(R (R Z4914 u42 42) u106 106),Z579,Z579⟩,⟨(R u60 Z1423 60),Z6012,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2512 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩,⟨⟨⟨Z139,Z4075,Z139,Z139⟩,⟨Z957,Z5129,Z957,Z957⟩,⟨(R Z1737 u42 42),Z6504,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2777,(R (R Z7441 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z296,(R Z4383 u100 100),Z296,Z296⟩,⟨(R u88 Z1122 88),(R (R Z5363 u96 96) u100 100),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1971,(R (R Z6786 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u60 Z3054 60),(R Z7551 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z497,(R (R Z4761 u42 42) u106 106),Z497,Z497⟩,⟨Z1347,(R (R (R Z5610 u42 42) u100 100) u106 106),Z1347,Z1347⟩,⟨(R u45 Z2297 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3424,Z7757,Z3424,Z3424⟩⟩,⟨⟨Z607,Z4940,Z607,Z607⟩,⟨(R (R Z1461 u96 96) u124 124),Z6152,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u49 Z2532 49),Z7251,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z615,Z4953,Z615,Z615⟩,⟨(R u29 Z1469 29),Z6208,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2553 113),Z7269,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z150,(R (R Z4094 u42 42) u106 106),Z150,Z150⟩,⟨Z970,(R (R (R Z5141 u42 42) u96 96) u106 106),Z970,Z970⟩,⟨(R Z1763 u106 106),Z6524,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2783 u120 120),(R (R Z7446 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z302,(R Z4426 u96 96),Z302,Z302⟩,⟨(R u88 Z1133 88),(R Z5376 u100 100),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1976,(R (R Z6791 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u60 Z3062 60),(R Z7596 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4773 u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1354,(R (R Z5632 u42 42) u106 106),Z1354,Z1354⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6942 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3451,(R Z7767 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R Z718 u80 80),(R Z4980 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2602 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z179,Z4154,Z179,Z179⟩,⟨Z1004,(R Z5211 u96 96),Z1004,Z1004⟩,⟨Z1825,Z6584,Z1825,Z1825⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7462 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z4490,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1179 88),Z5445,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2030,Z6833,Z2030,Z2030⟩,⟨Z3195,(R Z7704 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z536,Z4817,Z536,Z536⟩,⟨(R Z1386 u31 31),(R (R (R (R Z5710 u42 42) u96 96) u100 100) u106 106),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R Z7038 u16 16) u80 80),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3501,Z7800,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5023,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u56 Z2647 56),(R (R Z7402 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z244,Z4218,Z244,Z244⟩,⟨(R u88 Z1028 88),(R (R (R Z5261 u42 42) u96 96) u106 106),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1843,Z6668,Z1843,Z1843⟩,⟨(R u60 Z2959 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z380,Z4597,Z380,Z380⟩,⟨Z1254,(R Z5510 u96 96),Z1254,Z1254⟩,⟨Z2198,(R Z6855 u64 64),Z2198,Z2198⟩,⟨Z3319,Z7721,Z3319,Z3319⟩⟩,⟨⟨Z561,(R (R Z4883 u42 42) u106 106),Z561,Z561⟩,⟨Z1412,Z5968,Z1412,Z1412⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z7094 u64 64),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨Z3572,(R Z7836 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4022 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z920,(R (R Z5095 u42 42) u106 106),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6408,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2738 56),(R (R Z7419 u16 16) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z285,Z4318,Z285,Z285⟩,⟨Z1095,(R Z5329 u96 96),Z1095,Z1095⟩,⟨Z1951,(R Z6763 u64 64),Z1951,Z1951⟩,⟨(R u60 Z3009 60),Z7516,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4740 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R Z5570 u42 42) u106 106),Z1322,Z1322⟩,⟨(R Z2238 u111 111),(R Z6880 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3375,Z7741,Z3375,Z3375⟩⟩,⟨⟨(R Z588 u16 16),Z4923,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1428 60),(R Z6028 u64 64),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2519 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4957,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z6228,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2557 113),Z7280,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z160,Z4115,Z160,Z160⟩,⟨Z984,(R Z5151 u100 100),Z984,Z984⟩,⟨Z1789,Z6538,Z1789,Z1789⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7450 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z314,(R (R Z4443 u42 42) u106 106),Z314,Z314⟩,⟨(R u88 Z1137 88),Z5388,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2009 103),Z6800,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 Z3072 60),Z7620,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z512,Z4784,Z512,Z512⟩,⟨Z1358,(R Z5654 u96 96),Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z6952,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,Z7773,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z722,Z4993,Z722,Z722⟩,⟨Z1500,(R (R Z6305 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u113 Z2612 113),Z7314,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4165,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1014 u24 24),Z5216,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1829,(R Z6600 u64 64),Z1829,Z1829⟩,⟨Z2893,(R (R Z7466 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1183 88),(R (R Z5454 u96 96) u100 100),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u56 Z2049 56),Z6839,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3205,Z7708,Z3205,Z3205⟩⟩,⟨⟨Z544,(R (R Z4831 u42 42) u106 106),Z544,Z544⟩,⟨Z1392,(R Z5719 u96 96),Z1392,Z1392⟩,⟨(R u109 Z2365 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3512,(R Z7807 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5057,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7406 u16 16) u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z261,Z4230,Z261,Z261⟩,⟨(R u88 Z1034 88),(R Z5271 u100 100),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6680,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2990,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4649 u42 42) u106 106),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1281 93),(R (R Z5532 u96 96) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2217,Z6860,Z2217,Z2217⟩,⟨Z3325,(R Z7726 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z565,Z4906,Z565,Z565⟩,⟨Z1416,Z5988,Z1416,Z1416⟩,⟨(R u49 Z2505 49),Z7182,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,(R Z7842 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z930,(R (R Z5108 u42 42) u106 106),Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6428,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2749 56),(R (R Z7434 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z289,(R (R Z4342 u42 42) u106 106),Z289,Z289⟩,⟨Z1113,(R Z5342 u100 100),Z1113,Z1113⟩,⟨Z1961,(R Z6778 u64 64),Z1961,Z1961⟩,⟨Z3045,Z7524,Z3045,Z3045⟩⟩,⟨⟨Z471,Z4749,Z471,Z471⟩,⟨Z1330,(R (R Z5591 u42 42) u106 106),Z1330,Z1330⟩,⟨(R u60 Z2250 60),Z6907,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3393,Z7746,Z3393,Z3393⟩⟩,⟨⟨Z594,(R Z4927 u100 100),Z594,Z594⟩,⟨(R u60 Z1432 60),Z6060,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2524 49),Z7240,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4967,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z6244,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2578 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z164,Z4134,Z164,Z164⟩,⟨Z989,(R (R Z5172 u42 42) u106 106),Z989,Z989⟩,⟨(R u103 Z1810 103),Z6552,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7454 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z328,Z4463,Z328,Z328⟩,⟨Z1160,(R (R Z5424 u42 42) u106 106),Z1160,Z1160⟩,⟨(R u103 Z2016 103),Z6809,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7690,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z519,Z4797,Z519,Z519⟩,⟨Z1368,(R (R (R Z5665 u42 42) u100 100) u106 106),Z1368,Z1368⟩,⟨(R u109 Z2325 109),Z6964,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3488,Z7777,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z5003 u96 96),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u29 Z1504 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2616 113),(R Z7352 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z193 u100 100),Z4194,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1018,(R (R Z5228 u42 42) u106 106),Z1018,Z1018⟩,⟨Z1833,Z6624,Z1833,Z1833⟩,⟨(R u113 Z2921 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,(R (R (R Z4563 u42 42) u100 100) u106 106),Z354,Z354⟩,⟨(R u88 Z1230 88),(R Z5464 u100 100),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6843,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7712,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4842 u42 42) u106 106),Z548,Z548⟩,⟨Z1396,(R Z5755 u100 100),Z1396,Z1396⟩,⟨(R u112 Z2472 112),(R (R Z7075 u16 16) u80 80),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3536,Z7820,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z896,Z5067,Z896,Z896⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z6341 u16 16) u80 80),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2682 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z4266,Z267,Z267⟩,⟨(R u29 Z1044 29),Z5283,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R Z6708 u64 64),Z1940,Z1940⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7486 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4667 u42 42) u106 106),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1293 93),(R Z5540 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2224,Z6864,Z2224,Z2224⟩,⟨Z3335,(R Z7732 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z573,(R Z4910 u96 96),Z573,Z573⟩,⟨(R u60 Z1420 60),Z6004,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2509 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4067,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,(R (R Z5120 u42 42) u106 106),Z934,Z934⟩,⟨(R Z1734 u42 42),(R Z6448 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2768,(R (R Z7438 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z293,Z4374,Z293,Z293⟩,⟨(R Z1118 u24 24),Z5354,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1967,(R (R Z6783 u16 16) u80 80),Z1967,Z1967⟩,⟨(R Z3049 u124 124),Z7533,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z488,Z4756,Z488,Z488⟩,⟨Z1343,(R Z5599 u96 96),Z1343,Z1343⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z6933 u16 16) u80 80),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3413,Z7751,Z3413,Z3413⟩⟩,⟨⟨Z601,Z4935,Z601,Z601⟩,⟨Z1442,Z6084,Z1442,Z1442⟩,⟨(R u49 Z2529 49),(R Z7247 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z694 u16 16),(R (R Z4972 u42 42) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),Z6268,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2588 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z172,Z4143,Z172,Z172⟩,⟨Z997,(R Z5197 u96 96),Z997,Z997⟩,⟨Z1821,(R Z6568 u64 64),Z1821,Z1821⟩,⟨(R u56 Z2841 56),(R (R Z7458 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z334,Z4478,Z334,Z334⟩,⟨(R (R Z1170 u24 24) u31 31),(R (R Z5436 u42 42) u106 106),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6817 u64 64),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z3158,Z7697,Z3158,Z3158⟩⟩,⟨⟨Z530,Z4804,Z530,Z530⟩,⟨Z1375,Z5678,Z1375,Z1375⟩,⟨(R u45 Z2337 45),Z7013,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,(R Z7786 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z5012 u100 100),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1508 29),(R (R Z6320 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7387 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4210 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,Z5241,Z1023,Z1023⟩,⟨Z1837,Z6644,Z1837,Z1837⟩,⟨(R u113 Z2934 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4582 u100 100),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R Z5474 u42 42) u106 106),(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨(R u109 Z2128 109),Z6849,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z7717 u64 64),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z556,(R (R (R Z4861 u42 42) u100 100) u106 106),Z556,Z556⟩,⟨Z1408,(R (R Z5796 u42 42) u106 106),Z1408,Z1408⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R Z7079 u16 16) u80 80),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,⟨Z3555,Z7830,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3995,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z905,Z5082,Z905,Z905⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2720 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,(R Z4275 u100 100),Z277,Z277⟩,⟨(R u93 Z1076 93),Z5314,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z6724,Z1947,Z1947⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7494,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4735,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R Z5549 u100 100),Z1315,Z1315⟩,⟨Z2231,Z6872,Z2231,Z2231⟩,⟨Z3352,Z7736,Z3352,Z3352⟩⟩,⟨⟨Z580,Z4915,Z580,Z580⟩,⟨Z1424,Z6016,Z1424,Z1424⟩,⟨(R u113 Z2513 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩⟩,⟨⟨⟨Z141,(R Z4077 u96 96),Z141,Z141⟩,⟨Z959,(R (R Z5131 u42 42) u106 106),Z959,Z959⟩,⟨(R (R Z1759 u100 100) u106 106),Z6508,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2778,(R (R Z7442 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z297,Z4386,Z297,Z297⟩,⟨(R u88 Z1124 88),(R Z5364 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1972,(R (R Z6787 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u60 Z3055 60),Z7554,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z499,Z4766,Z499,Z499⟩,⟨Z1348,(R Z5615 u100 100),Z1348,Z1348⟩,⟨(R u45 Z2299 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3427,(R Z7758 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z611,(R Z4941 u96 96),Z611,Z611⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z6174 u16 16) u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u113 Z2549 113),Z7259,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z616 u80 80),Z4954,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),Z6212,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2554 113),(R Z7271 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z152,(R (R Z4095 u42 42) u106 106),Z152,Z152⟩,⟨Z971,(R Z5146 u96 96),Z971,Z971⟩,⟨Z1765,Z6528,Z1765,Z1765⟩,⟨(R Z2784 u120 120),(R (R Z7447 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z305,(R Z4431 u100 100),Z305,Z305⟩,⟨(R u88 Z1134 88),(R Z5380 u100 100),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2004 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z3066 60),Z7597,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4774 u100 100),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1355,(R (R Z5636 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u109 Z2314 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R Z7768 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z4989,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2603 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z181,Z4155,Z181,Z181⟩,⟨Z1005,(R Z5212 u100 100),Z1005,Z1005⟩,⟨Z1826,Z6588,Z1826,Z1826⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4506,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1180 88),(R (R Z5447 u42 42) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u56 Z2042 56),Z6834,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3199,Z7705,Z3199,Z3199⟩⟩,⟨⟨Z539,(R (R Z4819 u42 42) u106 106),Z539,Z539⟩,⟨Z1388,(R (R Z5711 u96 96) u100 100),Z1388,Z1388⟩,⟨(R u112 (R u109 Z2359 109) 112),(R (R Z7053 u16 16) u80 80),(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3503,(R Z7802 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5027,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2648 60),(R (R Z7403 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z247,Z4219,Z247,Z247⟩,⟨Z1030,(R Z5262 u96 96),Z1030,Z1030⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6670 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z2961 60),(R (R Z7479 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u88 Z382 88),Z4598,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u29 Z1255 29),(R (R Z5514 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,Z6856,Z2199,Z2199⟩,⟨Z3320,(R Z7722 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z562,(R (R Z4887 u42 42) u106 106),Z562,Z562⟩,⟨Z1413,(R (R Z5970 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u49 Z2490 49),(R Z7127 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3574,(R Z7839 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z923,Z5096,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6412,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2746 56),(R (R Z7420 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z286,(R Z4326 u96 96),Z286,Z286⟩,⟨Z1101,(R Z5330 u100 100),Z1101,Z1101⟩,⟨Z1954,(R (R Z6764 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u63 Z3012 63),Z7520,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z455,(R Z4741 u100 100),Z455,Z455⟩,⟨Z1323,Z5575,Z1323,Z1323⟩,⟨(R Z2240 u111 111),(R Z6882 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3384,Z7742,Z3384,Z3384⟩⟩,⟨⟨(R Z590 u16 16),Z4924,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1429 60),(R (R Z6042 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2521 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4959 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R Z6232 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2558 113),(R Z7282 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z161,Z4122,Z161,Z161⟩,⟨Z985,(R Z5155 u100 100),Z985,Z985⟩,⟨(R Z1791 u39 39),Z6540,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2791 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z322 u39 39),Z4445,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1140,(R (R Z5397 u42 42) u106 106),Z1140,Z1140⟩,⟨(R u103 Z2010 103),Z6803,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7622 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z513,Z4786,Z513,Z513⟩,⟨Z1359,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1359,Z1359⟩,⟨(R u109 Z2322 109),Z6961,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,Z7774,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,(R (R Z4995 u42 42) u106 106),Z724,Z724⟩,⟨(R u29 Z1501 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2613 113),Z7318,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4166,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1015 u24 24),Z5220,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1830,Z6604,Z1830,Z1830⟩,⟨(R u49 Z2895 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1184 88),(R Z5455 u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6840,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z3207,Z7709,Z3207,Z3207⟩⟩,⟨⟨Z545,(R Z4838 u96 96),Z545,Z545⟩,⟨Z1393,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1393,Z1393⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7071 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3521,Z7809,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5062 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7407 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z262,Z4246,Z262,Z262⟩,⟨Z1035,(R Z5275 u100 100),Z1035,Z1035⟩,⟨Z1924,(R Z6688 u64 64),Z1924,Z1924⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7483 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4650 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1286 93),(R Z5533 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2218,Z6861,Z2218,Z2218⟩,⟨Z3327,(R Z7729 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z567,Z4907,Z567,Z567⟩,⟨(R u60 Z1417 60),Z5992,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2506 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R Z7845 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z931,Z5109,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6432,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2750 56),(R (R Z7435 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z290,Z4346,Z290,Z290⟩,⟨Z1114,(R (R Z5345 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1962,(R (R Z6779 u16 16) u80 80),Z1962,Z1962⟩,⟨(R (R Z3046 u124 124) u127 127),Z7525,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z476,Z4751,Z476,Z476⟩,⟨Z1335,Z5592,Z1335,Z1335⟩,⟨Z2251,Z6911,Z2251,Z2251⟩,⟨Z3395,(R Z7747 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z595,Z4928,Z595,Z595⟩,⟨(R u60 Z1433 60),Z6062,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u49 Z2525 49),Z7242,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z671,(R Z4968 u96 96),Z671,Z671⟩,⟨(R u93 Z1489 93),Z6252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2579 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z165,Z4135,Z165,Z165⟩,⟨Z991,(R (R Z5176 u42 42) u106 106),Z991,Z991⟩,⟨(R Z1815 u100 100),Z6560,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u103 Z2829 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4470 u96 96),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1161,(R Z5432 u96 96),Z1161,Z1161⟩,⟨(R u103 Z2019 103),Z6810,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7691,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z522,Z4800,Z522,Z522⟩,⟨Z1369,(R Z5666 u100 100),Z1369,Z1369⟩,⟨(R u109 Z2326 109),Z6984,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3489,Z7779,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z767,(R (R (R Z5005 u42 42) u96 96) u106 106),Z767,Z767⟩,⟨(R u29 Z1505 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2617 113),(R Z7369 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4198,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1020 88),(R Z5236 u96 96),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1834,(R Z6626 u64 64),Z1834,Z1834⟩,⟨(R u113 Z2927 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,(R (R (R Z4564 u42 42) u100 100) u106 106),Z357,Z357⟩,⟨(R u88 Z1233 88),(R (R (R Z5466 u42 42) u100 100) u106 106),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u112 Z2071 112),Z6845,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7713,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4849 u96 96) u100 100),Z550,Z550⟩,⟨Z1402,(R Z5759 u100 100),Z1402,Z1402⟩,⟨(R u112 Z2473 112),(R (R Z7076 u16 16) u80 80),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3538,Z7821,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z898,Z5071,Z898,Z898⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z6342 u16 16) u80 80),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2708 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,(R Z4270 u96 96),Z270,Z270⟩,⟨(R u29 Z1050 29),(R (R Z5292 u42 42) u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1943,(R Z6712 u64 64),Z1943,Z1943⟩,⟨(R Z2997 u106 106),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z401 u80 80),Z4686,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1304,(R Z5542 u100 100),Z1304,Z1304⟩,⟨Z2225,Z6866,Z2225,Z2225⟩,⟨Z3337,Z7733,Z3337,Z3337⟩⟩,⟨⟨Z574,(R Z4911 u100 100),Z574,Z574⟩,⟨Z1421,Z6006,Z1421,Z1421⟩,⟨(R u113 Z2510 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,Z5121,Z936,Z936⟩,⟨Z1735,Z6496,Z1735,Z1735⟩,⟨Z2769,(R (R Z7439 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z294,Z4375,Z294,Z294⟩,⟨(R Z1119 u24 24),Z5357,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,(R (R Z6784 u16 16) u80 80),Z1968,Z1968⟩,⟨(R (R Z3050 u124 124) u127 127),Z7546,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z491,(R Z4757 u96 96),Z491,Z491⟩,⟨Z1344,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1344,Z1344⟩,⟨(R u112 Z2275 112),(R (R Z6935 u16 16) u80 80),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3417,(R Z7753 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z605,Z4937,Z605,Z605⟩,⟨Z1447,Z6096,Z1447,Z1447⟩,⟨(R u49 Z2530 49),Z7248,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z695 u16 16),Z4973,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z6272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2589 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z173,(R Z4146 u96 96),Z173,Z173⟩,⟨Z998,(R Z5198 u100 100),Z998,Z998⟩,⟨Z1822,Z6572,Z1822,Z1822⟩,⟨(R u56 Z2843 56),(R (R Z7459 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u103 Z335 103),Z4479,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1172 u24 24) u31 31),Z5437,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6829,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7698,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4806 u42 42) u106 106),Z531,Z531⟩,⟨Z1380,(R (R Z5687 u42 42) u106 106),Z1380,Z1380⟩,⟨(R u45 Z2338 45),Z7017,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,(R Z7795 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R (R Z5014 u42 42) u100 100) u106 106),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1509 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7398 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4213 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z5249,Z1025,Z1025⟩,⟨Z1838,Z6648,Z1838,Z1838⟩,⟨Z2946,(R (R Z7475 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4583 u100 100),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),Z5475,(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨(R Z2133 u106 106),Z6850,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),Z7718,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z557,(R Z4862 u100 100),Z557,Z557⟩,⟨Z1409,Z5805,Z1409,Z1409⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R Z7080 u16 16) u80 80),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,⟨Z3563,(R Z7831 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4003,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z906,(R Z5091 u96 96),Z906,Z906⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z6350,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2731,(R (R Z7416 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z281,Z4278,Z281,Z281⟩,⟨(R u93 Z1082 93),(R Z5317 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R (R Z6733 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7495,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4736,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R (R Z5552 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2235,(R Z6873 u64 64),Z2235,Z2235⟩,⟨Z3357,Z7738,Z3357,Z3357⟩⟩,⟨⟨Z581,Z4919,Z581,Z581⟩,⟨Z1425,Z6020,Z1425,Z1425⟩,⟨(R u113 Z2514 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩⟩,⟨⟨⟨Z146,(R Z4078 u96 96),Z146,Z146⟩,⟨Z960,Z5132,Z960,Z960⟩,⟨(R (R Z1760 u100 100) u106 106),Z6512,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2780,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z298,Z4387,Z298,Z298⟩,⟨(R u88 Z1125 88),(R (R (R Z5366 u42 42) u96 96) u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1973,(R (R Z6788 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u60 Z3056 60),Z7582,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z502,Z4768,Z502,Z502⟩,⟨Z1349,(R (R Z5618 u42 42) u106 106),Z1349,Z1349⟩,⟨(R u45 Z2301 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3428,Z7759,Z3428,Z3428⟩⟩,⟨⟨(R Z612 u80 80),(R Z4942 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1463 u124 124),Z6184,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2550 113),(R Z7264 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z617 u80 80),(R Z4955 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z6216,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2555 113),Z7272,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z158,Z4099,Z158,Z158⟩,⟨Z979,(R Z5148 u100 100),Z979,Z979⟩,⟨(R Z1786 u39 39),(R Z6532 u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2786 u120 120),(R (R Z7448 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z306,Z4434,Z306,Z306⟩,⟨(R u88 Z1135 88),(R (R Z5383 u42 42) u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2006 103),Z6793,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u60 Z3067 60),(R Z7604 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4777 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1356,Z5641,Z1356,Z1356⟩,⟨(R u109 Z2315 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,Z7769,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),(R Z4991 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2604 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z184,(R (R Z4162 u42 42) u106 106),Z184,Z184⟩,⟨Z1009,Z5213,Z1009,Z1009⟩,⟨Z1827,Z6592,Z1827,Z1827⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7464 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z343,(R (R Z4514 u96 96) u100 100),Z343,Z343⟩,⟨(R u88 Z1181 88),Z5448,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2043,Z6837,Z2043,Z2043⟩,⟨Z3200,Z7706,Z3200,Z3200⟩⟩,⟨⟨Z541,(R Z4828 u100 100),Z541,Z541⟩,⟨Z1390,(R (R Z5715 u96 96) u100 100),Z1390,Z1390⟩,⟨(R u109 Z2363 109),(R Z7067 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3505,Z7805,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5036 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7404 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z259,(R (R Z4226 u42 42) u106 106),Z259,Z259⟩,⟨(R u88 Z1032 88),(R Z5268 u100 100),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u109 Z1906 109),(R Z6672 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2971 u42 42),(R (R Z7480 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u88 Z385 88),Z4599,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u29 Z1260 29),Z5515,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2209,Z6857,Z2209,Z2209⟩,⟨Z3321,Z7723,Z3321,Z3321⟩⟩,⟨⟨Z563,Z4904,Z563,Z563⟩,⟨Z1414,(R (R Z5972 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u49 Z2494 49),(R Z7157 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3575,Z7840,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,Z5102,Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6416,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2747 56),(R (R Z7421 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z287,(R Z4331 u100 100),Z287,Z287⟩,⟨Z1102,Z5340,Z1102,Z1102⟩,⟨Z1956,Z6766,Z1956,Z1956⟩,⟨(R u63 Z3018 63),(R Z7521 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z459,Z4742,Z459,Z459⟩,⟨Z1327,(R Z5587 u96 96),Z1327,Z1327⟩,⟨(R Z2241 u111 111),(R Z6883 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3385,Z7743,Z3385,Z3385⟩⟩,⟨⟨(R Z591 u16 16),Z4925,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,(R (R Z6044 u16 16) u80 80),Z1430,Z1430⟩,⟨Z2522,Z7209,Z2522,Z2522⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4964,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2575,(R Z7291 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z162,Z4126,Z162,Z162⟩,⟨Z986,(R (R Z5158 u42 42) u106 106),Z986,Z986⟩,⟨(R u103 Z1808 103),Z6544,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R Z323 u39 39),Z4446,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1146,(R (R Z5401 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u103 Z2013 103),(R Z6805 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7688,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z516,Z4787,Z516,Z516⟩,⟨Z1360,(R Z5657 u96 96),Z1360,Z1360⟩,⟨(R u109 Z2323 109),Z6962,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,(R Z7775 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z745 u16 16) u31 31),Z5000,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R u29 Z1502 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2614 113),Z7323,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u100 100),Z4167,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u88 Z1016 88),(R Z5224 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1831,Z6608,Z1831,Z1831⟩,⟨(R u49 Z2902 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z347,(R Z4546 u96 96),Z347,Z347⟩,⟨Z1200,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1200,Z1200⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6841,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z3208,Z7710,Z3208,Z3208⟩⟩,⟨⟨Z546,(R Z4839 u100 100),Z546,Z546⟩,⟨Z1394,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2395 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3528,(R Z7811 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z883,Z5064,Z883,Z883⟩,⟨(R u93 Z1591 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z7408 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z263,Z4254,Z263,Z263⟩,⟨Z1039,(R (R Z5278 u42 42) u106 106),Z1039,Z1039⟩,⟨Z1936,Z6692,Z1936,Z1936⟩,⟨(R Z2994 u124 124),(R (R Z7484 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z392,(R (R Z4651 u42 42) u106 106),Z392,Z392⟩,⟨(R u93 Z1287 93),(R (R (R Z5535 u42 42) u96 96) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,(R Z6862 u64 64),Z2219,Z2219⟩,⟨Z3328,Z7730,Z3328,Z3328⟩⟩,⟨⟨Z568,Z4908,Z568,Z568⟩,⟨Z1418,Z5996,Z1418,Z1418⟩,⟨(R u113 Z2507 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3594,(R Z7847 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z932,(R Z5117 u100 100),Z932,Z932⟩,⟨Z1712,Z6440,Z1712,Z1712⟩,⟨Z2754,(R (R Z7436 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z291,Z4362,Z291,Z291⟩,⟨(R Z1116 u24 24),(R Z5352 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1963,(R (R Z6780 u16 16) u80 80),Z1963,Z1963⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7530 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4754,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1336,Z5596,Z1336,Z1336⟩,⟨(R u60 Z2252 60),(R (R Z6917 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3397,Z7748,Z3397,Z3397⟩⟩,⟨⟨Z599,(R (R Z4930 u42 42) u106 106),Z599,Z599⟩,⟨Z1434,Z6070,Z1434,Z1434⟩,⟨(R u49 Z2526 49),Z7245,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z692 u16 16),(R Z4969 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),Z6256,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2586 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z166,Z4138,Z166,Z166⟩,⟨Z992,Z5195,Z992,Z992⟩,⟨Z1819,Z6564,Z1819,Z1819⟩,⟨(R u103 Z2832 103),(R (R Z7456 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z331,(R Z4474 u100 100),Z331,Z331⟩,⟨Z1167,(R Z5433 u100 100),Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z6812,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7692,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z524,(R Z4802 u96 96),Z524,Z524⟩,⟨Z1370,(R (R Z5673 u42 42) u106 106),Z1370,Z1370⟩,⟨(R (R u109 Z2328 109) u111 111),Z6987,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3491,(R Z7781 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),(R Z5006 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2626,(R Z7376 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z200 1),Z4202,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1021 88),Z5238,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1835,Z6632,Z1835,Z1835⟩,⟨(R u113 Z2928 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,(R Z4567 u100 100),Z360,Z360⟩,⟨(R u88 Z1239 88),(R Z5467 u100 100),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z2121 109),(R Z6847 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7715,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R (R (R Z4852 u42 42) u96 96) u106 106),Z551,Z551⟩,⟨Z1406,(R (R (R Z5768 u42 42) u100 100) u106 106),Z1406,Z1406⟩,⟨(R u112 Z2475 112),(R (R Z7077 u16 16) u80 80),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3540,(R Z7822 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,(R Z5078 u100 100),Z901,Z901⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z6344 u16 16) u80 80),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2714 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z275,(R Z4273 u100 100),Z275,Z275⟩,⟨Z1065,(R (R Z5296 u42 42) u106 106),Z1065,Z1065⟩,⟨Z1945,(R (R Z6716 u16 16) u80 80),Z1945,Z1945⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z406,Z4733,Z406,Z406⟩,⟨Z1307,(R (R (R Z5544 u42 42) u100 100) u106 106),Z1307,Z1307⟩,⟨Z2229,(R Z6868 u64 64),Z2229,Z2229⟩,⟨Z3339,Z7734,Z3339,Z3339⟩⟩,⟨⟨Z575,Z4912,Z575,Z575⟩,⟨(R u60 Z1422 60),Z6008,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2511 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z941,(R Z5128 u100 100),Z941,Z941⟩,⟨(R Z1736 u42 42),Z6500,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2770,(R (R Z7440 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z295,(R Z4378 u96 96),Z295,Z295⟩,⟨(R Z1121 u24 24),Z5361,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,(R (R Z6785 u16 16) u80 80),Z1969,Z1969⟩,⟨(R Z3051 u127 127),Z7550,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z496,(R Z4758 u100 100),Z496,Z496⟩,⟨Z1345,(R Z5602 u96 96),Z1345,Z1345⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R Z6936 u16 16) u80 80),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨Z3422,Z7756,Z3422,Z3422⟩⟩,⟨⟨Z606,Z4939,Z606,Z606⟩,⟨Z1453,(R (R Z6110 u16 16) u80 80),Z1453,Z1453⟩,⟨(R u49 Z2531 49),Z7249,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z714,Z4977,Z714,Z714⟩,⟨(R u93 Z1494 93),Z6284,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2590 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z175,(R Z4150 u100 100),Z175,Z175⟩,⟨Z999,Z5199,Z999,Z999⟩,⟨Z1823,Z6576,Z1823,Z1823⟩,⟨(R u56 Z2846 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4486 u42 42) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1175 88),Z5441,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6830,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7699,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z533,Z4814,Z533,Z533⟩,⟨(R Z1382 u31 31),Z5696,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2339 45),Z7020,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3498,(R Z7796 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5019 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7400 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4214 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1026 88),(R (R Z5258 u96 96) u100 100),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1839,Z6656,Z1839,Z1839⟩,⟨(R u60 Z2950 60),(R (R Z7476 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4594 u42 42) u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R Z5488 u42 42) u106 106),(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,⟨Z2189,Z6851,Z2189,Z2189⟩,⟨Z3317,Z7719,Z3317,Z3317⟩⟩,⟨⟨Z559,(R Z4866 u100 100),Z559,Z559⟩,⟨Z1410,(R (R Z5841 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,⟨Z3564,(R Z7832 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4006 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z907,(R Z5092 u100 100),Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6358,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,(R (R Z7417 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z282,Z4306,Z282,Z282⟩,⟨(R u93 Z1083 93),Z5318,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1949,(R Z6747 u64 64),Z1949,Z1949⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7498,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4737,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1320,Z5553,Z1320,Z1320⟩,⟨(R Z2236 u111 111),Z6875,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3359,Z7739,Z3359,Z3359⟩⟩,⟨⟨Z585,Z4921,Z585,Z585⟩,⟨(R u60 Z1426 60),Z6024,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2515 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩,⟨⟨⟨Z147,(R Z4083 u100 100),Z147,Z147⟩,⟨Z962,(R (R Z5138 u96 96) u100 100),Z962,Z962⟩,⟨(R Z1761 u100 100),Z6516,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2781 u120 120),(R (R Z7444 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z299,(R (R Z4394 u42 42) u106 106),Z299,Z299⟩,⟨Z1131,(R Z5373 u100 100),Z1131,Z1131⟩,⟨Z1974,(R (R Z6789 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u60 Z3060 60),(R Z7587 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z506,Z4770,Z506,Z506⟩,⟨Z1352,Z5619,Z1352,Z1352⟩,⟨(R u45 Z2303 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3434,Z7760,Z3434,Z3434⟩⟩,⟨⟨(R Z613 u80 80),Z4943,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),Z6192,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u113 Z2551 113),Z7265,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28374 ok28374)
