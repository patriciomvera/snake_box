import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28657 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 97318121808009) (lf 139648446742556) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 16845488142) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 9076689871766028861448) (lf 7449960495) (lf 7449960495))) (node (node (lf 92368171745412) (lf 11275624534) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737416605713) (lf 1376328) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 16845684774) (lf 5839167571) (lf 5839167571)) (node (lf 8657936477) (lf 7305739396888977145876) (lf 8657936477) (lf 8657936477))) (node (node (lf 14161191059) (lf 1008918479804039244) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 864790090273521716) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1130512369932877872) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 140749300564016) (lf 3408159) (lf 3408159))) (node (node (lf 8117414155484147122316) (lf 918834384642424848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 137999849668635) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 1130533264412213352) (lf 15638241477) (lf 15638241477)) (node (lf 3391829) (lf 8560226106682844512324) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 116553870237712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 7527082316872943042590) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1098963530759962638) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224480056519836713138) (lf 130851279847436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957888517) (lf 1144008874291871788) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308953267) (lf 7822230229749414133804) (lf 16308953267) (lf 16308953267)) (node (lf 16443416773) (lf 15838961772) (lf 16443416773) (lf 16443416773)) (node (lf 2105473) (lf 90170020102166) (lf 2105473) (lf 2105473))) (node (node (lf 117110136348821) (lf 17046986878) (lf 117110136348821) (lf 117110136348821)) (node (lf 516157) (lf 139650057355316) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 1130512370469748792) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 130855172161606) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 6346391615862070296604) (lf 319523) (lf 319523)) (node (lf 11806492703664705568816) (lf 828747552714588168) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7986798663) (lf 78074452492296) (lf 7986798663) (lf 7986798663)) (node (lf 3375457) (lf 9445777909713082318918) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 918841536836894748) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1008893184392740894) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1130517865612050452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 65428660084791) (lf 96766553096206) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 139649520484396) (lf 103915996881045) (lf 103915996881045)) (node (lf 761939) (lf 1130512369127571492) (lf 761939) (lf 761939)) (node (lf 3416479) (lf 7305703369191469744150) (lf 3416479) (lf 3416479))) (node (node (lf 100615985488007) (lf 10603446288) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 139650191573046) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 1062957274601717828) (lf 843877) (lf 843877)) (node (lf 3473723) (lf 135256305746036) (lf 3473723) (lf 3473723))) (node (node (lf 6641602578041397330052) (lf 9371720694350722990108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 1153059502443986952) (lf 1614019) (lf 1614019)) (node (lf 1621353597059760200) (lf 9076473698983914684424) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260777))) (node (node (node (lf 10134560903) (lf 954849988058832926) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 123156577386542) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879407022094) (lf 882790749182656534) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 2023657) (lf 90169885884436) (lf 2023657) (lf 2023657))) (node (node (lf 26939175854089) (lf 13087801408) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 1008922871206674478) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 1130517866820010022) (lf 1728667) (lf 1728667)) (node (lf 3408145) (lf 96768029491236) (lf 3408145) (lf 3408145))) (node (node (lf 1269787) (lf 100059182383120) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 17046683720) (lf 499757) (lf 499757)) (node (lf 1990851) (lf 1130534361642156102) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 7305793459875714990136) (lf 3162439) (lf 3162439))) (node (node (lf 819747502366670982) (lf 100066027552796) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5839069255) (lf 936833944040112140) (lf 5839069255) (lf 5839069255)) (node (lf 59930564993069) (lf 7231916385199915925512) (lf 59930564993069) (lf 59930564993069)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 100066497421366) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 864783498035593246) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 1130500273023090702) (lf 1663051) (lf 1663051)) (node (lf 16040935654) (lf 9076734907762302648328) (lf 16040935654) (lf 16040935654))) (node (node (lf 1006739467) (lf 94561087356963) (lf 1006739467) (lf 1006739467)) (node (lf 11879678120) (lf 123156577386582) (lf 11879678120) (lf 11879678120)) (node (lf 14295916691) (lf 16845832248) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 8560172037099036901396) (lf 2089087) (lf 2089087))) (node (node (lf 1946329107) (lf 1144026463994478659) (lf 1946329107) (lf 1946329107)) (node (lf 4362543157) (lf 954862082686779444) (lf 4362543157) (lf 4362543157)) (node (lf 14832738461) (lf 1130531061630828592) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 127555697705016) (lf 3522847) (lf 3522847))) (node (node (lf 10551960965571011592206) (lf 954868679756480528) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 698136016694919176) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 1130537662458789992) (lf 15906676901) (lf 15906676901)) (node (lf 3359063) (lf 9076734940747651481668) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 1335312) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 819741998432305182) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082885) (lf 10403086356) (lf 114912724082885) (lf 114912724082885)) (node (lf 64329148440629) (lf 8707800028486463782924) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 95118293049483) (lf 10939334702) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 8264961094718503436332) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 16846323828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8657838145) (lf 107762206408726) (lf 8657838145) (lf 8657838145))) (node (node (lf 954862087049461892) (lf 92369445945360) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516123) (lf 8265006136212335362102) (lf 516123) (lf 516123)) (node (lf 12987084341976450695248) (lf 1130533261190987832) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457327) (lf 127557308317776) (lf 3457327) (lf 3457327))) (node (node (lf 1466531) (lf 86871887822876) (lf 1466531) (lf 1466531)) (node (lf 106115557171377) (lf 891797947497889800) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577798375) (lf 81372987424776) (lf 16577798375) (lf 16577798375)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 139648580960286) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747531) (lf 1130534358286712852) (lf 7449747531) (lf 7449747531)) (node (lf 13798732086116386390070) (lf 129751902421006) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3154255887) (lf 878307492667850806) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759956) (lf 12080021550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680011) (lf 1098968479434702884) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 7305739397988488773654) (lf 3547567) (lf 3547567))) (node (node (lf 100065692762246) (lf 100066832859152) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056363) (lf 112163071557696) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 1098986071620747332) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 9445525690541763067942) (lf 3375425) (lf 3375425))) (node (node (lf 8412526040113556504708) (lf 10469359644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 698140415009931276) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 101164197019656) (lf 15638257833) (lf 15638257833)) (lf 3195245))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (node (lf 34637770711055) (lf 864790095776448564) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 936833944711200790) (lf 5436448785) (lf 5436448785)) (node (lf 17248985273) (lf 107762072190996) (lf 17248985273) (lf 17248985273))) (node (node (lf 44531361882121) (lf 116561319460936) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 139646433148974) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1130533259983028262) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 135250937036836) (lf 3522833) (lf 3522833))) (node (node (lf 221195) (lf 5771739152) (lf 221195) (lf 221195)) (node (lf 12953559197) (lf 123158993305676) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 1153030366660919366) (lf 7315726437) (lf 7315726437)) (node (lf 3424585) (lf 7674737348549831868472) (lf 3424585) (lf 3424585))) (node (node (lf 1035927981061849222) (lf 105563585773596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 126457193447558) (lf 1071941932861472780) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315497005) (lf 7231952413996934955016) (lf 7315497005) (lf 7315497005)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 86865915133968) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 11275583518) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 1130511268139532302) (lf 15772262603) (lf 15772262603)) (node (lf 1990771) (lf 81373255860236) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 810742501865848876) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 17047027838) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 13288128539) (lf 64327672045637) (lf 64327672045637)) (node (lf 14093889002892771967038) (lf 8707754996888236507156) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 5704491029) (lf 704579) (lf 5704491029) (lf 5704491029)) (node (lf 106115288719529) (lf 112162266251316) (lf 106115288719529) (lf 106115288719529)) (node (lf 8523620447) (lf 1098975076504469552) (lf 8523620447) (lf 8523620447)) (node (lf 3260709) (lf 140749837434936) (lf 3260709) (lf 3260709))) (node (node (lf 105014031999119) (lf 1008918473160097808) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 1130485978969063432) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 1071986464089030764) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 8560226107782356140102) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 139646432993296) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 8265006123018195828766) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 747682760227078164) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662549) (lf 6051207674188580175886) (lf 16443662549) (lf 16443662549))) (node (node (lf 112711552835717) (lf 1597486) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 918828887084433452) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 17181139072) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248821441) (lf 129752439291926) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080563219) (lf 954848888546885648) (lf 2080563219) (lf 2080563219)) (node (lf 1548467) (lf 918834385313693750) (lf 1548467) (lf 1548467)) (node (lf 1585337444088922192) (lf 1130537659237564472) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3211569) (lf 135253889826896) (lf 3211569) (lf 3211569))) (node (node (lf 10773348927598900822020) (lf 819747501627588636) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151800) (lf 1062934733338279944) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 82472499068936) (lf 16040911047) (lf 16040911047)) (lf 3195235))) (node (node (node (lf 1543577607) (lf 89620801241118) (lf 1543577607) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 918828893258481708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449698375) (lf 10403102742) (lf 7449698375) (lf 7449698375)) (node (lf 17114783975) (lf 9445525677347623534606) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871016292486) (lf 107214598225974) (lf 86871016292486) (lf 86871016292486)) (node (lf 1499191) (lf 12214255662) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 792724804284579878) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 7674728322658879438870) (lf 3326217) (lf 3326217))) (node (node (lf 3825393685) (lf 1376272) (lf 3825393685) (lf 3825393685)) (node (lf 4362575925) (lf 12885606464) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 1153059506470518852) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 9445561724836340236336) (lf 3506497) (lf 3506497))) (node (node (lf 10846928735012479320070) (lf 7527082315773431414812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 738675560435449868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13355938164705535279146) (lf 127552476479496) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 107213927809068) (lf 13356032135) (lf 13356032135)) (node (lf 91277957880799342247591950) (lf 12080971828) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750395977) (lf 1130533258909286422) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248886969) (lf 129752305074196) (lf 17248886969) (lf 17248886969))) (node (node (lf 10035389073414974177288) (lf 1335368) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015642742935) (lf 7527091336166825705524) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 1130537658029604902) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 135251071254566) (lf 3490073) (lf 3490073))) (node (node (lf 1269899) (lf 864790088797028368) (lf 1269899) (lf 1269899)) (node (lf 864795044384964764) (lf 139652204838996) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852630117) (lf 1130533262801600592) (lf 7852630117) (lf 7852630117)) (node (lf 3440973) (lf 9076734934150581715000) (lf 3440973) (lf 3440973))) (node (node (lf 128104447402149) (lf 112160655638556) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 1107970729880502284) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 9445561702846107680776) (lf 130307833233580) (lf 130307833233580)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 10939334672) (lf 1335435) (lf 1335435)) (node (lf 8560118005452542083208) (lf 1008893184392413214) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388921869) (lf 1044920335231418382) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577896691) (lf 96766418878476) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740957888523) (lf 918841537910636588) (lf 24740957888523) (lf 24740957888523)) (node (lf 7717969971) (lf 11543101484) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509879316) (lf 16846028880) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445881521099734106302) (lf 9002947938064399990804) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99516339626131) (lf 15033172003) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 12080300084) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 1153018270220419099) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 135253084520516) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459918) (lf 704528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568176) (lf 1130493675550572552) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 1130537662861443182) (lf 7047274535) (lf 7047274535)) (node (lf 3473755) (lf 9076734941847163109446) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 107212853067804) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 918821191174160414) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 1130511268542185492) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443416757) (lf 8781325797102559870990) (lf 16443416757) (lf 16443416757))) (node (node (lf 918828891447050372) (lf 98961818288163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 8265096202707324796972) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 828752501791981604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195139) (lf 140747555733526) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 86864505847824) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 12214517814) (lf 1564851) (lf 1564851)) (node (lf 15101305041) (lf 1130512371275055172) (lf 15101305041) (lf 15101305041)) (node (lf 3424567) (lf 134156257230956) (lf 3424567) (lf 3424567))) (node (node (lf 99517145063557) (lf 1144006674798854172) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 1098963530357309448) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 7674521149379438624776) (lf 15503777959) (lf 15503777959)) (lf 3342691))) (node (node (node (lf 2617434119) (lf 819741998096760862) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 100066832859182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407054918) (lf 1130494776001740822) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 140204310323383) (lf 82473304375316) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86871016292486) (lf 1144014371850010678) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424767508519) (lf 1144019866924613678) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 1130511269750145062) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 8560226081394077073430) (lf 3244301) (lf 3244301))) (node (node (lf 153933104447496) (lf 94562832187408) (lf 153933104447496) (lf 153933104447496)) (node (lf 4094074925) (lf 13690830920) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 1130531063107223622) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 7674737344151785357360) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952352403462) (lf 9371756723147742019612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 1130504670935449612) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023324234301610) (lf 135249057988616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195253))) (node (node (node (lf 9740205138888510980100) (lf 100066833752118) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 105564391145536) (lf 1450033) (lf 1450033)) (node (lf 1712332) (lf 1130538756467507222) (lf 1712332) (lf 1712332)) (node (lf 2089211) (lf 140747421515796) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 139651063988296) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 9371765743541136310324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761933) (lf 1130504673351368752) (lf 761933) (lf 761933)) (node (lf 3473693) (lf 129754184122416) (lf 3473693) (lf 3473693))) (node (node (lf 846763051944411276) (lf 1008905279020367888) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 137997836312584) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 1130537660848177232) (lf 7852564517) (lf 7852564517)) (node (lf 3408207) (lf 8707755023276515573828) (lf 3408207) (lf 3408207))) (node (node (lf 101716168335497) (lf 10469687324) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 675618011243266062) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307430383788) (lf 9076680864566774104072) (lf 130307430383788) (lf 130307430383788)) (lf 3539325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 774711505488019486) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101424440460528091144) (lf 738675560569667598) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826438291503) (lf 9445624753240890982408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11275411590) (lf 1376419) (lf 11275411590) (lf 11275411590)) (node (lf 1369121227842879504) (lf 139649252048968) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7718215763) (lf 11812429872) (lf 7718215763) (lf 7718215763)) (node (lf 1711438234930479164) (lf 7674674278363839266836) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 12013723795) (lf 13691543628) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 936845489918836784) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 107764488110136) (lf 3440927) (lf 3440927))) (node (node (lf 1302559) (lf 1008906378532012048) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 138005084799003) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 1071984265065775208) (lf 15638241445) (lf 15638241445)) (node (lf 3424597) (lf 8707800059272789360708) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 10939449360) (lf 1089541) (lf 1089541)) (node (lf 3154468875) (lf 8264952079822667284510) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 1107970730014720014) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 135249326424076) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 100066497314862) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 8264952087519248678956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295802005) (lf 16846258284) (lf 14295802005) (lf 14295802005)) (node (lf 8658083937) (lf 91269531746326) (lf 8658083937) (lf 8658083937))) (node (node (lf 810733704834072708) (lf 17046683715) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499763) (lf 864791188845625398) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 936849887965347896) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 134153707094086) (lf 3457325) (lf 3457325))) (node (node (lf 1351843) (lf 6715326497336932417564) (lf 1351843) (lf 1351843)) (node (lf 11806492703664571351088) (lf 1130504670667014152) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7986798631) (lf 8781289765007005958152) (lf 7986798631) (lf 7986798631)) (node (lf 3408225) (lf 8707908152260916215888) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 85767678877724) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 10603905054) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1044920335634071572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826975162455) (lf 101164599672846) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 25839664226315) (lf 12080144436) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322458773) (lf 98960878764078) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 1044925283906158628) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 7674638250666331865110) (lf 3449251) (lf 3449251))) (node (node (lf 819742003734659206) (lf 1144001175226662928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466523) (lf 918839882200711232) (lf 1466523) (lf 1466523)) (node (lf 876647) (lf 1130533261996294212) (lf 876647) (lf 876647)) (node (lf 3506491) (lf 140753863966836) (lf 3506491) (lf 3506491))) (node (node (lf 8412526040113757855906) (lf 819740897712652316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 698136016963354636) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760200) (lf 9445408580458776805384) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3309929))) (node (node (node (lf 11208302727) (lf 86867190505502) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 1376302) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 1130511268676403222) (lf 1712209) (lf 1712209)) (node (lf 2023609) (lf 91269397528596) (lf 2023609) (lf 2023609))) (node (node (lf 44531361898505) (lf 1144019866924638272) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 14227767342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 1044926383417786406) (lf 2056395) (lf 2056395)) (node (lf 3440913) (lf 108862657576996) (lf 3440913) (lf 3440913))) (node (node (lf 237595) (lf 105557411610640) (lf 237595) (lf 237595)) (node (lf 499741) (lf 8265096220299510841420) (lf 499741) (lf 499741)) (node (lf 1990819) (lf 1098987171132375110) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 7674728341350577111096) (lf 3293511) (lf 3293511))) (node (node (lf 1035927981128999074) (lf 9371765730346996776988) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 98531217821732469624815622) (lf 1044920335097200652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 7305703361494888349704) (lf 7315693645) (lf 7315693645)) (lf 3277175)))) (node (node (node (node (lf 1335429) (lf 89620666875920) (lf 1335429) (lf 1335429)) (node (lf 101716705222793) (lf 92369580523550) (lf 101716705222793) (lf 101716705222793)) (node (lf 630859) (lf 828747553117241358) (lf 630859) (lf 630859)) (node (lf 17047609578) (lf 9445669789237164769288) (lf 17047609578) (lf 17047609578))) (node (node (lf 80396297311661228071944203) (lf 94568939110444) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12886352044) (lf 1376342) (lf 12886352044) (lf 12886352044)) (node (lf 1089987672217763986) (lf 13153894427) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 70927023792239) (lf 9076680871163843870740) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 3556941843) (lf 14227767363) (lf 3556941843) (lf 3556941843)) (node (lf 106115288719541) (lf 12080185396) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1062946279485440048) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 129754720993336) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399830) (lf 12885426192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 1130481580922486792) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 1108013062084804712) (lf 16443547845) (lf 16443547845)) (node (lf 3408215) (lf 9445669822222513602628) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 548880) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7527091324072197799966) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 16845537300) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852564533) (lf 5534689832924518449166) (lf 7852564533) (lf 7852564533))) (node (node (lf 112710479093899) (lf 112163272884270) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538930286629) (lf 100067101294636) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426781003847) (lf 16509747227) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249067233) (lf 108861718052886) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822230220957683957892) (lf 774704900767711248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 1071957876786708536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506479) (lf 129756331606096) (lf 3506479) (lf 3506479))) (node (node (lf 1351717) (lf 9371657643955939688476) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 1130512367248523272) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257863) (lf 7305577260705321746440) (lf 15638257863) (lf 15638257863)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 1144000075715338268) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 94569274654764) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747527) (lf 1098963531162615828) (lf 7449747527) (lf 7449747527)) (node (lf 13798700558169410289718) (lf 130851414065166) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3154370575) (lf 107214598111286) (lf 3154370575) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 100060390408238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 614427) (lf 1130537657895387172) (lf 614427) (lf 614427)) (node (lf 3178761) (lf 7674674279463350894614) (lf 3178761) (lf 3178761))) (node (node (lf 100066162565254) (lf 105564391079952) (lf 100066162565254) (lf 100066162565254)) (node (lf 2056347) (lf 954868679890862144) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 1130537660042870852) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 9445561719338782097446) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 1144000075715166236) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 1130485979237498892) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241449) (lf 107761266884616) (lf 15638241449) (lf 15638241449)) (lf 3244397))) (node (node (node (lf 13355835527) (lf 1144003926154002462) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 98967321378868) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 1130517865746268182) (lf 6510223433) (lf 6510223433)) (node (lf 2007273) (lf 108861583835156) (lf 2007273) (lf 2007273))) (node (node (lf 44533509398541) (lf 5771952195) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669463) (lf 15033172014) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 1071947981182058534) (lf 6510321749) (lf 6510321749)) (node (lf 3522835) (lf 140748495257636) (lf 3522835) (lf 3522835))) (node (node (lf 1286299) (lf 123151745138704) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 139651667968076) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 1153059506604736582) (lf 7852597349) (lf 7852597349)) (node (lf 3457353) (lf 8560181064089500958776) (lf 3457353) (lf 3457353))) (node (node (lf 97318121824421) (lf 918820090991411228) (lf 97318121824421) (lf 97318121824421)) (node (lf 126457193447558) (lf 1130534357749841932) (lf 126457193447558) (lf 126457193447558)) (node (lf 13429720636300764741676) (lf 7305739390291907379208) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 13086605328) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 7527046288075924013086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980235) (lf 891797947900542990) (lf 13758980235) (lf 13758980235)) (node (lf 7986913395) (lf 7674512144379207122956) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 810742495423397932) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 810742494416715820) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 13288824902) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093884494345342271550) (lf 8781541973183208931348) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3556941829) (lf 1597526) (lf 3556941829) (lf 3556941829)) (node (lf 12953526455) (lf 954862082821095476) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 1130537658700693552) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 108864805060676) (lf 3309861) (lf 3309861))) (node (node (lf 855771350710796430) (lf 13690830864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325151) (lf 10402988040) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 1130534364192292972) (lf 7449944167) (lf 7449944167)) (node (lf 3359067) (lf 8707800060372300988486) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 711654507528044572) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 105563719991326) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 1130494775867523092) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662517) (lf 6493929531958414721038) (lf 16443662517) (lf 16443662517))) (node (node (lf 112711552966797) (lf 139648916504622) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 11543314476) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672326) (lf 17181925504) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304291655872) (lf 130851950936086) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 3691175955) (lf 10469212176) (lf 3691175955) (lf 3691175955)) (node (lf 1548459) (lf 8265060179407863906358) (lf 1548459) (lf 1548459)) (node (lf 1585337444088905808) (lf 1130538758749208632) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3244337) (lf 140751448047696) (lf 3244337) (lf 3244337))) (node (node (lf 99517413531813) (lf 954855490448949276) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231151792) (lf 1130533257969762312) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015)) (lf 3228003))) (node (node (node (lf 2617319431) (lf 810737553727979550) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 954857690277511212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5033746447) (lf 16845553686) (lf 5033746447) (lf 5033746447)) (node (lf 17114783927) (lf 8781478919489890746382) (lf 17114783927) (lf 17114783927))) (node (node (lf 9597698182) (lf 12215148598) (lf 9597698182) (lf 9597698182)) (node (lf 31339772796967) (lf 1144014369366392878) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 1130500274633703462) (lf 2056413) (lf 2056413)) (node (lf 3358987) (lf 8560172038198548529174) (lf 3358987) (lf 3358987))) (node (node (lf 3825393673) (lf 94561087356944) (lf 3825393673) (lf 3825393673)) (node (lf 4362575917) (lf 123158187999296) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 936857584546742342) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 7305793455477668479024) (lf 3522881) (lf 3522881))) (node (node (lf 10847144912193109418018) (lf 810733700605444124) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943859833552900) (lf 747682759690207244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235)) (lf 3424627))) (node (node (node (lf 7305658333200028598407) (lf 11275624494) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 864791195288076342) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388905489) (lf 1071941933532561430) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105529) (lf 130851816718356) (lf 2105529) (lf 2105529))) (node (node (lf 10035389090457605750796) (lf 589891) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135801968320663) (lf 819754093999734836) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1107976778201088038) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 140748629475366) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 98960878764048) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 15033172054) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1071971070926241872) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 9445777902016500924472) (lf 3457357) (lf 3457357))) (node (node (lf 101716705222823) (lf 954848888681562140) (lf 101716705222823) (lf 101716705222823)) (node (lf 40136939708425) (lf 1130538755796418572) (lf 40136939708425) (lf 40136939708425)) (node (lf 1067481769849749676) (lf 7305793433487435923464) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 13086818320) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123400) (lf 10603577374) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 42336231399437) (lf 1062934733740933134) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 101164465455116) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957921293) (lf 11544059948) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282405043) (lf 1144008871808188460) (lf 12282405043) (lf 12282405043)) (node (lf 14295916741) (lf 15570526312) (lf 14295916741) (lf 14295916741)) (node (lf 9445881521099733975230) (lf 9076734914359372414996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117108525670547) (lf 15033720928) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622761) (lf 1144013269855027252) (lf 12416622761) (lf 12416622761)) (node (lf 1040479) (lf 882806692436803640) (lf 1040479) (lf 1040479)) (node (lf 3227943) (lf 140750642741316) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140077751713934) (lf 15033171984) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96718788228421268288241712) (lf 747682759421771784) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986864231) (lf 1108016360619688046) (lf 7986864231) (lf 7986864231)) (node (lf 3490139) (lf 9445669823322025230406) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 85766739353628) (lf 10000343173) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 112160789856286) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 891797948303196180) (lf 130305886822541) (lf 130305886822541)) (node (lf 1103514964915290292) (lf 9445408583757311688718) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 918828892453707914) (lf 1008905279020367907) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103916265447589) (lf 116559775957036) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843413) (lf 1130504672546062372) (lf 1843413) (lf 1843413)) (node (lf 3219847) (lf 7305658333195195957270) (lf 3219847) (lf 3219847))) (node (node (lf 30238650327059) (lf 864777994168942608) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 1144014369366655030) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 936856485035114564) (lf 17248821469) (lf 17248821469)) (node (lf 3506487) (lf 135255768875116) (lf 3506487) (lf 3506487))) (node (node (lf 125906229469349) (lf 6641602571436743295004) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 1130537656016338952) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 8559964864919107715080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178857))) (node (node (node (lf 4764917767) (lf 864777994370547742) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 105564391079982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322848423588385046542) (lf 792718756635082774) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1144050111280365750) (lf 7231799298206673846292) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 9346855575561) (lf 107215269199936) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 123151745351726) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056415) (lf 891803996086911014) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 9002947939163911618582) (lf 3162383) (lf 3162383))) (node (node (lf 153935386165268) (lf 918828887084204048) (lf 153935386165268) (lf 153935386165268)) (node (lf 4094074909) (lf 14227767368) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 1062958374113345606) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 9445624775231123537968) (lf 3227973) (lf 3227973))) (node (node (lf 100616656707719) (lf 7084369465202851627036) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276495052932) (lf 882790748511567884) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 140746616209416) (lf 1941613) (lf 1941613)) (lf 3228021))) (node (node (node (lf 92368171745412) (lf 105564391891008) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737416622125) (lf 1008911880922333248) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034097868) (lf 11007123492) (lf 15034097868) (lf 15034097868)) (node (lf 2056435) (lf 7305658332095684329492) (lf 2056435) (lf 2056435))) (node (node (lf 3422724115) (lf 954875284275494988) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 864790089333997620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 882802294390292528) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 130853695766576) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 12080021520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523358271) (lf 137998641618964) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 1107999867945271376) (lf 6778560549) (lf 6778560549)) (node (lf 3457359) (lf 9002902928456405270596) (lf 3457359) (lf 3457359))) (node (node (lf 128105521160359) (lf 1144000075715493916) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 698140415144149006) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 9445615746041636225032) (lf 1957999) (lf 1957999)) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 92369580310558) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532526851584983048) (lf 747682759824424974) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8523735087) (lf 8560226073697495678984) (lf 8523735087) (lf 8523735087))) (node (node (lf 11275411588) (lf 1597608) (lf 11275411588) (lf 11275411588)) (node (lf 106114751766697) (lf 13691584588) (lf 106114751766697) (lf 106114751766697)) (node (lf 7718232147) (lf 16845766704) (lf 7718232147) (lf 7718232147)) (node (lf 1711438234930348092) (lf 7305793440084505690132) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 14161207443) (lf 13690830915) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 105565196386356) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 1130517867491098672) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 108863999754296) (lf 3473695) (lf 3473695))) (node (node (lf 34636696838159) (lf 12214255632) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 698134917183275016) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 1130534363923857512) (lf 16443613413) (lf 16443613413)) (node (lf 3473749) (lf 8781587035567761784900) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 5771911184) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 98966650126366) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 1130485979774369812) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679253) (lf 140746884644876) (lf 7852679253) (lf 7852679253))) (node (node (lf 80999653353768227677749252) (lf 105564055535662) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 15973179502) (lf 16443416725) (lf 16443416725)) (node (lf 8658083905) (lf 96767089967126) (lf 8658083905) (lf 8658083905))) (node (node (lf 954848892909928580) (lf 17047249022) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499755) (lf 7527136373262611120182) (lf 499755) (lf 499755)) (node (lf 17114587295) (lf 1130517868027969592) (lf 17114587295) (lf 17114587295)) (node (lf 3359023) (lf 135253218738246) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 7526983236581629083676) (lf 1368227) (lf 1368227)) (node (lf 106115691389105) (lf 882790748243132424) (lf 106115691389105) (lf 106115691389105)) (node (lf 6912794663) (lf 9445372551661757775880) (lf 6912794663) (lf 6912794663)) (node (lf 3440993) (lf 9003056057440805912656) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 123155906297886) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1130533258775068692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975031351) (lf 108861181181966) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 25840603766799) (lf 1144013272338382900) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936804533563976614036) (lf 918833285130780718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778323) (lf 1062939682415673380) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 9445525681745670045718) (lf 3482023) (lf 3482023))) (node (node (lf 86871553228934) (lf 94569274638352) (lf 86871553228934) (lf 86871553228934)) (node (lf 2056371) (lf 12885491776) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 1071964473856475204) (lf 843843) (lf 843843)) (node (lf 3522875) (lf 140753998184566) (lf 3522875) (lf 3522875))) (node (node (lf 8412490009117514285188) (lf 954848888547033116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 698139315498287116) (lf 1663171) (lf 1663171)) (node (lf 197919140266056) (lf 90169080578056) (lf 197919140266056) (lf 197919140266056)) (lf 3342697))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 139649252048942) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 891797948437413910) (lf 5436448841) (lf 5436448841)) (node (lf 17248985321) (lf 96766955749396) (lf 17248985321) (lf 17248985321))) (node (node (lf 44533509398543) (lf 112163272884296) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107957927) (lf 1144030862041055278) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663131) (lf 1130531060959739942) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 114360215797796) (lf 3457297) (lf 3457297))) (node (node (lf 253979) (lf 4832215056) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 116561923440716) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 1130537660177088582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342663) (lf 8560172056890246201400) (lf 3342663) (lf 3342663))) (node (node (lf 1035920284480454790) (lf 7822284264148849655836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15436669122) (lf 1130531059214909452) (lf 15436669122) (lf 15436669122)) (node (lf 7315693613) (lf 7674638242969750470664) (lf 7315693613) (lf 7315693613)) (lf 3342711)))) (node (node (node (node (lf 1597573) (lf 85766403489808) (lf 1597573) (lf 1597573)) (node (lf 128105521225897) (lf 918826693564137502) (lf 128105521225897) (lf 128105521225897)) (node (lf 7181279307) (lf 1130504671069667342) (lf 7181279307) (lf 7181279307)) (node (lf 17047609574) (lf 9445777875628221857800) (lf 17047609574) (lf 17047609574))) (node (node (lf 9597722763) (lf 94562496659500) (lf 9597722763) (lf 9597722763)) (node (lf 12886352040) (lf 139649252048982) (lf 12886352040) (lf 12886352040)) (node (lf 1744981) (lf 13154607172) (lf 1744981) (lf 1744981)) (node (lf 14093889002893308969022) (lf 7674737328758622568468) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 29139004465171) (lf 14228676692) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107974313) (lf 1144013269854912564) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338135) (lf 1071953478740197424) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 130854232637496) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777399822) (lf 112155286896656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 698139315229851656) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1130538761970434152) (lf 16443547813) (lf 16443547813)) (node (lf 3424599) (lf 8707908145663846449220) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 1597456) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 100066161770526) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 738675560972320788) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852433461) (lf 81373390077966) (lf 7852433461) (lf 7852433461))) (node (node (lf 95118293049477) (lf 1335342) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 8265006130714777223212) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 16510050422) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067201) (lf 114359276273686) (lf 17249067201) (lf 17249067201))) (node (node (lf 954862087519248516) (lf 810733698323546128) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11584834534455200006170) (lf 100061330079798) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585337444088922204) (lf 1130534360702631992) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3522863) (lf 130855843250256) (lf 3522863) (lf 3522863))) (node (node (lf 10773348927599370608674) (lf 92369446092828) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 869299194305118384) (lf 936833943771676680) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257831) (lf 7674512142180183867400) (lf 15638257831) (lf 15638257831)) (lf 3539297))) (node (node (node (lf 1105927) (lf 774708756708950046) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 864785697729937452) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436399631) (lf 1130537656821645332) (lf 5436399631) (lf 5436399631)) (node (lf 17114783987) (lf 135249460641806) (lf 17114783987) (lf 17114783987))) (node (node (lf 81604190059559036492267526) (lf 954863182198366262) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857884217955877012) (lf 100061329932334) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765570287955020955674) (lf 1107975678689460260) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 9445561710542689075222) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 11274878992) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227824150015983770) (lf 116561118134336) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 1107993270875504708) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 7305739412282139934768) (lf 3440961) (lf 3440961))) (node (node (lf 30239724199943) (lf 7084360458003596869660) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734143692805) (lf 10403020812) (lf 46734143692805) (lf 46734143692805)) (node (lf 128108541542568) (lf 108860778528776) (lf 128108541542568) (lf 128108541542568)) (lf 3309933))) (node (node (node (lf 11208417415) (lf 1144001175226966046) (lf 11208417415) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 954862088324022324) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416017) (lf 1044920335768289302) (lf 5436416017) (lf 5436416017)) (node (lf 2007225) (lf 114359142055956) (lf 2007225) (lf 2007225))) (node (node (lf 44533509398537) (lf 13086933064) (lf 44533509398537) (lf 44533509398537)) (node (lf 100617327796375) (lf 1144037459110920238) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 1130534359494672422) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 101166210285606) (lf 3408153) (lf 3408153))) (node (node (lf 1302683) (lf 376848) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 1144030862041071700) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 1044949473161969744) (lf 7047258181) (lf 7047258181)) (node (lf 3375437) (lf 8560226100085774745656) (lf 3375437) (lf 3375437))) (node (node (lf 101716168335525) (lf 954848888547246108) (lf 101716168335525) (lf 101716168335525)) (node (lf 126457193447558) (lf 1098963530625744908) (lf 126457193447558) (lf 126457193447558)) (node (lf 130307900154029) (lf 7674674271766769500168) (lf 130307900154029) (lf 130307900154029)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 98966985670672) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 94568603549726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053954476615417994) (lf 936833944174329870) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852679219) (lf 90169349013516) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 107213927022636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717953587) (lf 918828887084220460) (lf 7717953587) (lf 7717953587)) (node (lf 12544308438262509879364) (lf 16845946950) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141304358953151) (lf 9002902902068126203924) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5704687637) (lf 139648916504662) (lf 5704687637) (lf 5704687637)) (node (lf 12416639145) (lf 116560312827956) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 1107982275759226928) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 114362363281476) (lf 3326245) (lf 3326245))) (node (node (lf 999886538786652302) (lf 1008922871206674448) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 16845438984) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 1130537662727225452) (lf 7986815079) (lf 7986815079)) (node (lf 3391835) (lf 8781587036667273412678) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 92369916755996) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 86867190546462) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 1130504671472320532) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547861) (lf 6789077437138304417806) (lf 16443547861) (lf 16443547861))) (node (node (lf 774704907278172292) (lf 98966985834548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 7822338316140471222316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12617996332616565440534) (lf 747687708499165220) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3162371) (lf 134150485868566) (lf 3162371) (lf 3162371))) (node (node (lf 3691241495) (lf 92369580179472) (lf 3691241495) (lf 3691241495)) (node (lf 1548443) (lf 112162400469046) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 1153022670079524920) (lf 15101321425) (lf 15101321425)) (node (lf 3391797) (lf 135255500439656) (lf 3391797) (lf 3391797))) (node (node (lf 95119098552453) (lf 1008898685977493532) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231119024) (lf 1071941932593037320) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577781959) (lf 7231799291609604079624) (lf 16577781959) (lf 16577781959)) (lf 3260771))) (node (node (node (lf 4764803079) (lf 810734798842003486) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 11544100908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375923727) (lf 738675561106538518) (lf 6375923727) (lf 6375923727)) (node (lf 16577781943) (lf 9445669792535699652622) (lf 16577781943) (lf 16577781943))) (node (node (lf 10604372106) (lf 12214362166) (lf 10604372106) (lf 10604372106)) (node (lf 34638441930791) (lf 1008911876090232878) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810587) (lf 1130504672680280102) (lf 1810587) (lf 1810587)) (node (lf 3490059) (lf 7674737329858134196246) (lf 3490059) (lf 3490059))) (node (node (lf 3825377289) (lf 810742494416699408) (lf 3825377289) (lf 3825377289)) (node (lf 4362575901) (lf 9371954901322555981888) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 1130517868967493702) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 7674728336952530599984) (lf 3547567) (lf 3547567))) (node (node (lf 10847144907794593103878) (lf 8264952078723155656732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276964839618) (lf 792718755963994124) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040943819) (lf 130851011411976) (lf 16040943819) (lf 16040943819)) (lf 3539315))) (node (node (node (lf 1122313) (lf 13087604782) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 100066833006646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750395921) (lf 1130534358420930582) (lf 53331750395921) (lf 53331750395921)) (node (lf 1908921) (lf 134150351650836) (lf 1908921) (lf 1908921))) (node (node (lf 10035389090457605750792) (lf 1597512) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7010591510958326464662) (lf 8264961099116549947444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 1130538757541249062) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 101166881374256) (lf 3391773) (lf 3391773))) (node (node (lf 10478164998020038606868) (lf 918833285130780688) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 17046683734) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 1130534362313244752) (lf 7315693605) (lf 7315693605)) (node (lf 3490125) (lf 7674737355146901635140) (lf 3490125) (lf 3490125))) (node (node (lf 97318121824393) (lf 8265096193911231774748) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874311) (lf 698139315632504846) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307833036972) (lf 7674728314962298044424) (lf 130307833036972) (lf 130307833036972)) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 112163272884240) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 1144001175226794014) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162629) (lf 1071941932995690510) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 114358605185036) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143965709) (lf 11543273516) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170899) (lf 810742495758942252) (lf 12148170899) (lf 12148170899)) (node (lf 14295916693) (lf 16846225512) (lf 14295916693) (lf 14295916693)) (node (lf 9445881521099197104318) (lf 9003083046053221351444) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526441) (lf 123157382692916) (lf 12953526441) (lf 12953526441)) (node (lf 778271) (lf 1130511270958104632) (lf 778271) (lf 778271)) (node (lf 3260711) (lf 114362497499206) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 1144037459110920208) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705601592) (lf 1130494775062216712) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927751) (lf 1130538762373087342) (lf 7449927751) (lf 7449927751)) (node (lf 3539291) (lf 8707908146763358076998) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 107212853280796) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 9371864810638310735902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 1130512368053829652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 90169483231246) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 1008905279020490804) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 11543429164) (lf 101716973625493) (lf 101716973625493)) (node (lf 1835220) (lf 882795697320525860) (lf 1835220) (lf 1835220)) (node (lf 3293443) (lf 9445480645749396258838) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 86866250678288) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 123157516910646) (lf 1564827) (lf 1564827)) (node (lf 17248821457) (lf 1044942876092203076) (lf 17248821457) (lf 17248821457)) (node (lf 3359035) (lf 135255903092846) (lf 3359035) (lf 3359035))) (node (node (lf 99517413499013) (lf 7527046286976412385308) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 1130538755527983112) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 8707538817509052563464) (lf 1908841) (lf 1908841)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 86866250981406) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349415) (lf 11274879022) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182422974478) (lf 1130500273559961622) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 2023669) (lf 7305586274501646270484) (lf 2023669) (lf 2023669))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633258023) (lf 589870) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 1130512369261789222) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 9076734915458884042774) (lf 3211535) (lf 3211535))) (node (node (lf 153935386165256) (lf 1008900880973791248) (lf 153935386165256) (lf 153935386165256)) (node (lf 499765) (lf 704584) (lf 499765) (lf 499765)) (node (lf 1925315) (lf 1130533262130511942) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 8707800048277673082928) (lf 3293509) (lf 3293509))) (node (node (lf 127005875314855) (lf 819740899860201500) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 1130511268005314572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742797) (lf 7305658325498614562824) (lf 7315742797) (lf 7315742797)) (lf 3277173))) (node (node (node (lf 9195012228) (lf 11275624520) (lf 9195012228) (lf 9195012228)) (node (lf 26941189365777) (lf 12886278208) (lf 26941189365777) (lf 26941189365777)) (node (lf 1835217) (lf 16845668388) (lf 1835217) (lf 1835217)) (node (lf 2056427) (lf 7305703368091958116372) (lf 2056427) (lf 2056427))) (node (node (lf 82814444134824463330082835) (lf 112155958018115) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 7527136372163099492404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761885) (lf 1130511270421233712) (lf 761885) (lf 761885)) (node (lf 3522845) (lf 134152230699056) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873428) (lf 864791188308672528) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 137998775836694) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 1130538760359821392) (lf 15906709733) (lf 15906709733)) (node (lf 3539279) (lf 9076689904751377694788) (lf 3539279) (lf 3539279))) (node (node (lf 128104447402121) (lf 123155772080156) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1130485979371716622) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735147) (lf 7674737322161552801800) (lf 8523735147) (lf 8523735147)) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 819747501761806366) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101532530700077006856) (lf 792718756098211854) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139654017663206) (lf 8781587002582412951560) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1138699) (lf 139649252352126) (lf 1138699) (lf 1138699)) (node (lf 105564995944616) (lf 14228455508) (lf 105564995944616) (lf 105564995944616)) (node (lf 16309199059) (lf 12349300792) (lf 16309199059) (lf 16309199059)) (node (lf 1711438234393477180) (lf 7674728321559367811092) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 1220629) (lf 13691805772) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 918833285130944564) (lf 4362543159) (lf 4362543159)) (node (lf 14832803997) (lf 1044931880975925296) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 114361557975096) (lf 3490079) (lf 3490079))) (node (node (lf 10551816850382935736334) (lf 918839882200645648) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 1130480481410842632) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 1099005862830047336) (lf 15906676933) (lf 15906676933)) (node (lf 3539285) (lf 9002947964452679057476) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 13086933008) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 7084369466302363254814) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 9932333076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679221) (lf 7674638245168773726220) (lf 7852679221) (lf 7852679221))) (node (node (lf 81000834017446539126980612) (lf 107215269134382) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 9371756731943835041836) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 16846274670) (lf 134704470204565) (lf 134704470204565)) (node (lf 70927023611969) (lf 101165136543766) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 954862087519248530) (lf 711654505045000208) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516139) (lf 7822284278442500816950) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 1130531062167699512) (lf 1843297) (lf 1843297)) (node (lf 3408175) (lf 140750776959046) (lf 3408175) (lf 3408175))) (node (node (lf 1400995) (lf 8264852999531353325596) (lf 1400995) (lf 1400995)) (node (lf 141300197744817) (lf 1130511267736879112) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040927463) (lf 5534689829625983565832) (lf 16040927463) (lf 16040927463)) (node (lf 3473761) (lf 9445777915210640457808) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 9371954882630858309662) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1071941933398343700) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 65427854778423) (lf 114358739402766) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 2080514063) (lf 864791188510081078) (lf 2080514063) (lf 2080514063)) (node (lf 9002857885867424759972) (lf 1008905279020367918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778267) (lf 1071946881670430756) (lf 778267) (lf 778267)) (node (lf 3514795) (lf 7231952421693516349462) (lf 3514795) (lf 3514795))) (node (node (lf 100066162565266) (lf 11274666000) (lf 100066162565266) (lf 100066162565266)) (node (lf 1400987) (lf 918839882871832640) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 1130534361507938372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 9445561718239270469668) (lf 3350935) (lf 3350935))) (node (node (lf 8412526037914533249156) (lf 1008892084880785436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1130484879725854732) (lf 1728707) (lf 1728707)) (node (lf 197919140249672) (lf 96766150443016) (lf 197919140249672) (lf 197919140249672)) (lf 3506539))) (node (node (node (lf 10134610055) (lf 10603749406) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 819754099502661684) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223437) (lf 1130512368188047382) (lf 6510223437) (lf 6510223437)) (node (lf 2105589) (lf 101165002326036) (lf 2105589) (lf 2105589))) (node (node (lf 26939175837705) (lf 116559171977288) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015777091751) (lf 704558) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956932425629850) (lf 1062940781927301158) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490065) (lf 129753378816036) (lf 3490065) (lf 3490065))) (node (node (lf 221203) (lf 112155286683664) (lf 221203) (lf 221203)) (node (lf 12953559213) (lf 13690912844) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1130538759688732742) (lf 1876069) (lf 1876069)) (node (lf 3375433) (lf 9076680890955053170744) (lf 3375433) (lf 3375433))) (node (node (lf 8486322021408760414342) (lf 864776896133988380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13356253318) (lf 1062934733606715404) (lf 13356253318) (lf 13356253318)) (node (lf 59930162339885) (lf 9445525674049088651272) (lf 59930162339885) (lf 59930162339885)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 89620801110032) (lf 1138823) (lf 1138823)) (node (lf 128104984289417) (lf 1008898686111711262) (lf 128104984289417) (lf 128104984289417)) (node (lf 5167996939) (lf 882790748645785614) (lf 5167996939) (lf 5167996939)) (node (lf 139654017663206) (lf 78074720927756) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13624254603) (lf 107213926809644) (lf 13624254603) (lf 13624254603)) (node (lf 105564995944616) (lf 15033761888) (lf 105564995944616) (lf 105564995944616)) (node (lf 64327135158341) (lf 16845930564) (lf 64327135158341) (lf 64327135158341)) (node (lf 14093889002893308837950) (lf 8560181044298291658772) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 3557007381) (lf 1144030862041055299) (lf 3557007381) (lf 3557007381)) (node (lf 12416639157) (lf 8265060178308352278580) (lf 12416639157) (lf 12416639157)) (node (lf 794719) (lf 1130534360165761072) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 135252279214136) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572064459407374) (lf 589840) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 1130484879457419272) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 1153059508886437992) (lf 15369543845) (lf 15369543845)) (node (lf 3473751) (lf 9003056050843736145988) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483134469) (lf 139648916504592) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 7527136360068471586846) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301381) (lf 1130493676355878932) (lf 121510062301381) (lf 121510062301381)) (node (lf 13724904574675183108148) (lf 82472901722126) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 112710479093893) (lf 548910) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 105564659515436) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232641372183) (lf 16846340214) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358772929) (lf 127553416003606) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1237015) (lf 85766739034128) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 12214403126) (lf 1564861) (lf 1564861)) (node (lf 12987084341976450695248) (lf 1098979474550980664) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178801) (lf 134154378182736) (lf 3178801) (lf 3178801))) (node (node (lf 10773348923200854310916) (lf 810740302372831260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545776) (lf 1130531058946473992) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577847527) (lf 8559955857719852957704) (lf 16577847527) (lf 16577847527)) (lf 3162467))) (node (node (node (lf 1006706695) (lf 878296495940796446) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 94569274867756) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747471) (lf 1130538756333289492) (lf 7449747471) (lf 7449747471)) (node (lf 16577880247) (lf 8781388847497343172622) (lf 16577880247) (lf 16577880247))) (node (node (lf 86871016292486) (lf 100066497577014) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 1008906378532012078) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 1153011673150554139) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 7305793441184017317910) (lf 3293449) (lf 3293449))) (node (node (lf 1543675913) (lf 123156577386512) (lf 1543675913) (lf 1543675913)) (node (lf 1548349) (lf 1008911876090413120) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1130538759554515012) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 8560118009296671146032) (lf 3473729) (lf 3473729))) (node (node (lf 56628540203047) (lf 810733699665920028) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 16845471756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 114358336749576) (lf 7449976939) (lf 7449976939)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 94569275613228) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 1008905283852566580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223377) (lf 1130531059885998102) (lf 6510223377) (lf 6510223377)) (node (lf 2105577) (lf 127553281785876) (lf 2105577) (lf 2105577))) (node (node (lf 10035244958226898321416) (lf 589859) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135801968418967) (lf 17046683694) (lf 135801968418967) (lf 135801968418967)) (node (lf 794717) (lf 1098969578946330662) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 130853024677926) (lf 3424537) (lf 3424537))) (node (node (lf 1269907) (lf 139646432821264) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 1130531063778312272) (lf 7047258149) (lf 7047258149)) (node (lf 3391821) (lf 9002947957855609290808) (lf 3391821) (lf 3391821))) (node (node (lf 92919941079177) (lf 10469572636) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 1130537656284774412) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233612) (lf 8560117987306438590472) (lf 130307833233612) (lf 130307833233612)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 100066497314832) (lf 1204363) (lf 1204363)) (node (lf 8560081976655523119240) (lf 819741997224280094) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 1130517865209397262) (lf 1679437) (lf 1679437)) (node (lf 13651122103080490516530) (lf 91268860657676) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1155085) (lf 918828892922937388) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 94563771727916) (lf 3691405331) (lf 3691405331)) (node (lf 12544200348022960848916) (lf 13959913552) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445881521099734106334) (lf 8560226080294565445652) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 46732801187861) (lf 139646433148995) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703145) (lf 1008905279020646452) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523604055) (lf 1130538758212337712) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 127556503011396) (lf 3162407) (lf 3162407))) (node (node (lf 999903581552459926) (lf 14227767312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862534705) (lf 738675560167014408) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047274567) (lf 1099009161364930670) (lf 7047274567) (lf 7047274567)) (node (lf 3440987) (lf 9002947965552190685254) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 774708756574732316) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 10603790366) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629957) (lf 882790749048438804) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547829) (lf 8707538820807587446798) (lf 16443547829) (lf 16443547829))) (node (node (lf 918820095354028164) (lf 954862087988478004) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740197) (lf 112161729380396) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672278) (lf 792723704772952100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 135249997512726) (lf 3187075) (lf 3187075))) (node (node (lf 5838725143) (lf 774706000279355408) (lf 5838725143) (lf 5838725143)) (node (lf 2056381) (lf 116560447045686) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 891820488761327684) (lf 17248821471) (lf 17248821471)) (node (lf 3359031) (lf 140753058660456) (lf 3359031) (lf 3359031))) (node (node (lf 125905692598437) (lf 11275567132) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620096901296) (lf 1130534357481406472) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781927) (lf 7305586267904576503816) (lf 16577781927) (lf 16577781927)) (lf 3309923))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 98967321215022) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449665551) (lf 747682760361295894) (lf 7449665551) (lf 7449665551)) (node (lf 140204310421687) (lf 9445804900524521013262) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10604372102) (lf 13087719478) (lf 10604372102) (lf 10604372102)) (node (lf 31339772698647) (lf 12885426222) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 882796796832153638) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 8560181045397803286550) (lf 3195149) (lf 3195149))) (node (node (lf 1261038683465875464) (lf 819749693805658128) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 532541) (lf 139650862661696) (lf 532541) (lf 532541)) (node (lf 1892547) (lf 1044943975603830854) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 9445615768031868780592) (lf 3178821) (lf 3178821))) (node (node (lf 10847144912192639614982) (lf 98966515908636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 954875284410613892) (lf 828747552983023628) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040943787) (lf 134149546344456) (lf 16040943787) (lf 16040943787)) (lf 3178869))) (node (node (node (lf 4899086345) (lf 98967322124340) (lf 4899086345) (lf 4899086345)) (node (lf 91277957943849737030778894) (lf 12215189558) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750363153) (lf 1130537656955863062) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153056760913526968) (lf 135249863294996) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10035389090457605734408) (lf 139646433034307) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9076653869361651925158) (lf 100067638165556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 1153012772662198299) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 114361021104176) (lf 3440925) (lf 3440925))) (node (node (lf 10478164998020038606860) (lf 954862082686615568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 139653010145376) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 1098992668690514000) (lf 7852564549) (lf 7852564549)) (node (lf 3359055) (lf 8560181070686570725444) (lf 3359055) (lf 3359055))) (node (node (lf 128104984289447) (lf 116558702215196) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453641) (lf 1130484879860072462) (lf 44535120453641) (lf 44535120453641)) (node (lf 1067481769849749676) (lf 8560172030501967134728) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 116559171977232) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 7084360459103108497438) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1130534357884059662) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 129751768203276) (lf 16577880243) (lf 16577880243))) (node (node (lf 42334217707533) (lf 13087637548) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 7527082324569524437036) (lf 16308936883) (lf 16308936883)) (node (lf 14832803989) (lf 15838576667) (lf 14832803989) (lf 14832803989)) (node (lf 9408965512754617893054) (lf 9445804903823055896596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108525670533) (lf 15033983072) (lf 117108525670533) (lf 117108525670533)) (node (lf 864792845495992488) (lf 9371954894725486215220) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8523603999) (lf 891813891691561016) (lf 8523603999) (lf 8523603999)) (node (lf 3309863) (lf 127556637229126) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 17046683664) (lf 303139) (lf 303139)) (node (lf 11806492703664705601584) (lf 792718755695558664) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449927719) (lf 76974940848136) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 9003056051943247773766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 918820090991370268) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 116558836432926) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 936833944576983060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826975260759) (lf 91268994875406) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 918828892453707908) (lf 12080021539) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 891802896575283236) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 7231916392896497319958) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 918821190502694928) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 9371954895824997842998) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942032) (lf 1130531062973005892) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 140753461313646) (lf 3391803) (lf 3391803))) (node (node (lf 125906229502117) (lf 94568469331996) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 1153006725885853704) (lf 680003) (lf 680003)) (node (lf 197919140266084) (lf 9002686722688942260232) (lf 197919140266084) (lf 197919140266084)) (lf 3228009))) (node (node (node (lf 9597689991) (lf 918821190502998046) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 116559507521582) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879407054862) (lf 1130504671606538262) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2105591) (lf 7674521155976508391444) (lf 2105591) (lf 2105591))) (node (node (lf 44531361898509) (lf 12885450816) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 13690830894) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 936839992360697894) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 9445804904922567524374) (lf 3244303) (lf 3244303))) (node (node (lf 153935386148872) (lf 11543085072) (lf 153935386148872) (lf 153935386148872)) (node (lf 4094009373) (lf 15033172040) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1071965573368102982) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 9445669811227397324848) (lf 3342661) (lf 3342661))) (node (node (lf 127004935774343) (lf 8264961085922410414108) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 891797947766325260) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 6789194527430081380360) (lf 7315742765) (lf 7315742765)) (lf 3342709))) (node (node (node (lf 92368171745412) (lf 13087604808) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737416622097) (lf 112161460944968) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 11141341222) (lf 1728595) (lf 1728595)) (node (lf 8658002029) (lf 7231952420594004721684) (lf 8658002029) (lf 8658002029))) (node (node (lf 10134659219) (lf 112163272966220) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 7822284277342989189172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 891809493645049904) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 135251742343216) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651873420) (lf 100060390408208) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 2056219) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 1062977065811017832) (lf 16443580645) (lf 16443580645)) (node (lf 3375445) (lf 9445624786226239815748) (lf 3375445) (lf 3375445))) (node (node (lf 101716705222821) (lf 9371954881531346681884) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259970569) (lf 10403037198) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324271) (lf 8560181037701221892104) (lf 69826438324271) (lf 69826438324271)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p28657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43f62ab8559004143868708762a1f7011421d83d8887310e421684e687d70f0c2d483eaa1f319342b247e58e8e1f923d8c7eb0f62151a0f3c1a503cd43de0d080532123168c84850f58ba617ca879c3b900560f42878c5d30c1143be1e090eea1071b9c3804759a1061d62877c04907b543b60d085a503ad43ae12f81d4a1d3082c04150e78f761702872c3930a4a065a3e2c7c50e41438e25181248497092c120834ca1c31e7c38f50df89b210f286ec24d087602e286dc5690b853fce2d78ff30cb5436613081d4a0e70f0c83950d780e2404286ac6190b161592869c58b094241d23a9c3c10ea51f8616f87e08f8b1d1c3e285be8b43168425883e28d9f1e7c36750d180c20202867c5b505fb01941f542fb85f60ce417e50c98072427a834c19f20d11f860d090c88dbf033438d87e10dbd433600480050285432e0028144a193166402c81d687cb0f0c1f250c78422020a1f4c06b07d10b3e329814685970b3c19882caa013059428883870d1e3f0c0c5414b80e240220a3c14b0022051a81ec653207937166d48dd705663712862c1a300860702861c0ff024517e600b80ab1fa917d62fc854b0be91fd627c809f20ba17a411e87f50e471f4439150c182f603fc7ea50bf8b2e170a85ec22104e542ee2c781c883330cd41978523033142e62b18020a16f03fc0a250b58cf2035a7e7cfcf04e542ce3a387c4a16311a45b441af833e00bc11c81aea15f03fc09450ad811a034a84fc08d01713f860b68fe109cd046e08d909ea15706940f4c5b703d142a60698225011a0962853c285214b0c7404250a3900e1d1619687550e89428617188010e731f9c39c509f8a0e05f20bfc16b02fd427618e83aca137023405b509982e205ac05b47d98fd61f6284bc08d01a142560d382250041424e7de8122a1230b640eb508f802615923eec3bb00ba0f8a388c7110f9e1f72846c335068e0942845c049024942260d285b30ac9421e30586caa10b0414245470d80f21c34841c7eb0d991cce3f08732a10317040ea907f8c161eea397c7e90e5d41f6008907b802e034283cc40107ea2eaa83bcd31055a31323c1c7e70f0541d61e09073807e0f6a3f7c5650cf61874273439b86ee0e6a360c7ef0d821e8c29643cf87720f3a3b0c7e90ec129d616c8a74a0e3067c0d7506b8cf641aa837c3b90ada0fec1e7506d8db21c3a835c61b09cd41a6156856f006606c2833c0ff024902fe29283930d3902ee05d8007017d419623a80f2a0b34164296506382ca0dfc09a818aa0c305941c180cb0319417e1c686790c9a1ab434d503586ee40d282ec3610bd21a1a82dc52f20b30e7c82bc7a90f561d420cbc16d032d415629086790d5e414e1c6869ca0a314640b2813703120ede25b83b58d861c0a096cb530d4a2dda093c127001204b2042c3b7065e0ed2041c085000a020a827c06101051aee02483d68d73000c35d86b8a09b175420a504b811e10ac05c43ed80de0fb2824c52f208f1a44822c7fb0f411bbe3f386ee87db0f0c2da83eca08716041ea50418b0607c42e6503f8ade06ba81ec3910d3140ee2c985c4a0730a6c17b5037809204a281ac357073d40ce07f81488d3f19e434f50318782068c0258020886f161c21b83d4a05f40ac2e1502d983e3074273502ba04e1ef2814c58f00960f623aec79f0eb9409e3f5870ca04b16ac809502381fe1c5602382c302511afe35f8714812b05c404a5021813a027c4df43e787860f9a80bcff7180d1bfe80b86fe9007116c36287048ef7200c3bd501f8ba6181a80ec67903d216cc2db869ea03706940f4501981fe050a7dac5031f691dde3bb90178ffa1e8280ac11f02360082809c3c307d94016802852ea0230f0c2dc83eca00305ac800475b8eb61b663f086d89fff05ac7ff500f8ffa1dda3e5c7e10f954036280843ea0171fac3ac50098b72079a3c4c7fd0f11401e37387a28d8b1b143bd50059f921e8a3c8c7ab0f211b0e361878ca0071e443d5873aa00314247ffc36902fd3ff63ae879f0e253ede2848fb68d3319e434c4ffb8b863fe63ac87eb0f793fde0b6817101a13fd62e985f09fe7156c3034ff19f621fda7f7c0af02fd3fb60d381a906993fae4c7828115653fa620984e69fa70dd47e94fe79fb20e727f2c6c50dca03ca37ac74b0dcf1fc437a46c78d8e1b9a7f1c1b306d609427f0c105032d1cd63f8873490370f141e384e69033206c40c80209fbf120424c4fdd890212da7edc16309fa05d27eccfc90e9524f6065893c9faf095c0d9828c9fab05fc0bd836d02513f4e14982e28f5f13f434247538b160f6a306c70b0c171fa438b40d78c16154c30640d581aa003c06b46c98d921d4a396c6c90e591ade35b87af0a8d3f3e7e7869090071f444014fd184e63f3e40187298fa21ca2392c7fd0e493f3607f80209f9705b40cc4fc98fe21fba7e3c7491f8b1ff437f4fc3900a1c1e3d587068ff71ff43fd4fc1812e095a7dfc33105ed3ef618b836507593eee2a387bb0fd21eba7dcc7fb0ffa1d227dbc16b01663ed61b7817e9f670ddc1aa816304f60e7c04d875102ee3ec636386fa9f5f058c04d81770dc303cc1d1c6f50fe21b821d0c50f0a5d05f60b5817c86430e8c19083a09f5b058c278835502e914ce0b2851306f2062a298c411087912fe29984bf0a613eae183837507413ea62ec834709cd) (ReplayFast.packedGroup 6 0x1fd62cf81d48577167c02980e3048b09ac03c908703a9071e0e087f50a92071c0e282b7047e0d3417381e08383091415d81c0a37f16e40f251bd847e0d328ddc3f50b813fee7fd83cea373017c85651b780be01f28dac02f046241c28d9c05905ae44aa8d8c7830f2546a601b83f1235206c28d7d1950f7946b62a49012a357160c0e251a9a04e1ef485f51a78ebe1afc0d851a5a05e1ea28d1c5ad03c946862c781c6a33f163c0e2519da0d2466e2b7902ea333409c8cbc7bd0b7d465681381b0a327105c23c517185ae45c28a1c56f0b85111e01b83d1036212348a1444188821344223516f8c16034c85d801722dd46462d9901aa31f0e3c17c449f8f7a402c234906e893b127c24e518d8a5a1bac3d1518b81fe40da8c4c5b703c9461e2a985eea30b0e2c1d951838b4e43c23adc573011200c411a80a70eb60f3a20ec41d20dd46061c8834ca2ff1b9c7d6510180b244022e2c5c5224d45f61c9917b8a4a3f2a8bcc501087945de3dd90bea2eb174c3d951738f8615022e2c60b0b8945c62b681d6a2df0b440a4514d8ad6170a596c031229928d62bb83d0945328a451a8135165928a609c8137145145b609c83e2a2d715b43f3516989b214fa8a0c36902f938f61c5819282f714240bd45c79c7a3b948b291408b8b1eec2a0c5c70a8217128b3c523032903e607c802d01121ae2253c4a70ea5459603283e6a2c714940cd5161997e3304273515f883e0f3a8aec57d0b99456e8ab856d006a1ef480583d0a24f015c89351598b3207528abc56d0b8145563dd85bea1c3438485d51539f7e0eba8a6c41f20dd45062268ee2a26f161c1ec512d8b96198433586210ac9441e1c790d58a463f2a860c6b10109420620f80310ada3fec837503f80c201f280ec50302f5393e226844b1c9d3fbe2d981e49fab15b485f4fd38ad216fa7d7c66501093ea6278852c8ffb206c89647f583e607923f8c16b21811fae0b58fd48fd30d7c7d747e78b3242023f1c5990b891f562cc91368fa70d843fa47d1834a40723e7c67d1f511f1e1e0914c8f7301b48a047b7809e449a2d1c2d90b451ed602990ea8f670f0486a45a1877616823d5c05d220d1ea60cf903e82eb058c0ba418782ca061a0c6c16503191e7e2848fee835b067c0d641b1833e06c20bbc16302ed0f4e1dc83d28eab0c0c7e9418f82ca063a0c5c165031506260b2818883b306840ec41d1834207421f1c3bb07c507560d081d483a706840e940fd8eaa03f2384c7550e111bf63aa86fc8dd31d54374473f8f561cfa35ac7ab0d691dd63d587a88e8f1eac3ba46f18f561bc2368c7470da11af63cf86bc8ec71e7c3b147738fa21dca3b5c7d10ed51b963e886e48f371f9c3cd47698fce1da2375c7f10dd51b4e3f886d28edf1fc43b747418ffa1d02045c7fd01151cde3fe87368f3b1f3c3f146d78fd61b5a001c7e90005185e3ea86168f371f4c30b45d18f8e17422a3c7b90a8d1e663db85468f2f1ed42a347958f66151a266c79d09991e4e3cb84cc8e871e6426647418f26133239fc79b09991bae3ca84cc865b1d0c19646d58e820cb2369c73f065903f637580fc81171b4c04546b58daa022a001c6b500051af635e80028ab7156c2f850ed8b620f9285dc05d21d90fa61e183e8a10b068c85d41af8aea06ba1e3c3c7210941361e2904ca0c3147483046bb87821aea829c67920a5454603783e6886f0f0421b50438782410a8a7c06f202541062d690409f6b05ac7da46218cf61882114c1a704511a5e33c86968d3719e434d469d8cf21a720f1c1a503c510561e2841482f305ac0bc417b82d605ea0c0c16b030107260d181c8838f068c0e341c38346070a0e2c1a3038907860d281e087af0f041eb43dd87820f722ecc67d0bb10a8e0d482a289170f1c24541c1834607020cac16d0329066e0b6819a832705b40c947af86c61eba1ecc3c107b10f561e083d4817f19e405f5029878240a28a6c43307b1413e1a0833b05ed096e0fa904e83af16640d0907f03ad095612a833304b5451e266832d228e1e6a8a5c017016945262d89012a19f0f0c86750fb8b0e43ea37dc6fb065a451e3d58742a28b16cc303514181fe45028a1c2a502511c863a38720a2830bcc0a4513f8826110a172c2e5069942060d08261210144f601f90d0a277052400b80d2a27316bc2e98564a09314448245137a12241fe83f85c2a26b001c06941e5834a07922fcc5090bf11e063f88780a26707cc0a551318dea0e62897c06f202144b6835908509cd0f461dc83d0a25706840eb510183421664880512981b601e20f4c06d034a0bcc0f4414b834a052a86cc1a121b11e36266878d0fce1e5a0a5c2e90295449e2cc90eaa24b15b42c985c0a247039c03c51218ad642fa88fcff9217d42ce36890b30b81447685986d0a2371c842a387470f711f960379024893b127427342fd8b560f0c17e45a380a6168c3f251198b4e17323e4c7eb0f91445e01f80808db71fa436d5115846a15cc21190fea2271c5c141511180760202887c58121dd1f7e390862f0e8e1f7a886c5210a7d43be25190ee8e7b1ff439e832ca1d70684875510b8afa43d2884c55b0c11441e16b90eca20b00ec03e47e5a122184c32587e50e41440e1b3825087b70f041ed472f8a96182238bc72f0e2d440616b81d6a1f70f0487d50918342424287fc5cf0bd5)) (q (ReplayFast.packedGroup 6 0x5c40b68be92573098c06c8bc2a54b4ae49528be6a567223c20d8335068e095c272816f09aa05c422283c1004206947fb8d0b254e4ae49598be6a57308c411a8cc49a17342c131825f19d5342e27284dd09aa138460282612059223e20d8335068e095c272816f09aa05c40b68d0b17aa343465b888f047211141e08021034a3344953826b01b2301a20dc335068e095c272816f09aa05c40b6841b1a162f5495b8cb70472223c22283c1004206942ac884d19a2404c0d78cff0e16169402e860b03aa03640658c06911f32dc11c816f02e2223c2118cfb078200842a883d8a56f2f546858335068e095c272816f09aa05c40d19031113e00842228cfb0786108c67f88e507e20fcc6838209173d4ad666b825f181d4ace5e98bc317a2097c11992a6913f05bc0b8889e8837106c0b78171113208cc11a8bd103460084957c55d0aae1822956d08700f1227e0e281a30a9e008244cc335068e095c0b781711136227c010489786f20e72447c16f02e2225c44c8020909f05b444c884f0196303c2118bc28a87150c2df441b82de05c45f3841b0042068c6628231111d306e332869a911f0cd41a382571135106e19a834704ae4ab46738be70bf605c40b683c1078635046ad80310b4a017420d8cc5046215ec838888f0e15106e67383c31ab601742d283c11a8200c42a7817102da071420d8d7f04122ec407383f300f21b2c447c60b21d6306a20dcce70786356c02e85a507823504018816102d60fc42b692af0eba1d8c1e883cf165a0f8c279841b09021454375877908be097c41c80a3111d4abe0b8816d0e3e449c60dc0cf18354ab60b78171034a00841e083c30a9e4ab45f38d411ab600c49578cc5038a07bc0f88bb11afe039c1ff92b180aa165c8f552af84624aae9578d7f078235042bd823100620f0c6ad887103fa2ec41f992aaa55f0f0c6ad83c11a820fc444a52ada55208cc44f52ab80aa481a954c54f07860f049548235113d4aa60b7816b17b62f7c5e88573038a07b40f781f117ae2e145f1802b07fe165c2e087bd20160f442468155024a2f12953c16f02e2223c4458020a54b08cc5e852a3826e0622950c5b900e207927ddc0a302ed1dce23384ed014605dc3b98fbaa53f0dd4170839d253b1ce43a6529b8cfa1754273525589e2489a82ec2c320b93eee27692548bcf179c2f08fbaa52708840649292a53313c47c8529788b64a56362878ea52709f47e7c3850c0a3f3a948c38f0282064a947c4f11f224a36803852ca51712fc07992898dd21eb2943c0af03014a1637f852c9f230d7c04d81769f0311f42204e059f0238141f98f90a5070fbc1fe8dea9f773eec2e0528186a609ec940505d8b1a0722802c4ed200a4172940c221047949fe2408740a4fb13cc3a1527b8c0a09ca7dccfb90d1d3f463028fd10d2549e62db81e2a4ef1ac41d8418f8a3e0e1c322818ea4eb0fb480882f6a4a7494c3f95273870e147c34852718b120712396c2730e5a117a91cc107247149be13c83b2a4db0e241d650a3a1461a3a935c10124d31874245526786ca0ec20c7c13d0d263f0c0c7510d8d5e4432932d25f04e5498e18c83b0838716240e152618ca61a6a92fc7070e5549761b4922ea4b70da41d8525989f2417292bc107092d49562058426a4a71e0c24c47998d7a1e62928c37b0d1d493e2338528a49b0d743168684a4971e4425b524985360b22923c3c9087d49162c383da8e7f1cfc3fb524383b60bd2920c7390e0548fe2d981e28f0f140c0be46fd8dfa1e1a91ec36309fa176c343523b83660b1a91cc623059148de205845ea46b041c16552338eea14a2918c38906260eb2917c38906260ec2916c5b507c948ae2ed8256a45318143485227821e05d2912c6910ef6117a911c38d0d5e0eca910c12102f9487e25d8b64a43b140c8a0521b8c8a1a3a3bec4bb16291cb6396877c8ddb1bb40ab47738ee61be290cc03d01011e463c88804a42f105427346ed8dce1bb290ac2512427089c2f75137809244da908c3130109483e2818ffea0cb140c0bf4ebb813e031413e818d20ca377637287049b673aec6ee805d00b636ca6eecebb1bba01646db4ebb80a2014c02a8ebaa41b15ec8da520b8b0600f40e24fcd80ce3f32904c5a503a9481e8da80e70e191c562528714a0f7019c83d814ca40b15bc01486cd0d96409c30587a9036245641ac82212401480e01480e70e1a479a900c59900a64564895829306fa1b5613987290da9450e2cc9142a3ff01e436787c3217d29e61cb808514f147f6290869aa3f701ac8a44a35892628d28fcc6cf0f8646ea8fbc0691fdd47d62cc85c2a213155488451f3874e0d328ecc58f23b1111e2bd8446a3e31e2c25951ef808a0f5a8f6c02b23d701e436787c322ad47a62b790bea3cf15bc8da51e580f245ce3679172a3c7165c1fc802923c315bc8ea42298bae08a28efc4e723bb040424551db8ade164c81791b4a16742cc894c025009e44a20a5c1ed0295476602583daa3af00942c980e923ab42cc03c51d38ada472a8e8c4a30d75473e2c787c6a39b16043e344a78092129a3e3c0450f8d472e1e883cf09e612043a1c4270ee61d0a8d1c1f1234543662cf90d8a393167c3da51c3855e470a8e3c57b079d47162d583e8848b167c01280db0489470e2bc81b0a2bf15ec8af45d9882217628e0c29b05f1) (ReplayFast.packedGroup 6 0x43f253fc587183527ae4f58c83172616f40848b07004a039c6bf8a7f150242ce80882169aff165c02a8d6900f21b3c3e185c122ae159c2b58cbd1992315621884a107a92c1e6418b071afe2f267fb8ce6960f452469a49eb99062e4c6cd89eb216643f45e8856f00522f2436787c323d617024f5cc8317262c1c4f584e509aa05c40b78b07206210fc084858903462e4c6418d9b0786008462a85d30be606d44a84c5599062e4c62a8b06a22b2ec46304b0799062e4c88a8c7a94ff16f427284dd09aa13848b0920323b6014c02780511abe336c6098c6523ee4644174821c93d7366c272816f09aa05c4818843f13d634dc69d844d1fee303a4f5c02513d64ac46a949eb834605bc0b58171083e42044728a7f13d6165c01081b9008e2c1c0878c3a98ab44541e1816f02e2068c8188021008e478c6a28c3720761ef4805814f176231528f1c3c323da1ef480591e3165a053c5d88c68a3db455c8f5c5912025478e0b78171034640c40108047187e2cb461b4c5582de05c462a8c6920622cb46305115a406013c0288bb11fee2fea5e4c07900a22f2287ed0b3078605bc0b881a30042011c85ccbc5029e2f265d88bc8a16705bc0b88bdf1afe165c02a903123da2f6a6cdc0ed01ce2f826c8c0e7179935fe5e88bdf1ad301548f14d5b804a455c3e186cf1a8301e402a8c929a6b3fdc6418ce712ca34be8088d0a99cf03840738bc2998b2ea45da844b1759312e34d8606983710c487a4bf197e216cc2d78cf297e3366c2db8cea97db01541f14be782de05ac0238124976305bc0b68144971b15b42b78cfb009632da55ac5950b8515860b781710ac242e2553c587154310c41ec4a95887e17ca4dec16f02e243f24adc64d18361882455cc0708ae3432447c457180d1d6e67f8d03089a301a084c1091905106e075841f12b504260848ca087a7022406e80a682130cd41a3825708360f4c0848b930eb600fc64684d509ca00fc2228235111d226664983f11935213e4ad80eb192d1d6e0118b85007e00f401d8bdb254a2f443ad8be30cd62f145e88bdb066a13541a184e117da0b34254884e8eb715cc3d490270f7a45245ef859d87e242fa084cbcd07a6106c0118335068e095c073859d113204240cf8ff71831067e02a856907f247fa084c0550776039c11a8023011222ac3ad8d3d009601246618c43033e06bc385870f00061b6408480a48eb7039c1f9875a915715a41fc8597216522660119149046a355c44c87191156012461d8ff71826449c66d814f02aa16cc80d8c6511630ba468f48ab89ca1354222888f1a6d22662b484e502de137426a84e102e2402c81381af22c240c469b842307fe0f3a447c423156d1c5e8b991288b3b1c5c2ba91b50e261b3c20d802302e205b4812859d240e44a402a80d981b2304a2cec3350cd608d41a38257111e0fcc2ce8d490092312c33a81551a5d167633f8675066a06ac1a182c70b3a19bc69a488f866a08d41a38257067a19bc33a8d69075e347c1cb8aae8e2f08d420d8335068e095c0b781710e2e223c44c9031008e06e4103866b09aa1394222816b09c212a44558a9f137a2ad43168117189522ae2118d1b1a9230dc1588aa4913301d4449c6750425223e11a8335068e095c52a4717846a0cd41a3825714aa07c47fb889301ce08d420d80231806223c04487170d9a1b5c8c980a68e2f013c011871700f1224e82088928eb7108c3ad48938cea32e2447c335068e095c27284d508863b94210895a909f124c1598aa09073409c39847cf85d243321f5c16f02da05540a78cb918aa0ba40a143d387a60fac63d471782aa054c6168c5500921f9465e83f3197d0fae1f583d3194a4a940d7870f0e661f34308c17102da03645ff43eb8e2e0cd41a3825708360f4c65292a509aa137427284e10f9e008c5e88b850aea41c4385860b10720fac5e9860380a643621f5c5cf17a215d40119071204e1ef4385819f0016003419a8343109e2f8c2d681fb20362f5c3018bdb07720fac35b86110aca15fc5f682c70b3b0abc55243eb8b3616745f883eb17bd180e5eb8bd1033e002c0068335068601242c08bc5058a1594156861111262a4c35b859b0c062fc432b8aa6909f164c2e083f920222f7a41cc335068e095c0b8816d2572292a38bcbcd09aa139420d803f088a0cd41a3825707a63294952817102da1c5c0d7870f0f961ccc88a87cd019e303a3e6c26301ba0a0a38bc03f02e205b465e8423152a098c0678c0287a7329426a84e502e205bc81884450836011c01e8335068e095c1e98839046a29521e9c047007a05c40b79031004606e4427823507a62e9461b80e70f9a335c130859f00a60a0c38b81d48f9b05c40b7903103da055468d43d3846a05ac2118573222a2a544de8a9f0f9a09843ae83cf07a6045c6188b8d03e20ffc621484f808e00f441ccb85178a05c40b680d91786115c5ef814f22a22f2220dc335068e095c0b781710836213c0d181ab2062227c95b8021113220e411a92a917d22f4c13088b090730f0c26a84e5088a05ac5f38d911a82356c4478ce704c222ac0518838911f167401881ef03e22ec46bf80e707e601548f5484f88360cd41a38257111e4acc952816f02e24a9c95d884f1b2233141308ce7034a4aac010484fa54e05c40b680d902de05c468581a500420f0442752bba54e))) (q (q (ReplayFast.packedGroup 6 0x9445588b2d0ebe1afc8f38c03089a32fa549cc83113e222c05281a5152a2f341a3816f066a05c41e18021007a09445498ab1165a1d7c35f91e718f52ac601e8bb5149d2a4e1fd8bb514a9227e084888b09ca135405281a5152a10fc095881323ee320c5e6834702de0cd40b88d3d083e227c1e18021007a09446618231109d227e60c844d1aad204e2e9857d0bdd04ae052888b034a2a54641816f02d62e6c44f81f903de2a4c4098bd117c62fa45ed8bd7006e15bc1fd91250f7a402c81383d1036241a424682a5178a00ec09548139906029444581a5152a2e6c44f81ef152640444098d7f1151204e2728c83014a222c26a81a5152a10fc5cd889f066a0d1c0f78251152640444094a9397c234ec6b98d6d1dca48342c9856d2331227e64b80a5111606940b78171113e00f401083c31751227e64180a511162e6c44f81a5152a0d1c19a8251237e139426a843f10272a4c409841f15620fbc1fd8d569027204c69b489f8456227c6c88d62913f00f444f4d919b2240444544d9187be2a4c6bfc2310896331a6b1cbe104623b925dacd6317b52ea664b8c93089632925cdc88b0b5a02940fe915d021126360888c2892b332c41cb8c8691173fdc44548a989ca137426a84e117be08c48b0488b91522e6c64b80a5190604244c6888b1a16460c4ac802f04622e248f3870f0e261b643ae8ba9165a4ad25d4c587007e0f6420b83d3182600fc4b34b899832097c6714959996a097c601488b990626341a388a9066a2e6c12889590ab2222c1189013197d256664b8c83131a03ac45480a502de05c45c4895900412a560b78171078200fc010498d9152325c0528c8317be2f4c5e180e504be25644b3c9bd2025256627284d5007e10fc4b3846512c922a664b8ff717520d1c7fb84e5152a0cd45cd8251192e029464184d512b222a421f8bb5083e26341188ab0915325640b78171007e26f4010855f11521824685498d889a300a4acc16f02e20fbc5da803f137a00842af86091a16222c1188e4e925f263449780a312b12a5619a83471736094408484e509aa0f042a7855d1529358e1188cbc976b11346074ba9889a2f0a5cdcc9702e205bc81884e509aa10fc0d180a5007a00845c48bcd02e205bc0d1803d004240c4646841f07de23925c4c3c3192521c60b7817110de21c40104a9395262f7a5c2c57d1fe92a4e2258be894b3351460791f719ad204e2258d448b5335cc1fe8d44814b02942d48c9a8e6305bc0b58047057a048a2d4c731190604241a383350afa2e1412885a9176a204c52c8ba908ae3fdc5c44813976a16b45cd82610cea19bc54945a9866a0d1c5c282510e62320c7fb85a9102641046858a5c9a6b33ac66d8ce788ae301252cc1a302de05c41e18021036a17322d4c73119063fdc19a8347170a094408490411a160cf40b8816f206215f41a18675102617342d585a9137a19bc17b81bd075e339c52d8a5706062962673cd1f07e6346a409c335068e2e14128873119063fdc8208d0b19ce068c0b78171036a204c0104d2f8afa461c2e64bc9804a00ac5ed4b8599062e146c88bc8997332341f98c9297931cc46418cb91fee2f2265ccc8318cb25b44c58c1b84f6257a5e4c33d066a25b468585ad03ca07ec1d64bad9ac6365c22b8c20974b2f5c68f8d1b197201542bd9206970b1cc45da8ff71712115c8128ba8958b41b40534a9397420cd419e8bbf075e0e5c56b49eb861e0b22464c029004a2f42458c04720b91cc60528c9b0cc204242e984dd067a1cc4337869a8e63169c30345f785b20e5c46440a582120d1c0b7833502e222c405285f70e6240c41288a7e8e63452439883ff07f2306a398cba907e22e922fbc109014a174c4588c83068e05bc19a8171111a161c81882510e622e145cb8bad046200bc8f383f50e1e2ea436c91fb17120f4c20b85f68e6322c4052840107f245246a940a5916205bc0b880a50e6240c4446c88d07fe100469d488d975a0fec5d24731814a22c4641817102da1cc45c28bb5172e08c48f3870f0e661f340678b888e6310041fc8d9b17c235cc7728d530462479c3878733050609848088cde821b053c61f40a59162320c0848347066a27ac1288bc907fe0fe40528bdb086244dc85c40a5960e32947fb80a5197a043460740a59fee0cd41a18587154e10c402483d509420b340528c2d17ea043611891e710721f32052cff70b7a05ac05282311806098c08680a3021e2b12086d0b31359029607380250e621b5c81391e7180602240278263014a22244468a93021a1ae2398c0e70e6234bc1414b0789ca137426a84e122c22c1c6af4bc993d6320c5c28bb5172e2c1e2c9856f2332479a4f5c8b102de05c481889eb174a0fc41f38ba893d705c40b790310346320c1ff83f91a6e0f0c0108ff7008e30dc6a2816b181e098c53189c90372043c56448b1990605bc0b88b9313d640c4583802501ce2f2463288b100aa01e436787c31a69356e8928457181d34d66529125191931965e48d3517252f9e0278051229e2fea458c0e7004a05c40b7903102da357c69b91250ada1ef43e1900b0d9e0f4403c848d00a601445f38cdb18ca30ec0a1815511612f264f58bc91726320c583810902e205bc8188c1b0ba6039c8a48d5b0b22182260dd1491a6d2f265c98c8313d62c1c073802500aa4792583cc831792) (ReplayFast.packedGroup 6 0x72c5f88ca11a7635cc6bd85d30f6644846bb48c983962fc4002801519422a9c6a28d4d0ba6181c326908888ab165c1fc8ca102c22f0c62d86cd0d96402c3b083e308a611542268be1154e2f248e98bda915702940028ca111562f240128bc3089a2a9c5f048ab80ea029403983f9009a04240b680790d96182c45588c9180922ae1fc80a5009a042403c86cb0c161b34805807500e600140b688ab19a2232685d82d1028d22ae1fc844d1942449c69a8cdf0ba62a9c2f78cd7082e22662b683ce903b02940268005021232846838be31832009440e80790d96182c44c8c6d00da338c3dac5a50f69226660c80a5000601d409780731942115c5e98d82848b000c052804d02123284464889900f21b3481382451aae33fc45487a9197d0916052824500ea085c0ef8109115629fc6b487cc94ff43c465048ab814a01d410b81df00da042402688c91942000c44c80790d961d8436690270026341c6618be3183231b4906920708ae168469e85791b06362c8ba8d86913342340528005113222ac1fc881d903a0fdc6b648ab9aae2f7c20083ff1aa634dc53f8b06903b0fe41f98aa71a791cc64558cfe848b04244a840038212029403a80710006085c4a8410d84d6301a001c0a500d601c4037804d00ea328440e821b0006106c605810d1a1a33ec6688c071a0e2f541ff8244821b04343988c1d183230148b58c0e8e63316c36586cf0c161f0c15d87b72392360a15dcce319d6449466b410d9942302c5c483ff18c21cc40a78c36800701d40528071103a086c037800502120aec001807519422e24200888d18d24914251810c971331b4398814f1885000e035806f00e201346888be318da30646718b8900053446038806b1a22342c4b24d11802632842e98589002a16c42b2806b00de01c40268d11180a2fec5e18599004a01e436586cf0c161f0c3f085c1184630862b58619184134460388c5b0d96182c8938c7e98b744a45e642bb814a01ac038806f002632846688c071a0e2f5462d8d030b32009420082bb2252343436686cb0d9e174c2d8900b0c161f0c59687e119f634543d9914d1a212076052806b0212348c6838d2b17d22072695cbd5014a01ac603807119a201346508d2b048a2fa46864d2b87fe302c67d4d23814a01ac038810917d2342c4a34c0b886240a25f4c41b19412ed60218bb497af012c5294839809220e25e8cbd11a552f4e2d990f097a3115c6054bb58b12093c0e24ba990e2221422b8d72973710d484c4ab1824a0b32409c16f02e2204a550c16f02e215742af8020952716bc3044a53849249c24bac6750591000e01291290112000c365470d8b06080c2e646db92aa028c4ba4545807201fa0e8c16f02e206940388020827715ec01b870d20e1000e0d086db0c1607540e880cd0a8a04ec0014a51880216648f04a4f8a3e06324dec06b1fed26ee6818d7321b2337a497c4fd06c61a1a44ccd0707f233fa44ac88510e1222e200856f23ad2216227887f889a357a438c4e509ba13542708c15205a112c609483982de05ac871481d82da24d427284dd09aa13844a380cb180e30548168d0b089601c46094819a3ce20e4141456184c2444c86c441b8b6243c2095c73d0f4104260528c83179a03740738bff00be2e4a052c109014a04ac20f841b066a0d1c40c8251036a26f40db81a30ac220742f68565078608242f988f490330424052812b083e106c641816f067a05c443881a30b1200f410481c900420f0c40c8fbd0be6236c140889490330f0c20f816f02e217cc40c487182120294095841f191a320c40e8bcd082e00c463d8231241a1c3c36c83d30c21213e1d68c64903b11e409548138a9e154401047cd998e115c601441f8b0e00fc550441b883e320c1a383350836068c128886f176a1f341188ff7034a2f4c5e1825f10e51f362ac81a32026204c43e441b866a0d1c052881d007a094420f841b1906213c5e68c8d0462479c3878733149e22648a48ff7194a1f345ff484f807a31ea40ec17102de2214010481387e232fa2f9c8991919107e64d841b814a04241a383350afa17342a989bd007a09442f8412b814a042427284d51116069454a843f0256106c20f88131ad9107e052888b034a2a5420d8d3b02de05c420f85f3007a00841e18d5307e221fa2f9c41b1906222c095841f014a069454a8d3b0212174c27284d5087e0d1c19a84e104a2358c4388a510076293c1e585f314a61614254441f814a222c0d28a9508362f84084812b0ba6139426a843f19060d1c0b7833502e207e40f782511ac6107c010854f0be5107e7728d23066a05ac1a1803b187e0b1442782ad137602744aa441b89ca1354052888b034a2a5421f8c83068e05bc19a816b068605c45e680eb103a07f40fc81ef04a2107c1e1802100760b14497841b07f62ed461b892b021e255220dcd3d198608c420d441f952634f46618d57083e00c4118857b20e20fbc7fe83ce9527139426e84d509c229645498b2d21021d7c2cb86bf23ce4582549cd37197a165c44fd19b23cd2076052888b034a2a5444f8a93103a29661fa83fb1a6d2076549888b025617ec05281a5152a072c40e8d37089a296240ec17102de222c0d28ab10042320c5e680eb09ca13540528a95087e107c40e4ab19526320c44f888b014a069454a812b23ee2f341a38335007a)) (q (ReplayFast.packedGroup 6 0xfae1e78ffd20e1058605e810d8cea093c10940238046320a058cff7111d008e00280a50082000c08680230b5a02c445581e503f605845e88155000a02940208c4708ae2fd20b0cc3b02aa347a058c003000a0294650857d0161008e011810d000a029465080030afa02c40028cdb19d63fdc67340238396043400280a51942000c2be807502c2091401180b18ba602c2011c023000a3fdc43882bb80a6072c07080790d96182c86c887f1375091600280a5008609120b0c005014a010c022807502c2091621a88931a5d05860b083f307fa354a0b0cd3707ee34ea058c5ef016217c2086c10d000504ee08a811112590436002902481b3224c8ae400380ea328400180d921f6326c1ff888d119200140208c37029e445206ccc9b000601d4650816b02e203641e18245021a008c0158029004e074438b8161017a11543d9410d81b22fa400180d9021a0f0c09d81d1008a010402187ce8277000c122810d027632840b78171057640c422a8ee51ae6340c66f856f07d50aee66b8ff700a633ec60780e1057601e222ac5870f8d0aee67d8d0b057504ee6508717000a4262086c24501b2000c650813b021a0014026806b1736340c22a8cde821b03645f4810c88ab305407092ad0f6d043609d856d07920914001807508aa33446818d0d1192010c10b8ff7021a2972464cb9b194111567fb8d0b08aa013c15d861981c201e215dc6cb0d9e182c3e1915905751156602845507d7014c3f3413b81b20f0c001807103a2010409d8c8301c20fac7fb8bf487d722141e181d1008601c42b680e108aa18642c987bd22b6409c1f5488580e2452209dc00301b20f0c0e88043008201c41228ca1110a30b461f84351fee2fd4027813b045617d2442c0d9000615b444286cd2016409c1e8807107860744021856d07d522162dc807100f23fdc5f34619a24a115627284dd09aa13847fb902c848b03640018455048a00144428ff70c310fae4de83ea8f9f05b465e8c370ade35142c985c10f7a409c834814f1a361f3c6304619800a0114464804300820f0c650893d197a30dc607856f009e01e436686cf204e1f0c0d885c1056616542c98d491a9a18646a2493d800a23240218041078632840b58a5120de105c05d822b14fe1b3436790270f861ea48929157185a165451a893c94ff01e40278bfe94a305b43af900b0da21ef403c9157009e01442ca8bfb18460bcc86649bd822a06c249eccc7199a332430cc5d30c32161484448c982da03b40719097180d22161228005110a03b40719016910b09140028455110a01e402980511762315a442c003048a010c02080450016115406c86cf0f862214464805314a1232636787c30d9a402c1e18ca119ae0aec61885d30b6228d48ab8cef0b2a161467986190ac9221665e8cb50b8b15b48fa424588aa03641e18003194205bc0b881d1110a105c21d893d0b8a232403c86cd0d96402c3058b0720de32f466b81a30f6e00840358244919305bc0b8804d00a600840d18cb48b8b000c22a8885127a03641e181d11192171249ecca102d605c407680b514fe3ff458348c9994210ec20b86cd0d9e402c3e1906f2286335a442d0990005171603c805318fd115606c83c3000601d4650816b02e2008c0158029004e11540e88161087602f41278cb50b8a26f41224161997a30dc2c48bb5049e072415e821a81b3000c65088c901b2008c0158029004e05841eec43b191905860b58171017a093c65e8c2d0b0e128c1ee40d9994205ac0b880d902c202dc5cd80b5110a08ac127875f127a3b92442c41711321c5a0b0c0d901da05843668d4082c303b404b8ca109ca05ac26e84d509c205c48059027110a32348378417017a08ac12787a902c24582442c0ed194213940b584dd09aa13840b8858708760f7405e84a10456093c3d49161199201542cb856b23f201e206ccca1000a011402080431712221420b80d92016226469b8717197a03b46b44b8980860104002822b01b2409c3d48c7a81b303640b7816d0d9a01e40708ff7028a2fd40a78bfa81b305c40b68055009e0362442c16b017505860b080550b2e01e436586cf0ec21f0c44283e2919332840b5817119fe0154464845500f21b34367900b204e1f0c53f8b07017a2e3485f4b07882e10d421d8d0320de33ea53fcca10456093c3d48cb688ab05ac0b8845491930154650816b02e21154650816b02e2232405b8b9b016a105c21d8d030456093c67d906f196e1d7c49ec6bf0f5123262cb809702c205ac0228043171a33ec65b88c9017608ac3d4870b0e261d843ae83e3079e102c28a846923a523260228cfb0b2e328421a8d03093e455a455c0051fed221628a85970ada46ec1e7840b23951ece1278ee48e2f10d421d8d3a848b05ac0b88c0f048a300a22ac023005600a467d8cb7048b10ec12780bc8007000c0b680d48007000c12284551aae304c67f8bdf19421ecc89486cb0c16449c66d8bd30e2d207649e89648f6710043d98d528e2f2f7c6098ca1110a354c38b87b387fe302c69b4455994209142c48003014a01340028109103a0fe44558455004a01e436586cf0ec21f0c46487b310e230745538d5a8f6701340368bfb0b42308c2cb8ca10b1200542fd85d30f66422461091ba919302940368ca1089a115c3d98bd318e51ece0268ca10b12004c2d08fd51192) (ReplayFast.packedGroup 6 0x15924fac6230c721a143d784f513e930de32f8bc498630a740104c2da0c20e0c9324c238a12060232cc6230599195e32c86569843046401046c78d8e1d4260ec17d183a05fa60cc3771831307602080b8983705fc0be8041213d30661ba8ace982b03a470c4c13853e0d32607c0c503192e5e5cb82cc980f0d347f682270ac9301606a8e41180703240638a1897f7065c7e58bf580ce034a5f8cfc707310ade1b582b723792fa62928393032e3f2c5f3c06722752f8e00b814897c311ec7994bdf816627f25edc0c70a3a06325eac281157d2f463088a93017d2f260de8254978b14941c9869e97870c6c5474bbf84fe40d232bc6570ac921d628388748bb3089c2ec4bb986ea3f9a5dac6c907392ec628c818c975b0a347804ba981823f2a5d2c0c5026a061a5d0c38f0699229e1b688a6973f04f428c818a973713f47c84b9786820962312c6250f61195632786550ac92e3613987250e912e2614d918e970b0db40be4b0787063aea0e3c1ed038d2ad62cc90da8ee70d7c3b94a7f8af646a252cc597237529461fd90808bf3001c2fc48738c7221ca51ac50d1fb927ae2b58ab4821315e408449bd84fe306a4ddc51b2525259e28c92a292cb0d6c913496386d648ea4adc02f22bd256602290dc92a7015c87540fd82ce03f235ac1690d69022e0b4808a89f70d7c27d481d870220722d4c3630b5124f601b91c69193017490448ab80de2ec2454c4f5249900d601a8a34914f141c91041c183fe07022d0c05b0b4122961c590d48f3f05ac3cf424f8b12093a44ac04b233d224e104920a911f012c842488d871a414c89c869a90ff06042538f8089f713ec7dd487582fa05fc046901490e70a6c09089ea90e30d8c27e86e71f9205d491c87ae909f13d4088836302e9207628b921a8f9f14841c8869a8f9b0d4c140839889ab13ec26a47b78d4e1444296475b89a60602399c65305f11a362868fa8876f0edc0c542dd8ff61a4434684c705ba1cf2398c519026e062a38bc52d208a1a3a308c52507261a6a2f9c40b09e613322e9c341066206cc12945a989fa05da272c0692155135604e817688ab194487c444795ba2d1413f898e87d70e4c8b1432b86560dd41cc83dd85a609b21a3c03d0402294a127c043049e072219ac51509024a5c25a42bb80a64562141d00b204e111a122c06303fa445a108c0370af60f420b0c061206504362d8860682130acc0d840f98b0e3152058c1ff0591029616b81d6804715ec01b80b0800704340018065048a259a001c0031726008c0528c93192e113430840a5804609141a38ca1066a0d0c0b6806300be029407c8cdb1aa6304c893825f01ca1c6c40e873314b20a0c2c390d320ea43ec11588a9094607140e48205059103e602f8bff068e008c052806300c201341228ca102d605c40b680f9103a042407290fb016a02dc1088d3b0456105c772856d02c103e61dd8ca107e20fd469d8cdf18d2161c83a90fb0342449c2518be10e3203e461f40a580be1d6a011c2450046328420f8b9b057602941f583dd19050fae02f8bfe87bb018c2f98c7f04be25921a3c023193509160028039014908460b58171049e02d20b0c03707d502c651a82b3234d008e650857d00060cd419e8343004616b482085cd0cd607f40fd866f058e2e7c5dc8b97177e2e841d782af072e2c12011cca109ba0cf401185d30b4e19843378c4a8047328400180b10046043402f8d0b02c208440848347066a254c4a3820904a108460848335067a08ac1228211109d09162be915d03a3154c2f841619942008c002810d1736017c2d484e509ba13542708d731abe1134816410d80062e4a05ec0370af641c2011c003194202940118039048a3312011cca1014a15f40018aa10cde17bc21a802281632e7c67f8d0d016233fc686805f111d008e7fb87311fee0cf4052816f066a05c46628d0b00720ecc011821112b222944538020804705bc0b8887310ea0082001cca1017a058400180230b5a320c2be8335067a41042e681fb0cde0ebc0868109211a3192086d0fb1971008e65080030afa01d401185a708aa2e142e6810d0149008e6508023017a05840e883dd0b5305b406a889510e2115c6a943dd9942008c05e8161154e32e215dcb9b021107466af83f307ee35145538d7282c3000c64183c3004607440b080a500d6328415d8d0b02120cd419e866f0cea0ebc4ac896282c3000c8e28ca100060aec05e8ca121f605842d48c9707fa113c607416199420f0c01181d1000616ac2be807502d605c421a81610b9902f664180231942000c05e83c303a2471420d8d0b15b902f605e8c92857716ac87840bd80060aec0128027017a2f248878bc4817b328415d8029005602f487d8cbc817b328401182bb005605ac0b8824f07ba02f215dc02319421c5c5cd87b70e2e0f7c64182bb175205b40349096857705b406a83df10e2225415d8cde8f6f32848c180028f670054847471780aa042403c86cb0c1602946418003194211543d9871707be04240b6881d10e11ece6508003014a115402a810900f21b2c3058c83004615f455387b30f6e16b402a807920821f34366902707be17340fd8ba5238619ac5d647b787be34d468592088f67015408480790d96182c052871780d2329486c8c7e88ab004c00a857d0ba6169c2b2860709ba0cf41a184e112b5)))) (q (q (q (ReplayFast.packedGroup 6 0xb1c16481ab020e361c1b18fdb0df21c8c55f809b044208ea7a5c6ad0d050a66575836519be362c110809b06be0a746c3816317361bcc37c8723047606ac59e82c706fa0a6269ac38d1a693d1e7ec839e9d770a2c359812d1e01393e7ec87ae9be30e14064927a9b830e2c7e54cdf93fa362c31184fd17361bdc31c878316de337c7ef8b729b370df41c28b3e9b2f3ec44024d9197361bcc7e28bb116e5362e14e8abe9b0f09f455f43dd8e021c14369872907b90e8e04d83a29b070e0c1c28a468df7058c37d4d7f88d235ca6bdc31b12c535de37a839c876f120428c83b69ae703240794d6389ee358a6b6c51b24491efe3e587be9ad313dc1aa8d63822205d26afcfc705b9356e006801f0249354e1c583b099bf27f40888b6e8b0b0d8c26a429d853a16145a94bdf86c63f6a53dc623058d161618c8a7b07120cec19c836b1aa6356c54781b31fc6258c1298585010a1a843328cdf043a018c80d855317be17ba6adcd5314f60ce454781b312c63ebc10a4d578d4202126a9c285151d353632281391b81352677982d91e2135161f88dfc98e70a6c17a4a7b853a351453d831b18e527d61b189f49a8b0c646394d41832e019c7e5407b80f6151401d81789a7b42b40c94cdf83660dac1b18cdf12c60b1431181070f5e3fc47ed4cdf89fa0d8c1a085d31fc6176c66f4d3b86820942639c29d18e60dac1d68b528eb700e403e42b786d60adc12382bd0eb534de00380ce9a6b1ab41d843a38b520e8c0774ceb8a320e1c40e813d19d51bb61b186ed1fb531ce6398a8e9a570ae41a64d1f8e6e1bca66bd0f1215131ce14e828516a5316e14d865305ed315e0308148975b0e341d84b6380da3fba5afc00902912b6e1428084938f00ec16549a78282490a14ec39505391a0e3298610853b0a7418d868290ff0f2424b46838d061a9463486890d662eb214ec3570d061a94634837b073e1d2c7e486890d660a741b58bad036621fc14d8963058a188c0908c5690ff1a0c3528c690d121acc5d68c3f03660d5c3528c6906f60e7c3a487fb04560a947a3887f00ee33cc56d487f9ea237c410781f51ee63d2c2b78599233206b2341c29d02d60dac4e381b3134e0a6c1868963058a041c08e811902421a0c09686790722194c48f834d18e60bda341cc6906ae1a0c3f987f90dde1b245df839f15da2b6c1b980770ca6335c0ac46838c461a1434184e909f213d42ed8b63016621fa4d3cc3f138e2d7c096831b134d2d7e4e3831b183231a41ab83990e9a1bbc3a58fc9138e316c03b8b5e98b706cc62d82cb020e057a688c12f0335343609a82e299a30e7c630c74918ab1fec6794c4b8a3e418a210c4f908421a1a14ecc690539277e1ba830707390a7614e8689025a1acc7808c4b051a0c344ef4c4b853a0dec344812d1a461d2c3598f01051a0c6c1ab8f111896347a4facfdb0f5e1966083865893bf0a6c1bd836b06ae0e7c3a58fc910e227d4668429d853a0c6c4e3cb5f08fa020c03b846d1b9d0a7614e812d0d42269c14d83910ca640f434d82f709ba16cc62a49a7987e2fa465f47118e2218ba14ec9a705391f4629283930fa1269e18d828d0ce63c0214ec36b18c20a7450c8d0d0366269c14d865307220b1417c82f701fe01b40a249a79432348c3a4874b1f8a0d5c62589c713be2e944d34d0d936a0d546864c6193fe2bb41ab8c4b0e9640d214ecd11036605b41b586790a4a0e4c0cb8fed053a318414d8653069a303c4b182c5178a0bdc11386390c6616cc2b2800d0249318660c8c611a450a7614e80ff058931862928393032e04bc6304d2386420e7c1aa8d1e98c31d2c6308d1f06aa312a68fc30713bd31863a686ef18c2346e083815a9a2b0a741634d1196ee26d429283931f96344414d8653178a47dc17b4d1186aa3064686c39f18961d2a685c0bf22f617ec06082729a070d5c3424a619a0627f231bc325073106ee31b81bb0595283e5078a609a0f06e41624d0386aa2cf45b483752262135267fc33b04b133ee1aa84d499e7146c9144807976a201a677c7491f8a2f6a675cfc30315339e37382810e960e7a671c1a91861337e04b868719b73fc42d44cd7825e0be2625cfc90dce0dac27e88711fb616a43d786870682041c04b8623189533464b189b4999b19f4113834c981f0dac0df8637058d0b7628f8c0e84df0b7413740f587321b1c07a4cc980be01fa611c0b31845312e2ed8c4a98c330646348357073e1d2c7e4835713ea3182663c393018245ea662cfe50e092a2623683e108b5283e5078bb11511179627e868685330a4439e429787060632136cfc90d0d08f608e9286811703241be822104fa0d840b184fd01361fa45cd86f30df21c9439e86e50e4609b41398297053203bc11e823b0b3e073430084490bca00a40458798976303141c18bb09987026c5cd92810e461be265fc0d51806390a65ecfcb011a2fea65bc06d03c932d61a68fcb01222fea652c119023a0082650cfc7030d28661bb8379143131ce0ed909498db104c5fd47d18fa201a48bd4c6984fe2baa397c5490e5d318616581b3151d316e311863918af1a1427a8b6e8e9f30645ea85fb157e2bac11080c904e61ca43a78c3f0f9931561b5867905360e441a682270c11312e7eb82ca86670d0419982c6988f065c7f08148988704e47534c3f860e2cf261dc91f1236) (ReplayFast.packedGroup 6 0x1d541aa864d0df6022c0e7821f05522b1c4ea8b0f04fe1352154caeb05521a842f242a984fe0ddc1aa82a9073d17963418a60843f3f5c3aa83550c9a022c6688c19043e1a842f28acf06060aa47f145e5843e1d54668835518321a8413f8d23073d0aa63a58fc90dce1d240b185a91fb61ebc15485e4843f2bac37d875519a2073c13f8c1906aa2cf44ff87490e961c9439b86e71fca087c5b74cd18eaa1934184831518d23bd265fc6f31f8a2ec45a746f98032004c06744d58df2135262ac0170022034a326c9fd039e2c7462a89b50c9a2d4c376cb3d0dda291262ac9b50c9a29ba5d6c6530d3d29be0e7831520a632fa3aac9b516a519364fe81cf0c9a2c72243c41109cd087e282837d0a4a0e4c0b68679017e18442fd863d0eaa04bc1f580c104e6087c1a6848725362a4a326c6fb14de193413c8b29936a3f9c373874b16523eac5a94b29959e40d4594464d8d420d6c0b1839304f2073c5758b3d06fa0a4c326821f0da61c9c68549ff86060e62326c6110c9a0e4c33c816d0a4a0d344ff82a294df073c58e89b514de1a8413c81cf20a612267f386e70e961222537c6830df5283e18282e2936b2eb484089b509fa073c5378a0f18aa1c02630c6ad245d31563738964975b1bec045872d86ce0a145d644c784e61cb439384c70da51be637c86e51afd2eb61c686ad20591bb6181837909fa0d6c087813512ca1bb437986e71f8a1d2c0c380e107312d561c38ddc963f0a8417b480786f6201a576c3810d26191409c90a094330a4c50c49d593aa02745874a479caa3d7c0708e0a944701f41094a1986064a7a4ffc103032d1bee37d8a8e8d27145c34946fb8df627fc50c8a2315da291c1ca812d19de2efa511caeb0df627fc50c81cf04fe2c7c4ea8a2306aa2eb258fc9ff0df628641a8827f072a04b466849ff96ee3f5c37d808b15d627fc5a989fd163e0a141b3835b02c6360c59e84fd052631542d4809716aa1ffc7e48ffd0da52d566c18cf2963f0c741428d5693ff2d4c18a8367050a49b237dca8f15d61bec6cd9081039e31844ff8b3f163e2d541aa830304fe0e64691c74b0dce3f9a530c27f167a0c0c5304c61a12e1bec6cd9081025a09fc6308d22a12f42045a94d77861235dc4b24c5598aa1bca3dfc7bf0bd5423e0d181a5042942366348b528df74204359812d062a420437d5053a0a62c72840d081151d117e205846908bd42165bb860515d54206045828507160d9c84e432782720c9a837cb77103a2dca836c31505ed41760638966a0a70c245a950458b561592820c33105f140b618e83ae9b37366c567838115d9022e04589fc9fef1a848524f518722194c6f8c6ad0d35022e0458abe9b230e24356865322a5022e0458aeb1b2229121b8cf510ded0a661b18ff681172a3c04589fd1fae073c1b88df1202e3f9c373874b05321a8480a812c85330a64244c32116a5121e2448487054540661818b3ca02f2cf41818b52a02b05b433c83930a4a45f405f81971a8205240818229069937c618a82991be21a845a98fd71fce1b9c3a58309064137c6341812d0df73f5c5a983091e21022e4fe808b157e2e6c37987251e962bac13e82211be22dda045cabf039e022c59e89fd05261bec575432787021914850881c84eb0e1c5ed427184ea0c9c1384ffd843e48ac3434ff78dce3f247ed82b10f5d2bd657a87549fcf13f44b24af5a53a0e62045c08b15e93f961ad84f7022e05d27f1c37507392e7e1bf8b9e85530aa404b85db0e7a087c12b48bd8096468245dc13d0a320b8c920818a8df708841b08b9b06fa1bea045c1cf117622f44ea8ac701162a8a7ebc1cf163918d631a85649fab006400580b69fa3010c02082c49f7b038c6e340b181620b325afcfa916be02e27ddc005024934468338d109f670b2402382c69f53003c00280b89f03147c1c3818a949f0e1c5274ebb8dea1f326eec39d1f8e312a6c5c5e916d1361e3119234900f201c3484d11858a3aec0e24d078b1217c2349c6450d2530860a0813f0041304e1bf8bda978719ec60941cf9786073a3e9c00501a508a604882288f330304688423d8a120db411e474f86da0474683429d86a60e7a0e7c29d15d6361c61086790e9e1a840e7836d02d6377429283931fda35046c582210fa61e645ea8b689bbb0a746ee828b15d6361c6024f738e063d46377815a97ab229c1b6816b0a121e7c2fc8bd49bbb3084356874e98431d3c3508aeb1b1626ec5bb4bd598422e12480c623020e3f7a3ccc16b10361424480474f97aa1e6414e82991bba0a2c60280bf0c220e4c33c81cf06da05ac54985d7069a0a6c3a74efd8722498275dc2c50b1a0b226eec79916a5357e1c782f699bf01bc0a44cc3870a0324302851b08d2102c39649a7871e269a5d0c29b17412f5614e87991d760a665ea829915a92eb66af823a8f33073c1b68bad039e0db46a98a45053a073c1b68abf15d60ec46a98d8307121e64062822104fa05941b08b3d026a0f747218ea700ce425c80c8178865b1c1c1964ba58a363f42556c215043a018c80d479985ba2e9459f40ef9bba03ba3a3c03b02491c8e3a38426853309fc13e8aac84df0e14392826e839f27f40e78aeb072a0a745ea8cdf09fa0a2c77e8d8b198619fc7d9423b86f61a941cf41cf84762d4a0e6c1cf039a1e6211dcaeb06ca337c14e82990536)) (q (ReplayFast.packedGroup 6 0x16d432d51238c16436489582d10cf619e432d85af194d44561028c8921fa182c8488caea22707bc6404d17868a0cfc0f78205219e0bdc1e1867d0cf6068c875856519b21634678803502c230ca687c1ef22ca325402e8c8099a7348402e8cd49813182c6698cf91812345c16c90bb22ca3402604c60b19f2440462e860b0cf2433c68090bb05a23fcc68784571fae302287ec2090f76150464e50f98b5e183a875c67d0cf6068c1e0858f0ac92c3e13085cf161d2b2e67282d90b6236141308acaa1c7165c2cc8cdca1bb356469f83f3175d436e2b6856b1a95433611990708b3b15b42ce50b986d205e2132c37906a20a4c1cc82650e9142ce08883711ac52c0e063846f160542c6803868c9be30e346f850ab8a460e2c0cb50a9805615cc1e850a586d63334304471b86860cf417a43d392a60f4c36c871aa1430094891509d805201e284cc2471129425e0298078a11b1e3425c47dd8b4a1f727b7cee51ede3ee61598e829b170dec28b8fb904752d666c592508c9b0da4326447788ee11c64c78471132511de23b847516b13eee0088fbaa0df41bc540508186ca35fc1d8506f80ee2542829d0070a55411e09a837f18452e5e1b581b3172d40b65ef9083031540664b290830e610c9e1498326a02f415c25f50158b560f927fec8a90c5a494a7f8c3850e2d316e1878c5a8bf305ac2fc4d5386d2354a679c38519e521ce1b68872821300cc0844fdb86b649527ebc06722dd3f462e4912c9f8301bc93a4fbd8a22411c2964fab86f60ddc1ba8ad29e8f0b1c25382c49def0d843424e2986be05da70ec32f05f109b61ab826c9c1f12841644ddd9fe249626d0c3790e61367e37385a9012e0dac12b834110e1258643885a906823f0249cc96112710a5e062829699a3003c00280b48b7316e42b24c31986233446d080ed1c8d366e288905a9b1748cc4024d8384fe0a0454d4d7f86720cbc1634d5782020492686c1a31a1934de1bd9048812302441a64d2380ee05725d0c16d174134360d3825284770d5c11d4d0b8f3a192a671c233046238a208ec11d07ad2f8e2c083da94b70dec5f147178a221c5a08ec36d023a01140bc40eb81d6296a652c36d19c60b2416381a3194926860d181a5043125a604e89a08313144c942818892c325845cf896899af3f4405b4cd1986203840728dce997f2f141c983ed032d301e1b58c06996b161c1ea4c3f86720cbc16640df987e037c70e80db1b9d037e06f80e31b3d31ce032921898db1bfc0c54c3f9c8e383c0748da0986339047de8ef69847144c942818a934b027c04d89a4982b19e414d9180980b14342964c0380b20292075c0eb1c3a039c6e740eb81d603b46cf4a5b9dee30546e34a4d8aaa122a4a2c06700d231ca318c631128927fe7f68c310699251652d89ff149918c64a2863097c70d5c7a38d02941324d4504827f14092c0e28983790a5e1bfc0c64a4b804a039c0cf49ff84fa252a4a4c307129118c63188946928b0a0413f8a4a8c6b003c5f1463184f62512132c38302ca0992177c6310c690bae197869a85c305b4177819a845308a44da42659f8a1cdc39e818704ca0b82045ca8f01160bac84647b386fe27fa326c50702fd033e37c80cf0ac9179602f8d3700f90ade03381448117022c15b8c0485df0bbc1a6408b85d60a2c15b808b01aa300c7db87b285d7022c3268369071a179215bc08b056e26d484682ea83770c6c0dd42eb8c9a0e4c33c808b0a4a308c0cb8d4102d6052408182eb06de32d2175c64d1846022c15b89b50c2240541b682eb197d0ade15b828d056e1934045828b06de0e4c2928197017e18446368cd105dd187e341814885df0bbc30f42eba02e30fc58142a986ea0aa215bc64d0c2202fc2d783930a4a022c0b583691aa645f46a08229062e0a2415b8cd6845318441b48d53072614940cb82eb1a8245f405f816b0cf2187c1a68229049640cc0bc4cd18c2202fc2d78525072635048be836b0366335a636c39302da31b265fc6631de91f4e00387d298db33345494c69800e001406847b388f642c472340cf8f66006c0674c238d06193230fc1030c3e0a8a45dc29306fe22ea393c51b01921c9a60cc31724cd2ca61b78c228d270e0434942dd870a0b7257ac367245d19365478b290c9a073c57a864d16520e5409681cf163a2cf41a88fe30e921fec8374b29862a19341ca812d1e220e540e79052961f068488d81d295eb406458e4adb86ae1a1a56ac25d05c11fbe2da87ee94df13646364a6188e603da518c1151fbd27fe38187390ea9275611083590da526d61b491848eab0a4c1828d0c8e4f181422f46ed81ae16ea326c08b0c9a1bb45a946fb87120c441d846ed863a2b6c522808b06d22bac6c18abf04420d840e78b1d02ca2ddc16e87010da60a4c9178b3c8c9b2d4c1b4838b0bcb0c741d845059b162afa244c30317e1022e54789fd1fae26d4045848914de1bb2244cad5146213f465f89648117073c58e85050d42022c1978331136a1bec24489b5211a2ca2244d17d01821a843298315178a0bdc2fd81cb0bca31a424445e5a11a1792244c5e5061212222f2cad504e2122414c87268a0b073c58e808b0df626d4292832f0d36065c097863d069e1a0c5a98c6918320aa459e44d588222a4a154c30315e9087e282847d0885022e4fe8755011619346348c048117) (ReplayFast.packedGroup 6 0x402c3de85c323ea1f1487141d7814a32242da86ed07fe1f7c2fb81d719e200d461941d787fe15b433d867900a6075c1688155224a30f23efc56d07fe029464485b50dda03fc3ef805303ae0b4466f8c948fbf33743e2c3ed19e91bb61ff856d067e0d1431e859505ee170c3de87bb2016182c87b8cdd19e201bc01a9033186516d61ff856d0cf6163437685950b861ef43dd900b0c1643cc87b848d0c760b0c2da46ed8b1a0ffc2b6867d09c619ec1a584db09a6068c37683c30aca1fbc2c885c30f7a402c87985f7091a0b0c31d46ed8cba359a2fbc155189d074e33e84e30696136c2698d4f1a720f0c3f740b1816232240e991d9094616d60aa8c3283a702c40e990eb191202942da85af0cba43ac2c88d170bee183e0aa8c488bef0fe422b85f7229a1eec7eb815517ed17de0aa8c4c8b6b074c1ef90eb0b7a092633c86ec8163074c02c85bd043632245ce85f700ba016419b8345177615ac8ec848d09462e3c05882b1111e09241428bb30b6a2ef484886130fbd16d613c86790c7a2c145908b190cfe362a0e9d0eb0b22163c1e080590b7a086c644867d09c60d2c26d833f09a619e41a281a30b6a2e745d587ef0b620bdc5de8bb705b20b6c5a08bb31fa61eec305860503a516d63078c8900b216f410d8337068a345c8ec84a10162223c12485b48c1f02948a88569191243ac2c88cdd0f8a359c32e865f0c1d1f163e290f68b6b055462241c9804a03a403c40a580b219ec19f8679068a0bd40e48203014a2e8c66a8d2718be16644588d330b6a23b468e915716fa44946904b7d8b32014c5be48ed80b22e8c1018d270b6a1664029867d09c60d2c26d84d303460f042c787ef1a4223b45bec7bb15e7182c3b0916d217523b602c8ba30406349c2da88ed0cba34c2476c599229916d61ff83f91a3a34842da90ea916301640528ba319aa317c0e482031a4e0cdc1a287e10c161eec47688b107fe347468b888f1c1e4762458c9eb1a6222c40a78c3491db072410180a51a4e335462f87e10c161eec2cc82491fa634a2465c423079d02960e48203014a232c476815318dd23b60e480a5119623b42ca88cb21ee182c3dd8fd305b6328a565cce119b2302c67442db8cfa0b6a086c67d0cf20432465c20300b22ebc5ce8b910fc2182c3dd859900b216fc2b6856b174e2eec2fbc4a123b10b6e1248d06814b07241018345067e0bd402c867b0cf20b6c05291251779029633d8679014a449467a40a5814a16d42fb40a580a60f0c33e867b0cf2068c87585650ace232c565865b014a31e2565c67b0cf22b2a465c67b0cf2232c565c65b1b19232e33d867907fe196c6a742db8392080c1a2833f05ea016416d90eb1596437446583f907fe34e2465c05911962eaa565cdb315962bcc5d78b9d22e22e9a579c153159719ec33c865b18f10b6e02c82db173a23b60a98c5885b7016416d85af177a17de0a98c7885b701646d981c904060d1419f82f50b760b6c16b8b9116fa31bc6338c7507f217dc3de87bb20161d843ee851508a223b463191d902aa128c61248ed87f215b401583d1079e1204468cfdd09e61e32465c059175e2e441f88151174e345c5c742db8b2244ac30587bb04060b6c02c8d591ac240ec5d5907907fe355469c804b154e197c32e8d5d0c1f35ac33f8d6485b7080c02c82da8bef2e446378c7507f240ea2d1c6a51b150b6e33c8b41066e0cfc597865f05b61a941d88b2a85b7363c1fc8bc08393016410d85c903460d1419f82f500b2086c2c186610cfa19ec19b90eb0aca0f0c335866f075e072416d860f0b46348468085f71ad5168e46583f318c634746a584b10b45232e5d18b9105b212c4468460f977a359c1f98d4e85b72e7466e83f319b107261a2833f05ea19e446588ed11f219146998cf505ae31e202cc1ef0402081402c860f17fa072486782db21d647642518acb1a4243f46334acba19e0b6c25190d307ea2b2c2d790e30b7e1eec3058af319f233546968cd321b12bce5798c5902a230ca579c05d0f56317486c8c7485b7438c16d83f118c6336468e91010c161eec32e89dda1b616fa16dd0e313b907265fe860f00b208140f7916521c6072416d89dd9a4233746338d391812440238ec48d09790b6e1f88c8e839300f419b83450b1e47641ec90d3091a128c16481c916520b6c6998c7902a2313a16dc337068a0b2419f82f505b6335462f8d21186a0b7c2588af3021e277216dd0e30e3a316466e8c3319e20b6c25882b115e51c7616c871d18ee3094633856b0562184c3ef90ba8e3b440438e879d21de12c487ec151187943be16c815115e6192c3138c4c9a2f163c8774d0f8ad616fa604c60b0ada45525fec03d207d2b2e2b4856b21b635e420f8d948c1f082464e4059840a08040f78209067e0d1487e860b17fa349c6728d0900b231bc3078d59219e363417b8acb229d183e5fe820921fa182c0f78ce50402342433c805d2176436416891151fe6361202cc67d0cf201648d990d90b22183c6c24bfda1fa182c102820103de0cfc1a28c091a1e0bd488991270b32345c62f8bfd224631e416c90bb03a6319c13091fb18e9448e33c90cf18ce017486c8ff318e9345e2cc867d0cf201648d987e121b234b487c8d329a1f07bc2a087bd2016343c2c885991a2e438a687c1ef0402081487e8c091a1e444c8919114a24b))) (q (q (ReplayFast.packedGroup 6 0x18bc3eb860b0fc2454463a425da1d616442df80532052105c02c889504561ef43dd87c90c1643fc1ef8059057a35c45eb825c857b136c1e181a309a619f4271834b0b1e1fbc6058f3b0fc245446384249959633b42e787bf1fa5021e04390d719b1021e2cc80530b7e1eec305912b05a245440438c6305be353a0e9c10d07860f7c02c867d09c60d2c19b84db067e134c1a281a30ace15a40b487ef1596092486d81d31a8619b433382db05ee34746a883af19fa0b641cb8a728493016445e91d90c7209220efc10d014a01645d78ba7117a47640ef856b0c722eea0efc1a3021a2e9c2c784db0786134c33e84e306961fbc5de80a5175e476424690eb0b22016445e82a509422eec309862f0fb2465a086c3c30cfa138c33d834b09b60cfc2698679068a068c1dc81df0ada0ffc08681690fde15942c885b1057a0134037806b00ca2e4417f8b8b173a2ef45db82df04d606845668ad303b217f431f911a857b077c1ff81a3021a05a415e8b9d0cfa0f0c26d84d309c60d2c3f78bbd00b20cfc1a2915117220bfc16f8a76857b016490c410d83be0ffc2c685890a9215b41dc833f068a0fa48d6804d00de01c40328b91173a2ecc5dd8b8b0b3204345db85cf04d60af45de866305ea021a15ec1a10c260b7c2a3872103b1077e64e80a58346160c05240878cf619e48924059810e435c02c8c9482d319f433d83c30b71016602c8b9502d2021c0f88c9c83af19f433c914482d30fe42a081d7010e05a487585b703be077433e867b0b1e0f0484481eb190a0fe43dd87610f861b3c15e844b194d0af602a82bf004a009c161812f02920af407f91cf18810b0e1618bf30b422f2a161c2c30b42473c6be42bf80f205540a980e701c20af415f82c3a39e31aa15fc6350292034c07f8bf6857b2f1c8198bca83af021c0b4867d0cf6163c1e09089009607b40f58cf91a5a112c69291cf154e2f645258d2882d30fe402a808703da07ac0eb816919f2347469882bf037206cc2ce802b0f7a1f0c80586cf113201e420b80e701c22f6484f8c0c82d3075c1fc8597057a00ac1618b8302aa05a2161c2bf058600ac1fc859702aa2dec0b4c59d0f7a1eec805876102d222645f684f309021264205851523610afe2c6867b0c7612342ce8ff902d10af60eb8d4b02aa054c61c8c63094a408a123c67b0cf216dc179865a83af323c04381ed03ae0fe42cb8055077600ac0b48899091e44843dd87c30ec21b3c5f68079093e322404381eb190a054c07380e116fe102c28a84f30ad61e4c3a086eb0d861db43bc8fdd084e117c30985cf11de1ada0ebc56b07f2447a043cc81010e01645ca41698ada0ffc879408783ae182c3dd871f0d9e05a42cc808703fe19b412385bf00a615a42b582491a26365420090a121f62fba123c0870cda075c30587bb02d216644ee41d780a605a404381ff048e10041ff83f90636075a12ecd05224e436412e41d7857a33f40eb8d04857b449c86c825d03ae34e40868d4683af075c447425d9aea35548fd8c1683af012c1a4833703ad09262b4856b1b2a302c6bc424782d2021c1238249057e1f8a124c02b0491091e0b48247057a0afc12e8ca8857f014c04381ff02d2091c64287c30d9e428486c912718222f7404682bf0fc22fd463142bf9a8e19f433c90f91a9d09760b48247057a1ef480590db0b3206841dc90f30c4a021c0ff8169048e321415e87c30d9e00ac84b80ed0f7a402c02990db21e6124444c90a10576097486c85dd081a1c8c2e842bda1b647d2124c56d0cf60afc2c6863b091a0f447fc91f4848f021c0ff8c8500a605a42cc8087040e436412390b51aea03b412482bf057a3664624856b004e093e2e0911d212d092602990d9224e307c2c783c10b3244ac33e84e30696136c26981a308a236743f78d6122e642845f5824f1b262ad43dd87610fba04e463a80670491114602990d9224e307c875863d0fc216ec63a806b04922fac8b990a08493014c127808d1b2640c455a80ff0f863124367802700f1091e02990d9048e1f0c36790a1216a473c5f5424780a64364875804b02d2021c1038ab5048e16bc5538d92848f2ad402990d921d609242d882468493302c6c94247849243aa0ebd1cf154e095a0b4c087040e327207ec22b21d6163c0298d090b62361407e8be50f8e35bc076856081fb43ac2d88d850456014c68480b181ce1582043c0b1010e3272058c5c90346160c05280fd191219f433d833f068a43ac2b280b119ba198417b8d6705b2235a058c0b107e623d20b3d0e10fb902c605886611a9d02c60588cd881fb021c644805903462ebc2c185c90cfa19ec2b280fd0cc22ef207ecb9d01630cfc1a2863d05b20bdc46b40a58cfa19ec1e19044810f322405280590162059c5ce8ba7010e45445d540438086091c84f408780b216742b683f100ba1f545de83b90b3206845bc812f0cf21ef43dd87c32016182c3b081d522560f8c16882d30a2a3fcc5db845708a218045c587b100ce42b40698485170e021c01886bd07a20f3c27985f30f2603f401a879a82cf02c464480a5025e075c1dd859700aa0fe4647802b0ada16743de87bb0f86402c305876121e60f3c1f184f30902102c28a81670f261b0c25b90f71901059e0b381691702068435e41d7816202940eb91511a71075e64480a50ada0ffc2da86ed03ae) (ReplayFast.packedGroup 6 0x462417c81e092eb000463e428381fe00ec141495ba05641a2492c3031fc5247e64482af1951244e55285e91621243664e866f196523fe1838b548563000447f8cbb19960ac461748ffa0ee0abc1598c3491f315f42f8475980c607f488841c992b61d640e448f580a64272474c07d00760602465c02920e1209e000856f0ad6332a40dc00118fa329c64e91db179d20663398cb28bfb15cc01b823323491686573860516e900960128adc85870374161458d9506297400a8a0a89ff00ec81f449180c607d48884087867e0d1431e8086878304047f0832f02f90e8623783a086970c2443442db977e3f1c16e42c3846220620a6cea71b92053c733410d85b60b0a00fc2db1cc239d41578e6680370024865401599e63f0c830400d803e16340068827123d003600a800d0036134c26d807d0299006e00a800d0036124408684ff0a0214e428183c101a20d2c03e85fd08ca232a248c015003614d429180d10781043640d816b0b4212ec08688ff11d2263424848dba2fe1e8a416c35106120e722a7c5210d2d0d2e00f88db255e23bc1a588f888a30d5422843c18a9e4abc1e047e19b9e3c1c0aa8e6c8d83134c26d853e887f133c5fd401f803e10fc48f46998a1e14aa2c4c3890b11174618590388b9b3bc479e826b1c9916d628885d0887f10fc2c645898616470221fc43f0b6915861c387308aaf0e3434c43c187823cb422b8e468a9f4abc1e0844b089a392a227c6c10d0d0f1611c82311eb90d261c28605019235b200fc6b1003d094e1a48252803f007c281850109fe003400d88ff0b1202dc41643c387ea10046f943c1a55e0f0c78e8e45089e3c8200fc01f0a6a16840a6c8f5021b0f0c1e0810d0fc2206a00fc4bb0aae153c00f80150a7e148c0a288f50ac2173433a8661010a0f140fb82fb029923fe00f800d09760492472c4f5090204547fe434b8d4a0d2a420c38f032d1e363c68fdc8bfb356c1e1884111fe23942fe83e11cd5241e3538d3691f72fc46d0482d920e2434416809d02223842470c6ab0a7d22c61bb839e912f0d9c91142538002094a3f0c3c307821f821afc35f046a05da424c369075910fe00f8015087e14941c988490d5a22c23ecc4f10fb121a66d08fc7112d15862b083c307823c5478e83f11e51209e35488e0887f149c23e8869003600540688827018e10fc7234827887e21a400f8015028a209c09b8eac91af1aa4581414d803e00540a683c112262434434890711ae04f41e58ea89093212447048ef986e02fa476c3f91be9234633786610c21232e1e183c11e3a3c541f98dce9163187c0cb48498d52163241ec7c91b411fbe3548d028fc7415c1ce47e199722e4a3efc4f10fd11f6e064845e8fb314ac8038fda8f931bfc29547c58706406237ec139216512667f286fd09311efe3168e748f6308840658c2c8f370c1471a477387963c52399c31701091c861b287208e470a6c1c887328deb3c146e483f91e11174e2e9896282eb1bd40ba472185360c2c16446ed86ae277a36cc29b06160e2417a46258716498a306c31b03660b2a300d007097d17f608888fa8bef0e147de455d8bd21dca21fc46f10590f162ae854f078a0f0421e843f049a17c22f9c39118b5174623a852e8b77031c72545b9841217322dbc233017916d635189248b13140c424454188963cf21a5c34b11e912460b5883c86970f0c2da85410922324c1f7834a8a830f0c64a83f10b123272248c4910a820d2a2dac3c1191e3c6c64684908b1b16341e083c31e2623d42c48f1707f216846e5458d91ea16341f8858907e637442d0c015001a01f22c6c8f50786162478f8f2707fe37341e186731e0a0f0c00a800d220a40fc73581511d5516261e185890cde3c9a2c4c5890aae153c1f9866f1bb6198433586751e8a3d0c2e68f11041207f47758ef31a9200dc85d860d238516261e0866f1e3515861e183c10ac23c4c1fa8f168ac30fbc1fd8f1e8a830f0c1e08f1b07de3c9a29dc3ff1a89138e6ee84fa86970d2c64b8c9909223cca252c36505360c2c43844918a7614dc40d44858dee1e0c24b445186f60e72206c363075f1b9c7e484210b510d2e29e8cb10a7a14d429c8cb310350b9e66d892e85cb0b9c17242db822a043c4d942c394da04444d742bf809e038c2008078857b0da443a425d84aa2aca018c5730061093e2268e4c849315d486641df9b2e33ca0e9c59901da093a018c031119505a6168816081fb102c468408785ee29d202cc0311ff5000602c8001150100963028b608003021c0008059117a476488780fc80030094000810d992a2e541f98c8e81fb0cdc1a2863912e9021e0438c9c814b029464a4087804a021c052c3f91729021e0008c94804b016404140018002077c02c8c72800304340528059010e34fc81491d901fa2f5c0128d81000215c42508d8881fb02940d1858f02d2339402c80fd1129009602c84e309a62f5c84c84428003021c052810d1a7e163c3e38be5004a43ac2d88d85181636042e78059112a068c0b48ce50342136c1e184d30cfa138c1a587ef1b1a47642469029082e164445e82a5045612846c486130c5e01dc3eb87db0d6e1b6400080a6810f043420081d30786016433e84e30696136c26981a3010e22542c788bd21d640a48ec822b02d21fbc15285910b62105c246824904ba36742508d990c26)) (q (ReplayFast.packedGroup 6 0x10f24d0c50302d6002c00e8563097614fc09487eb091605f419b836f2096139a00fc01f108a23045d788dc803f1f3c29084bb0aa2158c31d801f0016004c03e8bc70cc619844d04bc78abe15645e3401f803a002c09181a310ee0c7c00f4bc78c121a5a5cecb9d11b92f062af85511f6e0dbc2f78d0c977b226c92c8902977720a406288ac9447069400580130346288a411c823101613f480c838706fe20bc3e78816976f19145074bb386f20dec4354baf94fe24825d5c37b0d4a2e9e4548fd910592e7635289208317146409b818a973301dc6e2866d1b91057e03b815e8e8713cc205874286b70d6c6bb4b8f801600740d481a3058e0b1431c812497172e3c5c54b91816a386a5c5cb8b1106068c0d2821304320a2c0d281a90712198417b4b8f8016004c03e4b8b862a220a5c3c5f117072df477382311df12df611c82351dc10bd619782f4941f0a4c5074b5588d6263a59bcb371b723b2c0aa8e5e966f2cdc6d681531d052cde0a8814f1bd902de0078005016d2b2e1b88bde8fe713d437544618a2a11b41f084608d8f2b443638b3d130a11bc5be8b2b06ee09fc3638b3d16fa2cac1ab87f3202e0e7a4f5c137184527763598f008fe71b1c59e8b7d0ee71aa459546c789762cdc3f986a10d8e2bdc08a89dc8d8f2df459584bb130a2cbc3f9853d0d562d04281836d170a41943b980971f6e2aac140846d0d8d1fce4c28b2f00ee2df459584bb166e2ce43f986a5168214845658a2d0726065c5868b548fe72df459587f3130a2cbc03b84bb166e2ce42818ddb1e862c343168eb915ee04dc5c28a2d0a4627ac0ca47f389762cdc27a8985165e01dc59c86230cce19743368b8316821a946ed8f111a062c343f98eb90f0605447ef4b839596184451648e18a4223821cdc27b0735277625d8b3913ba2cda5c0c2750dfe0e825bec98517022cf42378b7d145a2e0459e8513170612fc3d08fc5052e2b425c0c6b117011dce5978b37166a1aec239877297071a845c0c36917020ec418e8a76970326145be8a2d071a2d0456880c501ae03543028e4a96fb2e044698b03167a2e0c5be87a10ff62b443568cf316812e064698b03167a2e0c5be87a31f922e0459b83691152189457b4b8391a62c0c59e83690d421a8c5a0862504512c0e1b4850320ca2c0c0be4b8187160da446988190a4a148c5a08b3d0d462df43d087fb19e62b4240ccfcb1a8220625becb3916f713bc6024b798a1a13aa00bc017002224325aac3e122a23732586cc57001240fa581d0ab1496229257dc3550136339c7144ad38d4e20b2536c6a714d92b2e59c8b2f0a32368409b84810e061b0c561c3e10969114629086af071a1a6a0bac35502ea114254ec1070dce2f7a541c60520910b6e35282da8d8f01dc11d86c701ed29fe1bd835109fa1a946bb4a758a464354006819683170de47b9818a94db0dec38b449989ee045c24c43b7826e0eda535ca7d0d4a2a4252ec52101ad029e11a80a694970234020800c93ff3f2c197817e93d7017c88249df951e1aa453e47cf8ca61f3a30cc0330b82456c3de81152329013e027861892e701ac1f3495b9e6239340718dd889d713ac296491f8cf20e4c7f046298a2631b429542e58aee0ee405e81b10c52179a0f1c5b305ca078a006c00d1f990af600682bc921b0034652488d801a301a43ac00d13fd0bbe00682ee904f0034610481b801a2f5232bc00d0cad2066006887488ab003422a4655801a19523eac00d1119183e0068fd08b1b003484a4565801a1592010c00d0041113e2cc80530ade00a4227912b060a46bc8fa444f8b320f462b7907e849b093484f43a380a6481447a42b181fe337c03790b7071e44bc0cd825b861e40e20f5c1eb2541091e2ca8d0e83c30f3c93e83d08337128c8c54087a48a110c1eb40579966243402b8087014b14f423e408793be326420091651729015e052890d103232cc0438001190231f46448c010ade015c3ea81e0810f206448680a50b7a00040cd821919663204644808703c3197c65741d789de1444227419b9032243405285bd1966000419b834500be075c10a91110335075e02f80750182206448680a500020cdc2698679068a09e488282c503ae320463e8c8902fa30ac2cc9069055a409c58689cf15f61ef427e914d14b5075e0008345066e0b1413c84d318fa32240be8c2b055a29ac4e78973050a0e8c54e419b858a29ac33382b0814b091c48685bd103200040eb821d033632dc2d980a50cf22a0c52e8605194d066e123890d0b7a206400081d7043a029426d833f0cf20d140f08069033616320ebc063048e029448685bd03ae1d6c40d8c84848f206419f8345048e018c0fa825b03c1091e40c891f014a32cc48690d70cce00041a28337058a0ac45618679161a209c123860e904f314c5ca814f1855183e000860f1a4233046b28d67187a256c4f5460f904e000485f87bd204e183c5cc8ba320d22e3a307c60503ae183c696491f996620640008337068a247c4d7c667058d247e6598819121a26bc33390d70002325463e8c8f123e29fa4d7c33f068a012425183db0a9240dc00880ff2036197c17c40a5921a435c4d780a5141707d404149af9966243486b89af0a7a277a4d7c33710320cfc1d689ae93bf32541fa8c9893bb12044d9c4f51ff926be65986790d65263601f83d683c3) (ReplayFast.packedGroup 6 0x112c8ea8f2500a244bc75b487d9cee0a0c3de41c9839205547118a4b1ced21e67878eff1e8a02141cb8b44893700141f3408f811e10ac826442f87b20f6c21784290936139a43bc1f9010121be004800502911c362d3870c90d742c47ed43c5878a389a3efc46f0fbd21a6292891e86970d441a5462586ca18922b4c56921fd14ee1fd853a864f0c1419348578b263f4a429c513160d00ee01d90d0802f002400b45d187121742391c30f0e451f3e36389e08bdb1aac3e74253866e094a2ecc5ed0bb107360d081cc87bb0df41ee432b9a82311a191c3230655214631a8b5e909b1a9452d42a986a20aa241bc351143120d628a8a8890470e145d2402f805e481a0e3c001038d205e2928cbe823b229c08e475586fe1d52310c3131b210a8615086208fc71f8c29646f99136205c2af855104f20d9c68681a70346094437c8822905f069c0d48679071a0d32411c279034e068c1b38251012e34342ed881f85ce211240bc8dd115a09fc414480b86022ed237cc0b30bdd09b6136874a8d2b202c34a8f3f0df22e741c88f3f11a623744418817060e3c3237cc80b0df11a5640586950df30e2c37c87071c951a56405832f103e1a5479e8391034a3bbc3398f0d05b2234a40fc6b3017219cc0d181a9135d205e2af85590aa2158c46e86a91876203e18d80b89017157c2ac8608901300bc562907089130de42448b9e900b11bc6b947df84fa03243ef47f9908a4a6444d470797762192338c37b0d4e366a315c48b242d189e24d83c68a8f11d44814499834a069c0d48c7f1de632048f942eb8c56189c2a34175821e2b2a0a1c62d093104960a1839510161aac290812505d619c2092c00b003a068c25d812502e919c65c7800b003a06a40d184bb0cda2ac2166c2cd0cda0b120bac6630cba0b2a0a1c921072a202c0ba8301171e0dac42281a302861a9427e8a5b0476188c3a58a9d059505d61ca880b108a15640058563003205d432d830f171e0dac33888a11722026c4174671872a202c42281a306f60d5427e86a50ff105d61ca880b0e0e0c6c00e80130ce205244228355100a05d45d988870d4a0e743a487fb103a21a442b465986ea3aec5cd41758a460e544058845032e3eac197888706aa06a40d184fd0d4a0b7c32c8174900b0e54405870706362202383c01d00260e544058671029221141aa81a30e0e233c48a84fd0d4a0dd43fcc2df1b0e05d23f7c523032d1c1e3838c4311b11c1e352837b06aa0e743a487fb103a234a338c1a5061e21ec17d466989de0e820c7c18f073d10f6339843c86e71994334908e842f069400580130346288c1b98f010ce201f410b45ff96fa38541198e18887b19bc84743738006050a1a7c51320c50c5e27787ee85bf393c1ce4261825e12d2109c6630c21063e3a887750741050e456889b04f62372001c1a90346000c197814306320b1c4418faf0425050e001838911a6063c0a18003071a0dcc49088ad0172059444d88c105260d742af85590aa2158c11087450ff230ec27786a31ded063e001838b10c905de30280cb031d050e0bb800307120e341b9834f02ca144c0a188c511422364459835d04420a4c369870120c50676289829682870d3c18b817700061a8c0ce838911460e2c009801d028604d475c419d82ee1a8c1a78513062e13bc001838907160dcc0ce8013003a10f434792730c26166c2ff88c10c56050c13088090f2e27ac6854261834a09847a482df1d8909860d28261026a3af221ec34f100a1c1c16e80030712205c402870718950d3e18b817709de000c1c4838d07160dcc0d281a3109a214c435885710a20d8428886a3052608841a787ed0d0e181434887ff13aa333c1198d18869f1fec39e86911a32098467b431780060e2c432889b1182000c1c6892100060e24469816500061a84456829306e627543ff8cf282ef02e421e400382ee000c19b83ac84270c5c84740038006084c44d880f06ca0da418e834e901f226c00181a703520d340d18c7b0466320a109c89b04260eb23dfc5e91205084e001836506d2002c00e81a3118221140918212869f00740058123034620d443b8213821e39941198e6082ef0c74441400380063fb40bb82130016004c040421386d20d9418e800b0032423c05a87be82ef0da41b2800b003a05dc448886f106e424c1a74177834a068c0bb831d04250d3e2af8551021e17c4738417786d20d941a7800b0026007441a887702ee0214189812310f2043c0a48881027239620bbc4fd0abe15440d186a1125e1fdc7d88b8702ed1efe2af88f90346387c78580851dce2e0c3328891055e3ce224cc481093110f62af85590aa2158c61d40b9901615440058013003a158c4078369024612ec31d807d01720f6c21e80770f7d203e005801d0976203c0948786902b157c2a881a703463f542f78258901f0074005812310161ac491785510026158c25d863b017205241ed807d215610f403b880b0d622054411880e9017007c41447bf902a202c40f810f0f7d21ee0d28013003a06a40a28d5f029110f60d18dcb1b5237146eb8493116d02e6005801d025215442b1863b116a239c08a87be803f007c0d2800b002600740d18673097619bc094807d043221ec43b887d06122e6200fc4bb003e2684281801909b2157c2a8800b003a04a43f5817d06de17c405c853507b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c73b414b814e3ba402e8f3501ce15bc73b814b1e82059e81781088297162c25083da81f3009c8748efe81cf029c77480271dfe039c8748dd881cf017479a81cb00a60fe42008f251e62039c0038005008a452471180f90e16182c0ea80d30b9903e673b8109035e03e2073caa71e76039c11582391c461f1c21985491f52404a073caa71e76017479a8e770066072c3d4870b0e1e182c3e581d521da3cf42e6856907d2105c2a483d8814f009c77f805d1e6a39dc0ff80a7010637641fc8f2522a2036206ec0651e620fd479240a7804e3bfc0ff8a8080e316642c98ef11e7a01c40f98fee805b435c7784027804e029c774804b005a393473b8cc9040a40fc06e409181a6064404840dd82ce3ada013c02d1c9a009c4b98f24804f376406e8ef100a6017479a8e77004e0fe40738f3101da4792073c05d1e6a39dc01380a71dd2302c79d819f01ce079207ccf4101f23cea06ec05d1e6a39dc01380a71dd2037479d814b1e4a067c07680e71e6207968e78e22829700b40f28e4c81bb03745e98f3c81bb029c774804b1cee081c225814f1e4a3adc0aa814b1e1d029e0168e4d00ba3cd473b8033014e079c79d80dd0f7a409c8f387a91c4608ac022843b213d03766ec8f3503da037479241ed8046079477841e79bb2008c7788f350066092481387bd01ba079479240dd87f247a2053c0231de23cd405390270f7a079406e8f2483cb01a480840a7a3ce1ea41248e2304563cec21d90c8805b00b477480231de239dc01980a71e76092481387bd00ba3cd40f380dd8ade165c2df40a7805a3ba40118ef100ba3cd473b8033014e098c79e85b30ade09e42c390fb1c46037404482311012105c1ec8005007e079480d8dd9043a053c1748eb6814f008c77882c31c46029c0f3d0d71e49029e2cb856f21f63cec8cc8248805b39dc2c780a7005a009c7118dd922ca3c9422687c71e61029e0f38dd9014e07bc03192a104160792053c1e71bb2163c02e8f351de2449c38c86d722ca3c942268f31083e40a43e38f3b082e388c06e8089014d079e02e8f351cee03840aa814f1e1e3adc0f38ef1224e1c7c367909707f2454479241e785d207b40a5806d03ce082e79285b300fd081e5538f3080bb39dc02e8f2505fa3764812806f01b3053c75b405d840e3bfc02e8e4d1cee082c79891cd1c4600b406c91cd1c4616940118ee9181640a479d8417046a0f4a105c05d049d081e33a8f0f0162082c6ec40b1841e020a03fc4571e79017673b805d00ce017c75b814f1bb1017603f8ee900ba082410382371bb1017603f8ee9009647642508f41041a3bfc8d18ef1204a3c9402e91ab0456091479e85411e6247346648e2301623762122c581223108361018a530cde3cec074c67f1e8901fe03f80d99de209142ff407f8b0232b4657807f1e6211f40698535000e10ba03fc07f1e6a008c77f80d91bb203a410682379e1e082e0aa910f1ced03a603f8f3500463bfc06c8dd90416253407490ad1c45082e1fb8f250fca443c33a83de82cf054478740d980be083c88b407f80fe388c06c91b91bb1036603f8e2300463bfc04689591e7615bc0608cab0052100455a87bd0f76409c30587a9036208dc116920108963c9403590ac80ff03040118cab00fe3764029840101d2222c1d1407f80be00fc0118eff00fe082c787903f220a059c75b402381b2376401182bba2ca3c9206cc0231e4a00a415d8f1908363cd48e280d91c99106e15d8f190af6014c0118f250b320ffc2fe87e71e76106c79e42bb80a6008c79282bb1e6a12b486c91271e7a47ec72644ad80521c6481391e70492388c87d8f3a87a3471472642bb80463c942d5914f1d6e054c0d5c6751e1d036612f80231e4a12b41248f3b0356036479a41ab8b320ffc1e882ba81b301d40118f2504f206ac0e585ab01b112b612f80530e16182c0ea859107c9008e2568023095e37641f98f190bff443c73b85b78cea37642bac1551e1d12be25685a5095e3c6401b90c71e1e15d438c90270507470c141457592a646cc7268eb700be44d481f44af895a00fc81f90c7221e0f7e75b81699e1e059e0a88e76804712b413c81ab095e37640b48f3100463c6420f91cd1e7609542ff8ab2804712b42578dd907be008c0b344af895a01742db8f31095e388c01780e70aea220479d91831e7916de01484ad089603b479e88f50b4e1b34813824921e23cea257c029095a473478c857b095e1c2c3ab824920e224f479d822b082e17d2257c5a500ba182c86c89531e7a393406b808d01aa034c03390e4895b017479a856f0b6e12bc6ec802f095912be79a85b70b4a05a4798889f095d16de79a85a507f20fd41f88dd91e623c64257803f00fa479c02f870b1c9a182c4a944af9e6a388c25683f907e2376478c8039086601f405b8fa923de141c1b784a302f912b671185a500ba12b46ec84af0c161ed4726808d01a6019c5798eb6895f15bc87344ad8ade45dc12ec60b2372449c72641698b4a113472681691e6a227c12e4169889a39340b4825da372388a0b4c44b1e7a09e40d580970462460c12e402382d239dc01182838cd63d020b4c5a500ba0a0c38c81692255059e79290c71d6e15ec0e58cab1e1e0bec3d582d70e32059c4bf900b204e12b42578211127a16dc8da84690e85220647a90870c0501462c980ed0802) (ReplayFast.packedGroup 6 0x20bc24c89210a2214bc3d187a71f921b945de8259115a025c079838504d6412201bc903108a138c44d8367102900d6277882904f21aa40c78377115900c604d8e24805f0f1c273402d97fe30047f6402b863202e2014d23f24f21a5a013c2f105da0d32011c0291e6a009c78c802307fe37641f882ba804700b40188f25004e3c640118dd9005600a479a856d0f7a1f0c80586cf1132105c0178e23006a3cc420e82bf1e7639348fd8f3d0b2600dc77f81d300a23bc201bc0271e3200a479a856d0086093477480410c3239da01ac0291e6a009c78c80231bb200ac3de900b23262262017c0291e6a009c78c80231bb200ac3de900b1132105c596802e8063009c78c80231bb200ac0148f3500aa16743de87c320161b3c44c8079082e127c017402d804e3c640148f350ada42fc2e18f2500523cd42cc802c8047008c7788063006e444473b804f1dfe00c479280291e6a009c78c859d0f7a402c01a8f410cda199c7878a791e8900de0278eff00523cd40188f250b2e008c77880271e3207bc0fc8ee91e1e00dc2ce919d10f900de0f78ee91d6e016c0148f350b2e009c78c85fd006e15b4655859d0f7a1eec80590270ec224f410891e7017a0f8c20b840b0902388c11585152192093c0f0404f8046282c7784031805a008e0188f3b00523cd40138f190ada008c77483471dfe4594792804f1e62166423c8417086a0164711404f80523cd42cc80271e3215b452c87bb14a20974711403180463ba401e80291e6a16640138f190ada17043dd860b00623c9463982011dfe449c8db8e4c8063009c78c80291e6a16642b685c10f7a402c0188e230f76182c0118ee9119246e412e8e4d1dfe0324100894c804700a479a80230f7a013a011c0271e3200dc0148f352016409c44c87a9082e08ac01185f51e75008e0148f35004e3c642b68037204e06c43d4900b042222640118599034201d41dc841d0bce108c1728483052a185c37480f7131d013e01385c51e3100be23c8f308053013c0148dd9005e01fc778404f81ce00a60d5802f1de2009c78c802b19560174774804f00521c6438f900b0ec605540a98e771d6e03fc3f287151e4a3d043ee85770a2a0f3c879840b09e6123c3c64029805e3bc402980271e3200ac01487570ebe1b4403c815300e23adc3f28fd71e4900a6014805d1dd200bc7788053004e3c640158cad195e1eac85d8eb705a2029c3b286d102aa01e473b804701fe1c547a0857721e6123409482b905820244038c05d1dd200bc77880531c9a01c4070870d1dfd0246033809120f5029e0178ef121760b4446487ab1d6e017477487dd014e3cec8c18f3d0b9a180c302907b1dfe2f141018a90814f14540138f19005632ac2b990a9079e120407e405d805e3bc402980271e3200ac655857b009e017436686cb2016409c3058761127a084405e81b1238613cc15382ab014e471479288c921761f7411082d5090214542059146814f3d042bf822b004e3c6449e841704221d84305802f1de215ec0d083b91956393403890f51e7600c411685e11c463ea48128f250b4a23243ee86b704d212043a2861680e33bc479e85cd0fe901760178ef100a6009c78c804f060200ac03a815300f23adc02e8f3112b621ec0e4405d804e3c6414187130eba464c49e404f804e013c78c402f804e3c6403881fd03f63764787802f009f0fcc014cf250fca00a2017c0a71cee009c78c807103e23ba42bd81fd1bb200ac0fd8f0f03ee3bfc0d280d91e4a01540178e23009e1b348059027127a092405e80dd082e3cec1158f3122161502027c0271e3200ac027815300b903760138f1900e207c4774857b03ee3bfc0fe8dd901b23c9402a802f1c4600ac12480bd1e7608ac21a85f481b3009c78c807103fa376401581fb1e1e07dc0f88ee901b21b3481391c31e82199443c40d9804e3c6403881fd1bb200ac0fb8eff009e0f42053c07103fa37640fd857480e301c473b80830b6d01c633a87591bb23c3c2d68cb70053054c75b4027804e00a4038407f841e082477f80231dd101c68878f3480bb3adc5258e4c8053009c02484a71e8215ac02e807100fe37640538ee90052470c81387bd01b2491479d88571e7a03a485f80dc81d30fe406ec8851e4903662518026814f345c013407f80e2009c2538f4100ba15ac02484a309221aec8ec92451dfe105c7748f3b04660abc0d6870f204e1f2c3de85430bd501c601384a71e8201742b58ef109464764774807f1806113c75b80711bb101fe01384a323b23ba4778805d094e3d0403f8dd907f200a479291c305621c2c75b860b220101fe7788027094601740388eb722021c64813807e80e301241ed855101fe0184038802080ff009c25191d91dd201249228f3b0d7606bc711807d08660372038c0490d7617e4833405d9e1e009c2538f410092128c9228f3b0ce603a2013c05d1d6e009c0b4405d804e3c3c73b81551bb200fc81f4027804e3bfc02e8f3500fe165c0388f2480ff009c77f8cad195e029c77881f301b23ba4025858f038207ac0e381c51e4a01a411f8e4d03c601fa06cc0d90cda3d0206cc0271dfe029c77881f300ba3cd473b816701b2039e0418dd881b30fe4792913301b1029e73b80a71dd2039c07c8dd90296001c00280451c4619b47a081090e261b3c89480d31c99059e02e8f350ade)) (q (ReplayFast.packedGroup 6 0x5a607e81ef023a05a40f7811d03c20eec1de88a503da42aa0b4c86d022f41540f2845081fb04740f083b9077e244428b816902c613dc0f5877f01fa07540e48497092a04bc3228107022e188c85588590e42215207ec169070e244428b81e109ee058c07e87010e6105a6488851703e605a40f3883b023a0ef441981ff114a1e3c060880d0d8a20d20b4c1690a0207cc0f7811d03c20ee41df805b2282041c0fc885d1022125c0e2878483f304740b485012282041c0f9891103c20ee41df816503d61dfc24b4169922204740f081f9107e016c0b4885e83f307cc4888517023a07841dc83bf03f605940fc876d0ee21e243c181ff0a06495c8a041ff823a0efc1dd883304c242aa0fcc1ef023a0ee41de81f883f707cc48881ef023a0ee41de81eb0eda07e62128097241e211a0f9c4f503c107be0f084f5023a1ac423181ef11d607cc47b81fb11d6145c28181f9107507ce0f788eb08c60474228910d0c7a140c41d81630a2a07220f7c463023a07bc886892308c607bc0f981fb8a7e148c285811d03c20ee41df83bb03f207ec8a08369020e48bc24b877f0f1207ac25981650c8a21620fdc83303cf05940f341f983c20ee41df83bd02c607e20f9c46d104907be0f985030a0207bc08e81fb0a2a119448484510c7a07220fdc46511f907ce281850103de146c08e81e107720efc1de87930f06125c0f9812f215607ec4218137106507ee0f083bf07720ef40fcc7930f06044424b41f383c20754088884283df058c232883e83cb17ec31e81e483db04bc060833483d70efc1de85170e81079e09b81a683cb0efc1dd83bd0a2a116494a84b283930efc1dd81c883c714d42819141241e05ac33c9055011e12720f0c4bb1215075628b81a68383104400f411d823a237a0d5c11d0d62237a0d3c3bf0776069a0c6d17d23f6205a0b3c13d173e0ed425a411d9056047448288f302ce219c25d891103563edc44e82810a4601dc23685150382063404b832f20c9059e479837908da059a0e2c76b038906361df83bb077a07143b3900f0f12116c3cc84b482cf031c0c6411d82ce047449141d38c7a12ca0e4c0fd23e1059e0b384bb0355059e35585030a4219e420b89111dfa059c43388ef0726071e872832b0c6a41320e2c3b9077601dc20141ab8356211a08ec4bb0d4a0dec20b83b9077e0ef4488890b0356145c2798ba7108e230c2818b85023a041c64591b1092d06ae0d5890a83830ee41dd80f708061da437141678a32059c1da8da083630d54184913112c906be09c82a8835b140c1b78fb5000605f20d5c3b9077e06a627b8111090a35a20d3c0fd0f1612d20d2c485109d068e3738584833f1e0424b419190da016c425418f8a46140c29f418d87760ef428e8803031905a628c8165077e0ef43f9878b02cf0efc1dd81370969057e06480c71435052e14d830d0e9e269c009412581b2130c1a4412389f21a8c2da410992ca347c50740fd877a0efc37540f9915226cc3fb84c50eea13aa079c3571772340a074cce30789039e2918053032d03862188cb481bb05ac1e084e681b30e142378a82819f180442740bd86ee09fc82d40b989da16d205ac3530ce1029e356855681231aac2a7407f80fe043c08a89ec80ff273c0888b0880f30acc38881b08007000c5254071800629d202ec0031031016e0018b02801b000c006405980060af202ac00305dd014e001882680a3000c40d404f8006195a021c00308a900de0018654806b000c3ea402d80062a52010c0030c1d007e00185648027000c010400b899e065a001c8830016000c00981a50352068c05c880f06da0b1c33582148007000c0098bc1003e085a00ec5e91e75000e0098bc10005002e44180130016000c0168367012e34342ed881f00263fda005c845006e220c00981a3001600747808eeb006a1be200ec01303520dcc6bd8216801700dc44180130016007409188c1087a043c73c4037803e049446e4035846208cc173402d8026069c0d19103000500ae1a88488803f157c2ac85510ac630ec35488dc80330dac60a4013905209e4009832506ae0d8c1b088dd108a226c0218fb7124222b46618902802720a413c8035123600ac46e81250a0600b40be8107006e3edc48184f911ba002c0098019003e013c46985ed061e248448686231099013e1ba830707321d34377815f11e100de015828a805b04941b680b8805700d448d802b06ca02e2015c55f0ab215442b1802b02da0cf40678707005900ae01a891b105e248401b802b24ed00de41482790abe15642a881a50ac60e941c4838b0d2a234c06788650e0e22b40b282dd1c7e390c13383dc806b157c2a881a5006a237401b804f02d60da47db80430be22e2c44d892111a61a8c288849900a23fb41d383a507163c446a4886505ae4022028c38112ea2dfc6598ca3045a0eac64482d905a6428a027c03511ba013c02882851105014642288290016006405a889b01362f345e7882f1fda24841d386a31c49013e4228163006a2374414855f0aa2069400581a300320ea41b28367118217c405a8b8b11361fe4469809b0de60a4c70f8e151c36385c11682d50e7900de414855f0aa217bc48180370d46248402188451faa02745e68e1f105e1efc1b3889a808705ac1b4882e806f20a42a385510abe17bc2778279034e068c01b816b06d2) (ReplayFast.packedGroup 6 0xc243f142ab80fa40fc02f819485531a8c52442a78d46267a128c25104aa15f490942a3850a1cca14bc011000a04a214ac0ad00250a0e08a815a84e718741e341238b0a401c091426d8a9a156a07ac0f521fd09a6057900084cf1b9c4b0421189961b520ead0832531061e0ea81870c7a1c147e2854f0e521d242fd821083ab0de41838135030e1c143818fc50e521ce43a481d484c7052442880ff203909661bd83751675093e309864b0f3a093a07ac7cb04b100a601480bd15ce03d41308999177e1d243fd8cf316e903d64cc827f06ee0d5c2f68b5d1672032403b846d060e03d2130c6a516e903f607e82ea84bb03f458741cd81fa073212cc0fd0f29093e07e8796849b03f435b424581fa1af206cc0fd0d7101fe112805280e70dbc0f9402981b200a45a8404ba2960512014c24d13f202f44cc807f0052035406b85a11486031c02583131ca601cc38086e717be05440aa8e391b46025600d903e80e7293c8308ae88097051c1278e388053266403f86b10a02148482a84511ea20b3c2d78a93245a43c42eb85d5005209742d4402981aa266404b809b012a111455e8f51071a19e41b3872d04b200a404188bd009601cc550887480ff1ac44cc88a52156189412280670976034c06b85a1024e001c739807d00fe01dc6ea424d933227e405e824d04c6290c5ba826115cd098e5b385211ea226642c2825d8de63f14521851d052e418c566424d849a1a844cc89f9017a0e2c45290ab0c4a12ec12e809d16cd0976093825d0bea02ec70f8e11021e244a12ec367245e0ecc43782852136049c0868e10849b26644fc80bd15ce0974130824d1485098616e870103462d9a12ec9f9017a266457386b1049a290c0628b7508a20b3c2908f5101aa38ec127c1351671093635886250976049c73c8249821e044458942458a423d444528be7215508e603b8a60846f044481642358dc216a206cc0d916a202f40f189991486035406b85a10b7507be14281ee84633314527422da3de1aec80e422986da07ca06cc0bd00b62d4205ecb73133211bc06c86a906ae26642778ae70a1e02f206cc0d916a1085e1be8a0e842b025c1e48424842318dc139420d84fe0ddc1108b8d0f9902d614080b483f71aa45a840d981b22dca0fcc7270ef633ca06cc1f901b206440fd420b999a0b8462a82a283f73d2c5738b3913f20d8c10589f902c60df40fd8b190de60a4c39e822115161cb455e420b8d5a18920fdcb191fb627e206cc999024a13bc57380d916e904963518b7481ef11bc09240f181ee098c07841f9933207e40fd8b4f1482073c1bc8b1701161a84103ccef105907ee4cc84ef1486235c5a881f996e626640fc8a43040e2b9c0fd872d151507ee4cc819d0e0a1b9455e827d10a62d9c0fd9000840f2b9c277819d13f21c04373929912ca2af458c836704070e34356926283ff0a6c43841f994862dd435181f883f7025c40241f9802a2b9a0c8c6ad0321078e90e920f0a0605ac33c852120aa1144886808f03c649ac27341f38a0641940be8041011b0e3c073808d21a907be1c48311109107b638087030da61ce456a41eb8f66418a0f3c2ed020601b40a441e588ce1814483416789fa1bcc3f6835f125d0476276924e822f1ac491740fd822e03f408e84f102c60efc1de8167231907262c583d4822f047435181171245059e287811c822f079c08e89110a1a059c31e81c910ce045c0f241c9823a14341df83bb0391059e08e89110a1a079c350861102ce219a0f3c6a101fa04742788163077e0ef446a8efd0d06142c266870910ce418445741e581fa13f40b183bf07760ef484641e184da20b20e4c13d173e0ed425c40af815602bc00941ab8c0a201a0d3c4f5092d067e1ba87e2832732f480040fd81fa24420b4c7a302d1059e1df83bb02cd05a6237852a823f0da463040fd908e047428681a7035604dc09c811f03260ee41df83bd09de1aa41ab918d02d203f464581510946309a0c9c12f10b6231c872838f11c6064c35184ef077e0eec1de918d12e632420b4c3bf077a1f8c194918c823f0da409b812f023e05f4283819f10c1047e097813702d20da408f804110c205fc1c5800a82d304bc09b81c9027214340b48e3d10cd05a61dd83bd0182078402c882108de05a425f41e1825e0044035806903c204a436c88cc83c30ee41dd81e083930ee41dd88670716064c8728197099e45040e4805900d607862518f1283931a8c48741a7823a07840d388470392219c0f286a3124507963508190834f078408e81c9034d075619182e2834f0eec1df850d096a1b0c3d281d50a1a0eec42d84ef0d46069c471818d1921078608e83bb077e143425a86c30f4a13bc29641d589de1aa429641c98a1a059427781a6838b1acc04541ab891a03f2032c065235a41ca07ec0fd0979067e1c5800b22810646312822882d31ddc22d411d81fa247208bc12f21c903f608e81ab01fa05a408b8917108611441c6819e822f05a407e81ef023a07841dd83bd022e064441880c7026e0cd208bc1ef022e04720cfc66324b505a60e281e109ee0ee41df819f02d1071608881e082d307140b4811d01fa245c82a85fb03de1de41dd83bd08ba1474060917d10c507160b4811d01fa245c82a85fb02c607bc0f083bf07760ef43f9877908b105a60b48519026e078427b8163034d))) (q (q (ReplayFast.packedGroup 6 0x2e406784ed0a1a048c4e584ed0a1a14b43d1829b06d60c3c438412385360b4429683770f463f24152822b07b214b43d186e706d60d547d687e3020e0c0416281b30771033e4fd84670536033c5b6830f0c72258c54640b9817213b4286852d0f461b9c5908fdb140102e62768b1b13f610d44b240b596360d6c4fd404781e2048c0eb824d008e13b423a80b503c9011e276847500520b8c32286c7005213b423a83e301721eb4364824305c618f41878a1b171204fc0a08295008d093607881d701721e8c3738cfb1392090e05c87ad0d922efa0ebc0f109da1edc3d18fc924b203c40eb81e583ca2a6211fd259152d075e09180f103ae13b411f8a6d0f6e19143d686c904aa1b1c129423f89da095c11f8173079d08fe28884ed16720c1c11f874b0ea21dd4297840d13f1075e078812309da00a40eb87b70f5a1b243d18fc914da18f4250837b0a22090c126407f80fe2e220ebc4ed0f6e1eb436487a31f920dec28883570476075c18b87e304f2176c31183011b3e174c4db40478f6e1e8c7e48a6d0c7a0dec288823b04f2011a12bc7510eea1eda12ac2790475094e27687b70f4629b4322837b0a22093e7e48357062e1a1c3f186230bb60c042e98d9f1361093614d87b70f463f241bd851106ae0c5c3f186230602258c4a3424385360dac1ca8357206a0c5c34387e304f2188c2ed8301008e258c163825304862e84504404786d60d5c18b86870fc6188c2ed83012492005c12b80470676413c03691c0847f0dec1e9412381e213b40918a6d0c7e190c27687b70f5a1b2416a87a31f92149c1ab81d70d0a22fc2ee85e3049a1f5c38e862e8247119c28884ed05c614bc483859b0f461eb47e486c905aa22e41ab86ed0d0e093c34240f181e20ae44c540f181e200a4091899f0a1a11d42474123824608fc548838b050a12aa11fc23f02e6108c524423f83de2a42091c99f08ea13b4014850d0a561e8c3738585140103c609180f08473191492541b599e625b2091c123036a11d42768511200a113c54c41b5824600a427685110a5a1e843fd881d0d8e0da49188279050a06d41b49231245e0c4c0b5829b047e26ba0dac4ed089e11d427685110a5a1e9c37287a31f92149c23d80d71e5a0d1c326809704720092091c4ed089e25b2078c0f10a2213b429687a31f92048c23a840d24b224aa091c02909da144429687a10ff620740788123036a40144df41b589da144429681a383461e8a091c4ed0a5a1e8c373843b200a1264252892a81e300a40788475075e24ca078c0290a2213b429487a10ff62074078898502461f3a078c2550a2213b429484ad024603c418987a30dce0d9c1c5816d0536303c66680370bde2e240a0813f036a0a141da41b584a62e841b98bc90b1903c627689c90626144429487a70dca1e8c7e486e70f421fec1b3838b070a3fc434883a50c7a176c1da8285036a27bc04b807701e109561b3851109da14a43d189330fb20c4c0ff897a836b095c12a8341044a06d402982f8895b00a427684a11352048c4a044ab863a212222cc45909561d02250c38713d50ebe1d7868c853b0e0c4f541678e92059c14e449f8612127a1d5c35509e2144c1bc852d0fc60eac611449f860e2bc2141c30505051266495896512a912563518ac0892317a450a448fa00a2b02051c927014624da246c3dd200a2aba244c107249110763d087a31f8a1b9c831841c890b259457c44838d462bba238c46720a51176237832888b71624093445589de113e30285f6887b0324945443ba00a255a04fc09f12d110d62879007023910c63028a48885f496450a4425a4b22a6a211c4ed208e1f3a20fc2f906620ec220ec7cf09f62aaa20dca1509f626a2201c27d15810f068238ad081db331c07643ab82a2236a170c3ab05c10b8e35382e2877f0efc1e040ed88ce03b2169c46f16a90b0616082d281cf0e3c07343e987020fa2096c3110259080e1b2820284cb0c0c13242df86aa0b7a12ec59f04b90fa609c8bb683af1a8c0eb43e38a3220f21efc10f20590ebe1b183af0f450f762338b48849f17742f1824e87b326e44e089e313b2340c0d9831b05360dac53d41e589da07921e9c35707390f461b58266879f1bb43e743c986ee09ec14e439b82222bfa1a9c35307350f1628780ed0d8a1e9c29443c195ae09f455743bf937a0a0454c42e192de032c4a142679f92099a15fc2bf0ced099e91e826681db143c91b40e5948e0b8407680e51b490abe1578fb8877b13bc82343bb899e437a16ed0f105b90ee643889b8876b26dc2c28a8485bb0b7430443ab818e032450e43a98d462a421d3c1531b510e96497868706ba275a192c32514350e8e2a4918686e70d041128cd68693485412a40b7816e1d6a1a3ca5f1152295a194c5130f920672192c0f7149108fe0008367047e47ca191c6a913150c4635486a316ad0bfe56b819d14650bbe4f4884f16990bb65938b2507962c8a175c52708f611c479942e984fe298a173c27925150b9613f88b085c714445ac42e19ebe39440718de6827704ec498810f12ed0b761138256808f095c12a80470b190b662ea809308290b5e8fb829b05fd0b561bd8ad285a7000469542cf9c0a14ec4768f7485870c1c1848af881f3045407c42bf8a9218ea15ec35112490a56054829485770c1c3f142b98a4e11d43598be08563) (ReplayFast.packedGroup 6 0x15e403c41a3827204dc515411f95e20ef4510404f823e056c02781fb0052143400e84ef034608fc1098357037a41620d1c11f034507ee08f801d00522dec3d686c903f62d2211cc4ef15b507ee588882d037b0ddc56f411f82b63d2c02740b58d5a40f42eb80b4809f13bc00e815b009e2d9c08f824c809f00744f884ef003a056c11c8b67180a09540fd87a3009e2d243d686c9156e0f2456f404f8536013c1b581bc83f713bc00e8b67180a1e8c37381fa84ab13bc00e823916ce093660287a11f8a28ec6d08b48847f194c5e285f30b660a6c0b68391214908e600e8b6703fe0c2c14d836509de30143d1887113e107fe277801d16ce30143d186e709de27c40fdc9651621056e00e815b16d506de28883810c8a03b42608716834700745a44175870e08fa0b0c6a1245d056e277801d0d46113c56f41258c4601fa091c01d16cd03b640e81390471011e18781fe803b011c354801c80ab0c1c37e401d808e0074076812507ba07ec02a8aaf0bd205cc3508527025a1a0c3e781390c2218f428680bf0a4a19e40b684ed0a561e843d187890ede3f7425b8b4d099211fc283842709ce025c16c89fe80ab011c07681fb024a05cc3508527025a007434187cf027202fc30885af0c7a1434292867902da13b41b7832308ea14ac3d087a30f4a1e243b786ef1fba12dc5a684c908fe277c28384e725360b64021805507d619840db8123020e1ee40b0815b06020862092c0ed008e13b40fd850d13d2049455784fb0dce1e8c1264125808e1a8400e80ed0a4e04b4308863d03f61a0c4f48b2b027204941778b4d0de61e2451a41258d42149c0968683165607ec09c8175160a14342768639049a1e8c3738bdf020e18344ef40ed803a011c07681910d42354c18e83a881db049400e80470d42068c12a84670a1a13b429587a1201e03b405f425593f2157455e41a388ee149c05e850d024a13b429587a30dce1cb41da8950824b011c12b81250a1a13b41538475034614aa126c3dd0a5500760238255003a0b0451981fb026e1a84276824d16560dfc1ee862885830b0452182c30bea011c35082c3142a17a492e81470d8e04e475842c38e5a2842160c4ed0a4e02f423b81370a2614ac31487a107063f144b382b982be25b2126c653207a0934011401d84aa0074519804704aa00740fd813709da0f74314838315ad007615c85f5008e00a428684ed003a11c420d401d8052119c350801c849b17ec126401d89da1434295841d0ca640f42fd82030a1a0b044df824d00390b06276852b0f461b9c3ec84fb15490ae602380290d422bd410182b91352289410b8a2c857313b409b84670c520e0c1bf8ad08507043c1b8425986ca48ba12ac04704aa049212bc6a314010956154813709da119c3148383070e2bba129c26b1d65093e1c68653245e0c4c820424d82ca1434276840b08ce14ac3d0900f08b1092609c8137144d091e09c86451fb9090e8018fdc847f19141db42258c5a28c203fc36b02da0e3c187829b24923ecc1638ccd181e0b0401b807e842f04e40bac30502e903b62fd80ec80bb1d443ba8c050051011e02e80470d12149c23d84771e6619cc33786670cbe3c1c7948f2f00460c1c30985950c921e743e0824684270efc63241d7861a49220dfc377105902d654986090b66174202ec04700ba02d4276802908ea143429587a1201e23bc2fd80290a1a331c22f411d8272085a00cc225003218d205ac05d016a00a451984ed08ea143429587a11f8a417205ac04708ea149c3568be080bb02d402e84ed16a2143429687a31f92496455740b5816a06fc02e81d7023a143424641bf80ba075c5a8811d808e064408e84ed0a1a14b43d18fc9085e0a74233900515310476287811d0f421e8c7e28fc9047e418421740f18492274c08a89f280bb03c402e80b5008e13b44be904717d224ea067c673042502d6101804680bb03c402384ed037e02d41b789990a1a14b43d286ef12fa25c409c9047050624ec4c483930a4a017205ac4ed016a143429687a30dce033a0dfc0f1008e06fc4cc84ed0322143429687a11f8a24e414e872d126906fe023899909da143429687a30dce25ec7ed872d125106f67e486e713e9014e14e8a32809f06cc33c836b174208941c8829b02da33340df81bd009e014c5e282d707d5085614e896c816b13b421a80b481e3011c10a865301e22f142fd804709da0f748be80c1078903c60788998842b011c0f2c72d12a1075e27689990a1a14b43d186e7019e011c35682ea81e313b4519829d15ad033e5828fdb13d102d64f389651601011e05a80f1019e11d425f87ad0d921e8c7e48047177e109205ac0f1019e11d425f87ad0d9202d40b983cf016a0dbc07880cf005211d425f87ad0d921e8c3c084ed008e075c4538bbf14ca02e457241d781e2011c0eb83091641075e0788047019e11d425f87ad0d920c8413f8aee8247141c0c082150951033e023899e81730a6c18681b3058a24044b140b5808e280402380f1016a2dd4276850d0a5a1e8c373804709f62b0205ac4ed017202d45ba850d019e272c1aa8fab0a5a1eb436487a3073a41641838279049d033e28680cf06aa2802067c52d0f5a1b241bb839d060e2d0205ac2c3016a143429687a30dce033c1ba848513c5033e29687ad0d9220b43f1835513b102d612c80b48173)) (q (ReplayFast.packedGroup 6 0x3f143c481ff030a259a13bc3731459032e350903d0bf62bd47a589c9137e26a411087b10706418406582790e0a1884394827686e713c41b94399936e13c43e28a1087232b4410bc21713910e162788ad106e602e21c0c3311c390c0e1cd8079821e04544f2402b973e04f40b2835100560c0c149807886e704e40c44371899e05fa15ec52505790d3e2188a1a868f181456b434186f20e62076c51701d9089627a8224865b0de419642398d5208e20f6c0b9158d01e61be81ec806700cc03c40e981d23b9219dc2930f9d0cb61c3838315b10c5e149832d173d07560ea8bb0830b061422984b4813f027c4d28a1286173da42588f7085df130482842eb8a62181a15bd07d056d009e1528026857719ac165426782a20e9a0dcc1b9138d089e36f81d880a715342a4865a804f00640298029004e080c15482a7036f13bc11f4027805202e415d8053003202e40db802708aa2922013c3650cf2009a0dbc053003200a41018a2d036e2922029c02901720064113805304b60e0c354825b0e621c043738137003a099c4f482ef0c722f7c083860d14f9099e3c0825b02ca143445380b30a122ca427781070c52118c5a684810fe6125c204924680a7014c14182bb06ee13bc60287ad0d9240d44d4827904cd014e277805285073edc00e4227805202e400c822704b60e0c09b86a904b613bc1418628844f13bc14e8226857713bc14e4227844e30143d686c9206a28ca151c46f050313bc194426786d60d5c3d187ad1016099a12dc6a91465089e519827b142902d62378940804f1c8c7a885f3016a1374013420b89de2e0205ccac90416089c05c423f80ba4172113c2030905082e05c80190406286c27790470a2613bc29687a11f8a2bbc1c387171f0218f4097858915a102e605c81698d522b5a05cc0190172286c56b83ab139102e602780b90a4e3edc109828b13b902e600c84ef1436144c29687a11f8a0f04391812f0a662b5a02ec6ff01e9006600c8ac900ba0064113815b090625b40b4836504b600a410587a10f461fec3c080b9008e08fa05cc9cb036e13bc4e1807f135a18e405c89c484b7272427883a10f461b9c94c8a9882d3229c151816900522b8c350828116f1089e101805c841727243468ae680bb006402e8ad682d30aec028412583ba096a04ec09d01362a7a00cc1690032049418583670a4a3d4482f86ad1be214941c9867902da2f44113820a82d300644bd801900ba04941758527017a275c55284f10a1a4a6437381688617006402e8b0485d7064458242e3a15e0a5c69e4125803209c4092897a84e31a8c59041d384fa2a920e5c7d3236d03de1f08461106a17ec26481d31789006600c820301ed006607b8525072601740b6917d21ca35045fd80c118aa187c3508149003217cc15e8213039617ec138872b0eea19a44c5428388d62d1207bc28300ba03dc350862500ba0a0c18880f785c60bac07b898a85d72d5c171c04f05c60bac453805100520aec67980f710021b0c3e782f5848e265a175c2e301ee24ca171c04f06320e2c5008849200209e404b899f08de10f215dc38b0616251494842a387163edc4da8c19051109de0e5827685070a0c15382830fbe1a84188849505460ea2141c283133e0e1430284f116aa4122141c4f107421e8c7e486e701ee1f7c56083630b522f7c3428687012e041c31185db172e2a42140c7a10ff608fe577881d15a108f673c84931e35052e2588f26824b03dc59040f588de1a6202ec2bb0d5213bc293804f00ba25b4564830f01ea02f42928653047e1c8c2f9850d180a0a0c54c813f00da1e8c94787811f92272411c831710e60db4284814b015e176c3118ae30502492202ec3570d5213bc293837700ba25ec05e850d180a1e8c82c8fc9137a049418b405d8d5213bc02e40f58d52013c20b84ef0a4e0c3c14d80bd180a1e8c37387811f9208e418b85db0c4615c403f80f506f62a6c5328b9b134e272c439836d047a142400b890d15ca4924057828188261204083887f088903d628683570d5213bc82c8d8305021c5c7de88890c8618fc2e780f485771aa427782bb130a2b4402ec05d177d0aee29380bd0a1a0dd41ab86a909de0aea16cc37911f506c627e81b0838743140e142d7a1e215247fa424f8d5a093a132c13504c90b5607f908a85a3091c3c88692848f145c12342c586620bd2121c51707d2191409c82428587175422241c3911e070c22242c1a4be42f215ec39117590a0e1c8903923822d8c34f42558842106439f424d844209ec7e741ff8a2a49fa0cfc39323fa194c0cf41fb8bda067a0e3c6a5002906f606088a4833f1aac05f8503038d00760cf804f02b600740fd8b35037a064451d834f1f8a1e84289847709de14aa0fdc01d009e06f40cf816186d205820e3c525072619e40e3419f809e00740cf81bd8d522d220cfc15b0406007429380bd0a1a11dc58887d913e10626182812385062592027c12309de047c0278c050f5a1b2400e86ed1691013e00e804f1669047e08f820302b5047e014850d009e007408f818915e22bf42778357033d06260148b3502720c140c482bd0ea21dd45bd4189805213bc4c38c050f4a1bbc6918b42823f07fc0ad81910052013c0ad801d028e068c08f86ad03120c14766831d09de411c50641899456260427780c70311067e24f819e80f3) (ReplayFast.packedGroup 6 0x96a006c38b1b8200340cb412981520e2c21f914081670a541ca80b301ba11ec00e838b1a82149406b80191e59037623481e4818f0cc469d40bf820e05ca047c12909762c6458a808f1642145c24080c7144a04a405f805b160a1a940768af7071e07cc86a836f01822a941268ac8817f2c544eb81270222023c5908b190252031c5128523159202fc57b838f032e035c302915116160f8474940bf9592023c5908b190c0a0b42047c97b018e289409486ab017e1a0c1c986790a4643946a0861f01fe023c4eb8111161a2c2c03b8da8811f148c281818f01ba023c80e42378a3204dc11b40c7818e2c141bc81c513ae2c6409487310e021b9c6b4877c818f031c4bd401980324212138c0190a09073e00c81ce84b700644c14257803225aa127c0191231091e00c8990847f0064567423980322cfa119c0191329087e00c8ae0842f00645514215803225e2108c01912b9082e00c8aa883ff006455c41f98032253a0f2c01916d1075600c8b3c83a700644ce40c780322c740e98b2120aa17ec0638aa5112e0a1453840c7838a275c27e8f910de6403c0638b1908c22c2a0e9c019163a0e1c0e289d717b61c043738bdf02221df20e2c1d316422c640ea81c50d4a2c120e2c01903a62c841c38b190e621c0c36181c5163a0da49178af7048e1df20eac1c503a62c846758af703aa497458241c5838a2c140eac1d3164225ec16d8ac8830f0c1c09a837904fe03140c341d392f6006458e81e3160a17b457b8307026a0d5c1bc8ac904fe03146508340838b00643588b1c83872d143528b60836f19ec33e801e833b14542408ac2823f006408f8ace8327160c2dc41738a062e120b4c01913f9059600c81c482c310cc8f7408b8032022a0adc019157d04f61f285ab03fd04a600c8b1c8247459c0cb832f1835047e00c8b3f03f22cca08dc019151d03d63528a488197006452240b98032266a05ac27f06ee2fc45d840a780322baa027c01916dd009e00c8b76803b2d4c00cc0a70a2202d400c801d0246047c05a8029003200740538327009e2b44065846f017202d4013815b00320a9409e8369023614247ff80af012e007494880f5246102e602780b50032029c2888ad706f613bc05c411f809e2722065c04f12d9029e053804f89de007422780b50032013c0948028809f013c013815b023e3edc800809709de009c20180ca823f13bc01380b50032007408f81bf0ea21dd46028b74827b0e2c2848369200245043cf82e28253009c00e886b1401048e278928d1fb502e61a880b8823f009c5ab40b9803a0ac205ac027003a02d419280b881f30d4417240b9928202d600e80b50416029c15180b592da007400a804e814f009c577404f933e009e0278019004e289400e8027009e02e4277829d1631013e05a8309023e4394097804f09e2048a027c0a7023e14941c980b5003a013c5378cbd003a013c29380f9043e0b4c2ed84bf0f463f2411c40f9803a03e44fb411f803a047c4358028823f02d40538029003a0d2c4d440a7805202d41418309003a13bc0538c050f5a1b241098320816b047c05380290a1a00744c58ad70cd21e848078789016a2d1208fc0a70052262c0db8a3281ef040409440f581820b9a05ac0c901ed029e014801d014e0064277838d023e14940c9886b180a1e8439b86ad0d0637c431e89c9023a1f3a053c02909de029c356823f003a149c06a815f016a11f472a40a789de007410a8940803b03d4053801d0032096a07ac0f508de029c19140f5814e0c8c00e84ef065202e2053c0a70d4203d409e8625055104f607a82a709de007422e80b881eb080c053c0a7003a006451240a7803a09c4053872d14e1029e00e80b9003a09c4014813d01ea144c350819d018a074c7e280a70f4217ec2ab846f0c7a0bbc295413d803a2a9207ac97b003b007407a8310825704544fb40f5803a0a9c237801d01ea1a84095831d1aa60aa42418281054d04ae00e83a881eb0074241801d054e095c35083a9214e1f7c24a40cb900a4a2407a405d99a21d6a00ec01d00ba00a435086110c7a1a0c1918169019609fc0d78772819700740b4801d00ba00a435086110c7a1a0c1918b2b02720c141be8a0f0e761bc46918b4480bb007427786a90646017417f401d803a06443508683019600a439689b706e629da065c6a1003a02fc2fd8683032200a4095835d01960a4c10b837d06e611bc10889be825724cc1b9898481972aac3e787df15a10076065817302c21f3c00e872d00520794508846f027a0dfc2778628814f06740628383058100760b081e5019600a40b987cf02ca0c741448301028e0a9400e80d502be04ac284813d117638cc31e8df1014e136416b81c31c6e38c41198a5482cb051c06a815f02721e6a0b0c1610197032c014872d0d422bd41cc8390819700a40f284ef0196059413b89a882cb07544df8165139107563e283848197079415280cb049e03540af810f0036430c7164165833a1c041c1816503aa0cec4ea42bf80c205120f2c1e512da25044cc895f04420e0c1ac86a1062e0afc4c2431782ca0c5a15fc96d12be250481e85fb0f6209e4908427d8df60a22095ca0501aa281c149837d027213bc501835d019203d41108bf902550846064822104fa084426341ff87ca48b42aa82be830b0d8c09b8163090204446b1902d0de6)))) (q (q (q (ReplayFast.packedGroup 6 0x267c4cc86a10976265c2408993033e24cc4c783cb035100de05c80370e963f2404c808f115204fa04cc0370e963f2437387490ff604444af81251266058c27e85a917be1ebc49780a1013208bc2b8835f0bbe1d243fd874b017e262c1ab802b128202e44b6828b06ee33cc369899f01f618542f686ab0fa226140e68f48824b02e401581251281044601b874b0056250405c836b0222261411480471265044601b87490ff600ac4a080b9022224cc092c11f036a267a088c0bf13160dd4088836b006e1d2c37387490ff602e401589410a460b7c2d48bdf0c46025c083860d133220744cf86ab07261a6c34e828d0ca20b72088c0370e963f2437380bf131604444998bdf0f5e041c311860d12a104460158941017208a40884037817e262c05c8037133e17b43768984806f02fc4c5835706f60e7401b8111860e261201bc0bf13160d5c1bd839d060208ec13c802b128202e4416808f12a208a449989990a2e00dc31e868f0ffe1fec1e8816712bd00de14d838f207207741098037181e06da05fc0bf011e00ac4a080b9215604bc25d8997133208943bf8789022102fe015894101c602e2015c0bf01722664092898b06961a944cf85ed130a00ac4b641259332146405f80b90252267c228863d03d60492094c999017e0e1c094893309fa4062094c999017e02e41b481290d4248bc4c28243027d04a605c8327130a045e1b48116817f02fc0474111833a263a05fc111131602e405f85ed133e1a9400a896c817f060c05c89850252267c3558147017d04a6088898b06ae1a9447f40bf933204dc088898b06f202e475c86a5133e17b425d8985132e0c1c11b8933017e062a090c259028d0446101899f070e147c18c80b90d6204a47c0870313321b0c088893324b648741c4812105ea2612088c0b9205a044409fc4bb132d04a609b8998824b17b44c2407f89fa0d6a01bc30d05360e3c0b6836b00fe33346078633006e0494446411f8a420e4c0fd8d4100a1033e55e815b09762acc55d80cf142a047c4df815b0252041c08a8173038904a628c81370902047c4df8129155e368438186c3096a1bbc380878102b20fcc0d3412982b61ac41b481e3245e2b040ba8aaa823f146427b8184819f056c25d8abb15662af408f89bf00162abc0768ac10bda439446880cf031a2aac1838b0d0de903b624086a5175603b404782290d8d047e0ad84bb15762acc088811f011e0d8c5ef86f30dee1fec37781290602257c03b8159025e04e48558aab155e17b45c48ac10c7a145c1bd86a50d1d04a60ad8523216604bc09c88411555047e0ad84bb157a050c55d40e38d62189206ec6ad004d00c601880a6813715240e84031850a09e40188a9920aa2bbc28d896d01ba05b429188a500160e2c65e8bfb018227240498163013613f45cd87e91c422f3c379844908d21d0456f847f0a02139a06ed05515de25b450d82b904ea1c043738b9b1392483c04b823108da2b72018c0dd15de29747a88ad1050a038c06e8aef05ae0e3454c896d1392026c52e8b9b0de63f146098a1b197a00c470f40e383c6035a06ec68901ad00c64b68aef03c629741428279006202ec2808aef071a443465e846301b900c652e828500621a840718a9908c617a429f850115bd00c654c8aef13921abc01840e3850a09e43408a9901ba27240de87e881bb25b454c89c90136057c11a40b3829a36c40aa8e58815b407c175405b892228ea02cc137027228b2006cc291726053c628400b80b200a402d80e30016096c12b86450c0a1a4c168880104661ce4453811d0429002e071838b00520164006863517f6142c097805b015a1a8400580b3047d002e05686a101c6002c02c802900b618144dd820b064e0b4410b88a701b9038e02d838b00b2003431a8bfb0a4a009a006c0e3001a002c872805900b608e411f820b13761a8404540e3a1ca00a402d813901ae006475940dd937607fa059c645064e20740f68801114e1b0c7ee821e815b016c045400d871638f406090e500160164014805b06d2096c108825703a6038c11086450d4249bc411400b80b20e2c1b4800b10de02b41b8819680173edc02c838b00b60da400583ad050a037431a81f900b60da408f80ff001a02cc1b8411f825242e2005cfb701ba0da41c580590016047c0018128823f0da41c5805900163edc02d8dc122fa133c8a080ff028209044da86a1023e02cc071c0590052016c12b80e303a61814453813e82830da41c5805900163704267914101fe136c8be83010052016c0b5834d052202cc00c802715da096a005c17f0016133c6a0413f85a208ca071c25b042a0c9c0e9405987160164872805b06d2038c7db813f0d42009c053815b137602e209fc27d0765038e02c80dd80b60e2c0cb83691c7a133c60d8fff18aa02cc05c4059828201646e084cf1ffe1d6c0a080591b82133c7ff813f052a09a42fa813f028209a402d80591b82133c7ff829504e2050402c813f04d2016c6e9847b1c923cac07180b880b304fc0a0826900b6016485c829521920c4c13885f51e16374c0aa8e7080b30c4c02d805903de046a02cc19106d20e2c1d886a102f2000c0bf84e902820164014813f04d2016c2fa82711c3e327c79580dd03a6084412382330a2e0d84240825482f3050409f826900b611ea005c17902fe40cc005411f823e) (ReplayFast.packedGroup 6 0x3d5c7ad813f1bcd06f678e8f15025a3ca20dace0b027e3e6a0d9c57d014506c60658f26835f0ab474c41ad80ee373a0d5c673031d069e7828f07029a37220d1ca73060a29a20cfcdf9023e38020cecf891f3204fc70441919e5205a478a41878436087486b91d9018f061c6e58dd1025a373201cc039007a031a0c6c2e914f9062e6d88189896237320c3c1871e2e04fc78f418782ae05a478940bb9e663c6c0ad811f01763cda0c2cf0d1baa054c759418384c22d420c0c4bb2489012e00d8cd10095032609c80c9142d05e603b8db081774054793405b8176016a0bbc143025a3e1a07ac0f514650096202802482eb101c012416987fe00920b3c3cd00490596239802482c71194012415f87fa00920adc3fb0049055e1fc8024829b0fdc012414387ea009209fc3f3004904b61f88024823f0fbc012411d8802009205cc29b0171046e2c0907482270c241838a66821712ec29c853523bd04260058117028d01de03b8024812711b4012405b8bea024c02d8e1e813f140400a409d813a027a07ec06118ae441c0a240f982123752040c00900220202061c0c3004903ce1a781370b4103b6519813716a103762c3907481970f8401240c382864a0c6f483f71ec102f644a8f4681730c3c7a340a381720092013c3cb004b009c05980a3004a27bc4278b5a814702f458580150de63f1401480a301c628da051cb9f0ac2028a05ec0150dee1e0c25d8b5d044a2d6a051c0a3165d029e358801480ab026c136865a804f009c5a24025804e00945a2404f9c82057c7524025802a002c0f1811701ae00940a38a291d65009e01389ef06aa005405385ed165e12ec5ad80550051009e56e80a7002a013c053801503f6009a053c0a716c102ce25d8014814f1a241ca81c3014e28dc0e38adc814f005425d8b5b16ba005456e835701da27bc0ef8d62814717b45b0409f925a40844e8409d813a1b6a007c3e50aaa154c0074093813e028c49f400f87ce003c008862a8117053413380b280ff39ac71684571ce5019e72f8e5d089a38aa027c04f005217b459786ab0c223edc08f863d011e3fac0d7404f86ae00a451b85ed165e0c1c1ca844705b1009e2f68b2f0d5628dc0c3802a803b06cc09f4019a1ca019c8be401582ce006406e81670d4200540ea809302ce00743568018803b05d40138019001605a40538cf30ffe1b9c7f3807e8033029c00e801904fe00aa00cc019003a08ac03f8351002a07541ba83050526093c05e81390056022c35080f9035e20dc3a5874d0ea2190432387350dde06c44728169009e0dbc28380cb014213e40f080f30ae2177407e86bf0236041c08581130302073404b8223081e030c35a411b856a232c0ab40cb80fe00540ea8139060a346c594401982ea007400a81d500fe056c13d8265019600641c9852506ea0c141a987490e4a1cdc05e811d0c7a2f142fd8ba92179006600e801503aa01fc13d822106a20c14013812d06a61d2400c826e8127032c67580bc80ff058c04740478126127200ac02b008e032c00a801d06f205d40b18207011d005602380cb0056022c356802702ea0052023c11b1e9600740538163011e05d41bb811b057a01fc2fd81690056029c0b1808f02ea06fc3a48029201e0c2428a80c90fb608340238fb702b5046e053816502d2009c0ba8163011e046c06b801919e63c3414c87fe82cb002c0b2802a82eb1a840b3c08b0055058e0e7802a82370c5408d4015802a029a087ceab029e39aa07dc0fb03462cc203cc30300f2273201bc08f021e00da0afc503035a30720a1cf631ed20fcc6f641419d0e0544768413f86d60a7c31982c6825f0d1c5ab412b89460b52094c32f19fd02e605c82cf0a760f0a092c8ab00190446757814f1cdd0426759814f1ce503ee0d18135147102fe159808e81730b3c05c83fd07de37fa05ccdf707ee3dda05ac4d122d102860f28047169202845b580b506ca2d9c05c8a3b0d6248bc59a817715bd02e605a80471692038c0f240b583ca02d40238b49025e42ac51d813716cd02d60238b4903ca1ac40508b6b016a28ec28f8387011e011c5a483df13e20da47c087030e722d9c0508b6b008e2d241f4922f166902d604781e5008e2d2400589f11fce1bdc3c184bb16ca08945b340a18142023c0238b4903ca02d4855812f03c627c427e80b903122cd205cc04716923d2c05ac1e5008e2d240f189f108a218f451d80a1011e3f9c37987370eaa17b459a40a1808e080c5a44047816a023c02389f101422dac05c88a716c9028656f804713e200ac0f281fb0bda1aac0508a3a81732d9c56f804713e200ac0f282db01da28ea05ac02b15be2d9c0f2804713e20c241a880b5147607ec5b585170d4a06aa050c1871669011e0f28b67008e028451d8379046e487a023c02b03ca1aac02340a180560284023cb6b008e09fc56f404794fe023c015837b0d4a13f457d8ab706d62d9c1aa839f0b461d2c3228047166902865b381e50bda184459a863d06ea04e4050808f09fa0422050c1e50bda2cd401583070cb22adc1aa8b67027242cc5b286391596041c3068a8481330f9491685b1012100de095808e805702e40158941017e262c01b86a5133e26641c985ed0cf2148c25d917d21ca265c060812f01321404470898f0656118c1f084090669026605c802b128202fc4c580370d4a)) (q (ReplayFast.packedGroup 6 0xf1c057821d087203140a3421d82da051a10bd1510379067e0cf821683c308740f08169023a3b4202ac0551b6907960c8811d03c9090e0a681571db1036612280d90486053470642459f4e3e6c0ab8e0a8487050c06c42419bda37ac0a18dee8473006c113c0c50181071611c81c483f7089c0fd42398472047c0ad8f6a847f3c0c08f8f0484770b24165836b112508e67b281431ec108de1dd8235813e0302113c227023e057c6f142279bc205347a940cd815a03248e884a3086610a4066822883db02b406483d707aa001c2a6854b0c4e105411440cd809204043f58d568113022406641d9816606ca0d0c3e707ca0044526419f833e050c0ad8e84833f3a3c08f8e88833b07b46d64133833a067c0af814d1ef904c60ab81431b5903667d0811d1c05018e0318876819b03340988133044d03360d0824501b21c7c36e81d9026a0332119c3c7045108c67378e6b025a39a2117d109035508b605984e109be042c1e3808a84570cf41a1816d0cc241b40a3422989ce000619b800084433ab41108eaa8447009c5154221823e3aa20bbc1770442056c08f8f9e84433dec0a18f8e842f085c74b421f9d9e050c769421d9b7236d40ad8dba82ef3e940bb8f96843725cc08c4193874617d46978193041e094210bce8d025a3a1a10ac6fb07123efa0d7c2af035d0846049802a841b027c0b88fe8802b083400a41f983f2005204dc09b002906060c080148213042400a40fd81fa0052085c10b002907ce806801483c745e400a409981320052071c0e30029045e08b8014816b02d400a41d38fde00520b9c173002907361168014837f078c00a408d811a0052048c091002906d64708014831f063c00a41ab8a9e0052073c0e7002906a68fe80148347114400a407180e200520ccd21d002905fe855801482fb229400a4149a0ca005209fd20f0029048e86a80148233459c00a40ffa182005207bd01d002903be0cc801481cb415400a40d38a6e0052064c535002903162918014818314fc00a40ad8a720052054c5030029015e00a85010b4e460c29886088083005428085a70159000600a8001008212ec0938037185500060208001068a0b3400a84bb1f76441401580771729010600a853d067e02a493184d302fa0464062805702fe010433c80c10305031600a84db067e07cc0cb8d410291030602b8679005603d403b80c1207e2e52054c015097602a2060c13718a502a6269817d052e0f9c00a84d302fe058419f817d008214f48578297220a02a41d9800b801600aa054c0c70cfa0cfc1a284df0cc219d401082f9022602a205ec4e7093a03da057c01500ae1a8436040ab805629ac07240a99a422e8c09f8d1c81431e1c00a40979da23b540968ed880e7193c58f4055823e36da005c27900ee005490780970052002c09b80730062020c0848db08017005490e920f03c601dc0058055022e00a40a380a100b21ac46e140a1828e00a402091b701ae0d3c3588e5701923b7a02ac01501420a14014921d241e01040f1807706d2002c35086fb021201643638055236e035c1a78e3909760b841688a3e80ab0164054865d00aa36fc33f8dbc8153353452440a180162842039c0c501de2ec2037c481035101ae050802a80bf074c0da40519f764412027ceab1d5e04b475440478eb623a201dd0d70399000e00a80031f6e142401d80470f3e41940be80ab00e20ce40398051009e063c0d580bd00de459c035805e80df01bc02f404f80063edc039805100161424023817d0f3e41940558631050e01c41c9803b086614f4054916700de013a054c0030a123edc01d80470f3e4194055817d00e201cc02884330a7a002c3188287072601ac027407380061424023817d0f3e4194055821122ce034c25d8296808f000c291832f033235040238c55015d011e291832f032e000c0bd80ff00e6001c0234073865e06642918d4101a5000e0018014809f29ac0df400380e605cc08c822906da4194005803b0346085409182950152000c8b380c1042e3bd46e38153009d085e0c689508007002c001806d042e063410d8e431dda097c4a3421b9292252a10bc03b1b8e01dc015412380e608a41b6812320c9085623c81aa80e700ac00a807700e5068e005828c80e700ec005818d1b8e068c039828e82473ea4131812283470c7c6e481138226068a108c4bb215d048e2818523024501ee7a68ddf02ae3d3a023d065066e0cbc291850313fe40740b68071008e1faa02fc66f014500ee02f80610076151480e405f8a46459c0cb805f065e01ea106c501227d082e2f68014840f081c1058f9d023e3e8a105c15b025a3e4a103cf8d1ef2050c7c140a182ca02820efc1df1c0d07ee0fd8f54836b06d47c541df83be3e120ffc68b05c107ee6f2813f1eb107e6397854e83df372c0ad8dd083db36bc0a18daa83d707b40f5815f02b637ba0f6cf631bda05a47b641eb9bd204747b241e582be3c5a0f0ced902be3b4a0efc13f02be3e520d9c3e50a92126c1ed409b8882403404d826d08220f940d9801e83bb19d415d41d5827e3b520e9c1d3023e05346fd41d39c06057c7bf41d19bb63c6c09f8f26832306446e741cf865e40e20e6c6d907da17420dec1bd039a3c5c08f8f1e839b056c0a18f12838f3c14781812d1e1107167b68f63025a3da20e1d06b0ced03ae04180ea837f) (ReplayFast.packedGroup 6 0x3ae200cc98d0115005e0018001015a0324052800b016610a427380170012122c934861b0ced005e001800100160324056842909ce02cc0068015019a0f6c2a6848b002201f40454015800202b4064801b07b60f5c2a68429005d00360018001015a0324052800b016600341c78197024600540f68429048d005605987d317c5003600180c90166003400b8be2801b000c064801500160334059816101ee03840ec91d9000e003401687d3000602b405280b307b61d4c1eb86770852014c43490e50032187a016cfcb023203bc19c812910de34443188287022601ea00ac03f0555003600180a50166476410c800d023221bc0f4819c801b029405984e50cee1f4c3a94003800600340628015002f21bc3e98194802b02cc0058003002e00340628015015e07648ec800707b61d4c92283d70a920b2c016803b1a8204a4145802b155a03aa01dc07d029e044c80d8218805b15340628439078e122c62a8194802f031405791d90092129c35d83db248a153400b91dd0871005e04f913f00e20cbc6bf8149024d003600180b300190056059866f046a410a006c00d071e1f4c091400da48a0f5c073808d0029000e0598003006a0f6c2a68be301520734057800b03b200a4016865f01a600ec008807d002e1fc4006401783b202cc01a8be30ea6002c05781cd07b6153401d8017002202a42168087017a04c201dc03501521fac2458438806b011402480f68007001c01480af0016076405991d9005a19bc32f80d30cce0034095801b028e000c81f80b905960f6c1eb8219030e04ec2a6828b03ce0bc41e3824b041a01a406f400d8046003425882111e3900b60168045007e31a406f802a805b001c01481d901662f8c1eb809f036a00b400681b1006304dc07a402d81662f8c8ec8003039240fc10c400d9d563abc0a18eac8017002c41c816d028e31446148151190d002e0b7833d068605b405991d9000e082c006801b057e05145f1806d04320bdc32f800a801b082c41c833d0686001c38d82f90cbe00c4016800c8063076c005ca6b1961001e05980350366010c0058031000e00ec0f04043a02a00d201dc03102fe00a402c8035014e02cc01d813c806b002c018817f000e02cc02180a30cc204cc0148035008e016408b845a808f011c76881d51b71011e02a814d02be3b3a01ac0c3166e00d4023815500a900d60a980348087029c005803102fe001c05991d90086198488781dd03322cdc0148037008e01641c4841e808f39740a68da6808702cc8ec80a7001600c400381310092129c1ed86770086045c0df80528087049c84583651a2900d625881511b5500ce01a80431db6397c7688ee51dba184c2498032808700dc08f8e5a806b00dc72e400b81fe00d404180070166083c00580470472459402140478152011a005c00b0106083c059805122ca00c400380b3037641d40cf81c502a2050404b815b023e3b5a01ac0a7006200d40414043824e00dc0cf4035810a07d410f4031800e029c0598031012a03141c5808501820ec404f833101062c344c68fc1041e06f2018c109000e029c05980b5006a049c0c0809f018203140a3922f06ce012c04d80ab0885001e053808500620d9c0038288806300c405383b1245e0e2c0a34007806202cc053800722a2021402181e903ee19dc06381c90ea61f4c0be4043814e00c408480b3006a049c0038001015a032423c8043028e0854330821923b20872021c16d02fa0e2c5378c550656139c9348214806b029c0718120806311e405680b300b600c40df820301ca194469a812721e21cbc26a8367011641d402e84448063016c32e922d0cc205fc0538085015a02cc03f8083040207d40189081043e08e40218035008f06641b48297008d016e0bf80a7010a068c03f808303ea087c02d407f81ae061407981790055016e0d1847902fe029c0428001015a0324041820f03ea459401886770472010c01a816b033204fc215906b021500d6053808501060a1410780b300a200d2021c0d701aa071c0a88ea304a638ba01ac02900ba05fc2f280ad0192016c8b28239006a068c06b807e806b090401a8ff300fd00d6053905f01ca010c01a82c284831cbc07280528473029c059907521a615342a4872f0cee039432d405b9cb204dc02d421f858a1bea003c0c9207e2c34003801b07122fea10ec08b22a2031a0a0c19f0282054410f40d1819601dc6e6406980d20342098c1310171072600d814705e606763a98676829f09040a78f69023a3daa0a7c157029a3db2098c131166e053c0aa814d1d91066e6dd81431b7104c605c8241166e05446dd81431b6d02e60ce81311d1e053474b4087808a10b41ed88130a9a00ba001c0b3042e021c05c91d9000609340e486670ea6027c11c418180d61f82001c0030166085c8a88087017244f412740ab830210dc11c4003816602bc10b80870172087489e816b039a000c0cc80f71f6e006c15b83db0a9a0f1c21c80d3051e02aa05cd1d90256066c1b680b8849f0434837819c849b0c3c165424789ce09163fe82730ced04c60ce8131023a3a3210ec20b010d069e32286a5164d021e10e8087016a199c10e8087016a085c89e80b323b2051c0018673014e454409582cb0226069a10ec2170166027c43783d6810f087410b80b310de021a10ec217016601148f783db0a9a))) (q (q (ReplayFast.packedGroup 6 0x435c18c831d021a2a1c7168e111cc636a472c8e6902ce09ac06d8088802702cc00383e7000a0f942a483db000619d400e400f87ce0014007817102d605bc0928fbb0025001e0018675000e002c06388390199002e00180b301060c6c02340078006198c011866d000e002c041831b040a00a400c84b11cd63c8c05f8ee28033396475a80bf1d41002e00380030cc6008c33a80290316043c0ab8110800f000c33a80b30012031c00380ad019221bc0a383db07ae05b42a684290465001e01480b3000619d400480c702c203dc18783150196043473540038006001c00f80c70016002681f8009039603f2005c0b30016001c001801f018e014400c401f801602cc8b2915107ce3eec045401d993632340968169192645945c94019800e000c00f400b800e0064005816b003a05ec010842b005d00760058019014a05ac003800301660074215814906da04f402380c6804300640528007000602cc0b9813d003f071c01c8230803b0064064800b013e08a40038001014a02cc01d4007800e405400bc0270051001e00381cb0232001c00580830396008407e40078cc2006480a8029014a000c011800703a2025401640078cc200940488023202a00a400380330162009a003c007001600943308091005202cc10985d91f6e00ac07a803100ee063419685cb0b921cc400f8703003a1bbc0ae801702b100ce06a8e4103fe3bea013c0d10055009606b800b0032460c2d386610192029404f8003016606a41178609067a104494d8445045a122c008875a8033002c04f80190cde00940138227028d00862e485cb036e03140b6809f020a040c2438020804f000c00c90150cde0094013805f0186002c003820b006600f40fb804103f60e5c097802b0126077a01ec019006616b4001866f0016457411b40338032405401280330416000c00c866f004e017c0038a6a8067082c00180190cde0094330866b0016027c2e585c90456010401982b7007a0a8426b80c0807b009c0058007003e1764015828b186100ce0db800b013e02cc062838f00e60f1c243801e804f0064005800300c240fc58680830eb6006c1c781fd0b9617240f980730381009600c90150cc2000c0148027004a08fc18540278006006401e80830cc202cc0228047041200a480a866b004e00cc0a882111d1a12c474d40278006006401e800b0cc219bc02580410166011402380b1202a001c0c78b290086084c013404b80ae06aa023c2972209011600c8661007a020c2e485cb041202c480a866f0cd6002c0018007016606e40ee83331afe46dc02881a9023205ac1b680411786007c2ec8213004e00c405d404382a200c40798e9e807b000c00c90150186011c0a986610266062401440198006006410b804b03c1006600191650379002e001800b0086006402280ad007a4594025c1eb02a607bc6e74045801648b402280430032002c86b80b3009605b4062800e80970bec02c8b39026a290a018c0310305011600080ae80874544005403d8016409417e80b3015202b47dd81808033006480a800a8033002c00180b30032078406480ad00023144007403b8216040493481c280334594005c4790032000c0058220804f3b0c760811f1d7d00967658ec9023e3b1a005c03d08f200640218025004e002c014866f0cc2000c05981370272012c51f806f1346082c17d89ab0eb21a9402f400b804e009401e86610032000c05980290096002c5c48126804f00a405981370272009c0058223147d002e01e800308f2198400580c30266054c258806b1bf9002e01e80250cc219ac23c8019000e02cc022820900760cc4028806b04763b94005808e808b02040e9874700460ce4258823b02263c1201dc03d0412172c107802508f202dc0358349032603a40674027826e010c01e866108f2006400182fb004e031442040278cde02cc51f80270076017c0fe8a0c804b010c01e866f0cc219ac23c8019000602cc0c78029026e28fc012802701f600ec17d838100be23943ac92491441009601e866f08f2063c0598029026e28fc33080190006009407d84f50089009600186610052012c083866f031e02cc09b8a3f090216f427984970f0a1dac012807502c605d2025c04b09623d840a88e8480973d9c0a88e8a808b12042de82fb0702011424b87850ed600943ac80a0804b030c099815309620092022c1070141010e01e866f0cc219ac2de84790032001c0598043031e00a409b8249147e28bc1c08481004e13cc0228785044a125c2448a1e808b1dac49d816500ee05d2021c4790006001c0598043168e2d2c01381631e29010e00c8479007a010c025800701660112025c66b0006001c059810702a201e4061823b0672074a022c139018a21041768b27164a276c24084f30349010e00380ec807b11e400181bc807703ec10586a5147900e60a8804e803311e400c402f800202b406480a5016609141144019800600bc030903f01062c3427f875b007a006c1c780f7007606f43358661041e00640fe806b05ee3b940218039035e02747094043816600da01dc083000602cc0e2803b003200da01dce831cfe047c740402f80d606b401540198cc219ac0ee81d703e2073a00bc39700f100560cd8db6801b090c76b811d1da9002e0d78f6e8007002c0598003019a003400a8019002e046c045402d8296) (ReplayFast.packedGroup 3 0x69c5b840179d3a3a542258e988027184c1598067096204e473d8e931cfa0974748401182ee0acc0cf400f802e001e00080030ce619d40599165036602d40c881e300d5001600080030ce619d405980051e663cdc0ad811d1e3601946ed40058002000c33986751e663cdc0a18f268003000c33a800722a202cc8b283e7000a0f942a483db003e004405680c90002003c0d08013045210ac3f58fbb005219b404c821b0ce6006400e401f9d5e3aa40b48db0803b04dc0188a3f047a3d0a00cc00722a243b4059800322ca0f9c0028011015a0324000800f0342004c114842b0fd63eec07c83e50a920f6c2c8804d12e6)) (q (ReplayFast.packedGroup 2 0xc4c02c80f0801700dc0188c3f035100260068014800f001400080030cea02cc06e81bc800b0014003800f000600043368675001200fc0bb867f040d0026014800300c643a4331867500460004339866d0166020c004800b236e0c6c18a831d040a023c2e3801120ea159c2a4854b03f2181c0098017022a) (q (ReplayFast.packedGroup 1 0x7940f74007800a000400186730cea02cc00380a3248a10dc01a80c1018a000400186750146012405c80b323b219cc06c866d0cc6006c004800b0632) (ReplayFast.packedGroup 0 0x1000619d40598005000e126c92291650322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28657 : (runProg 6 (evenMask 217) (s28657,get4 s28657 0) p28657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h56 h62 h72 h76 h80 h87 h100 h103 h107 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28657 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1027,(R (R Z5189 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1837,(R (R Z6112 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u39 Z2803 39),Z6854,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4290 u20 20) u107 107),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1215,(R (R (R (R Z5378 u20 20) u56 56) u100 100) u120 120),Z1215,Z1215⟩,⟨(R u45 Z2084 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z3172 62),Z7239,(R u62 Z3172 62),(R u62 Z3172 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4604,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R Z5602 u107 107),Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z6460,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R (R Z7433 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z722,(R Z4840 u72 72),Z722,Z722⟩,⟨(R u29 Z1566 29),Z5902,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),Z6656,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3708,Z7742,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4023 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z5238,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6158,Z1940,Z1940⟩,⟨Z2942,(R (R Z6942 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z264,Z4366,Z264,Z264⟩,⟨(R u93 Z1293 93),Z5436,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2176 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3264,(R (R Z7293 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z504,(R (R Z4718 u56 56) u120 120),Z504,Z504⟩,⟨(R u29 Z1468 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z6500,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3506,(R (R Z7457 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5058,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1631 u16 16),Z5986,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2589 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3758,Z7786,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4156,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R Z5298 u107 107),Z1124,Z1124⟩,⟨Z1973,Z6204,Z1973,Z1973⟩,⟨Z3015,(R (R Z7070 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z300,(R (R Z4454 u56 56) u120 120),Z300,Z300⟩,⟨Z1350,(R (R Z5505 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u45 Z2298 45),Z6368,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3331,Z7334,Z3331,Z3331⟩⟩,⟨⟨Z555,(R (R (R Z4780 u56 56) u72 72) u120 120),Z555,Z555⟩,⟨(R u93 Z1493 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z6550,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3594,(R (R Z7486 u16 16) u80 80),Z3594,Z3594⟩⟩,⟨⟨Z930,Z5101,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6028,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6777,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4227,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,(R (R Z5335 u20 20) u87 87),Z1155,Z1155⟩,⟨(R u39 Z2002 39),Z6254,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7188 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z359,(R (R Z4540 u56 56) u120 120),Z359,Z359⟩,⟨Z1381,(R Z5567 u87 87),Z1381,Z1381⟩,⟨(R u109 Z2324 109),Z6420,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3393,(R (R Z7399 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z618,(R (R Z4814 u72 72) u87 87),Z618,Z618⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z5785 u56 56) u100 100) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2518 113),Z6588,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3642,Z7688,Z3642,Z3642⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5134 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u39 Z1770 39),Z6070,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2744,Z6819,Z2744,Z2744⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R Z5197 u20 20),Z1031,Z1031⟩,⟨Z1871,Z6124,Z1871,Z1871⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6861,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4313 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R Z5403 u20 20) u107 107),(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨(R u109 Z2116 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3211,Z7251,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z460 12),Z4619,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1425 12),(R Z5610 u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2364 109),Z6472,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3467,(R (R Z7438 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z746 u16 16),(R Z4852 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z5958,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z6664,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3716,Z7746,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4034 u56 56) u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),(R Z5248 u100 100),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1951,(R (R Z6174 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2956,Z7011,Z2956,Z2956⟩⟩,⟨⟨Z281,(R (R Z4382 u87 87) u100 100),Z281,Z281⟩,⟨Z1317,Z5449,Z1317,Z1317⟩,⟨Z2187,(R (R Z6340 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u62 Z3280 62),(R (R Z7297 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4752 u20 20) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1475 29),Z5658,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2456 u44 44),Z6516,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3540,(R (R Z7462 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5069 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1643,Z5994,Z1643,Z1643⟩,⟨(R u113 Z2603 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4176 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,(R (R Z5309 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u39 Z1980 39),Z6220,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z3021 u60 60),(R (R Z7077 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u39 Z310 39),Z4472,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1356,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1356,Z1356⟩,⟨(R u45 Z2306 45),Z6390,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4787 u20 20) u72 72),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u93 Z1497 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z6558,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,Z7577,Z3614,Z3614⟩⟩,⟨⟨Z934,(R (R (R Z5111 u56 56) u87 87) u120 120),Z934,Z934⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨(R u124 Z2663 124),(R (R Z6782 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4240 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1165,(R Z5341 u20 20),Z1165,Z1165⟩,⟨(R u39 Z2034 39),Z6262,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z3091 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z366,(R Z4564 u100 100),Z366,Z366⟩,⟨Z1394,(R (R Z5576 u87 87) u107 107),Z1394,Z1394⟩,⟨Z2329,Z6432,Z2329,Z2329⟩,⟨Z3399,(R (R Z7409 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4820 u72 72) u87 87) u107 107),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),Z6598,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3654,Z7697,Z3654,Z3654⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5144 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6086,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u62 Z2754 62),Z6829,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3983 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1035,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1035,Z1035⟩,⟨(R u109 Z1905 109),Z6132,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2893,(R (R Z6902 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1254,Z1254⟩,⟨Z2153,(R (R Z6313 u16 16) u80 80),Z2153,Z2153⟩,⟨(R Z3235 u61 61),Z7260,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4679 u56 56) u107 107) u120 120),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1444,(R (R Z5621 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u45 Z2385 45),Z6482,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3493,(R (R Z7443 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z767,(R Z4871 u72 72),Z767,Z767⟩,⟨(R u93 Z1592 93),Z5968,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,Z6674,Z2575,Z2575⟩,⟨Z3722,Z7770,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4047 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z5263,Z1107,Z1107⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨(R u124 Z2975 124),Z7054,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z292,(R (R (R Z4408 u56 56) u87 87) u120 120),Z292,Z292⟩,⟨Z1323,(R Z5464 u100 100),Z1323,Z1323⟩,⟨Z2209,(R (R Z6346 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z3309 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4761 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1485 93),(R Z5674 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6524,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3546,(R (R Z7466 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z907 u20 20),(R Z5076 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1655 u80 80),Z6010,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2613 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4198 u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R Z5318 u20 20),Z1142,Z1142⟩,⟨(R u39 Z1989 39),(R (R Z6234 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3030 124),Z7117,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4492 u107 107),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1360,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z6402,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z7354,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1501 29),(R (R (R Z5739 u56 56) u107 107) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),Z6568,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,Z7642,Z3618,Z3618⟩⟩,⟨⟨(R Z957 u20 20),Z5118,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R Z2705 u61 61),(R (R Z6787 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4256 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1171,Z1171⟩,⟨Z2041,Z6276,Z2041,Z2041⟩,⟨(R u124 Z3096 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4574 u56 56) u100 100) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1403,Z5589,Z1403,Z1403⟩,⟨(R u45 Z2333 45),Z6440,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3437,(R (R Z7421 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4827 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u126 126),(R (R Z5849 u56 56) u120 120),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2527 49),Z6612,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3674,Z7710,Z3674,Z3674⟩⟩,⟨⟨Z1019,(R (R Z5161 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1821,Z6094,Z1821,Z1821⟩,⟨(R (R Z2782 u120 120) u126 126),Z6838,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4010 u72 72) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1039,(R Z5230 u87 87),Z1039,Z1039⟩,⟨Z1928,Z6146,Z1928,Z1928⟩,⟨(R u113 Z2921 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z255,Z4336,Z255,Z255⟩,⟨(R u29 Z1267 29),(R (R (R Z5427 u56 56) u87 87) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2159 u44 44),(R (R Z6320 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3259,Z7269,Z3259,Z3259⟩⟩,⟨⟨Z491,(R (R Z4693 u56 56) u120 120),Z491,Z491⟩,⟨(R u124 Z1452 124),(R (R (R Z5639 u56 56) u107 107) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2395 45),Z6489,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3500,(R (R Z7451 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z4890 u56 56) u72 72) u107 107) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1627 u16 16),Z5976,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2579 49),Z6692,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3738,Z7774,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4136 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5279 u107 107),Z1114,Z1114⟩,⟨Z1968,Z6196,Z1968,Z1968⟩,⟨(R u124 Z2988 124),Z7064,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4445 u107 107),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,Z5489,Z1341,Z1341⟩,⟨Z2215,Z6358,Z2215,Z2215⟩,⟨Z3319,(R (R Z7306 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4770 u72 72) u87 87),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),(R (R (R Z5694 u56 56) u107 107) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2472 108),Z6536,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3575,(R (R Z7480 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z923,(R Z5087 u20 20),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6018,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),Z6771,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4207,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,(R (R Z5328 u20 20) u87 87),Z1146,Z1146⟩,⟨(R u39 Z1998 39),Z6244,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z3043,(R (R Z7173 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4510,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1369,(R Z5541 u87 87),Z1369,Z1369⟩,⟨(R u109 Z2319 109),Z6412,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,Z7371,Z3375,Z3375⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4803 u72 72) u100 100),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1505 29),(R (R (R Z5757 u56 56) u100 100) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),Z6580,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,Z7652,Z3633,Z3633⟩⟩,⟨⟨Z962,Z5126,Z962,Z962⟩,⟨(R Z1761 u100 100),Z6060,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2731,(R (R Z6791 u16 16) u80 80),Z2731,Z2731⟩,Z3843⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4266 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1201,(R (R Z5363 u20 20) u100 100),Z1201,Z1201⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),Z6288,(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7201 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4588 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z5597,Z1409,Z1409⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6452,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3455,(R (R Z7429 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z718 u80 80),(R Z4833 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),Z5874,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),Z6620,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3682,Z7736,Z3682,Z3682⟩⟩,⟨⟨Z1023,(R (R (R Z5179 u56 56) u107 107) u120 120),Z1023,Z1023⟩,⟨Z1828,Z6105,Z1828,Z1828⟩,⟨(R (R Z2786 u120 120) u126 126),Z6846,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,(R Z5193 u20 20),Z1028,Z1028⟩,⟨(R Z1840 u44 44),Z6114,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2805,Z6855,Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z4298 u20 20) u56 56) u120 120),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5381 u20 20) u100 100),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u45 Z2089 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7240,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4606 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5603,Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z6462,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3463,(R (R Z7434 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z724,(R Z4844 u72 72),Z724,Z724⟩,⟨(R u29 Z1567 29),Z5942,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),Z6658,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3710,Z7743,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4026 u72 72) u107 107),Z35,Z35⟩,⟨(R u29 Z1056 29),Z5242,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,Z6162,Z1943,Z1943⟩,⟨Z2946,(R (R Z6944 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z267,(R Z4374 u87 87),Z267,Z267⟩,⟨Z1304,Z5438,Z1304,Z1304⟩,⟨(R u108 Z2177 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 Z3267 62),(R (R Z7294 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4719 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5653 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),Z6502,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,(R (R Z7458 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5061,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1632 u16 16),Z5988,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2590 49),Z6744,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3759,Z7803,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4167 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R (R (R Z5299 u56 56) u107 107) u120 120),Z1127,Z1127⟩,⟨Z1974,Z6210,Z1974,Z1974⟩,⟨Z3016,(R (R Z7071 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z303,(R (R Z4455 u56 56) u120 120),Z303,Z303⟩,⟨Z1353,(R (R Z5511 u87 87) u100 100),Z1353,Z1353⟩,⟨(R u45 Z2299 45),Z6378,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,Z7335,Z3333,Z3333⟩⟩,⟨⟨(R Z559 u76 76),(R Z4783 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),(R Z5708 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2495 49),Z6552,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3595,(R (R Z7487 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨Z931,(R Z5103 u87 87),Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6030,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6778,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4231 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,(R (R (R (R Z5336 u20 20) u56 56) u87 87) u120 120),Z1158,Z1158⟩,⟨Z2030,Z6256,Z2030,Z2030⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7189 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z360,Z4551,Z360,Z360⟩,⟨Z1383,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2325 109),Z6426,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3394,(R (R Z7402 u16 16) u80 80),Z3394,Z3394⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4815 u72 72) u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5797,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2519 113),Z6590,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,Z7689,Z3649,Z3649⟩⟩,⟨⟨(R Z984 u87 87),Z5137,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1789,Z6078,Z1789,Z1789⟩,⟨(R u62 Z2751 62),Z6820,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R (R Z5198 u20 20) u100 100),Z1032,Z1032⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6126,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z6862,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z218,(R Z4314 u87 87),Z218,Z218⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R (R Z5404 u20 20) u56 56) u107 107) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨(R Z2133 u107 107),(R (R Z6309 u16 16) u80 80),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z3216,Z7255,Z3216,Z3216⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4659 u56 56) u120 120),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1440,(R (R (R Z5613 u56 56) u100 100) u120 120),Z1440,Z1440⟩,⟨Z2382,Z6474,Z2382,Z2382⟩,⟨Z3488,(R (R Z7439 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4855 u56 56) u72 72) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5960,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z6666,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3718,Z7747,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4035 u56 56) u72 72) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z5249,Z1095,Z1095⟩,⟨Z1954,(R (R Z6176 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u62 Z2964 62),Z7037,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z282,(R Z4388 u87 87),Z282,Z282⟩,⟨Z1318,(R (R Z5450 u56 56) u120 120),Z1318,Z1318⟩,⟨Z2203,(R (R Z6341 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u124 Z3296 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z510,(R Z4753 u72 72),Z510,Z510⟩,⟨(R u29 Z1477 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6518,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3542,(R (R Z7463 u16 16) u80 80),Z3542,Z3542⟩⟩,⟨⟨Z883,Z5072,Z883,Z883⟩,⟨Z1650,Z5996,Z1650,Z1650⟩,⟨(R u113 Z2604 113),Z6755,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4187,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,(R (R Z5313 u20 20) u87 87),Z1135,Z1135⟩,⟨(R u39 Z1983 39),Z6222,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z3023 u60 60),(R (R Z7078 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4476 u100 100),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1357,(R (R Z5522 u87 87) u100 100),Z1357,Z1357⟩,⟨(R u45 Z2310 45),Z6392,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3351,Z7345,Z3351,Z3351⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R (R Z4788 u20 20) u72 72),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u93 Z1498 93),(R Z5732 u107 107),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),Z6560,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,Z7587,Z3615,Z3615⟩⟩,⟨⟨Z936,(R Z5114 u87 87),Z936,Z936⟩,⟨Z1723,Z6040,Z1723,Z1723⟩,⟨(R u124 Z2669 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4250,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5342 u20 20) u100 100),Z1167,Z1167⟩,⟨(R u39 Z2035 39),Z6264,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z369,(R (R Z4567 u100 100) u107 107),Z369,Z369⟩,⟨Z1396,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2330 45),Z6434,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3410,(R (R Z7410 u16 16) u80 80),Z3410,Z3410⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4821 u72 72) u87 87),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z6600,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3656,Z7699,Z3656,Z3656⟩⟩,⟨⟨Z1016,(R Z5148 u100 100),Z1016,Z1016⟩,⟨(R (R Z1815 u100 100) u107 107),Z6088,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2757 u56 56),Z6830,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3996 u72 72) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1036,Z5213,Z1036,Z1036⟩,⟨(R u109 Z1906 109),Z6134,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2895 49),Z6909,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4319,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),(R Z5418 u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z6314 u16 16) u80 80),Z2156,Z2156⟩,⟨(R Z3237 u61 61),Z7261,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z473 12),(R (R (R Z4680 u56 56) u107 107) u120 120),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u124 Z1446 124),(R Z5632 u107 107),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2386 45),Z6484,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,(R (R Z7444 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4872 u56 56) u72 72) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1595 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2576 49),Z6676,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3733,Z7771,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4123,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R (R Z5264 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1963,Z6184,Z1963,Z1963⟩,⟨(R u124 Z2976 124),Z7056,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z293,(R Z4418 u87 87),Z293,Z293⟩,⟨Z1327,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1327,Z1327⟩,⟨(R Z2210 u44 44),(R (R Z6348 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7303 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u12 Z515 12),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1486 93),Z5675,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6528,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3547,(R (R Z7467 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z920,(R Z5081 u20 20),Z920,Z920⟩,⟨(R Z1656 u80 80),Z6012,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4202,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,(R Z5320 u20 20),Z1143,Z1143⟩,⟨(R u39 Z1990 39),(R (R Z6236 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z3032 124),Z7124,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),(R (R Z4498 u56 56) u120 120),(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨Z1362,(R Z5531 u87 87),Z1362,Z1362⟩,⟨(R u109 Z2316 109),Z6404,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3361,Z7356,Z3361,Z3361⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4799 u72 72) u87 87),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1502 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),Z6570,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,Z7643,Z3619,Z3619⟩⟩,⟨⟨(R Z958 u20 20),(R Z5121 u107 107),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1737,Z6050,Z1737,Z1737⟩,⟨(R u113 Z2708 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3837⟩⟩,⟨⟨⟨Z139,(R (R Z4258 u20 20) u87 87),Z139,Z139⟩,⟨Z1172,(R Z5352 u20 20),Z1172,Z1172⟩,⟨Z2043,Z6278,Z2043,Z2043⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7198 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4575 u56 56) u100 100) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1406,(R Z5592 u107 107),Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z6442,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R (R Z7422 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z671,(R (R Z4828 u72 72) u100 100),Z671,Z671⟩,⟨Z1553,(R (R (R Z5853 u56 56) u107 107) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z6614,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,Z7722,Z3675,Z3675⟩⟩,⟨⟨Z1020,(R Z5172 u107 107),Z1020,Z1020⟩,⟨Z1822,Z6096,Z1822,Z1822⟩,⟨(R Z2783 u120 120),Z6839,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4012 u72 72) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1040,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1040,Z1040⟩,⟨Z1931,Z6150,Z1931,Z1931⟩,⟨(R u113 Z2927 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z261,(R (R Z4354 u56 56) u120 120),Z261,Z261⟩,⟨(R u93 Z1281 93),(R Z5430 u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2164 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3260,Z7270,Z3260,Z3260⟩⟩,⟨⟨Z492,(R (R Z4694 u56 56) u120 120),Z492,Z492⟩,⟨(R u124 Z1454 124),(R Z5642 u107 107),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6494,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3501,(R (R Z7452 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z776,(R (R (R Z4894 u56 56) u72 72) u120 120),Z776,Z776⟩,⟨Z1628,Z5978,Z1628,Z1628⟩,⟨(R u49 Z2586 49),Z6694,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3739,Z7775,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4151 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,(R (R Z5281 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1969,Z6198,Z1969,Z1969⟩,⟨(R Z2997 u126 126),Z7067,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z297 u72 72),Z4449,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1344,(R (R Z5490 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6360,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3320,Z7323,Z3320,Z3320⟩⟩,⟨⟨Z524,(R Z4773 u72 72),Z524,Z524⟩,⟨(R u93 Z1490 93),(R Z5697 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2473 108),Z6538,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3578,(R (R Z7481 u16 16) u80 80),Z3578,Z3578⟩⟩,⟨⟨Z924,Z5089,Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6020,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,Z6773,Z2626,Z2626⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4211,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,(R (R Z5329 u20 20) u87 87),Z1147,Z1147⟩,⟨(R u39 Z1999 39),Z6246,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z3051 u107 107),Z7178,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z354,(R Z4516 u100 100),Z354,Z354⟩,⟨Z1370,(R (R Z5546 u87 87) u100 100),Z1370,Z1370⟩,⟨(R u109 Z2320 109),Z6414,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,Z7374,Z3382,Z3382⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4804 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1506 29),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),Z6582,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,Z7659,Z3635,Z3635⟩⟩,⟨⟨Z970,Z5127,Z970,Z970⟩,⟨(R Z1762 u100 100),Z6062,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2734,(R (R Z6792 u16 16) u80 80),Z2734,Z2734⟩,Z3845⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4270 u20 20),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1203,(R Z5368 u20 20),Z1203,Z1203⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6294 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7218,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z414 1),Z4596,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,(R Z5598 u100 100),Z1410,Z1410⟩,⟨(R u45 Z2338 45),Z6454,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,(R (R Z7430 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4834 u56 56) u72 72) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z5886,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),Z6622,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3684,Z7738,Z3684,Z3684⟩⟩,⟨⟨Z1024,(R Z5182 u107 107),Z1024,Z1024⟩,⟨Z1830,Z6106,Z1830,Z1830⟩,⟨Z2787,Z6847,Z2787,Z2787⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R (R Z5194 u20 20) u87 87),Z1029,Z1029⟩,⟨(R Z1842 u44 44),Z6118,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u39 Z2807 39),Z6857,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z4300 u20 20) u56 56) u120 120),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1238,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1238,Z1238⟩,⟨(R u45 Z2095 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7248,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4607 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1416 12),(R (R Z5604 u56 56) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2360 109),Z6464,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,(R (R Z7435 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z741,(R (R (R Z4845 u56 56) u72 72) u120 120),Z741,Z741⟩,⟨(R u29 Z1568 29),Z5954,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),Z6660,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3712,Z7744,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4027 u72 72) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,Z6172,Z1946,Z1946⟩,⟨(R u62 Z2952 62),(R (R Z6945 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z268,(R Z4378 u87 87),Z268,Z268⟩,⟨Z1307,(R (R Z5439 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u108 Z2178 108),(R (R Z6334 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u62 Z3268 62),(R (R Z7295 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4720 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1470 29),Z5654,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2424 109),Z6504,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3536,(R (R Z7459 u16 16) u80 80),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5064,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1637,Z5990,Z1637,Z1637⟩,⟨(R u49 Z2591 49),Z6747,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3760,Z7805,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4174 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,(R (R Z5303 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1975,Z6216,Z1975,Z1975⟩,⟨Z3018,(R (R Z7073 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z308,Z4466,Z308,Z308⟩,⟨Z1354,(R Z5512 u87 87),Z1354,Z1354⟩,⟨(R u45 Z2302 45),Z6382,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,Z7342,Z3335,Z3335⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R Z4784 u20 20) u72 72),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u93 Z1495 93),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),Z6554,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3596,(R (R Z7488 u16 16) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z932,(R Z5108 u87 87),Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6034,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6779 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4238 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,(R (R Z5339 u20 20) u87 87),Z1160,Z1160⟩,⟨(R u39 Z2031 39),Z6258,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3089 124),(R (R Z7190 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z363,(R Z4556 u100 100),Z363,Z363⟩,⟨Z1388,(R Z5571 u87 87),Z1388,Z1388⟩,⟨(R u109 Z2326 109),Z6428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,(R (R Z7403 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4816 u72 72) u87 87) u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),Z6592,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3651,Z7691,Z3651,Z3651⟩⟩,⟨⟨(R Z985 u87 87),Z5141,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z6080,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R u62 Z2752 62),Z6821,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3979 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1033,(R Z5199 u20 20),Z1033,Z1033⟩,⟨(R u45 Z1879 45),Z6128,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z6873,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4315 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R Z5407 u20 20) u107 107),(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨Z2136,(R (R Z6310 u16 16) u80 80),Z2136,Z2136⟩,⟨(R Z3233 u61 61),Z7257,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z465,(R (R Z4660 u56 56) u120 120),Z465,Z465⟩,⟨Z1441,(R Z5616 u100 100),Z1441,Z1441⟩,⟨(R u45 Z2383 45),Z6478,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3489,(R (R Z7440 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4859 u72 72) u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z5962,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),Z6668,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3719,Z7754,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4036 u56 56) u72 72) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,(R (R Z5254 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1957,Z6178,Z1957,Z1957⟩,⟨(R u62 Z2965 62),(R (R Z7038 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z290,(R (R (R Z4406 u56 56) u87 87) u120 120),Z290,Z290⟩,⟨Z1321,Z5459,Z1321,Z1321⟩,⟨Z2204,(R (R Z6342 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u124 Z3297 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4755 u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5666 u100 100) u107 107),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6520,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3543,(R (R Z7464 u16 16) u80 80),Z3543,Z3543⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z5074 u20 20) u87 87),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1653 u80 80),Z5998,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2605 113),Z6756,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4194,Z88,Z88⟩,⟨Z1137,(R Z5316 u20 20),Z1137,Z1137⟩,⟨(R u39 Z1984 39),Z6224,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3026 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z321,Z4487,Z321,Z321⟩,⟨Z1358,(R (R Z5526 u87 87) u107 107),Z1358,Z1358⟩,⟨(R (R u45 Z2312 45) u61 61),Z6394,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,Z7352,Z3352,Z3352⟩⟩,⟨⟨(R Z564 u107 107),(R (R (R Z4789 u20 20) u72 72) u100 100),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1499 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),Z6562,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,Z7634,Z3616,Z3616⟩⟩,⟨⟨Z953,Z5116,Z953,Z953⟩,⟨Z1727,(R (R Z6042 u16 16) u80 80),Z1727,Z1727⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z6784 u16 16) u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4251,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1169,(R Z5345 u20 20),Z1169,Z1169⟩,⟨(R u39 Z2037 39),Z6270,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7194 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z372,(R (R Z4568 u100 100) u107 107),Z372,Z372⟩,⟨Z1400,(R Z5580 u87 87),Z1400,Z1400⟩,⟨(R u45 Z2331 45),Z6436,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R (R Z7412 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z4822 u56 56) u72 72) u87 87) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5842 u107 107),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z6606,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3671,Z7706,Z3671,Z3671⟩⟩,⟨⟨Z1017,(R Z5150 u100 100),Z1017,Z1017⟩,⟨(R (R Z1817 u103 103) u107 107),Z6090,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2770,Z6831,Z2770,Z2770⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3998 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,(R (R Z5218 u56 56) u120 120),Z1037,Z1037⟩,⟨(R Z1920 u103 103),Z6138,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2902 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z244,(R Z4332 u100 100),Z244,Z244⟩,⟨(R u29 Z1261 29),(R Z5422 u87 87),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2157 u44 44),(R (R Z6316 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3244,Z7262,Z3244,Z3244⟩⟩,⟨⟨(R u12 Z475 12),(R Z4690 u107 107),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u124 Z1448 124),(R (R Z5634 u56 56) u120 120),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6486,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3496,(R (R Z7445 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z772 u80 80),(R Z4884 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,(R (R Z5972 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2577 49),Z6680,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3735,Z7772,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4126 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R (R Z5271 u100 100) u107 107),Z1111,Z1111⟩,⟨Z1966,Z6192,Z1966,Z1966⟩,⟨(R u124 Z2986 124),Z7057,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4430 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1328,Z5474,Z1328,Z1328⟩,⟨(R Z2211 u44 44),Z6350,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3317,(R (R Z7304 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4768 u20 20) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1487 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2466 108),Z6530,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3564,(R (R Z7477 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z921,(R Z5083 u20 20),Z921,Z921⟩,⟨(R Z1657 u80 80),Z6014,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2615 113),Z6769,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4203,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1144,Z1144⟩,⟨(R u39 Z1995 39),Z6238,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u124 Z3034 124),Z7151,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R (R Z4499 u56 56) u120 120),(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨Z1365,(R Z5537 u87 87),Z1365,Z1365⟩,⟨(R u109 Z2317 109),Z6408,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3368,Z7362,Z3368,Z3368⟩⟩,⟨⟨(R u12 Z579 12),(R Z4800 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1503 29),Z5746,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),Z6572,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,Z7644,Z3620,Z3620⟩⟩,⟨⟨(R Z959 u20 20),Z5122,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1759 u100 100),Z6054,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2719 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3841⟩⟩,⟨⟨⟨Z141,(R (R Z4260 u20 20) u87 87),Z141,Z141⟩,⟨Z1173,(R (R Z5353 u20 20) u100 100),Z1173,Z1173⟩,⟨Z2045,Z6280,Z2045,Z2045⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z7199 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4576 u56 56) u100 100) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1407,Z5593,Z1407,Z1407⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6444,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3452,(R (R Z7423 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z694 u16 16),(R Z4829 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z5859 u56 56) u107 107) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z6616,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3677,Z7733,Z3677,Z3677⟩⟩,⟨⟨Z1021,Z5173,Z1021,Z1021⟩,⟨Z1824,Z6102,Z1824,Z1824⟩,⟨(R (R Z2784 u120 120) u126 126),Z6840,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4016 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,(R Z5234 u87 87),Z1041,Z1041⟩,⟨Z1936,Z6154,Z1936,Z1936⟩,⟨(R u113 Z2933 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z262,(R (R Z4355 u56 56) u120 120),Z262,Z262⟩,⟨(R u93 Z1286 93),(R Z5433 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2166 108),(R (R Z6328 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3261,Z7287,Z3261,Z3261⟩⟩,⟨⟨Z502,(R (R Z4695 u56 56) u120 120),Z502,Z502⟩,⟨(R u124 Z1457 124),(R (R Z5643 u56 56) u120 120),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6496,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3503,(R (R Z7453 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z830,(R Z4897 u72 72),Z830,Z830⟩,⟨(R Z1629 u16 16),Z5980,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2587 49),Z6696,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3741,Z7782,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4152 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,Z5284,Z1119,Z1119⟩,⟨Z1971,Z6200,Z1971,Z1971⟩,⟨Z2999,(R (R Z7068 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z298,Z4451,Z298,Z298⟩,⟨Z1347,(R (R (R Z5495 u56 56) u107 107) u120 120),Z1347,Z1347⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6362,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3325,Z7331,Z3325,Z3325⟩⟩,⟨⟨Z531,(R (R Z4774 u72 72) u100 100),Z531,Z531⟩,⟨(R u93 Z1491 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2478 108),Z6546,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3589,(R (R Z7484 u16 16) u80 80),Z3589,Z3589⟩⟩,⟨⟨Z926,Z5093,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6024,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,Z6774,Z2628,Z2628⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4215 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1149,(R (R (R Z5330 u20 20) u87 87) u100 100),Z1149,Z1149⟩,⟨(R u39 Z2000 39),Z6248,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7179,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z356,(R (R Z4538 u56 56) u120 120),Z356,Z356⟩,⟨Z1375,(R (R (R (R Z5547 u56 56) u87 87) u100 100) u120 120),Z1375,Z1375⟩,⟨(R u109 Z2321 109),Z6416,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,Z7375,Z3384,Z3384⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4808 u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R (R Z5775 u56 56) u100 100) u107 107) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2516 113),Z6584,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,Z7662,Z3639,Z3639⟩⟩,⟨⟨Z971,(R Z5132 u107 107),Z971,Z971⟩,⟨Z1763,Z6064,Z1763,Z1763⟩,⟨(R u62 Z2742 62),Z6809,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3847⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4274 u20 20) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1204,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1204,Z1204⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R Z6296 u16 16) u80 80),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7229,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z429,(R Z4599 u107 107),Z429,Z429⟩,⟨Z1411,Z5599,Z1411,Z1411⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6456,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3458,(R (R Z7431 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u80 80),(R Z4838 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z5890,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),Z6624,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3688,Z7739,Z3688,Z3688⟩⟩,⟨⟨Z1025,(R (R Z5183 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1831,Z6108,Z1831,Z1831⟩,⟨(R u39 Z2801 39),Z6848,(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,(R Z5196 u20 20),Z1030,Z1030⟩,⟨(R Z1844 u44 44),Z6122,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6859,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z194,(R Z4310 u20 20),Z194,Z194⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R (R Z5399 u20 20) u56 56) u120 120),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u109 Z2115 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7249,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z459,(R (R Z4608 u56 56) u120 120),Z459,Z459⟩,⟨(R u12 Z1419 12),(R Z5608 u100 100),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2362 109),Z6470,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,(R (R Z7436 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z745 u16 16),(R Z4850 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),Z5956,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2554 113),Z6662,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3715,Z7745,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4028 u72 72) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z5247,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,(R (R Z6173 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u62 Z2953 62),Z6974,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z270,(R Z4380 u87 87),Z270,Z270⟩,⟨Z1309,Z5442,Z1309,Z1309⟩,⟨Z2182,(R (R Z6336 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3274,(R (R Z7296 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨(R Z508 u76 76),(R Z4751 u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1474 29),Z5656,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,Z6512,Z2435,Z2435⟩,⟨Z3538,(R (R Z7460 u16 16) u80 80),Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5068,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1641,Z5992,Z1641,Z1641⟩,⟨(R u113 Z2602 113),Z6748,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3761,Z7807,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4175 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,Z5306,Z1133,Z1133⟩,⟨Z1976,Z6218,Z1976,Z1976⟩,⟨Z3019,(R (R Z7074 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R u39 Z309 39),Z4471,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1355,(R Z5516 u87 87),Z1355,Z1355⟩,⟨(R u45 Z2305 45),Z6386,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3337,Z7343,Z3337,Z3337⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R (R (R Z4785 u20 20) u72 72) u87 87),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u93 Z1496 93),(R Z5719 u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z6556,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,Z7521,Z3613,Z3613⟩⟩,⟨⟨Z933,(R Z5110 u87 87),Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6036,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6781 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4239 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,(R Z5340 u20 20),Z1161,Z1161⟩,⟨(R u39 Z2032 39),Z6260,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7191 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z365,(R Z4562 u100 100),Z365,Z365⟩,⟨Z1391,(R (R (R (R Z5573 u56 56) u87 87) u107 107) u120 120),Z1391,Z1391⟩,⟨(R u109 Z2328 109),Z6430,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3397,(R (R Z7406 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4817 u72 72) u87 87),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),(R (R (R Z5803 u56 56) u107 107) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z6596,Z2522,Z2522⟩,⟨Z3652,Z7695,Z3652,Z3652⟩⟩,⟨⟨Z986,(R Z5142 u107 107),Z986,Z986⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6082,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2753,Z6828,Z2753,Z2753⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3982 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1034,(R Z5203 u20 20),Z1034,Z1034⟩,⟨(R u45 Z1880 45),Z6130,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2839 u87 87) u103 103),(R (R Z6886 u16 16) u80 80),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4316 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z5408 u20 20) u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2144,(R (R Z6312 u16 16) u80 80),Z2144,Z2144⟩,⟨(R Z3234 u61 61),Z7259,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u12 Z471 12),Z4671,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u124 Z1443 124),Z5620,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6480,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3491,(R (R Z7442 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z750,(R (R (R (R Z4864 u56 56) u72 72) u100 100) u120 120),Z750,Z750⟩,⟨(R u93 Z1591 93),Z5964,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z6672,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3721,Z7756,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4046 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5259,Z1105,Z1105⟩,⟨Z1961,Z6180,Z1961,Z1961⟩,⟨(R Z2970 u60 60),(R (R Z7053 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z291,(R (R (R Z4407 u56 56) u87 87) u120 120),Z291,Z291⟩,⟨Z1322,(R (R Z5460 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2207,(R (R Z6344 u16 16) u80 80),Z2207,Z2207⟩,⟨Z3300,(R (R Z7301 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z512,(R (R Z4758 u72 72) u100 100),Z512,Z512⟩,⟨(R u93 Z1484 93),(R (R (R Z5668 u56 56) u100 100) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2459 u16 16),Z6522,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3545,(R (R Z7465 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z906 u20 20),(R Z5075 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1654,Z6008,Z1654,Z1654⟩,⟨(R u113 Z2612 113),Z6758,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4196,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R Z5317 u20 20) u100 100),Z1140,Z1140⟩,⟨(R u39 Z1987 39),Z6228,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3029 124),Z7091,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4490 u107 107),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1359,(R Z5527 u87 87),Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z6397,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,Z7353,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4794 u20 20) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1500,(R Z5738 u107 107),Z1500,Z1500⟩,⟨(R u113 Z2509 113),Z6564,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,Z7637,Z3617,Z3617⟩⟩,⟨⟨Z954,(R Z5117 u100 100),Z954,Z954⟩,⟨Z1735,(R (R Z6044 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u49 Z2682 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4254 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1170,(R Z5347 u20 20),Z1170,Z1170⟩,⟨(R u39 Z2039 39),Z6272,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7196 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4573 u56 56) u100 100) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1402,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1402,Z1402⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6438,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3434,(R (R Z7419 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4825 u72 72) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z6608,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3672,Z7709,Z3672,Z3672⟩⟩,⟨⟨Z1018,(R (R (R Z5153 u56 56) u100 100) u120 120),Z1018,Z1018⟩,⟨Z1819,Z6092,Z1819,Z1819⟩,⟨(R (R Z2781 u120 120) u126 126),Z6833,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4002 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R Z5223 u87 87),Z1038,Z1038⟩,⟨Z1924,Z6140,Z1924,Z1924⟩,⟨(R Z2916 u61 61),(R (R Z6933 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z247,Z4334,Z247,Z247⟩,⟨(R u29 Z1266 29),(R (R Z5425 u87 87) u107 107),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2158 u44 44),(R (R Z6318 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3258,Z7266,Z3258,Z3258⟩⟩,⟨⟨Z478,(R Z4691 u107 107),Z478,Z478⟩,⟨Z1450,(R Z5638 u107 107),Z1450,Z1450⟩,⟨(R u45 Z2394 45),Z6488,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3498,(R (R Z7447 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4885 u56 56) u72 72) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1624,Z5974,Z1624,Z1624⟩,⟨(R u49 Z2578 49),Z6690,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3737,Z7773,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R (R (R Z5273 u56 56) u100 100) u120 120),Z1113,Z1113⟩,⟨Z1967,Z6194,Z1967,Z1967⟩,⟨(R u124 Z2987 124),Z7063,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z295 u72 72),Z4442,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1335,(R (R Z5477 u56 56) u120 120),Z1335,Z1335⟩,⟨(R Z2212 u44 44),Z6354,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,(R (R Z7305 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z519 12),(R Z4769 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1488 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2467 108),Z6534,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3572,(R (R Z7478 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z922,(R (R (R Z5084 u20 20) u56 56) u120 120),Z922,Z922⟩,⟨(R Z1658 u80 80),Z6016,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2616 113),Z6770,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1145,(R (R Z5327 u20 20) u87 87),Z1145,Z1145⟩,⟨(R u39 Z1996 39),Z6242,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3038,Z7169,Z3038,Z3038⟩⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R (R Z4500 u56 56) u120 120),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨Z1368,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z6410,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,Z7364,Z3373,Z3373⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4801 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5749 u56 56) u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2513 113),Z6578,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,Z7651,Z3632,Z3632⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5123 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1760 u100 100),Z6058,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2720 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4262 u20 20),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1174,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1174,Z1174⟩,⟨Z2048,Z6284,Z2048,Z2048⟩,⟨(R u124 Z3100 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4587 u100 100),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1408,(R (R Z5594 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z6445,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R (R Z7426 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z695 u16 16),(R Z4831 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),Z6618,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3680,Z7735,Z3680,Z3680⟩⟩,⟨⟨Z1022,(R (R Z5174 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1825,Z6104,Z1825,Z1825⟩,⟨(R Z2785 u126 126),Z6842,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,Z5236,Z1042,Z1042⟩,⟨Z1937,Z6156,Z1937,Z1937⟩,⟨(R u113 Z2934 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z263,(R (R Z4356 u56 56) u120 120),Z263,Z263⟩,⟨(R u93 Z1287 93),Z5434,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2175 108),(R (R Z6329 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3263,Z7289,Z3263,Z3263⟩⟩,⟨⟨Z503,(R (R Z4696 u56 56) u120 120),Z503,Z503⟩,⟨(R Z1460 u76 76),Z5646,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2398 45),Z6498,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3505,(R (R Z7455 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1630 u16 16),Z5982,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2588 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3756,Z7784,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4155,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,(R (R Z5294 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1972,Z6202,Z1972,Z1972⟩,⟨Z3011,(R (R Z7069 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4453 u56 56) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1348,(R (R Z5499 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u45 Z2297 45),Z6366,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,Z7333,Z3328,Z3328⟩⟩,⟨⟨Z550,(R Z4775 u72 72),Z550,Z550⟩,⟨(R u93 Z1492 93),Z5701,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2485 u80 80),Z6548,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3591,(R (R Z7485 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨Z927,(R (R Z5098 u56 56) u120 120),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6026,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6776,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4219,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R (R Z5333 u20 20) u87 87),Z1154,Z1154⟩,⟨(R u39 Z2001 39),Z6252,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7180,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z357,(R (R Z4539 u56 56) u120 120),Z357,Z357⟩,⟨Z1380,(R (R (R Z5555 u56 56) u87 87) u120 120),Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z6418,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,Z7394,Z3385,Z3385⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z4809 u56 56) u72 72) u120 120),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1508 29),(R (R (R Z5779 u56 56) u100 100) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),Z6586,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,Z7666,Z3641,Z3641⟩⟩,⟨⟨Z972,Z5133,Z972,Z972⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨(R u62 Z2743 62),Z6818,(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4276 u20 20) u100 100),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1209,(R (R Z5373 u20 20) u100 100),Z1209,Z1209⟩,⟨Z2083,(R (R Z6298 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u62 Z3169 62),Z7238,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4600 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z5601,Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z6458,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R (R Z7432 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4839 u72 72) u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5894 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),Z6654,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3707,Z7740,Z3707,Z3707⟩⟩,⟨⟨Z1026,Z5186,Z1026,Z1026⟩,⟨Z1834,(R (R Z6110 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2802,Z6850,Z2802,Z2802⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28657 ok28657)
